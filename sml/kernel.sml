(* kernel.sml -- a HOL4-style logical kernel (locally nameless terms).
   Mirrors ocaml/kernel.ml function for function; keep them in sync.
   Rule semantics follow HOL4's src/thm/std-thm.ML; see README.md. *)

structure Kernel =
struct

exception KernelError of string
exception Unchanged

fun fail msg = raise KernelError msg

(* ------------------------------------------------------------------ *)
(* Types                                                              *)
(* ------------------------------------------------------------------ *)

datatype hol_type =
    Tyvar of string
  | Tyapp of string * hol_type list

datatype term =
    Var of string * hol_type
  | Const of string * hol_type
  | Comb of term * term
  | Abs of term * term          (* binder variable, body *)
  | Bv of int

datatype thm = Thm of term list * term   (* sorted hypotheses, conclusion *)

fun ptr_eq (a : term) (b : term) = PolyML.pointerEq (a, b)

fun str_cmp (a : string) (b : string) =
  case String.compare (a, b) of LESS => ~1 | EQUAL => 0 | GREATER => 1

fun int_cmp (a : int) (b : int) =
  if a < b then ~1 else if a > b then 1 else 0

val bool_ty = Tyapp ("min$bool", [])
val alpha_ty = Tyvar "'a"
val beta_ty = Tyvar "'b"

fun mk_fun_ty a b = Tyapp ("min$fun", [a, b])

fun dest_fun_ty ty =
  case ty of
    Tyapp ("min$fun", [a, b]) => (a, b)
  | _ => fail "dest_fun_ty: not a function type"

fun range_ty ty = #2 (dest_fun_ty ty)

fun type_eq ty1 ty2 =
  case (ty1, ty2) of
    (Tyvar a, Tyvar b) => a = b
  | (Tyapp (c1, args1), Tyapp (c2, args2)) =>
      c1 = c2 andalso types_eq args1 args2
  | _ => false
and types_eq l1 l2 =
  case (l1, l2) of
    ([], []) => true
  | (a :: r1, b :: r2) => type_eq a b andalso types_eq r1 r2
  | _ => false

fun type_compare ty1 ty2 =
  case (ty1, ty2) of
    (Tyvar a, Tyvar b) => str_cmp a b
  | (Tyvar _, Tyapp _) => ~1
  | (Tyapp _, Tyvar _) => 1
  | (Tyapp (c1, args1), Tyapp (c2, args2)) =>
      let val c = str_cmp c1 c2
      in if c <> 0 then c else types_compare args1 args2 end
and types_compare l1 l2 =
  case (l1, l2) of
    ([], []) => 0
  | ([], _) => ~1
  | (_, []) => 1
  | (a :: r1, b :: r2) =>
      let val c = type_compare a b
      in if c <> 0 then c else types_compare r1 r2 end

fun assoc_str key l =
  case l of
    [] => NONE
  | (k, v) :: rest => if k = key then SOME v else assoc_str key rest

(* Type instantiation; theta maps type-variable names to types. *)
fun ty_inst_u theta ty =
  case ty of
    Tyvar a =>
      (case assoc_str a theta of SOME t => t | NONE => raise Unchanged)
  | Tyapp (c, args) => Tyapp (c, tys_inst_u theta args)
and tys_inst_u theta l =
  case l of
    [] => raise Unchanged
  | t :: rest =>
      ((let val t' = ty_inst_u theta t
       in t' :: (tys_inst_u theta rest handle Unchanged => rest) end)
      handle Unchanged => t :: tys_inst_u theta rest)

fun ty_inst theta ty =
  case theta of
    [] => ty
  | _ => (ty_inst_u theta ty handle Unchanged => ty)

fun str_mem s l =
  case l of
    [] => false
  | x :: rest => x = s orelse str_mem s rest

fun type_vars_acc ty acc =
  case ty of
    Tyvar a => if str_mem a acc then acc else a :: acc
  | Tyapp (_, args) => type_vars_list args acc
and type_vars_list l acc =
  case l of
    [] => acc
  | t :: rest => type_vars_list rest (type_vars_acc t acc)

fun type_vars ty = type_vars_acc ty []

(* match_type pat ty theta: extend theta so that pat instantiates to ty. *)
fun match_type pat ty theta =
  case pat of
    Tyvar a =>
      (case assoc_str a theta of
         SOME t => if type_eq t ty then theta else fail "match_type"
       | NONE => (a, ty) :: theta)
  | Tyapp (c, args) =>
      (case ty of
         Tyapp (c', args') =>
           if c = c' then match_types args args' theta
           else fail "match_type"
       | Tyvar _ => fail "match_type")
and match_types l1 l2 theta =
  case (l1, l2) of
    ([], []) => theta
  | (a :: r1, b :: r2) => match_types r1 r2 (match_type a b theta)
  | _ => fail "match_type: arity"

(* ------------------------------------------------------------------ *)
(* Signature: declared type operators and constants                   *)
(* ------------------------------------------------------------------ *)

val type_table : int Strtab.t ref = ref (Strtab.create 1)
val const_table : hol_type Strtab.t ref = ref (Strtab.create 1)

fun new_type name arity =
  case Strtab.find (!type_table) name of
    SOME _ => fail ("new_type: already declared: " ^ name)
  | NONE => Strtab.add (!type_table) name arity

fun type_arity name = Strtab.find (!type_table) name

fun new_const name ty =
  case Strtab.find (!const_table) name of
    SOME _ => fail ("new_const: already declared: " ^ name)
  | NONE => Strtab.add (!const_table) name ty

fun const_declared name =
  case Strtab.find (!const_table) name of SOME _ => true | NONE => false

fun mk_tyop name args =
  case Strtab.find (!type_table) name of
    SOME n =>
      if n = List.length args then Tyapp (name, args)
      else fail ("mk_tyop: wrong arity: " ^ name)
  | NONE => fail ("mk_tyop: undeclared type: " ^ name)

fun mk_const name ty =
  case Strtab.find (!const_table) name of
    SOME gty => (ignore (match_type gty ty []); Const (name, ty))
  | NONE => fail ("mk_const: undeclared constant: " ^ name)

(* ------------------------------------------------------------------ *)
(* Terms                                                              *)
(* ------------------------------------------------------------------ *)

fun dest_var tm =
  case tm of
    Var (n, ty) => (n, ty)
  | _ => fail "dest_var: not a variable"

fun dest_comb tm =
  case tm of
    Comb (f, x) => (f, x)
  | _ => fail "dest_comb: not a combination"

fun rator tm = #1 (dest_comb tm)

fun type_of_env env tm =
  case tm of
    Var (_, ty) => ty
  | Const (_, ty) => ty
  | Comb (f, _) => range_ty (type_of_env env f)
  | Abs (Var (_, ty), body) => mk_fun_ty ty (type_of_env (ty :: env) body)
  | Abs _ => fail "type_of: bad abstraction"
  | Bv i => List.nth (env, i)

fun type_of tm = type_of_env [] tm

fun aconv t1 t2 =
  ptr_eq t1 t2 orelse
  (case (t1, t2) of
     (Comb (f1, x1), Comb (f2, x2)) => aconv x1 x2 andalso aconv f1 f2
   | (Abs (Var (_, ty1), b1), Abs (Var (_, ty2), b2)) =>
       type_eq ty1 ty2 andalso aconv b1 b2
   | (Var (n1, ty1), Var (n2, ty2)) => n1 = n2 andalso type_eq ty1 ty2
   | (Const (n1, ty1), Const (n2, ty2)) => n1 = n2 andalso type_eq ty1 ty2
   | (Bv i, Bv j) => i = j
   | _ => false)

fun term_tag tm =
  case tm of
    Var _ => 0
  | Const _ => 1
  | Comb _ => 2
  | Abs _ => 3
  | Bv _ => 4

fun binder_type v =
  case v of
    Var (_, ty) => ty
  | _ => fail "binder_type"

(* A total order consistent with aconv (binder names are ignored). *)
fun term_compare t1 t2 =
  if ptr_eq t1 t2 then 0
  else
    case (t1, t2) of
      (Var (n1, ty1), Var (n2, ty2)) =>
        let val c = str_cmp n1 n2
        in if c <> 0 then c else type_compare ty1 ty2 end
    | (Const (n1, ty1), Const (n2, ty2)) =>
        let val c = str_cmp n1 n2
        in if c <> 0 then c else type_compare ty1 ty2 end
    | (Comb (f1, x1), Comb (f2, x2)) =>
        let val c = term_compare f1 f2
        in if c <> 0 then c else term_compare x1 x2 end
    | (Abs (v1, b1), Abs (v2, b2)) =>
        let val c = type_compare (binder_type v1) (binder_type v2)
        in if c <> 0 then c else term_compare b1 b2 end
    | (Bv i, Bv j) => int_cmp i j
    | _ => int_cmp (term_tag t1) (term_tag t2)

fun occurs_var n ty tm =
  case tm of
    Var (n', ty') => n = n' andalso type_eq ty ty'
  | Const _ => false
  | Comb (f, x) => occurs_var n ty x orelse occurs_var n ty f
  | Abs (_, b) => occurs_var n ty b
  | Bv _ => false

fun var_free_in v tm =
  case v of
    Var (n, ty) => occurs_var n ty tm
  | _ => fail "var_free_in: not a variable"

fun occurs_name n tm =
  case tm of
    Var (n', _) => n = n'
  | Const _ => false
  | Comb (f, x) => occurs_name n x orelse occurs_name n f
  | Abs (_, b) => occurs_name n b
  | Bv _ => false

fun var_mem v l =
  case l of
    [] => false
  | x :: rest => aconv v x orelse var_mem v rest

fun frees_acc tm acc =
  case tm of
    Var _ => if var_mem tm acc then acc else tm :: acc
  | Const _ => acc
  | Comb (f, x) => frees_acc x (frees_acc f acc)
  | Abs (_, b) => frees_acc b acc
  | Bv _ => acc

fun free_vars tm = frees_acc tm []

fun type_vars_in_term_acc tm acc =
  case tm of
    Var (_, ty) => type_vars_acc ty acc
  | Const (_, ty) => type_vars_acc ty acc
  | Comb (f, x) => type_vars_in_term_acc x (type_vars_in_term_acc f acc)
  | Abs (v, b) => type_vars_in_term_acc b (type_vars_in_term_acc v acc)
  | Bv _ => acc

fun type_vars_in_term tm = type_vars_in_term_acc tm []

(* Replace free occurrences of Var (n, ty) by Bv k (k = binder depth). *)
fun abstract n ty k tm =
  case tm of
    Var (n', ty') =>
      if n = n' andalso type_eq ty ty' then Bv k else raise Unchanged
  | Comb (f, x) =>
      ((let val f' = abstract n ty k f
       in Comb (f', abstract n ty k x handle Unchanged => x) end)
      handle Unchanged => Comb (f, abstract n ty k x))
  | Abs (v, b) => Abs (v, abstract n ty (k + 1) b)
  | _ => raise Unchanged

fun mk_abs v body =
  case v of
    Var (n, ty) => Abs (v, abstract n ty 0 body handle Unchanged => body)
  | _ => fail "mk_abs: not a variable"

(* Replace Bv k (k = binder depth) by the closed term u. *)
fun inst_bv k u tm =
  case tm of
    Bv i => if i = k then u else raise Unchanged
  | Comb (f, x) =>
      ((let val f' = inst_bv k u f
       in Comb (f', inst_bv k u x handle Unchanged => x) end)
      handle Unchanged => Comb (f, inst_bv k u x))
  | Abs (v, b) => Abs (v, inst_bv (k + 1) u b)
  | _ => raise Unchanged

fun beta_conv tm =
  case tm of
    Comb (Abs (_, body), arg) => (inst_bv 0 arg body handle Unchanged => body)
  | _ => fail "beta_conv: not a beta-redex"

fun variant_name n body =
  if occurs_name n body then variant_name (n ^ "'") body else n

fun dest_abs tm =
  case tm of
    Abs (Var (n, ty), body) =>
      let
        val n' = variant_name n body
        val v = Var (n', ty)
      in
        (v, inst_bv 0 v body handle Unchanged => body)
      end
  | _ => fail "dest_abs: not an abstraction"

fun mk_comb f x =
  let
    val (d, _) = dest_fun_ty (type_of f)
  in
    if type_eq d (type_of x) then Comb (f, x)
    else fail "mk_comb: types do not agree"
  end

(* Variable substitution; theta is a list of (variable, residue). *)
fun lookup_var n ty theta =
  case theta of
    [] => NONE
  | (Var (n', ty'), r) :: rest =>
      if n = n' andalso type_eq ty ty' then SOME r else lookup_var n ty rest
  | _ :: rest => lookup_var n ty rest

fun vsubst_u theta tm =
  case tm of
    Var (n, ty) =>
      (case lookup_var n ty theta of SOME r => r | NONE => raise Unchanged)
  | Comb (f, x) =>
      ((let val f' = vsubst_u theta f
       in Comb (f', vsubst_u theta x handle Unchanged => x) end)
      handle Unchanged => Comb (f, vsubst_u theta x))
  | Abs (v, b) => Abs (v, vsubst_u theta b)
  | _ => raise Unchanged

fun vsubst theta tm =
  case theta of
    [] => tm
  | _ => (vsubst_u theta tm handle Unchanged => tm)

(* Type instantiation in terms. *)
fun inst_u theta tm =
  case tm of
    Var (n, ty) => Var (n, ty_inst_u theta ty)
  | Const (n, ty) => Const (n, ty_inst_u theta ty)
  | Comb (f, x) =>
      ((let val f' = inst_u theta f
       in Comb (f', inst_u theta x handle Unchanged => x) end)
      handle Unchanged => Comb (f, inst_u theta x))
  | Abs (v, b) =>
      ((let val v' = inst_u theta v
       in Abs (v', inst_u theta b handle Unchanged => b) end)
      handle Unchanged => Abs (v, inst_u theta b))
  | Bv _ => raise Unchanged

fun inst theta tm =
  case theta of
    [] => tm
  | _ => (inst_u theta tm handle Unchanged => tm)

fun eq_const ty = Const ("min$=", mk_fun_ty ty (mk_fun_ty ty bool_ty))
val imp_const = Const ("min$==>", mk_fun_ty bool_ty (mk_fun_ty bool_ty bool_ty))

fun mk_eq ty l r = Comb (Comb (eq_const ty, l), r)
fun mk_imp a b = Comb (Comb (imp_const, a), b)

fun dest_eq tm =
  case tm of
    Comb (Comb (Const ("min$=", ty), l), r) => (l, r, #1 (dest_fun_ty ty))
  | _ => fail "dest_eq: not an equation"

fun same_const t c =
  case (t, c) of
    (Const (n1, _), Const (n2, _)) => n1 = n2
  | _ => false

(* ------------------------------------------------------------------ *)
(* Hypothesis sets: sorted lists under term_compare                   *)
(* ------------------------------------------------------------------ *)

fun hyp_insert t l =
  case l of
    [] => [t]
  | h :: rest =>
      let val c = term_compare t h
      in
        if c < 0 then t :: l
        else if c = 0 then l
        else h :: hyp_insert t rest
      end

fun hyp_union l1 l2 =
  case (l1, l2) of
    ([], _) => l2
  | (_, []) => l1
  | (a :: ra, b :: rb) =>
      let val c = term_compare a b
      in
        if c < 0 then a :: hyp_union ra l2
        else if c = 0 then a :: hyp_union ra rb
        else b :: hyp_union l1 rb
      end

fun hyp_delete t l =
  case l of
    [] => []
  | h :: rest =>
      let val c = term_compare t h
      in
        if c = 0 then rest
        else if c < 0 then l
        else h :: hyp_delete t rest
      end

fun hyp_map f l =
  let
    fun loop l acc =
      case l of
        [] => acc
      | h :: rest => loop rest (hyp_insert (f h) acc)
  in
    loop l []
  end

fun hyps_mention_var n ty l =
  case l of
    [] => false
  | h :: rest => occurs_var n ty h orelse hyps_mention_var n ty rest

(* ------------------------------------------------------------------ *)
(* Registered boolean constants (see HOL4 std-thm.ML register_* )     *)
(* ------------------------------------------------------------------ *)

val t_const : term option ref = ref NONE
val forall_const : term option ref = ref NONE
val exists_const : term option ref = ref NONE
val f_const : term option ref = ref NONE
val neg_const : term option ref = ref NONE
val conj_const : term option ref = ref NONE
val disj_const : term option ref = ref NONE
val tydef_const : term option ref = ref NONE

fun force r name =
  case !r of
    SOME c => c
  | NONE => fail (name ^ ": bool constant not yet registered")

fun reset () =
  (type_table := Strtab.create 256;
   const_table := Strtab.create 4096;
   new_type "min$bool" 0;
   new_type "min$fun" 2;
   new_type "min$ind" 0;
   new_const "min$=" (mk_fun_ty alpha_ty (mk_fun_ty alpha_ty bool_ty));
   new_const "min$==>" (mk_fun_ty bool_ty (mk_fun_ty bool_ty bool_ty));
   new_const "min$@" (mk_fun_ty (mk_fun_ty alpha_ty bool_ty) alpha_ty);
   t_const := NONE;
   forall_const := NONE;
   exists_const := NONE;
   f_const := NONE;
   neg_const := NONE;
   conj_const := NONE;
   disj_const := NONE;
   tydef_const := NONE)

fun mk_forall v body =
  mk_comb (inst [("'a", binder_type v)] (force forall_const "mk_forall"))
          (mk_abs v body)

fun mk_exists v body =
  mk_comb (inst [("'a", binder_type v)] (force exists_const "mk_exists"))
          (mk_abs v body)

fun mk_neg t = mk_comb (force neg_const "mk_neg") t

fun mk_conj a b = mk_comb (mk_comb (force conj_const "mk_conj") a) b

fun mk_disj a b = mk_comb (mk_comb (force disj_const "mk_disj") a) b

fun dest_exists tm =
  case tm of
    Comb (c, rand) =>
      if same_const c (force exists_const "dest_exists") then dest_abs rand
      else fail "dest_exists"
  | _ => fail "dest_exists"

fun dest_imp tm =
  case tm of
    Comb (Comb (f, a), c) =>
      if aconv f imp_const then (a, c) else fail "dest_imp"
  | Comb (f, a) =>
      if same_const f (force neg_const "dest_imp")
      then (a, force f_const "dest_imp")
      else fail "dest_imp"
  | _ => fail "dest_imp"

fun dest_disj tm =
  case tm of
    Comb (Comb (c, a), b) =>
      if same_const c (force disj_const "dest_disj") then (a, b)
      else fail "dest_disj"
  | _ => fail "dest_disj"

fun register_once r name (Thm (h, c)) expected =
  case !r of
    SOME _ => ()
  | NONE =>
      let
        val () = case h of [] => () | _ => fail (name ^ ": hypotheses")
        val (l, rhs, _) = dest_eq c
      in
        case l of
          Const _ =>
            if aconv rhs expected then r := SOME l
            else fail (name ^ ": definition does not match")
        | _ => fail (name ^ ": lhs not a constant")
      end

fun bool_forall () = inst [("'a", bool_ty)] (force forall_const "bool_forall")

fun register_bool_def name th =
  let
    val b = bool_ty
    val bb = mk_fun_ty b b
  in
    case name of
      "T" =>
        let val x = Var ("x", b)
            val lam = mk_abs x x
        in register_once t_const "register_T" th (mk_eq bb lam lam) end
    | "!" =>
        let val p = Var ("P", mk_fun_ty alpha_ty b)
            val x = Var ("x", alpha_ty)
            val tt = force t_const "register_forall"
        in register_once forall_const "register_forall" th
             (mk_abs p (mk_eq (mk_fun_ty alpha_ty b) p (mk_abs x tt)))
        end
    | "?" =>
        let val p = Var ("P", mk_fun_ty alpha_ty b)
            val sel = Const ("min$@", mk_fun_ty (mk_fun_ty alpha_ty b) alpha_ty)
        in register_once exists_const "register_exists" th
             (mk_abs p (Comb (p, Comb (sel, p))))
        end
    | "F" =>
        let val t = Var ("t", b)
        in register_once f_const "register_F" th
             (Comb (bool_forall (), mk_abs t t))
        end
    | "~" =>
        let val t = Var ("t", b)
        in register_once neg_const "register_neg" th
             (mk_abs t (mk_imp t (force f_const "register_neg")))
        end
    | "/\\" =>
        let val t1 = Var ("t1", b)
            val t2 = Var ("t2", b)
            val t = Var ("t", b)
            val body = mk_imp (mk_imp t1 (mk_imp t2 t)) t
        in register_once conj_const "register_conj" th
             (mk_abs t1 (mk_abs t2 (Comb (bool_forall (), mk_abs t body))))
        end
    | "\\/" =>
        let val t1 = Var ("t1", b)
            val t2 = Var ("t2", b)
            val t = Var ("t", b)
            val body = mk_imp (mk_imp t1 t) (mk_imp (mk_imp t2 t) t)
        in register_once disj_const "register_disj" th
             (mk_abs t1 (mk_abs t2 (Comb (bool_forall (), mk_abs t body))))
        end
    | "TYPE_DEFINITION" =>
        let
          val forall_c = force forall_const "register_type_definition"
          val exists_c = force exists_const "register_type_definition"
          val conj_c = force conj_const "register_type_definition"
          val forall_b = inst [("'a", beta_ty)] forall_c
          val exists_b = inst [("'a", beta_ty)] exists_c
          val p = Var ("P", mk_fun_ty alpha_ty b)
          val rep = Var ("rep", mk_fun_ty beta_ty alpha_ty)
          val x1 = Var ("x'", beta_ty)
          val x2 = Var ("x''", beta_ty)
          val x = Var ("x", alpha_ty)
          val inj =
            Comb (forall_b, mk_abs x1 (Comb (forall_b, mk_abs x2
              (mk_imp (mk_eq alpha_ty (Comb (rep, x1)) (Comb (rep, x2)))
                      (mk_eq beta_ty x1 x2)))))
          val surj =
            Comb (forall_c, mk_abs x
              (mk_eq b (Comb (p, x))
                 (Comb (exists_b, mk_abs x1 (mk_eq alpha_ty x (Comb (rep, x1)))))))
        in
          register_once tydef_const "register_type_definition" th
            (mk_abs p (mk_abs rep (Comb (Comb (conj_c, inj), surj))))
        end
    | _ => ()
  end

(* ------------------------------------------------------------------ *)
(* Inference rules                                                    *)
(* ------------------------------------------------------------------ *)

fun concl (Thm (_, c)) = c
fun hyps (Thm (h, _)) = h

fun is_bool tm = type_eq (type_of tm) bool_ty

fun check_not_in_hyps v h rule =
  let val (n, ty) = dest_var v
  in if hyps_mention_var n ty h then fail (rule ^ ": variable free in hypotheses")
     else ()
  end

fun axiom tm =
  if is_bool tm then Thm ([], tm) else fail "AXIOM: not a proposition"

fun assume tm =
  if is_bool tm then Thm ([tm], tm) else fail "ASSUME: not a proposition"

fun refl tm = Thm ([], mk_eq (type_of tm) tm tm)

fun alpha t1 t2 =
  if aconv t1 t2 then Thm ([], mk_eq (type_of t1) t1 t2)
  else fail "ALPHA: terms not alpha-convertible"

fun beta_conv_rule tm = Thm ([], mk_eq (type_of tm) tm (beta_conv tm))

fun sym (Thm (h, c)) =
  let val (l, r, ty) = dest_eq c in Thm (h, mk_eq ty r l) end

fun trans (Thm (h1, c1)) (Thm (h2, c2)) =
  let
    val (l1, r1, ty) = dest_eq c1
    val (l2, r2, _) = dest_eq c2
  in
    if aconv r1 l2 then Thm (hyp_union h1 h2, mk_eq ty l1 r2)
    else fail "TRANS: middle terms differ"
  end

fun mk_comb_rule (Thm (h1, c1)) (Thm (h2, c2)) =
  let
    val (f, g, ty) = dest_eq c1
    val (x, y, _) = dest_eq c2
  in
    Thm (hyp_union h1 h2, mk_eq (range_ty ty) (mk_comb f x) (mk_comb g y))
  end

fun abs_rule v (Thm (h, c)) =
  let
    val (l, r, ty) = dest_eq c
    val (_, vty) = dest_var v
  in
    check_not_in_hyps v h "ABS";
    Thm (h, mk_eq (mk_fun_ty vty ty) (mk_abs v l) (mk_abs v r))
  end

fun ap_term f (Thm (h, c)) =
  let val (l, r, _) = dest_eq c
  in Thm (h, mk_eq (range_ty (type_of f)) (mk_comb f l) (mk_comb f r)) end

fun ap_thm (Thm (h, c)) x =
  let val (l, r, ty) = dest_eq c
  in Thm (h, mk_eq (range_ty ty) (mk_comb l x) (mk_comb r x)) end

fun eq_mp (Thm (h1, c1)) (Thm (h2, c2)) =
  let val (l, r, _) = dest_eq c1
  in if aconv l c2 then Thm (hyp_union h1 h2, r)
     else fail "EQ_MP: antecedent mismatch"
  end

fun eq_imp_rule1 (Thm (h, c)) =
  let val (l, r, ty) = dest_eq c
  in if type_eq ty bool_ty then Thm (h, mk_imp l r)
     else fail "EQ_IMP_RULE: not a boolean equation"
  end

fun eq_imp_rule2 (Thm (h, c)) =
  let val (l, r, ty) = dest_eq c
  in if type_eq ty bool_ty then Thm (h, mk_imp r l)
     else fail "EQ_IMP_RULE: not a boolean equation"
  end

fun beta_rule (Thm (h, c)) =
  let val (l, r, ty) = dest_eq c in Thm (h, mk_eq ty l (beta_conv r)) end

fun disch w (Thm (h, c)) =
  if is_bool w then Thm (hyp_delete w h, mk_imp w c)
  else fail "DISCH: not a proposition"

fun mp (Thm (h1, c1)) (Thm (h2, c2)) =
  let val (ant, conseq) = dest_imp c1
  in if aconv ant c2 then Thm (hyp_union h1 h2, conseq)
     else fail "MP: antecedent mismatch"
  end

fun spec t (Thm (h, c)) =
  let val (f, body) = dest_comb c
  in if same_const f (force forall_const "SPEC")
     then Thm (h, beta_conv (mk_comb body t))
     else fail "SPEC: not universally quantified"
  end

fun gen x (Thm (h, c)) =
  (check_not_in_hyps x h "GEN"; Thm (h, mk_forall x c))

fun binder_check c =
  let val (d, r) = dest_fun_ty (type_of c)
  in (ignore (dest_fun_ty d); (d, r)) end

(* c (\v1. c (\v2. ... c (\vn. tm))) with c's type instantiated at each level *)
fun list_mk_binder c vs tm =
  let
    val (dty, rty) = binder_check c
    fun go l =
      case l of
        [] => (tm, type_of tm)
      | v :: rest =>
          let
            val (m, mty) = go rest
            val (_, vty) = dest_var v
            val theta = match_type dty (mk_fun_ty vty mty) []
          in
            (Comb (inst theta c, mk_abs v m), ty_inst theta rty)
          end
  in
    #1 (go vs)
  end

fun check_none_in_hyps vs h rule =
  case vs of
    [] => ()
  | v :: rest => (check_not_in_hyps v h rule; check_none_in_hyps rest h rule)

fun genl vs (Thm (h, c)) =
  (check_none_in_hyps vs h "GENL";
   case vs of
     [] => Thm (h, c)
   | _ => Thm (h, list_mk_binder (force forall_const "GENL") vs c))

fun gen_abs c vs (Thm (h, cl)) =
  let
    val () = check_none_in_hyps vs h "GEN_ABS"
    val (l, r, _) = dest_eq cl
    val l' = list_mk_binder c vs l
    val r' = list_mk_binder c vs r
  in
    Thm (h, mk_eq (type_of l') l' r')
  end

fun exists_rule w t (Thm (h, c)) =
  let val (ex, rand) = dest_comb w
  in
    if not (same_const ex (force exists_const "EXISTS"))
    then fail "EXISTS: not an existential"
    else if aconv (beta_conv (mk_comb rand t)) c then Thm (h, w)
    else fail "EXISTS: witness does not match theorem"
  end

fun choose v (Thm (xh, xc)) (Thm (bh, bc)) =
  let
    val (n, ty) = dest_var v
    val (bvar, body) = dest_exists xc
    val a2 = hyp_delete (vsubst [(bvar, v)] body) bh
  in
    if occurs_var n ty xc orelse occurs_var n ty bc
       orelse hyps_mention_var n ty a2
    then fail "CHOOSE: variable occurs free"
    else Thm (hyp_union xh a2, bc)
  end

fun conj (Thm (h1, c1)) (Thm (h2, c2)) = Thm (hyp_union h1 h2, mk_conj c1 c2)

fun conjunct1 (Thm (h, c)) =
  let val (cm, m) = dest_comb (rator c)
  in if same_const cm (force conj_const "CONJUNCT1") then Thm (h, m)
     else fail "CONJUNCT1: not a conjunction"
  end

fun conjunct2 (Thm (h, c)) =
  let val (r, m) = dest_comb c
  in if same_const (rator r) (force conj_const "CONJUNCT2") then Thm (h, m)
     else fail "CONJUNCT2: not a conjunction"
  end

fun disj1 (Thm (h, c)) w = Thm (h, mk_disj c w)

fun disj2 w (Thm (h, c)) = Thm (h, mk_disj w c)

fun disj_cases (Thm (dh, dc)) (Thm (ah, ac)) (Thm (bh, bc)) =
  if not (aconv ac bc) then fail "DISJ_CASES: conclusions differ"
  else
    let val (d1, d2) = dest_disj dc
    in Thm (hyp_union dh (hyp_union (hyp_delete d1 ah) (hyp_delete d2 bh)), ac)
    end

fun not_intro (Thm (h, c)) =
  let val (ant, r) = dest_imp c
  in if aconv r (force f_const "NOT_INTRO") then Thm (h, mk_neg ant)
     else fail "NOT_INTRO: not an implication to F"
  end

fun not_elim (Thm (h, c)) =
  let val (f, a) = dest_comb c
  in if same_const f (force neg_const "NOT_ELIM")
     then Thm (h, mk_imp a (force f_const "NOT_ELIM"))
     else fail "NOT_ELIM: not a negation"
  end

fun ccontr w (Thm (h, c)) =
  if aconv c (force f_const "CCONTR") then Thm (hyp_delete (mk_neg w) h, w)
  else fail "CCONTR: conclusion is not F"

fun check_subst_types theta =
  case theta of
    [] => ()
  | (v, r) :: rest =>
      let val (_, ty) = dest_var v
      in if type_eq ty (type_of r) then check_subst_types rest
         else fail "INST: type mismatch"
      end

fun inst_rule theta (th as Thm (h, c)) =
  case theta of
    [] => th
  | _ =>
      (check_subst_types theta;
       Thm (hyp_map (vsubst theta) h, vsubst theta c))

fun inst_type_rule theta (th as Thm (h, c)) =
  case theta of
    [] => th
  | _ => Thm (hyp_map (inst theta) h, inst theta c)

(* HOL4 SUBST: returns th unchanged if template does not match. *)
fun subst_rule repls template (th as Thm (h, c)) =
  let
    val fvs = free_vars template
    fun loop l ltheta rtheta hs =
      case l of
        [] => (ltheta, rtheta, hs)
      | (v, Thm (rh, rc)) :: rest =>
          if var_mem v fvs then
            let val (lhs, rhs, ty) = dest_eq rc
                val (_, vty) = dest_var v
            in
              if type_eq ty vty
              then loop rest ((v, lhs) :: ltheta) ((v, rhs) :: rtheta)
                        (hyp_union rh hs)
              else fail "SUBST: type mismatch"
            end
          else loop rest ltheta rtheta hs
    val (ltheta, rtheta, hs) = loop repls [] [] h
  in
    if aconv (vsubst ltheta template) c then Thm (hs, vsubst rtheta template)
    else th
  end

fun mk_comb_thm (Thm (h, c)) (Thm (h1, c1)) (Thm (h2, c2)) =
  let
    val (l, r, ty) = dest_eq c
    val (f, x) = dest_comb r
    val (l1, r1, _) = dest_eq c1
    val (l2, r2, _) = dest_eq c2
  in
    if aconv l1 f andalso aconv l2 x
    then Thm (hyp_union h (hyp_union h1 h2), mk_eq ty l (mk_comb r1 r2))
    else fail "Mk_comb: operands do not match"
  end

(* Mirrors PFTReplay's mk_abs_thm: recover the binder, then TRANS/ABS. *)
fun mk_abs_thm first child =
  let
    val (_, rhs, _) = dest_eq (concl first)
    val (lhs, _, _) = dest_eq (concl child)
    val (original, _) = dest_abs rhs
    fun legal v =
      aconv (mk_abs v lhs) rhs andalso
      (let val (n, ty) = dest_var v
       in not (hyps_mention_var n ty (hyps child)) end)
    fun only_legal l found =
      case l of
        [] => found
      | v :: rest =>
          if legal v then
            (case found of
               NONE => only_legal rest (SOME v)
             | SOME _ => fail "Mk_abs: binder not unique")
          else only_legal rest found
    val binder =
      if legal original then original
      else
        case only_legal (free_vars lhs) NONE of
          SOME v => v
        | NONE => fail "Mk_abs: no legal binder"
  in
    trans first (abs_rule binder child)
  end

(* ------------------------------------------------------------------ *)
(* Definitional principles                                            *)
(* ------------------------------------------------------------------ *)

fun split_qualified s =
  let
    val n = String.size s
    fun find i =
      if i >= n then fail ("unqualified name: " ^ s)
      else if String.sub (s, i) = #"$"
      then (String.substring (s, 0, i), String.extract (s, i + 1, NONE))
      else find (i + 1)
  in
    find 0
  end

fun str_subset l1 l2 =
  case l1 of
    [] => true
  | a :: rest => str_mem a l2 andalso str_subset rest l2

fun all_distinct l =
  case l of
    [] => true
  | a :: rest => not (str_mem a rest) andalso all_distinct rest

fun check_closed tm what =
  case free_vars tm of
    [] => ()
  | _ => fail (what ^ ": free variables")

fun nstrip_exists k tm =
  if k = 0 then ([], tm)
  else
    let
      val (v, body) = dest_exists tm
      val (vs, b) = nstrip_exists (k - 1) body
    in
      (v :: vs, b)
    end

fun zip_consts vs names =
  case (vs, names) of
    ([], []) => []
  | (v :: vr, s :: sr) =>
      let val (_, ty) = dest_var v
      in new_const s ty; (v, Const (s, ty)) :: zip_consts vr sr end
  | _ => fail "zip_consts: length mismatch"

(* DEF_SPEC: HOL4 prim_specification. names are qualified. *)
fun def_spec names (Thm (h, c)) =
  let
    val () = case h of [] => () | _ => fail "DEF_SPEC: hypotheses"
    val () = check_closed c "DEF_SPEC"
    val () = if all_distinct names then () else fail "DEF_SPEC: duplicate names"
    val (vs, body) = nstrip_exists (List.length names) c
    val btvs = type_vars_in_term body
    fun check l =
      case l of
        [] => ()
      | v :: rest =>
          if str_subset btvs (type_vars (#2 (dest_var v))) then check rest
          else fail "DEF_SPEC: unbound type variables"
    val () = check vs
  in
    Thm ([], vsubst (zip_consts vs names) body)
  end

(* DEF_SPEC_GEN: HOL4 gen_prim_specification. *)
fun def_spec_gen names (Thm (h, c)) =
  let
    val thy =
      case names of
        [] => fail "DEF_SPEC_GEN: no names"
      | n :: _ => #1 (split_qualified n)
    fun hyp_var tm =
      let
        val (l, r, _) = dest_eq tm
        val (_, ty) = dest_var l
      in
        check_closed r "DEF_SPEC_GEN";
        if str_subset (type_vars_in_term r) (type_vars ty) then l
        else fail "DEF_SPEC_GEN: unbound type variables"
      end
    val vs = List.map hyp_var h
    val cnames = List.map (fn v => thy ^ "$" ^ #1 (dest_var v)) vs
    val () = if all_distinct cnames then ()
             else fail "DEF_SPEC_GEN: duplicate names"
    fun check_frees l =
      case l of
        [] => ()
      | v :: rest =>
          if var_mem v vs then check_frees rest
          else fail "DEF_SPEC_GEN: unbound variable"
    val () = check_frees (free_vars c)
    val th = Thm ([], vsubst (zip_consts vs cnames) c)
    fun register l =
      case l of
        [] => ()
      | n :: rest => (register_bool_def (#2 (split_qualified n)) th; register rest)
  in
    if thy = "bool" then register names else ();
    th
  end

fun str_insert s l =
  case l of
    [] => [s]
  | x :: rest => if str_cmp s x <= 0 then s :: l else x :: str_insert s rest

fun str_sort l =
  case l of
    [] => []
  | x :: rest => str_insert x (str_sort rest)

(* DEF_TYOP: HOL4 prim_type_definition. name is qualified. *)
fun def_tyop name (Thm (h, c)) =
  let
    val () = case h of [] => () | _ => fail "DEF_TYOP: hypotheses"
    val (bv, body) = dest_exists c
    val (p, v) = dest_comb body
    val () = if aconv bv v then () else fail "DEF_TYOP: bad witness form"
    val (dom, rng) = dest_fun_ty (type_of p)
    val () = if type_eq rng bool_ty then () else fail "DEF_TYOP: predicate type"
    val () = check_closed p "DEF_TYOP"
    val tyvars = str_sort (type_vars_in_term p)
    val () = new_type name (List.length tyvars)
    val newty = Tyapp (name, List.map Tyvar tyvars)
    val rep = Var ("rep", mk_fun_ty newty dom)
    val tydef = inst [("'a", dom), ("'b", newty)]
                     (force tydef_const "DEF_TYOP")
  in
    Thm ([], mk_exists rep (mk_comb (mk_comb tydef p) rep))
  end

end
