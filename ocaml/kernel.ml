(* kernel.ml -- a HOL4-style logical kernel (locally nameless terms).
   Mirrors sml/kernel.sml function for function; keep them in sync.
   Rule semantics follow HOL4's src/thm/std-thm.ML; see README.md. *)

exception KernelError of string
exception Unchanged

let fail msg = raise (KernelError msg)

(* ------------------------------------------------------------------ *)
(* Types                                                              *)
(* ------------------------------------------------------------------ *)

type hol_type =
  | Tyvar of string
  | Tyapp of string * hol_type list

type term =
  | Var of string * hol_type
  | Const of string * hol_type
  | Comb of term * term
  | Abs of term * term          (* binder variable, body *)
  | Bv of int

type thm = Thm of term list * term   (* sorted hypotheses, conclusion *)

let ptr_eq (a : term) (b : term) = a == b

let str_cmp (a : string) (b : string) =
  let c = String.compare a b in if c < 0 then -1 else if c > 0 then 1 else 0

let int_cmp (a : int) (b : int) =
  if a < b then -1 else if a > b then 1 else 0

let bool_ty = Tyapp ("min$bool", [])
let alpha_ty = Tyvar "'a"
let beta_ty = Tyvar "'b"

let mk_fun_ty a b = Tyapp ("min$fun", [a; b])

let dest_fun_ty ty =
  match ty with
  | Tyapp ("min$fun", [a; b]) -> (a, b)
  | _ -> fail "dest_fun_ty: not a function type"

let range_ty ty = snd (dest_fun_ty ty)

let rec type_eq ty1 ty2 =
  match (ty1, ty2) with
  | (Tyvar a, Tyvar b) -> String.equal a b
  | (Tyapp (c1, args1), Tyapp (c2, args2)) ->
      String.equal c1 c2 && types_eq args1 args2
  | _ -> false
and types_eq l1 l2 =
  match (l1, l2) with
  | ([], []) -> true
  | (a :: r1, b :: r2) -> type_eq a b && types_eq r1 r2
  | _ -> false

let rec type_compare ty1 ty2 =
  match (ty1, ty2) with
  | (Tyvar a, Tyvar b) -> str_cmp a b
  | (Tyvar _, Tyapp _) -> -1
  | (Tyapp _, Tyvar _) -> 1
  | (Tyapp (c1, args1), Tyapp (c2, args2)) ->
      let c = str_cmp c1 c2 in
      if c <> 0 then c else types_compare args1 args2
and types_compare l1 l2 =
  match (l1, l2) with
  | ([], []) -> 0
  | ([], _) -> -1
  | (_, []) -> 1
  | (a :: r1, b :: r2) ->
      let c = type_compare a b in
      if c <> 0 then c else types_compare r1 r2

let rec assoc_str key l =
  match l with
  | [] -> None
  | (k, v) :: rest -> if String.equal k key then Some v else assoc_str key rest

(* Type instantiation; theta maps type-variable names to types. *)
let rec ty_inst_u theta ty =
  match ty with
  | Tyvar a ->
      (match assoc_str a theta with Some t -> t | None -> raise Unchanged)
  | Tyapp (c, args) -> Tyapp (c, tys_inst_u theta args)
and tys_inst_u theta l =
  match l with
  | [] -> raise Unchanged
  | t :: rest ->
      (try
         let t' = ty_inst_u theta t in
         t' :: (try tys_inst_u theta rest with Unchanged -> rest)
       with Unchanged -> t :: tys_inst_u theta rest)

let ty_inst theta ty =
  match theta with
  | [] -> ty
  | _ -> (try ty_inst_u theta ty with Unchanged -> ty)

let rec str_mem s l =
  match l with
  | [] -> false
  | x :: rest -> String.equal x s || str_mem s rest

let rec type_vars_acc ty acc =
  match ty with
  | Tyvar a -> if str_mem a acc then acc else a :: acc
  | Tyapp (_, args) -> type_vars_list args acc
and type_vars_list l acc =
  match l with
  | [] -> acc
  | t :: rest -> type_vars_list rest (type_vars_acc t acc)

let type_vars ty = type_vars_acc ty []

(* match_type pat ty theta: extend theta so that pat instantiates to ty. *)
let rec match_type pat ty theta =
  match pat with
  | Tyvar a ->
      (match assoc_str a theta with
       | Some t -> if type_eq t ty then theta else fail "match_type"
       | None -> (a, ty) :: theta)
  | Tyapp (c, args) ->
      (match ty with
       | Tyapp (c', args') ->
           if String.equal c c' then match_types args args' theta
           else fail "match_type"
       | Tyvar _ -> fail "match_type")
and match_types l1 l2 theta =
  match (l1, l2) with
  | ([], []) -> theta
  | (a :: r1, b :: r2) -> match_types r1 r2 (match_type a b theta)
  | _ -> fail "match_type: arity"

(* ------------------------------------------------------------------ *)
(* Signature: declared type operators and constants                   *)
(* ------------------------------------------------------------------ *)

let type_table : int Strtab.t ref = ref (Strtab.create 1)
let const_table : hol_type Strtab.t ref = ref (Strtab.create 1)

let new_type name arity =
  match Strtab.find !type_table name with
  | Some _ -> fail ("new_type: already declared: " ^ name)
  | None -> Strtab.add !type_table name arity

let type_arity name = Strtab.find !type_table name

let new_const name ty =
  match Strtab.find !const_table name with
  | Some _ -> fail ("new_const: already declared: " ^ name)
  | None -> Strtab.add !const_table name ty

let const_declared name =
  match Strtab.find !const_table name with Some _ -> true | None -> false

let mk_tyop name args =
  match Strtab.find !type_table name with
  | Some n ->
      if n = List.length args then Tyapp (name, args)
      else fail ("mk_tyop: wrong arity: " ^ name)
  | None -> fail ("mk_tyop: undeclared type: " ^ name)

let mk_const name ty =
  match Strtab.find !const_table name with
  | Some gty -> (ignore (match_type gty ty []); Const (name, ty))
  | None -> fail ("mk_const: undeclared constant: " ^ name)

(* ------------------------------------------------------------------ *)
(* Terms                                                              *)
(* ------------------------------------------------------------------ *)

let dest_var tm =
  match tm with
  | Var (n, ty) -> (n, ty)
  | _ -> fail "dest_var: not a variable"

let dest_comb tm =
  match tm with
  | Comb (f, x) -> (f, x)
  | _ -> fail "dest_comb: not a combination"

let rator tm = fst (dest_comb tm)

let rec type_of_env env tm =
  match tm with
  | Var (_, ty) -> ty
  | Const (_, ty) -> ty
  | Comb (f, _) -> range_ty (type_of_env env f)
  | Abs (Var (_, ty), body) -> mk_fun_ty ty (type_of_env (ty :: env) body)
  | Abs _ -> fail "type_of: bad abstraction"
  | Bv i -> List.nth env i

let type_of tm = type_of_env [] tm

let rec aconv t1 t2 =
  ptr_eq t1 t2 ||
  (match (t1, t2) with
   | (Comb (f1, x1), Comb (f2, x2)) -> aconv x1 x2 && aconv f1 f2
   | (Abs (Var (_, ty1), b1), Abs (Var (_, ty2), b2)) ->
       type_eq ty1 ty2 && aconv b1 b2
   | (Var (n1, ty1), Var (n2, ty2)) -> String.equal n1 n2 && type_eq ty1 ty2
   | (Const (n1, ty1), Const (n2, ty2)) -> String.equal n1 n2 && type_eq ty1 ty2
   | (Bv i, Bv j) -> i = j
   | _ -> false)

let term_tag tm =
  match tm with
  | Var _ -> 0
  | Const _ -> 1
  | Comb _ -> 2
  | Abs _ -> 3
  | Bv _ -> 4

let binder_type v =
  match v with
  | Var (_, ty) -> ty
  | _ -> fail "binder_type"

(* A total order consistent with aconv (binder names are ignored). *)
let rec term_compare t1 t2 =
  if ptr_eq t1 t2 then 0
  else
    match (t1, t2) with
    | (Var (n1, ty1), Var (n2, ty2)) ->
        let c = str_cmp n1 n2 in
        if c <> 0 then c else type_compare ty1 ty2
    | (Const (n1, ty1), Const (n2, ty2)) ->
        let c = str_cmp n1 n2 in
        if c <> 0 then c else type_compare ty1 ty2
    | (Comb (f1, x1), Comb (f2, x2)) ->
        let c = term_compare f1 f2 in
        if c <> 0 then c else term_compare x1 x2
    | (Abs (v1, b1), Abs (v2, b2)) ->
        let c = type_compare (binder_type v1) (binder_type v2) in
        if c <> 0 then c else term_compare b1 b2
    | (Bv i, Bv j) -> int_cmp i j
    | _ -> int_cmp (term_tag t1) (term_tag t2)

let rec occurs_var n ty tm =
  match tm with
  | Var (n', ty') -> String.equal n n' && type_eq ty ty'
  | Const _ -> false
  | Comb (f, x) -> occurs_var n ty x || occurs_var n ty f
  | Abs (_, b) -> occurs_var n ty b
  | Bv _ -> false

let var_free_in v tm =
  match v with
  | Var (n, ty) -> occurs_var n ty tm
  | _ -> fail "var_free_in: not a variable"

let rec occurs_name n tm =
  match tm with
  | Var (n', _) -> String.equal n n'
  | Const _ -> false
  | Comb (f, x) -> occurs_name n x || occurs_name n f
  | Abs (_, b) -> occurs_name n b
  | Bv _ -> false

let rec var_mem v l =
  match l with
  | [] -> false
  | x :: rest -> aconv v x || var_mem v rest

let rec frees_acc tm acc =
  match tm with
  | Var _ -> if var_mem tm acc then acc else tm :: acc
  | Const _ -> acc
  | Comb (f, x) -> frees_acc x (frees_acc f acc)
  | Abs (_, b) -> frees_acc b acc
  | Bv _ -> acc

let free_vars tm = frees_acc tm []

let rec type_vars_in_term_acc tm acc =
  match tm with
  | Var (_, ty) -> type_vars_acc ty acc
  | Const (_, ty) -> type_vars_acc ty acc
  | Comb (f, x) -> type_vars_in_term_acc x (type_vars_in_term_acc f acc)
  | Abs (v, b) -> type_vars_in_term_acc b (type_vars_in_term_acc v acc)
  | Bv _ -> acc

let type_vars_in_term tm = type_vars_in_term_acc tm []

(* Replace free occurrences of Var (n, ty) by Bv k (k = binder depth). *)
let rec abstract n ty k tm =
  match tm with
  | Var (n', ty') ->
      if String.equal n n' && type_eq ty ty' then Bv k else raise Unchanged
  | Comb (f, x) ->
      (try
         let f' = abstract n ty k f in
         Comb (f', (try abstract n ty k x with Unchanged -> x))
       with Unchanged -> Comb (f, abstract n ty k x))
  | Abs (v, b) -> Abs (v, abstract n ty (k + 1) b)
  | _ -> raise Unchanged

let mk_abs v body =
  match v with
  | Var (n, ty) -> Abs (v, (try abstract n ty 0 body with Unchanged -> body))
  | _ -> fail "mk_abs: not a variable"

(* Replace Bv k (k = binder depth) by the closed term u. *)
let rec inst_bv k u tm =
  match tm with
  | Bv i -> if i = k then u else raise Unchanged
  | Comb (f, x) ->
      (try
         let f' = inst_bv k u f in
         Comb (f', (try inst_bv k u x with Unchanged -> x))
       with Unchanged -> Comb (f, inst_bv k u x))
  | Abs (v, b) -> Abs (v, inst_bv (k + 1) u b)
  | _ -> raise Unchanged

let beta_conv tm =
  match tm with
  | Comb (Abs (_, body), arg) -> (try inst_bv 0 arg body with Unchanged -> body)
  | _ -> fail "beta_conv: not a beta-redex"

let rec variant_name n body =
  if occurs_name n body then variant_name (n ^ "'") body else n

let dest_abs tm =
  match tm with
  | Abs (Var (n, ty), body) ->
      let n' = variant_name n body in
      let v = Var (n', ty) in
      (v, (try inst_bv 0 v body with Unchanged -> body))
  | _ -> fail "dest_abs: not an abstraction"

let mk_comb f x =
  let (d, _) = dest_fun_ty (type_of f) in
  if type_eq d (type_of x) then Comb (f, x)
  else fail "mk_comb: types do not agree"

(* Variable substitution; theta is a list of (variable, residue). *)
let rec lookup_var n ty theta =
  match theta with
  | [] -> None
  | (Var (n', ty'), r) :: rest ->
      if String.equal n n' && type_eq ty ty' then Some r else lookup_var n ty rest
  | _ :: rest -> lookup_var n ty rest

let rec vsubst_u theta tm =
  match tm with
  | Var (n, ty) ->
      (match lookup_var n ty theta with Some r -> r | None -> raise Unchanged)
  | Comb (f, x) ->
      (try
         let f' = vsubst_u theta f in
         Comb (f', (try vsubst_u theta x with Unchanged -> x))
       with Unchanged -> Comb (f, vsubst_u theta x))
  | Abs (v, b) -> Abs (v, vsubst_u theta b)
  | _ -> raise Unchanged

let vsubst theta tm =
  match theta with
  | [] -> tm
  | _ -> (try vsubst_u theta tm with Unchanged -> tm)

(* Type instantiation in terms. *)
let rec inst_u theta tm =
  match tm with
  | Var (n, ty) -> Var (n, ty_inst_u theta ty)
  | Const (n, ty) -> Const (n, ty_inst_u theta ty)
  | Comb (f, x) ->
      (try
         let f' = inst_u theta f in
         Comb (f', (try inst_u theta x with Unchanged -> x))
       with Unchanged -> Comb (f, inst_u theta x))
  | Abs (v, b) ->
      (try
         let v' = inst_u theta v in
         Abs (v', (try inst_u theta b with Unchanged -> b))
       with Unchanged -> Abs (v, inst_u theta b))
  | Bv _ -> raise Unchanged

let inst theta tm =
  match theta with
  | [] -> tm
  | _ -> (try inst_u theta tm with Unchanged -> tm)

let eq_const ty = Const ("min$=", mk_fun_ty ty (mk_fun_ty ty bool_ty))
let imp_const = Const ("min$==>", mk_fun_ty bool_ty (mk_fun_ty bool_ty bool_ty))

let mk_eq ty l r = Comb (Comb (eq_const ty, l), r)
let mk_imp a b = Comb (Comb (imp_const, a), b)

let dest_eq tm =
  match tm with
  | Comb (Comb (Const ("min$=", ty), l), r) -> (l, r, fst (dest_fun_ty ty))
  | _ -> fail "dest_eq: not an equation"

let same_const t c =
  match (t, c) with
  | (Const (n1, _), Const (n2, _)) -> String.equal n1 n2
  | _ -> false

(* ------------------------------------------------------------------ *)
(* Hypothesis sets: sorted lists under term_compare                   *)
(* ------------------------------------------------------------------ *)

let rec hyp_insert t l =
  match l with
  | [] -> [t]
  | h :: rest ->
      let c = term_compare t h in
      if c < 0 then t :: l
      else if c = 0 then l
      else h :: hyp_insert t rest

let rec hyp_union l1 l2 =
  match (l1, l2) with
  | ([], _) -> l2
  | (_, []) -> l1
  | (a :: ra, b :: rb) ->
      let c = term_compare a b in
      if c < 0 then a :: hyp_union ra l2
      else if c = 0 then a :: hyp_union ra rb
      else b :: hyp_union l1 rb

let rec hyp_delete t l =
  match l with
  | [] -> []
  | h :: rest ->
      let c = term_compare t h in
      if c = 0 then rest
      else if c < 0 then l
      else h :: hyp_delete t rest

let hyp_map f l =
  let rec loop l acc =
    match l with
    | [] -> acc
    | h :: rest -> loop rest (hyp_insert (f h) acc)
  in
  loop l []

let rec hyps_mention_var n ty l =
  match l with
  | [] -> false
  | h :: rest -> occurs_var n ty h || hyps_mention_var n ty rest

(* ------------------------------------------------------------------ *)
(* Registered boolean constants (see HOL4 std-thm.ML register_* )     *)
(* ------------------------------------------------------------------ *)

let t_const : term option ref = ref None
let forall_const : term option ref = ref None
let exists_const : term option ref = ref None
let f_const : term option ref = ref None
let neg_const : term option ref = ref None
let conj_const : term option ref = ref None
let disj_const : term option ref = ref None
let tydef_const : term option ref = ref None

let force r name =
  match !r with
  | Some c -> c
  | None -> fail (name ^ ": bool constant not yet registered")

let reset () =
  type_table := Strtab.create 256;
  const_table := Strtab.create 4096;
  new_type "min$bool" 0;
  new_type "min$fun" 2;
  new_type "min$ind" 0;
  new_const "min$=" (mk_fun_ty alpha_ty (mk_fun_ty alpha_ty bool_ty));
  new_const "min$==>" (mk_fun_ty bool_ty (mk_fun_ty bool_ty bool_ty));
  new_const "min$@" (mk_fun_ty (mk_fun_ty alpha_ty bool_ty) alpha_ty);
  t_const := None;
  forall_const := None;
  exists_const := None;
  f_const := None;
  neg_const := None;
  conj_const := None;
  disj_const := None;
  tydef_const := None

let mk_forall v body =
  mk_comb (inst [("'a", binder_type v)] (force forall_const "mk_forall"))
    (mk_abs v body)

let mk_exists v body =
  mk_comb (inst [("'a", binder_type v)] (force exists_const "mk_exists"))
    (mk_abs v body)

let mk_neg t = mk_comb (force neg_const "mk_neg") t

let mk_conj a b = mk_comb (mk_comb (force conj_const "mk_conj") a) b

let mk_disj a b = mk_comb (mk_comb (force disj_const "mk_disj") a) b

let dest_exists tm =
  match tm with
  | Comb (c, rand) ->
      if same_const c (force exists_const "dest_exists") then dest_abs rand
      else fail "dest_exists"
  | _ -> fail "dest_exists"

let dest_imp tm =
  match tm with
  | Comb (Comb (f, a), c) ->
      if aconv f imp_const then (a, c) else fail "dest_imp"
  | Comb (f, a) ->
      if same_const f (force neg_const "dest_imp")
      then (a, force f_const "dest_imp")
      else fail "dest_imp"
  | _ -> fail "dest_imp"

let dest_disj tm =
  match tm with
  | Comb (Comb (c, a), b) ->
      if same_const c (force disj_const "dest_disj") then (a, b)
      else fail "dest_disj"
  | _ -> fail "dest_disj"

let register_once r name (Thm (h, c)) expected =
  match !r with
  | Some _ -> ()
  | None ->
      let () = match h with [] -> () | _ -> fail (name ^ ": hypotheses") in
      let (l, rhs, _) = dest_eq c in
      (match l with
       | Const _ ->
           if aconv rhs expected then r := Some l
           else fail (name ^ ": definition does not match")
       | _ -> fail (name ^ ": lhs not a constant"))

let bool_forall () = inst [("'a", bool_ty)] (force forall_const "bool_forall")

let register_bool_def name th =
  let b = bool_ty in
  let bb = mk_fun_ty b b in
  match name with
  | "T" ->
      let x = Var ("x", b) in
      let lam = mk_abs x x in
      register_once t_const "register_T" th (mk_eq bb lam lam)
  | "!" ->
      let p = Var ("P", mk_fun_ty alpha_ty b) in
      let x = Var ("x", alpha_ty) in
      let tt = force t_const "register_forall" in
      register_once forall_const "register_forall" th
        (mk_abs p (mk_eq (mk_fun_ty alpha_ty b) p (mk_abs x tt)))
  | "?" ->
      let p = Var ("P", mk_fun_ty alpha_ty b) in
      let sel = Const ("min$@", mk_fun_ty (mk_fun_ty alpha_ty b) alpha_ty) in
      register_once exists_const "register_exists" th
        (mk_abs p (Comb (p, Comb (sel, p))))
  | "F" ->
      let t = Var ("t", b) in
      register_once f_const "register_F" th
        (Comb (bool_forall (), mk_abs t t))
  | "~" ->
      let t = Var ("t", b) in
      register_once neg_const "register_neg" th
        (mk_abs t (mk_imp t (force f_const "register_neg")))
  | "/\\" ->
      let t1 = Var ("t1", b) in
      let t2 = Var ("t2", b) in
      let t = Var ("t", b) in
      let body = mk_imp (mk_imp t1 (mk_imp t2 t)) t in
      register_once conj_const "register_conj" th
        (mk_abs t1 (mk_abs t2 (Comb (bool_forall (), mk_abs t body))))
  | "\\/" ->
      let t1 = Var ("t1", b) in
      let t2 = Var ("t2", b) in
      let t = Var ("t", b) in
      let body = mk_imp (mk_imp t1 t) (mk_imp (mk_imp t2 t) t) in
      register_once disj_const "register_disj" th
        (mk_abs t1 (mk_abs t2 (Comb (bool_forall (), mk_abs t body))))
  | "TYPE_DEFINITION" ->
      let forall_c = force forall_const "register_type_definition" in
      let exists_c = force exists_const "register_type_definition" in
      let conj_c = force conj_const "register_type_definition" in
      let forall_b = inst [("'a", beta_ty)] forall_c in
      let exists_b = inst [("'a", beta_ty)] exists_c in
      let p = Var ("P", mk_fun_ty alpha_ty b) in
      let rep = Var ("rep", mk_fun_ty beta_ty alpha_ty) in
      let x1 = Var ("x'", beta_ty) in
      let x2 = Var ("x''", beta_ty) in
      let x = Var ("x", alpha_ty) in
      let inj =
        Comb (forall_b, mk_abs x1 (Comb (forall_b, mk_abs x2
          (mk_imp (mk_eq alpha_ty (Comb (rep, x1)) (Comb (rep, x2)))
             (mk_eq beta_ty x1 x2))))) in
      let surj =
        Comb (forall_c, mk_abs x
          (mk_eq b (Comb (p, x))
             (Comb (exists_b, mk_abs x1 (mk_eq alpha_ty x (Comb (rep, x1))))))) in
      register_once tydef_const "register_type_definition" th
        (mk_abs p (mk_abs rep (Comb (Comb (conj_c, inj), surj))))
  | _ -> ()

(* ------------------------------------------------------------------ *)
(* Inference rules                                                    *)
(* ------------------------------------------------------------------ *)

let concl (Thm (_, c)) = c
let hyps (Thm (h, _)) = h

let is_bool tm = type_eq (type_of tm) bool_ty

let check_not_in_hyps v h rule =
  let (n, ty) = dest_var v in
  if hyps_mention_var n ty h then fail (rule ^ ": variable free in hypotheses")
  else ()

let axiom tm =
  if is_bool tm then Thm ([], tm) else fail "AXIOM: not a proposition"

let assume tm =
  if is_bool tm then Thm ([tm], tm) else fail "ASSUME: not a proposition"

let refl tm = Thm ([], mk_eq (type_of tm) tm tm)

let alpha t1 t2 =
  if aconv t1 t2 then Thm ([], mk_eq (type_of t1) t1 t2)
  else fail "ALPHA: terms not alpha-convertible"

let beta_conv_rule tm = Thm ([], mk_eq (type_of tm) tm (beta_conv tm))

let sym (Thm (h, c)) =
  let (l, r, ty) = dest_eq c in Thm (h, mk_eq ty r l)

let trans (Thm (h1, c1)) (Thm (h2, c2)) =
  let (l1, r1, ty) = dest_eq c1 in
  let (l2, r2, _) = dest_eq c2 in
  if aconv r1 l2 then Thm (hyp_union h1 h2, mk_eq ty l1 r2)
  else fail "TRANS: middle terms differ"

let mk_comb_rule (Thm (h1, c1)) (Thm (h2, c2)) =
  let (f, g, ty) = dest_eq c1 in
  let (x, y, _) = dest_eq c2 in
  Thm (hyp_union h1 h2, mk_eq (range_ty ty) (mk_comb f x) (mk_comb g y))

let abs_rule v (Thm (h, c)) =
  let (l, r, ty) = dest_eq c in
  let (_, vty) = dest_var v in
  check_not_in_hyps v h "ABS";
  Thm (h, mk_eq (mk_fun_ty vty ty) (mk_abs v l) (mk_abs v r))

let ap_term f (Thm (h, c)) =
  let (l, r, _) = dest_eq c in
  Thm (h, mk_eq (range_ty (type_of f)) (mk_comb f l) (mk_comb f r))

let ap_thm (Thm (h, c)) x =
  let (l, r, ty) = dest_eq c in
  Thm (h, mk_eq (range_ty ty) (mk_comb l x) (mk_comb r x))

let eq_mp (Thm (h1, c1)) (Thm (h2, c2)) =
  let (l, r, _) = dest_eq c1 in
  if aconv l c2 then Thm (hyp_union h1 h2, r)
  else fail "EQ_MP: antecedent mismatch"

let eq_imp_rule1 (Thm (h, c)) =
  let (l, r, ty) = dest_eq c in
  if type_eq ty bool_ty then Thm (h, mk_imp l r)
  else fail "EQ_IMP_RULE: not a boolean equation"

let eq_imp_rule2 (Thm (h, c)) =
  let (l, r, ty) = dest_eq c in
  if type_eq ty bool_ty then Thm (h, mk_imp r l)
  else fail "EQ_IMP_RULE: not a boolean equation"

let beta_rule (Thm (h, c)) =
  let (l, r, ty) = dest_eq c in Thm (h, mk_eq ty l (beta_conv r))

let disch w (Thm (h, c)) =
  if is_bool w then Thm (hyp_delete w h, mk_imp w c)
  else fail "DISCH: not a proposition"

let mp (Thm (h1, c1)) (Thm (h2, c2)) =
  let (ant, conseq) = dest_imp c1 in
  if aconv ant c2 then Thm (hyp_union h1 h2, conseq)
  else fail "MP: antecedent mismatch"

let spec t (Thm (h, c)) =
  let (f, body) = dest_comb c in
  if same_const f (force forall_const "SPEC")
  then Thm (h, beta_conv (mk_comb body t))
  else fail "SPEC: not universally quantified"

let gen x (Thm (h, c)) =
  check_not_in_hyps x h "GEN"; Thm (h, mk_forall x c)

let binder_check c =
  let (d, r) = dest_fun_ty (type_of c) in
  ignore (dest_fun_ty d); (d, r)

(* c (\v1. c (\v2. ... c (\vn. tm))) with c's type instantiated at each level *)
let list_mk_binder c vs tm =
  let (dty, rty) = binder_check c in
  let rec go l =
    match l with
    | [] -> (tm, type_of tm)
    | v :: rest ->
        let (m, mty) = go rest in
        let (_, vty) = dest_var v in
        let theta = match_type dty (mk_fun_ty vty mty) [] in
        (Comb (inst theta c, mk_abs v m), ty_inst theta rty)
  in
  fst (go vs)

let rec check_none_in_hyps vs h rule =
  match vs with
  | [] -> ()
  | v :: rest -> check_not_in_hyps v h rule; check_none_in_hyps rest h rule

let genl vs (Thm (h, c)) =
  check_none_in_hyps vs h "GENL";
  match vs with
  | [] -> Thm (h, c)
  | _ -> Thm (h, list_mk_binder (force forall_const "GENL") vs c)

let gen_abs c vs (Thm (h, cl)) =
  let () = check_none_in_hyps vs h "GEN_ABS" in
  let (l, r, _) = dest_eq cl in
  let l' = list_mk_binder c vs l in
  let r' = list_mk_binder c vs r in
  Thm (h, mk_eq (type_of l') l' r')

let exists_rule w t (Thm (h, c)) =
  let (ex, rand) = dest_comb w in
  if not (same_const ex (force exists_const "EXISTS"))
  then fail "EXISTS: not an existential"
  else if aconv (beta_conv (mk_comb rand t)) c then Thm (h, w)
  else fail "EXISTS: witness does not match theorem"

let choose v (Thm (xh, xc)) (Thm (bh, bc)) =
  let (n, ty) = dest_var v in
  let (bvar, body) = dest_exists xc in
  let a2 = hyp_delete (vsubst [(bvar, v)] body) bh in
  if occurs_var n ty xc || occurs_var n ty bc
     || hyps_mention_var n ty a2
  then fail "CHOOSE: variable occurs free"
  else Thm (hyp_union xh a2, bc)

let conj (Thm (h1, c1)) (Thm (h2, c2)) = Thm (hyp_union h1 h2, mk_conj c1 c2)

let conjunct1 (Thm (h, c)) =
  let (cm, m) = dest_comb (rator c) in
  if same_const cm (force conj_const "CONJUNCT1") then Thm (h, m)
  else fail "CONJUNCT1: not a conjunction"

let conjunct2 (Thm (h, c)) =
  let (r, m) = dest_comb c in
  if same_const (rator r) (force conj_const "CONJUNCT2") then Thm (h, m)
  else fail "CONJUNCT2: not a conjunction"

let disj1 (Thm (h, c)) w = Thm (h, mk_disj c w)

let disj2 w (Thm (h, c)) = Thm (h, mk_disj w c)

let disj_cases (Thm (dh, dc)) (Thm (ah, ac)) (Thm (bh, bc)) =
  if not (aconv ac bc) then fail "DISJ_CASES: conclusions differ"
  else
    let (d1, d2) = dest_disj dc in
    Thm (hyp_union dh (hyp_union (hyp_delete d1 ah) (hyp_delete d2 bh)), ac)

let not_intro (Thm (h, c)) =
  let (ant, r) = dest_imp c in
  if aconv r (force f_const "NOT_INTRO") then Thm (h, mk_neg ant)
  else fail "NOT_INTRO: not an implication to F"

let not_elim (Thm (h, c)) =
  let (f, a) = dest_comb c in
  if same_const f (force neg_const "NOT_ELIM")
  then Thm (h, mk_imp a (force f_const "NOT_ELIM"))
  else fail "NOT_ELIM: not a negation"

let ccontr w (Thm (h, c)) =
  if aconv c (force f_const "CCONTR") then Thm (hyp_delete (mk_neg w) h, w)
  else fail "CCONTR: conclusion is not F"

let rec check_subst_types theta =
  match theta with
  | [] -> ()
  | (v, r) :: rest ->
      let (_, ty) = dest_var v in
      if type_eq ty (type_of r) then check_subst_types rest
      else fail "INST: type mismatch"

let inst_rule theta (Thm (h, c) as th) =
  match theta with
  | [] -> th
  | _ ->
      check_subst_types theta;
      Thm (hyp_map (vsubst theta) h, vsubst theta c)

let inst_type_rule theta (Thm (h, c) as th) =
  match theta with
  | [] -> th
  | _ -> Thm (hyp_map (inst theta) h, inst theta c)

(* HOL4 SUBST: returns th unchanged if template does not match. *)
let subst_rule repls template (Thm (h, c) as th) =
  let fvs = free_vars template in
  let rec loop l ltheta rtheta hs =
    match l with
    | [] -> (ltheta, rtheta, hs)
    | (v, Thm (rh, rc)) :: rest ->
        if var_mem v fvs then
          let (lhs, rhs, ty) = dest_eq rc in
          let (_, vty) = dest_var v in
          if type_eq ty vty
          then loop rest ((v, lhs) :: ltheta) ((v, rhs) :: rtheta)
                 (hyp_union rh hs)
          else fail "SUBST: type mismatch"
        else loop rest ltheta rtheta hs
  in
  let (ltheta, rtheta, hs) = loop repls [] [] h in
  if aconv (vsubst ltheta template) c then Thm (hs, vsubst rtheta template)
  else th

let mk_comb_thm (Thm (h, c)) (Thm (h1, c1)) (Thm (h2, c2)) =
  let (l, r, ty) = dest_eq c in
  let (f, x) = dest_comb r in
  let (l1, r1, _) = dest_eq c1 in
  let (l2, r2, _) = dest_eq c2 in
  if aconv l1 f && aconv l2 x
  then Thm (hyp_union h (hyp_union h1 h2), mk_eq ty l (mk_comb r1 r2))
  else fail "Mk_comb: operands do not match"

(* Mirrors PFTReplay's mk_abs_thm: recover the binder, then TRANS/ABS. *)
let mk_abs_thm first child =
  let (_, rhs, _) = dest_eq (concl first) in
  let (lhs, _, _) = dest_eq (concl child) in
  let (original, _) = dest_abs rhs in
  let legal v =
    aconv (mk_abs v lhs) rhs &&
    (let (n, ty) = dest_var v in
     not (hyps_mention_var n ty (hyps child))) in
  let rec only_legal l found =
    match l with
    | [] -> found
    | v :: rest ->
        if legal v then
          (match found with
           | None -> only_legal rest (Some v)
           | Some _ -> fail "Mk_abs: binder not unique")
        else only_legal rest found
  in
  let binder =
    if legal original then original
    else
      match only_legal (free_vars lhs) None with
      | Some v -> v
      | None -> fail "Mk_abs: no legal binder"
  in
  trans first (abs_rule binder child)

(* ------------------------------------------------------------------ *)
(* Definitional principles                                            *)
(* ------------------------------------------------------------------ *)

let split_qualified s =
  let n = String.length s in
  let rec find i =
    if i >= n then fail ("unqualified name: " ^ s)
    else if String.get s i = '$'
    then (String.sub s 0 i, String.sub s (i + 1) (n - i - 1))
    else find (i + 1)
  in
  find 0

let rec str_subset l1 l2 =
  match l1 with
  | [] -> true
  | a :: rest -> str_mem a l2 && str_subset rest l2

let rec all_distinct l =
  match l with
  | [] -> true
  | a :: rest -> not (str_mem a rest) && all_distinct rest

let check_closed tm what =
  match free_vars tm with
  | [] -> ()
  | _ -> fail (what ^ ": free variables")

let rec nstrip_exists k tm =
  if k = 0 then ([], tm)
  else
    let (v, body) = dest_exists tm in
    let (vs, b) = nstrip_exists (k - 1) body in
    (v :: vs, b)

let rec zip_consts vs names =
  match (vs, names) with
  | ([], []) -> []
  | (v :: vr, s :: sr) ->
      let (_, ty) = dest_var v in
      new_const s ty; (v, Const (s, ty)) :: zip_consts vr sr
  | _ -> fail "zip_consts: length mismatch"

(* DEF_SPEC: HOL4 prim_specification. names are qualified. *)
let def_spec names (Thm (h, c)) =
  let () = match h with [] -> () | _ -> fail "DEF_SPEC: hypotheses" in
  let () = check_closed c "DEF_SPEC" in
  let () = if all_distinct names then () else fail "DEF_SPEC: duplicate names" in
  let (vs, body) = nstrip_exists (List.length names) c in
  let btvs = type_vars_in_term body in
  let rec check l =
    match l with
    | [] -> ()
    | v :: rest ->
        if str_subset btvs (type_vars (snd (dest_var v))) then check rest
        else fail "DEF_SPEC: unbound type variables"
  in
  let () = check vs in
  Thm ([], vsubst (zip_consts vs names) body)

(* DEF_SPEC_GEN: HOL4 gen_prim_specification. *)
let def_spec_gen names (Thm (h, c)) =
  let thy =
    match names with
    | [] -> fail "DEF_SPEC_GEN: no names"
    | n :: _ -> fst (split_qualified n)
  in
  let hyp_var tm =
    let (l, r, _) = dest_eq tm in
    let (_, ty) = dest_var l in
    check_closed r "DEF_SPEC_GEN";
    if str_subset (type_vars_in_term r) (type_vars ty) then l
    else fail "DEF_SPEC_GEN: unbound type variables"
  in
  let vs = List.map hyp_var h in
  let cnames = List.map (fun v -> thy ^ "$" ^ fst (dest_var v)) vs in
  let () = if all_distinct cnames then ()
           else fail "DEF_SPEC_GEN: duplicate names" in
  let rec check_frees l =
    match l with
    | [] -> ()
    | v :: rest ->
        if var_mem v vs then check_frees rest
        else fail "DEF_SPEC_GEN: unbound variable"
  in
  let () = check_frees (free_vars c) in
  let th = Thm ([], vsubst (zip_consts vs cnames) c) in
  let rec register l =
    match l with
    | [] -> ()
    | n :: rest -> register_bool_def (snd (split_qualified n)) th; register rest
  in
  if String.equal thy "bool" then register names else ();
  th

let rec str_insert s l =
  match l with
  | [] -> [s]
  | x :: rest -> if str_cmp s x <= 0 then s :: l else x :: str_insert s rest

let rec str_sort l =
  match l with
  | [] -> []
  | x :: rest -> str_insert x (str_sort rest)

(* DEF_TYOP: HOL4 prim_type_definition. name is qualified. *)
let def_tyop name (Thm (h, c)) =
  let () = match h with [] -> () | _ -> fail "DEF_TYOP: hypotheses" in
  let (bv, body) = dest_exists c in
  let (p, v) = dest_comb body in
  let () = if aconv bv v then () else fail "DEF_TYOP: bad witness form" in
  let (dom, rng) = dest_fun_ty (type_of p) in
  let () = if type_eq rng bool_ty then () else fail "DEF_TYOP: predicate type" in
  let () = check_closed p "DEF_TYOP" in
  let tyvars = str_sort (type_vars_in_term p) in
  let () = new_type name (List.length tyvars) in
  let newty = Tyapp (name, List.map (fun s -> Tyvar s) tyvars) in
  let rep = Var ("rep", mk_fun_ty newty dom) in
  let tydef = inst [("'a", dom); ("'b", newty)]
      (force tydef_const "DEF_TYOP") in
  Thm ([], mk_exists rep (mk_comb (mk_comb tydef p) rep))
