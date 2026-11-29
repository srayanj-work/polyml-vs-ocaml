(* term.ml -- port of vendor/HOL/src/0/Term.sml: locally-nameless terms
   with explicit substitutions (Clos), the constant signature, and the term
   operations HOL4's standard kernel uses.

   Translation rules (all files): SML (=) on terms/types becomes the
   Poly/ML-faithful eq_term / eq_hol_type; where SML evaluates two
   subexpressions that can raise different exceptions, the OCaml code
   sequences them with let, because OCaml evaluates constructor and function
   arguments right to left. *)

open Feedback
open Lib
open Type_dtype
open KernelTypes

let kernelid = "stdknl"

let eRR = mk_HOL_ERR "Term"
let wARN = hOL_WARNING "Term"

let ( @-> ) = Type.( @-> )

let termsig () = Context.termsig (Context.live ())
let upd_termsig f = Context.update (Context.map_termsig f)
let genupd_termsig f =
  Context.gen_update (fun c ->
      let (nw, r) = f (Context.termsig c) in
      (Context.map_termsig (fun _ -> nw) c, r))

let prim_new_const ({ KernelSig.thy; _ } as k : KernelSig.kernelname) ty =
  let _ =
    (not (KernelSig.is_sealed_thy thy))
    || raise
         (eRR "prim_new_const"
            ("target theory \"" ^ thy ^ "\" is sealed; cross-theory mints are refused"))
  in
  let hty = if Type.polymorphic ty then POLY ty else GRND ty in
  let id = genupd_termsig (KernelSig.insert (k, hty)) in
  Const (id, hty)

let eq_ty = POLY (Type.alpha @-> Type.alpha @-> Type.bool)
let hil_ty = POLY ((Type.alpha @-> Type.bool) @-> Type.alpha)
let imp_ty = GRND (Type.bool @-> Type.bool @-> Type.bool)
let eq_id = genupd_termsig (KernelSig.insert ({ KernelSig.name = "="; thy = "min" }, eq_ty))
let hil_id = genupd_termsig (KernelSig.insert ({ KernelSig.name = "@"; thy = "min" }, hil_ty))
let imp_id = genupd_termsig (KernelSig.insert ({ KernelSig.name = "==>"; thy = "min" }, imp_ty))
let eqc = Const (eq_id, eq_ty)
let equality = eqc
let hil = Const (hil_id, hil_ty)
let imp = Const (imp_id, imp_ty)

let _ = KernelSig.mark_sealed_thy "min"

let rec mk_clos (s, t) =
  match t with
  | Bv i -> (
      match Subst.exp_rel (s, i) with
      | (0, Some t) -> t
      | (k, Some t) -> mk_clos (Subst.shift (k, Subst.id), t)
      | (v, None) -> Bv v)
  | Fv _ -> t
  | Const _ -> t
  | Clos (env, body) -> Clos (Subst.comp mk_clos (s, env), body)
  | t -> Clos (s, t)

let push_clos = function
  | Clos (e, Comb (f, x)) ->
      let f' = mk_clos (e, f) in
      Comb (f', mk_clos (e, x))
  | Clos (e, Abs (v, m)) -> Abs (v, mk_clos (Subst.lift (1, e), m))
  | _ -> raise (eRR "push_clos" "not a subst")

let rec lookup n e =
  match (n, e) with
  | (0, ty :: _) -> ty
  | (n, _ :: rst) -> lookup (n - 1) rst
  | (_, []) -> raise (eRR "type_of" "lookup")

let rec ty_of t e =
  match t with
  | Fv (_, ty) -> ty
  | Const (_, GRND ty) -> ty
  | Const (_, POLY ty) -> ty
  | Bv i -> lookup i e
  | Comb (rator, _) -> snd (Type.dom_rng (ty_of rator e))
  | Clos _ -> ty_of (push_clos t) e
  | Abs (Fv (_, ty), body) -> ty @-> ty_of body (ty :: e)
  | _ -> raise (eRR "type_of" "term construction")

let type_of tm = ty_of tm []

let is_bvar = function Bv _ -> true | _ -> false
let is_var = function Fv _ -> true | _ -> false
let is_const = function Const _ -> true | _ -> false
let is_comb = function Comb _ -> true | Clos (_, Comb _) -> true | _ -> false
let is_abs = function Abs _ -> true | Clos (_, Abs _) -> true | _ -> false

let rec tyV t a =
  match t with
  | Fv (_, ty) -> Type.type_vars_acc ty a
  | Bv _ -> a
  | Const (_, GRND _) -> a
  | Const (_, POLY ty) -> Type.type_vars_acc ty a
  | Comb (rator, rand) -> tyV rand (tyV rator a)
  | Abs (bvar, body) -> tyV body (tyV bvar a)
  | Clos _ -> tyV (push_clos t) a

let type_vars_in_term tm = tyV tm []

let rec fV l a =
  match l with
  | (Fv _ as v) :: t -> fV t (Lib.insert eq_term v a)
  | Comb (f, x) :: t -> fV (f :: x :: t) a
  | Abs (_, body) :: t -> fV (body :: t) a
  | (Clos _ as m) :: t -> fV (push_clos m :: t) a
  | _ :: t -> fV t a
  | [] -> a

let free_vars tm = fV [ tm ] []

let var_compare = function
  | (Fv (s1, ty1), Fv (s2, ty2)) -> (
      match string_compare (s1, s2) with EQUAL -> Type.compare (ty1, ty2) | x -> x)
  | _ -> raise (eRR "var_compare" "variables required")

let empty_varset = Holset.empty var_compare

let fast_term_eq (t1 : term) (t2 : term) = pointer_eq (t1, t2)

let rec compare (t1, t2) =
  if fast_term_eq t1 t2 then EQUAL
  else
    match (t1, t2) with
    | ((Clos _ as t1), t2) -> compare (push_clos t1, t2)
    | (t1, (Clos _ as t2)) -> compare (t1, push_clos t2)
    | ((Fv _ as u), (Fv _ as v)) -> var_compare (u, v)
    | (Fv _, _) -> LESS
    | (Bv _, Fv _) -> GREATER
    | (Bv i, Bv j) -> int_compare (i, j)
    | (Bv _, _) -> LESS
    | (Const _, Fv _) -> GREATER
    | (Const _, Bv _) -> GREATER
    | (Const (c1, ty1), Const (c2, ty2)) -> (
        match KernelSig.id_compare (c1, c2) with
        | EQUAL -> Type.compare (to_hol_type ty1, to_hol_type ty2)
        | x -> x)
    | (Const _, _) -> LESS
    | (Comb (m, n), Comb (p, q)) -> ( match compare (m, p) with EQUAL -> compare (n, q) | x -> x)
    | (Comb _, Abs _) -> LESS
    | (Comb _, _) -> GREATER
    | (Abs (Fv (_, ty1), m), Abs (Fv (_, ty2), n)) -> (
        match Type.compare (ty1, ty2) with EQUAL -> compare (m, n) | x -> x)
    | (Abs _, _) -> GREATER

let empty_tmset = Holset.empty compare
let term_eq t1 t2 = compare (t1, t2) = EQUAL

let rec fVL l a =
  match l with
  | [] -> a
  | (Fv _ as v) :: rst -> fVL rst (Holset.add (a, v))
  | Comb (rator, rand) :: rst -> fVL (rator :: rand :: rst) a
  | Abs (_, body) :: rst -> fVL (body :: rst) a
  | (Clos _ as t) :: rst -> fVL (push_clos t :: rst) a
  | _ :: rst -> fVL rst a

let free_in tm =
  let rec f1 = function
    | Comb (rator, rand) -> f2 rator || f2 rand
    | Abs (_, body) -> f2 body
    | Clos _ as t -> f2 (push_clos t)
    | _ -> false
  and f2 t = term_eq t tm || f1 t in
  f2

let var_occurs m =
  try
    let (vn, vty) = match m with Fv (n, ty) -> (n, ty) | _ -> raise (eRR "" "") in
    let rec occ = function
      | Fv (un, uty) -> String.equal vn un && eq_hol_type vty uty
      | Bv _ -> false
      | Const _ -> false
      | Comb (rator, rand) -> occ rand || occ rator
      | Abs (_, body) -> occ body
      | Clos _ as t -> occ (push_clos t)
    in
    occ
  with HOL_ERR _ -> raise (eRR "var_occurs" "not a variable")

let mk_var (n, ty) = Fv (n, ty)

let inST s = KernelSig.nameExists (termsig ()) s

let gen_variant p caller =
  let var_name caller = function Fv (name, _) -> name | _ -> raise (eRR caller "not a variable") in
  let vary vlist = function
    | Fv (name, ty) ->
        let l = List.map (var_name caller) vlist in
        let rec loop s = if mem String.equal s l || p s then loop (s ^ "'") else s in
        mk_var (loop name, ty)
    | _ -> raise (eRR caller "2nd argument should be a variable")
  in
  vary

let variant = gen_variant inST "variant"

let mk_primed_var (name, ty) = gen_variant inST "mk_primed_var" [] (Fv (name, ty))

let prim_mk_const ({ KernelSig.name; thy } as knm) =
  match KernelSig.peek (termsig (), knm) with
  | KernelSig.Success c -> Const c
  | KernelSig.Failure (KernelSig.NoSuchThy _) ->
      raise (eRR "prim_mk_const" ("Theory segment " ^ quote thy ^ " not in ancestry"))
  | _ -> raise (eRR "prim_mk_const" (quote name ^ " not found in theory " ^ quote thy))

let ground x = Lib.all (fun { redex = _; residue } -> not (Type.polymorphic residue)) x

let create_const errstr const ty =
  match const with
  | (_, GRND pat) ->
      if eq_hol_type ty pat then Const const else raise (eRR "create_const" "not a type match")
  | (r, POLY pat) -> (
      try
        match Type.raw_match_type pat ty ([], []) with
        | ([], _) -> Const const
        | (s, []) -> Const (r, if ground s then GRND ty else POLY ty)
        | (_, _) -> Const (r, POLY ty)
      with HOL_ERR _ ->
        raise (eRR errstr (String.concat "" [ "Not a type instance: "; KernelSig.id_toString r ])))

let mk_thy_const (thy, name, ty) =
  let knm = { KernelSig.thy; name } in
  match KernelSig.peek (termsig (), knm) with
  | KernelSig.Failure (KernelSig.NoSuchThy _) -> raise (eRR "mk_thy_const" ("No such theory: " ^ thy))
  | KernelSig.Success c -> create_const "mk_thy_const" c ty
  | _ -> raise (eRR "mk_thy_const" (KernelSig.name_toString knm ^ " not found"))

let same_const a b =
  match (a, b) with
  | (Const (id1, _), Const (id2, _)) -> KernelSig.eq_kernelid id1 id2
  | _ -> false

let iNCOMPAT_TYPES s = eRR s "incompatible types"

let lmk_comb err =
  let rec loop (a, typ) l =
    match l with
    | [] -> a
    | tm :: rst ->
        let (ty1, ty2) = with_exn Type.dom_rng typ err in
        if eq_hol_type (type_of tm) ty1 then loop (Comb (a, tm), ty2) rst else raise err
  in
  fun (f, l) -> loop (f, type_of f) l

let mk_comb0 = lmk_comb (iNCOMPAT_TYPES "mk_comb")

let mk_comb r =
  match r with
  | (Abs (Fv (_, ty), _), rand) ->
      if eq_hol_type (type_of rand) ty then Comb (fst r, snd r) else raise (iNCOMPAT_TYPES "mk_comb")
  | (Clos (_, Abs (Fv (_, ty), _)), rand) ->
      if eq_hol_type (type_of rand) ty then Comb (fst r, snd r) else raise (iNCOMPAT_TYPES "mk_comb")
  | (rator, rand) -> mk_comb0 (rator, [ rand ])

let list_mk_comb = lmk_comb (iNCOMPAT_TYPES "list_mk_comb")

let dest_var = function Fv (n, ty) -> (n, ty) | _ -> raise (eRR "dest_var" "not a var")

let rec aconv t1 t2 =
  fast_term_eq t1 t2
  ||
  match (t1, t2) with
  | (Comb (m, n), Comb (p, q)) -> aconv n q && aconv m p
  | (Abs (Fv (_, ty1), m), Abs (Fv (_, ty2), n)) -> eq_hol_type ty1 ty2 && aconv m n
  | (Clos (e1, b1), Clos (e2, b2)) ->
      (eq_subs e1 e2 && fast_term_eq b1 b2) || aconv (push_clos t1) (push_clos t2)
  | (Clos _, _) -> aconv (push_clos t1) t2
  | (_, Clos _) -> aconv t1 (push_clos t2)
  | (m, n) -> eq_term m n

let rec beta_conv t =
  match t with
  | Comb (Abs (_, body), Bv 0) -> body
  | Comb (Abs (_, body), rand0) ->
      let rec subs (tm, i) =
        match tm with
        | Bv j -> if i = j then rand0 else tm
        | Comb (rator, rand) ->
            let r = subs (rator, i) in
            Comb (r, subs (rand, i))
        | Abs (v, body) -> Abs (v, subs (body, i + 1))
        | Clos _ -> subs (push_clos tm, i)
        | tm -> tm
      in
      subs (body, 0)
  | Comb ((Clos _ as x), rand) -> beta_conv (Comb (push_clos x, rand))
  | Clos _ as x -> beta_conv (push_clos x)
  | _ -> raise (eRR "beta_conv" "not a beta-redex")

let rec lazy_beta_conv t =
  match t with
  | Comb (Abs (_, body), rand) -> mk_clos (Subst.cons (Subst.id, rand), body)
  | Comb (Clos (env, Abs (_, body)), rand) -> mk_clos (Subst.cons (env, rand), body)
  | Clos _ -> lazy_beta_conv (push_clos t)
  | _ -> raise (eRR "lazy_beta_conv" "not a beta-redex")

let emptysubst : (term, term) Binarymap.dict = Binarymap.mkDict compare

let rec addb l (a, b) =
  match l with
  | [] -> (a, b)
  | { redex; residue } :: t ->
      addb t
        (if eq_hol_type (type_of redex) (type_of residue) then
           (Binarymap.insert (a, redex, residue), is_var redex && b)
         else raise (eRR "subst" "redex has different type than residue"))

let dup_redex theta =
  let rec recurse seen = function
    | [] -> None
    | { redex; residue = _ } :: t ->
        if Holset.member (seen, redex) then Some redex else recurse (Holset.add (seen, redex)) t
  in
  recurse empty_tmset theta

let dupERR theta =
  eRR "subst"
    (match dup_redex theta with
    | Some (Fv (n, _)) -> "redex " ^ quote n ^ " occurs twice in subst"
    | _ -> "redex occurs twice in subst")

let subst theta =
  match theta with
  | [] -> fun x -> x
  | theta ->
      let (fmap, b) = addb theta (emptysubst, true) in
      let _ = Binarymap.numItems fmap = List.length theta || raise (dupERR theta) in
      let rec vsubs tm =
        match tm with
        | Fv _ -> ( match Binarymap.peek (fmap, tm) with None -> tm | Some y -> y)
        | Comb (rator, rand) ->
            let r = vsubs rator in
            Comb (r, vsubs rand)
        | Abs (bvar, body) -> Abs (bvar, vsubs body)
        | Clos _ -> vsubs (push_clos tm)
        | tm -> tm
      in
      let rec subs tm =
        match Binarymap.peek (fmap, tm) with
        | Some residue -> residue
        | None -> (
            match tm with
            | Comb (rator, rand) ->
                let r = subs rator in
                Comb (r, subs rand)
            | Abs (bvar, body) -> Abs (bvar, subs body)
            | Clos _ -> subs (push_clos tm)
            | _ -> tm)
      in
      if b then vsubs else subs

let inst theta tm =
  match theta with
  | [] -> tm
  | theta ->
      let rec inst1 t =
        match t with
        | Bv _ -> t
        | Const (_, GRND _) -> t
        | Const (r, POLY ty) -> (
            match Type.ty_sub theta ty with
            | SAME -> t
            | DIFF ty -> Const (r, if Type.polymorphic ty then POLY ty else GRND ty))
        | Fv (name, ty) -> ( match Type.ty_sub theta ty with SAME -> t | DIFF ty -> Fv (name, ty))
        | Comb (rator, rand) ->
            let r = inst1 rator in
            Comb (r, inst1 rand)
        | Abs (bvar, body) ->
            let v = inst1 bvar in
            Abs (v, inst1 body)
        | Clos _ -> inst1 (push_clos t)
      in
      inst1 tm

let rec dest_comb = function
  | Comb (f, x) -> (f, x)
  | Clos _ as t -> dest_comb (push_clos t)
  | _ -> raise (eRR "dest_comb" "not a comb")

let binder_check binder =
  try
    let (fnty, rty) = Type.dom_rng (type_of binder) in
    let _ = Type.dom_rng fnty in
    let fntyV = Type.type_vars fnty in
    let rtyV = Type.type_vars rty in
    if Lib.all (fun x -> mem eq_hol_type x fntyV) rtyV then (fnty, rty) else raise (eRR "" "")
  with _ ->
    raise
      (eRR "list_mk_binder"
         "expected binder to have type ((ty1 -> ty2) -> ty3) where tyvars of ty3 are all in (ty1->ty2)")

let binderFn = function
  | None -> fun v (m, _) -> (Abs (v, m), Type.ind)
  | Some binder ->
      let (dty, rty) = binder_check binder in
      fun v (m, mty) ->
        let theta = Type.match_type dty (type_of v @-> mty) in
        let c = Comb (inst theta binder, Abs (v, m)) in
        (c, Type.type_subst theta rty)

let rec enum l i (vmap, rvs) =
  match l with [] -> (vmap, rvs) | h :: t -> enum t (i - 1) (Redblackmap.insert (vmap, h, i), h :: rvs)

let lookup v vmap = match Redblackmap.peek (vmap, v) with None -> v | Some i -> Bv i

let increment vmap = Redblackmap.transform (fun x -> x + 1) vmap

let rec bind tm vmap k =
  match tm with
  | Fv _ -> k (lookup tm vmap)
  | Comb (m, n) -> bind m vmap (fun m -> bind n vmap (fun n -> k (Comb (m, n))))
  | Abs (v, m) -> bind m (increment vmap) (fun q -> k (Abs (v, q)))
  | Clos _ -> bind (push_clos tm) vmap k
  | tm -> k tm

let list_mk_binder opt =
  let mk_binder = binderFn opt in
  fun (vlist, tm) ->
    if vlist = [] then tm
    else if not (List.for_all is_var vlist) then
      raise (eRR "list_mk_binder" "expected list of variables")
    else
      try
        let (vMap, rvlist) = enum vlist (List.length vlist - 1) (Redblackmap.mkDict compare, []) in
        let raw_tm = bind tm vMap i in
        let (final, _) = rev_itlist mk_binder rvlist (raw_tm, type_of tm) in
        final
      with e -> raise (wrap_exn "Term" "list_mk_binder" e)

let list_mk_abs = list_mk_binder None

let mk_abs = function
  | ((Fv _ as bvar0), body) ->
      let rec bind t i =
        match t with
        | Fv _ -> if eq_term t bvar0 then Bv i else t
        | Comb (rator, rand) ->
            let r = bind rator i in
            Comb (r, bind rand i)
        | Abs (bvar, body) -> Abs (bvar, bind body (i + 1))
        | Clos _ -> bind (push_clos t) i
        | tm -> tm
      in
      Abs (bvar0, bind body 0)
  | _ -> raise (eRR "mk_abs" "Bvar not a variable")

exception CLASH

let rec dest_abs t =
  match t with
  | Abs ((Fv (name, _) as bvar0), body) -> (
      let rec dest (tm, i) =
        match tm with
        | Bv j -> if i = j then bvar0 else tm
        | Fv (s, _) -> if String.equal name s then raise CLASH else tm
        | Comb (rator, rand) ->
            let r = dest (rator, i) in
            Comb (r, dest (rand, i))
        | Abs (bvar, body) -> Abs (bvar, dest (body, i + 1))
        | Clos _ -> dest (push_clos tm, i)
        | tm -> tm
      in
      try (bvar0, dest (body, 0)) with CLASH -> dest_abs (Abs (variant (free_vars body) bvar0, body)))
  | Clos _ -> dest_abs (push_clos t)
  | _ -> raise (eRR "dest_abs" "not a lambda abstraction")

let dest_thy_const = function
  | Const (id, ty) -> (KernelSig.seg_of id, KernelSig.name_of id, to_hol_type ty)
  | _ -> raise (eRR "dest_thy_const" "not a const")

let rator = function
  | Comb (rator, _) -> rator
  | Clos (env, Comb (rator, _)) -> mk_clos (env, rator)
  | _ -> raise (eRR "rator" "not a comb")

let rand = function
  | Comb (_, rand) -> rand
  | Clos (env, Comb (_, rand)) -> mk_clos (env, rand)
  | _ -> raise (eRR "rand" "not a comb")

let prim_mk_eq ty tm1 tm2 = Comb (Comb (inst [ Type.alpha |-> ty ] eqc, tm1), tm2)

let prim_mk_imp tm1 tm2 = Comb (Comb (imp, tm1), tm2)

let tyerr = eRR "dest_eq_ty" "Term not an equality"
let err = eRR "dest_eq" "Term not an equality"

let dest_eq_ty t =
  let ((c, m), n) = with_exn (fun t -> let (f, x) = dest_comb t in (dest_comb f, x)) t tyerr in
  if same_const c eqc then (m, n, fst (Type.dom_rng (type_of c))) else raise err

let dest_eq t =
  let ((c, m), n) = with_exn (fun t -> let (f, x) = dest_comb t in (dest_comb f, x)) t err in
  if same_const c eqc then (m, n) else raise err

let uptodate_term t =
  let rec recurse tmlist =
    match tmlist with
    | [] -> true
    | t :: rest -> (
        match t with
        | Fv (_, ty) -> Type.uptodate_type ty && recurse rest
        | Const (info, ty) ->
            KernelSig.uptodate_id (termsig ()) info
            && Type.uptodate_type (to_hol_type ty)
            && recurse rest
        | Comb (f, x) -> recurse (f :: x :: rest)
        | Abs (v, bod) -> recurse (v :: bod :: rest)
        | Bv _ -> recurse rest
        | Clos _ -> recurse (push_clos t :: rest))
  in
  recurse [ t ]
