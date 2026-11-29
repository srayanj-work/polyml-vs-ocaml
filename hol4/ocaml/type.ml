(* type.ml -- port of vendor/HOL/src/0/Type.sml: HOL types and the type
   signature.  (Shadows OCaml's Stdlib.Type inside this program.) *)

open Feedback
open Lib
open Type_dtype

type hol_type = Type_dtype.hol_type

let eRR = mk_HOL_ERR "Type"
let wARN = hOL_WARNING "Type"

let typesig () = Context.typesig (Context.live ())
let upd_typesig f = Context.update (Context.map_typesig f)
let genupd_typesig f =
  Context.gen_update (fun c ->
      let (nw, r) = f (Context.typesig c) in
      (Context.map_typesig (fun _ -> nw) c, r))

let prim_new_type ({ KernelSig.thy; name = tyop } : KernelSig.kernelname) n =
  let _ = n >= 0 || failwith "invalid arity" in
  let _ =
    (not (KernelSig.is_sealed_thy thy))
    || raise
         (eRR "prim_new_type"
            ("target theory \"" ^ thy ^ "\" is sealed; cross-theory mints are refused"))
  in
  upd_typesig (fun t -> fst (KernelSig.insert ({ KernelSig.thy; name = tyop }, n) t))

let uptodate_type ty =
  let rec go = function
    | Tyv _ -> true
    | Tyapp ((info, _), args) -> KernelSig.uptodate_id (typesig ()) info && List.for_all go args
  in
  go ty

let insert knm_aty = genupd_typesig (KernelSig.insert knm_aty)
let fun_tyid = insert ({ KernelSig.thy = "min"; name = "fun" }, 2)
let fun_tyc = (fun_tyid, 2)
let bool_tyid = insert ({ KernelSig.thy = "min"; name = "bool" }, 0)
let ind_tyid = insert ({ KernelSig.thy = "min"; name = "ind" }, 0)

let bool = Tyapp ((bool_tyid, 0), [])
let ind = Tyapp ((ind_tyid, 0), [])

(* SML: infixr 3 -->.  OCaml operators starting with @ are right
   associative, as --> is. *)
let ( @-> ) x y = Tyapp (fun_tyc, [ x; y ])

let dom_rng = function
  | Tyapp (tyc, [ x; y ]) ->
      if eq_tyconst tyc fun_tyc then (x, y) else raise (eRR "dom_rng" "not a function type")
  | _ -> raise (eRR "dom_rng" "not a function type")

let make_type ((_, arity) as tyc) args (fnstr, name) =
  if arity = List.length args then Tyapp (tyc, args)
  else
    raise
      (eRR fnstr
         (String.concat ""
            [ name; " needs "; int_to_string arity; " arguments, but was given ";
              int_to_string (List.length args) ]))

let mk_thy_type (thy, tyop, args) =
  let knm = { KernelSig.thy; name = tyop } in
  match KernelSig.peek (typesig (), knm) with
  | KernelSig.Success const -> make_type const args ("mk_thy_type", KernelSig.name_toString knm)
  | KernelSig.Failure (KernelSig.NoSuchThy _) ->
      raise (eRR "mk_thy_type" ("theory " ^ thy ^ " is not in ancestry"))
  | _ ->
      raise
        (eRR "mk_thy_type"
           ("the type operator " ^ quote tyop ^ " has not been declared in theory " ^ quote thy ^ "."))

let prim_mk_new_type ({ KernelSig.thy; name = tyop } : KernelSig.kernelname) args =
  let _ =
    (not (KernelSig.is_sealed_thy thy))
    || raise
         (eRR "prim_mk_new_type"
            ("target theory \"" ^ thy ^ "\" is sealed; cross-theory mints are refused"))
  in
  let arity = List.length args in
  let id = genupd_typesig (KernelSig.insert ({ KernelSig.thy; name = tyop }, arity)) in
  Tyapp ((id, arity), args)

let dest_thy_type = function
  | Tyapp ((tyc, _), a) -> (KernelSig.seg_of tyc, KernelSig.name_of tyc, a)
  | _ -> raise (eRR "dest_thy_type" "")

let op_arity (thy, tyop) =
  match KernelSig.peek (typesig (), { KernelSig.thy; name = tyop }) with
  | KernelSig.Success (_, a) -> Some a
  | _ -> None

let alpha = Tyv "'a"
let beta = Tyv "'b"
let gamma = Tyv "'c"
let delta = Tyv "'d"
let etyvar = Tyv "'e"
let ftyvar = Tyv "'f"

(* HOLFlags trace "Vartype_Format_Complaint", default true. *)
let getvc () = true

let mk_vartype = function
  | "'a" -> alpha
  | "'b" -> beta
  | "'c" -> gamma
  | "'d" -> delta
  | "'e" -> etyvar
  | "'f" -> ftyvar
  | s ->
      if Lexis.allowed_user_type_var s then Tyv s
      else (
        if getvc () then wARN "mk_vartype" ("non-standard syntax: \"" ^ String.escaped s ^ "\"")
        else ();
        Tyv s)

let dest_vartype = function Tyv s -> s | _ -> raise (eRR "dest_vartype" "not a type variable")

let is_vartype = function Tyv _ -> true | _ -> false

let rec type_vars_acc ty vlist =
  match ty with
  | Tyapp (_, args) -> type_varsl_acc args vlist
  | v -> Lib.insert eq_hol_type v vlist

and type_varsl_acc l vlist = rev_itlist type_vars_acc l vlist

let type_vars ty = type_vars_acc ty []

let ty_sub theta ty =
  match theta with
  | [] -> SAME
  | theta ->
      let rec ty_sub1 theta = function
        | Tyapp (tyc, args) -> (
            match delta_map (ty_sub1 theta) args with SAME -> SAME | DIFF args' -> DIFF (Tyapp (tyc, args')))
        | v -> ( match subst_assoc (eq_hol_type v) theta with None -> SAME | Some ty -> DIFF ty)
      in
      ty_sub1 theta ty

let type_subst theta = delta_apply (ty_sub theta)

let rec polymorphic = function Tyv _ -> true | Tyapp (_, args) -> List.exists polymorphic args

let mERR s = raise (eRR "raw_match_type" s)

let lookup x ids =
  let rec look = function
    | [] -> if Lib.mem eq_hol_type x ids then Some x else None
    | { redex; residue } :: t -> if eq_hol_type x redex then Some residue else look t
  in
  look

let rec tymatch ps obs sids =
  match (ps, obs, sids) with
  | ([], [], sids) -> sids
  | (((Tyv name as v) :: ps), (ty :: obs), ((s, ids) as sids)) ->
      tymatch ps obs
        (match lookup v ids s with
        | None -> if eq_hol_type v ty then (s, v :: ids) else ((v |-> ty) :: s, ids)
        | Some ty1 -> if eq_hol_type ty1 ty then sids else mERR ("double bind on type variable " ^ name))
  | ((Tyapp (c1, a1) :: ps), (Tyapp (c2, a2) :: obs), sids) ->
      if eq_tyconst c1 c2 then tymatch (a1 @ ps) (a2 @ obs) sids
      else
        let n1 = KernelSig.id_toString (fst c1) in
        let n2 = KernelSig.id_toString (fst c2) in
        mERR ("attempt to match different tyops: " ^ n1 ^ " against " ^ n2)
  | _ -> mERR "different constructors"

let raw_match_type pat ob sids = tymatch [ pat ] [ ob ] sids

let match_type_in_context pat ob s = fst (raw_match_type pat ob (s, []))

let match_type pat ob = match_type_in_context pat ob []

let fast_ty_eq (ty1 : hol_type) (ty2 : hol_type) = pointer_eq (ty1, ty2)

let rec compare (ty1, ty2) =
  if fast_ty_eq ty1 ty2 then EQUAL
  else
    match (ty1, ty2) with
    | (Tyv s1, Tyv s2) -> string_compare (s1, s2)
    | (Tyv _, _) -> LESS
    | (Tyapp _, Tyv _) -> GREATER
    | (Tyapp ((c1, _), a1), Tyapp ((c2, _), a2)) -> (
        match KernelSig.id_compare (c1, c2) with
        | EQUAL -> list_compare compare (a1, a2)
        | other -> other)
