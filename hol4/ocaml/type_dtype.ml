(* type_dtype.ml -- port of vendor/HOL/src/prekernel/Type_dtype.sml. *)

type id = KernelSig.kernelid

type tyconst = id * int

type hol_type = Tyv of string | Tyapp of tyconst * hol_type list

type holty = GRND of hol_type | POLY of hol_type

let to_hol_type = function GRND ty -> ty | POLY ty -> ty

(* SML (=) on these datatypes, as Poly/ML compiles it: a pointer-equality
   test first (the types have several constructors), then the fields. *)
let rec eq_hol_type (a : hol_type) (b : hol_type) =
  a == b
  ||
  match (a, b) with
  | (Tyv s1, Tyv s2) -> String.equal s1 s2
  | (Tyapp ((c1, n1), a1), Tyapp ((c2, n2), a2)) ->
      KernelSig.eq_kernelid c1 c2 && n1 = n2 && eq_hol_types a1 a2
  | _ -> false

and eq_hol_types l1 l2 =
  l1 == l2
  ||
  match (l1, l2) with
  | ([], []) -> true
  | (x :: r1, y :: r2) -> eq_hol_type x y && eq_hol_types r1 r2
  | _ -> false

let eq_tyconst ((c1, n1) : tyconst) ((c2, n2) : tyconst) =
  KernelSig.eq_kernelid c1 c2 && n1 = n2

let eq_holty (a : holty) (b : holty) =
  a == b
  ||
  match (a, b) with
  | (GRND t1, GRND t2) -> eq_hol_type t1 t2
  | (POLY t1, POLY t2) -> eq_hol_type t1 t2
  | _ -> false
