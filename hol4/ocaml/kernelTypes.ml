(* kernelTypes.ml -- port of vendor/HOL/src/0/KernelTypes.sml. *)

type tmconst = Type_dtype.id * Type_dtype.holty

type term =
  | Fv of string * Type_dtype.hol_type
  | Bv of int
  | Const of tmconst
  | Comb of term * term
  | Abs of term * term
  | Clos of term Subst.subs * term

(* SML (=) on terms and substitutions as Poly/ML compiles it: pointer
   equality first, then constructor and fields (see Type_dtype). *)
let rec eq_term (a : term) (b : term) =
  a == b
  ||
  match (a, b) with
  | (Fv (s1, t1), Fv (s2, t2)) -> String.equal s1 s2 && Type_dtype.eq_hol_type t1 t2
  | (Bv i, Bv j) -> i = j
  | (Const (c1, h1), Const (c2, h2)) -> KernelSig.eq_kernelid c1 c2 && Type_dtype.eq_holty h1 h2
  | (Comb (f1, x1), Comb (f2, x2)) -> eq_term f1 f2 && eq_term x1 x2
  | (Abs (v1, b1), Abs (v2, b2)) -> eq_term v1 v2 && eq_term b1 b2
  | (Clos (e1, b1), Clos (e2, b2)) -> eq_subs e1 e2 && eq_term b1 b2
  | _ -> false

and eq_subs (a : term Subst.subs) (b : term Subst.subs) =
  a == b
  ||
  match (a, b) with
  | (Subst.Id, Subst.Id) -> true
  | (Subst.Cons (s1, x1), Subst.Cons (s2, x2)) -> eq_subs s1 s2 && eq_term x1 x2
  | (Subst.Shift (k1, s1), Subst.Shift (k2, s2)) -> k1 = k2 && eq_subs s1 s2
  | (Subst.Lift (k1, s1), Subst.Lift (k2, s2)) -> k1 = k2 && eq_subs s1 s2
  | _ -> false

type thm = THM of Tag.tag * term Holset.set * term
