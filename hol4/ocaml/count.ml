(* count.ml -- port of vendor/HOL/src/prekernel/Count.sml.  Counting is off
   unless enabled (HOL4's default), so inc_count is one test of a ref; the
   per-rule counters themselves are not ported. *)

let counting = ref false

type rule =
  | Abs | Alpha | ApTerm | ApThm | Assume | Axiom | Beta | Ccontr | Choose
  | Compute | Conj | Conjunct1 | Conjunct2 | Definition | Disch | Disj1
  | Disj2 | DisjCases | Disk | EqImpRule | EqMp | Exists | Gen | GenAbs
  | Inst | InstType | MkComb | Mp | NotElim | NotIntro | Oracle | Refl
  | Spec | Subst | Sym | Trans

let inc_count (_r : rule) = if !counting then () else ()
