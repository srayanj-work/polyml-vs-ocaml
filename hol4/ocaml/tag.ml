(* tag.ml -- port of vendor/HOL/src/prekernel/Tag.sml (no printing). *)

open Portable
open Feedback
open Dep

let eRR = mk_HOL_ERR "Tag"

type tag = TAG of dep * string list * string Nonce.t list

let oracles_of (TAG (_, o, _)) = o
let axioms_of (TAG (_, _, a)) = a
let dep_of (TAG (d, _, _)) = d
let set_dep d (TAG (_, o, a)) = TAG (d, o, a)

let empty_tag = TAG (empty_dep, [], [])
let ax_tag r = TAG (empty_dep, [], [ r ])

let isEmpty tg = oracles_of tg = [] && axioms_of tg = []
let isDisk tg = oracles_of tg = [ "DISK_THM" ] && axioms_of tg = []

let is_print c = c >= ' ' && c <= '~'

let read s =
  if String.for_all is_print s then TAG (empty_dep, [ s ], [])
  else raise (eRR "read" (Lib.quote s ^ " has unprintable characters"))

(* Lib.union on axiom nonces: SML equality on refs is pointer equality. *)
let merge_axiom a b = Lib.union ( == ) a b

let rec merge_oracle t1 t2 =
  match (t1, t2) with
  | (t1, []) -> t1
  | ([], t2) -> t2
  | ((["DISK_THM"] as t), ["DISK_THM"]) -> t
  | ((s0 :: rst0 as l0), (s1 :: rst1 as l1)) -> (
      match string_compare (s0, s1) with
      | LESS -> s0 :: merge_oracle rst0 l1
      | GREATER -> s1 :: merge_oracle l0 rst1
      | EQUAL -> s0 :: merge_oracle rst0 rst1)

let merge (TAG (d1, o1, ax1)) (TAG (d2, o2, ax2)) =
  TAG (merge_dep d1 d2, merge_oracle o1 o2, merge_axiom ax1 ax2)
