(* lib.ml -- port of vendor/HOL/src/prekernel/Lib.sml (the parts the kernel
   uses).  Like the SML structure, it re-exports Portable. *)

include Portable
open Feedback

let eRR = mk_HOL_ERR "Lib"

let map2 f l1 l2 =
  let rec mp2 a b l =
    match (a, b) with
    | ([], []) -> List.rev l
    | (a1 :: rst1, a2 :: rst2) -> mp2 rst1 rst2 (f a1 a2 :: l)
    | _ -> raise (eRR "map2" "different length lists")
  in
  mp2 l1 l2 []
