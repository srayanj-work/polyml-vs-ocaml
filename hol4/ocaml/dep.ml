(* dep.ml -- port of vendor/HOL/src/prekernel/Dep.sml (no printing). *)

open Portable
open Feedback

let eRR = mk_HOL_ERR "Dep"

type depid = string * int

type dep =
  | DEP_SAVED of depid * (string * int list) list
  | DEP_UNSAVED of (string * int list) list

let empty_dep = DEP_UNSAVED []

let transfer_thydepl d =
  match d with DEP_SAVED ((thy, n), _thydl) -> [ (thy, [ n ]) ] | DEP_UNSAVED thydl -> thydl

let rec merge_intl nl1 nl2 =
  match (nl1, nl2) with
  | ([], _) -> nl2
  | (_, []) -> nl1
  | (n1 :: m1, n2 :: m2) -> (
      match int_compare (n1, n2) with
      | LESS -> n1 :: merge_intl m1 nl2
      | GREATER -> n2 :: merge_intl nl1 m2
      | EQUAL -> n1 :: merge_intl m1 m2)

let rec merge_thydepl thydl1 thydl2 =
  match (thydl1, thydl2) with
  | ([], _) -> thydl2
  | (_, []) -> thydl1
  | ((thy1, nl1) :: m1, (thy2, nl2) :: m2) -> (
      match string_compare (thy1, thy2) with
      | LESS -> (thy1, nl1) :: merge_thydepl m1 thydl2
      | GREATER -> (thy2, nl2) :: merge_thydepl thydl1 m2
      | EQUAL -> (thy1, merge_intl nl1 nl2) :: merge_thydepl m1 m2)

let merge_dep d1 d2 =
  let (thydl1, thydl2) = (transfer_thydepl d1, transfer_thydepl d2) in
  DEP_UNSAVED (merge_thydepl thydl1 thydl2)

let read_dep (did, l) = DEP_SAVED (did, l)
