(* listsort.ml -- port of vendor/HOL/tools-poly/poly/Listsort.sml
   (smooth applicative merge sort). *)

open Portable

let sort ordr xs =
  match xs with
  | [] -> []
  | [ _ ] -> xs
  | [ x1; x2 ] -> ( match ordr (x1, x2) with GREATER -> [ x2; x1 ] | _ -> xs)
  | xs ->
      let rec merge xs ys =
        match (xs, ys) with
        | ([], ys) -> ys
        | (xs, []) -> xs
        | (x :: xs', y :: ys') ->
            if ordr (x, y) <> GREATER then x :: merge xs' ys
            else y :: merge xs ys'
      in
      let rec mergepairs l1 ls k =
        match ls with
        | [] -> [ l1 ]
        | l2 :: lr ->
            if k mod 2 = 1 then l1 :: ls else mergepairs (merge l1 l2) lr (k / 2)
      in
      let rec nextrun run xs =
        match xs with
        | [] -> (run, [])
        | x :: xr -> if ordr (x, List.hd run) = LESS then (run, xs) else nextrun (x :: run) xr
      in
      let rec sorting xs ls r =
        match xs with
        | [] -> List.hd (mergepairs [] ls 0)
        | x :: xs ->
            let (revrun, tail) = nextrun [ x ] xs in
            sorting tail (mergepairs (List.rev revrun) ls (r + 1)) (r + 1)
      in
      sorting xs [] 0
