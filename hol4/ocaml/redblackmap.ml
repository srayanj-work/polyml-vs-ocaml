(* redblackmap.ml -- port of vendor/HOL/src/portableML/Redblackmap.sml
   (SML/NJ red-black maps), the operations Term.sml uses. *)

open Portable

type 'key compare = 'key * 'key -> order

type color = R | B

type ('key, 'a) tree = E | T of (color * ('key, 'a) tree * 'key * 'a * ('key, 'a) tree)

type ('key, 'a) dict = MAP of (int * ('key, 'a) tree * 'key compare)

exception NotFound

let mkDict compare = MAP (0, E, compare)

let insert (MAP (nItems, m, compare), xk, x) =
  let nItems' = ref nItems in
  let rec ins = function
    | E -> nItems' := nItems + 1; T (R, E, xk, x, E)
    | T (color, a, yk, y, b) -> (
        match compare (xk, yk) with
        | LESS -> (
            match a with
            | T (R, c, zk, z, d) -> (
                match compare (xk, zk) with
                | LESS -> (
                    match ins c with
                    | T (R, e, wk, w, f) -> T (R, T (B, e, wk, w, f), zk, z, T (B, d, yk, y, b))
                    | c -> T (B, T (R, c, zk, z, d), yk, y, b))
                | EQUAL -> T (color, T (R, c, xk, x, d), yk, y, b)
                | GREATER -> (
                    match ins d with
                    | T (R, e, wk, w, f) -> T (R, T (B, c, zk, z, e), wk, w, T (B, f, yk, y, b))
                    | d -> T (B, T (R, c, zk, z, d), yk, y, b)))
            | _ -> T (B, ins a, yk, y, b))
        | EQUAL -> T (color, a, xk, x, b)
        | GREATER -> (
            match b with
            | T (R, c, zk, z, d) -> (
                match compare (xk, zk) with
                | LESS -> (
                    match ins c with
                    | T (R, e, wk, w, f) -> T (R, T (B, a, yk, y, e), wk, w, T (B, f, zk, z, d))
                    | c -> T (B, a, yk, y, T (R, c, zk, z, d)))
                | EQUAL -> T (color, a, yk, y, T (R, c, xk, x, d))
                | GREATER -> (
                    match ins d with
                    | T (R, e, wk, w, f) -> T (R, T (B, a, yk, y, c), zk, z, T (B, e, wk, w, f))
                    | d -> T (B, a, yk, y, T (R, c, zk, z, d))))
            | _ -> T (B, a, yk, y, ins b)))
  in
  match ins m with
  | E -> raise (Fail "cannot be empty here")
  | T (_, a, yk, y, b) -> MAP (!nItems', T (B, a, yk, y, b), compare)

let peek (MAP (_, t, compare), k) =
  let rec find' = function
    | E -> None
    | T (_, a, yk, y, b) -> (
        match compare (k, yk) with
        | LESS -> find' a
        | EQUAL -> Some y
        | GREATER -> find' b)
  in
  find' t

let numItems (MAP (n, _, _)) = n

let transform f =
  let rec mapf = function
    | E -> E
    | T (color, a, xk, x, b) ->
        let a' = mapf a in
        let x' = f x in
        T (color, a', xk, x', mapf b)
  in
  fun (MAP (n, m, compare)) -> MAP (n, mapf m, compare)
