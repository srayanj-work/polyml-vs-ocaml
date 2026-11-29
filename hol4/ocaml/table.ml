(* table.ml -- port of vendor/HOL/src/portableML/Table.sml (Isabelle's
   generic tables: balanced 2-3 trees), the operations KernelSig and
   PFTReplay use.  Symtab is Table over strings (symtab.ml). *)

open Portable

module type KEY = sig
  type key
  val ord : key * key -> order
end

module Make (Key : KEY) = struct
  type key = Key.key

  exception DUP of key

  let is_equal = function EQUAL -> true | _ -> false

  let the = function Some x -> x | None -> raise (Fail "Option")

  type 'a table =
    | Empty
    | Leaf1 of (key * 'a)
    | Leaf2 of key * 'a * key * 'a
    | Leaf3 of key * 'a * key * 'a * key * 'a
    | Branch2 of 'a table * (key * 'a) * 'a table
    | Branch3 of 'a table * (key * 'a) * 'a table * (key * 'a) * 'a table
    | Size of int * 'a table

  let rec make2 = function
    | (Empty, e, Empty) -> Leaf1 e
    | (Branch2 (Empty, e1, Empty), e2, right) -> make2 (Leaf1 e1, e2, right)
    | (left, e1, Branch2 (Empty, e2, Empty)) -> make2 (left, e1, Leaf1 e2)
    | (Branch3 (Empty, (k1, x1), Empty, (k2, x2), Empty), e3, right) ->
        make2 (Leaf2 (k1, x1, k2, x2), e3, right)
    | (left, e1, Branch3 (Empty, (k2, x2), Empty, (k3, x3), Empty)) ->
        make2 (left, e1, Leaf2 (k2, x2, k3, x3))
    | (Leaf1 (k1, x1), (k2, x2), Empty) -> Leaf2 (k1, x1, k2, x2)
    | (Empty, (k1, x1), Leaf1 (k2, x2)) -> Leaf2 (k1, x1, k2, x2)
    | (Leaf1 (k1, x1), (k2, x2), Leaf1 (k3, x3)) -> Leaf3 (k1, x1, k2, x2, k3, x3)
    | (Leaf2 (k1, x1, k2, x2), (k3, x3), Empty) -> Leaf3 (k1, x1, k2, x2, k3, x3)
    | (Empty, (k1, x1), Leaf2 (k2, x2, k3, x3)) -> Leaf3 (k1, x1, k2, x2, k3, x3)
    | (a, b, c) -> Branch2 (a, b, c)

  let rec make3 = function
    | (Empty, (k1, x1), Empty, (k2, x2), Empty) -> Leaf2 (k1, x1, k2, x2)
    | (Branch2 (Empty, e1, Empty), e2, mid, e3, right) -> make3 (Leaf1 e1, e2, mid, e3, right)
    | (left, e1, Branch2 (Empty, e2, Empty), e3, right) -> make3 (left, e1, Leaf1 e2, e3, right)
    | (left, e1, mid, e2, Branch2 (Empty, e3, Empty)) -> make3 (left, e1, mid, e2, Leaf1 e3)
    | (Leaf1 (k1, x1), (k2, x2), Empty, (k3, x3), Empty) -> Leaf3 (k1, x1, k2, x2, k3, x3)
    | (Empty, (k1, x1), Leaf1 (k2, x2), (k3, x3), Empty) -> Leaf3 (k1, x1, k2, x2, k3, x3)
    | (Empty, (k1, x1), Empty, (k2, x2), Leaf1 (k3, x3)) -> Leaf3 (k1, x1, k2, x2, k3, x3)
    | (a, b, c, d, e) -> Branch3 (a, b, c, d, e)

  let unmake = function
    | Leaf1 e -> Branch2 (Empty, e, Empty)
    | Leaf2 (k1, x1, k2, x2) -> Branch3 (Empty, (k1, x1), Empty, (k2, x2), Empty)
    | Leaf3 (k1, x1, k2, x2, k3, x3) ->
        Branch2 (Branch2 (Empty, (k1, x1), Empty), (k2, x2), Branch2 (Empty, (k3, x3), Empty))
    | Size (_, arg) -> arg
    | arg -> arg

  let rec count t n =
    match t with
    | Empty -> n
    | Leaf1 _ -> n + 1
    | Leaf2 _ -> n + 2
    | Leaf3 _ -> n + 3
    | Branch2 (left, _, right) -> count right (count left (n + 1))
    | Branch3 (left, _, mid, _, right) -> count right (count mid (count left (n + 2)))
    | Size (m, _) -> m + n

  let box = function Branch2 _ -> 1 | Branch3 _ -> 1 | _ -> 0

  let rec bound arg b =
    if b > 0 then
      match arg with
      | Branch2 (left, _, right) -> bound right (bound left (b - box left - box right))
      | Branch3 (left, _, mid, _, right) ->
          bound right (bound mid (bound left (b - box left - box mid - box right)))
      | _ -> b
    else b

  let size arg = count arg 0
  let make_size m arg = if bound arg 3 <= 0 then Size (m, arg) else arg

  let empty = Empty

  let build (f : 'a table -> 'a table) = f empty

  let fold_table f =
    let rec fold t a =
      match t with
      | Empty -> a
      | Leaf1 e -> f e a
      | Leaf2 (k1, x1, k2, x2) -> f (k2, x2) (f (k1, x1) a)
      | Leaf3 (k1, x1, k2, x2, k3, x3) -> f (k3, x3) (f (k2, x2) (f (k1, x1) a))
      | Branch2 (left, e, right) -> fold right (f e (fold left a))
      | Branch3 (left, e1, mid, e2, right) -> fold right (f e2 (fold mid (f e1 (fold left a))))
      | Size (_, arg) -> fold arg a
    in
    fold

  let fold_rev_table f =
    let rec fold_rev t a =
      match t with
      | Empty -> a
      | Leaf1 e -> f e a
      | Leaf2 (k1, x1, k2, x2) -> f (k1, x1) (f (k2, x2) a)
      | Leaf3 (k1, x1, k2, x2, k3, x3) -> f (k1, x1) (f (k2, x2) (f (k3, x3) a))
      | Branch2 (left, e, right) -> fold_rev left (f e (fold_rev right a))
      | Branch3 (left, e1, mid, e2, right) ->
          fold_rev left (f e1 (fold_rev mid (f e2 (fold_rev right a))))
      | Size (_, arg) -> fold_rev arg a
    in
    fold_rev

  let lbuild (f : 'a list -> 'a list) = f []
  let dest tab = lbuild (fold_rev_table cons tab)

  let lookup tab key =
    let key_ord k = Key.ord (key, k) in
    let key_eq k = is_equal (key_ord k) in
    let rec look = function
      | Empty -> None
      | Leaf1 (k, x) -> if key_ord k = EQUAL then Some x else None
      | Leaf2 (k1, x1, k2, x2) -> (
          match key_ord k1 with
          | LESS -> None
          | EQUAL -> Some x1
          | GREATER -> if key_eq k2 then Some x2 else None)
      | Leaf3 (k1, x1, k2, x2, k3, x3) -> (
          match key_ord k2 with
          | LESS -> if key_eq k1 then Some x1 else None
          | EQUAL -> Some x2
          | GREATER -> if key_eq k3 then Some x3 else None)
      | Branch2 (left, (k, x), right) -> (
          match key_ord k with LESS -> look left | EQUAL -> Some x | GREATER -> look right)
      | Branch3 (left, (k1, x1), mid, (k2, x2), right) -> (
          match key_ord k1 with
          | LESS -> look left
          | EQUAL -> Some x1
          | GREATER -> (
              match key_ord k2 with LESS -> look mid | EQUAL -> Some x2 | GREATER -> look right))
      | Size (_, arg) -> look arg
    in
    look tab

  let defined tab key =
    let key_ord k = Key.ord (key, k) in
    let key_eq k = is_equal (key_ord k) in
    let rec def = function
      | Empty -> false
      | Leaf1 (k, _) -> key_eq k
      | Leaf2 (k1, _, k2, _) -> (
          match key_ord k1 with LESS -> false | EQUAL -> true | GREATER -> key_eq k2)
      | Leaf3 (k1, _, k2, _, k3, _) -> (
          match key_ord k2 with LESS -> key_eq k1 | EQUAL -> true | GREATER -> key_eq k3)
      | Branch2 (left, (k, _), right) -> (
          match key_ord k with LESS -> def left | EQUAL -> true | GREATER -> def right)
      | Branch3 (left, (k1, _), mid, (k2, _), right) -> (
          match key_ord k1 with
          | LESS -> def left
          | EQUAL -> true
          | GREATER -> (
              match key_ord k2 with LESS -> def mid | EQUAL -> true | GREATER -> def right))
      | Size (_, arg) -> def arg
    in
    def tab

  type 'a growth = Stay of 'a table | Sprout of 'a table * (key * 'a) * 'a table

  exception SAME

  let modify key f tab =
    try
      let key_ord k = Key.ord (key, k) in
      let inc = ref 0 in
      let insert () =
        let r = f None in
        incr inc;
        r
      in
      let update x = f (Some x) in
      let rec modfy t =
        match t with
        | Empty -> Sprout (Empty, (key, insert ()), Empty)
        | Leaf1 _ -> modfy (unmake t)
        | Leaf2 _ -> modfy (unmake t)
        | Leaf3 _ -> modfy (unmake t)
        | Branch2 (left, ((k, x) as p), right) -> (
            match key_ord k with
            | LESS -> (
                match modfy left with
                | Stay left' -> Stay (make2 (left', p, right))
                | Sprout (left1, q, left2) -> Stay (make3 (left1, q, left2, p, right)))
            | EQUAL -> Stay (make2 (left, (k, update x), right))
            | GREATER -> (
                match modfy right with
                | Stay right' -> Stay (make2 (left, p, right'))
                | Sprout (right1, q, right2) -> Stay (make3 (left, p, right1, q, right2))))
        | Branch3 (left, ((k1, x1) as p1), mid, ((k2, x2) as p2), right) -> (
            match key_ord k1 with
            | LESS -> (
                match modfy left with
                | Stay left' -> Stay (make3 (left', p1, mid, p2, right))
                | Sprout (left1, q, left2) ->
                    Sprout (make2 (left1, q, left2), p1, make2 (mid, p2, right)))
            | EQUAL -> Stay (make3 (left, (k1, update x1), mid, p2, right))
            | GREATER -> (
                match key_ord k2 with
                | LESS -> (
                    match modfy mid with
                    | Stay mid' -> Stay (make3 (left, p1, mid', p2, right))
                    | Sprout (mid1, q, mid2) ->
                        Sprout (make2 (left, p1, mid1), q, make2 (mid2, p2, right)))
                | EQUAL -> Stay (make3 (left, p1, mid, (k2, update x2), right))
                | GREATER -> (
                    match modfy right with
                    | Stay right' -> Stay (make3 (left, p1, mid, p2, right'))
                    | Sprout (right1, q, right2) ->
                        Sprout (make2 (left, p1, mid), p2, make2 (right1, q, right2)))))
        | Size (_, arg) -> modfy arg
      in
      let tab' =
        match tab with
        | Empty -> Leaf1 (key, insert ())
        | Leaf1 (k, x) -> (
            match key_ord k with
            | LESS -> Leaf2 (key, insert (), k, x)
            | EQUAL -> Leaf1 (k, update x)
            | GREATER -> Leaf2 (k, x, key, insert ()))
        | Leaf2 (k1, x1, k2, x2) -> (
            match key_ord k1 with
            | LESS -> Leaf3 (key, insert (), k1, x1, k2, x2)
            | EQUAL -> Leaf2 (k1, update x1, k2, x2)
            | GREATER -> (
                match key_ord k2 with
                | LESS -> Leaf3 (k1, x1, key, insert (), k2, x2)
                | EQUAL -> Leaf2 (k1, x1, k2, update x2)
                | GREATER -> Leaf3 (k1, x1, k2, x2, key, insert ())))
        | _ -> ( match modfy tab with Stay tab' -> tab' | Sprout (a, b, c) -> make2 (a, b, c))
      in
      make_size (size tab + !inc) tab'
    with SAME -> tab

  let update (key, x) tab = modify key (fun _ -> x) tab
  let update_new (key, x) tab =
    modify key (function None -> x | Some _ -> raise (DUP key)) tab
  let map_entry key f = modify key (function None -> raise SAME | Some x -> f x)
  let map_default (key, x) f = modify key (function None -> f x | Some y -> f y)

  exception UNDEF of key

  let compare k e =
    match (k, e) with None, _ -> LESS | Some k1, (k2, _) -> Key.ord (k1, k2)

  let if_equal ord x y = if is_equal ord then x else y

  let rec del k t =
    match (k, t) with
    | (Some k, Empty) -> raise (UNDEF k)
    | (None, Empty) -> raise (Match_failure ("Table.del", 0, 0))
    | (None, Leaf1 p) -> (p, (true, Empty))
    | (None, Leaf2 (k1, x1, k2, x2)) -> ((k1, x1), (false, Leaf1 (k2, x2)))
    | (k, Leaf1 p) -> (
        match compare k p with EQUAL -> (p, (true, Empty)) | _ -> raise (UNDEF (the k)))
    | (k, Leaf2 (k1, x1, k2, x2)) -> (
        match compare k (k1, x1) with
        | EQUAL -> ((k1, x1), (false, Leaf1 (k2, x2)))
        | _ -> (
            match compare k (k2, x2) with
            | EQUAL -> ((k2, x2), (false, Leaf1 (k1, x1)))
            | _ -> raise (UNDEF (the k))))
    | (k, Leaf3 (k1, x1, k2, x2, k3, x3)) ->
        del k (Branch2 (Leaf1 (k1, x1), (k2, x2), Leaf1 (k3, x3)))
    | (k, Branch2 (l, p, r)) -> (
        match compare k p with
        | LESS -> (
            match del k l with
            | (p', (false, l')) -> (p', (false, make2 (l', p, r)))
            | (p', (true, l')) ->
                ( p',
                  match unmake r with
                  | Branch2 (rl, rp, rr) -> (true, make3 (l', p, rl, rp, rr))
                  | Branch3 (rl, rp, rm, rq, rr) ->
                      (false, make2 (make2 (l', p, rl), rp, make2 (rm, rq, rr)))
                  | _ -> raise (Match_failure ("Table.del", 0, 0)) ))
        | ord -> (
            match del (if_equal ord None k) r with
            | (p', (false, r')) -> (p', (false, make2 (l, if_equal ord p' p, r')))
            | (p', (true, r')) ->
                ( p',
                  match unmake l with
                  | Branch2 (ll, lp, lr) -> (true, make3 (ll, lp, lr, if_equal ord p' p, r'))
                  | Branch3 (ll, lp, lm, lq, lr) ->
                      (false, make2 (make2 (ll, lp, lm), lq, make2 (lr, if_equal ord p' p, r')))
                  | _ -> raise (Match_failure ("Table.del", 0, 0)) )))
    | (k, Branch3 (l, p, m, q, r)) -> (
        match compare k q with
        | LESS -> (
            match compare k p with
            | LESS -> (
                match del k l with
                | (p', (false, l')) -> (p', (false, make3 (l', p, m, q, r)))
                | (p', (true, l')) ->
                    ( p',
                      ( false,
                        match (unmake m, unmake r) with
                        | (Branch2 (ml, mp, mr), Branch2 _) -> make2 (make3 (l', p, ml, mp, mr), q, r)
                        | (Branch3 (ml, mp, mm, mq, mr), _) ->
                            make3 (make2 (l', p, ml), mp, make2 (mm, mq, mr), q, r)
                        | (Branch2 (ml, mp, mr), Branch3 (rl, rp, rm, rq, rr)) ->
                            make3 (make2 (l', p, ml), mp, make2 (mr, q, rl), rp, make2 (rm, rq, rr))
                        | _ -> raise (Match_failure ("Table.del", 0, 0)) ) ))
            | ord -> (
                match del (if_equal ord None k) m with
                | (p', (false, m')) -> (p', (false, make3 (l, if_equal ord p' p, m', q, r)))
                | (p', (true, m')) ->
                    ( p',
                      ( false,
                        match (unmake l, unmake r) with
                        | (Branch2 (ll, lp, lr), Branch2 _) ->
                            make2 (make3 (ll, lp, lr, if_equal ord p' p, m'), q, r)
                        | (Branch3 (ll, lp, lm, lq, lr), _) ->
                            make3 (make2 (ll, lp, lm), lq, make2 (lr, if_equal ord p' p, m'), q, r)
                        | (_, Branch3 (rl, rp, rm, rq, rr)) ->
                            make3 (l, if_equal ord p' p, make2 (m', q, rl), rp, make2 (rm, rq, rr))
                        | _ -> raise (Match_failure ("Table.del", 0, 0)) ) )))
        | ord -> (
            match del (if_equal ord None k) r with
            | (q', (false, r')) -> (q', (false, make3 (l, p, m, if_equal ord q' q, r')))
            | (q', (true, r')) ->
                ( q',
                  ( false,
                    match (unmake l, unmake m) with
                    | (Branch2 _, Branch2 (ml, mp, mr)) ->
                        make2 (l, p, make3 (ml, mp, mr, if_equal ord q' q, r'))
                    | (_, Branch3 (ml, mp, mm, mq, mr)) ->
                        make3 (l, p, make2 (ml, mp, mm), mq, make2 (mr, if_equal ord q' q, r'))
                    | (Branch3 (ll, lp, lm, lq, lr), Branch2 (ml, mp, mr)) ->
                        make3 (make2 (ll, lp, lm), lq, make2 (lr, p, ml), mp,
                          make2 (mr, if_equal ord q' q, r'))
                    | _ -> raise (Match_failure ("Table.del", 0, 0)) ) )))
    | (k, Size (_, arg)) -> del k arg

  let delete key tab = make_size (size tab - 1) (snd (snd (del (Some key) tab)))

  let make entries = build (Portable.foldl' update_new entries)

  let modify_list key f =
    modify key (fun arg ->
        let xs = the_default [] arg in
        let ys = f xs in
        if pointer_eq (xs, ys) then raise SAME else ys)

  let insert_list eq (key, x) = modify_list key (op_insert eq x)

  let remove_list eq (key, x) tab =
    try
      map_entry key
        (fun xs ->
          match op_remove eq x xs with
          | [] -> raise (UNDEF key)
          | ys -> if pointer_eq (xs, ys) then raise SAME else ys)
        tab
    with UNDEF _ -> delete key tab

  let fold = fold_table
end
