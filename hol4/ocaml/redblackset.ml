(* redblackset.ml -- port of vendor/HOL/src/portableML/Redblackset.sml
   (Okasaki red-black trees), the set type behind HOLset.  Only the
   operations HOL4's kernel uses are ported, with the same algorithms. *)

open Portable

type 'item tree =
  | LEAF
  | RED of 'item * 'item tree * 'item tree
  | BLACK of 'item * 'item tree * 'item tree

type 'item set = ('item * 'item -> order) * 'item tree * int

exception NotFound

let empty compare : 'a set = (compare, LEAF, 0)

let numItems ((_, _, n) : 'a set) = n

let singleton compare x : 'a set = (compare, BLACK (x, LEAF, LEAF), 1)

let isEmpty ((_, t, _) : 'a set) = match t with LEAF -> true | _ -> false

let member (((compare, tree, _n) : 'a set), elm) =
  let rec memShared x left right =
    match compare (elm, x) with
    | EQUAL -> true
    | LESS -> mem left
    | GREATER -> mem right
  and mem = function
    | LEAF -> false
    | RED (x, left, right) -> memShared x left right
    | BLACK (x, left, right) -> memShared x left right
  in
  mem tree

let lbalance z l d =
  match l with
  | RED (y, RED (x, a, b), c) -> RED (y, BLACK (x, a, b), BLACK (z, c, d))
  | RED (x, a, RED (y, b, c)) -> RED (y, BLACK (x, a, b), BLACK (z, c, d))
  | left -> BLACK (z, left, d)

let rbalance x a r =
  match r with
  | RED (y, b, RED (z, c, d)) -> RED (y, BLACK (x, a, b), BLACK (z, c, d))
  | RED (z, RED (y, b, c), d) -> RED (y, BLACK (x, a, b), BLACK (z, c, d))
  | right -> BLACK (x, a, right)

let lbal x (l, inc) r = (lbalance x l r, inc)
let rbal x l (r, inc) = (rbalance x l r, inc)
let rEDl (x, (l, inc), r) = (RED (x, l, r), inc)
let rEDr (x, l, (r, inc)) = (RED (x, l, r), inc)

let insert compare elm =
  let rec ins = function
    | LEAF -> (RED (elm, LEAF, LEAF), 1)
    | BLACK (x, left, right) -> (
        match compare (elm, x) with
        | LESS -> lbal x (ins left) right
        | GREATER -> rbal x left (ins right)
        | EQUAL -> (BLACK (elm, left, right), 0))
    | RED (x, left, right) -> (
        match compare (elm, x) with
        | LESS -> rEDl (x, ins left, right)
        | GREATER -> rEDr (x, left, ins right)
        | EQUAL -> (RED (elm, left, right), 0))
  in
  ins

let add (((compare, tree, n) : 'a set), elm) : 'a set =
  let (nt, inc) = insert compare elm tree in
  (compare, (match nt with RED (e, l, r) -> BLACK (e, l, r) | tree -> tree), n + inc)

let addList (set, xs) = List.fold_left (fun set x -> add (set, x)) set xs

let push tree stack = match tree with LEAF -> stack | tree -> tree :: stack

let pushNode left x right stack =
  left :: BLACK (x, LEAF, LEAF) :: push right stack

let rec getMin stack some none =
  match stack with
  | [] -> none
  | tree :: rest -> (
      match tree with
      | LEAF -> getMin rest some none
      | RED (x, LEAF, right) -> some x (push right rest)
      | BLACK (x, LEAF, right) -> some x (push right rest)
      | RED (x, left, right) -> getMin (pushNode left x right rest) some none
      | BLACK (x, left, right) -> getMin (pushNode left x right rest) some none)

let rec getMax stack some none =
  match stack with
  | [] -> none
  | tree :: rest -> (
      match tree with
      | LEAF -> getMax rest some none
      | RED (x, left, LEAF) -> some x (push left rest)
      | BLACK (x, left, LEAF) -> some x (push left rest)
      | RED (x, left, right) -> getMax (pushNode right x left rest) some none
      | BLACK (x, left, right) -> getMax (pushNode right x left rest) some none)

let fold get f e ((_compare, tree, _n) : 'a set) =
  let rec loop stack acc = get stack (fun x stack -> loop stack (f (x, acc))) acc in
  loop [ tree ] e

let foldl f s = fold getMin f s
let foldr f s = fold getMax f s

let listItems set = foldr (fun (x, l) -> x :: l) [] set

let appAll get f ((_compare, tree, _n) : 'a set) =
  let rec loop stack = get stack (fun x stack -> f x; loop stack) () in
  loop [ tree ]

let app f s = appAll getMin f s

let find (type a) (p : a -> bool) (set : a set) =
  let exception EXIT of a in
  let newp x = if p x then raise (EXIT x) else () in
  try app newp set; None with EXIT x -> Some x

type 'item digits =
  | ZERO
  | ONE of 'item * 'item tree * 'item digits
  | TWO of 'item * 'item tree * 'item * 'item tree * 'item digits

let rec incr x a = function
  | ZERO -> ONE (x, a, ZERO)
  | ONE (y, b, ds) -> TWO (x, a, y, b, ds)
  | TWO (y, b, x', a', ds) -> ONE (x, a, incr y (BLACK (x', a', b)) ds)

let insertMax (a, digits) = incr a LEAF digits

let rec build ds a =
  match ds with
  | ZERO -> a
  | ONE (x, a', ds) -> build ds (BLACK (x, a', a))
  | TWO (y, b, x, a', ds) -> build ds (BLACK (x, a', RED (y, b, a)))

let buildAll digits = build digits LEAF

let toInt digits =
  let rec loop ds power acc =
    match ds with
    | ZERO -> acc
    | ONE (_, _, rest) -> loop rest (2 * power) (power + acc)
    | TWO (_, _, _, _, rest) -> loop rest (2 * power) ((2 * power) + acc)
  in
  loop digits 1 0

let get stack = getMin stack (fun x stack -> Some (x, stack)) None

let rec insRest stack acc =
  getMin stack (fun x stack -> insRest stack (insertMax (x, acc))) acc

let actual_union (((compare, t1, _n1) as s1 : 'a set), ((_, t2, _n2) as s2 : 'a set)) : 'a set =
  let rec loop x y stack1 stack2 res =
    match compare (x, y) with
    | EQUAL -> (
        let res = insertMax (x, res) in
        let g1 = get stack1 in
        let g2 = get stack2 in
        match (g1, g2) with
        | (Some (x, s1), Some (y, s2)) -> loop x y s1 s2 res
        | (None, None) -> res
        | (Some _, _) -> insRest stack1 res
        | (_, Some _) -> insRest stack2 res)
    | LESS -> (
        let res = insertMax (x, res) in
        match get stack1 with
        | None -> insRest stack2 (insertMax (y, res))
        | Some (x, stack1) -> loop x y stack1 stack2 res)
    | GREATER -> (
        let res = insertMax (y, res) in
        match get stack2 with
        | None -> insRest stack1 (insertMax (x, res))
        | Some (y, stack2) -> loop x y stack1 stack2 res)
  in
  let g1 = get [ t1 ] in
  let g2 = get [ t2 ] in
  match (g1, g2) with
  | (Some (x, stack1), Some (y, stack2)) ->
      let digits = loop x y stack1 stack2 ZERO in
      (compare, buildAll digits, toInt digits)
  | (_, Some _) -> s2
  | _ -> s1

let ln2 = log 2.0

let union (s1, s2) =
  match (s1, s2) with
  | ((_, _, 0), s2) -> s2
  | (s1, (_, _, 0)) -> s1
  | ((_, _, n1), (_, _, n2)) ->
      let ((smin, nmin), (smax, nmax)) =
        if n1 < n2 then ((s1, float_of_int n1), (s2, float_of_int n2))
        else ((s2, float_of_int n2), (s1, float_of_int n1))
      in
      if log nmax /. ln2 *. nmin < nmin +. nmax then
        foldl (fun (x, res) -> add (res, x)) smax smin
      else actual_union (s1, s2)

let intersection (((compare, t1, _n1) : 'a set), ((_, t2, _n2) : 'a set)) : 'a set =
  let rec loop x y stack1 stack2 res =
    match compare (x, y) with
    | EQUAL -> (
        let res = insertMax (x, res) in
        let g1 = get stack1 in
        let g2 = get stack2 in
        match (g1, g2) with
        | (Some (x, s1), Some (y, s2)) -> loop x y s1 s2 res
        | _ -> res)
    | LESS -> (
        match get stack1 with
        | None -> res
        | Some (x, stack1) -> loop x y stack1 stack2 res)
    | GREATER -> (
        match get stack2 with
        | None -> res
        | Some (y, stack2) -> loop x y stack1 stack2 res)
  in
  let g1 = get [ t1 ] in
  let g2 = get [ t2 ] in
  match (g1, g2) with
  | (Some (x, stack1), Some (y, stack2)) ->
      let digits = loop x y stack1 stack2 ZERO in
      (compare, buildAll digits, toInt digits)
  | _ -> empty compare

exception RedBlackSetError

let sub1 = function BLACK (a, b, c) -> RED (a, b, c) | _ -> raise RedBlackSetError

let balleft y l c =
  match (l, c) with
  | (RED (x, a, b), c) -> RED (y, BLACK (x, a, b), c)
  | (bl, BLACK (y', a, b)) -> rbalance y bl (RED (y', a, b))
  | (bl, RED (z, BLACK (y', a, b), c)) ->
      RED (y', BLACK (y, bl, a), rbalance z b (sub1 c))
  | _ -> raise RedBlackSetError

let balright x a r =
  match (a, r) with
  | (a, RED (y, b, c)) -> RED (x, a, BLACK (y, b, c))
  | (BLACK (x', a, b), br) -> lbalance x (RED (x', a, b)) br
  | (RED (x', a, BLACK (y, b, c)), br) ->
      RED (y, lbalance x' (sub1 a) b, BLACK (x, c, br))
  | _ -> raise RedBlackSetError

let rec append l r =
  match (l, r) with
  | (LEAF, right) -> right
  | (left, LEAF) -> left
  | (RED (x, a, b), RED (y, c, d)) -> (
      match append b c with
      | RED (z, b, c) -> RED (z, RED (x, a, b), RED (y, c, d))
      | bc -> RED (x, a, RED (y, bc, d)))
  | (a, RED (x, b, c)) -> RED (x, append a b, c)
  | (RED (x, a, b), c) -> RED (x, a, append b c)
  | (BLACK (x, a, b), BLACK (y, c, d)) -> (
      match append b c with
      | RED (z, b, c) -> RED (z, BLACK (x, a, b), BLACK (y, c, d))
      | bc -> balleft x a (BLACK (y, bc, d)))

let delete (((compare, tree, n) : 'a set), x) : 'a set =
  let rec delShared y a b =
    match compare (x, y) with
    | EQUAL -> append a b
    | LESS -> (
        match a with BLACK _ -> balleft y (del a) b | _ -> RED (y, del a, b))
    | GREATER -> (
        match b with BLACK _ -> balright y a (del b) | _ -> RED (y, a, del b))
  and del = function
    | LEAF -> raise NotFound
    | RED (y, a, b) -> delShared y a b
    | BLACK (y, a, b) -> delShared y a b
  in
  (compare, (match del tree with RED (a, b, c) -> BLACK (a, b, c) | tree -> tree), n - 1)
