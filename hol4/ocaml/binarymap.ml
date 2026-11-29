(* binarymap.ml -- port of vendor/HOL/tools-poly/poly/Binarymap.sml
   (Adams' weight-balanced trees), the operations Term.subst uses. *)

open Portable

exception NotFound

let wt (i : int) = 3 * i

type ('key, 'a) dict = DICT of ('key * 'key -> order) * ('key, 'a) tree

and ('key, 'a) tree =
  | E
  | T of { key : 'key; value : 'a; cnt : int; left : ('key, 'a) tree; right : ('key, 'a) tree }

let treeSize = function E -> 0 | T { cnt; _ } -> cnt

let numItems (DICT (_, t)) = treeSize t

let n (k, v, l, r) =
  match (l, r) with
  | (E, E) -> T { key = k; value = v; cnt = 1; left = E; right = E }
  | (E, (T n as r)) -> T { key = k; value = v; cnt = 1 + n.cnt; left = E; right = r }
  | ((T n as l), E) -> T { key = k; value = v; cnt = 1 + n.cnt; left = l; right = E }
  | ((T n as l), (T n' as r)) ->
      T { key = k; value = v; cnt = 1 + n.cnt + n'.cnt; left = l; right = r }

let single_L = function
  | (a, av, x, T { key = b; value = bv; left = y; right = z; _ }) -> n (b, bv, n (a, av, x, y), z)
  | _ -> raise (Match_failure ("Binarymap.single_L", 0, 0))

let single_R = function
  | (b, bv, T { key = a; value = av; left = x; right = y; _ }, z) -> n (a, av, x, n (b, bv, y, z))
  | _ -> raise (Match_failure ("Binarymap.single_R", 0, 0))

let double_L = function
  | (a, av, w, T { key = c; value = cv; left = T { key = b; value = bv; left = x; right = y; _ }; right = z; _ }) ->
      n (b, bv, n (a, av, w, x), n (c, cv, y, z))
  | _ -> raise (Match_failure ("Binarymap.double_L", 0, 0))

let double_R = function
  | (c, cv, T { key = a; value = av; left = w; right = T { key = b; value = bv; left = x; right = y; _ }; _ }, z) ->
      n (b, bv, n (a, av, w, x), n (c, cv, y, z))
  | _ -> raise (Match_failure ("Binarymap.double_R", 0, 0))

let t' p =
  match p with
  | (k, v, E, E) -> T { key = k; value = v; cnt = 1; left = E; right = E }
  | (k, v, E, (T { right = E; left = E; _ } as r)) -> T { key = k; value = v; cnt = 2; left = E; right = r }
  | (k, v, (T { right = E; left = E; _ } as l), E) -> T { key = k; value = v; cnt = 2; left = l; right = E }
  | (_, _, E, T { left = T _; right = E; _ }) -> double_L p
  | (_, _, T { left = E; right = T _; _ }, E) -> double_R p
  | (_, _, E, T { left = T { cnt = ln; _ }; right = T { cnt = rn; _ }; _ }) ->
      if ln < rn then single_L p else double_L p
  | (_, _, T { left = T { cnt = ln; _ }; right = T { cnt = rn; _ }; _ }, E) ->
      if ln > rn then single_R p else double_R p
  | (_, _, E, T { left = E; _ }) -> single_L p
  | (_, _, T { right = E; _ }, E) -> single_R p
  | (k, v, (T { cnt = ln; left = ll; right = lr; _ } as l), (T { cnt = rn; left = rl; right = rr; _ } as r)) ->
      if rn >= wt ln then
        let rln = treeSize rl in
        let rrn = treeSize rr in
        if rln < rrn then single_L p else double_L p
      else if ln >= wt rn then
        let lln = treeSize ll in
        let lrn = treeSize lr in
        if lrn < lln then single_R p else double_R p
      else T { key = k; value = v; cnt = ln + rn + 1; left = l; right = r }

let mkDict cmpKey = DICT (cmpKey, E)

let insert (DICT (cmpKey, t), x, v) =
  let rec ins = function
    | E -> T { key = x; value = v; cnt = 1; left = E; right = E }
    | T set -> (
        match cmpKey (set.key, x) with
        | GREATER -> t' (set.key, set.value, ins set.left, set.right)
        | LESS -> t' (set.key, set.value, set.left, ins set.right)
        | _ -> T { key = x; value = v; left = set.left; right = set.right; cnt = set.cnt })
  in
  DICT (cmpKey, ins t)

let find (DICT (cmpKey, t), x) =
  let rec mem = function
    | E -> raise NotFound
    | T n -> (
        match cmpKey (x, n.key) with
        | GREATER -> mem n.right
        | LESS -> mem n.left
        | _ -> n.value)
  in
  mem t

let peek arg = try Some (find arg) with NotFound -> None
