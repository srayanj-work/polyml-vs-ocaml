(* subst.ml -- port of vendor/HOL/src/0/Subst.sml: explicit substitutions
   (Bruno Barras).  See the SML file for the invariants. *)

type 'a subs = Id | Cons of 'a subs * 'a | Shift of int * 'a subs | Lift of int * 'a subs

let id = Id

let cons (s, x) = Cons (s, x)

let rec shift = function
  | (0, s) -> s
  | (k, Shift (k', s)) -> shift (k + k', s)
  | (k, s) -> Shift (k, s)

let rec lift = function
  | (0, s) -> s
  | (_, Id) -> Id
  | (k, Lift (k', s)) -> lift (k + k', s)
  | (k, s) -> Lift (k, s)

let is_id = function Id -> true | _ -> false

let exp_rel (subs, db) =
  let rec exp = function
    | (lams, Id, n) -> (lams + n, None)
    | (lams, Cons (_, x), 0) -> (lams, Some x)
    | (lams, Cons (s, _), n) -> exp (lams, s, n - 1)
    | (lams, Shift (k, s), n) -> exp (lams + k, s, n)
    | (lams, Lift (k, s), n) -> if n < k then (lams + n, None) else exp (lams + k, s, n - k)
  in
  exp (0, subs, db)

let comp mk_cl =
  let rec o = function
    | (Id, s') -> s'
    | (s, Id) -> s
    | (Shift (k, s), s') -> shift (k, o (s, s'))
    | (s, Cons (s', x)) ->
        let a = o (s, s') in
        Cons (a, mk_cl (s, x))
    | (Cons (s, _), Shift (k, s')) -> o (s, shift (k - 1, s'))
    | (Cons (s, x), Lift (k, s')) -> Cons (o (s, lift (k - 1, s')), x)
    | (Lift (k, s), Shift (k', s')) ->
        if k < k' then shift (k, o (s, shift (k' - k, s'))) else shift (k', o (lift (k - k', s), s'))
    | (Lift (k, s), Lift (k', s')) ->
        if k < k' then lift (k, o (s, lift (k' - k, s'))) else lift (k', o (lift (k - k', s), s'))
  in
  o
