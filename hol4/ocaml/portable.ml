(* portable.ml -- port of vendor/HOL/src/portableML/Portable.sml (the parts
   the kernel and PFTReplay use) plus MLSYSPortable.pointer_eq and
   make_counter.  scripts/check-hol4-mirror.py checks the order of the
   ported definitions against the SML file.

   SML basis types that OCaml lacks are defined here so every later file can
   use them: order, the Fail and Subscript exceptions. *)

type order = LESS | EQUAL | GREATER

exception Fail of string
exception Subscript
exception Interrupt

(* SML Int.compare / String.compare take a pair, as here. *)
let int_compare ((a : int), (b : int)) =
  if a < b then LESS else if a > b then GREATER else EQUAL

(* Lexicographic on bytes, like OCaml's compare on strings. *)
let string_compare ((a : string), (b : string)) =
  let c = compare a b in
  if c < 0 then LESS else if c > 0 then GREATER else EQUAL

let assert_exn p x e = if p x then x else raise e
let with_exn f x e =
  try f x with Interrupt -> raise Interrupt | _ -> raise e

let int_to_string = string_of_int

let curry f x y = f (x, y)
let uncurry f (x, y) = f x y
(* SML infix ## *)
let cross f g (x, y) = (f x, g y)
let c f x y = f y x
let i x = x
let k x _ = x

let equal x y = x = y
let cons a l = a :: l
let pair x y = (x, y)
let fst (x, _) = x
let snd (_, y) = y

let can f x = try ignore (f x); true with Interrupt -> raise Interrupt | _ -> false
let total f x = try Some (f x) with Interrupt -> raise Interrupt | _ -> None
let partial e f x = match f x with Some y -> y | None -> raise e

let these = function Some x -> x | None -> []
let the_default d = function None -> d | Some x -> x

let all = List.for_all
let exists = List.exists

(* SML List.foldr / List.foldl, written out so evaluation order is SML's. *)
let rec itlist f l base_value =
  match l with [] -> base_value | x :: rest -> f x (itlist f rest base_value)
let foldr' = itlist

let rec rev_itlist f l base_value =
  match l with [] -> base_value | x :: rest -> rev_itlist f rest (f x base_value)
let foldl' = rev_itlist

(* separate s [x1, ..., xn] = [x1, s, x2, s, ..., s, xn] *)
let rec separate s = function
  | [] -> []
  | [ x ] -> [ x ]
  | x :: rest -> x :: s :: separate s rest

let list_compare cfn =
  let rec comp = function
    | ([], []) -> EQUAL
    | ([], _) -> LESS
    | (_, []) -> GREATER
    | (h1 :: t1, h2 :: t2) ->
        (match cfn (h1, h2) with EQUAL -> comp (t1, t2) | x -> x)
  in
  comp

type ('a, 'b) subst = ('a, 'b) redres list
and ('a, 'b) redres = { redex : 'a; residue : 'b }

let subst_assoc test =
  let rec assc = function
    | [] -> None
    | { redex; residue } :: rst -> if test redex then Some residue else assc rst
  in
  assc

let ( |-> ) r1 r2 = { redex = r1; residue = r2 }

let subst_keep_last eq (theta : ('a, 'b) subst) =
  let rec later r = function
    | [] -> false
    | { redex; residue = _ } :: rst -> eq r redex || later r rst
  in
  let rec recurse = function
    | [] -> []
    | ({ redex; residue = _ } as m) :: rst ->
        if later redex rst then recurse rst else m :: recurse rst
  in
  recurse theta

(* SML's mem/insert/mk_set/union/set_diff use polymorphic equality (=).
   OCaml's (=) lacks the pointer-equality fast path that Poly/ML compiles
   into datatype equality, so these take the equality as their first
   argument and callers pass the Poly/ML-faithful one (Type_dtype.eq_hol_type,
   Kerneltypes.eq_term, String.equal, ...). *)
let mem eq i l = List.exists (eq i) l

let insert eq i l = if mem eq i l then l else i :: l

let rec mk_set eq = function [] -> [] | a :: rst -> insert eq a (mk_set eq rst)

let rec union eq a b =
  match (a, b) with
  | ([], s) -> s
  | (s, []) -> s
  | (a :: rst, s2) -> union eq rst (insert eq a s2)

let set_diff eq a b = List.filter (fun x -> not (mem eq x b)) a

let list_eq eq l1 l2 =
  let rec go l1 l2 =
    match (l1, l2) with
    | ([], []) -> true
    | (x :: r1, y :: r2) -> eq x y && go r1 r2
    | _ -> false
  in
  go l1 l2

let op_mem eq_func i l = List.exists (eq_func i) l

let op_insert eq_func =
  let mem = op_mem eq_func in
  fun i l -> if mem i l then l else i :: l

let op_union eq_func =
  let insert = op_insert eq_func in
  let rec un a b =
    match (a, b) with
    | ([], []) -> []
    | (a, []) -> a
    | ([], a) -> a
    | (a :: b, c) -> un b (insert a c)
  in
  un

let op_remove eq x list =
  if op_mem eq x list then List.filter (fun y -> not (eq x y)) list else list

let op_update eq x xs = cons x (op_remove eq x xs)

let quote s = String.concat "" [ "\""; s; "\"" ]

let commafy l = separate ", " l

let inc r = r := !r + 1

type 'a delta = SAME | DIFF of 'a

let delta_apply f x = match f x with SAME -> x | DIFF y -> y

let delta_map f =
  let rec map = function
    | [] -> SAME
    | h :: t -> (
        let fh = f h in
        let mt = map t in
        match (fh, mt) with
        | (SAME, SAME) -> SAME
        | (SAME, DIFF t') -> DIFF (h :: t')
        | (DIFF h', SAME) -> DIFF (h' :: t)
        | (DIFF h', DIFF t') -> DIFF (h' :: t'))
  in
  map

(* MLSYSPortable (poly) *)
let pointer_eq (x, y) = x == y

let make_counter ~inc ~init =
  let r = ref init in
  fun () ->
    let n = !r in
    r := n + inc;
    n
