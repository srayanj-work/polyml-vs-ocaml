(* strtab.ml -- string-keyed hash table.
   Mirrors sml/strtab.sml line for line; keep them in sync. *)

type 'a t = {buckets : (string * 'a) list array ref; size : int ref}

let hash s =
  let n = String.length s in
  let rec loop i h =
    if i >= n then h
    else loop (i + 1) ((h * 31 + Char.code (String.get s i)) mod 1073741789)
  in
  loop 0 5381

let create n = {buckets = ref (Array.make n []); size = ref 0}

let size (tbl : 'a t) = !(tbl.size)

let rec bucket_find key bucket =
  match bucket with
  | [] -> None
  | (k, v) :: rest -> if String.equal k key then Some v else bucket_find key rest

let find (tbl : 'a t) key =
  let b = !(tbl.buckets) in
  bucket_find key (Array.get b (hash key mod Array.length b))

let rec bucket_remove key bucket =
  match bucket with
  | [] -> []
  | (k, v) :: rest ->
      if String.equal k key then rest else (k, v) :: bucket_remove key rest

let resize (tbl : 'a t) =
  let old = !(tbl.buckets) in
  let n = 2 * Array.length old in
  let fresh = Array.make n [] in
  let move (k, v) =
    let i = hash k mod n in
    Array.set fresh i ((k, v) :: Array.get fresh i)
  in
  let rec loop i =
    if i >= Array.length old then ()
    else (List.iter move (Array.get old i); loop (i + 1))
  in
  loop 0;
  tbl.buckets := fresh

(* Insert or replace. *)
let add (tbl : 'a t) key v =
  let b = !(tbl.buckets) in
  let i = hash key mod Array.length b in
  let bucket = Array.get b i in
  match bucket_find key bucket with
  | Some _ -> Array.set b i ((key, v) :: bucket_remove key bucket)
  | None ->
      Array.set b i ((key, v) :: bucket);
      tbl.size := !(tbl.size) + 1;
      if !(tbl.size) > 2 * Array.length b then resize tbl else ()
