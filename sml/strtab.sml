(* strtab.sml -- string-keyed hash table.
   Mirrors ocaml/strtab.ml line for line; keep them in sync. *)

structure Strtab =
struct

type 'a t = {buckets : (string * 'a) list array ref, size : int ref}

fun hash s =
  let
    val n = String.size s
    fun loop i h =
      if i >= n then h
      else loop (i + 1) ((h * 31 + Char.ord (String.sub (s, i))) mod 1073741789)
  in
    loop 0 5381
  end

fun create n = {buckets = ref (Array.array (n, [])), size = ref 0}

fun size (tbl : 'a t) = !(#size tbl)

fun bucket_find key bucket =
  case bucket of
    [] => NONE
  | (k, v) :: rest => if k = key then SOME v else bucket_find key rest

fun find (tbl : 'a t) key =
  let
    val b = !(#buckets tbl)
  in
    bucket_find key (Array.sub (b, hash key mod Array.length b))
  end

fun bucket_remove key bucket =
  case bucket of
    [] => []
  | (k, v) :: rest =>
      if k = key then rest else (k, v) :: bucket_remove key rest

fun resize (tbl : 'a t) =
  let
    val old = !(#buckets tbl)
    val n = 2 * Array.length old
    val fresh = Array.array (n, [])
    fun move (k, v) =
      let
        val i = hash k mod n
      in
        Array.update (fresh, i, (k, v) :: Array.sub (fresh, i))
      end
    fun loop i =
      if i >= Array.length old then ()
      else (List.app move (Array.sub (old, i)); loop (i + 1))
  in
    loop 0;
    #buckets tbl := fresh
  end

(* Insert or replace. *)
fun add (tbl : 'a t) key v =
  let
    val b = !(#buckets tbl)
    val i = hash key mod Array.length b
    val bucket = Array.sub (b, i)
  in
    case bucket_find key bucket of
      SOME _ => Array.update (b, i, (key, v) :: bucket_remove key bucket)
    | NONE =>
        (Array.update (b, i, (key, v) :: bucket);
         #size tbl := !(#size tbl) + 1;
         if !(#size tbl) > 2 * Array.length b then resize tbl else ())
  end

end
