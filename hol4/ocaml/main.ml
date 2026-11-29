(* main.ml -- benchmark driver around the OCaml port of HOL4's PFTReplay.
   Mirrors hol4/poly/main.sml; keep them in sync.

   Usage: replay-hol4-ocaml FILE.pft ...
   stdout: deterministic summary (diffed against the other replayers).
   stderr: timing. *)

open Portable

let cpu_seconds t0 = Sys.time () -. t0

exception Failed of string * exn

let rec replay_all db files =
  match files with
  | [] -> db
  | f :: rest ->
      let db' = try PFTReplay.replay db f with e -> raise (Failed (Filename.basename f, e)) in
      replay_all db' rest

let origin_names origins =
  String.concat " <- "
    (List.map
       (fun { Feedback.origin_structure; origin_function; _ } ->
         origin_structure ^ "." ^ origin_function)
       origins)

(* General.exnName for the SML basis exceptions the port can raise. *)
let exn_name e =
  match e with
  | Subscript | Invalid_argument _ -> "Subscript"
  | Match_failure _ -> "Match"
  | Sys_error _ | End_of_file -> "Io"
  | e -> Printexc.to_string e

let describe e =
  match e with
  | Feedback.HOL_ERR herr ->
      "HOL_ERR " ^ origin_names (Feedback.origins_of herr) ^ ": " ^ Feedback.message_of herr
  | Fail msg -> "Fail: " ^ msg
  | _ -> "exception: " ^ exn_name e

(* ------------------------------------------------------------------ *)
(* Alpha-invariant digest of saved theorems.  Same function as        *)
(* Pft.digest in sml/pft.sml and ocaml/pft.ml, computed here through  *)
(* HOL4's public term API.                                            *)
(* ------------------------------------------------------------------ *)

let modulus = 1073741789

let mix a b = ((a * 1000003) + b) mod modulus

let hash_string s =
  let n = String.length s in
  let rec loop i h = if i >= n then h else loop (i + 1) (((h * 31) + Char.code s.[i]) mod modulus) in
  loop 0 5381

let rec hash_type ty =
  if Type.is_vartype ty then mix 1 (hash_string (Type.dest_vartype ty))
  else
    let (thy, tyop, args) = Type.dest_thy_type ty in
    List.fold_left (fun h x -> mix h (hash_type x)) (mix 2 (hash_string (thy ^ "$" ^ tyop))) args

let rec bound_index v env i =
  match env with
  | [] -> None
  | x :: rest -> if Term.compare (v, x) = EQUAL then Some i else bound_index v rest (i + 1)

(* env: binder variables, innermost first, so a bound occurrence hashes
   to its de Bruijn index.  Term.dest_abs renames a binder that clashes
   with a free variable of the body, so env never captures one. *)
let rec hash_term env tm =
  if Term.is_var tm then
    match bound_index tm env 0 with
    | Some i -> mix 7 i
    | None ->
        let (n, ty) = Term.dest_var tm in
        mix (mix 3 (hash_string n)) (hash_type ty)
  else if Term.is_const tm then
    let (thy, name, ty) = Term.dest_thy_const tm in
    mix (mix 4 (hash_string (thy ^ "$" ^ name))) (hash_type ty)
  else if Term.is_comb tm then
    let (f, x) = Term.dest_comb tm in
    let hf = hash_term env f in
    let hx = hash_term env x in
    mix (mix 5 hf) hx
  else
    let (v, b) = Term.dest_abs tm in
    let hv = hash_type (Term.type_of v) in
    mix (mix 6 hv) (hash_term (v :: env) b)

(* Hypothesis hashes are combined in increasing order, so the digest
   does not depend on any kernel's hypothesis-set order. *)
let rec insert_int x l =
  match l with [] -> [ x ] | y :: rest -> if x <= y then x :: l else y :: insert_int x rest

let sort_ints l = List.fold_left (fun acc x -> insert_int x acc) [] l

let hash_thm th =
  let hyps = sort_ints (List.map (hash_term []) (Thm.hyp th)) in
  List.fold_left (fun acc h -> mix acc h) (mix 8 (hash_term [] (Thm.concl th))) hyps

let digest db =
  List.fold_left
    (fun acc (name, th) -> mix (mix acc (hash_string name)) (hash_thm th))
    0 (PFTReplay.listItems db)

let run files =
  let t0 = Sys.time () in
  let db = replay_all PFTReplay.empty_trDB files in
  let secs = cpu_seconds t0 in
  print_string ("files " ^ string_of_int (List.length files) ^ "\n");
  print_string ("axioms " ^ string_of_int (List.length (PFTReplay.replayed_axioms db)) ^ "\n");
  print_string ("saved " ^ string_of_int (PFTReplay.size db) ^ "\n");
  print_string ("digest " ^ string_of_int (digest db) ^ "\n");
  prerr_string (Printf.sprintf "replay_cpu_seconds %.3f\n" secs)

let fail_with msg =
  print_string ("error " ^ msg ^ "\n");
  flush stdout;
  exit 1

let main () =
  let files = List.tl (Array.to_list Sys.argv) in
  try
    match files with
    | [] ->
        prerr_string "usage: replay FILE.pft ...\n";
        exit 1
    | _ -> run files
  with
  | Failed (f, e) -> fail_with (describe e ^ " (in " ^ f ^ ")")
  | e -> fail_with (describe e)

let () = main ()
