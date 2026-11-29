(* main.ml -- replay driver.  Mirrors sml/main.sml; keep them in sync.
   Usage: replay-ocaml FILE.pft ...
   stdout: deterministic summary (diffed against the Poly/ML build in CI).
   stderr: timing. *)

let cpu_seconds t0 = Sys.time () -. t0

exception Failed of string * int * exn

(* Tag a failure with the file and the file-local command index. *)
let rec replay_all (db : Pft.db) files =
  match files with
  | [] -> ()
  | f :: rest ->
      let start = !(db.Pft.commands) in
      (try Pft.replay_file db f
       with e -> raise (Failed (Filename.basename f, !(db.Pft.commands) - start, e)));
      replay_all db rest

let describe e =
  match e with
  | Kernel.KernelError msg -> "kernel: " ^ msg
  | Pft.PftError msg -> "pft: " ^ msg
  | _ -> "exception: " ^ Printexc.to_string e

let run files =
  let () = Kernel.reset () in
  let db = Pft.new_db () in
  let timer = Sys.time () in
  let () = replay_all db files in
  let secs = cpu_seconds timer in
  print_string ("files " ^ string_of_int (List.length files) ^ "\n");
  print_string ("commands " ^ string_of_int !(db.Pft.commands) ^ "\n");
  print_string ("axioms " ^ string_of_int !(db.Pft.axioms) ^ "\n");
  print_string ("saved " ^ string_of_int (Strtab.size db.Pft.saved) ^ "\n");
  print_string ("digest " ^ string_of_int (Pft.digest db) ^ "\n");
  prerr_string ("replay_cpu_seconds " ^ Printf.sprintf "%.3f" secs ^ "\n")

let main () =
  let files = List.tl (Array.to_list Sys.argv) in
  try
    match files with
    | [] -> prerr_string "usage: replay FILE.pft ...\n"; exit 1
    | _ -> run files
  with
  | Failed (f, n, e) ->
      print_string ("error " ^ describe e ^ " (in " ^ f ^ " at command " ^
                    string_of_int n ^ ")\n");
      exit 1
  | e -> print_string ("error " ^ describe e ^ "\n"); exit 1

let () = main ()
