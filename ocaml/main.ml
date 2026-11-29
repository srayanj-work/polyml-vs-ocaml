(* main.ml -- replay driver.  Mirrors sml/main.sml; keep them in sync.
   Usage: replay-ocaml FILE.pft ...
   stdout: deterministic summary (diffed against the Poly/ML build in CI).
   stderr: timing. *)

let cpu_seconds t0 = Sys.time () -. t0

let run files =
  let () = Kernel.reset () in
  let db = Pft.new_db () in
  let timer = Sys.time () in
  let () = List.iter (fun f -> Pft.replay_file db f) files in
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
  | Kernel.KernelError msg -> print_string ("error kernel: " ^ msg ^ "\n"); exit 1
  | Pft.PftError msg -> print_string ("error pft: " ^ msg ^ "\n"); exit 1
  | Stack_overflow -> print_string "error exception: Stack_overflow\n"; exit 1
  | e -> print_string ("error exception: " ^ Printexc.to_string e ^ "\n"); exit 1

let () = main ()
