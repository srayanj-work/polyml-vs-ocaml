(* main.sml -- replay driver.  Mirrors ocaml/main.ml; keep them in sync.
   Usage: replay-poly FILE.pft ...
   stdout: deterministic summary (diffed against the OCaml build in CI).
   stderr: timing. *)

fun cpu_seconds timer =
  let val {usr, sys} = Timer.checkCPUTimer timer
  in Time.toReal usr + Time.toReal sys end

exception Failed of string * int * exn

(* Tag a failure with the file and the file-local command index. *)
fun replay_all db files =
  case files of
    [] => ()
  | f :: rest =>
      let
        val start = !(#commands db)
      in
        (Pft.replay_file db f
         handle e => raise Failed (OS.Path.file f, !(#commands db) - start, e));
        replay_all db rest
      end

fun describe e =
  case e of
    Kernel.KernelError msg => "kernel: " ^ msg
  | Pft.PftError msg => "pft: " ^ msg
  | _ => "exception: " ^ General.exnName e

fun run files =
  let
    val () = Kernel.reset ()
    val db = Pft.new_db ()
    val timer = Timer.startCPUTimer ()
    val () = replay_all db files
    val secs = cpu_seconds timer
  in
    print ("files " ^ Int.toString (List.length files) ^ "\n");
    print ("commands " ^ Int.toString (!(#commands db)) ^ "\n");
    print ("axioms " ^ Int.toString (!(#axioms db)) ^ "\n");
    print ("saved " ^ Int.toString (Strtab.size (#saved db)) ^ "\n");
    print ("digest " ^ Int.toString (Pft.digest db) ^ "\n");
    TextIO.output (TextIO.stdErr,
      "replay_cpu_seconds " ^ Real.fmt (StringCvt.FIX (SOME 3)) secs ^ "\n")
  end

fun main () =
  let
    val files = CommandLine.arguments ()
  in
    (case files of
       [] => (TextIO.output (TextIO.stdErr, "usage: replay FILE.pft ...\n");
              OS.Process.exit OS.Process.failure)
     | _ => run files)
    handle Failed (f, n, e) =>
             (print ("error " ^ describe e ^ " (in " ^ f ^ " at command " ^
                     Int.toString n ^ ")\n");
              OS.Process.exit OS.Process.failure)
         | e =>
             (print ("error " ^ describe e ^ "\n");
              OS.Process.exit OS.Process.failure)
  end
