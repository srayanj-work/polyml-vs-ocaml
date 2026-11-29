(* main.sml -- replay driver.  Mirrors ocaml/main.ml; keep them in sync.
   Usage: replay-poly [--quiet] FILE.pft ...
   stdout: deterministic summary (diffed against the OCaml build in CI).
   stderr: timing. *)

fun cpu_seconds timer =
  let val {usr, sys} = Timer.checkCPUTimer timer
  in Time.toReal usr + Time.toReal sys end

fun run files =
  let
    val () = Kernel.reset ()
    val db = Pft.new_db ()
    val timer = Timer.startCPUTimer ()
    val () = List.app (fn f => Pft.replay_file db f) files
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
    handle Kernel.KernelError msg =>
             (print ("error kernel: " ^ msg ^ "\n");
              OS.Process.exit OS.Process.failure)
         | Pft.PftError msg =>
             (print ("error pft: " ^ msg ^ "\n");
              OS.Process.exit OS.Process.failure)
         | e =>
             (print ("error exception: " ^ General.exnName e ^ "\n");
              OS.Process.exit OS.Process.failure)
  end
