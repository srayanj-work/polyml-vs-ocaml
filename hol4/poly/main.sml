(* hol4/poly/main.sml -- benchmark driver around HOL4's own PFTReplay.
   Mirrors hol4/ocaml/main.ml; keep them in sync.

   Everything below the driver is unmodified HOL4 (vendor/HOL): the
   standard kernel (src/0, src/thm/std-thm.ML) and
   src/postkernel/prooftrace/PFTReplay.sml.  This file only calls
   PFTReplay.replay on each file, then prints a summary using the public
   Term/Thm API.

   Usage: replay-hol4-poly FILE.pft ...
   stdout: deterministic summary (diffed against the other replayers).
   stderr: timing. *)

fun cpu_seconds timer =
  let val {usr, sys} = Timer.checkCPUTimer timer
  in Time.toReal usr + Time.toReal sys end

exception Failed of string * exn

fun replay_all db files =
  case files of
    [] => db
  | f :: rest =>
      let
        val db' = PFTReplay.replay db f
                  handle e => raise Failed (OS.Path.file f, e)
      in
        replay_all db' rest
      end

fun origin_names origins =
  String.concatWith " <- "
    (List.map (fn {origin_structure, origin_function, ...} =>
                  origin_structure ^ "." ^ origin_function) origins)

fun describe e =
  case e of
    Feedback.HOL_ERR herr =>
      "HOL_ERR " ^ origin_names (Feedback.origins_of herr) ^ ": " ^
      Feedback.message_of herr
  | Fail msg => "Fail: " ^ msg
  | _ => "exception: " ^ General.exnName e

(* ------------------------------------------------------------------ *)
(* Alpha-invariant digest of saved theorems.  Same function as        *)
(* Pft.digest in sml/pft.sml and ocaml/pft.ml, computed here through  *)
(* HOL4's public term API.                                            *)
(* ------------------------------------------------------------------ *)

val modulus = 1073741789

fun mix a b = (a * 1000003 + b) mod modulus

fun hash_string s =
  let
    val n = String.size s
    fun loop i h =
      if i >= n then h
      else loop (i + 1) ((h * 31 + Char.ord (String.sub (s, i))) mod modulus)
  in
    loop 0 5381
  end

fun hash_type ty =
  if Type.is_vartype ty then mix 1 (hash_string (Type.dest_vartype ty))
  else
    let val {Thy, Tyop, Args} = Type.dest_thy_type ty
    in List.foldl (fn (x, h) => mix h (hash_type x))
                  (mix 2 (hash_string (Thy ^ "$" ^ Tyop))) Args
    end

fun bound_index v env i =
  case env of
    [] => NONE
  | x :: rest => if Term.compare (v, x) = EQUAL then SOME i
                 else bound_index v rest (i + 1)

(* env: binder variables, innermost first, so a bound occurrence hashes
   to its de Bruijn index.  Term.dest_abs renames a binder that clashes
   with a free variable of the body, so env never captures one. *)
fun hash_term env tm =
  if Term.is_var tm then
    (case bound_index tm env 0 of
       SOME i => mix 7 i
     | NONE =>
         let val (n, ty) = Term.dest_var tm
         in mix (mix 3 (hash_string n)) (hash_type ty) end)
  else if Term.is_const tm then
    let val {Thy, Name, Ty} = Term.dest_thy_const tm
    in mix (mix 4 (hash_string (Thy ^ "$" ^ Name))) (hash_type Ty) end
  else if Term.is_comb tm then
    let
      val (f, x) = Term.dest_comb tm
      val hf = hash_term env f
      val hx = hash_term env x
    in
      mix (mix 5 hf) hx
    end
  else
    let
      val (v, b) = Term.dest_abs tm
      val hv = hash_type (Term.type_of v)
    in
      mix (mix 6 hv) (hash_term (v :: env) b)
    end

(* Hypothesis hashes are combined in increasing order, so the digest
   does not depend on any kernel's hypothesis-set order. *)
fun insert_int x l =
  case l of
    [] => [x]
  | y :: rest => if x <= y then x :: l else y :: insert_int x rest

fun sort_ints l = List.foldl (fn (x, acc) => insert_int x acc) [] l

fun hash_thm th =
  let
    val hyps = sort_ints (List.map (hash_term []) (Thm.hyp th))
  in
    List.foldl (fn (h, acc) => mix acc h) (mix 8 (hash_term [] (Thm.concl th)))
               hyps
  end

fun digest db =
  List.foldl (fn ((name, th), acc) =>
                 mix (mix acc (hash_string name)) (hash_thm th))
             0 (PFTReplay.listItems db)

fun run files =
  let
    val timer = Timer.startCPUTimer ()
    val db = replay_all PFTReplay.empty_trDB files
    val secs = cpu_seconds timer
  in
    print ("files " ^ Int.toString (List.length files) ^ "\n");
    print ("axioms " ^
           Int.toString (List.length (PFTReplay.replayed_axioms db)) ^ "\n");
    print ("saved " ^ Int.toString (PFTReplay.size db) ^ "\n");
    print ("digest " ^ Int.toString (digest db) ^ "\n");
    TextIO.output (TextIO.stdErr,
      "replay_cpu_seconds " ^ Real.fmt (StringCvt.FIX (SOME 3)) secs ^ "\n")
  end

fun fail_with msg =
  (print ("error " ^ msg ^ "\n");
   TextIO.flushOut TextIO.stdOut;
   OS.Process.exit OS.Process.failure)

fun main () =
  let
    val files = CommandLine.arguments ()
  in
    (case files of
       [] => (TextIO.output (TextIO.stdErr, "usage: replay FILE.pft ...\n");
              OS.Process.exit OS.Process.failure)
     | _ => run files)
    handle Failed (f, e) => fail_with (describe e ^ " (in " ^ f ^ ")")
         | e => fail_with (describe e)
  end
