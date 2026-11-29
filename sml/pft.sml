(* pft.sml -- binary PFT 0.1.0 reader and "hol4" ruleset replayer.
   Mirrors ocaml/pft.ml function for function; keep them in sync.
   Format: HOL4 src/postkernel/prooftrace/pft-format.md and
   pft-ruleset-hol4.md.  Replay logic follows PFTReplay.sml. *)

structure Pft =
struct

open Kernel

exception PftError of string

fun pfail msg = raise PftError msg

(* ------------------------------------------------------------------ *)
(* Byte input                                                         *)
(* ------------------------------------------------------------------ *)

type reader = {buf : Word8Vector.vector, pos : int ref}

fun read_file path =
  let
    val ins = BinIO.openIn path
    val data = BinIO.inputAll ins
  in
    BinIO.closeIn ins;
    data
  end

fun byte_at (r : reader) i = Word8.toInt (Word8Vector.sub (#buf r, i))

fun read_byte (r : reader) =
  let val p = !(#pos r)
  in #pos r := p + 1; byte_at r p end

fun read_varint (r : reader) =
  let
    fun loop acc shift =
      let val b = read_byte r
      in
        if b < 128 then acc + b * shift
        else loop (acc + (b - 128) * shift) (shift * 128)
      end
  in
    loop 0 1
  end

fun read_string (r : reader) =
  let
    val len = read_varint r
    val p = !(#pos r)
  in
    #pos r := p + len;
    Byte.unpackStringVec (Word8VectorSlice.slice (#buf r, p, SOME len))
  end

fun read_list (r : reader) f =
  let
    val n = read_varint r
    fun loop k acc = if k = 0 then List.rev acc else loop (k - 1) (f r :: acc)
  in
    loop n []
  end

fun read_pair (r : reader) f g =
  let val a = f r
      val b = g r
  in (a, b) end

fun read_varint_pairs r = read_list r (fn r => read_pair r read_varint read_varint)

fun read_string_varint_pairs r =
  read_list r (fn r => read_pair r read_string read_varint)

(* ------------------------------------------------------------------ *)
(* Replay state                                                       *)
(* ------------------------------------------------------------------ *)

type db = {saved : thm Strtab.t,
           saved_order : (string * thm) list ref,
           commands : int ref,
           axioms : int ref}

fun new_db () : db =
  {saved = Strtab.create 4096, saved_order = ref [], commands = ref 0,
   axioms = ref 0}

fun get what arr i =
  case Array.sub (arr, i) of
    SOME x => x
  | NONE => pfail ("dead " ^ what ^ " id " ^ Int.toString i)

fun thy_prefix names =
  case names of
    [] => pfail "empty name list"
  | n :: rest =>
      let
        val (t, _) = split_qualified n
        fun check l =
          case l of
            [] => t
          | m :: more =>
              if #1 (split_qualified m) = t then check more
              else pfail ("inconsistent theory prefix: " ^ m)
      in
        check rest
      end

fun replay_file (db : db) path =
  let
    val buf = read_file path
    val size = Word8Vector.length buf
    val () = if size < 6 then pfail "file too short" else ()
    val tail = {buf = buf, pos = ref 0}
    val footer_len = byte_at tail (size - 2) + 256 * byte_at tail (size - 1)
    val footer_start = size - 2 - footer_len
    val () = if footer_start >= 0 andalso byte_at tail footer_start = 255
             then () else pfail "bad footer"
    val () = #pos tail := footer_start + 1
    val n_ty = read_varint tail
    val n_tm = read_varint tail
    val n_th = read_varint tail
    val r = {buf = buf, pos = ref 4}
    val () = if byte_at r 0 = 80 andalso byte_at r 1 = 70 andalso
                byte_at r 2 = 84 andalso byte_at r 3 = 0
             then () else pfail "bad magic"
    val version = read_string r
    val () = if version = "0.1.0" then () else pfail ("version " ^ version)
    val ruleset = read_string r
    val () = if ruleset = "hol4" then () else pfail ("ruleset " ^ ruleset)
    val tys : hol_type option array = Array.array (n_ty, NONE)
    val tms : term option array = Array.array (n_tm, NONE)
    val ths : thm option array = Array.array (n_th, NONE)
    fun ty r = get "ty" tys (read_varint r)
    fun tm r = get "tm" tms (read_varint r)
    fun th r = get "th" ths (read_varint r)
    fun set_ty i v = Array.update (tys, i, SOME v)
    fun set_tm i v = Array.update (tms, i, SOME v)
    fun set_th i v = Array.update (ths, i, SOME v)
    fun del_range arr lo hi =
      if lo > hi then () else (Array.update (arr, lo, NONE); del_range arr (lo + 1) hi)
    fun pairs_tm l =
      List.map (fn (a, b) => (get "tm" tms a, get "tm" tms b)) l
    fun pairs_ty l =
      List.map (fn (a, b) =>
                  case get "ty" tys a of
                    Tyvar s => (s, get "ty" tys b)
                  | _ => pfail "INST_TYPE: redex not a type variable") l
    fun pairs_subst l =
      List.map (fn (a, b) => (get "tm" tms a, get "th" ths b)) l
    fun step opc =
      case opc of
        0x01 => let val id = read_varint r in set_ty id (Tyvar (read_string r)) end
      | 0x02 =>
          let val id = read_varint r
              val name = read_string r
              val args = read_list r ty
          in set_ty id (mk_tyop name args) end
      | 0x03 =>
          let val id = read_varint r
              val name = read_string r
          in set_tm id (Var (name, ty r)) end
      | 0x04 =>
          let val id = read_varint r
              val name = read_string r
          in set_tm id (mk_const name (ty r)) end
      | 0x05 =>
          let val id = read_varint r
              val f = tm r
          in set_tm id (mk_comb f (tm r)) end
      | 0x06 =>
          let val id = read_varint r
              val v = tm r
          in set_tm id (mk_abs v (tm r)) end
      | 0x07 =>
          let val name = read_string r
              val t = ty r
          in if const_declared name then () else new_const name t end
      | 0x08 =>
          let val name = read_string r
              val arity = read_varint r
          in
            case type_arity name of
              SOME n => if n = arity then () else pfail ("arity mismatch: " ^ name)
            | NONE => new_type name arity
          end
      | 0x09 =>
          let val id = read_varint r
              val t = tm r
              val _ = read_string r
          in #axioms db := !(#axioms db) + 1; set_th id (axiom t) end
      | 0x50 =>
          let val name = read_string r
              val t = th r
          in
            Strtab.add (#saved db) name t;
            #saved_order db := (name, t) :: !(#saved_order db)
          end
      | 0x51 =>
          let val id = read_varint r
              val name = read_string r
          in
            case Strtab.find (#saved db) name of
              SOME t => set_th id t
            | NONE => pfail ("LOAD: not found: " ^ name)
          end
      | 0xE0 => Array.update (tys, read_varint r, NONE)
      | 0xE1 => Array.update (tms, read_varint r, NONE)
      | 0xE2 => Array.update (ths, read_varint r, NONE)
      | 0xF0 => let val lo = read_varint r in del_range tys lo (read_varint r) end
      | 0xF1 => let val lo = read_varint r in del_range tms lo (read_varint r) end
      | 0xF2 => let val lo = read_varint r in del_range ths lo (read_varint r) end
      | 0x10 => let val id = read_varint r in set_th id (refl (tm r)) end
      | 0x11 =>
          let val id = read_varint r
              val a = tm r
          in set_th id (alpha a (tm r)) end
      | 0x12 => let val id = read_varint r in set_th id (assume (tm r)) end
      | 0x13 => let val id = read_varint r in set_th id (beta_conv_rule (tm r)) end
      | 0x14 =>
          let val id = read_varint r
              val a = th r
          in set_th id (eq_mp a (th r)) end
      | 0x15 =>
          let val id = read_varint r
              val a = th r
          in set_th id (mp a (th r)) end
      | 0x16 => let val id = read_varint r in set_th id (sym (th r)) end
      | 0x17 =>
          let val id = read_varint r
              val a = th r
          in set_th id (trans a (th r)) end
      | 0x18 =>
          let val id = read_varint r
              val a = th r
          in set_th id (conj a (th r)) end
      | 0x19 => let val id = read_varint r in set_th id (conjunct1 (th r)) end
      | 0x1A => let val id = read_varint r in set_th id (conjunct2 (th r)) end
      | 0x1B =>
          let val id = read_varint r
              val a = tm r
          in set_th id (disch a (th r)) end
      | 0x1C =>
          let val id = read_varint r
              val a = th r
          in set_th id (disj1 a (tm r)) end
      | 0x1D =>
          let val id = read_varint r
              val a = tm r
          in set_th id (disj2 a (th r)) end
      | 0x1E =>
          let val id = read_varint r
              val a = th r
              val b = th r
          in set_th id (disj_cases a b (th r)) end
      | 0x1F => let val id = read_varint r in set_th id (not_elim (th r)) end
      | 0x20 => let val id = read_varint r in set_th id (not_intro (th r)) end
      | 0x21 =>
          let val id = read_varint r
              val a = tm r
          in set_th id (ccontr a (th r)) end
      | 0x22 =>
          let val id = read_varint r
              val a = tm r
              val b = tm r
          in set_th id (exists_rule a b (th r)) end
      | 0x23 =>
          let val id = read_varint r
              val v = tm r
              val a = th r
          in set_th id (choose v a (th r)) end
      | 0x24 =>
          let val id = read_varint r
              val a = tm r
          in set_th id (gen a (th r)) end
      | 0x25 =>
          let val id = read_varint r
              val a = tm r
          in set_th id (spec a (th r)) end
      | 0x26 =>
          let val id = read_varint r
              val a = tm r
          in set_th id (spec a (th r)) end
      | 0x27 =>
          let val id = read_varint r
              val a = th r
          in set_th id (genl (read_list r tm) a) end
      | 0x28 =>
          let val id = read_varint r
              val a = th r
              val vs = read_list r tm
          in set_th id (List.foldr (fn (v, acc) => abs_rule v acc) a vs) end
      | 0x29 =>
          let val id = read_varint r
              val a = th r
              val c = tm r
          in set_th id (gen_abs c (read_list r tm) a) end
      | 0x30 =>
          let val id = read_varint r
              val v = tm r
          in set_th id (abs_rule v (th r)) end
      | 0x31 =>
          let val id = read_varint r
              val f = tm r
          in set_th id (ap_term f (th r)) end
      | 0x32 =>
          let val id = read_varint r
              val a = th r
          in set_th id (ap_thm a (tm r)) end
      | 0x33 =>
          let val id = read_varint r
              val a = th r
          in set_th id (mk_comb_rule a (th r)) end
      | 0x34 => let val id = read_varint r in set_th id (beta_rule (th r)) end
      | 0x35 =>
          let val id = read_varint r
              val a = th r
          in set_th id (mk_abs_thm a (th r)) end
      | 0x36 =>
          let val id = read_varint r
              val a = th r
              val b = th r
          in set_th id (mk_comb_thm a b (th r)) end
      | 0x37 => let val id = read_varint r in set_th id (eq_imp_rule1 (th r)) end
      | 0x38 => let val id = read_varint r in set_th id (eq_imp_rule2 (th r)) end
      | 0x39 =>
          let val id = read_varint r
              val a = th r
          in set_th id (inst_rule (pairs_tm (read_varint_pairs r)) a) end
      | 0x3A =>
          let val id = read_varint r
              val a = th r
          in set_th id (inst_type_rule (pairs_ty (read_varint_pairs r)) a) end
      | 0x3B =>
          let val id = read_varint r
              val template = tm r
              val a = th r
          in set_th id (subst_rule (pairs_subst (read_varint_pairs r)) template a) end
      | 0x3C => pfail "deductAntisym unsupported"
      | 0x40 =>
          let val id = read_varint r
              val a = th r
          in set_th id (def_tyop (read_string r) a) end
      | 0x41 =>
          let val id = read_varint r
              val a = th r
              val names = read_list r read_string
          in ignore (thy_prefix names); set_th id (def_spec names a) end
      | 0x42 =>
          let val id = read_varint r
              val a = th r
              val names = read_list r read_string
          in ignore (thy_prefix names); set_th id (def_spec_gen names a) end
      | 0x43 => pfail "COMPUTE_INIT unsupported"
      | 0x44 => pfail "COMPUTE unsupported"
      | _ => pfail ("unknown opcode " ^ Int.toString opc)
    fun loop () =
      if !(#pos r) >= footer_start then ()
      else (step (read_byte r); #commands db := !(#commands db) + 1; loop ())
  in
    loop ()
  end

(* ------------------------------------------------------------------ *)
(* Alpha-invariant digest of saved theorems, for cross-checking       *)
(* ------------------------------------------------------------------ *)

val modulus = 1073741789

fun mix a b = (a * 1000003 + b) mod modulus

fun hash_type t =
  case t of
    Tyvar a => mix 1 (Strtab.hash a)
  | Tyapp (c, args) =>
      List.foldl (fn (x, h) => mix h (hash_type x)) (mix 2 (Strtab.hash c)) args

fun hash_term t =
  case t of
    Var (n, ty) => mix (mix 3 (Strtab.hash n)) (hash_type ty)
  | Const (n, ty) => mix (mix 4 (Strtab.hash n)) (hash_type ty)
  | Comb (f, x) => mix (mix 5 (hash_term f)) (hash_term x)
  | Abs (v, b) => mix (mix 6 (hash_type (binder_type v))) (hash_term b)
  | Bv i => mix 7 i

(* The digest is independent of any kernel's internal orders, so it is
   the same function HOL4's own replayer computes (hol4/poly/main.sml):
   hypothesis hashes are combined in increasing order, and theorems in
   name order, taking each name's last SAVE. *)
fun insert_int x l =
  case l of
    [] => [x]
  | y :: rest => if x <= y then x :: l else y :: insert_int x rest

fun sort_ints l = List.foldl (fn (x, acc) => insert_int x acc) [] l

fun hash_thm (Thm (h, c)) =
  List.foldl (fn (x, acc) => mix acc x) (mix 8 (hash_term c))
             (sort_ints (List.map hash_term h))

(* Insert by name; on a repeated name keep the entry already present. *)
fun insert_named (e as (n, _)) l =
  case l of
    [] => [e]
  | (e' as (n', _)) :: rest =>
      (case String.compare (n, n') of
         LESS => e :: l
       | EQUAL => l
       | GREATER => e' :: insert_named e rest)

fun digest (db : db) =
  List.foldl (fn ((name, t), acc) => mix (mix acc (Strtab.hash name)) (hash_thm t))
             0 (List.foldl (fn (e, acc) => insert_named e acc) []
                           (!(#saved_order db)))

end
