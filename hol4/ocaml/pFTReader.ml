(* pFTReader.ml -- port of vendor/HOL/src/postkernel/prooftrace/PFTReader.sml:
   the binary PFT reader with HOL4's handler records.  Not ported:
   read_raw_args (descriptor-driven reading, unused by replay) and the
   Candle ruleset. *)

open Portable

type format_handler = {
  tyvar : int * string -> unit;
  tyop : int * string * int list -> unit;
  var : int * string * int -> unit;
  const : int * string * int -> unit;
  comb : int * int * int -> unit;
  abs : int * int * int -> unit;
  new_const : string * int -> unit;
  new_type : string * int -> unit;
  axiom : int * int * string option -> unit;
  save : string * int -> unit;
  load : int * string -> unit;
  del : string * int -> unit;
  del_range : string * int * int -> unit;
}

type stream_reader = {
  readVarint : unit -> int;
  readString : unit -> string;
  readVarintList : unit -> int list;
  readVarintPairs : unit -> (int * int) list;
  readStringVarintPairs : unit -> (string * int) list;
  readStringList : unit -> string list;
}

type ruleset_handler = int -> stream_reader -> unit

type bin_reader = {
  readByte : unit -> int;
  readBytes : int -> string;
  pos : unit -> int;
  close : unit -> unit;
}

(* BinIO.openIn / input1 / inputN; OCaml's in_channel is buffered as
   Poly/ML's BinIO stream is. *)
let open_bin_reader file : bin_reader =
  let inp = open_in_bin file in
  let p = ref 0 in
  let rb () =
    match In_channel.input_byte inp with
    | Some b -> p := !p + 1; b
    | None -> raise (Fail "PFTReader: unexpected EOF")
  in
  let rbs n =
    match In_channel.really_input_string inp n with
    | Some v -> p := !p + n; v
    | None -> raise (Fail "PFTReader: unexpected EOF")
  in
  { readByte = rb; readBytes = rbs; pos = (fun () -> !p); close = (fun () -> close_in inp) }

let skip_to (r : bin_reader) target =
  let rec loop n =
    if n <= 0 then ()
    else
      let chunk = min n 65536 in
      ignore (r.readBytes chunk);
      loop (n - chunk)
  in
  loop (target - r.pos ())

let mk_readVarint (r : bin_reader) () =
  let rb = r.readByte in
  let rec loop acc shift =
    let b = rb () in
    if b < 128 then acc + (b * shift) else loop (acc + ((b - 128) * shift)) (shift * 128)
  in
  loop 0 1

let mk_readString (r : bin_reader) () =
  let len = mk_readVarint r () in
  r.readBytes len

let mk_readList (r : bin_reader) f () =
  let n = mk_readVarint r () in
  let rec loop k acc = if k = 0 then List.rev acc else
    let x = f () in loop (k - 1) (x :: acc) in
  loop n []

let mk_readPairs (r : bin_reader) f g () =
  let n = mk_readVarint r () in
  let rec loop k acc =
    if k = 0 then List.rev acc
    else
      let a = f () in
      let b = g () in
      loop (k - 1) ((a, b) :: acc)
  in
  loop n []

let mk_stream_reader (r : bin_reader) : stream_reader =
  let vi = mk_readVarint r in
  let vs = mk_readString r in
  {
    readVarint = vi;
    readString = vs;
    readVarintList = mk_readList r vi;
    readVarintPairs = mk_readPairs r vi vi;
    readStringVarintPairs = mk_readPairs r vs vi;
    readStringList = mk_readList r vs;
  }

let read_footer_raw file =
  let file_size =
    let ic = open_in_bin file in
    let n = in_channel_length ic in
    close_in ic;
    n
  in
  let window_size = min file_size 65537 in
  let () = if window_size >= 2 then () else raise (Fail "PFTReader: missing footer length") in
  let r = open_bin_reader file in
  let bytes =
    try
      skip_to r (file_size - window_size);
      r.readBytes window_size
    with e -> r.close (); raise e
  in
  let () = r.close () in
  let byte i = Char.code bytes.[i] in
  let footer_len = byte (window_size - 2) + (256 * byte (window_size - 1)) in
  let start = window_size - footer_len - 2 in
  let () = if start >= 0 && footer_len > 0 then () else raise (Fail "PFTReader: bad footer length") in
  let () = if byte start = 0xFF then () else raise (Fail "PFTReader: bad footer opcode") in
  let pos = ref (start + 1) in
  let vi () =
    let rec loop acc shift =
      if !pos >= window_size - 2 then raise (Fail "PFTReader: truncated footer")
      else
        let b = byte !pos in
        let () = pos := !pos + 1 in
        if b < 128 then acc + (b * shift) else loop (acc + ((b - 128) * shift)) (shift * 128)
    in
    loop 0 1
  in
  let n_ty = vi () in
  let n_tm = vi () in
  let n_th = vi () in
  (n_ty, n_tm, n_th, footer_len, file_size)

let header (r : bin_reader) =
  let _ = r.readBytes 4 in
  let version = mk_readString r () in
  let () =
    if String.equal version "0.1.0" then ()
    else raise (Fail ("PFTReader: unsupported version " ^ version ^ "; expected 0.1.0"))
  in
  let ruleset = mk_readString r () in
  (version, ruleset)

let read_header (file, binary) =
  if not binary then raise (Fail "PFTReader: JSONL input unsupported")
  else
    let r = open_bin_reader file in
    let result = try header r with e -> r.close (); raise e in
    let () = r.close () in
    result

type input = {
  file : string;
  version : string;
  ruleset : string;
  n_ty : int;
  n_tm : int;
  n_th : int;
  cmd_end : int;
}

let inspect (file, binary) : input =
  let (version, ruleset) = read_header (file, binary) in
  let (n_ty, n_tm, n_th, footer_len, file_size) = read_footer_raw file in
  { file; version; ruleset; n_ty; n_tm; n_th; cmd_end = file_size - footer_len - 2 }

let input_info ({ version; ruleset; n_ty; n_tm; n_th; _ } : input) = (version, ruleset, n_ty, n_tm, n_th)

let hex n = Printf.sprintf "%X" n

let read_binary (input : input) (fh : format_handler) (rh : ruleset_handler) =
  let { file; n_ty; n_tm; n_th; cmd_end; _ } = input in
  let r = open_bin_reader file in
  let vi = mk_readVarint r in
  let vs = mk_readString r in
  let sr = mk_stream_reader r in
  let (version, ruleset) = try header r with e -> r.close (); raise e in
  let dispatch opc =
    if opc >= 0x10 && opc <= 0x4F then rh opc sr
    else
      match opc with
      | 0x01 ->
          let id = vi () in
          let name = vs () in
          fh.tyvar (id, name)
      | 0x02 ->
          let id = vi () in
          let name = vs () in
          let args = mk_readList r vi () in
          fh.tyop (id, name, args)
      | 0x03 ->
          let id = vi () in
          let name = vs () in
          let ty = vi () in
          fh.var (id, name, ty)
      | 0x04 ->
          let id = vi () in
          let name = vs () in
          let ty = vi () in
          fh.const (id, name, ty)
      | 0x05 ->
          let id = vi () in
          let a = vi () in
          let b = vi () in
          fh.comb (id, a, b)
      | 0x06 ->
          let id = vi () in
          let a = vi () in
          let b = vi () in
          fh.abs (id, a, b)
      | 0x07 ->
          let name = vs () in
          let ty = vi () in
          fh.new_const (name, ty)
      | 0x08 ->
          let name = vs () in
          let arity = vi () in
          fh.new_type (name, arity)
      | 0x09 ->
          let id = vi () in
          let tm = vi () in
          let name = vs () in
          fh.axiom (id, tm, if String.equal name "" then None else Some name)
      | 0x50 ->
          let name = vs () in
          let th = vi () in
          fh.save (name, th)
      | 0x51 ->
          let id = vi () in
          let name = vs () in
          fh.load (id, name)
      | 0xE0 -> fh.del ("ty", vi ())
      | 0xE1 -> fh.del ("tm", vi ())
      | 0xE2 -> fh.del ("th", vi ())
      | 0xF0 ->
          let a = vi () in
          let b = vi () in
          fh.del_range ("ty", a, b)
      | 0xF1 ->
          let a = vi () in
          let b = vi () in
          fh.del_range ("tm", a, b)
      | 0xF2 ->
          let a = vi () in
          let b = vi () in
          fh.del_range ("th", a, b)
      | _ -> raise (Fail ("PFTReader: unknown opcode 0x" ^ hex opc))
  in
  let rec cmd_loop () =
    if r.pos () >= cmd_end then ()
    else (
      dispatch (r.readByte ());
      cmd_loop ())
  in
  let () = try cmd_loop () with e -> r.close (); raise e in
  let () = r.close () in
  (version, ruleset, n_ty, n_tm, n_th)

module HOL4 = struct
  type handler = {
    refl : int * int -> unit;
    alpha : int * int * int -> unit;
    beta_conv : int * int -> unit;
    sym : int * int -> unit;
    trans : int * int * int -> unit;
    eq_mp : int * int * int -> unit;
    mk_comb : int * int * int -> unit;
    abs_thm : int * int * int -> unit;
    ap_term : int * int * int -> unit;
    ap_thm : int * int * int -> unit;
    beta_thm : int * int -> unit;
    mk_comb_thm : int * int * int * int -> unit;
    mk_abs_thm : int * int * int -> unit;
    assume : int * int -> unit;
    mp : int * int * int -> unit;
    disch : int * int * int -> unit;
    not_intro : int * int -> unit;
    not_elim : int * int -> unit;
    ccontr : int * int * int -> unit;
    deductAntisym : int * int * int -> unit;
    conj : int * int * int -> unit;
    conjunct1 : int * int -> unit;
    conjunct2 : int * int -> unit;
    disj1 : int * int * int -> unit;
    disj2 : int * int * int -> unit;
    disj_cases : int * int * int * int -> unit;
    gen : int * int * int -> unit;
    spec : int * int * int -> unit;
    specialize : int * int * int -> unit;
    genl : int * int * int list -> unit;
    exists : int * int * int * int -> unit;
    choose : int * int * int * int -> unit;
    absl : int * int * int list -> unit;
    gen_abs : int * int * int * int list -> unit;
    inst : int * int * (int * int) list -> unit;
    inst_type : int * int * (int * int) list -> unit;
    subst : int * int * int * (int * int) list -> unit;
    eq_imp_rule1 : int * int -> unit;
    eq_imp_rule2 : int * int -> unit;
    def_tyop : int * int * string -> unit;
    def_spec : int * int * string list -> unit;
    def_spec_gen : int * int * string list -> unit;
    compute_init : int * int * (string * int) list * (string * int) list -> unit;
    compute : int * int * int list -> unit;
  }

  (* Each `let x = vi () in` keeps SML's left-to-right argument reads. *)
  let make_handler (h : handler) : ruleset_handler =
   fun opc sr ->
    let vi = sr.readVarint in
    let vs = sr.readString in
    match opc with
    | 0x10 -> let id = vi () in let a = vi () in h.refl (id, a)
    | 0x11 -> let id = vi () in let a = vi () in let b = vi () in h.alpha (id, a, b)
    | 0x12 -> let id = vi () in let a = vi () in h.assume (id, a)
    | 0x13 -> let id = vi () in let a = vi () in h.beta_conv (id, a)
    | 0x14 -> let id = vi () in let a = vi () in let b = vi () in h.eq_mp (id, a, b)
    | 0x15 -> let id = vi () in let a = vi () in let b = vi () in h.mp (id, a, b)
    | 0x16 -> let id = vi () in let a = vi () in h.sym (id, a)
    | 0x17 -> let id = vi () in let a = vi () in let b = vi () in h.trans (id, a, b)
    | 0x18 -> let id = vi () in let a = vi () in let b = vi () in h.conj (id, a, b)
    | 0x19 -> let id = vi () in let a = vi () in h.conjunct1 (id, a)
    | 0x1A -> let id = vi () in let a = vi () in h.conjunct2 (id, a)
    | 0x1B -> let id = vi () in let a = vi () in let b = vi () in h.disch (id, a, b)
    | 0x1C -> let id = vi () in let a = vi () in let b = vi () in h.disj1 (id, a, b)
    | 0x1D -> let id = vi () in let a = vi () in let b = vi () in h.disj2 (id, a, b)
    | 0x1E ->
        let id = vi () in let a = vi () in let b = vi () in let c = vi () in
        h.disj_cases (id, a, b, c)
    | 0x1F -> let id = vi () in let a = vi () in h.not_elim (id, a)
    | 0x20 -> let id = vi () in let a = vi () in h.not_intro (id, a)
    | 0x21 -> let id = vi () in let a = vi () in let b = vi () in h.ccontr (id, a, b)
    | 0x22 ->
        let id = vi () in let a = vi () in let b = vi () in let c = vi () in
        h.exists (id, a, b, c)
    | 0x23 ->
        let id = vi () in let a = vi () in let b = vi () in let c = vi () in
        h.choose (id, a, b, c)
    | 0x24 -> let id = vi () in let a = vi () in let b = vi () in h.gen (id, a, b)
    | 0x25 -> let id = vi () in let a = vi () in let b = vi () in h.spec (id, a, b)
    | 0x26 -> let id = vi () in let a = vi () in let b = vi () in h.specialize (id, a, b)
    | 0x27 -> let id = vi () in let th = vi () in let l = sr.readVarintList () in h.genl (id, th, l)
    | 0x28 -> let id = vi () in let th = vi () in let l = sr.readVarintList () in h.absl (id, th, l)
    | 0x29 ->
        let id = vi () in let th = vi () in let c = vi () in let l = sr.readVarintList () in
        h.gen_abs (id, th, c, l)
    | 0x30 -> let id = vi () in let a = vi () in let b = vi () in h.abs_thm (id, a, b)
    | 0x31 -> let id = vi () in let a = vi () in let b = vi () in h.ap_term (id, a, b)
    | 0x32 -> let id = vi () in let a = vi () in let b = vi () in h.ap_thm (id, a, b)
    | 0x33 -> let id = vi () in let a = vi () in let b = vi () in h.mk_comb (id, a, b)
    | 0x34 -> let id = vi () in let a = vi () in h.beta_thm (id, a)
    | 0x35 -> let id = vi () in let a = vi () in let b = vi () in h.mk_abs_thm (id, a, b)
    | 0x36 ->
        let id = vi () in let a = vi () in let b = vi () in let c = vi () in
        h.mk_comb_thm (id, a, b, c)
    | 0x37 -> let id = vi () in let a = vi () in h.eq_imp_rule1 (id, a)
    | 0x38 -> let id = vi () in let a = vi () in h.eq_imp_rule2 (id, a)
    | 0x39 -> let id = vi () in let th = vi () in let p = sr.readVarintPairs () in h.inst (id, th, p)
    | 0x3A ->
        let id = vi () in let th = vi () in let p = sr.readVarintPairs () in h.inst_type (id, th, p)
    | 0x3B ->
        let id = vi () in let t = vi () in let th = vi () in let p = sr.readVarintPairs () in
        h.subst (id, t, th, p)
    | 0x3C -> let id = vi () in let a = vi () in let b = vi () in h.deductAntisym (id, a, b)
    | 0x40 -> let id = vi () in let th = vi () in let s = vs () in h.def_tyop (id, th, s)
    | 0x41 -> let id = vi () in let th = vi () in let l = sr.readStringList () in h.def_spec (id, th, l)
    | 0x42 ->
        let id = vi () in let th = vi () in let l = sr.readStringList () in h.def_spec_gen (id, th, l)
    | 0x43 ->
        let ty1 = vi () in let ty2 = vi () in
        let eqns = sr.readStringVarintPairs () in
        let terms = sr.readStringVarintPairs () in
        h.compute_init (ty1, ty2, eqns, terms)
    | 0x44 -> let id = vi () in let tm = vi () in let l = sr.readVarintList () in h.compute (id, tm, l)
    | _ -> raise (Fail ("PFTReader.HOL4: unknown opcode 0x" ^ hex opc))
end

let read_input (input, format_handler, ruleset_handler) = read_binary input format_handler ruleset_handler
