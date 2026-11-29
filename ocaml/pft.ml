(* pft.ml -- binary PFT 0.1.0 reader and "hol4" ruleset replayer.
   Mirrors sml/pft.sml function for function; keep them in sync.
   Format: HOL4 src/postkernel/prooftrace/pft-format.md and
   pft-ruleset-hol4.md.  Replay logic follows PFTReplay.sml. *)

open Kernel

exception PftError of string

let pfail msg = raise (PftError msg)

(* ------------------------------------------------------------------ *)
(* Byte input                                                         *)
(* ------------------------------------------------------------------ *)

type reader = {buf : string; pos : int ref}

let read_file path =
  let ins = open_in_bin path in
  let data = In_channel.input_all ins in
  close_in ins;
  data

let byte_at (r : reader) i = Char.code (String.get r.buf i)

let read_byte (r : reader) =
  let p = !(r.pos) in
  r.pos := p + 1; byte_at r p

let read_varint (r : reader) =
  let rec loop acc shift =
    let b = read_byte r in
    if b < 128 then acc + b * shift
    else loop (acc + (b - 128) * shift) (shift * 128)
  in
  loop 0 1

let read_string (r : reader) =
  let len = read_varint r in
  let p = !(r.pos) in
  r.pos := p + len;
  String.sub r.buf p len

let read_list (r : reader) f =
  let n = read_varint r in
  let rec loop k acc = if k = 0 then List.rev acc else loop (k - 1) (f r :: acc) in
  loop n []

let read_pair (r : reader) f g =
  let a = f r in
  let b = g r in
  (a, b)

let read_varint_pairs r = read_list r (fun r -> read_pair r read_varint read_varint)

let read_string_varint_pairs r =
  read_list r (fun r -> read_pair r read_string read_varint)

(* ------------------------------------------------------------------ *)
(* Replay state                                                       *)
(* ------------------------------------------------------------------ *)

type db = {saved : thm Strtab.t;
           saved_order : (string * thm) list ref;
           commands : int ref;
           axioms : int ref}

let new_db () : db =
  {saved = Strtab.create 4096; saved_order = ref []; commands = ref 0;
   axioms = ref 0}

let get what arr i =
  match Array.get arr i with
  | Some x -> x
  | None -> pfail ("dead " ^ what ^ " id " ^ string_of_int i)

let thy_prefix names =
  match names with
  | [] -> pfail "empty name list"
  | n :: rest ->
      let (t, _) = split_qualified n in
      let rec check l =
        match l with
        | [] -> t
        | m :: more ->
            if String.equal (fst (split_qualified m)) t then check more
            else pfail ("inconsistent theory prefix: " ^ m)
      in
      check rest

let replay_file (db : db) path =
  let buf = read_file path in
  let size = String.length buf in
  let () = if size < 6 then pfail "file too short" else () in
  let tail = {buf = buf; pos = ref 0} in
  let footer_len = byte_at tail (size - 2) + 256 * byte_at tail (size - 1) in
  let footer_start = size - 2 - footer_len in
  let () = if footer_start >= 0 && byte_at tail footer_start = 255
           then () else pfail "bad footer" in
  let () = tail.pos := footer_start + 1 in
  let n_ty = read_varint tail in
  let n_tm = read_varint tail in
  let n_th = read_varint tail in
  let r = {buf = buf; pos = ref 4} in
  let () = if byte_at r 0 = 80 && byte_at r 1 = 70 &&
              byte_at r 2 = 84 && byte_at r 3 = 0
           then () else pfail "bad magic" in
  let version = read_string r in
  let () = if String.equal version "0.1.0" then () else pfail ("version " ^ version) in
  let ruleset = read_string r in
  let () = if String.equal ruleset "hol4" then () else pfail ("ruleset " ^ ruleset) in
  let tys : hol_type option array = Array.make n_ty None in
  let tms : term option array = Array.make n_tm None in
  let ths : thm option array = Array.make n_th None in
  let ty r = get "ty" tys (read_varint r) in
  let tm r = get "tm" tms (read_varint r) in
  let th r = get "th" ths (read_varint r) in
  let set_ty i v = Array.set tys i (Some v) in
  let set_tm i v = Array.set tms i (Some v) in
  let set_th i v = Array.set ths i (Some v) in
  let rec del_range arr lo hi =
    if lo > hi then () else (Array.set arr lo None; del_range arr (lo + 1) hi) in
  let pairs_tm l =
    List.map (fun (a, b) -> (get "tm" tms a, get "tm" tms b)) l in
  let pairs_ty l =
    List.map (fun (a, b) ->
        match get "ty" tys a with
        | Tyvar s -> (s, get "ty" tys b)
        | _ -> pfail "INST_TYPE: redex not a type variable") l in
  let pairs_subst l =
    List.map (fun (a, b) -> (get "tm" tms a, get "th" ths b)) l in
  let step opc =
    match opc with
    | 0x01 -> let id = read_varint r in set_ty id (Tyvar (read_string r))
    | 0x02 ->
        let id = read_varint r in
        let name = read_string r in
        let args = read_list r ty in
        set_ty id (mk_tyop name args)
    | 0x03 ->
        let id = read_varint r in
        let name = read_string r in
        set_tm id (Var (name, ty r))
    | 0x04 ->
        let id = read_varint r in
        let name = read_string r in
        set_tm id (mk_const name (ty r))
    | 0x05 ->
        let id = read_varint r in
        let f = tm r in
        set_tm id (mk_comb f (tm r))
    | 0x06 ->
        let id = read_varint r in
        let v = tm r in
        set_tm id (mk_abs v (tm r))
    | 0x07 ->
        let name = read_string r in
        let t = ty r in
        if const_declared name then () else new_const name t
    | 0x08 ->
        let name = read_string r in
        let arity = read_varint r in
        (match type_arity name with
         | Some n -> if n = arity then () else pfail ("arity mismatch: " ^ name)
         | None -> new_type name arity)
    | 0x09 ->
        let id = read_varint r in
        let t = tm r in
        let _ = read_string r in
        db.axioms := !(db.axioms) + 1; set_th id (axiom t)
    | 0x50 ->
        let name = read_string r in
        let t = th r in
        Strtab.add db.saved name t;
        db.saved_order := (name, t) :: !(db.saved_order)
    | 0x51 ->
        let id = read_varint r in
        let name = read_string r in
        (match Strtab.find db.saved name with
         | Some t -> set_th id t
         | None -> pfail ("LOAD: not found: " ^ name))
    | 0xE0 -> Array.set tys (read_varint r) None
    | 0xE1 -> Array.set tms (read_varint r) None
    | 0xE2 -> Array.set ths (read_varint r) None
    | 0xF0 -> let lo = read_varint r in del_range tys lo (read_varint r)
    | 0xF1 -> let lo = read_varint r in del_range tms lo (read_varint r)
    | 0xF2 -> let lo = read_varint r in del_range ths lo (read_varint r)
    | 0x10 -> let id = read_varint r in set_th id (refl (tm r))
    | 0x11 ->
        let id = read_varint r in
        let a = tm r in
        set_th id (alpha a (tm r))
    | 0x12 -> let id = read_varint r in set_th id (assume (tm r))
    | 0x13 -> let id = read_varint r in set_th id (beta_conv_rule (tm r))
    | 0x14 ->
        let id = read_varint r in
        let a = th r in
        set_th id (eq_mp a (th r))
    | 0x15 ->
        let id = read_varint r in
        let a = th r in
        set_th id (mp a (th r))
    | 0x16 -> let id = read_varint r in set_th id (sym (th r))
    | 0x17 ->
        let id = read_varint r in
        let a = th r in
        set_th id (trans a (th r))
    | 0x18 ->
        let id = read_varint r in
        let a = th r in
        set_th id (conj a (th r))
    | 0x19 -> let id = read_varint r in set_th id (conjunct1 (th r))
    | 0x1A -> let id = read_varint r in set_th id (conjunct2 (th r))
    | 0x1B ->
        let id = read_varint r in
        let a = tm r in
        set_th id (disch a (th r))
    | 0x1C ->
        let id = read_varint r in
        let a = th r in
        set_th id (disj1 a (tm r))
    | 0x1D ->
        let id = read_varint r in
        let a = tm r in
        set_th id (disj2 a (th r))
    | 0x1E ->
        let id = read_varint r in
        let a = th r in
        let b = th r in
        set_th id (disj_cases a b (th r))
    | 0x1F -> let id = read_varint r in set_th id (not_elim (th r))
    | 0x20 -> let id = read_varint r in set_th id (not_intro (th r))
    | 0x21 ->
        let id = read_varint r in
        let a = tm r in
        set_th id (ccontr a (th r))
    | 0x22 ->
        let id = read_varint r in
        let a = tm r in
        let b = tm r in
        set_th id (exists_rule a b (th r))
    | 0x23 ->
        let id = read_varint r in
        let v = tm r in
        let a = th r in
        set_th id (choose v a (th r))
    | 0x24 ->
        let id = read_varint r in
        let a = tm r in
        set_th id (gen a (th r))
    | 0x25 ->
        let id = read_varint r in
        let a = tm r in
        set_th id (spec a (th r))
    | 0x26 ->
        let id = read_varint r in
        let a = tm r in
        set_th id (spec a (th r))
    | 0x27 ->
        let id = read_varint r in
        let a = th r in
        set_th id (genl (read_list r tm) a)
    | 0x28 ->
        let id = read_varint r in
        let a = th r in
        let vs = read_list r tm in
        set_th id (List.fold_right (fun v acc -> abs_rule v acc) vs a)
    | 0x29 ->
        let id = read_varint r in
        let a = th r in
        let c = tm r in
        set_th id (gen_abs c (read_list r tm) a)
    | 0x30 ->
        let id = read_varint r in
        let v = tm r in
        set_th id (abs_rule v (th r))
    | 0x31 ->
        let id = read_varint r in
        let f = tm r in
        set_th id (ap_term f (th r))
    | 0x32 ->
        let id = read_varint r in
        let a = th r in
        set_th id (ap_thm a (tm r))
    | 0x33 ->
        let id = read_varint r in
        let a = th r in
        set_th id (mk_comb_rule a (th r))
    | 0x34 -> let id = read_varint r in set_th id (beta_rule (th r))
    | 0x35 ->
        let id = read_varint r in
        let a = th r in
        set_th id (mk_abs_thm a (th r))
    | 0x36 ->
        let id = read_varint r in
        let a = th r in
        let b = th r in
        set_th id (mk_comb_thm a b (th r))
    | 0x37 -> let id = read_varint r in set_th id (eq_imp_rule1 (th r))
    | 0x38 -> let id = read_varint r in set_th id (eq_imp_rule2 (th r))
    | 0x39 ->
        let id = read_varint r in
        let a = th r in
        set_th id (inst_rule (pairs_tm (read_varint_pairs r)) a)
    | 0x3A ->
        let id = read_varint r in
        let a = th r in
        set_th id (inst_type_rule (pairs_ty (read_varint_pairs r)) a)
    | 0x3B ->
        let id = read_varint r in
        let template = tm r in
        let a = th r in
        set_th id (subst_rule (pairs_subst (read_varint_pairs r)) template a)
    | 0x3C -> pfail "deductAntisym unsupported"
    | 0x40 ->
        let id = read_varint r in
        let a = th r in
        set_th id (def_tyop (read_string r) a)
    | 0x41 ->
        let id = read_varint r in
        let a = th r in
        let names = read_list r read_string in
        ignore (thy_prefix names); set_th id (def_spec names a)
    | 0x42 ->
        let id = read_varint r in
        let a = th r in
        let names = read_list r read_string in
        ignore (thy_prefix names); set_th id (def_spec_gen names a)
    | 0x43 -> pfail "COMPUTE_INIT unsupported"
    | 0x44 -> pfail "COMPUTE unsupported"
    | _ -> pfail ("unknown opcode " ^ string_of_int opc)
  in
  let rec loop () =
    if !(r.pos) >= footer_start then ()
    else (step (read_byte r); db.commands := !(db.commands) + 1; loop ())
  in
  loop ()

(* ------------------------------------------------------------------ *)
(* Alpha-invariant digest of saved theorems, for cross-checking       *)
(* ------------------------------------------------------------------ *)

let modulus = 1073741789

let mix a b = (a * 1000003 + b) mod modulus

let rec hash_type t =
  match t with
  | Tyvar a -> mix 1 (Strtab.hash a)
  | Tyapp (c, args) ->
      List.fold_left (fun h x -> mix h (hash_type x)) (mix 2 (Strtab.hash c)) args

let rec hash_term t =
  match t with
  | Var (n, ty) -> mix (mix 3 (Strtab.hash n)) (hash_type ty)
  | Const (n, ty) -> mix (mix 4 (Strtab.hash n)) (hash_type ty)
  | Comb (f, x) -> mix (mix 5 (hash_term f)) (hash_term x)
  | Abs (v, b) -> mix (mix 6 (hash_type (binder_type v))) (hash_term b)
  | Bv i -> mix 7 i

(* The digest is independent of any kernel's internal orders, so it is
   the same function HOL4's own replayer computes (hol4/poly/main.sml):
   hypothesis hashes are combined in increasing order, and theorems in
   name order, taking each name's last SAVE. *)
let rec insert_int x l =
  match l with
  | [] -> [x]
  | y :: rest -> if x <= y then x :: l else y :: insert_int x rest

let sort_ints l = List.fold_left (fun acc x -> insert_int x acc) [] l

let hash_thm (Thm (h, c)) =
  List.fold_left (fun acc x -> mix acc x) (mix 8 (hash_term c))
    (sort_ints (List.map hash_term h))

(* Insert by name; on a repeated name keep the entry already present. *)
let rec insert_named ((n, _) as e) l =
  match l with
  | [] -> [e]
  | ((n', _) as e') :: rest ->
      let c = compare n n' in
      if c < 0 then e :: l
      else if c = 0 then l
      else e' :: insert_named e rest

let digest (db : db) =
  List.fold_left (fun acc (name, t) -> mix (mix acc (Strtab.hash name)) (hash_thm t))
    0 (List.fold_left (fun acc e -> insert_named e acc) [] !(db.saved_order))
