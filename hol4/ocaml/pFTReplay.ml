(* pFTReplay.ml -- port of vendor/HOL/src/postkernel/prooftrace/PFTReplay.sml.
   Thm is not opened: its Mk_comb/Mk_abs rules are named mk_comb/mk_abs in
   the port and would shadow Term's (the SML open sees Term.mk_abs). *)

open Portable
open Feedback
open Type
open Term

type trDB = { theorems : Thm.thm Symtab.table; axioms : (string * KernelTypes.term) list }

let empty_trDB : trDB = { theorems = Symtab.empty; axioms = [] }

let lookup (db : trDB) key = Symtab.lookup db.theorems key

let size (db : trDB) = Symtab.size db.theorems

let listItems (db : trDB) = Symtab.dest db.theorems

let replayed_axioms (db : trDB) = List.rev db.axioms

(* Compute.sml is not ported, so the ambient compute state never gets set:
   COMPUTE_INIT fails, and COMPUTE fails as it does in HOL4 without one. *)
let ambient_compute_state : unit option ref = ref None

let known_extensions = [ (".pft.jsonl", false); (".pft.bin", true); (".pft", true) ]

let parse_filename file =
  let base = Filename.basename file in
  let rec try_ = function
    | [] -> raise (Fail ("PFTReplay: unrecognised extension: " ^ file))
    | (ext, binary) :: rest ->
        if String.ends_with ~suffix:ext base then
          (String.sub base 0 (String.length base - String.length ext), binary)
        else try_ rest
  in
  try_ known_extensions

let split_qualified s =
  let rec find i =
    if i >= String.length s then raise (Fail ("PFTReplay: unqualified name: " ^ s))
    else if s.[i] = '$' then (String.sub s 0 i, String.sub s (i + 1) (String.length s - i - 1))
    else find (i + 1)
  in
  find 0

let replay (db : trDB) file =
  let db_ref = ref db.theorems in
  let axioms = ref db.axioms in
  let (_thyname, binary) = parse_filename file in
  let input = PFTReader.inspect (file, binary) in
  let (_, ruleset, n_ty, n_tm, n_th) = PFTReader.input_info input in
  let () =
    if String.equal ruleset "hol4" then ()
    else raise (Fail ("PFTReplay: expected hol4 ruleset, got " ^ ruleset))
  in
  let tys : hol_type option array = Array.make n_ty None in
  let tms : KernelTypes.term option array = Array.make n_tm None in
  let ths : Thm.thm option array = Array.make n_th None in
  let get msg arr i =
    match (try Array.get arr i with Invalid_argument _ -> raise Subscript) with
    | Some x -> x
    | None -> raise (Fail ("PFTReplay: dead " ^ msg ^ " " ^ string_of_int i))
  in
  let get_ty = get "ty" tys in
  let get_tm = get "tm" tms in
  let get_th = get "th" ths in
  let set arr (i, v) = try Array.set arr i (Some v) with Invalid_argument _ -> raise Subscript in
  let set_ty = set tys in
  let set_tm = set tms in
  let set_th = set ths in
  let clear arr i = try Array.set arr i None with Invalid_argument _ -> raise Subscript in
  let del_ns (ns, i) =
    match ns with
    | "ty" -> clear tys i
    | "tm" -> clear tms i
    | "th" -> clear ths i
    | ns -> raise (Fail ("PFTReplay: unknown ns " ^ ns))
  in
  let del_range_ns (ns, lo, hi) =
    let rec loop i = if i > hi then () else (del_ns (ns, i); loop (i + 1)) in
    loop lo
  in
  let thy_of_names names =
    match names with
    | [] -> raise (Fail "PFTReplay: empty names list")
    | n :: rest ->
        let (t, _) = split_qualified n in
        List.iter
          (fun n' ->
            if String.equal (fst (split_qualified n')) t then ()
            else raise (Fail ("PFTReplay: inconsistent theory prefix: " ^ n ^ " vs " ^ n')))
          rest;
        t
  in
  let format_handler : PFTReader.format_handler =
    {
      tyvar = (fun (id, name) -> set_ty (id, mk_vartype name));
      tyop =
        (fun (id, name, args) ->
          let (thy, tyop) = split_qualified name in
          let args = List.map get_ty args in
          set_ty (id, mk_thy_type (thy, tyop, args)));
      var = (fun (id, name, ty) -> set_tm (id, mk_var (name, get_ty ty)));
      const =
        (fun (id, name, ty) ->
          let (thy, name) = split_qualified name in
          set_tm (id, mk_thy_const (thy, name, get_ty ty)));
      comb =
        (fun (id, f, x) ->
          let f = get_tm f in
          let x = get_tm x in
          set_tm (id, mk_comb (f, x)));
      abs =
        (fun (id, v, b) ->
          let v = get_tm v in
          let b = get_tm b in
          set_tm (id, mk_abs (v, b)));
      new_const =
        (fun (name, ty) ->
          let (thy, name) = split_qualified name in
          ignore
            (try Term.prim_mk_const { KernelSig.thy; name }
             with HOL_ERR _ -> Term.prim_new_const { KernelSig.thy; name } (get_ty ty)));
      new_type =
        (fun (name, arity) ->
          let (thy, tyop) = split_qualified name in
          match Type.op_arity (thy, tyop) with
          | Some n ->
              if n = arity then () else raise (Fail ("PFTReplay: new_type arity mismatch: " ^ name))
          | None -> Type.prim_new_type { KernelSig.thy; name = tyop } arity);
      axiom =
        (fun (id, tm, nameOpt) ->
          let c = get_tm tm in
          let ax_name =
            match nameOpt with
            | Some n -> n
            | None ->
                print_string "WARNING: PFTReplay: axiom without name\n";
                "UNNAMED_AXIOM"
          in
          set_th (id, Thm.mk_axiom_thm (Nonce.mk ax_name, c));
          axioms := (ax_name, c) :: !axioms);
      save = (fun (name, th) -> db_ref := Symtab.update (name, get_th th) !db_ref);
      load =
        (fun (id, name) ->
          match Symtab.lookup !db_ref name with
          | Some th -> set_th (id, th)
          | None -> raise (Fail ("PFTReplay: load: not found: " ^ name)));
      del = del_ns;
      del_range = del_range_ns;
    }
  in
  let register_bool_def name thm =
    match name with
    | "T" -> Thm.register_T thm
    | "!" -> Thm.register_forall thm
    | "?" -> Thm.register_exists thm
    | "F" -> Thm.register_F thm
    | "~" -> Thm.register_neg thm
    | "/\\" -> Thm.register_conj thm
    | "\\/" -> Thm.register_disj thm
    | "TYPE_DEFINITION" -> Thm.register_type_definition thm
    | _ -> ()
  in
  let hol4_handler : PFTReader.HOL4.handler =
    {
      refl = (fun (id, tm) -> set_th (id, Thm.rEFL (get_tm tm)));
      alpha =
        (fun (id, a, b) ->
          let a = get_tm a in
          let b = get_tm b in
          set_th (id, Thm.aLPHA a b));
      beta_conv = (fun (id, tm) -> set_th (id, Thm.bETA_CONV (get_tm tm)));
      sym = (fun (id, a) -> set_th (id, Thm.sYM (get_th a)));
      trans =
        (fun (id, a, b) ->
          let a = get_th a in
          let b = get_th b in
          set_th (id, Thm.tRANS a b));
      eq_mp =
        (fun (id, a, b) ->
          let a = get_th a in
          let b = get_th b in
          set_th (id, Thm.eQ_MP a b));
      mk_comb =
        (fun (id, a, b) ->
          let a = get_th a in
          let b = get_th b in
          set_th (id, Thm.mK_COMB (a, b)));
      abs_thm =
        (fun (id, v, th) ->
          let v = get_tm v in
          let th = get_th th in
          set_th (id, Thm.aBS v th));
      ap_term =
        (fun (id, tm, th) ->
          let tm = get_tm tm in
          let th = get_th th in
          set_th (id, Thm.aP_TERM tm th));
      ap_thm =
        (fun (id, th, tm) ->
          let th = get_th th in
          let tm = get_tm tm in
          set_th (id, Thm.aP_THM th tm));
      beta_thm = (fun (id, th) -> set_th (id, Thm.beta (get_th th)));
      mk_comb_thm =
        (fun (id, th1, th2, th3) ->
          let (_, _, mkc) = Thm.mk_comb (get_th th1) in
          let a = get_th th2 in
          let b = get_th th3 in
          set_th (id, mkc a b));
      mk_abs_thm =
        (fun (id, th1, th3) ->
          let first = get_th th1 in
          let child = get_th th3 in
          let (_, rhs) = dest_eq (Thm.concl first) in
          let (lhs, _) = dest_eq (Thm.concl child) in
          let (original, _) = dest_abs rhs in
          let legal v =
            aconv (mk_abs (v, lhs)) rhs && not (List.exists (free_in v) (Thm.hyp child))
          in
          let binder =
            if legal original then original
            else
              match List.filter legal (free_vars lhs) with
              | [ v ] -> v
              | _ -> raise (Fail "PFTReplay: no unique legal Mk_abs binder")
          in
          set_th (id, Thm.tRANS first (Thm.aBS binder child)));
      assume = (fun (id, tm) -> set_th (id, Thm.aSSUME (get_tm tm)));
      mp =
        (fun (id, a, b) ->
          let a = get_th a in
          let b = get_th b in
          set_th (id, Thm.mP a b));
      disch =
        (fun (id, tm, th) ->
          let tm = get_tm tm in
          let th = get_th th in
          set_th (id, Thm.dISCH tm th));
      not_intro = (fun (id, th) -> set_th (id, Thm.nOT_INTRO (get_th th)));
      not_elim = (fun (id, th) -> set_th (id, Thm.nOT_ELIM (get_th th)));
      ccontr =
        (fun (id, tm, th) ->
          let tm = get_tm tm in
          let th = get_th th in
          set_th (id, Thm.cCONTR tm th));
      deductAntisym = (fun _ -> raise (Fail "PFTReplay: deductAntisym unsupported"));
      conj =
        (fun (id, a, b) ->
          let a = get_th a in
          let b = get_th b in
          set_th (id, Thm.cONJ a b));
      conjunct1 = (fun (id, th) -> set_th (id, Thm.cONJUNCT1 (get_th th)));
      conjunct2 = (fun (id, th) -> set_th (id, Thm.cONJUNCT2 (get_th th)));
      disj1 =
        (fun (id, th, tm) ->
          let th = get_th th in
          let tm = get_tm tm in
          set_th (id, Thm.dISJ1 th tm));
      disj2 =
        (fun (id, tm, th) ->
          let tm = get_tm tm in
          let th = get_th th in
          set_th (id, Thm.dISJ2 tm th));
      disj_cases =
        (fun (id, th0, th1, th2) ->
          let a = get_th th0 in
          let b = get_th th1 in
          let c = get_th th2 in
          set_th (id, Thm.dISJ_CASES a b c));
      gen =
        (fun (id, tm, th) ->
          let tm = get_tm tm in
          let th = get_th th in
          set_th (id, Thm.gEN tm th));
      spec =
        (fun (id, tm, th) ->
          let tm = get_tm tm in
          let th = get_th th in
          set_th (id, Thm.sPEC tm th));
      specialize =
        (fun (id, tm, th) ->
          let tm = get_tm tm in
          let th = get_th th in
          set_th (id, Thm.specialize tm th));
      genl =
        (fun (id, th, tms) ->
          let tms = List.map get_tm tms in
          let th = get_th th in
          set_th (id, Thm.gENL tms th));
      exists =
        (fun (id, p, w, th) ->
          let p = get_tm p in
          let w = get_tm w in
          let th = get_th th in
          set_th (id, Thm.eXISTS (p, w) th));
      choose =
        (fun (id, v, th1, th2) ->
          let v = get_tm v in
          let th1 = get_th th1 in
          let th2 = get_th th2 in
          set_th (id, Thm.cHOOSE (v, th1) th2));
      absl =
        (fun (id, th, tms) ->
          let fold_abs tm_id acc =
            let v = get_tm tm_id in
            Thm.aBS v acc
          in
          let th = get_th th in
          set_th (id, List.fold_right fold_abs tms th));
      gen_abs =
        (fun (id, th, c, tms) ->
          let c = get_tm c in
          let tms = List.map get_tm tms in
          let th = get_th th in
          set_th (id, Thm.gEN_ABS (Some c) tms th));
      inst =
        (fun (id, th, pairs) ->
          let s =
            List.map
              (fun (a, b) ->
                let a = get_tm a in
                let b = get_tm b in
                a |-> b)
              pairs
          in
          set_th (id, Thm.iNST s (get_th th)));
      inst_type =
        (fun (id, th, pairs) ->
          let s =
            List.map
              (fun (a, b) ->
                let a = get_ty a in
                let b = get_ty b in
                a |-> b)
              pairs
          in
          set_th (id, Thm.iNST_TYPE s (get_th th)));
      subst =
        (fun (id, template, th, pairs) ->
          let s =
            List.map
              (fun (a, b) ->
                let a = get_tm a in
                let b = get_th b in
                a |-> b)
              pairs
          in
          let template = get_tm template in
          let th = get_th th in
          set_th (id, Thm.sUBST s template th));
      eq_imp_rule1 = (fun (id, th) -> set_th (id, fst (Thm.eQ_IMP_RULE (get_th th))));
      eq_imp_rule2 = (fun (id, th) -> set_th (id, snd (Thm.eQ_IMP_RULE (get_th th))));
      def_tyop =
        (fun (id, th, name) ->
          let (thy, tyop) = split_qualified name in
          let () = if Thm.getCT () = Some thy then () else Thm.setCT thy in
          set_th (id, Thm.prim_type_definition (tyop, get_th th)));
      def_spec =
        (fun (id, th, names) ->
          let thy = thy_of_names names in
          let cnames = List.map (fun n -> snd (split_qualified n)) names in
          let () = if Thm.getCT () = Some thy then () else Thm.setCT thy in
          set_th (id, Thm.prim_specification cnames (get_th th)));
      def_spec_gen =
        (fun (id, th, names) ->
          let thy = thy_of_names names in
          let () = if Thm.getCT () = Some thy then () else Thm.setCT thy in
          let thm = snd (Thm.gen_prim_specification (get_th th)) in
          let () =
            if String.equal thy "bool" then
              List.iter (fun n -> register_bool_def (snd (split_qualified n)) thm) names
            else ()
          in
          set_th (id, thm));
      compute_init =
        (fun _ -> raise (Fail "PFTReplay: COMPUTE_INIT unsupported (Compute.sml is not ported)"));
      compute =
        (fun _ ->
          match !ambient_compute_state with
          | Some () -> raise (Fail "PFTReplay: COMPUTE unsupported (Compute.sml is not ported)")
          | None -> raise (Fail "PFTReplay: COMPUTE before COMPUTE_INIT"));
    }
  in
  let _ =
    PFTReader.read_input (input, format_handler, PFTReader.HOL4.make_handler hol4_handler)
  in
  { theorems = !db_ref; axioms = !axioms }
