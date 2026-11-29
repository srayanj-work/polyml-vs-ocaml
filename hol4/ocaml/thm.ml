(* thm.ml -- port of vendor/HOL/src/thm/std-thm.ML: HOL4's standard kernel,
   the abstract type of theorems, its primitive rules, the registered bool
   constants and the definition principles.

   Naming: OCaml values cannot start with a capital, so an SML name has
   its first letter lower-cased (ASSUME -> aSSUME, Mk_comb -> mk_comb).
   Thm's mk_comb/mk_abs (the Mk_comb/Mk_abs rules) shadow Term's, so the
   term constructors are always written Term.mk_comb / Term.mk_abs here.

   Not ported: the COMPUTE rules (Compute.sml needs arbitrary-precision
   numbers), theorems from disk, dependency saving, oracles. *)

open Feedback
open Lib
open Term

type thm = THM of Tag.tag * KernelTypes.term Holset.set * KernelTypes.term

let ( @-> ) = Type.( @-> )

let kernelid = Term.kernelid

let thm_err = mk_HOL_ERR "Thm"
let eRR f m = raise (thm_err f m)
let assert_ b s1 s2 = if b then () else eRR s1 s2

let bool = Type.bool
let alpha = Type.alpha
let rng ty = snd (Type.dom_rng ty)
let empty_tag = Tag.empty_tag

let single_hyp tm = Holset.singleton Term.compare tm
let empty_hyp = Term.empty_tmset

let tag (THM (tg, _, _)) = tg
let concl (THM (_, _, c)) = c
let hypset (THM (_, asl, _)) = asl
let hyplist (THM (_, asl, _)) = Holset.listItems asl
let hyp = hyplist

let t_const : KernelTypes.term option ref = ref None
let forall_const : KernelTypes.term option ref = ref None
let exists_const : KernelTypes.term option ref = ref None
let f_const : KernelTypes.term option ref = ref None
let neg_const : KernelTypes.term option ref = ref None
let conj_const : KernelTypes.term option ref = ref None
let disj_const : KernelTypes.term option ref = ref None
let tydef_const : KernelTypes.term option ref = ref None

let force_const r name = match !r with Some c -> c | None -> eRR name "bool constant not yet registered"

let check_def_thm fname th =
  let _ = hyp th = [] || eRR fname "definition theorem must have no hypotheses" in
  let t = tag th in
  let _ = Tag.isEmpty t || Tag.isDisk t || eRR fname "definition theorem cannot be tagged" in
  let (lhs, rhs, _) =
    try Term.dest_eq_ty (concl th) with HOL_ERR _ -> eRR fname "definition not an equation"
  in
  let _ = Term.is_const lhs || eRR fname "LHS of definition theorem must be a constant" in
  (lhs, rhs)

let register_once r fname th expected_rhs =
  match !r with
  | Some _ -> ()
  | None ->
      let (lhs, rhs) = check_def_thm fname th in
      if aconv rhs expected_rhs then r := Some lhs
      else eRR fname "definition RHS does not match expected term"

let register_T th =
  let x = mk_var ("x", bool) in
  let lam = Term.mk_abs (x, x) in
  let expected = Term.prim_mk_eq (bool @-> bool) lam lam in
  register_once t_const "register_T" th expected

let register_forall th =
  let t = force_const t_const "register_forall" in
  let p = mk_var ("P", alpha @-> bool) in
  let x = mk_var ("x", alpha) in
  let expected = Term.mk_abs (p, Term.prim_mk_eq (alpha @-> bool) p (Term.mk_abs (x, t))) in
  register_once forall_const "register_forall" th expected

let register_exists th =
  let p = mk_var ("P", alpha @-> bool) in
  let selc = mk_thy_const ("min", "@", (alpha @-> bool) @-> alpha) in
  let expected = Term.mk_abs (p, Term.mk_comb (p, Term.mk_comb (selc, p))) in
  register_once exists_const "register_exists" th expected

let register_F th =
  let forallc = force_const forall_const "register_F" in
  let t = mk_var ("t", bool) in
  let expected = Term.mk_comb (inst [ alpha |-> bool ] forallc, Term.mk_abs (t, t)) in
  register_once f_const "register_F" th expected

let register_neg th =
  let fc = force_const f_const "register_neg" in
  let t = mk_var ("t", bool) in
  let expected = Term.mk_abs (t, Term.prim_mk_imp t fc) in
  register_once neg_const "register_neg" th expected

let register_conj th =
  let forallc = force_const forall_const "register_conj" in
  let t1 = mk_var ("t1", bool) in
  let t2 = mk_var ("t2", bool) in
  let t = mk_var ("t", bool) in
  let body = Term.prim_mk_imp (Term.prim_mk_imp t1 (Term.prim_mk_imp t2 t)) t in
  let expected =
    Term.mk_abs (t1, Term.mk_abs (t2, Term.mk_comb (inst [ alpha |-> bool ] forallc, Term.mk_abs (t, body))))
  in
  register_once conj_const "register_conj" th expected

let register_disj th =
  let forallc = force_const forall_const "register_disj" in
  let t1 = mk_var ("t1", bool) in
  let t2 = mk_var ("t2", bool) in
  let t = mk_var ("t", bool) in
  let body =
    Term.prim_mk_imp (Term.prim_mk_imp t1 t) (Term.prim_mk_imp (Term.prim_mk_imp t2 t) t)
  in
  let expected =
    Term.mk_abs (t1, Term.mk_abs (t2, Term.mk_comb (inst [ alpha |-> bool ] forallc, Term.mk_abs (t, body))))
  in
  register_once disj_const "register_disj" th expected

let register_type_definition th =
  let forallc = force_const forall_const "register_type_definition" in
  let existsc = force_const exists_const "register_type_definition" in
  let conjc = force_const conj_const "register_type_definition" in
  let beta = Type.mk_vartype "'b" in
  let p = mk_var ("P", alpha @-> bool) in
  let rep = mk_var ("rep", beta @-> alpha) in
  let x' = mk_var ("x'", beta) in
  let x'' = mk_var ("x''", beta) in
  let x = mk_var ("x", alpha) in
  let inj =
    Term.mk_comb
      ( inst [ alpha |-> beta ] forallc,
        Term.mk_abs
          ( x',
            Term.mk_comb
              ( inst [ alpha |-> beta ] forallc,
                Term.mk_abs
                  ( x'',
                    Term.prim_mk_imp
                      (Term.prim_mk_eq alpha (Term.mk_comb (rep, x')) (Term.mk_comb (rep, x'')))
                      (Term.prim_mk_eq beta x' x'') ) ) ) )
  in
  let surj =
    Term.mk_comb
      ( forallc,
        Term.mk_abs
          ( x,
            Term.prim_mk_eq bool (Term.mk_comb (p, x))
              (Term.mk_comb
                 ( inst [ alpha |-> beta ] existsc,
                   Term.mk_abs (x', Term.prim_mk_eq alpha x (Term.mk_comb (rep, x'))) )) ) )
  in
  let body = list_mk_comb (conjc, [ inj; surj ]) in
  let expected = Term.mk_abs (p, Term.mk_abs (rep, body)) in
  register_once tydef_const "register_type_definition" th expected

let get_F () = force_const f_const "get_F"

let mk_neg m =
  let negc = force_const neg_const "mk_neg" in
  Term.mk_comb (negc, m)

let mk_forall v tm =
  let forallc = force_const forall_const "mk_forall" in
  let c = inst [ alpha |-> type_of v ] forallc in
  Term.mk_comb (c, Term.mk_abs (v, tm))

let mk_conj (m, n) =
  let conjc = force_const conj_const "mk_conj" in
  list_mk_comb (conjc, [ m; n ])

let mk_disj (m, n) =
  let disjc = force_const disj_const "mk_disj" in
  list_mk_comb (disjc, [ m; n ])

let dEST_IMP_ERR = thm_err "dest_imp" ""

let dest_imp m =
  let (rator, conseq) = with_exn dest_comb m dEST_IMP_ERR in
  if is_comb rator then
    let (rator, ant) = dest_comb rator in
    if KernelTypes.eq_term rator Term.imp then (ant, conseq) else raise dEST_IMP_ERR
  else
    let nc = force_const neg_const "dest_imp" in
    if same_const rator nc then (conseq, get_F ()) else raise dEST_IMP_ERR

let err = thm_err "dest_exists" ""

let dest_exists tm =
  let (rator, rand) = with_exn dest_comb tm err in
  let ec = force_const exists_const "dest_exists" in
  if same_const rator ec then with_exn dest_abs rand err else raise err

let sdest_thm (THM (_, asl, w)) = (asl, w)
let make_thm r seq =
  Count.inc_count r;
  let (t, h, c) = seq in
  THM (t, h, c)

let union_hyp asl1 asl2 = Holset.union (asl1, asl2)

let tag_hyp_union thm_list =
  ( itlist (fun th t -> Tag.merge (tag th) t) (List.tl thm_list) (tag (List.hd thm_list)),
    itlist (fun th s -> union_hyp (hypset th) s) thm_list empty_hyp )

let var_occursl v l = Holset.find (var_occurs v) l <> None

let hypset_exists p s = Holset.find p s <> None
let hypset_map f s = Holset.foldl (fun (i, s0) -> Holset.add (s0, f i)) empty_hyp s

let hyp_frees th = Holset.foldl (fun (h, tms) -> Term.fVL [ h ] tms) empty_tmset (hypset th)

let is_bool tm = Type_dtype.eq_hol_type (type_of tm) bool

let aSSUME tm =
  assert_ (is_bool tm) "ASSUME" "not a proposition";
  make_thm Count.Assume (empty_tag, single_hyp tm, tm)

let mk_eq_nocheck = Term.prim_mk_eq

let refl_nocheck ty tm = make_thm Count.Refl (empty_tag, empty_hyp, mk_eq_nocheck ty tm tm)

let rEFL tm = refl_nocheck (type_of tm) tm

let bETA_CONV tm =
  try make_thm Count.Beta (empty_tag, empty_hyp, mk_eq_nocheck (type_of tm) tm (beta_conv tm))
  with HOL_ERR _ -> eRR "BETA_CONV" "not a beta-redex"

let sUBST replacements template (THM (o_, asl, c) as th) =
  let fvs = Term.fVL [ template ] Term.empty_varset in
  let (ltheta, rtheta, hyps, oracles) =
    itlist
      (fun { redex; residue = THM (ocls, h, c) } ((ltheta, rtheta, hyps, ocls') as tuple) ->
        if Holset.member (fvs, redex) then
          let (lhs, rhs, _) = Term.dest_eq_ty c in
          ((redex |-> lhs) :: ltheta, (redex |-> rhs) :: rtheta, union_hyp h hyps, Tag.merge ocls ocls')
        else tuple)
      replacements ([], [], asl, o_)
  in
  if aconv (subst ltheta template) c then make_thm Count.Subst (oracles, hyps, subst rtheta template)
  else th

let aBS v (THM (ocl, asl, c)) =
  let (lhs, rhs, ty) = try Term.dest_eq_ty c with HOL_ERR _ -> eRR "ABS" "not an equality" in
  let vty = try snd (dest_var v) with HOL_ERR _ -> eRR "ABS" "first argument is not a variable" in
  if var_occursl v asl then eRR "ABS" "The variable is free in the assumptions"
  else
    let l = Term.mk_abs (v, lhs) in
    let r = Term.mk_abs (v, rhs) in
    make_thm Count.Abs (ocl, asl, mk_eq_nocheck (vty @-> ty) l r)

let gEN_ABS opt vlist (THM (ocl, asl, c) as th) =
  let vset = Holset.addList (Term.empty_varset, vlist) in
  let hset = hyp_frees th in
  if Holset.isEmpty (Holset.intersection (vset, hset)) then
    let (lhs, rhs, _ty) = with_exn Term.dest_eq_ty c (thm_err "GEN_ABS" "not an equality") in
    let lhs' = list_mk_binder opt (vlist, lhs) in
    let rhs' = list_mk_binder opt (vlist, rhs) in
    make_thm Count.GenAbs (ocl, asl, mk_eq_nocheck (Term.type_of lhs') lhs' rhs')
  else eRR "GEN_ABS" "variable(s) free in the assumptions"

let iNST_TYPE theta th =
  match (theta, th) with
  | ([], th) -> th
  | (theta, THM (ocl, asl, c)) ->
      let h = hypset_map (inst theta) asl in
      make_thm Count.InstType (ocl, h, inst theta c)

let dISCH w (THM (ocl, asl, c)) =
  assert_ (is_bool w) "DISCH" "not a proposition";
  make_thm Count.Disch
    (ocl, (try Holset.delete (asl, w) with Holset.NotFound -> asl), Term.prim_mk_imp w c)

let mP (THM (o1, asl1, c1)) (THM (o2, asl2, c2)) =
  let (ant, conseq) = dest_imp c1 in
  assert_ (aconv ant c2) "MP" "antecedent of first thm not alpha-convertible to concl. of second";
  make_thm Count.Mp (Tag.merge o1 o2, union_hyp asl1 asl2, conseq)

let aLPHA t1 t2 =
  if aconv t1 t2 then make_thm Count.Alpha (empty_tag, empty_hyp, mk_eq_nocheck (type_of t1) t1 t2)
  else eRR "ALPHA" "Terms not alpha-convertible"

let sYM th =
  try
    let (lhs, rhs, ty) = Term.dest_eq_ty (concl th) in
    make_thm Count.Sym (tag th, hypset th, mk_eq_nocheck ty rhs lhs)
  with HOL_ERR _ -> eRR "SYM" ""

let tRANS th1 th2 =
  try
    let (lhs1, rhs1, ty) = Term.dest_eq_ty (concl th1) in
    let (lhs2, rhs2, _) = Term.dest_eq_ty (concl th2) in
    let _ = assert_ (aconv rhs1 lhs2) "" "" in
    let hyps = union_hyp (hypset th1) (hypset th2) in
    let ocls = Tag.merge (tag th1) (tag th2) in
    make_thm Count.Trans (ocls, hyps, mk_eq_nocheck ty lhs1 rhs2)
  with HOL_ERR _ -> eRR "TRANS" ""

let mK_COMB (funth, argth) =
  try
    let (f, g, ty) = Term.dest_eq_ty (concl funth) in
    let (x, y, _) = Term.dest_eq_ty (concl argth) in
    let fx = Term.mk_comb (f, x) in
    let gy = Term.mk_comb (g, y) in
    make_thm Count.MkComb
      (Tag.merge (tag funth) (tag argth), union_hyp (hypset funth) (hypset argth),
       mk_eq_nocheck (rng ty) fx gy)
  with HOL_ERR _ -> eRR "MK_COMB" ""

let aP_TERM f th =
  try
    let (lhs, rhs, _) = Term.dest_eq_ty (concl th) in
    let ty = rng (type_of f) in
    let fl = Term.mk_comb (f, lhs) in
    let fr = Term.mk_comb (f, rhs) in
    make_thm Count.ApTerm (tag th, hypset th, mk_eq_nocheck ty fl fr)
  with HOL_ERR _ -> eRR "AP_TERM" ""

let aP_THM th tm =
  try
    let (lhs, rhs, ty) = Term.dest_eq_ty (concl th) in
    let ty' = rng ty in
    let lt = Term.mk_comb (lhs, tm) in
    let rt = Term.mk_comb (rhs, tm) in
    make_thm Count.ApThm (tag th, hypset th, mk_eq_nocheck ty' lt rt)
  with HOL_ERR _ -> eRR "AP_THM" ""

let eQ_MP th1 th2 =
  try
    let (lhs, rhs, _) = Term.dest_eq_ty (concl th1) in
    let _ = assert_ (aconv lhs (concl th2)) "" "" in
    make_thm Count.EqMp (Tag.merge (tag th1) (tag th2), union_hyp (hypset th1) (hypset th2), rhs)
  with HOL_ERR _ -> eRR "EQ_MP" ""

let eQ_IMP_RULE th =
  try
    let (lhs, rhs, ty) = Term.dest_eq_ty (concl th) in
    let a = hypset th in
    let o_ = tag th in
    if Type_dtype.eq_hol_type ty Type.bool then
      let r1 = make_thm Count.EqImpRule (o_, a, Term.prim_mk_imp lhs rhs) in
      (r1, make_thm Count.EqImpRule (o_, a, Term.prim_mk_imp rhs lhs))
    else eRR "" ""
  with HOL_ERR _ -> eRR "EQ_IMP_RULE" ""

let sPEC t th =
  let (rator, rand) = dest_comb (concl th) in
  let fc = force_const forall_const "SPEC" in
  assert_ (same_const rator fc) "SPEC" "Theorem not universally quantified";
  try make_thm Count.Spec (tag th, hypset th, beta_conv (Term.mk_comb (rand, t)))
  with HOL_ERR _ -> raise (thm_err "SPEC" "Term argument's type not equal to bound variable's")

let gEN x th =
  let (asl, c) = sdest_thm th in
  if var_occursl x asl then eRR "GEN" "variable occurs free in hypotheses"
  else try make_thm Count.Gen (tag th, asl, mk_forall x c) with HOL_ERR _ -> eRR "GEN" ""

let gENL vs th =
  let (asl, c) = sdest_thm th in
  if List.exists (fun v -> var_occursl v asl) vs then eRR "GENL" "variable occurs free in hypotheses"
  else
    try
      make_thm Count.Gen
        (tag th, asl, list_mk_binder (Some (force_const forall_const "GENL")) (vs, c))
    with HOL_ERR _ -> eRR "GENL" ""

let mesg1 = "First argument not of form `?x. P`"
let mesg2 = "(2nd argument)/(bound var) in body of 1st argument is not theorem's conclusion"
let err = thm_err "EXISTS" mesg1

let eXISTS (w, t) th =
  let (ex, rand) = with_exn dest_comb w err in
  let ec = force_const exists_const "EXISTS" in
  let _ = assert_ (same_const ex ec) "EXISTS" mesg1 in
  let _ = assert_ (aconv (beta_conv (Term.mk_comb (rand, t))) (concl th)) "EXISTS" mesg2 in
  make_thm Count.Exists (tag th, hypset th, w)

let disch (w, wl) = try Holset.delete (wl, w) with Holset.NotFound -> wl

let cHOOSE (v, xth) bth =
  try
    let (x_asl, x_c) = sdest_thm xth in
    let (b_asl, b_c) = sdest_thm bth in
    let (bvar, body) = dest_exists x_c in
    let a2_hyps = disch (subst [ bvar |-> v ] body, b_asl) in
    let newhyps = union_hyp x_asl a2_hyps in
    let occursv = var_occurs v in
    let _ =
      assert_
        ((not (occursv x_c)) && (not (occursv b_c)) && not (hypset_exists occursv a2_hyps))
        "" ""
    in
    make_thm Count.Choose (Tag.merge (tag xth) (tag bth), newhyps, b_c)
  with HOL_ERR _ -> eRR "CHOOSE" ""

let cONJ th1 th2 =
  try
    let c = mk_conj (concl th1, concl th2) in
    make_thm Count.Conj (Tag.merge (tag th1) (tag th2), union_hyp (hypset th1) (hypset th2), c)
  with HOL_ERR _ -> eRR "CONJ" ""

let conj1 tm =
  let (c, m) = dest_comb (rator tm) in
  let cc = force_const conj_const "CONJUNCT1" in
  if same_const c cc then m else eRR "" ""

let cONJUNCT1 th =
  try
    let c = conj1 (concl th) in
    make_thm Count.Conjunct1 (tag th, hypset th, c)
  with HOL_ERR _ -> eRR "CONJUNCT1" ""

let conj2 tm =
  let (rator', m) = dest_comb tm in
  let cc = force_const conj_const "CONJUNCT2" in
  if same_const (rator rator') cc then m else eRR "" ""

let cONJUNCT2 th =
  try
    let c = conj2 (concl th) in
    make_thm Count.Conjunct2 (tag th, hypset th, c)
  with HOL_ERR _ -> eRR "CONJUNCT2" ""

let dISJ1 th w =
  try
    let c = mk_disj (concl th, w) in
    make_thm Count.Disj1 (tag th, hypset th, c)
  with HOL_ERR _ -> eRR "DISJ1" ""

let dISJ2 w th =
  try
    let c = mk_disj (w, concl th) in
    make_thm Count.Disj2 (tag th, hypset th, c)
  with HOL_ERR _ -> eRR "DISJ2" ""

let dest_disj tm =
  let (rator, n) = dest_comb tm in
  let (c, m) = dest_comb rator in
  let dc = force_const disj_const "dest_disj" in
  if same_const c dc then (m, n) else eRR "" ""

let dISJ_CASES dth ath bth =
  try
    let _ = assert_ (aconv (concl ath) (concl bth)) "" "" in
    let (disj1, disj2) = dest_disj (concl dth) in
    make_thm Count.DisjCases
      ( itlist Tag.merge [ tag dth; tag ath; tag bth ] empty_tag,
        union_hyp (hypset dth) (union_hyp (disch (disj1, hypset ath)) (disch (disj2, hypset bth))),
        concl ath )
  with HOL_ERR _ -> eRR "DISJ_CASES" ""

let nOT_INTRO th =
  try
    let (ant, c) = dest_imp (concl th) in
    assert_ (KernelTypes.eq_term c (get_F ())) "" "";
    let n = mk_neg ant in
    make_thm Count.NotIntro (tag th, hypset th, n)
  with HOL_ERR _ -> eRR "NOT_INTRO" ""

let nOT_ELIM th =
  let nc = force_const neg_const "NOT_ELIM" in
  let (rator, rand) = with_exn dest_comb (concl th) (thm_err "NOT_ELIM" "") in
  if same_const rator nc then make_thm Count.NotElim (tag th, hypset th, Term.prim_mk_imp rand (get_F ()))
  else eRR "NOT_ELIM" ""

let cCONTR w fth =
  assert_ (KernelTypes.eq_term (concl fth) (get_F ())) "CCONTR" "";
  try
    let h = disch (mk_neg w, hypset fth) in
    make_thm Count.Ccontr (tag fth, h, w)
  with HOL_ERR _ -> eRR "CCONTR" ""

let iNST theta th =
  match theta with
  | [] -> th
  | theta ->
      if List.for_all (fun { redex; _ } -> is_var redex) theta then
        let substf = subst theta in
        try
          let h = hypset_map substf (hypset th) in
          make_thm Count.Inst (tag th, h, substf (concl th))
        with HOL_ERR _ -> eRR "INST" ""
      else eRR "INST" "can only instantiate variables"

let beta th =
  try
    let (lhs, rhs, ty) = Term.dest_eq_ty (concl th) in
    make_thm Count.Beta (tag th, hypset th, mk_eq_nocheck ty lhs (Term.lazy_beta_conv rhs))
  with HOL_ERR _ -> eRR "Beta" ""

let mk_comb thm =
  try
    let (lhs, rhs, ty) = Term.dest_eq_ty (concl thm) in
    let (rator, rand) = dest_comb rhs in
    let mkthm th1' th2' =
      try
        let (lhs1, rhs1, _) = Term.dest_eq_ty (concl th1') in
        let _ = assert_ (aconv lhs1 rator) "" "" in
        let (lhs2, rhs2, _) = Term.dest_eq_ty (concl th2') in
        let _ = assert_ (aconv lhs2 rand) "" "" in
        let (ocls, hyps) = tag_hyp_union [ thm; th1'; th2' ] in
        make_thm Count.MkComb (ocls, hyps, mk_eq_nocheck ty lhs (Term.mk_comb (rhs1, rhs2)))
      with HOL_ERR _ -> eRR "Mk_comb" ""
    in
    let aty = type_of rand in
    let th1 = refl_nocheck (aty @-> ty) rator in
    let th2 = refl_nocheck aty rand in
    (th1, th2, mkthm)
  with HOL_ERR _ -> eRR "Mk_comb" ""

let mk_abs thm =
  try
    let (lhs, rhs, ty) = Term.dest_eq_ty (concl thm) in
    let (bvar, body) = dest_abs rhs in
    let mkthm th1' =
      try
        let (lhs1, rhs1, _) = Term.dest_eq_ty (concl th1') in
        let _ = assert_ (aconv lhs1 body) "" "" in
        let _ = assert_ (not (var_occursl bvar (hypset th1'))) "" "" in
        let (ocls, hyps) = tag_hyp_union [ thm; th1' ] in
        make_thm Count.Abs (ocls, hyps, mk_eq_nocheck ty lhs (Term.mk_abs (bvar, rhs1)))
      with HOL_ERR _ -> eRR "Mk_abs" ""
    in
    let th1 = refl_nocheck (rng ty) body in
    (bvar, th1, mkthm)
  with HOL_ERR _ -> eRR "Mk_abs" ""

let specialize t th =
  try
    let (rator, rand) = dest_comb (concl th) in
    let fc = force_const forall_const "Specialize" in
    assert_ (same_const rator fc) "" "";
    make_thm Count.Spec (tag th, hypset th, Term.lazy_beta_conv (Term.mk_comb (rand, t)))
  with HOL_ERR _ -> eRR "Specialize" ""

let mk_axiom_thm (r, c) =
  assert_ (Type_dtype.eq_hol_type (type_of c) bool) "mk_axiom_thm" "Not a proposition!";
  make_thm Count.Axiom (Tag.ax_tag r, empty_hyp, c)

let mk_defn_thm (witness_tag, c) =
  assert_ (Type_dtype.eq_hol_type (type_of c) bool) "mk_defn_thm" "Not a proposition!";
  make_thm Count.Definition (witness_tag, empty_hyp, c)

let is_sealed s = KernelSig.is_sealed_thy s

let getCT () = Context.current_thy (Context.snapshot ())

let setCT s =
  if String.equal s "min" || is_sealed s then
    raise (mk_HOL_ERR "Thm" "setCT" ("cannot set current theory to sealed \"" ^ s ^ "\""))
  else Context.update (Context.map_current_thy (fun _ -> Some s))

let eRR = mk_HOL_ERR "Thm"
let tYDEF_ERR = eRR "prim_type_definition"
let dEF_ERR = eRR "new_definition"
let sPEC_ERR = eRR "new_specification"

let current_thy_or_die fname =
  match getCT () with
  | None -> raise (eRR fname "no current theory (kernel state uninitialised)")
  | Some s -> s

let tYDEF_FORM_ERR = tYDEF_ERR "expected a theorem of the form \"?x. P x\""
let dEF_FORM_ERR = dEF_ERR "expected a term of the form \"v = M\""

let mk_exists ((bvar, _) as absrec) =
  let ec = force_const exists_const "mk_exists" in
  let c = inst [ alpha |-> type_of bvar ] ec in
  Term.mk_comb (c, Term.mk_abs absrec)

let rec nstrip_exists n t =
  match n with
  | 0 -> ([], t)
  | n ->
      let (bvar, body) = dest_exists t in
      let (l, t'') = nstrip_exists (n - 1) body in
      (bvar :: l, t'')

let check_null_hyp th f = if hyp th = [] then () else raise (f "theorem must have no assumptions")

let check_free_vars tm f =
  match free_vars tm with
  | [] -> ()
  | v ->
      raise
        (f
           (String.concat ""
              ("Free variables in rhs of definition: "
              :: commafy (List.map (fun x -> quote (fst (dest_var x))) v))))

let check_vars tm vars f =
  match Lib.set_diff KernelTypes.eq_term (free_vars tm) vars with
  | [] -> ()
  | extras ->
      raise
        (f
           (String.concat ""
              ("Unbound variable(s) in definition: "
              :: commafy (List.map (fun x -> quote (fst (dest_var x))) extras))))

let check_tyvars body_tyvars ty f =
  match Lib.set_diff Type_dtype.eq_hol_type body_tyvars (Type.type_vars ty) with
  | [] -> ()
  | extras ->
      raise
        (f
           (String.concat ""
              ("Unbound type variable(s) in definition: "
              :: commafy (List.map (fun x -> quote (Type.dest_vartype x)) extras))))

(* Char.isGraph: printable ASCII other than space. *)
let okConstName cnm = String.for_all (fun c -> c > ' ' && c <= '~') cnm

let prim_type_definition (tyop, thm) =
  let thy = current_thy_or_die "prim_type_definition" in
  let name = { KernelSig.thy; name = tyop } in
  let c = concl thm in
  let _ = Term.uptodate_term c || raise (tYDEF_ERR "Witness theorem is out-of-date") in
  let (bv, body) = with_exn dest_exists c tYDEF_FORM_ERR in
  let (p, v) = with_exn dest_comb body tYDEF_FORM_ERR in
  let _ = assert_exn (KernelTypes.eq_term bv) v tYDEF_FORM_ERR in
  let pty = type_of p in
  let (dom, rng) = with_exn Type.dom_rng pty tYDEF_FORM_ERR in
  let tyvars = Listsort.sort Type.compare (type_vars_in_term p) in
  let _checked = check_null_hyp thm tYDEF_ERR in
  let _checked = assert_exn (fun l -> l = []) (free_vars p) (tYDEF_ERR "subset predicate must be a closed term") in
  let _checked =
    assert_exn okConstName tyop (tYDEF_ERR ("Type operator name: \"" ^ tyop ^ "\" invalid"))
  in
  let _checked =
    assert_exn
      (fun (a, b) -> Type_dtype.eq_hol_type a b)
      (rng, bool) (tYDEF_ERR "subset predicate has the wrong type")
  in
  let newty = Type.prim_mk_new_type name tyvars in
  let repty = newty @-> dom in
  let rep = mk_primed_var ("rep", repty) in
  let tYDEF =
    inst [ alpha |-> dom; Type.mk_vartype "'b" |-> newty ] (force_const tydef_const "prim_type_definition")
  in
  mk_defn_thm (tag thm, mk_exists (rep, list_mk_comb (tYDEF, [ p; rep ])))

let bind thy s ty = Term.prim_new_const { KernelSig.name = s; thy } ty

let prim_specification cnames th =
  let thyname = current_thy_or_die "prim_specification" in
  let con = concl th in
  let _checked = check_null_hyp th sPEC_ERR in
  let _checked = check_free_vars con sPEC_ERR in
  let _checked =
    assert_exn
      (fun (a, b) -> a = b)
      (List.length (mk_set String.equal cnames), List.length cnames)
      (sPEC_ERR "duplicate constant names in specification")
  in
  let _checked =
    match List.find_opt (fun n -> not (okConstName n)) cnames with
    | None -> ()
    | Some n -> raise (sPEC_ERR ("Constant name: \"" ^ n ^ "\" invalid"))
  in
  let (v, body) =
    with_exn (nstrip_exists (List.length cnames)) con
      (sPEC_ERR "too few existentially quantified variables")
  in
  let vOK v' v = check_tyvars v' (type_of v) sPEC_ERR in
  let _checked = List.iter (vOK (type_vars_in_term body)) v in
  let addc v s = v |-> bind thyname s (snd (dest_var v)) in
  mk_defn_thm (tag th, subst (map2 addc v cnames) body)

let gen_prim_specification th =
  let thyname = current_thy_or_die "gen_prim_specification" in
  let body = concl th in
  let hyps = hypset th in
  let _ = Term.uptodate_term body || raise (sPEC_ERR "Out-of-date conclusion to theorem") in
  let stys =
    let foldthis (tm, stys) =
      let (l, r) = with_exn dest_eq tm (sPEC_ERR "non-equational hypothesis") in
      let (s, ty) = with_exn dest_var l (sPEC_ERR "lhs of hyp not a variable") in
      let _checked = check_free_vars r sPEC_ERR in
      let _checked = check_tyvars (type_vars_in_term r) ty sPEC_ERR in
      let _ = Term.uptodate_term tm || raise (sPEC_ERR "Out-of-date hypothesis") in
      (s, ty) :: stys
    in
    Holset.foldl foldthis [] hyps
  in
  let cnames = List.map fst stys in
  let _checked =
    assert_exn
      (fun (a, b) -> a = b)
      (List.length (mk_set String.equal cnames), List.length cnames)
      (sPEC_ERR "duplicate constant names in specification")
  in
  let _checked =
    match List.find_opt (fun n -> not (okConstName n)) cnames with
    | None -> ()
    | Some n -> raise (sPEC_ERR ("Constant name: \"" ^ n ^ "\" invalid"))
  in
  let _checked = check_vars body (List.map mk_var stys) sPEC_ERR in
  let addc (s, ty) = mk_var (s, ty) |-> bind thyname s ty in
  (cnames, mk_defn_thm (tag th, subst (List.map addc stys) body))
