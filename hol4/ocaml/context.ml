(* context.ml -- port of vendor/HOL/src/prekernel/Context.sml, reduced to
   what a single-threaded kernel needs: one global context with the type
   and term signatures and the current theory.  The ambient-read path keeps
   HOL4's two cheap tests (report level, pinned-context count); snapshot/
   restore, session data, per-thread pins and the RWLock are not ported. *)

type t = {
  termsig : Type_dtype.holty KernelSig.symboltable;
  typesig : int KernelSig.symboltable;
  current_thy : string option;
}

let termsig ({ termsig; _ } : t) = termsig
let typesig ({ typesig; _ } : t) = typesig
let current_thy ({ current_thy; _ } : t) = current_thy

let map_termsig f { termsig; typesig; current_thy } =
  { termsig = f termsig; typesig; current_thy }

let map_typesig f { termsig; typesig; current_thy } =
  { termsig; typesig = f typesig; current_thy }

let map_current_thy f { termsig; typesig; current_thy } =
  { termsig; typesig; current_thy = f current_thy }

let initial : t =
  { termsig = KernelSig.empty_table; typesig = KernelSig.empty_table; current_thy = None }

let ctx : t ref = ref initial

let sig_action = ref 0
let overrides = ref 0
let pinned : t ref option ref = ref None

let current_pin () = if !overrides = 0 then None else !pinned

let ambient () = match current_pin () with Some r -> !r | None -> !ctx

let snapshot () = ambient ()

let live () = if !sig_action > 0 then ambient () else ambient ()

let update f = match current_pin () with Some r -> r := f !r | None -> ctx := f !ctx

let gen_update f =
  match current_pin () with
  | Some r ->
      let (c, a) = f !r in
      r := c;
      a
  | None ->
      let (c, a) = f !ctx in
      ctx := c;
      a
