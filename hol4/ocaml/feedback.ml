(* feedback.ml -- port of vendor/HOL/src/prekernel/Feedback_dtype.sml and
   Feedback.sml (exceptions and warnings; no pretty-printing or traces). *)

open Portable

type locn = Loc_Unknown

type origin = {
  origin_structure : string;
  origin_function : string;
  source_location : locn;
}

type hol_error = HOL_ERROR of { origins : origin list; message : string }

let mk_origin s1 s2 loc =
  { origin_structure = s1; origin_function = s2; source_location = loc }

let origins_of (HOL_ERROR { origins; _ }) = origins
let message_of (HOL_ERROR { message; _ }) = message

let mk_hol_error s1 s2 loc mesg =
  HOL_ERROR { origins = [ mk_origin s1 s2 loc ]; message = mesg }

let wrap_hol_error s f l (HOL_ERROR { origins; message }) =
  HOL_ERROR { origins = mk_origin s f l :: origins; message }

exception HOL_ERR of hol_error

let mk_HOL_ERR s1 s2 s3 = HOL_ERR (mk_hol_error s1 s2 Loc_Unknown s3)

let emit_WARNING = ref true
let wARNINGs_as_ERRs = ref false

let fail () = raise (mk_HOL_ERR "??" "??" "fail")
let failwith s = raise (mk_HOL_ERR "??" "failwith" s)

(* General.exnMessage for the exceptions the kernel can raise. *)
let exn_message e =
  match e with
  | Fail s -> "Fail: " ^ s
  | Subscript -> "Subscript"
  | e -> Printexc.to_string e

let wrap_exn_loc s f l e =
  match e with
  | Interrupt -> raise Interrupt
  | HOL_ERR holerr -> HOL_ERR (wrap_hol_error s f l holerr)
  | exn -> HOL_ERR (mk_hol_error s f l (exn_message exn))

let wrap_exn s f = wrap_exn_loc s f Loc_Unknown

(* HOL4's default WARNING_to_string, written to stderr. *)
let hOL_WARNING s1 s2 s3 =
  if !wARNINGs_as_ERRs then raise (mk_HOL_ERR s1 s2 s3)
  else if !emit_WARNING then (
    prerr_string
      ("<<HOL warning: " ^ s1 ^ "." ^ s2 ^ ": " ^ s3 ^ ">>\n");
    flush stderr)
  else ()
