(* lexis.ml -- port of vendor/HOL/src/prekernel/Lexis.sml: the character
   tables and allowed_user_type_var (used by Type.mk_vartype). *)

let bzero = 0
let bone = 1

(* Portable.ordof: String.sub, raising on a bad index. *)
let ordof (s, i) = Char.code s.[i]

let alphabet = Bytes.make 128 '\000'
let tyvar_ids = Bytes.make 128 '\000'

let setup table p =
  for i = 0 to 127 do
    if p (Char.chr i) then Bytes.set table i (Char.chr bone) else ()
  done

let is_alphabetic = function 'a' .. 'z' | 'A' .. 'Z' -> true | _ -> false
let is_numeric = function '0' .. '9' -> true | _ -> false

let is_alphanumeric_no_prime ch = is_alphabetic ch || is_numeric ch || ch = '_'

let _ = setup alphabet is_alphabetic
let _ = setup tyvar_ids is_alphanumeric_no_prime

let prime = ordof ("'", 0)

let allowed_user_type_var str =
  let rec loop i =
    Char.code (Bytes.get tyvar_ids (ordof (str, i))) = bone && loop (i + 1)
  in
  (try ordof (str, 0) = prime with _ -> false)
  && (try Char.code (Bytes.get alphabet (ordof (str, 1))) = bone with _ -> false)
  && (try loop 2 with _ -> true)
