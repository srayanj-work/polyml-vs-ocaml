(* nonce.ml -- port of vendor/HOL/src/prekernel/Nonce.sml. *)

type 'a t = 'a ref

let mk v = ref v
let dest r = !r
