(* symtab.ml -- port of vendor/HOL/src/portableML/Symtab.sml. *)

include Table.Make (struct
  type key = string
  let ord = Portable.string_compare
end)
