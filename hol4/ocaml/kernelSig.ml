(* kernelSig.ml -- port of vendor/HOL/src/prekernel/KernelSig.sml: the
   two-level symbol tables behind the type and constant signatures.  The
   canonical-epoch machinery for theories loaded from disk (insert_sealed
   and friends) is not ported: replay never loads theory files. *)

open Portable

type kernelname = { thy : string; name : string }

let name_compare ({ thy = thy1; name = n1 }, { thy = thy2; name = n2 }) =
  match string_compare (n1, n2) with EQUAL -> string_compare (thy1, thy2) | x -> x

let name_toString { thy; name } = thy ^ "$" ^ name

type kernelid = { kname : kernelname; epoch : int }

let name_of_id ({ kname; _ } : kernelid) = kname
let epoch_of ({ epoch; _ } : kernelid) = epoch
let name_of ({ kname = { name; _ }; _ } : kernelid) = name
let seg_of ({ kname = { thy; _ }; _ } : kernelid) = thy
let id_toString id = name_toString (name_of_id id)

let id_compare (id1, id2) =
  match name_compare (name_of_id id1, name_of_id id2) with
  | EQUAL -> int_compare (epoch_of id1, epoch_of id2)
  | x -> x

(* SML structural equality on kernelid records. *)
let eq_kernelid (a : kernelid) (b : kernelid) =
  a == b
  || (String.equal a.kname.name b.kname.name
     && String.equal a.kname.thy b.kname.thy && a.epoch = b.epoch)

let alloc_counter = ref 0
let retire_counter = ref 0
let next_alloc () =
  let n = !alloc_counter + 1 in
  alloc_counter := n;
  n
let next_retire () =
  let n = !retire_counter + 1 in
  retire_counter := n;
  n

let sealed_ref : string Holset.set ref = ref (Holset.empty string_compare)
let mark_sealed_thy s = sealed_ref := Holset.add (!sealed_ref, s)
let is_sealed_thy s = Holset.member (!sealed_ref, s)

let sealed_check op_name thy =
  if Holset.member (!sealed_ref, thy) then
    raise
      (Feedback.mk_HOL_ERR "KernelSig" op_name
         ("target theory \"" ^ thy ^ "\" is sealed; cross-theory mints/retires refused"))
  else ()

type 'a thytable = (kernelid * 'a) Symtab.table

type 'a symboltable =
  | KTab of {
      thymap : 'a thytable Symtab.table;
      invmap : string list Symtab.table;
      size : int;
      retire_epoch : int;
    }

exception NoSuchThy of string
exception NotPresent of kernelname

type 'a symtab_error = Success of 'a | Failure of exn

let isSuccess = function Success _ -> true | _ -> false
let symtab_epoch (KTab { retire_epoch; _ }) = retire_epoch

let empty_table =
  KTab { thymap = Symtab.empty; invmap = Symtab.empty; size = 0; retire_epoch = 0 }

let peek ((KTab { thymap; _} : 'a symboltable), ({ thy; name } as knm)) =
  match Symtab.lookup thymap thy with
  | None -> Failure (NoSuchThy thy)
  | Some m -> (
      match Symtab.lookup m name with None -> Failure (NotPresent knm) | Some r -> Success r)

let uptodate_id tab ({ kname; epoch } : kernelid) =
  match peek (tab, kname) with
  | Failure _ -> false
  | Success ((kid : kernelid), _) -> kid.epoch = epoch

let find (tab, knm) = match peek (tab, knm) with Failure e -> raise e | Success r -> r

let remove ((KTab { thymap; invmap; retire_epoch = _; size } as t), ({ thy; name } as knm)) =
  match Symtab.lookup thymap thy with
  | None -> (t, Failure (NoSuchThy thy))
  | Some m -> (
      match Symtab.lookup m name with
      | None -> (t, Failure (NotPresent knm))
      | Some kid ->
          let m' = Symtab.delete name m in
          ( KTab
              {
                thymap = Symtab.update (thy, m') thymap;
                invmap = Symtab.remove_list String.equal (name, thy) invmap;
                size = size - 1;
                retire_epoch = next_retire ();
              },
            Success kid ))

let numItems (KTab { size; _ } : 'a symboltable) = size

let foldl f acc (KTab { thymap; _ } : 'a symboltable) =
  let perthyfold (thy, m) a = Symtab.fold (fun (nm, id) a -> f ({ thy; name = nm }, id, a)) m a in
  Symtab.fold perthyfold thymap acc

let retire_name ({ thy; _ } as n) tab =
  sealed_check "retire_name" thy;
  remove (tab, n)

let insert (({ thy; name } as n), v) (tab0 : 'a symboltable) =
  let () = sealed_check "insert" thy in
  let (KTab { retire_epoch; size; invmap; thymap }) = fst (remove (tab0, n)) in
  let id = { kname = n; epoch = next_alloc () } in
  let thymap' =
    Symtab.map_default (thy, Symtab.make [ (name, (id, v)) ]) (Symtab.update (name, (id, v))) thymap
  in
  let invmap' = Symtab.insert_list String.equal (name, thy) invmap in
  (KTab { size = size + 1; invmap = invmap'; thymap = thymap'; retire_epoch }, id)

let listName tab nm =
  let (KTab { invmap; _ }) = tab in
  let thys = match Symtab.lookup invmap nm with None -> [] | Some xs -> xs in
  let knms = List.map (fun thy -> { thy; name = nm }) thys in
  List.map (fun k -> (k, find (tab, k))) knms

let nameExists (KTab { invmap; _ }) n = Symtab.defined invmap n
