(* Run by scripts/build-hol4-replay.sh through `hol run --poly`: load HOL4's
   compiled PFTReplay (and with it the standard kernel), add the driver, and
   export a native executable, as HOL4's tools-poly/execompile.ML does. *)
val () = load "PFTReplay";
val () = use "replayMain.sml";
val () = PolyML.shareCommonData PolyML.rootFunction;
val () = PolyML.export ("replay-hol4-poly", main);
