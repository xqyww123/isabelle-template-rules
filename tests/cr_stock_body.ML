(* cr_stock: an Isabelle without the dynamic dispatcher has no record of concept: what the bodies put into its data is not found.
   A fact fits as it stands and through the dest rules, an instance is not post-processed, there is no block of a concept. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
fun proof st = x "lemma True proof -" st;
val _ = verdict "no record" (is_none (Concept_Functions.lookup probe));
val asked = Unsynchronized.ref 0;
fun T () = begin "T" [probe] |> x "consts mon :: `nat => bool` grp :: `nat => bool` hom :: `nat => bool` gm :: `nat => nat` WM :: `nat => bool` WH :: `nat => bool` g :: nat"
  |> axioms ["gG: `grp g`", "mG: `mon g`", "hG: `hom g & grp g`", "wm: `mon x ==> WM x`", "wh: `mon x ==> hom x ==> WH x`", "grp_mon: `grp x ==> mon (gm x)`"]
  |> x "declare wm [template] wh [template on `hom _`]"
  |> (fn st =>
      let
        val thy = Toplevel.theory_of st; val grp_mon = Global_Theory.get_thm thy "grp_mon"; val mG = Global_Theory.get_thm thy "mG";
        fun way _ _ = (asked := ! asked + 1; [grp_mon]);
      in
        thy |> Context.theory_map (Concept.add_fitting 0 way #> Cpt.Known.map (Termtab.update (Thm.prop_of mG, mG)) #> Concept.add_indexed_facts 0 (fn _ => fn ctxt => (asked := ! asked + 1; ctxt)))
        |> state_of
      end) |> silent;
val _ = T () |> cmd "gG" |> gives "no way of fitting" 0 ["No template rule applies to the template argument\n  `grp g`"]
  |> cmd "hG" |> gives "no post-processing" 1 [] |> expect "no post-processing" [("hG.wh", "mon g ==> WH g")]
  |> proof |> x "note a = gG" |> x "note hG [apply_templates]" |> gives "in a proof" 0 [] |> check "none of its functions is called" (fn _ => ! asked = 0) |> clean "without the record";
val _ = verdict "no block of a concept" (is_none (Template_Record.block_of (Proof_Context.init_global probe)));
val _ = summary ();
