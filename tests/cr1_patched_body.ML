(* cr1_patched: concept's record Concept.template_rules: concept's function on indexed facts is called first and whatever the flags of the
   package say; the record of a theory that comes later. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
fun proof st = x "lemma True proof -" st;

(*concept's function: the parts `mon t` of a fact enter the table of the second package, whose hook removes a premise that the table has*)
val calls = Unsynchronized.ref ([]: string list);
fun is_mon th = (case head_of (HOLogic.dest_Trueprop (Thm.concl_of th)) of Const (c, _) => Long_Name.base_name c = "mon" | _ => false);
fun extract ths ctxt =
  let
    val _ = Unsynchronized.change calls (cons (commas (map (show ctxt) ths)));
    val parts = maps (Template_Store.parts_of (Context.Proof ctxt)) ths;
  in Context.proof_map (Cpt.Known.map (fold (fn th => Termtab.update (Thm.prop_of th, th)) (filter is_mon parts))) ctxt end;
fun called name expected st =
  let val got = rev (! calls); val _ = calls := [] in
    writeln ("      concept's function at " ^ (if null got then "nothing" else space_implode " | " got) ^ (if got = expected then "" else "      <<< expected: " ^ space_implode " | " expected));
    verdict name (got = expected); st
  end;
fun T () = begin "T" [probe] |> x "consts mon :: `nat set => bool` hom :: `nat set => nat set => (nat => nat) => bool` G :: `nat set` K :: `nat set` f :: `nat => nat`"
  |> axioms ["homD: `mon S ==> hom S K f ==> x : S ==> f x : K`", "both: `mon G & hom G K f`", "h: `hom G K f`"]
  |> x "declare homD [template on `hom _ _ _`]"
  |> (fn st => state_of (Context.theory_map (Concept.add_indexed_facts 0 extract) (Toplevel.theory_of st))) |> clean "the constants" |> (fn st => (calls := []; silent st));
val on = x "declare [[auto_apply_templates]]"; val at_context = x "declare [[auto_apply_templates_at_context]]";
val fact = "mon G & hom G K f";

val _ = writeln "\nO1  the flag on: concept's function, then the templates: no premise about a concept is left";
val _ = T () |> on |> proof |> x "note c = both" |> called "O1 the call" [fact] |> gives "O1" 1 [] |> expect "O1" [("c.homD", "?x : G ==> f ?x : K")] |> clean "O1";
val _ = writeln "\nO2  the templates by hand in the note, before the fact is indexed: the premise is left";
val _ = T () |> proof |> x "note both [apply_templates]" |> called "O2 the call" [fact] |> gives "O2" 1 [] |> expect "O2" [("both.homD", "[| mon G; ?x : G |] ==> f ?x : K")] |> clean "O2";
val _ = writeln "\nO3  both flags off: concept's function is called at each indexed fact, no template is applied";
val _ = T () |> x "lemma t: `hom G K f` by (rule h)" |> called "O3 at a fact of a theory" [] |> proof |> x "note c = both" |> called "O3 a note" [fact] |> x "note d = both h" |> called "O3 a note of two theorems" ["mon G & hom G K f, hom G K f"]
  |> x "assume e: `mon K`" |> called "O3 an assumption" ["mon K"] |> gives "O3" 0 [] |> clean "O3";
val _ = writeln "\nO4  a header: concept's function whatever the flags; the templates by the header's flag";
val _ = T () |> x "context assumes c: `mon G & hom G K f` begin" |> called "O4 off" [fact] |> gives "O4 off" 0 [] |> x "end" |> clean "O4 off";
val _ = T () |> at_context |> x "context assumes c: `mon G & hom G K f` begin" |> called "O4 on" [fact] |> gives "O4 on" 1 [] |> expect "O4 on" [("c.homD", "?x : G ==> f ?x : K")] |> x "end" |> clean "O4 on";

val _ = writeln "\nR  a record that comes with a later theory: Early is a theory on the package alone, Late imports it and the theory with the record";
val package = hd (Theory.parents_of probe);
fun has_record thy = is_some (Concept_Functions.lookup thy);
val _ = verdict "R the package's theory has none, the theory of the bodies has it" (not (has_record package) andalso has_record probe);
val early = begin "Early" [package]
  |> x "consts mon :: `nat => bool` grp :: `nat => bool` hom :: `nat => bool` gm :: `nat => nat` WM :: `nat => bool` WH :: `nat => bool` g :: nat"
  |> axioms ["gG: `grp g`", "mG: `mon g`", "hG: `hom g`", "wm: `mon x ==> WM x`", "wh: `mon x ==> hom x ==> WH x`", "grp_mon: `grp x ==> mon (gm x)`"]
  |> x "declare wm [template] wh [template on `hom _`]" |> silent
  (*what is said and made there is not observed: the observers are of the theory of the bodies*)
  |> cmd "gG" |> cmd "hG" |> expect "R Early: no way of fitting, no post-processing" [("gG.wm", undef), ("hG.wh", "mon g ==> WH g")] |> clean "R Early" |> finish;
fun late parents = begin "Late" parents |> check "R Late has the record" (has_record o Toplevel.theory_of) |> gives "R Late: nothing is completed for it" 0 []
  |> (fn st =>
      let
        val thy = Toplevel.theory_of st; val grp_mon = Global_Theory.get_thm thy "grp_mon"; val mG = Global_Theory.get_thm thy "mG";
        fun way _ part = (case Thm.concl_of part of _ $ (Const (c, _) $ _) => if Long_Name.base_name c = "grp" then [grp_mon] else [] | _ => []);
      in thy |> Context.theory_map (Concept.add_fitting 0 way) |> Context.theory_map (Cpt.Known.map (Termtab.update (Thm.prop_of mG, mG))) |> state_of end)
  |> silent |> cmd "gG" |> gives "R Late: the way" 1 [] |> expect "R Late" [("gG.wm", "WM (gm g)")]
  (*the instance made in Early stays as it is*)
  |> cmd "hG" |> gives "R Late: the instance of Early" 0 [] |> expect "R Late" [("hG.wh", "mon g ==> WH g")]
  |> axioms ["wh': `mon x ==> hom x ==> WH (x + 1)`"] |> x "declare wh' [template on `hom _`]" |> gives "R Late: a rule declared there" 1 [] |> expect "R Late: post-processed" [("hG.wh'", "WH (g + 1)")] |> clean "R Late";
val _ = late [early, probe]; val _ = late [probe, early];
val _ = summary ();
