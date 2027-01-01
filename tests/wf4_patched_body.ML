(* wf4_patched: the way of fitting: what is said by hand of a rule through the way (Q1), a rule that the list of an instance of the same level declares (Q2),
   an error that the way raises (Q3), several theorems that the way gives at one part and one rule (Q4) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/wf_pre.ML");
val _ = writeln "BODY";
val base = begin "Base4" [base] |> x "consts W3 :: `(G => M) => G => bool`" |> axioms ["sev: `mon (f x) ==> W3 f x`", "grp_rm: `grp G ==> mon (rm (gm G))`"] |> finish;
fun T ents rules = begin "T" [base] |> entails ents |> templates rules |> silent;

val _ = writeln "\nQ1a  several unifiers at what the way gives: the warning prints that, and nothing else is said";
val sev = "Failed to apply template rule `sev` to the following template argument\n  `mon (gm G0)`\nbecause the argument and the trigger premise of the rule have multiple unifiers";
val _ = T ancestors ["sev"] |> proof |> hand "hG" |> gives "Q1a" 0 [sev] |> clean "Q1a";
val _ = writeln "\nQ1c  a rule that closes the premise of the family, then one through the way that keeps it: nothing is said";
val _ = T ancestors ["wi"] |> proof |> hand "fam" |> gives "Q1c wi alone" 1 [] |> x "note wm [template]" |> hand "fam" |> gives "Q1c wm added" 1 [] |> clean "Q1c";

val _ = writeln "\nQ2b  the rule reaches what the way gives, with no other rule at mon";
val _ = level ["wg"] "grp G1" |> made "Q2b" 5 |> expect "Q2b" [("k.two.wg", "WG G1"), ("k.two.lr", "WM (gm G1)")] |> silent |> hand "k" |> made "Q2b the fact again" 0 |> clean "Q2b";
(*with or without a way: a node that has nothing to do when its level begins is passed*)
val _ = writeln "\nQ2c  no rule at the part when the level begins: the instance is made at the next hand-over";
val _ = level [] "mon (gm G1)" |> made "Q2c" 3 |> expect "Q2c" [("k.two.lr", undef)] |> silent |> hand "k" |> made "Q2c the fact again" 1 |> expect "Q2c again" [("k.two.lr", "WM (gm G1)")] |> clean "Q2c";
val _ = writeln "\nQ2d, Q2e  a rule at sg alone, through the way: the part, and what the way gives";
val _ = level ["ws"] "mon (gm G1)" |> made "Q2d at the part" 5 |> expect "Q2d" [("k.two.ws", "WS (ms (gm G1))"), ("k.two.lr", "WM (gm G1)")] |> clean "Q2d";
val _ = level ["ws"] "grp G1" |> made "Q2e through the way" 5 |> expect "Q2e" [("k.two.ws", "WS (ms (gm G1))"), ("k.two.lr", "WM (gm G1)")] |> clean "Q2e";

(*a second way, which raises an error at one part: it is not caught and ends the command*)
val _ = writeln "\nQ3  an error raised by the way";
val breaks_at = Unsynchronized.ref "";
fun broken ctxt part = if show ctxt part = ! breaks_at then error "the way broke" else [];
val base3 = begin "Base5" [base] |> (fn st => state_of (Context.theory_map (Concept.add_fitting 1 broken) (Toplevel.theory_of st))) |> finish;
fun T3 rules = begin "T" [base3] |> entails ancestors |> templates rules |> silent;
fun breaks s st = (breaks_at := s; st);
val _ = T3 ["wm", "wg"] |> breaks "grp G1" |> proof |> errs "Q3 by hand" "the way broke" "note hG1 [apply_templates]" |> errs "Q3 automatic" "the way broke" "note hG1 [apply_templates?]"
  |> hand "hG" |> gives "Q3 another fact" 2 [] |> clean "Q3 in a proof";
val _ = T3 ["wm", "wg"] |> breaks "grp G1" |> errs "Q3 the command" "the way broke" "template_instantiation hG1" |> clean "Q3 the command";
val _ = T3 ["wm", "wg"] |> breaks "grp G1" |> x "declare [[auto_apply_templates]]" |> proof |> errs "Q3 the flag, a plain note" "the way broke" "note a = hG1" |> clean "Q3 the flag";
val _ = T3 ["wg"] |> breaks "" |> cmd "hG1" |> gives "Q3 the fact opened while the way works" 1 [] |> breaks "grp G1"
  |> errs "Q3 the completion at a rule declared later" "the way broke" "declare wm [template]" |> clean "Q3 the completion";
val _ = T3 ["wm"] |> breaks "" |> cmd "pack" |> silent |> breaks "grp G0"
  |> errs "Q3 a dest rule declared later" "the way broke" "declare pk1 [template_argument_dest]" |> clean "Q3 the dest rule";
val _ = breaks_at := "";

val _ = writeln "\nQ4c  an entailment registered after the first hand-over: its instance takes the next name";
val _ = T ["grp_mon"] ["wm"] |> proof |> hand "hG" |> gives "Q4c first" 1 [] |> x "note grp_rm [entails]" |> hand "hG" |> gives "Q4c again" 1 []
  |> expect "Q4c" [("hG.wm", "WM (gm G0)"), ("hG.wm'", "WM (rm (gm G0))")] |> clean "Q4c";
val _ = writeln "\nQ4e  one fact with both theorems: the second by its number";
val _ = T ["grp_mon", "grp_rm"] ["wm"] |> proof |> hand "hG" |> silent |> x "note second = hG.wm(2)" |> expect "Q4e" [("second", "WM (rm (gm G0))")] |> clean "Q4e";
val _ = writeln "\nQ4f  the same fact by the completion at a rule declared later";
val _ = T ["grp_mon", "grp_rm"] [] |> cmd "hG" |> silent |> templates ["wm"] |> gives "Q4f" 2 [] |> expect "Q4f" [("hG.wm", "WM (gm G0), WM (rm (gm G0))")] |> clean "Q4f";
val _ = summary ();
