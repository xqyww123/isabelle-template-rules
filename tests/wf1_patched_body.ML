(* wf1_patched: the way of fitting at one argument, in a proof: a chain of ancestors, a family, a fact with a variable, the record, a loop
   through the way, a dest rule beside the way, the order of the nodes by the estimate, the two bounds, what the form by hand says *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/wf_pre.ML");
val _ = writeln "BODY";

val _ = writeln "\nA  a fact at the rules of its ancestors; the part itself stays an argument";
val _ = T ancestors ["ws", "wm", "wg"] |> proof |> hand "hG" |> asks "A" ["grp G0"] |> gives "A" 3 []
  |> expect "A" [("hG.wg", "WG G0"), ("hG.wm", "WM (gm G0)"), ("hG.ws", "WS (ms (gm G0))")] |> clean "A";
val _ = writeln "\nA2  without the way: the rule at the part alone";
val _ = T [] ["ws", "wm", "wg"] |> proof |> hand "hG" |> gives "A2" 1 [] |> expect "A2" [("hG.wg", "WG G0"), ("hG.wm", undef)] |> clean "A2";
val _ = writeln "\nA3  the way is not asked again for what its rules give: grp to mon and mon to sg, no rule from grp to sg";
val _ = T ["grp_mon", "mon_sg"] ["ws", "wm"] |> proof |> hand "hG" |> asks "A3" ["grp G0"] |> gives "A3" 1 []
  |> expect "A3" [("hG.wm", "WM (gm G0)"), ("hG.ws", undef)] |> clean "A3";
val _ = writeln "\nA4  the automatic form";
val _ = T ancestors ["ws", "wm"] |> proof |> auto "hG" |> gives "A4" 2 [] |> expect "A4" [("hG.wm", "WM (gm G0)"), ("hG.ws", "WS (ms (gm G0))")] |> clean "A4";
val _ = writeln "\nA5  an entailment registered later is seen at the next hand-over";
val _ = T [] ["wm"] |> proof |> hand "hG" |> gives "A5 before" 0 [none ^ "`grp G0`"] |> x "note grp_mon [entails]" |> hand "hG" |> gives "A5" 1 [] |> expect "A5" [("hG.wm", "WM (gm G0)")] |> clean "A5";
val _ = writeln "\nA6  a rule declared later, the fact handed over again";
val _ = T ancestors ["wg"] |> proof |> hand "hG" |> gives "A6 before" 1 [] |> x "note wm [template]" |> hand "hG" |> gives "A6" 1 [] |> expect "A6" [("hG.wm", "WM (gm G0)")] |> clean "A6";

val _ = writeln "\nB  families: the premise is carried by the rule of the way and closed by the trigger premise";
val _ = T ancestors ["ds"] |> proof |> hand "fam" |> gives "B" 1 [] |> expect "B" [("fam.ds", "mon (DS I0 (%i. gm (Gf i)))")] |> clean "B";
val _ = writeln "\nB2  a part under a premise, by a dest rule";
val _ = T ancestors ["ds"] |> proof |> hand "ball" |> asks "B2" ["?x : I0 ==> grp (Gf ?x)"] |> gives "B2" 1 [] |> expect "B2" [("ball.ds", "mon (DS I0 (%i. gm (Gf i)))")] |> clean "B2";
val _ = writeln "\nB3  the premise is left: by hand the error, with the part alone; automatic: silent";
val _ = T ancestors ["wm"] |> proof |> errs "B3 by hand" "Conditional template instantiation is not allowed. Your template argument\n  `?i : I0 ==> grp (Gf ?i)`\ncontains a premise that cannot be discharged." "note fam [apply_templates]"
  |> silent |> auto "fam" |> gives "B3 automatic" 0 [] |> clean "B3";
val _ = writeln "\nB4  a rule applied to the part, another not to what the way gives: no error";
val _ = T ancestors ["wm", "wi"] |> proof |> hand "fam" |> gives "B4" 1 [] |> expect "B4" [("fam.wi", "WI I0 Gf"), ("fam.wm", undef)] |> clean "B4";
val _ = writeln "\nB5  a rule applied to what the way gives, another not to the part: no error";
val _ = T ancestors ["wg", "ds"] |> proof |> hand "fam" |> gives "B5" 1 [] |> expect "B5" [("fam.ds", "mon (DS I0 (%i. gm (Gf i)))"), ("fam.wg", undef)] |> clean "B5";

val _ = writeln "\nC  a fact with a variable: the rule gives it its value; the way leaves it";
val _ = T ancestors ["at0", "wm"] |> proof |> hand "gen" |> gives "C" 2 [] |> expect0 "C" [("gen.at0", "W0"), ("gen.wm", "WM (gm (F ?n))")] |> clean "C";
val _ = writeln "\nC2  through the way: a variable of the trigger premise that stands for a variable is left out by the automatic form, not by hand";
val _ = T ancestors ["wgm", "wm"] |> proof |> auto "all" |> gives "C2 automatic" 1 [] |> expect0 "C2 automatic" [("all.wm", "WM (gm ?G)"), ("all.wgm", undef)]
  |> hand "all" |> gives "C2 by hand" 1 [] |> expect0 "C2 by hand" [("all.wgm", "WG ?G")] |> clean "C2";

val _ = writeln "\nD  the record: the ancestor's fact stated after the descendant's was handed over, and the other way round";
val _ = T ancestors ["wm", "ws"] |> proof |> hand "hG" |> gives "D" 2 [] |> hand "hM" |> gives "D then hM" 0 [] |> clean "D";
val _ = T ancestors ["wm", "ws"] |> proof |> hand "hM" |> gives "D2" 2 [] |> hand "hG" |> gives "D2 then hG" 0 [] |> expect "D2" [("hM.wm", "WM (gm G0)"), ("hG.wm", undef)] |> clean "D2";

val _ = writeln "\nE  a loop through the way: stopped after one round at each limit";
fun loop n = T ancestors ["wm", "wg"] |> x "declare units [template_chain]" |> x ("declare [[forward_app_limit = " ^ nat n ^ "]]") |> silent |> proof |> hand "hG"
  |> loops ("E at " ^ nat n)
      ["The template application to the following fact\n  `grp G0`\n\
        \stopped a loop of rules after one round: repeated, the round below would make larger and larger facts without end\n\
        \  the round:\n    mon (gm G0)\n    by units: grp (un (gm G0))\n    by grp_mon: mon (gm (un (gm G0)))\n  in general: `mon ?M` becomes `mon (gm (un ?M))`"]
  |> made ("E at " ^ nat n) 5
  |> expect "E" [("hG.wg", "WG G0"), ("hG.wm", "WM (gm G0)"), ("hG.units", "grp (un (gm G0))"), ("hG.wg'", "WG (un (gm G0))"), ("hG.wm'", "WM (gm (un (gm G0)))"), ("hG.units'", undef)] |> clean "E";
val _ = List.app (fn n => ignore (loop n)) [64, 100];

val _ = writeln "\nF  a dest rule beside the way";
val _ = T ancestors ["wm", "wu"] |> proof |> hand "both" |> asks "F" ["grp G0", "U 3"] |> gives "F" 2 [] |> expect "F" [("both.wm", "WM (gm G0)"), ("both.wu", "U (3 + 1)")] |> clean "F";
val _ = writeln "\nF2  a dest rule of the user's";
val _ = T ancestors ["wm", "wu"] |> x "declare pk1 [template_argument_dest] pk2 [template_argument_dest]" |> silent |> proof |> hand "pack" |> asks "F2" ["grp G0", "U 3"] |> gives "F2" 2 [] |> expect "F2" [("pack.wm", "WM (gm G0)")] |> clean "F2";
val _ = writeln "\nF3  no dest rule is applied to what the way gives";
val _ = T [] ["wm"] |> axioms ["grp_two [entails]: `grp G ==> mon (gm G) & sg (ms (gm G))`"] |> silent |> proof |> hand "hG" |> gives "F3" 0 [none ^ "`grp G0`"] |> clean "F3";
val _ = writeln "\nF4  no rule at any part, nor at what the way gives there";
val _ = T ancestors ["at0"] |> proof |> hand "both" |> gives "F4" 0 [none_any ^ "`grp G0 & U 3`"] |> clean "F4";

val _ = writeln "\nG  the estimate counts what the way gives: the smaller one first, and none is passed";
(*level 0: two instances, the first hands on grp G1 (three rules at mon (gm G1)), the second U 1 (one rule)*)
fun est n = T ancestors ["wm", "wm2", "wp", "wu"] |> x "consts K :: `nat => bool`" |> axioms ["k: `K 7`", "k1: `K n ==> grp G1`", "k2: `K n ==> U 1`"]
  |> x "declare k1 [template_chain one] k2 [template_chain two]" |> x ("declare [[forward_app_limit = " ^ nat n ^ "]]") |> silent |> proof |> hand "k";
fun stop n = "Failed to complete the forward application to the following fact\n  `K 7`\nbecause it exceeds the limit " ^ nat n ^ "; the facts made up to the limit are kept. Use apply_templates (limit N) to raise the limit";
val _ = est 3 |> gives "G at 3" 3 [stop 3] |> expect "G at 3" [("k.two.wu", "U (1 + 1)"), ("k.one.wm", undef)] |> clean "G at 3";
val _ = est 4 |> gives "G at 4" 6 [] |> expect "G at 4" [("k.two.wu", "U (1 + 1)"), ("k.one.wm", "WM (gm G1)"), ("k.one.wm2", "WM2 (gm G1)"), ("k.one.wp", "WP (gm G1) (gm G1)")] |> clean "G at 4";

val _ = writeln "\nH  a rule that the list of an instance of the same level declares reaches what the way gives, as it reaches a part";
val _ = level ["wg", "wm2"] "grp G1" |> made "H through the way" 6 |> expect "H through the way" [("k.two.wg", "WG G1"), ("k.two.wm2", "WM2 (gm G1)"), ("k.two.lr", "WM (gm G1)")] |> clean "H";
val _ = level ["wg", "wm2"] "mon (gm G1)" |> made "H at the part" 5 |> expect "H at the part" [("k.two.wm2", "WM2 (gm G1)"), ("k.two.lr", "WM (gm G1)")] |> clean "H2";

val _ = writeln "\nI  the bound on one instance, at what the way gives";
(*a law whose conclusion has 2^17 symbols, at a small fact*)
fun tree 0 = \<^term>\<open>0::nat\<close>
  | tree n = let val t = tree (n - 1) in \<^term>\<open>(+) :: nat => nat => nat\<close> $ t $ t end;
fun add_big st =
  let
    val ctxt = Toplevel.context_of st;
    val prop = Logic.mk_implies (Thm.prop_of (Proof_Context.get_thm ctxt "wm") |> Logic.strip_imp_prems |> hd, HOLogic.mk_Trueprop (Syntax.read_term ctxt "U" $ tree 16));
    val add = Tpl.add_rule {name = SOME ([], "big"), trigger = 1, chain = NONE, list = []} (Skip_Proof.make_thm (Toplevel.theory_of st) prop);
  in state_of (Context.theory_map add (Toplevel.theory_of st)) end;
val _ = T ancestors ["wm"] |> add_big |> silent |> proof |> hand "hG"
  |> gives "I" 1 ["Failed to apply template rule `big` to the following fact\n  `grp G0`\nbecause the result is too large (term size > 100000)"]
  |> expect "I" [("hG.wm", "WM (gm G0)"), ("hG.big", undef)] |> clean "I";
val _ = summary ();
