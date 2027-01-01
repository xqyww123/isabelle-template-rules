(* wf2_patched: the way of fitting on theories and in blocks: the default and the saturated form, the completion by a rule declared
   later and at a merge, what is not completed, a change of the table of dest rules, the names, a block, a locale and its
   interpretation, a block of a concept, print_template_rules *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/wf_pre.ML");
val _ = writeln "BODY";
val base = begin "Base2" [base] |> axioms ["gr: `grp G ==> ring (rg (gm G))`", "grp_rm: `grp G ==> mon (rm (gm G))`"] |> finish;
fun T ents rules = begin "T" [base] |> entails ents |> templates rules |> silent;
(*the index of the opened arguments: each with its terms*)
fun index st =
  let
    val ctxt = Toplevel.context_of st;
    val print = oneline o Syntax.string_of_term ctxt;
    val {step = {index, ...}, ...} = Template_Rules.record_of (Context.Theory (Toplevel.theory_of st));
  in Item_Net.content index |> map (fn (key, ts) => print key ^ " by " ^ commas (map print ts)) |> sort_strings |> space_implode " | " end;

val _ = writeln "\nS  the default form: the first layer has the rules at what the way gives at the fact";
val _ = T ["grp_mon", "ring_mon"] [] |> x "declare gr [template_chain] wm [template]" |> silent |> cmd "hG" |> gives "S" 2 []
  |> expect "S" [("hG.gr", "ring (rg (gm G0))"), ("hG.wm", "WM (gm G0)"), ("hG.wm'", undef)] |> clean "S";
val _ = writeln "\nS2  the saturated form: also the rules at what the way gives behind a chain rule";
val _ = T ["grp_mon", "ring_mon"] [] |> x "declare gr [template_chain] wm [template]" |> silent |> cmd "(saturated) hG" |> gives "S2" 3 []
  |> expect "S2" [("hG.gr", "ring (rg (gm G0))"), ("hG.wm", "WM (gm G0)"), ("hG.wm'", "WM (rm (rg (gm G0)))")] |> clean "S2";
val _ = writeln "\nS3  a chain rule with `!`, in the default form";
val _ = T ["grp_mon", "ring_mon"] [] |> x "declare gr [template_chain!] wm [template]" |> silent |> cmd "hG" |> gives "S3" 3 []
  |> expect "S3" [("hG.gr", "ring (rg (gm G0))"), ("hG.wm", "WM (gm G0)"), ("hG.wm'", "WM (rm (rg (gm G0)))")] |> clean "S3";

val _ = writeln "\nL  rules declared later: found through the index by what the way gives";
val _ = T ancestors [] |> cmd "hG" |> gives "L before" 0 [none ^ "`grp G0`"] |> equal "L the index" index "grp G0 by grp G0, mon (gm G0), sg (ms (gm G0))"
  |> templates ["wm"] |> gives "L wm" 1 [] |> templates ["ws"] |> gives "L ws" 1 [] |> templates ["wg"] |> gives "L wg" 1 [] |> templates ["at0"] |> gives "L at0" 0 []
  |> expect "L" [("hG.wm", "WM (gm G0)"), ("hG.ws", "WS (ms (gm G0))"), ("hG.wg", "WG G0")] |> clean "L";
val _ = writeln "\nL2  below a saturated fact";
val _ = T ["grp_mon", "ring_mon"] [] |> x "declare gr [template_chain]" |> cmd "(saturated) hG" |> silent |> templates ["wm"] |> gives "L2" 2 []
  |> expect "L2" [("hG.wm", "WM (gm G0)"), ("hG.wm'", "WM (rm (rg (gm G0)))")] |> clean "L2";
val _ = writeln "\nL3  below a fact of the default form: at the fact alone";
val _ = T ["grp_mon", "ring_mon"] [] |> x "declare gr [template_chain]" |> cmd "hG" |> silent |> templates ["wm"] |> gives "L3" 1 []
  |> expect "L3" [("hG.wm", "WM (gm G0)"), ("hG.wm'", undef)] |> clean "L3";
val _ = writeln "\nL4  an entailment registered after the fact: not completed; the fact handed over again reaches the rule";
val _ = T [] [] |> cmd "hG" |> entails ["grp_mon"] |> silent |> templates ["wm"] |> gives "L4 the rule" 0 [] |> cmd "hG" |> gives "L4 the command again" 1 []
  |> expect "L4" [("hG.wm", "WM (gm G0)")] |> clean "L4";
val _ = writeln "\nL5  a family";
val _ = T ancestors [] |> axioms ["wb: `(!!i. i : I ==> grp (H i)) ==> WI I H`"] |> templates ["wb"] |> cmd "ball" |> silent |> templates ["wm"] |> gives "L5 wm" 1 [] |> templates ["ds"] |> gives "L5 ds" 1 [] |> expect "L5" [("ball.wm", "?x2 : I0 ==> WM (gm (Gf ?x2))"), ("ball.ds", "mon (DS I0 (%i. gm (Gf i)))")] |> clean "L5";
val _ = writeln "\nL6  a dest rule declared later: the way is asked at the new parts, for the instances and for the index";
val _ = T ["grp_mon", "grp_sg"] ["wm"] |> cmd "pack" |> silent |> x "declare pk1 [template_argument_dest]" |> gives "L6 the dest rule" 1 []
  |> equal "L6 the index" index "pk G0 3 by grp G0, mon (gm G0), sg (ms (gm G0))" |> templates ["ws"] |> gives "L6 a rule after it" 1 []
  |> expect "L6" [("pack.wm", "WM (gm G0)"), ("pack.ws", "WS (ms (gm G0))")] |> clean "L6";

val _ = writeln "\nM  a merge: the fact in one theory, the rule in the other";
val ents = begin "E" [base] |> entails ancestors |> finish;
val fact = begin "TA" [ents] |> cmd "hG" |> finish; val rule = begin "TB" [ents] |> templates ["wm"] |> finish;
fun merge name parents = (Said.log := []; Tpl.reset ();
  begin "D" parents |> gives ("M " ^ name) 1 [] |> expect ("M " ^ name) [("hG.wm", "WM (gm G0)")] |> expect_names ("M " ^ name ^ ", the full name") "hG.Base.wm" ["D.hG.Base.wm"] |> clean ("M " ^ name));
val _ = merge "the fact first" [fact, rule]; val _ = merge "the rule first" [rule, fact];
val _ = writeln "\nM2  the entailments in the theory of the rule alone: not completed";
val fact' = begin "TA" [base] |> cmd "hG" |> finish; val rule' = begin "TB" [base] |> entails ancestors |> templates ["wm"] |> finish;
val _ = List.app (fn (name, parents) => (Said.log := []; Tpl.reset ();
  begin "D" parents |> gives ("M2 " ^ name) 0 [] |> cmd "hG" |> gives ("M2 " ^ name ^ ", the command again") 1 [] |> expect "M2" [("hG.wm", "WM (gm G0)")] |> clean "M2" |> K ()))
  [("the fact first", [fact', rule']), ("the rule first", [rule', fact'])];
val _ = writeln "\nM3  the fact and the rule in both parents, made in each: nothing in the merge";
val both1 = begin "TA" [ents] |> templates ["wm"] |> cmd "hG" |> finish; val both2 = begin "TB" [ents] |> cmd "hG" |> templates ["wm"] |> finish;
val _ = (Said.log := []; Tpl.reset (); begin "D" [both1, both2] |> gives "M3" 0 [] |> expect_names "M3" "hG.Base.wm" ["TA.hG.Base.wm", "TB.hG.Base.wm"] |> clean "M3");

val _ = writeln "\nN  names: under the name of the fact; one fact for what two rules of the way give at one template rule";
val _ = T ["grp_mon", "grp_rm"] ["wm"] |> cmd "hG" |> gives "N" 2 [] |> expect "N" [("hG.wm", "WM (gm G0), WM (rm (gm G0))"), ("hG.wm(1)", undef), ("hG.wm'", undef)]
  |> expect_names "N the full name" "hG.Base.wm" ["T.hG.Base.wm"] |> clean "N";
val _ = T ancestors ["wm"] |> proof |> x "note hG [apply_templates k]" |> gives "N2" 1 [] |> expect "N2 the name written there" [("k.wm", "WM (gm G0)"), ("hG.wm", undef)] |> clean "N2";

val _ = writeln "\nB  a block: the instance is exported with the assumption";
val _ = T ancestors ["wm", "ws"] |> x "context fixes G :: G assumes g: `grp G` begin" |> silent |> cmd "g" |> gives "B" 2 [] |> expect "B in the block" [("g.wm", "WM (gm G)"), ("g.ws", "WS (ms (gm G))")]
  |> cmd "g" |> gives "B again" 0 [] |> x "end" |> gives "B the end" 0 [] |> expect "B after the end" [("g.wm", "grp ?G ==> WM (gm ?G)"), ("g.ws", "grp ?G ==> WS (ms (gm ?G))")] |> clean "B";

val _ = writeln "\nI  a locale, opened again, interpreted";
val loc = T ancestors ["wm"] |> x "locale L = fixes G :: G assumes g: `grp G`" |> x "context L begin" |> silent |> cmd "g" |> gives "I" 1 [] |> x "end"
  |> x "context L begin" |> silent |> cmd "g" |> gives "I opened again" 0 [] |> expect "I in the locale" [("g.wm", "WM (gm G)")] |> x "end" |> expect "I outside" [("L.g.wm", "L ?G ==> WM (gm ?G)")] |> clean "I";
val _ = loc |> silent |> x "interpretation i: L G0 by standard (rule hG)" |> gives "I2" 0 [] |> expect "I2 the interpretation" [("i.g", "grp G0"), ("i.g.wm", "WM (gm G0)")] |> clean "I2";
val _ = loc |> silent |> x "interpretation i: L G0 by standard (rule hG)" |> silent |> x "declare ws [template]" |> gives "I3 a rule after it" 0 []
  |> cmd "i.g" |> made "I3 the command at the fact of the interpretation" 2 |> expect "I3" [("i.g.wm", "WM (gm G0)"), ("i.g.ws", "WS (ms (gm G0))")] |> clean "I3";

val _ = writeln "\nC  a block of a concept: a rule declared later is completed in the block";
val _ = Block.content := [("K1", [Element.Fixes [(\<^binding>\<open>G\<close>, SOME "G", NoSyn)], Element.Assumes [((\<^binding>\<open>ax\<close>, []), [("grp G", [])])]])];
val _ = T ancestors [] |> x "concept_block K1 begin" |> silent |> cmd "ax" |> gives "C the command" 0 [none ^ "`grp G`"] |> x "end" |> silent
  |> templates ["wm"] |> gives "C the rule" 1 [] |> expect "C" [("K1.ax.wm", "grp ?G ==> WM (gm ?G)")]
  |> x "concept_block K1 begin" |> silent |> cmd "ax" |> gives "C the command again" 0 [] |> x "end" |> clean "C";

val _ = writeln "\nP  print_template_rules shows nothing of the way";
fun printed st =
  let
    val lines = Unsynchronized.ref ([]: string list); val writeln_fn = ! Private_Output.writeln_fn;
    val _ = Private_Output.writeln_fn := (fn ss => Unsynchronized.change lines (fn ls => ls @ split_lines (content (implode ss))));
    val _ = x "print_template_rules" st;
    val _ = Private_Output.writeln_fn := writeln_fn;
  in filter_out (String.isPrefix "> ") (! lines) end;
val with_way = printed (T ancestors ["wm", "ds"]); val without = printed (T [] ["wm", "ds"]);
val _ = List.app (fn s => writeln ("      " ^ s)) with_way;
val _ = verdict "P the same with the way and without" (with_way = without andalso length with_way > 3);
val _ = summary ();
