(* ix2: the index after an entailment registered later: when the fact is handed over again it has an entry with the terms of then,
   and a rule declared after that finds the argument; also after a merge of theories, which keeps the entries of every parent *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/wf_pre.ML");
val _ = writeln "BODY";
(*each argument with the terms of all its entries*)
fun index st =
  let
    val print = oneline o Syntax.string_of_term (Toplevel.context_of st);
    val {step = {index, ...}, ...} = Template_Rules.record_of (Context.Theory (Toplevel.theory_of st));
    val terms =
      Termtab.build (Item_Net.content index |> fold (fn (key, ts) =>
        fold (fn t => Termtab.insert_list (op aconv) (key, t)) ts));
  in
    Termtab.dest terms |> map (fn (key, ts) => print key ^ " by " ^ commas (sort_strings (map print ts)))
    |> sort_strings |> space_implode " | "
  end;

fun late name = templates ["wm"] #> gives (name ^ " the rule") 1 [] #> expect name [("hG.wm", "WM (gm G0)")];
val _ = writeln "\nA  the fact, the entailment, the fact again, the rule";
val _ = T [] [] |> cmd "hG" |> entails ["grp_mon"] |> cmd "hG" |> silent
  |> equal "A1 the index" index "grp G0 by grp G0, mon (gm G0)" |> late "A2";
val _ = writeln "\nB  the control: the entailment, the fact, the rule";
val _ = T [] [] |> entails ["grp_mon"] |> cmd "hG" |> silent
  |> equal "B1 the index" index "grp G0 by grp G0, mon (gm G0)" |> late "B2";
val _ = writeln "\nC  an instance made at the second hand-over, then a second rule";
val _ = T [] ["ws"] |> cmd "hG" |> entails ["grp_mon", "grp_sg"] |> silent |> cmd "hG" |> gives "C1 again" 1 []
  |> equal "C1 the index" index "grp G0 by grp G0, mon (gm G0), sg (ms (gm G0))"
  |> templates ["wm"] |> gives "C2 the rule" 1 [] |> expect "C2" [("hG.ws", "WS (ms (gm G0))"), ("hG.wm", "WM (gm G0)")];
val _ = writeln "\nD  the entailment in a later theory, the fact handed over there again";
val early = T [] [] |> cmd "hG" |> finish;
val _ = begin "T2" [early] |> entails ["grp_mon"] |> cmd "hG" |> silent |> late "D1";
val _ = writeln "\nE  known: the rule before the fact is handed over again is not completed; the hand-over makes it";
val _ = T [] [] |> cmd "hG" |> entails ["grp_mon"] |> silent
  |> templates ["wm"] |> gives "E1 the rule" 0 [] |> cmd "hG" |> expect "E2" [("hG.wm", "WM (gm G0)")];
val _ = writeln "\nF  a merge, in both orders of the imports: the entry of each parent is kept";
val t0 = T [] [] |> cmd "hG" |> finish;
val with_new = begin "Ta" [t0] |> entails ["grp_mon"] |> cmd "hG" |> finish;
val without = begin "Tb" [t0] |> finish;
val again = begin "Tc" [t0] |> cmd "hG" |> finish;
val _ = begin "M1" [with_new, without] |> silent |> late "F1";
val _ = begin "M2" [without, with_new] |> silent |> late "F2";
val _ = begin "M3" [again, with_new] |> silent |> late "F3 a parent that has handed the fact over again without the entailment";
val other = begin "Td" [t0] |> entails ["grp_sg"] |> cmd "hG" |> finish;
val _ = begin "M4" [with_new, other] |> silent
  |> equal "F4 the index" index "grp G0 by grp G0, mon (gm G0), sg (ms (gm G0))"
  |> templates ["ws"] |> gives "F4 a rule for the second parent's entailment" 1 [] |> expect "F4" [("hG.ws", "WS (ms (gm G0))")];
val _ = begin "M5" [other, with_new] |> silent |> late "F5";
val rule_there = begin "Tg" [t0] |> entails ["grp_mon"] |> templates ["wm"] |> finish;
val other_fact = begin "Th" [t0] |> cmd "hG1" |> finish;
val _ = begin "M6" [rule_there, other_fact] |> silent |> label "   known, as E: an argument of one parent has not met the entailment of the other"
  |> expect "F6 at the merge" [("hG1.wm", undef)] |> cmd "hG1" |> expect "F7 the fact handed over again" [("hG1.wm", "WM (gm G1)")];
val _ = writeln "\nG  a change of the table of dest rules leaves an argument one entry";
fun entries st = string_of_int (Item_Net.length (#index (#step (Template_Rules.record_of (Context.Theory (Toplevel.theory_of st))))));
val _ = T [] [] |> x "declare pk1 [template_argument_dest]" |> cmd "pack" |> equal "G0 the entries" entries "1" |> equal "G0 the index" index "pk G0 3 by grp G0"
  |> entails ["grp_mon"] |> cmd "pack" |> equal "G1 entered with other terms: the entries" entries "2" |> equal "G1 the index" index "pk G0 3 by grp G0, mon (gm G0)"
  |> x "declare pk1 [template_argument_dest del]" |> equal "G2 after the change: the entries" entries "1" |> equal "G2 the index" index "pk G0 3 by pk G0 3";
val _ = writeln "\nH  an argument below a saturated fact, which the second hand-over only goes through: on the theory; from a block";
fun below name again = T [] [] |> axioms ["cc: `grp G ==> mon (gm G)`"] |> x "declare cc [template_chain]"
  |> cmd "(saturated) hG" |> entails ["mon_sg"] |> silent |> again (cmd "(saturated) hG")
  |> equal (name ^ " the index") index "grp G0 by grp G0 | mon (gm G0) by mon (gm G0), sg (ms (gm G0))"
  |> templates ["ws"] |> gives (name ^ " the rule") 1 [] |> expect name [("hG.ws", "WS (ms (gm G0))")];
val _ = below "H1" I;
val _ = below "H2" (fn again => x "context fixes n :: nat begin" #> again #> x "end");
val _ = summary ();
