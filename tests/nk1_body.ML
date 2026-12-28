(* nk1: the names at the entries behind an instance that a command made in a locale, where the locale is interpreted: they follow the name of the fact at
   which the instance was made, and an instance made later goes on with the sequence of its fact, as where the locale has no command *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts H :: `nat => bool` gr :: `nat => bool` grp :: `nat => bool` gq :: `nat => bool` R1 :: `nat => bool` R2 :: `nat => bool` Q :: `nat => bool` S :: `nat => bool` D :: `nat => bool` a :: nat sc :: `nat => nat`"
  |> axioms ["ha: `H a`", "tg: `H x ==> gr x`", "gp: `gr x ==> grp x`", "mgp: `grp x ==> R1 x`", "mgp2: `grp x ==> R2 x`", "tosc: `grp x ==> grp (sc x)`", "ts: `grp x ==> S x`", "sq: `S x ==> gq x`", "mq: `gq x ==> Q x`", "dg: `gr x ==> D x`"]
  |> x "locale L = fixes m :: nat assumes h: `H m`" |> x "lemma (in L) k: `H a` by (rule ha)" |> x "declare tg [template [extract5]]"
  |> finish;
val _ = second_rules base ["gp", "sq"];
fun T name = begin "T" [base] |> anew |> label ("\n" ^ name);
fun command c = if c = "" then I else x ("template_instantiation (in L) " ^ c);
fun proof interpret = x "notepad begin" #> x (interpret ^ " L a by standard (rule ha)");
fun hand fact = x ("note " ^ fact ^ " [apply_templates]");
val forms = [("no command", K ""), ("the default form", I), ("the saturated form", prefix "(saturated 9) ")];

val _ = writeln "\nA  a rule new in the proof";
val _ = forms |> List.app (fn (what, form) =>
 (T ("A1 the fact arrives as it is: " ^ what) |> command (form "k") |> proof "interpret i:" |> x "note mgp [template]" |> hand "i.k"
    |> expect ("A1 " ^ what) [("i.k.Base.tg.mgp", "R1 a"), ("k.Base.tg.mgp", undef)] |> clean ("A1 " ^ what);
  T ("A2 the fact changes: " ^ what) |> command (form "h") |> proof "interpret i:" |> x "note mgp [template]" |> hand "i.h"
    |> expect ("A2 " ^ what) [("i.h.Base.tg.mgp", "R1 a"), ("h.Base.tg.mgp", undef)] |> clean ("A2 " ^ what);
  T ("A3 a locale below, by the command: " ^ what) |> command (form "k") |> x "locale M = fixes n :: nat" |> x "sublocale M < s: L a by standard (rule ha)"
    |> x "declare mgp [template]" |> x "context M begin" |> cmd "(saturated 9) s.k"
    |> expect ("A3 " ^ what) [("s.k.Base.tg.mgp", "R1 a"), ("k.Base.tg.mgp", undef)] |> x "end" |> clean ("A3 " ^ what); ()));

val _ = writeln "\nB  the sequence goes on; the locale has one command or two";
val go_on = x "note tosc [template_chain]";
fun one fact = x "declare mgp [template]" #> command ("(saturated 9) " ^ fact);
fun two first fact = (if first then x "declare mgp2 [template]" else I) #> command ("(saturated 9) " ^ fact) #> one fact;
val at_k = [("i.k.Base.tg.mgp", "R1 a"), ("i.k.Base.tg.mgp'", "R1 (sc a)"), ("k.Base.tg.mgp'", undef)];
val _ = T "B1 one command" |> one "k" |> proof "interpret i:" |> go_on |> hand "i.k" |> expect "B1" at_k |> clean "B1";
val _ = T "B2 two commands, the second opens the entry" |> two false "k" |> proof "interpret i:" |> go_on |> hand "i.k" |> expect "B2" at_k |> clean "B2";
val _ = T "B3 two commands, the first opens the entry" |> two true "k" |> proof "interpret i:" |> go_on |> hand "i.k" |> expect "B3" at_k |> clean "B3";
val _ = writeln "\nC  a qualifier that can be left out is left out";
val at_k' = [("k.Base.tg.mgp", "R1 a"), ("k.Base.tg.mgp'", "R1 (sc a)")];
val _ = T "C1 one command" |> one "k" |> proof "interpret i?:" |> go_on |> hand "k" |> expect "C1" at_k' |> clean "C1";
val _ = T "C2 two commands" |> two true "k" |> proof "interpret i?:" |> go_on |> hand "k" |> expect "C2" at_k' |> clean "C2";

val _ = writeln "\nD  an instance behind an instance";
val _ = [("one command", ""), ("two commands", "(saturated 9) k")] |> List.app (fn (what, c) =>
 (T ("D " ^ what) |> command c |> x "declare ts [template [extract5]]" |> command "(saturated 20) k" |> proof "interpret i:" |> x "note mq [template]" |> hand "i.k"
  |> expect ("D " ^ what) [("i.k.Base.tg.ts", "S a"), ("i.k.Base.tg.Base.ts.mq", "Q a"), ("k.Base.tg.Base.ts.mq", undef)] |> clean ("D " ^ what); ()));

val _ = writeln "\nE  a fact of the theory keeps its name, and so do the names behind it";
val _ = T "E1 one command" |> one "ha" |> proof "interpret i:" |> go_on |> hand "ha"
  |> expect "E1" [("i.ha.Base.tg.mgp", "R1 a"), ("ha.Base.tg.mgp'", "R1 (sc a)"), ("ha.Base.tg.mgp", undef)] |> clean "E1";
val _ = T "E2 an interpretation that ends with its block, then the command on the theory" |> x "declare mgp2 [template]" |> command "(saturated 9) ha"
  |> x "context begin" |> x "interpretation i: L a by standard (rule ha)" |> cmd "(saturated 9) ha" |> x "end" |> cmd "(saturated 9) ha"
  |> expect "E2" [("ha.tg", "gr a"), ("ha.Base.tg.mgp2", "R2 a"), ("i.ha.Base.tg.mgp2", undef)] |> clean "E2";
val _ = T "E3 two commands, the second opens the entry" |> two false "ha" |> proof "interpret i:" |> go_on |> hand "ha"
  |> expect "E3" [("i.ha.Base.tg.mgp", "R1 a"), ("ha.Base.tg.mgp'", "R1 (sc a)"), ("ha.Base.tg.mgp", undef), ("i.ha.Base.tg.mgp'", undef)] |> clean "E3";
(*whichever command of the locale gave a name, the sequence goes on under the name of E1*)
val _ = T "E4 two commands, the first opens the entry" |> two true "ha" |> proof "interpret i:" |> go_on |> hand "ha"
  |> expect "E4" [("i.ha.Base.tg.mgp2", "R2 a"), ("ha.Base.tg.mgp2'", "R2 (sc a)"), ("i.ha.Base.tg.mgp", "R1 a"), ("ha.Base.tg.mgp'", "R1 (sc a)"), ("ha.Base.tg.mgp", undef)] |> clean "E4";
(*the theory keeps no name with the prefix of an interpretation that has ended*)
val _ = T "E5 two commands, the second opens the entry; a rule of the theory; an interpretation that ends with its block, the command in the block" |> two false "ha"
  |> x "declare mgp2 [template]" |> x "context begin" |> x "interpretation i: L a by standard (rule ha)" |> cmd "(saturated 9) ha" |> x "end"
  |> expect "E5" [("ha.Base.tg.mgp2", "R2 a"), ("i.ha.Base.tg.mgp2", undef)] |> clean "E5";
val _ = [("one command", ""), ("two commands", "(saturated 9) ha")] |> List.app (fn (what, c) =>
 (T ("E6 an instance behind an instance: " ^ what) |> command c |> x "declare ts [template [extract5]]" |> command "(saturated 20) ha" |> proof "interpret i:" |> x "note mq [template]" |> hand "ha"
  |> expect ("E6 " ^ what) [("i.ha.Base.tg.ts", "S a"), ("ha.Base.tg.Base.ts.mq", "Q a"), ("i.ha.Base.tg.Base.ts.mq", undef)] |> clean ("E6 " ^ what); ()));
(*a rule new in the proof: one name, whatever commands the locale has*)
val _ = [("no command", I), ("one command", command "(saturated 9) ha"), ("two commands", command "(saturated 9) ha" #> x "declare mgp2 [template]" #> command "(saturated 9) ha")]
  |> List.app (fn (what, commands) =>
   (T ("E7 a rule new in the proof: " ^ what) |> commands |> proof "interpret i:" |> x "note mgp [template]" |> hand "ha"
    |> expect ("E7 " ^ what) [("ha.Base.tg.mgp", "R1 a"), ("i.ha.Base.tg.mgp", undef)] |> clean ("E7 " ^ what); ()));

val _ = writeln "\nF  the second package first at the instance where the locale is interpreted: its rule comes behind the command of the locale";
fun rules names st = (second_rules base names; st);
val at_ha = [("ha.Base.tg.mgp", "R1 a"), ("i.ha.Base.tg.mgp", undef)];
val _ = forms |> List.app (fn (what, form) =>
 (T ("F1 a rule new in the proof: " ^ what) |> rules [] |> command (form "ha") |> rules ["gp", "sq"] |> proof "interpret i:" |> x "note mgp [template]" |> hand "ha"
    |> expect ("F1 " ^ what) at_ha |> clean ("F1 " ^ what);
  T ("F2 the rule before the interpretation: " ^ what) |> rules [] |> command (form "ha") |> rules ["gp", "sq"] |> x "declare mgp [template]" |> proof "interpret i:" |> hand "ha"
    |> expect ("F2 " ^ what) at_ha |> clean ("F2 " ^ what); ()));

(*the instance keeps the name that it has under its fact, on a theory, in a proof and in the locale; the reference by which it is handed over
  gives none*)
val _ = writeln "\nG  the instance handed over itself, behind the hand-over of its fact";
val at_tg = [("ha.Base.tg.dg", "D a"), ("ha.tg.dg", undef)];
val _ = T "G1 on a theory" |> cmd "(saturated 9) ha" |> x "declare dg [template]" |> cmd "(saturated 9) ha.tg" |> expect "G1" at_tg |> clean "G1";
val _ = T "G2 in a proof" |> x "notepad begin" |> hand "ha" |> x "note dg [template]" |> hand "ha.tg" |> expect "G2" at_tg |> clean "G2";
val _ = T "G3 in the locale" |> command "(saturated 9) ha" |> x "declare dg [template]" |> command "(saturated 9) ha.tg" |> x "context L begin"
  |> expect "G3" at_tg |> x "end" |> clean "G3";
val _ = summary ();
