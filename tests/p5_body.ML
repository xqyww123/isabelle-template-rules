(* p5: the name of a rule where an application carries no name hint: a rule that has a name and is
   declared again by `declare` in a block, one first declared so there, and rules given from ML *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


fun rules st = (List.app (fn r => writeln ("      rule " ^ string_of_int (#trigger r) ^ ": " ^ show (Toplevel.context_of st) (Thm.transfer (Toplevel.theory_of st) (#th r)) ^ "  name " ^ quote (#name r))) (Tpl.rules_of (Context.Proof (Toplevel.context_of st))); st);
val st0 = begin "T" [Theory.end_theory (Context.the_global_context ())]
  |> exec "axiomatization P :: \"nat \<Rightarrow> bool\" and Q :: \"nat \<Rightarrow> bool\" and D :: \"nat \<Rightarrow> bool\" and c :: nat where k: \"P c\" and k7: \"P 7\" and rd: \"P x \<Longrightarrow> D x\""
  |> exec "locale L = fixes n :: nat assumes h: \"P n\"";
(*a rule that has a name keeps it when it is declared again there*)
val _ = st0
  |> label "   a lemma with [template] in context begin, then declare with the same list"
  |> exec "context begin" |> exec "lemma rl [template]: \"P x \<Longrightarrow> D x\" by (rule rd)" |> exec "declare rl [template]" |> rules
  |> exec "template_instantiation k" |> expect "context begin, lemma then declare" [("k.rl", "D c")];
val _ = st0
  |> label "   a rule of the theory, declared again in a block that fixes a variable"
  |> exec "declare rd [template]" |> exec "context fixes z :: nat begin" |> rules |> exec "declare rd [template]" |> rules
  |> exec "template_instantiation k" |> expect "theory rule, declare again in a block" [("k.rd", "D c")];
val _ = st0
  |> label "   a lemma of a locale with [template], then declare in the locale"
  |> exec "context L begin" |> exec "lemma rl [template]: \"P x \<Longrightarrow> D x\" by (rule rd)" |> exec "declare rl [template]" |> rules
  |> exec "template_instantiation h" |> expect "locale lemma then declare" [("h.rl", "D n")];
(*a rule first declared by declare inside a block or a locale has no name*)

val _ = st0 |> label "\n   first declared by declare in a locale: no name; by lemmas: the name"
  |> exec "context L begin" |> exec "declare rd [template]" |> rules |> exec "template_instantiation h" |> expect "in L, declare (a rule without a name)" [("h.rd", undef)] |> exec "end"
  |> exec "interpretation i: L c by standard (rule k)" |> (fn st => (writeln ("      facts of i: " ^ commas (map #1 (facts_with ".i." st))); st));
val _ = st0 |> exec "context L begin" |> exec "lemmas rd' [template] = rd" |> rules |> exec "template_instantiation h" |> expect "in L, lemmas" [("h.rd'", "D n")] |> exec "end"
  |> exec "interpretation i: L c by standard (rule k)" |> expect "in L, lemmas, interpreted" [("i.h.rd'", "D c")];
(*from ML an empty binding means no name for a rule that is new*)
fun from_ml name st = state_of (Context.theory_map (Tpl.add_rule {name = name, trigger = 1, chain = NONE, list = []} (Global_Theory.get_thm (Toplevel.theory_of st) "rd")) (Toplevel.theory_of st));
val _ = st0 |> label "\n   add_rule from ML" |> from_ml (SOME ([], "")) |> rules |> exec "template_instantiation k" |> expect "add_rule, an empty binding: no name" [("k.rd", undef)]
  |> from_ml (SOME (["q"], "nn")) |> rules |> exec "template_instantiation k7" |> expect "add_rule, an equal key with a binding" [("k7.nn", "D 7"), ("k7.q.nn", "D 7")]
  (*for a rule that is registered an empty binding changes nothing; to take a name away the rule is deleted first*)
  |> from_ml (SOME ([], "")) |> rules |> exec "axiomatization c2 :: nat where k8: \"P c2\"" |> exec "template_instantiation k8" |> expect "add_rule, an equal key with the empty binding" [("k8.nn", "D c2"), ("k8.q.nn", "D c2")]
  |> (fn st => state_of (Context.theory_map (Tpl.del_rule {name = NONE, trigger = 1, chain = NONE, list = []} (Global_Theory.get_thm (Toplevel.theory_of st) "rd")) (Toplevel.theory_of st)))
  |> from_ml (SOME ([], "")) |> rules |> exec "axiomatization c3 :: nat where k9: \"P c3\"" |> exec "template_instantiation k9" |> expect "del_rule, then add_rule with the empty binding: no name" [("k9.nn", undef)];
val _ = summary ();
