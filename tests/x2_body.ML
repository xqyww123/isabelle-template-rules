val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";

fun rules st = (List.app (fn r => writeln ("      rule " ^ string_of_int (#trigger r) ^ ": " ^ show (Toplevel.context_of st) (Thm.transfer (Toplevel.theory_of st) (#th r)) ^ "  name " ^ #last r)) (Tpl.rules_of (Context.Proof (Toplevel.context_of st))); st);
(* x2: the default name of a rule, read from the theorem's name hint, where a rule of the theory is declared by `declare` and by `lemmas` in
   the places a local theory has *)

val st0 = begin "T" [Theory.end_theory (Context.the_global_context ())] |> exec "axiomatization P :: \"nat \<Rightarrow> bool\" and Q :: \"nat \<Rightarrow> bool\" and D :: \"nat \<Rightarrow> bool\" and c :: nat where k: \"P c\" and k7: \"P 7\" and rd: \"P x \<Longrightarrow> D x\"" |> exec "locale L = fixes n :: nat assumes h: \"P n\"";
(*a rule first declared inside a block or a named locale by declare r [template] has no name in the block or the locale,
  and its instances are made without names; after the end of context begin ... end the theory has the name.  lemma r [template], lemmas r'
  [template] = r, declare at theory level and note r [template] in a proof give the name*)
fun made n name st = (verdict (name ^ ": " ^ string_of_int n ^ " made") (! Tpl.made = n); Tpl.reset (); st);
fun at name header text st = (Tpl.reset (); st) |> label ("\n" ^ name) |> fold exec header |> exec text |> rules;
val _ = st0 |> at "theory" [] "declare rd [template]" |> exec "template_instantiation k" |> expect "theory" [("k.rd", "D c")];
val _ = st0 |> at "context begin, declare" ["context begin"] "declare rd [template]" |> exec "template_instantiation k" |> expect "context begin, declare" [("k.rd", undef)] |> made 1 "context begin, declare" |> exec "end" |> rules
  |> exec "template_instantiation k7" |> expect "context begin, declare; after end" [("k7.rd", "D 7")];
val _ = st0 |> at "context begin, lemmas" ["context begin"] "lemmas rd' [template] = rd" |> exec "template_instantiation k" |> expect "context begin, lemmas" [("k.rd'", "D c")];
val _ = st0 |> at "context begin, lemma" ["context begin"] "lemma rl [template]: \"P x \<Longrightarrow> D x\" by (rule rd)" |> exec "template_instantiation k" |> expect "context begin, lemma" [("k.rl", "D c")];
val _ = st0 |> at "context fixes, declare" ["context fixes z :: nat begin"] "declare rd [template]" |> exec "template_instantiation k" |> expect "context fixes, declare" [("k.rd", undef)];
val _ = st0 |> at "context assumes, declare" ["context fixes z :: nat assumes az: \"Q z\" begin"] "declare rd [template on \"P x\"]" |> exec "template_instantiation k" |> expect "context assumes, declare" [("k.rd", undef)]
  |> exec "end" |> rules;
(*a theorem of the theory declared without a pattern in an unnamed block with an assumption takes that assumption as its trigger
  premise, and the command at the assumption gives the rule itself*)
val _ = Tpl.reset ();
val _ = st0 |> at "context assumes P z, declare without a pattern" ["context fixes z :: nat assumes az: \"P z\" begin"] "declare rd [template]" |> exec "template_instantiation az" |> made 1 "context assumes P z, declare without a pattern"
  |> equal "context assumes P z, declare without a pattern: the instance is the rule itself" (fn st => Tpl.given (Context.Proof (Toplevel.context_of st))
      |> map (oneline o Syntax.string_of_term (Config.put show_markup false (Toplevel.context_of st))) |> commas) "P ?x ==> D ?x";
val _ = st0 |> at "in L, declare" ["context L begin"] "declare rd [template]" |> exec "template_instantiation h" |> expect "in L, declare" [("h.rd", undef)];
val _ = st0 |> at "in a proof, note" ["notepad begin"] "note rd [template]" |> exec "note k [apply_templates]" |> expect "in a proof, note" [("k.rd", "D c")];
val _ = summary ();
