(* ne1: the name of an instance at an entry of the second package below an instance that the same walk makes: on a theory, in a named locale, in a block
   of a concept (emulated).  In E the rule that the block declares has no name there, so its instance in the block has none.  In G the second package
   hands on from a fact that the command has under the name of another proposition. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rx_pre.ML");
val _ = writeln "BODY";
val _ = Block.content := [("C", [])];
val _ = second_rules base ["gp"];
(*every fact of the theory and of the context whose name has the rule's name in it, with the names under which the context reads it*)
fun facts_with a st =
  let
    val ctxt = Toplevel.context_of st;
    fun of_facts facts = Facts.dest_static false [] facts |> map #1 |> filter (String.isSubstring a);
    val names = distinct (op =) (of_facts (Global_Theory.facts_of (Toplevel.theory_of st)) @ of_facts (Proof_Context.facts_of ctxt));
  in commas (sort_strings (filter_out (fn b => Long_Name.qualifier b = "Base" orelse String.isPrefix "local." b) names)) end;
fun local_facts_with a st =
  Facts.dest_static false [] (Proof_Context.facts_of (Toplevel.context_of st)) |> map #1 |> filter (String.isSubstring a) |> sort_strings |> commas;
fun named name a expected = equal (name ^ ": the instance at the entry") (facts_with a) expected;
fun sources st =
 (Termtab.dest (#arguments (#step (Template_Record.get_record (Context.Proof (Toplevel.context_of st))))) |> List.app (fn (key, {source = {named = (fact, prop), quals, ...}, ...}: Template_Record.argument) =>
    writeln ("      the argument " ^ print st key ^ ": under the fact " ^ quote (Thm_Name.print fact) ^ (if null quals then "" else " with " ^ commas quals) ^ ", handed over with " ^ print st prop)); st);
fun T name = begin name [base] |> x "declare [[quick_and_dirty = true]]" |> x "declare tg [template [extract5]] mgp [template]" |> anew;

val _ = writeln "\nA  on a theory";
val _ = T "N1" |> cmd "(saturated 50) h" |> sources |> named "A" "mgp" "N1.h.Base.tg.Base.mgp" |> clean "A";
val _ = writeln "\nB  in a named locale";
val _ = T "N2" |> x "locale L = fixes c :: nat" |> cmd "(in L) (saturated 50) h" |> x "context L begin" |> sources |> named "B" "mgp" "N2.L.h.Base.tg.Base.mgp"
  |> x "end" |> x "interpretation i: L 0 ." |> named "B after an interpretation on the theory" "mgp" "N2.L.h.Base.tg.Base.mgp, N2.i.h.Base.tg.Base.mgp" |> clean "B";
val _ = writeln "\nC  in a block of a concept (emulated)";
val _ = T "N3" |> x "concept_block C begin" |> x "lemma kk: `H a` by (rule h)" |> cmd "(saturated 50) kk" |> sources |> named "C in the block" "mgp" "N3.C.kk.Base.tg.Base.mgp" |> x "end"
  |> named "C after the block" "mgp" "N3.C.kk.Base.tg.Base.mgp" |> clean "C";
val _ = writeln "\nD  in a nested context, and in one with a fixed variable";
val _ = T "N4" |> x "context begin" |> cmd "(saturated 50) h" |> named "D" "mgp" "N4.h.Base.tg.Base.mgp" |> x "end" |> clean "D";
val _ = writeln "\nE  px1 A N4: the locale's command, a block-only interpretation with a command, then a rule at the entry on the theory";
val _ = begin "N5" [base] |> x "declare [[quick_and_dirty = true]]" |> x "declare tg [template [extract5]]" |> x "locale L = fixes c :: nat" |> anew
  |> cmd "(in L) (saturated 50) h" |> x "context begin" |> x "interpretation i: L 0 sorry" |> x "declare mgp [template]" |> anew
  |> cmd "(saturated 50) h" |> sources |> x "end"
  |> x "axiomatization where mgp3: `grp x ==> R4 x`" |> anew |> x "declare mgp3 [template]"
  |> named "E on the theory, the rule declared later" "mgp" "N5.h.Base.tg.N5.mgp3, N5.mgp3" |> named "E the instances of tg on the theory" "Base.tg" "N5.L.h.Base.tg, N5.h.Base.tg, N5.h.Base.tg.N5.mgp3" |> clean "E";
val _ = writeln "\nF  the locale's command with the rule, then an interpretation in a nested context: the instance at the entry under the interpretation's name";
val _ = T "N6" |> x "locale L = fixes c :: nat" |> cmd "(in L) (saturated 50) h" |> x "context begin" |> x "interpretation i: L 0 sorry"
  |> equal "F in the block" (local_facts_with "tg.Base.mgp") "N6.L.h.Base.tg.Base.mgp, local.i.h.Base.tg.Base.mgp" |> x "end" |> clean "F";
val _ = writeln "\nG  the second package hands on what it has made of `foo[of 1]`, a fact that the command has: foo itself does not count as handed over by that";
val _ = T "N7" |> x "axiomatization where foo: `gr x` and bar: `gr x` and grl: `gr x ==> R4 x`" |> x "declare grl [template]" |> cmd "foo[of 1]" |> x "declare foo[of 1, extract5]" |> cmd "bar"
  |> named "G another fact with the proposition of foo" "grl" "N7.bar.N7.grl, N7.foo.N7.grl, N7.grl" |> clean "G";
val _ = summary ();
