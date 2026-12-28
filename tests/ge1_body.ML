(* ge1: the generated name of a fact of a locale, where the locale is interpreted under a prefix and a rule is declared later: the name stays as it is in
   every context.  As in dd3, the command's steps at the assumptions of the locale are made from ML, without the names of the assumptions. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "definition ff :: `nat => nat` where `ff x = x`"
  |> x "lemma leD [template]: `mono (f::nat => nat) ==> f 0 <= f (Suc 0)` by (erule monoD) simp"
  |> x "lemma leE: `mono (f::nat => nat) ==> f 0 <= f (Suc (Suc 0))` by (erule monoD) simp"
  |> clean "the base" |> finish;
fun in_locale names st =
  let
    val thy = Toplevel.theory_of st;
    val lthy = Named_Target.init [] (Locale.check_global thy ("L", Position.none)) thy;
    val ths = map (Thm.map_tags (K []) o Proof_Context.get_thm lthy) names;
    val hand = fold (Template_Application.hand_fact {depth = SOME Forward_Walk.First_Layer, name = NONE, base = NONE} Forward_Walk.By_Hand) ths;
  in state_of (Local_Theory.exit_global (Template_Instantiation.run {late = false, cause = NONE} hand lthy)) end;
fun all_with piece st =
  (writeln ("      the context's facts with " ^ quote piece ^ ": " ^
    commas (Facts.dest_static false [] (Proof_Context.facts_of (Toplevel.context_of st)) |> map #1 |> filter (String.isSubstring piece) |> sort_strings)); st);
(*the names of the facts in the record of the context*)
fun recorded st =
  let val ctxt = Toplevel.context_of st in
    Termtab.dest (#facts (#step (Template_Rules.record_of (Context.Proof ctxt)))) |> map (fn (key, (name, _)) =>
      Thm_Name.print name ^ " for " ^ oneline (Syntax.string_of_term ctxt key)) |> commas
  end;
val name = equal "the name in the record" recorded "mono_ff for mono ff";
val _ = begin "T" [base] |> x "declare [[quick_and_dirty = true]]"
  |> x "locale L = fixes c :: nat assumes h1: `mono ff`" |> in_locale ["h1"] |> made "the command in the locale" 1
  |> x "lemma True" |> x "proof -" |> x "interpret j: L 1 sorry" |> all_with "leD" |> name
  |> x "note leE [template]" |> zero
  |> x "note j.h1 [apply_templates]" |> made "the fact handed over again after the later rule" 1 |> all_with "leE" |> name
  |> expect "the names" [("mono_ff.leE", "ff 0 <= ff (Suc (Suc 0))"), ("j.mono_ff.leE", undef), ("j.mono_ff.leD", "ff 0 <= ff (Suc 0)"), ("j.h1.leE", undef)] |> clean "in the proof";
val _ = writeln "==== in a locale below a sublocale";
val _ = begin "U" [base] |> x "declare [[quick_and_dirty = true]]"
  |> x "locale L = fixes c :: nat assumes h1: `mono ff`" |> in_locale ["h1"] |> made "the command in the locale" 1
  |> x "locale M = fixes d :: nat assumes k1: `mono ff`" |> x "sublocale M < s: L d sorry"
  |> x "context M begin" |> all_with "leD" |> name |> x "lemmas leE' [template] = leE" |> zero
  |> x "template_instantiation s.h1" |> made "the command at the fact below the sublocale after the later rule" 1 |> all_with "leE" |> name
  |> expect "the names below the sublocale" [("mono_ff.leE'", "ff 0 <= ff (Suc (Suc 0))"), ("s.mono_ff.leE'", undef), ("s.mono_ff.leD", "ff 0 <= ff (Suc 0)"), ("s.h1.leE'", undef)] |> x "end" |> clean "below the sublocale";
val _ = summary ();
