(* nn1: in a proof, the instance of a rule without a name and the instance of a rule with a name: the context has the second under its name, and
   neither as a literal fact; the instance without a name acts by its declaration. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
fun local_facts piece st =
  Facts.dest_static false [Global_Theory.facts_of (Toplevel.theory_of st)] (Proof_Context.facts_of (Toplevel.context_of st)) |> map #1 |> filter (String.isSubstring piece) |> sort_strings |> commas;
fun is_literal prop st = can (Proof_Context.get_fact (Toplevel.context_of st)) (Facts.Fact (Syntax.implode_input (Input.string prop)));
val _ = begin "T" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts ff :: `nat => nat` gg :: `nat => nat`"
  |> x "lemma [template [simp]]: `mono (f::nat => nat) ==> f 0 <= f (Suc 0)` by (erule monoD) simp"
  |> x "lemma leE [template]: `mono (f::nat => nat) ==> f 0 <= f (Suc (Suc 0))` by (erule monoD) simp"
  |> x "lemma True" |> x "proof -" |> zero |> x "have hf [apply_templates]: `mono ff` sorry" |> made "two rules at one fact" 2
  |> equal "the facts of the proof" (local_facts "hf") "local.hf, local.hf.T.leE" |> expect "the names" [("hf.leE", "ff 0 <= ff (Suc (Suc 0))")]
  |> check "the statement itself is a literal fact" (is_literal "mono ff")
  |> check "the instance of the rule with a name is none" (not o is_literal "ff 0 <= ff (Suc (Suc 0))") |> check "the instance of the rule without a name is none" (not o is_literal "ff 0 <= ff (Suc 0)")
  |> ok "the instance without a name acts by its declaration" "have `ff 0 <= ff (Suc 0)` by simp";
val _ = summary ();
