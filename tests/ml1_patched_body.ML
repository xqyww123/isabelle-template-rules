(* ml1_patched: the record that Minilang asks for in the dynamic dispatcher's way: provided under its name at the type
   asked for, and what Minilang does with it: the facts of one command handed over together. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val get =
  @{optional_feature Template_Rules.minilang ::
    \<open>{together: (Context.generic -> Context.generic) -> Context.generic -> Context.generic,
      apply_templates_query: attribute, is_instance: thm -> bool}\<close>};
val _ = verdict "provided" (is_some (get (Context.the_global_context ())));
val _ = verdict "not in a theory without the package" (is_none (get (Build.get_theory "Main")));
val {together, apply_templates_query, is_instance} = the (get (Context.the_global_context ()));

val st = begin "T" [probe] |> x "consts P :: `nat => bool` Q :: `nat => bool` c :: nat d :: nat" |> x "axiomatization where a: `P c` and b: `P d` and ra [template [simp]]: `P x ==> Q x`"
  |> x "lemma True" |> x "proof -" |> zero;
val ctxt = Toplevel.context_of st;
val ctxt' = ctxt |> Context.proof_map (together
  (fold (Thm.attribute_declaration apply_templates_query) (Proof_Context.get_thms ctxt "a" @ Proof_Context.get_thms ctxt "b")));
val _ = verdict "both facts have their instance" (! Tpl.made = 2);
val _ = verdict "by one walk" (! Walk_Log.walks = 1);
val inst = the_single (Proof_Context.get_thms ctxt' "a.ra");
val _ = verdict "is_instance" (is_instance inst andalso not (is_instance (the_single (Proof_Context.get_thms ctxt' "a"))));
val _ = summary ();
