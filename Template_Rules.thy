(*  Title:      Template_Rules.thy

Template rules: rules that are instantiated in advance at the facts handed over.
*)

theory Template_Rules
  imports Main Performant_Isabelle_ML.Performant_Isabelle_ML
  keywords "template_instantiation" :: thy_decl
    and "print_template_rules" :: diag
begin

ML_file \<open>concept_functions.ML\<close>
ML_file \<open>forward_loop_detection.ML\<close>
ML_file \<open>forward_walk.ML\<close>
ML_file \<open>template_store.ML\<close>
ML_file \<open>template_resolution.ML\<close>
ML_file \<open>template_record.ML\<close>
ML_file \<open>template_names.ML\<close>
ML_file \<open>template_application.ML\<close>
ML_file \<open>template_instantiation.ML\<close>
ML_file \<open>template_completion.ML\<close>
ML_file \<open>template_declaration.ML\<close>
ML_file \<open>template_rules.ML\<close>

lemmas [template_argument_dest] = conjunct1 conjunct2 spec mp bspec

text \<open>What Minilang asks for as \<open>Template_Rules.minilang\<close>, without importing this theory.
  Stock Isabelle has no dynamic dispatcher to provide it by.\<close>

ML \<open>
if is_some (#lookupStruct ML_Env.name_space "Dynamic_Dispatcher") then
  ML_Context.eval_source ML_Compiler.flags
    (Input.string "val _ = Theory.setup @{provide_feature Template_Rules.minilang}")
else ()
\<close>

end
