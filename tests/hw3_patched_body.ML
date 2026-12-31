(* hw3_patched: the warning of a stop in the header of a block names the option that the walk read there,
   forward_app_limit_at_context, where no attribute was written at the fact; the attribute where it was.
   A chain of 120 rules, each with one instance, as in af3. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");
val _ = writeln "BODY";
val n = 120;
fun R i = if i = 0 then "P" else "R" ^ nat i;
val base = begin "Base" [probe]
  |> quiet ("consts P :: `nat => bool` c :: nat " ^ implode_space (map (fn i => R i ^ " :: `nat => bool`") (1 upto n)))
  |> quiet ("axiomatization where k: `P c` and " ^ space_implode " and " (map (fn i => "r" ^ nat i ^ ": `" ^ R (i - 1) ^ " x ==> " ^ R i ^ " x`") (1 upto n)))
  |> quiet ("declare " ^ implode_space (map (fn i => "r" ^ nat i ^ " [template_chain]") (1 upto n))) |> finish;
fun T () = begin "T" [base] |> zero;
fun header att = x ("context fixes n :: nat assumes h" ^ att ^ ": `P n` begin");
val at_context = stop_text "declare [[forward_app_limit_at_context = N]]";

val _ = T () |> label "\nH1  the flag hands the assumption over: the option of the header" |> x "declare [[auto_apply_templates_at_context]]"
  |> x "declare [[forward_app_limit_at_context = 30]]" |> header "" |> says "H1" [at_context "P n" 30] |> x "end" |> clean "H1";
val _ = T () |> label "\nH2  the automatic form written in the header, without a limit: the option of the header"
  |> x "declare [[forward_app_limit_at_context = 30]]" |> header " [apply_templates?]" |> says "H2" [at_context "P n" 30] |> x "end" |> clean "H2";
val _ = T () |> label "\nH3  by hand in the header: the attribute" |> x "declare [[forward_app_limit_at_context = 30]]"
  |> header " [apply_templates]" |> says "H3" [limit_text "P n" 30] |> x "end" |> clean "H3";
val _ = T () |> label "\nH4  (limit N) in the header: the attribute" |> header " [apply_templates? (limit 10)]" |> says "H4" [limit_text "P n" 10] |> x "end" |> clean "H4";
val _ = T () |> label "\nH5  a goal's assumption under the flag auto_apply_templates: the ordinary option" |> x "declare [[auto_apply_templates]]"
  |> x "lemma assumes g: `P m` shows True" |> says "H5" [limit_text' "P m" 100] |> x "by simp" |> clean "H5";
val _ = summary ();
