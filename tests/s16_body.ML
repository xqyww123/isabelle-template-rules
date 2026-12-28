(* s16: the word del in template_chain *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "axiomatization G :: `nat => bool` and M :: `nat => bool` and W :: `nat => bool` where to_m: `G x ==> M x` and law: `M x ==> W x` and g0: `G 0` and g7: `G 7`" |> finish;
fun T () = begin "T" [st0]; val del = x "declare to_m [template_chain del]";
(*[template_chain del] leaves no rule of the theorem, declared with `!` or without, and none on a theorem declared with both attributes*)
val _ = T () |> label "\nA  declared with !" |> x "declare to_m [template_chain!]" |> x "declare law [template]" |> cmd "g0" |> del |> equal "A the rules" lists_thy "[]" |> cmd "g7" |> clean "A" |> expect "A nothing made is taken back; a further fact" [("g0.law", "W 0"), ("g7.law", undef)];
val _ = T () |> label "\nA2  declared without !" |> x "declare to_m [template_chain]" |> del |> clean "A2" |> equal "A2" lists_thy "";
val _ = T () |> label "\nA3  both attributes" |> x "declare to_m [template, template_chain]" |> equal "A3 declared" lists_thy "[], [] chain" |> del |> clean "A3" |> equal "A3" lists_thy "";
val _ = T () |> label "\nA4  template del of a chain rule" |> x "declare to_m [template, template_chain!]" |> x "declare to_m [template del]" |> clean "A4" |> equal "A4" lists_thy "";
(*[template_chain "del"] registers the qualifier; [template_chain! del] is the syntax error*)
val _ = T () |> label "\nQ" |> x "declare to_m [template_chain `del`]" |> clean "Q" |> equal "Q the qualifier del" lists_thy "[] chain del" |> x "declare law [template]" |> x "notepad begin" |> x "note g0 [apply_templates]" |> expect "Q its names" [("g0.del.law", "W 0"), ("g0.law", undef)];
val _ = T () |> label "\nS" |> no "S ! del" "" "declare to_m [template_chain! del]" |> equal "S nothing is stored" lists_thy "";
val _ = T () |> x "declare to_m [template_chain! add on `G _` [simp]]" |> clean "O" |> equal "O the ordinary form" lists_thy "[simp]! add";
val _ = summary ();
