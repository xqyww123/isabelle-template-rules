(* iv4: a fact of the list beside a term of the list: the fact has variables of its own, with the names of the rule's *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
val _ = T () |> x "axiomatization where re: `R (a::'a) a ==> c = d`" |> label "\nF  facts beside a term"
  (*sym is ?s = ?t ==> ?t = ?s over ?'a, the type variable of the rule's premise; the instance is an equation of nat*)
  |> x "declare re [template [THEN sym, shows_arg `R a`]]" |> zero |> cmd "r0" |> said "F1 nothing is said" [] |> expect "F1 THEN sym at an instance of bool" [("r0.re", "d = c")]
  (*qx is Q ?x over nat, as the rule's variable*)
  |> x "lemma s7 [template [OF qx, shows_arg `f x`]]: `P x ==> Q v ==> S x v` by (rule qs)" |> cmd "pd" |> expect "F2 OF qx" [("pd.s7", "S d ?v")];
val _ = summary ();
