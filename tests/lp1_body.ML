(* lp1: the list of a rule drops the parameter of the locale: the instance arrives as it is where the locale is interpreted, the proposition before the
   list does not.  That proposition is carried too, so the instance is not made again and the list is not applied again. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts md :: `nat => nat => bool` X :: `nat => nat => bool` Z :: `nat => bool` a :: nat zz :: nat"
  |> x "axiomatization where ma: `md zz a` and xm: `md r m ==> X r m` and xz: `X r m ==> Z r` and all: `md zz k`"
  |> x "locale zmod = fixes m :: nat assumes h: `md zz m`" |> x "declare xm [template [THEN xz]]" |> finish;

val _ = writeln "\nP  a proof that interprets the locale";
val _ = begin "P" [base] |> cmd "(in zmod) h" |> x "notepad begin" |> x "interpret i: zmod a by standard (rule ma)" |> expect "P" [("i.h.xm", "Z zz")]
  |> zero |> x "note i.h [apply_templates]" |> made "P" 0 |> clean "P";
val _ = writeln "\nS  the command in a locale below";
val _ = begin "S" [base] |> cmd "(in zmod) h" |> x "locale M = s: zmod a" |> zero |> cmd "(in M) s.h" |> made "S" 0 |> clean "S";
val _ = writeln "\nB  a block that fixes the parameter: the theory keeps the proposition with a schematic variable";
val _ = begin "B" [base] |> x "context fixes n :: nat begin" |> x "lemma pn: `md zz n` by (rule all)" |> cmd "pn" |> x "end"
  |> equal "B: the propositions given" props_of "X zz ?n" |> expect "B" [("pn.xm", "Z zz")] |> clean "B";
val _ = summary ();
