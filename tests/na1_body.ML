(* na1: the name of an instance goes where the argument at which it was made arrives as it is, be the argument put by a chain rule or by the second
   package.  The instance at it has the parameter of the locale; one made later gets the next name, whichever command the locale has. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts md :: `nat => nat => bool` rg :: `nat => bool` H :: `nat => bool` X :: `nat => nat => bool` sc :: `nat => nat` a :: nat zz :: nat"
  |> axioms ["ma: `md zz a`", "dom: `md r m ==> rg r`", "tosc: `rg r ==> rg (sc r)`", "xall: `X r m`"]
  |> x "locale zmod = fixes m :: nat assumes h: `md zz m`" |> x "lemma (in zmod) hz: `H m` sorry"
  |> finish;
fun scen name c = label ("\n" ^ name ^ "   " ^ (if c = "" then "(no command in the locale)" else c)) #> (if c = "" then I else x c);

fun by_chain c = begin "T" [base] |> x "declare dom [template_chain]"
  |> x "lemma (in zmod) pl [template]: `rg r ==> X r m` by (rule xall)" |> scen "a chain rule puts the argument" c
  |> x "notepad begin" |> x "interpret i: zmod a by standard (rule ma)" |> x "note i.h [apply_templates]"
  |> x "note tosc [template_chain]" |> x "note i.h [apply_templates]"
  |> expect ("chain " ^ c) [("i.h.pl", "X zz a"), ("i.h.pl'", "X (sc zz) a"), ("i.h.pl'1", undef)] |> clean ("chain " ^ c);
val _ = List.app (ignore o by_chain) ["", "template_instantiation (in zmod) h", "template_instantiation (in zmod) (saturated 9) h"];

(*the instance `md zz m` is handed to the second package, whose rule gives `rg zz`*)
val _ = second_rules base ["dom"];
fun by_package c = begin "T" [base] |> anew
  |> x "lemma (in zmod) tzt [template [extract5]]: `H m ==> md zz m` by (rule h)"
  |> x "lemma (in zmod) pl [template]: `rg r ==> X r m` by (rule xall)" |> scen "the second package puts the argument" c
  |> x "notepad begin" |> x "interpret i: zmod a sorry" |> x "note i.hz [apply_templates]"
  |> x "note tosc [template_chain]" |> x "note i.hz [apply_templates]"
  |> expect ("package " ^ c) (map (fn (n, t) => ("i.hz." ^ (if c = "" then "i.tzt." else "T.zmod.tzt.") ^ n, t)) [("pl", "X zz a"), ("pl'", "X (sc zz) a"), ("pl'1", undef)])
  |> clean ("package " ^ c);
val _ = List.app (ignore o by_package) ["", "template_instantiation (in zmod) hz", "template_instantiation (in zmod) (saturated 9) hz"];
val _ = summary ();
