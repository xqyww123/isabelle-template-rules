(* ho1: what a rule handed on goes with the record of the command to every context, by the theorem that it is there: a chain rule of a locale whose instance
   has the parameter, in a proof that interprets the locale, in a locale below and after a block that only fixes a variable.  The command and a proof
   together make what the proof alone makes: each case with the command and without. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool` Q :: `nat => nat => bool` Z :: `nat => nat => bool` V :: `nat => bool` D :: `nat => bool` W :: `nat => bool` ff :: `nat => nat` a :: nat e :: nat"
  |> axioms ["pe: `P e`", "law: `Q x y ==> Z x y`", "cx: `P y ==> Q x y`", "bk: `Q x y ==> P (ff y)`", "self: `Q x y ==> Q x (ff y)`", "vv: `P (ff y) ==> V y`", "qd: `Q x y ==> D y`", "dw: `D y ==> W y`"]
  |> x "locale L = fixes n :: nat assumes r: `!!y. P y ==> Q n y`" |> clean "the base" |> finish;
fun T rule = begin "T" [base] |> x ("lemma (in L) cl [" ^ rule ^ "]: `P y ==> Q n y` by (rule r)") |> zero;
fun chain () = T "template_chain";
fun in_locale c = if c = "" then I else x ("template_instantiation (in L) " ^ c);
fun interpreting st = st |> anew |> x "notepad begin" |> x "interpret j: L a by standard (rule cx)" |> anew |> x "note pe [apply_templates]";

(*the instance that the locale has is j.pe.cl; what lies behind it is made under pe*)
val _ = writeln "\nA  a law that fits the instance alone, declared after the command and before it";
val _ = chain () |> x "declare law [template]" |> interpreting |> made "A without the command" 2 |> expect "A without the command" [("pe.cl", "Q a e"), ("pe.law", "Z a e")] |> clean "A without the command";
val _ = ["pe", "(saturated 9) pe"] |> List.app (fn c =>
  ignore (chain () |> in_locale c |> x "declare law [template]" |> interpreting |> made ("A after " ^ c) 1
    |> expect ("A after " ^ c) [("j.pe.cl", "Q a e"), ("pe.cl", undef), ("pe.law", "Z a e")] |> x "note pe [apply_templates]" |> made ("A after " ^ c ^ ", again") 0 |> clean ("A after " ^ c)));
val _ = chain () |> x "declare law [template]" |> in_locale "pe" |> interpreting |> made "A the law first" 1 |> expect "A the law first" [("j.pe.cl", "Q a e"), ("pe.law", "Z a e")] |> clean "A the law first";
(*the argument `Q a e` arrives changed, so its instances are made again, and take their name under the fact as where the locale has no command*)
val _ = chain () |> x "declare law [template]" |> in_locale "(saturated 9) pe" |> interpreting |> made "A the law first, saturated" 1
  |> expect "A the law first, saturated" [("j.pe.cl", "Q a e"), ("j.pe.law", "Z a e"), ("pe.law", "Z a e"), ("pe.law'", undef)] |> clean "A the law first, saturated";

val _ = writeln "\nB  behind it an argument that arrives unchanged";
val _ = ["", "pe", "(saturated 9) pe"] |> List.app (fn c =>
  ignore (chain () |> x "declare bk [template_chain]" |> in_locale c |> x "declare vv [template]" |> interpreting |> expect ("B after " ^ c) [("pe.vv", "V e")]));

val _ = writeln "\nC  a chain rule of the locale that feeds itself: the same round is stopped";
fun fed c n = chain () |> x "lemma (in L) sl [template_chain]: `Q n y ==> Q n (ff y)` by (rule self)" |> x "declare law [template]" |> in_locale c |> interpreting |> made ("C after " ^ c) n
  |> expect ("C after " ^ c) [("pe.sl", "Q a (ff e)"), ("pe.sl'", undef)];
val _ = fed "" 4; val _ = fed "pe" 3;

val _ = writeln "\nD  a locale below, the command in both";
val _ = chain () |> in_locale "pe" |> x "declare law [template]" |> x "locale M = fixes k :: nat" |> x "sublocale M < s: L k by standard (rule cx)" |> anew |> x "template_instantiation (in M) (saturated 9) pe" |> made "D" 1
  |> x "context M begin" |> expect "D" [("s.pe.cl", "Q k e"), ("pe.law", "Z k e"), ("pe.cl", undef)] |> clean "D";

(*two arguments behind one rule, one from the locale and one from the interpretation in it: two facts*)
val _ = writeln "\nE  the locale interpreted in itself with another parameter";
val _ = chain () |> x "declare law [template]" |> in_locale "pe" |> x "context L begin" |> x "interpretation s: L `ff n` by standard (rule cx)" |> anew |> x "lemma True" |> x "proof -" |> x "note pe [apply_templates]" |> made "E" 2
  |> expect "E" [("pe.cl", "Q n e"), ("s.pe.cl", "Q (ff n) e"), ("pe.law", "Z n e"), ("pe.law'", "Z (ff n) e")] |> clean "E";

(*the instance is handed to the second package, whose entry is `D e`*)
val _ = writeln "\nF  a node of another package behind the rule";
val _ = second_rules base ["qd"];
val _ = [("", 2), ("pe", 1), ("(saturated 50) pe", 1)] |> List.app (fn (c, n) =>
  ignore (T "template [extract5]" |> in_locale c |> x "declare dw [template]" |> interpreting |> made ("F after " ^ c) n |> clean ("F after " ^ c)));

val _ = writeln "\nG  after a block that only fixes a variable: the instance that the rule has given on the theory";
val _ = begin "T" [base] |> x "context fixes n :: nat begin" |> x "lemma cb [template_chain]: `P y ==> Q n y` by (rule cx)" |> cmd "(saturated 9) pe" |> x "end" |> x "declare law [template]" |> anew
  |> cmd "(saturated 9) pe" |> made "G" 1 |> expect "G" [("pe.cb", "Q ?n e"), ("pe.law", "Z ?x e"), ("pe.cb'", undef)] |> clean "G";
val _ = summary ();
