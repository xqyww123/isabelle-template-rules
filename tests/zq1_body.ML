(* zq1: a name goes with the record of a command where its instance or the argument at which it was made arrives as it is; an instance that is made
   anew takes its name where it is made.  A chain rule of a locale whose instance has the parameter, the law at that instance, the command
   saturated in the locale; then a proof, a block and a locale that interpret the locale, and a block that only fixes a variable. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool` Q :: `nat => nat => bool` Z :: `nat => nat => bool` a :: nat b :: nat e :: nat"
  |> axioms ["pe: `P e`", "law: `Q x y ==> Z x y`", "cx: `P y ==> Q x y`"]
  |> x "locale L = fixes n :: nat assumes r: `!!y. P y ==> Q n y`" |> x "lemma (in L) lf: `P e` by (rule pe)" |> clean "the base" |> finish;
fun T () = begin "T" [base] |> x "lemma (in L) cl [template_chain]: `P y ==> Q n y` by (rule r)" |> x "declare law [template]" |> zero;
fun in_locale c = if c = "" then I else x ("template_instantiation (in L) " ^ c);
val forms = ["", "pe", "(saturated 9) pe"];
fun after c = if c = "" then "no command in the locale" else "after " ^ c;

(*the name under the fact reads the law whatever the locale's command was*)
val _ = writeln "\nP  a proof that interprets the locale twice";
val _ = forms |> List.app (fn c => ignore (T () |> label ("\nP " ^ after c) |> in_locale c |> anew |> x "notepad begin" |> x "interpret j: L a by standard (rule cx)" |> x "note pe [apply_templates]"
  |> expect ("P " ^ after c) [("pe.law", "Z a e"), ("pe.law'", undef)] |> x "interpret k: L b by standard (rule cx)" |> x "note pe [apply_templates]"
  |> expect ("P " ^ after c ^ ", the second") [("pe.law", "Z a e"), ("pe.law'", "Z b e")] |> anew |> x "note pe [apply_templates]" |> made ("P " ^ after c ^ ", again") 0 |> clean ("P " ^ after c)));
val _ = T () |> in_locale "(saturated 9) pe" |> x "notepad begin" |> x "interpret j: L a by standard (rule cx)" |> anew |> x "note pe [apply_templates]" |> made "P the instance anew" 1
  |> expect "P the interpretation's names" [("j.pe.cl", "Q a e"), ("j.pe.law", "Z a e"), ("pe.cl", undef)];

(*what the command in the block prints and binds is there after end*)
val _ = writeln "\nB  a block-only interpretation, the command in the block";
val _ = forms |> List.app (fn c => ignore (T () |> label ("\nB " ^ after c) |> in_locale c |> x "context begin" |> x "interpretation i: L a by standard (rule cx)" |> anew |> x "template_instantiation (saturated 9) pe"
  |> x "end" |> expect ("B " ^ after c ^ ", after end") [("pe.law", "Z a e"), ("pe.law'", undef)] |> anew |> x "template_instantiation (saturated 9) pe" |> made ("B " ^ after c ^ ", the command again") 0
  |> expect ("B " ^ after c ^ ", the command again") [("pe.law", "Z a e"), ("pe.law'", undef)] |> clean ("B " ^ after c)));

(*the context reads the fact under the name through the morphism: the name of the instance is the interpretation's, and it is bound once*)
val _ = writeln "\nLF  a fact of the locale without the parameter";
val _ = T () |> in_locale "(saturated 9) lf" |> x "notepad begin" |> x "interpret j: L a by standard (rule cx)" |> anew |> x "note j.lf [apply_templates]" |> made "LF in a proof" 1
  |> expect "LF in a proof" [("j.lf.cl", "Q a e"), ("j.lf.law", "Z a e"), ("j.lf.law'", undef), ("lf.law", undef)] |> clean "LF in a proof";
val _ = T () |> in_locale "(saturated 9) lf" |> x "context begin" |> x "interpretation i: L a by standard (rule cx)" |> anew |> x "template_instantiation (saturated 9) i.lf" |> made "LF in a block" 1
  |> x "end" |> expect "LF after end" [("i.lf.law", "Z a e"), ("i.lf.law'", undef)] |> clean "LF in a block";

val _ = writeln "\nS  a locale below, the command saturated in both, and the locale below interpreted on the theory";
val _ = T () |> in_locale "(saturated 9) pe" |> x "locale M = fixes k :: nat" |> x "sublocale M < s: L k by standard (rule cx)" |> anew |> x "template_instantiation (in M) (saturated 9) pe" |> made "S" 1
  |> x "context M begin" |> expect "S in the locale below" [("s.pe.cl", "Q k e"), ("s.pe.law", "Z k e"), ("pe.law", "Z k e"), ("pe.law'", undef), ("pe.cl", undef)] |> x "end"
  |> x "interpretation c: M a ." |> expect "S the interpretation" [("c.s.pe.law", "Z a e"), ("c.pe.law", "Z a e")] |> clean "S";

(*without a prefix the name is the locale's own: the questions asked of the locale find it, and nothing is bound*)
val _ = T () |> label "\nS2 a locale below without a prefix" |> in_locale "(saturated 9) pe" |> x "locale M = fixes k :: nat" |> x "sublocale M < L k by standard (rule cx)" |> anew
  |> x "template_instantiation (in M) (saturated 9) pe" |> made "S2" 1 |> x "context M begin" |> expect "S2 in the locale below" [("pe.cl", "Q k e"), ("pe.law", "Z k e"), ("pe.law'", undef)] |> x "end"
  |> x "interpretation c: M a ." |> expect "S2 the interpretation" [("c.pe.law", "Z a e"), ("c.pe.law'", undef)] |> clean "S2";

val _ = writeln "\nBL  a named locale opened, an interpretation in it, the command; the locale opened again";
val _ = T () |> in_locale "(saturated 9) pe" |> x "locale D0 = fixes k :: nat" |> x "context D0 begin" |> x "interpretation i: L k by standard (rule cx)" |> anew |> x "template_instantiation (saturated 9) pe" |> made "BL" 1
  |> x "end" |> x "context D0 begin" |> expect "BL the locale opened again" [("pe.law", "Z k e"), ("pe.law'", undef)] |> x "end" |> clean "BL";

(*not part of the condition for a name: the instance arrives on the theory with the variable schematic, and is made once more there.  Shown, with
  no expectation, on the theory and in a theory that imports it*)
val _ = writeln "\nG  a block that only fixes a variable, the law first";
fun shown names st = (List.app (fn n => writeln ("      " ^ n ^ " reads " ^ reads st n)) names; st);
fun made_now what st = (writeln ("      " ^ nat (! Tpl.made) ^ " made by " ^ what); st);
val g = begin "G" [base] |> x "declare law [template]" |> x "context fixes n :: nat begin" |> x "lemma cb [template_chain]: `P y ==> Q n y` by (rule cx)" |> zero |> x "template_instantiation (saturated 9) pe" |> made "G in the block" 2
  |> expect "G in the block" [("pe.cb", "Q n e"), ("pe.law", "Z n e")] |> x "end" |> expect "G after end" [("pe.cb", "Q ?n e"), ("pe.law", "Z ?n e"), ("pe.law'", undef)] |> clean "G";
val _ = g |> anew |> x "template_instantiation (saturated 9) pe" |> made_now "the command again on the theory" |> shown ["pe.law", "pe.law'", "pe.cb'"];
val _ = begin "G2" [finish g] |> anew |> x "template_instantiation (saturated 9) pe" |> made_now "the command in a theory that imports it" |> shown ["pe.law", "pe.law'", "G.pe.law", "G2.pe.law"];
val _ = summary ();
