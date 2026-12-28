(* nq1: the name argument of template_chain (the qualifier) and of apply_templates.  A term that follows without `on` is refused, so the
   qualifier and the pattern are told apart; `on` and `del` as a qualifier are written in quotes.  The name is read as a binding: only one that
   begins with ? needs a space in front, and `apply_templates 700` reads the name 700. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "axiomatization G :: `nat => bool` and M :: `nat => bool` and W :: `nat => bool` and H :: `nat => bool` where to_m: `G x ==> M x` and to_n: `H x ==> G x ==> M x` and law: `M x ==> W x` and g0: `G 0`" |> finish;
fun T () = begin "T" [st0];
fun bad a args = "Bad arguments for attribute \"" ^ a ^ "\"";
fun refused name text = no name (bad "template_chain" "") ("declare to_n [" ^ text ^ "]") #> equal (name ^ ": nothing is stored") lists_thy "";
val _ = T () |> label "\nA  a pattern without on"
  |> refused "A1" "template_chain `G _`" |> refused "A2 with !" "template_chain! `G _`" |> refused "A3 with a list" "template_chain `G _` [simp]"
  |> refused "A4 a cartouche" "template_chain \<open>G _\<close>" |> refused "A5 schematic" "template_chain ?q" |> refused "A6 a type variable" "template_chain 'a"
  |> refused "A7 a number" "template_chain 2" |> refused "A8 after a qualifier" "template_chain add `G _`"
  |> no "A9 inside a list" "Bad arguments for \"template_chain\"" "declare to_n [template [template_chain `G _`]]" |> equal "A9: nothing is stored" lists_thy ""
  |> no "A10 the same at template" (bad "template" "") "declare to_n [template `G _`]"
  |> x "declare to_n [template_chain on `G _`]" |> clean "A11" |> equal "A11 with on: the second premise" on_thy "2: [| H ?x; G ?x |] ==> M ?x";
fun qual name q shown = T () |> x ("declare to_m [template_chain " ^ q ^ "]") |> clean name |> equal name lists_thy ("[] chain " ^ shown);
val _ = writeln "\nB  names";
val _ = qual "B1" "add" "add"; val _ = qual "B2" "`add`" "add"; val _ = qual "B3" "`del`" "del"; val _ = qual "B4" "`on`" "on"; val _ = qual "B5" "a.b" "a.b";
val _ = qual "B6" "`in`" "in"; val _ = qual "B7" "x'" "x'"; val _ = qual "B8" "to\<^sub>m" "to\<^sub>m"; val _ = qual "B9" "\<alpha>" "\<alpha>"; val _ = qual "B10" "add_left_2" "add_left_2";
val _ = T () |> x "declare to_n [template_chain! add on `G _` [simp]]" |> clean "B11" |> equal "B11" lists_thy "[simp]! add";
val _ = T () |> label "\nC  carried by morphisms: a locale interpreted, a bundle" |> x "locale L = fixes n :: nat assumes n: `n = n`" |> x "axiomatization where to_k: `G x ==> M n`" |> x "lemma (in L) k [template_chain add on `G _`]: `G x ==> M n` by (rule to_k)"
  |> x "interpretation i: L 3 by standard simp" |> x "bundle b = to_m [template_chain mu]" |> x "unbundle b" |> clean "C" |> check "C the qualifiers" (fn st =>
      let val s = lists_thy st in writeln ("      " ^ s); String.isSubstring "chain add" s andalso String.isSubstring "chain mu" s end);
val pf = T () |> x "declare law [template] to_m [template]" |> x "axiomatization where m0: `M 0`" |> x "notepad begin";
val _ = pf |> label "\nD  the name at apply_templates"
  |> no "D1 ?K" (bad "apply_templates" "") "note m0 [apply_templates ?K]" |> no "D2 ?K" (bad "apply_templates" "") "note m0 [apply_templates?K]" |> no "D3 'a" (bad "apply_templates" "") "note m0 [apply_templates 'a]"
  |> x "note m0 [apply_templates? K]" |> clean "D4" |> expect "D4 ? K" [("K.law", "W 0"), ("m0.law", undef)];
val _ = pf |> x "note m0 [apply_templates 700]" |> clean "D5" |> expect "D5 a number (3685)" [("700.law", "W 0")];
val _ = pf |> x "note m0 [apply_templates `on`]" |> clean "D6" |> expect "D6 a quoted name" [("on.law", "W 0")];
val _ = pf |> x "note m0 [apply_templates (limit 5) K.L]" |> clean "D7" |> expect "D7 a long name" [("K.L.law", "W 0")];
val _ = summary ();
