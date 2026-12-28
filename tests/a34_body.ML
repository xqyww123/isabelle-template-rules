(* a34: the name of a rule in a message: the name under which the context of the message reads its theorem, with the index of a theorem of a
   fact of several; for a theorem without a name hint the binding that an ML caller gave, else the proposition.  In the warning for template
   rules that a dest rule disables, in that of a completion that is cut, and in that of a loop. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts Sa :: `nat set` Tb :: `nat set` a0 :: nat P :: `nat => bool` M :: `nat => nat set => bool` sub :: `nat set => nat set => bool` S0 :: `nat set`"
  |> x "axiomatization where mem_r: `(x::nat) : A ==> M x A` and pa: `P a0` and toI: `P x ==> x : Sa Int Tb` and int1: `x : X Int Y ==> sub X Z ==> x : Z` and int2: `x : X Int Y ==> sub Y Z ==> x : Z`"
  |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]"; val d = " [template_argument_dest]";

(*the warning for disabled rules: one rule with a name stands in the line, else each on a line of its own; at most five lines*)
fun disabled which = "The template dest rule   \"?c : ?A Int ?B ==> ?c : ?A\" opens the trigger " ^ which ^ " in every context that has the dest rule";
fun disabled_name name = disabled ("premise of the template rule \"" ^ name ^ "\" and disables it");
fun disabled_prop prop = disabled ("premise of the template rule   \"" ^ prop ^ "\" and disables it");
val _ = T () |> label "\nN1  a rule of an interpretation, a locale's fact by its qualified name, a rule of the theory, a fact of two theorems, a rule without a name"
  |> x "locale lt = fixes X :: `nat set`" |> x "lemma (in lt) law [template]: `x : X Int Y ==> sub Y Z ==> x : Z` sorry" |> x "lemma (in lt) law0: `x : X Int Y ==> sub X Z ==> x : Z` sorry"
  |> x "interpretation i: lt S0 ." |> x "declare lt.law0 [template]" |> x "declare int2 [template]"
  |> x "lemma pair: `x : X Int Y ==> sub X X ==> x : X` `x : X Int Y ==> sub Y Y ==> x : Y` sorry" |> x "declare pair [template]"
  |> x "declare int1[of _ _ _ S0, template]" |> zero |> x ("declare IntD1" ^ d) |> clean "N1"
  |> said "N1 six rules, the last not listed" [disabled "premises of the template rules   \"i.law\"   \"lt.law0\"   \"int2\"   \"pair(1)\"   \"pair(2)\"   and 1 more and disables them"];
val _ = T () |> label "\nN1a  a rule without a name in the list" |> x "lemma pair: `x : X Int Y ==> sub X X ==> x : X` `x : X Int Y ==> sub Y Y ==> x : Y` sorry" |> x "declare pair(2) [template] int1[of _ _ _ S0, template]"
  |> zero |> x ("declare IntD1" ^ d) |> clean "N1a" |> said "N1a" [disabled "premises of the template rules   \"pair(2)\"   \"[| ?x : ?X Int ?Y; sub ?X S0 |] ==> ?x : S0\" and disables them"];
val _ = T () |> label "\nN1'  one key declared from two theorems: the first theorem's name" |> x "lemma int1': `x : X Int Y ==> sub X Z ==> x : Z` sorry" |> x "declare int1 [template] int1' [template]" |> zero |> x ("declare IntD1" ^ d)
  |> clean "N1'" |> said "N1'" [disabled_name "int1"];
fun by_ml name st =
  let val th = Skip_Proof.make_thm st0 (Syntax.read_prop_global st0 "x : X Int Y ==> sub X S0 ==> x : S0") in
    state_of (Context.theory_map (Tpl.add_rule {name = name, trigger = 1, chain = NONE, list = []} (Drule.export_without_context th)) (Toplevel.theory_of st))
  end;
val _ = T () |> label "\nN1''  a theorem without a name hint, from ML with a binding" |> by_ml (SOME (["q"], "r")) |> zero |> x ("declare IntD1" ^ d) |> said "N1'' the binding" [disabled_name "q.r"];
val _ = T () |> label "\nN1'''  and without one" |> by_ml NONE |> zero |> x ("declare IntD1" ^ d) |> said "N1''' the proposition" [disabled_prop "[| ?x : ?X Int ?Y; sub ?X S0 |] ==> ?x : S0"];

(*the warning of a completion that is cut*)
fun cut cause = "Failed to complete the saturated template application to the following fact   \"P a0\" " ^ cause ^ " because it exceeds the limit 2; the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit";
fun named name = cut ("with template dest rule \"" ^ name ^ "\",");
val sat = x "declare toI [template_chain] mem_r [template]" #> cmd "(saturated 2) pa" #> zero;
val li = x "locale li = fixes X :: `nat set`";
val _ = T () |> label "\nN2a  IntD1" |> sat |> x ("declare IntD1" ^ d) |> said "N2a" [named "IntD1"];
val _ = T () |> label "\nN2b  a lemma that is the dest rule" |> sat |> x "lemma dd [template_argument_dest]: `(x::nat) : X Int Y ==> x : X` sorry" |> said "N2b" [named "dd"];
val _ = T () |> label "\nN2c  the dest rule of a locale at two interpretations" |> sat |> li |> x "lemma (in li) dl [template_argument_dest]: `x : X Int Y ==> x : X` sorry" |> said "N2c in the locale" []
  |> x "interpretation i: li Sa ." |> said "N2c the first" [named "i.dl"] |> zero |> x "interpretation j: li Tb ." |> said "N2c the second, which fits no recorded fact" [] |> clean "N2c";
val _ = T () |> label "\nN2d  a locale's fact by its qualified name" |> sat |> li |> x "lemma (in li) dl0: `x : X Int Y ==> x : X` sorry" |> x ("declare li.dl0" ^ d) |> said "N2d" [named "li.dl0"];
val _ = T () |> label "\nN2e  del" |> x ("declare IntD1" ^ d) |> sat |> x "declare IntD1 [template_argument_dest del]" |> said "N2e" [named "IntD1"];
val _ = T () |> label "\nN2f  the second theorem of a fact" |> sat |> x "lemma two: `(x::nat) : X Int Y ==> x : X` `(x::nat) : X Int Y ==> x : Y` sorry" |> x ("declare two(2)" ^ d) |> said "N2f" [named "two(2)"];
val _ = T () |> label "\nN2g  a dest rule without a name" |> sat |> x "declare IntD1[of _ Sa, template_argument_dest]" |> said "N2g" [cut "with the template dest rule   \"?c : Sa Int ?B ==> ?c : Sa\""] |> clean "N2";

(*the warning of a loop: the rules of the round*)
val _ = T () |> label "\nN3  a rule of an interpretation" |> x "locale lu = fixes k :: nat" |> x "lemma (in lu) up [template_chain]: `P x ==> P (x + k)` sorry"
  |> x "interpretation i: lu 0 ." |> x "lemma True" |> x "proof -" |> zero |> x "note pa [apply_templates]" |> clean "N3" |> said "N3 a rule of an interpretation" ["    by i.up: P (a0 + 0)"];
val _ = T () |> label "\nN3'  a theorem of a fact of two, a dest rule by its qualified name" |> x "consts Q :: `nat => bool` myconj :: `bool => bool => bool`"
  |> x "lemma ups: `P x ==> myconj (Q x) (P (Suc x))` `Q x ==> Q x` sorry" |> x "declare ups(1) [template_chain]" |> x "locale ld = fixes X :: nat" |> x "lemma (in ld) d2: `myconj A C ==> C` sorry" |> x ("declare ld.d2" ^ d)
  |> x "lemma True" |> x "proof -" |> zero |> x "note pa [apply_templates]" |> clean "N3'" |> said "N3' a theorem of a fact of two, a dest rule" ["    by ups(1): myconj (Q a0) (P (Suc a0))     by ld.d2: P (Suc a0)"];
val _ = summary ();
