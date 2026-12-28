(* s19: dest rules declared in a block *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts grp :: `nat => bool` mem :: `nat => nat => bool` prd :: `nat => nat => nat` Q :: `nat => bool` R :: `nat => nat => bool` G0 :: nat a0 :: nat"
  |> x "axiomatization where g0: `grp G0` and law: `grp G ==> Q G` and mlaw: `mem x G ==> R x G` and m0: `mem a0 (prd G0 G0)`" |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]";
val dr = "lemma mem_prd1 [template_argument_dest]: `mem x (prd G H) ==> mem x G` sorry";
val out = x "end";
val defaults = [@{thm conjunct1}, @{thm conjunct2}, @{thm spec}, @{thm mp}, @{thm bspec}];
fun table_of context = commas (map (show (Context.proof_of context)) (filter_out (member Thm.eq_thm_prop defaults) (Template_Rules.dest_rules_of context)));
fun table st = table_of (Context.Theory (Toplevel.theory_of st)); fun table_here st = table_of (Context.Proof (Toplevel.context_of st));
fun parts n st = commas (map (show (Toplevel.context_of st)) (Template_Store.parts_of (Context.Theory (Toplevel.theory_of st)) (Global_Theory.get_thm (Toplevel.theory_of st) n)));
fun warned name names = said name [commas_quote names];
fun refused name msg text st = st |> no name msg text |> equal (name ^ ": nothing enters the table") table_here "";
fun in_block rule prem = "The template dest rule   \"" ^ rule ^ "\" cannot be declared in a context with assumptions: outside the context its first premise would be   \"" ^ prem ^
  "\" Declare it in the theory or in a locale, or with \"notes\" in the header of the context";

(*a dest rule whose exported form has premises in front that the export added is an error at its command*)
val _ = T () |> label "\nB1  a block with an assumption" |> x "declare law [template]" |> x "context fixes G assumes g: `grp G` begin" |> refused "B1" (in_block "mem ?x (prd G ?H) ==> mem ?x G" "grp G") dr |> out |> equal "B1 the parts of grp G0 on the theory" (parts "g0") "grp G0";
val _ = T () |> label "\nB2  declare of an existing theorem in it" |> x "context fixes G assumes g: `grp G` begin" |> refused "B2" (in_block "?c : ?A Int ?B ==> ?c : ?A" "grp G") "declare IntD1 [template_argument_dest]" |> out;
(*a context that only fixes variables is accepted, and the warning goes by the exported form: a dest rule with the first premise mem x G disables on the theory a rule with the
  trigger premise mem ?x ?G registered before, which the form in the block, with G fixed, does not show.
  B3: as exported the rule opens its own result, an error at its command, and no warning; B3' has a rule that ends in its place*)
val _ = T () |> label "\nB3  a block that only fixes, a template rule on mem before" |> x "declare mlaw [template]" |> x "context fixes G :: nat begin" |> zero
  |> refused "B3" "The template dest rule   \"mem ?x ?G ==> mem ?x (prd ?G ?G) & grp ?G\" is not registered: it opens its own result, so taking a fact apart with it does not end"
    "lemma mem_d3 [template_argument_dest]: `mem x G ==> mem x (prd G G) & grp G` sorry" |> said "B3 no warning" [] |> out |> clean "B3" |> equal "B3 the theory's table" table "";
val _ = T () |> label "\nB3'  the same with a rule that ends" |> x "declare mlaw [template]" |> x "context fixes G :: nat begin" |> zero
  |> ok "B3'" "lemma mem_d3 [template_argument_dest]: `mem x G ==> Q x & grp G` sorry" |> warned "B3' the warning names mlaw" ["mlaw"] |> out |> clean "B3'"
  |> equal "B3' the theory's table" table "mem ?x ?G ==> Q ?x & grp ?G";
(*a locale is accepted; at an interpretation the instance of the rule enters the theory's table*)
val _ = T () |> label "\nB4  a locale" |> x "locale gr = fixes G assumes g: `grp G`" |> x "context gr begin" |> ok "B4" dr |> out |> equal "B4 nothing on the theory before" table "" |> x "interpretation i: gr G0 sorry" |> clean "B4"
  |> equal "B4 the theory's table" table "mem ?x (prd G0 ?H) ==> mem ?x G0" |> equal "B4 the parts" (parts "m0") "mem a0 G0" |> equal "B4 the parts of grp G0" (parts "g0") "grp G0";
(*an unnamed context with an assumption inside a locale is the error*)
val _ = T () |> label "\nB5  an unnamed context with an assumption inside a locale" |> x "locale gr = fixes G assumes g: `grp G`" |> x "context gr begin" |> x "context fixes H assumes h: `grp H` begin" |> refused "B5" (in_block "mem ?x (prd G H) ==> mem ?x G" "grp H") dr |> out |> out;
(*a theorem without a premise is no dest rule: here the premise meant is the assumption itself*)
val _ = T () |> label "\nB6  the assumption itself as the premise meant" |> x "context fixes x G H assumes m: `mem x (prd G H)` begin" |> refused "B6" "no premise" "lemma mem_prd1 [template_argument_dest]: `mem x G` sorry" |> out;
(*notes [template_argument_dest] = ... in the header of the block: there it acts on the rule as written and leaves nothing in the theory*)
val _ = T () |> label "\nB7  notes in the header" |> ok "B7" "context fixes G assumes g: `grp G` notes [template_argument_dest] = IntD1 begin" |> equal "B7 in the block" table_here "?c : ?A Int ?B ==> ?c : ?A" |> out |> clean "B7" |> equal "B7 the theory" table "";
(*at theory level the declaration works, and del too*)
val _ = T () |> label "\nB8  at theory level" |> ok "B8" dr |> equal "B8 the parts" (parts "m0") "mem a0 G0" |> ok "B8 del" "declare mem_prd1 [template_argument_dest del]" |> equal "B8 the parts after del" (parts "m0") "mem a0 (prd G0 G0)";
val _ = summary ();
