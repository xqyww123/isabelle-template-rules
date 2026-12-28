(* t2: the texts of the warnings, word for word with their lines, and the descriptions of the attributes and commands.
   Several unifiers are in rs4 and z5, the bound on the size in rs3, the errors in t1. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts S0 :: `nat set` Sa :: `nat set` sub :: `nat set => nat set => bool` a :: nat b :: nat c0 :: nat A :: `nat => bool` C1 :: `nat => bool` P :: `nat => bool` Q :: `nat => bool` Zz :: `nat => bool` M :: `nat => nat set => bool`"
  |> axioms ["int1: `(x::nat) : X Int Y ==> sub X Z ==> x : Z`", "int2: `(x::nat) : X Int Y ==> sub Y Z ==> x : Z`", "int3: `(!!x. x : X ==> x : Y Int Z) ==> sub X Y`",
    "za: `Zz x ==> x = b`", "z0: `Zz a`", "e0: `a = b`", "ac: `A x ==> C1 x`", "a0: `A c0`", "ap: `A x ==> P x`", "aq: `A x ==> Q x`", "toI: `P x ==> x : Sa Int S0`", "p0: `P a`"]
  |> clean "the constants" |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]" |> silent;
fun proof st = x "lemma True proof -" st;
val d = " [template_argument_dest]";

(*one rule with a name, one without, several, more than five*)
val _ = writeln "\nD   template rules that a dest rule disables";
val d1 = "The template dest rule\n  `?c : ?A Int ?B ==> ?c : ?A`\nopens the trigger ";
val d2 = "The template dest rule\n  `?c : ?A Int ?B ==> ?c : ?B`\nopens the trigger ";
val it = "and disables it in every context that has the dest rule"; val them = "and disables them in every context that has the dest rule";
val _ = T () |> x "declare int1 [template]" |> x ("declare IntD1" ^ d) |> says "D one rule with a name" [d1 ^ "premise of the template rule `int1` " ^ it] |> clean "D one";
val _ = T () |> x "declare int1[of _ _ _ S0, template]" |> x ("declare IntD1" ^ d)
  |> says "D one rule without a name" [d1 ^ "premise of the template rule\n  `[| ?x : ?X Int ?Y; sub ?X S0 |] ==> ?x : S0`\n" ^ it] |> clean "D one without a name";
val law = x "locale lt = fixes X :: `nat set`" #> x "lemma (in lt) law [template]: `x : X Int Y ==> sub Y Z ==> x : Z` sorry" #> x "interpretation i: lt S0 .";
val pair = x "lemma pair: `x : X Int Y ==> sub X X ==> x : X` `x : X Int Y ==> sub Y Y ==> x : Y` sorry" #> x "declare pair(2) [template]";
val _ = T () |> x "declare int1 [template]" |> law |> pair |> x "declare int1[of _ _ _ S0, template]" |> says "D the rules: nothing is said" [] |> x ("declare IntD2" ^ d)
  |> says "D several rules" [d2 ^ "premises of the template rules\n  `int1`\n  `i.law`\n  `pair(2)`\n  `[| ?x : ?X Int ?Y; sub ?X S0 |] ==> ?x : S0`\n" ^ them] |> clean "D several";
val five = x "declare int1 [template] int2 [template] int3 [template]" #> law #> pair;
val _ = T () |> five |> x ("declare IntD2" ^ d)
  |> says "D five rules: all are listed" [d2 ^ "premises of the template rules\n  `int1`\n  `int2`\n  `int3`\n  `i.law`\n  `pair(2)`\n" ^ them] |> clean "D five";
val _ = T () |> five |> x "declare pair(1) [template] int1[of _ _ _ S0, template] int2[of _ _ _ S0, template] int2[of _ _ _ Sa, template]" |> x ("declare IntD2" ^ d)
  |> says "D nine rules" [d2 ^ "premises of the template rules\n  `int1`\n  `int2`\n  `int3`\n  `i.law`\n  `pair(2)`\n  and 4 more\n" ^ them] |> clean "D nine";

(*two dest rules that go round, brought together by a merge*)
val _ = writeln "\nG   the taking apart of an argument at its limit";
fun limit_text arg steps stop = "Failed to take the following template argument apart\n  `" ^ arg ^ "`\nafter " ^ steps ^ "; no template rule is applied to it. It stopped at\n  `" ^ stop ^
  "`\nRaise template_argument_dest_limit if the fact is nested that deep; otherwise taking it apart does not end: remove a template dest rule with [template_argument_dest del]";
val _ =
  let
    val t1 = begin "TA" [st0] |> x "declare za [template_argument_dest] sym[of a b, template_argument_dest]" |> clean "G the one" |> finish;
    val t2 = begin "TB" [st0] |> x "declare sym[of b a, template_argument_dest]" |> clean "G the other" |> finish;
    val limit1 = x "note [[template_argument_dest_limit = 1]]";
  in
    begin "TC" [t1, t2] |> silent |> proof
    |> x "note z0 [apply_templates]" |> says "G the limit 100, by hand" [limit_text "Zz a" "100 dest steps in a row (template_argument_dest_limit = 100)" "b = a"]
    |> x "note z0 [apply_templates?]" |> says "G the limit 100, automatic" [limit_text "Zz a" "100 dest steps in a row (template_argument_dest_limit = 100)" "b = a"]
    |> limit1 |> x "note e0 [apply_templates]" |> says "G the limit 1" [limit_text "a = b" "1 dest step (template_argument_dest_limit = 1)" "b = a"] |> clean "G"
  end;

val _ = writeln "\nC   a saturated completion that is cut, at a dest rule without a name";
val _ = T () |> x "declare toI [template_chain]" |> x "lemma mem_r [template]: `(x::nat) : X ==> M x X` sorry" |> cmd "(saturated 2) p0" |> silent |> x "declare IntD1[of _ Sa, template_argument_dest]"
  |> says "C" ["Failed to complete the saturated template application to the following fact\n  `P a`\nwith the template dest rule\n  `?c : Sa Int ?B ==> ?c : Sa`\nbecause it exceeds the limit 2; the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit"]
  |> clean "C";

(*one form everywhere, in a proof and at the command*)
val _ = writeln "\nL   an attribute list that fails at an instance";
val refuse = Attrib.setup \<^binding>\<open>refuse_c0\<close> (Scan.succeed (Thm.rule_attribute [] (fn _ => fn th =>
  if exists_Const (fn (c, _) => Long_Name.base_name c = "c0") (Thm.prop_of th) then error "no c0" else th))) "";
fun R () = T () |> (fn st => state_of (refuse (Toplevel.theory_of st))) |> x "declare ac [template [refuse_c0]]" |> silent;
val list_text = "Error in applying the attribute list to the template instance \<open>C1 c0\<close>:\nno c0";
val _ = R () |> proof |> x "note a0 [apply_templates]" |> gives "L in a proof" 0 [list_text] |> clean "L in a proof";
val _ = R () |> cmd "a0" |> gives "L the command" 0 [list_text] |> clean "L the command";

(*in a proof and in the header of a block; on a theory, where only the step of another package leaves work: Cpt2 at two rules*)
val _ = writeln "\nW   a walk that stops at its limit";
fun stop_text fact n hint = "Failed to complete the forward application to the following fact\n  `" ^ fact ^ "`\nbecause it exceeds the limit " ^ nat n ^
  "; the facts made up to the limit are kept. Use " ^ hint ^ " to raise the limit";
val in_context = "apply_templates (limit N)"; val on_theory = "declare [[forward_app_limit = N]]";
fun D () = T () |> x "lemma dbl [template_chain]: `mono (f::nat => nat) ==> mono (%x. f (f x))` by (simp add: mono_def)" |> silent;
val _ = D () |> in_proof "fixes p :: `nat => nat` assumes h: `mono p`" |> x "note h [apply_templates]" |> says "W in a proof" [stop_text "mono p" 100 in_context] |> clean "W in a proof";
val _ = D () |> x "context fixes p :: `nat => nat` assumes h [apply_templates (limit 20)]: `mono p` begin" |> says "W in the header of a block" [stop_text "mono p" 20 in_context] |> x "end"
  |> clean "W in the header of a block";
fun second_package st =
  let val thy = Toplevel.theory_of st; val thm = Global_Theory.get_thm thy in
    state_of (Context.theory_map (Cpt2.Rules.put [thm "ap", thm "aq"] #> Cpt2.extract (thm "a0")) thy)
  end;
val _ = T () |> x "declare [[forward_app_limit = 1]]" |> second_package |> says "W on a theory" [stop_text "A c0" 1 on_theory]
  |> x "declare [[forward_app_limit = 2]]" |> second_package |> says "W the limit raised as the text says" [] |> clean "W on a theory";
(*the command, in either form, ends as on a theory, though it runs in a local theory; a proof at the same fact does not.  Cpt5 at two
  rules, by the list of ap: its step leaves work in the walk of the command, and in the one that the note begins for the instance, which says nothing*)
val pthy = T () |> axioms ["pc: `P x ==> C1 x`", "pq: `P x ==> Q x`"] |> x "declare ap [template [extract5]]" |> x "declare [[forward_app_limit = 2]]" |> finish;
val _ = Cpt5.rules := map (fn a => (a, Global_Theory.get_thm pthy a)) ["pc", "pq"];
fun L () = begin "L" [pthy] |> silent;
val once = [stop_text "A c0" 2 on_theory];
val _ = L () |> cmd "a0" |> says "W at the command" once |> clean "W at the command";
val _ = L () |> cmd "(saturated) a0" |> says "W at the command, saturated" once |> clean "W at the command, saturated";
val _ = L () |> x "context begin" |> cmd "a0" |> says "W at the command in a block" once |> clean "W at the command in a block";
val _ = L () |> proof |> x "note a0 [apply_templates]" |> says "W in a proof, the same fact" [stop_text "A c0" 2 in_context] |> clean "W in a proof, the same fact";

(*as Isabelle prints them, two blanks behind the colon*)
val _ = writeln "\nP   the descriptions";
fun printed names command =
  let
    val lines = Unsynchronized.ref ([]: string list); val writeln_fn = ! Private_Output.writeln_fn;
    val _ = Private_Output.writeln_fn := (fn ss => Unsynchronized.change lines (append (split_lines (content (implode ss)))));
    val _ = x command (T ());
    val _ = Private_Output.writeln_fn := writeln_fn;
  in cat_lines (filter (fn line => exists (fn a => String.isPrefix ("  " ^ a ^ ":") line) names) (! lines)) end;
fun described name names command text =
  let val s = printed names command in writeln s; if s = text then () else writeln ("      <<< expected:\n" ^ text); verdict name (s = text) end;
val _ = described "P print_attributes" ["template", "template_chain", "template_argument_dest", "apply_templates"] "print_attributes"
 (cat_lines
   ["  apply_templates:  template application to fact",
    "  template:  declaration of template rule",
    "  template_argument_dest:  declaration of template dest rule",
    "  template_chain:  declaration of chain rule"]);
val _ = described "P print_commands" ["template_instantiation"] "print_commands" "  template_instantiation:  apply template rules to facts";
val _ = summary ();
