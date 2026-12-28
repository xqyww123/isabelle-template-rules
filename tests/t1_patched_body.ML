(* t1: the texts of the errors of a declaration, word for word with their lines, in all their forms; of a post-processing hook that fails; the
   warning of a step.  The other warnings are in t2. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` Q :: `nat => bool` C1 :: `nat => bool` c0 :: nat hm :: `(nat => nat) => bool` sub :: `nat set => nat set => bool` R :: `nat => nat => bool` Q6 :: `nat => bool` S0 :: `nat set`"
  |> x "axiomatization where int1: `(x::nat) : X Int Y ==> sub X Z ==> x : Z` and ac: `A x ==> C1 x` and ca: `C1 x ==> A x` and qa: `Q x ==> A x` and a0: `A c0` and sc: `hm f ==> x = y ==> u = v ==> f x = f y`"
  |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]"; val out = x "end";
fun bad prem = "lemma [template]: `" ^ prem ^ " ==> C1 c0` sorry";

(*one dest rule with a name, one without, several; "it", or "its conclusion" where the premise has parameters or assumptions*)
fun opened prem rest = "The trigger premise\n  `" ^ prem ^ "`\nis not atomic: the template dest " ^ rest;
val conj = "rules\n  `conjunct1`\n  `conjunct2`\n";
val d = "[template_argument_dest]";
val _ = T () |> label "\nT1  the trigger premise is not atomic"
  |> errs "T1 several" (opened "A ?x & Q ?x" (conj ^ "open it")) (bad "A x & Q x")
  |> errs "T1 several, a parameter" (opened "!!i. i : ?I ==> A (?f i) & Q (?f i)" (conj ^ "open its conclusion")) (bad "(!!i. i : I ==> A (f i) & Q (f i))")
  |> errs "T1 one, a parameter" (opened "!!i. i : ?I ==> ALL x:?X i. A x" "rule `bspec` opens its conclusion") (bad "(!!i. i : I ==> ALL x:X i. A x)")
  |> x ("declare IntD1 " ^ d) |> errs "T1 one" (opened "?x : ?X Int ?Y" "rule `IntD1` opens it") "declare int1 [template]"
  |> clean "T1";
val _ = T () |> label "\nT1  a dest rule without a name" |> x "declare bspec [template_argument_dest del]"
  |> x "declare bspec[of S0, template_argument_dest]" |> x "declare IntD1[of _ S0, template_argument_dest]"
  |> errs "T1 one without a name" (opened "?x : S0 Int ?Y" "rule\n  `?c : S0 Int ?B ==> ?c : S0`\nopens it") (bad "x : S0 Int Y")
  |> errs "T1 one without a name, a parameter" (opened "!!i. i : ?I ==> ALL x:S0. R i x" "rule\n  `[| ALL x:S0. ?P x; ?x : S0 |] ==> ?P ?x`\nopens its conclusion")
      (bad "(!!i. i : I ==> ALL x:S0. R i x)")
  (*in a list its proposition stands on its line*)
  |> x ("declare IntD2 " ^ d) |> errs "T1 several, one without a name" (opened "?x : S0 Int ?Y" "rules\n  `?c : S0 Int ?B ==> ?c : S0`\n  `IntD2`\nopen it") (bad "x : S0 Int Y")
  |> clean "T1 without a name";
(*every dest rule is listed*)
val _ = T () |> label "\nT1  six dest rules" |> x ("lemma six: " ^ implode_space (map (fn i => "`Q6 x ==> R x " ^ nat i ^ "`") (1 upto 6)) ^ " sorry") |> x ("declare six " ^ d)
  |> errs "T1 six" (opened "Q6 ?x" ("rules\n" ^ implode (map (fn i => "  `six(" ^ nat i ^ ")`\n") (1 upto 6)) ^ "open it")) (bad "Q6 x") |> clean "T1 six";

(*a variable at the head of the trigger premise*)
fun head prem what = "The trigger premise\n  `" ^ prem ^ "`\nhas " ^ what;
val _ = T () |> label "\nT3  a variable at the head"
  |> errs "T3 its head" (head "?p ?x" "a schematic variable at its head") (bad "p x")
  |> errs "T3 the head of its conclusion" (head "!!x. x : ?X ==> ?p x" "a schematic variable at the head of its conclusion") (bad "(!!x. x : X ==> p x)")
  |> errs "T3 a parameter" (head "!!p. p ?x ==> p ?y" "one of its parameters at the head of its conclusion") (bad "(!!p. p x ==> p y)");

(*a dest rule without a premise; then a rule that leads to two that go round, brought together by a merge*)
val _ = T () |> label "\nT4  a dest rule without a premise" |> errs "T4" "The template dest rule\n  `?t = ?t`\nhas no premise" ("declare refl " ^ d);
val _ =
  let
    val a = begin "TA" [st0] |> x "declare ac [template_argument_dest]" |> finish; val b = begin "TB" [st0] |> x "declare ca [template_argument_dest]" |> finish;
    fun limit_is steps = "The template dest rule\n  `Q ?x ==> A ?x`\nis not registered: taking its own result apart has not ended after " ^ steps;
  in
    begin "TC" [a, b] |> label "\nG  the limit at the registration of a dest rule"
    |> errs "G the plural" (limit_is "100 dest steps in a row (template_argument_dest_limit = 100)") ("declare qa " ^ d)
    |> x "declare [[template_argument_dest_limit = 1]]" |> errs "G the singular" (limit_is "1 dest step (template_argument_dest_limit = 1)") ("declare qa " ^ d) |> clean "G"
  end;

val _ = T () |> label "\nP  the pattern"
  |> errs "P a pattern" "The pattern\n  `C1 zz`\nfits no premise of the template rule\n  `[| ?x : ?X Int ?Y; sub ?X ?Z |] ==> ?x : ?Z`" "declare int1 [template on `C1 zz`]"
  |> errs "P with _" "The pattern\n  `sub _ {_}`\nfits no premise of the template rule\n  `A ?x ==> C1 ?x`" "declare ac [template on `sub _ {_}`]"
  |> errs "P no premise" "The template rule\n  `A c0`\nhas no premise that could be its trigger premise" "declare a0 [template]";

(*the rule and the instance on which its list is read, followed by Isabelle's error; a list inside a list: the lines nest, each with its rule*)
val sc_list = "Error in the attribute list of the template rule \<open>[| hm ?f; ?x = ?y; ?u = ?v |] ==> ?f ?x = ?f ?y\<close>, \
  \applied to its instance \<open>[| ?x = ?y; ?u = ?v |] ==> f ?x = f ?y\<close>:\n";
val sc_inner = sc_list ^ "Error in the attribute list of the template rule \<open>[| ?x = ?y; ?u = ?v |] ==> f ?x = f ?y\<close>, \
  \applied to its instance \<open>?u = ?v ==> f x = f y\<close>:\nUndefined fact: `nofact` (line 1)";
val _ = T () |> label "\nA  an error while a list is read"
  |> errs "A" (sc_list ^ "Undefined fact: `nofact` (line 1)") "declare sc [template on `hm _` [OF nofact]]"
  |> errs "A an attribute that cannot work on an instance" (sc_list ^ "OF: no unifiers") "declare sc [template on `hm _` [OF a0]]"
  |> errs "A a list inside a list" sc_inner "declare sc [template on `hm _` [template [OF nofact]]]"
  |> x "lemma True proof -" |> errs "A a list inside a list, in a proof" sc_inner "note sc [template on `hm _` [template [OF nofact]]]";
(*the marks are those of the text: printed as symbols*)
val _ = Print_Mode.setmp [] (fn () => T () |> errs "A printed with symbols"
  "Error in the attribute list of the template rule \<open>\<lbrakk>hm ?f; ?x = ?y; ?u = ?v\<rbrakk> \<Longrightarrow> ?f ?x = ?f ?y\<close>, \
  \applied to its instance \<open>\<lbrakk>?x = ?y; ?u = ?v\<rbrakk> \<Longrightarrow> f ?x = f ?y\<close>:\nUndefined fact: `nofact` (line 1)"
  "declare sc [template on `hm _` [OF nofact]]") ();

(*a fact named in the list: every such fact, each once, in the singular and the plural*)
fun uses rest = "The attribute list of the template rule   \"[| hm ?f; ?x = ?y; ?u = ?v |] ==> ?f ?x = ?f ?y\" uses the " ^ rest ^
  " on this context; the rule cannot be kept outside it. Declare the rule in a locale, or with \"notes\" in the header of the context";
val _ = T () |> label "\nL  facts named in the list" |> x "context fixes x y z :: nat assumes xy: `x = y` and yz: `y = z` begin"
  |> no "L two" (uses "facts   \"x = y\"   \"y = z\" which depend") "declare sc [template on `hm _` [OF xy yz]]"
  |> no "L one twice" (uses "fact   \"x = y\" which depends") "declare sc [template on `hm _` [OF xy xy]]"
  |> no "L one beside one of the theory" (uses "fact   \"y = z\" which depends") "declare sc [template on `hm _` [OF refl yz]]"
  |> equal "L no rule" here "" |> out;

(*Error in post-processing the template instance `instance`: followed by the error, the brackets literal*)
val failing = Context.theory_map (Concept.add_post_processing 2 (fn _ => fn _ => error "the hook"));
val _ = state_of (failing (Toplevel.theory_of (T ()))) |> label "\nH  a hook that fails" |> x "declare ac [template]" |> x "lemma True proof -" |> zero |> x "note a0 [apply_templates]"
  |> said "H the text" ["Error in post-processing the template instance \<open>C1 c0\<close>: the hook"] |> made "H" 0 |> clean "H";

(*a step runs in a context that is not visible, and says what it has to say by cond_warning*)
val visible = Unsynchronized.ref true;
fun warning_node fact : Walk.node =
  {kind = "warning", fact = fact, form = NONE, data = NONE, one = fn _ => fn _ => fn _ => NONE,
   taken = fn _ => fn _ => fn _ => SOME {all = NONE, step = fn walk => fn context =>
    (visible := Context_Position.is_visible (Context.proof_of context); Template_Rules.cond_warning walk (fn () => "The walk at a step"); context)}};
val step_warns = Attrib.setup \<^binding>\<open>step_warns\<close> (Scan.succeed (Thm.declaration_attribute (Walk.hand_over o warning_node))) "";
val _ = state_of (step_warns (Toplevel.theory_of (T ()))) |> label "\nW  the warning of a step" |> x "bundle bw = a0 [step_warns]" |> x "lemma True proof -" |> zero |> x "note a0 [step_warns]" |> said "W in a proof" ["The walk at a step"]
  |> check "W the step's context is not visible" (fn _ => not (! visible)) |> zero |> x "include bw" |> said "W a bundle: silent" [] |> clean "W";
val _ = summary ();
