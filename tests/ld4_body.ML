(* ld4: the whole warning of a loop, with its line breaks: one round and several, rules without a name, long propositions, types that change, rounds of several
   steps, the step of another package *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");
val _ = writeln "BODY";

(*the warnings as they are given, latest first*)
val whole = Unsynchronized.ref ([]: string list);
val _ =
  let val warning_fn = ! Private_Output.warning_fn in
    Private_Output.warning_fn := (fn ss =>
      (Unsynchronized.change whole (cons (XML.content_of (YXML.parse_body (implode ss)))); warning_fn ss))
  end;
(*all that was said since the last call or the last begin_proof*)
fun whole_says name messages st =
  let val ws = rev (! whole) in
    writeln (cat_lines ("      said:" :: ws));
    if ws = messages then () else writeln (cat_lines ("      <<< expected:" :: messages));
    whole := []; verdict name (ws = messages); st
  end;
fun begin_proof st = st |> zero |> tap (fn _ => whole := []);
fun hand_over name = x "lemma True" #> x "proof -" #> begin_proof #> x ("note " ^ name ^ " [apply_templates]");
fun T () = begin "T" [probe] |> limit 20;

val one = "stopped a loop of rules after one round: repeated, the round below would make larger and larger facts without end";
fun places k = "stopped loops of rules after one round, at " ^ k ^ " places: repeated, each round below would make larger and larger facts without end";
val first = "The template application to the following fact";

val _ = writeln "\n1  one round";
val _ = T () |> x "consts isoP :: `nat => nat => (nat => nat) => bool` invf :: `nat => (nat => nat) => nat => nat`"
  |> axioms ["iso_sym [template_chain]: `isoP G H h ==> isoP H G (invf G h)`"]
  |> in_proof "fixes G H :: nat and h :: `nat => nat` assumes a: `isoP G H h`" |> begin_proof |> x "note a [apply_templates]" |> clean "1"
  |> whole_says "1 one round" [cat_lines
   ["The template application to the following fact",
    "  \"isoP G H h\"",
    "stopped a loop of rules after one round: repeated, the round below would make larger and larger facts without end",
    "  the round:",
    "    isoP G H h",
    "    by iso_sym: isoP H G (invf G h)",
    "  in general: \"isoP ?G ?H ?h\" becomes \"isoP ?H ?G (invf ?G ?h)\""]];

val _ = writeln "\n2  several rounds";
fun S k =
  let val ks = map nat (1 upto k) in
    T () |> x ("consts P :: `nat => bool` ff :: `nat => nat` " ^ implode_space (map (fn i => "S" ^ i ^ " :: `nat => bool`") ks))
    |> axioms ("p0: `P 0`" :: maps (fn i => ["to" ^ i ^ " [template_chain]: `P x ==> S" ^ i ^ " x`", "l" ^ i ^ " [template_chain]: `S" ^ i ^ " x ==> S" ^ i ^ " (ff x)`"]) ks)
    |> hand_over "p0" |> clean ("2 " ^ nat k)
  end;
fun round i = ["  the round:", "    S" ^ i ^ " 0", "    by l" ^ i ^ ": S" ^ i ^ " (ff 0)", "  in general: \"S" ^ i ^ " ?x\" becomes \"S" ^ i ^ " (ff ?x)\""];
fun rounds k last = cat_lines ([first, "  \"P 0\"", places k] @ maps round ["1", "2", "3"] @ [last]);
(*with two or three places every block is shown and there is no last line*)
val _ = S 2 |> whole_says "2 two rounds" [cat_lines ([first, "  \"P 0\"", places "2"] @ round "1" @ round "2")];
val _ = S 3 |> whole_says "2 three rounds" [cat_lines
   ["The template application to the following fact",
    "  \"P 0\"",
    "stopped loops of rules after one round, at 3 places: repeated, each round below would make larger and larger facts without end",
    "  the round:",
    "    S1 0",
    "    by l1: S1 (ff 0)",
    "  in general: \"S1 ?x\" becomes \"S1 (ff ?x)\"",
    "  the round:",
    "    S2 0",
    "    by l2: S2 (ff 0)",
    "  in general: \"S2 ?x\" becomes \"S2 (ff ?x)\"",
    "  the round:",
    "    S3 0",
    "    by l3: S3 (ff 0)",
    "  in general: \"S3 ?x\" becomes \"S3 (ff ?x)\""]];
(*with four the last line is `  and 1 more place`*)
val _ = S 4 |> whole_says "2 four rounds" [rounds "4" "  and 1 more place"];
(*with five it has the plural*)
val _ = S 5 |> whole_says "2 five rounds" [cat_lines
   ["The template application to the following fact",
    "  \"P 0\"",
    "stopped loops of rules after one round, at 5 places: repeated, each round below would make larger and larger facts without end",
    "  the round:",
    "    S1 0",
    "    by l1: S1 (ff 0)",
    "  in general: \"S1 ?x\" becomes \"S1 (ff ?x)\"",
    "  the round:",
    "    S2 0",
    "    by l2: S2 (ff 0)",
    "  in general: \"S2 ?x\" becomes \"S2 (ff ?x)\"",
    "  the round:",
    "    S3 0",
    "    by l3: S3 (ff 0)",
    "  in general: \"S3 ?x\" becomes \"S3 (ff ?x)\"",
    "  and 2 more places"]];
val _ = S 7 |> whole_says "2 seven rounds" [rounds "7" "  and 4 more places"];

val _ = writeln "\n3  a rule without a name: inside the block, by its proposition in quotes";
fun without_name name st =
  let
    val th = Thm.put_name_hint Thm_Name.empty (Global_Theory.get_thm (Toplevel.theory_of st) name);
    val rule = {binding = Binding.empty, trigger = 1, chain = SOME {bang = false, qualifier = Binding.empty}, list = []};
  in state_of (Context.theory_map (Template_Rules.add_rule rule th) (Toplevel.theory_of st)) end;
fun G () = T () |> x "consts G :: `nat => bool`" |> axioms ["g0: `G 0`", "up: `G x ==> G (Suc x)`"] |> without_name "up";
fun nameless arrow = cat_lines
   [first, "  \"G 0\"", one,
    "  the round:",
    "    G 0",
    "    by \"G ?x " ^ arrow ^ " G (Suc ?x)\": G (Suc 0)",
    "  in general: \"G ?x\" becomes \"G (Suc ?x)\""];
val _ = G () |> hand_over "g0" |> clean "3" |> whole_says "3 a rule without a name" [nameless "==>"];
(*the console prints in the mode ASCII; here with symbols*)
val _ = Print_Mode.setmp [] (fn () =>
  G () |> hand_over "g0" |> clean "3'" |> whole_says "3' the same, printed with symbols" [nameless "\<Longrightarrow>"]) ();
(*a dest rule is a step of its own; its instance has no name*)
val _ = T () |> x "consts P :: `nat => bool` Q :: `nat => bool` ff :: `nat => nat` myconj :: `bool => bool => bool`"
  |> axioms ["p0: `P 0`", "tp [template_chain]: `P x ==> myconj (Q x) (P (ff x))`", "d2: `myconj A C ==> C`"]
  |> x "declare d2[of `Q y` for y, template_argument_dest]" |> hand_over "p0" |> clean "3''"
  |> whole_says "3'' a dest rule without a name" [cat_lines
   [first, "  \"P 0\"", one,
    "  the round:",
    "    P 0",
    "    by tp: myconj (Q 0) (P (ff 0))",
    "    by \"myconj (Q ?y) ?C ==> ?C\": P (ff 0)",
    "  in general: \"P ?x\" becomes \"P (ff ?x)\""]];

val _ = writeln "\n4  a proposition longer than 100 symbols: cut in the block, with the number of all";
val k97 = "k123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456";
val k98 = "k1234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567";
val f95 = "f1234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234";
(*the quoted fact is that of the saturated error: whole, broken as Isabelle breaks it; at N = 0, where no instance fits, as a round is cut*)
fun quoted name st =
  let
    val trs = Outer_Syntax.parse_text (Toplevel.theory_of st) (fn () => {skip_theory = false, theory = Toplevel.theory_of st})
      Position.start ("template_instantiation (saturated 0) " ^ name);
    val errs = maps (fn tr => #1 (Toplevel.command_errors tr st)) trs;
    val msg = XML.content_of (YXML.parse_body (cat_lines (map (#2 o #1) errs)));
    val (_, rest) = the (first_field "Failed to saturate the template application to the following fact\n" msg);
  in #1 (the (first_field "\nbecause it exceeds the limit 0;" rest)) end;
fun long () = T () |> x ("consts PP :: `nat => bool` w :: `nat => nat` " ^ k97 ^ " :: nat " ^ k98 ^ " :: nat")
  |> axioms ["a97: `PP " ^ k97 ^ "`", "a98: `PP " ^ k98 ^ "`", "wr [template_chain]: `PP x ==> PP (w x)`"];
val q97 = quoted "a97" (long ()); val q98 = quoted "a98" (long ());
val _ = writeln (cat_lines ["      the fact in the saturated error:", q97, q98]);
val _ = verdict "4 the fact in the saturated error is whole" (String.isSubstring k97 q97 andalso String.isSubstring k98 q98);
(*100 symbols: not cut; 104: cut*)
val _ = long () |> hand_over "a97" |> clean "4" |> whole_says "4 a start of 100 symbols" [cat_lines
   [first, q97, one,
    "  the round:",
    "    PP k123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456",
    "    by wr: PP (w k123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123\<dots> (104 symbols)",
    "  in general: \"PP ?x\" becomes \"PP (w ?x)\""]];
val _ = long () |> hand_over "a98" |> clean "4'" |> whole_says "4' a start of 101 symbols" [cat_lines
   [first, q98, one,
    "  the round:",
    "    PP k123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456\<dots> (101 symbols)",
    "    by wr: PP (w k123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123\<dots> (105 symbols)",
    "  in general: \"PP ?x\" becomes \"PP (w ?x)\""]];
(*cut in the other places of the block: the round in general, a rule without a name*)
fun wide () = T () |> x ("consts QQ :: `nat => bool` " ^ f95 ^ " :: `nat => nat`")
  |> axioms ["q0: `QQ 0`", "wide: `QQ x ==> QQ (" ^ f95 ^ " x)`"] |> without_name "wide";
val _ = wide () |> hand_over "q0" |> clean "4''" |> whole_says "4'' a rule without a name, longer than 100 symbols" [cat_lines
   [first, "  \"QQ 0\"", one,
    "  the round:",
    "    QQ 0",
    "    by \"QQ ?x ==> QQ (f1234567890123456789012345678901234567890123456789012345678901234567890123456789012345\<dots> (113 symbols)\": QQ (f1234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234 \<dots> (102 symbols)",
    "  in general: \"QQ ?x\" becomes \"QQ (f1234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234 \<dots> (103 symbols)\""]];
(*a symbol counts one*)
val _ = Print_Mode.setmp [] (fn () =>
  wide () |> hand_over "q0" |> clean "4'''" |> whole_says "4''' the same, printed with symbols" [cat_lines
   [first, "  \"QQ 0\"", one,
    "  the round:",
    "    QQ 0",
    "    by \"QQ ?x \<Longrightarrow> QQ (f123456789012345678901234567890123456789012345678901234567890123456789012345678901234567\<dots> (111 symbols)\": QQ (f1234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234 \<dots> (102 symbols)",
    "  in general: \"QQ ?x\" becomes \"QQ (f1234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234 \<dots> (103 symbols)\""]]) ();

(*wider than a line, not longer than 100 symbols: broken where it is quoted, as in the saturated error, in one line in the block*)
fun broad () = T () |> x "consts RR :: `nat => nat => nat => nat => bool` w :: `nat => nat` a12345678901234567890123456789 :: nat b12345678901234567890123456789 :: nat c1234567890123456789 :: nat"
  |> axioms ["r0: `RR 0 a12345678901234567890123456789 b12345678901234567890123456789 c1234567890123456789`", "wr [template_chain]: `RR x a b c ==> RR (w x) a b c`"];
val qr = quoted "r0" (broad ());
val _ = verdict "4b the fact in the saturated error stands on two lines" (length (split_lines qr) = 2);
val _ = broad () |> hand_over "r0" |> clean "4b" |> whole_says "4b a fact wider than a line" [cat_lines
   [first, qr, one,
    "  the round:",
    "    RR 0 a12345678901234567890123456789 b12345678901234567890123456789 c1234567890123456789",
    "    by wr: RR (w 0) a12345678901234567890123456789 b12345678901234567890123456789 c1234567890123456789",
    "  in general: \"RR ?x ?a ?b ?c\" becomes \"RR (w ?x) ?a ?b ?c\""]];

val _ = writeln "\n5  a round that changes types only: a line for each type variable that the round changes";
fun types name rule typ lines =
  T () |> x "consts tn :: `'a list => bool`"
  |> axioms ["t0: `tn ([] :: " ^ typ ^ ")`", "ty_up [template_chain]: `" ^ rule ^ "`"] |> hand_over "t0" |> clean name
  |> whole_says name [cat_lines
   ([first, "  \"tn []\"", one,
    "  the round:",
    "    tn []",
    "    by ty_up: tn []",
    "  in general: \"tn []\" becomes \"tn []\""] @ lines)];
val _ = types "5 one type variable" "tn ([] :: 'a list) ==> tn ([] :: 'a list list)" "nat list" ["    the type \"?'a\" becomes \"?'a list\""];
val _ = types "5' two" "tn ([] :: ('a * 'b) list) ==> tn ([] :: ('a list * 'b list) list)" "(nat * nat) list"
  ["    the type \"?'a\" becomes \"?'a list\"", "    the type \"?'b\" becomes \"?'b list\""];
val _ = types "5'' two, of which the round changes one" "tn ([] :: ('a * 'b) list) ==> tn ([] :: ('a list * 'b) list)" "(nat * nat) list"
  ["    the type \"?'a\" becomes \"?'a list\""];

val _ = writeln "\n6  a round of several steps, from the rule that is withheld on";
fun ABC () = T () |> x "consts A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` ff :: `nat => nat`"
  |> axioms ["a0: `A 0`", "ab [template_chain]: `A x ==> B x`", "bc [template_chain]: `B x ==> C x`", "ca [template_chain]: `C x ==> A (ff x)`"];
val _ = ABC () |> hand_over "a0" |> clean "6" |> whole_says "6 a round of three steps" [cat_lines
   [first, "  \"A 0\"", one,
    "  the round:",
    "    C 0",
    "    by ca: A (ff 0)",
    "    by ab: B (ff 0)",
    "    by bc: C (ff 0)",
    "  in general: \"C ?x\" becomes \"C (ff ?x)\""]] |> made "6 a round of three steps" 5;

val _ = writeln "\n7  a fact handed over to the step of another package: the same first line";
fun BP () = T () |> x "consts P :: `nat => bool` B :: `nat => bool` ff :: `nat => nat`"
  |> axioms ["p0: `P 0`", "b0: `B 0`", "bp: `B x ==> P x`", "pf [template_chain]: `P x ==> P (ff x)`"];
fun package setup hand name st =
  let
    val thy = Context.theory_map setup (Toplevel.theory_of st);
    val _ = begin_proof st;
    val _ = Context.proof_map (hand (Global_Theory.get_thm thy name)) (Proof_Context.init_global thy);
  in st end;
fun p_loop fact = cat_lines
   [first, "  \"" ^ fact ^ "\"", one,
    "  the round:",
    "    P 0",
    "    by pf: P (ff 0)",
    "  in general: \"P ?x\" becomes \"P (ff ?x)\""];
val _ = BP () |> package (Cpt.Preds.map (cons "T.P")) Cpt.extract "p0"
  |> whole_says "7 the fact handed on as it is" [p_loop "P 0"] |> made "7 the fact handed on as it is" 1;
val _ = (fn st => package (Cpt2.Rules.put [Global_Theory.get_thm (Toplevel.theory_of st) "bp"]) Cpt2.extract "b0" st) (BP ())
  |> whole_says "7' what a rule of the other package gives of it" [p_loop "B 0"] |> made "7' what a rule of the other package gives of it" 1;

val _ = writeln "\n8  the two functions for a package that detects loops outside a walk";
val _ =
  let
    val st = ABC () |> x "consts K :: bool"; val ctxt = Toplevel.context_of st; val thy = Toplevel.theory_of st;
    val prop = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);
    fun step (name, given): Template_Rules.label Forward_Loop_Detection.step =
     {key = (name, 0), label = {text = K name, withheld = true}, rule = Global_Theory.get_thm thy name, moves = [], prop = prop given};
    fun loop domain image start steps: Template_Rules.label Forward_Loop_Detection.loop =
     {domain = prop domain, image = prop image, start = prop start, round = map step steps};
    val from_ca = loop "C ?x" "C (ff ?x)" "K ==> C 0" [("ca", "K ==> A (ff 0)"), ("ab", "K ==> B (ff 0)"), ("bc", "K ==> C (ff 0)")];
    val from_ab = loop "A ?x" "A (ff ?x)" "A 0" [("ab", "B 0"), ("bc", "C 0"), ("ca", "A (ff 0)")];
    (*as concept shows a statement: without the premise that it put in front*)
    val lines = Template_Rules.round_lines ctxt (Syntax.string_of_term ctxt o Logic.strip_imp_concl) from_ca;
  in
    writeln (cat_lines lines);
    verdict "8 the lines of a round, its propositions printed by the package" (lines =
     ["  the round:",
      "    C 0",
      "    by ca: A (ff 0)",
      "    by ab: B (ff 0)",
      "    by bc: C (ff 0)",
      "  in general: \"C ?x\" becomes \"C (ff ?x)\""]);
    (*the step that puts the node ff above the variable is the one withheld*)
    verdict "8 is_choice at the round from ca, and from ab"
      (Template_Rules.is_choice thy from_ca andalso not (Template_Rules.is_choice thy from_ab))
  end;
val _ = summary ();
