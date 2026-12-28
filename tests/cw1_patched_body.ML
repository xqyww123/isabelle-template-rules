(* cw1: the warnings of a saturated completion that is cut, word for word with their lines: at the declaration of a template rule, by the name of the rule, for a
   rule without a name, at a merge, at a fact of a block of a concept. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val _ = Block.content := [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("mon S", [])])]])];
fun text fact cause limit =
  "Failed to complete the saturated template application to the following fact\n  `" ^ fact ^ "`\n" ^ cause ^ "because it exceeds the limit " ^ nat limit ^
  "; the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit";
fun with_rule a = "with template rule `" ^ a ^ "`, ";
fun nameless prop = "with the template rule\n  `" ^ prop ^ "`\n";
val merging = "when merging the imported theories, ";

val fix = begin "Fix" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts RH :: `nat => bool` MH :: `nat => bool` L :: `nat => nat => bool` red :: nat blue :: nat mon :: `nat => bool` RS :: `nat => nat => bool` TR :: `nat => bool` D :: `nat => nat => bool`"
  |> axioms ["rh: `RH red`", "rb: `RH blue`", "r2m [template_chain]: `RH f ==> MH f`", "lm [template]: `MH f ==> L 1 f`", "l2: `MH f ==> L 2 f`", "l3: `MH f ==> L 3 f`",
    "grow: `MH f ==> MH (Suc f)`", "top: `RH f ==> L 9 f`",
    "toD: `RH f ==> D (" ^ implode (replicate 50 "Suc (") ^ "0" ^ implode (replicate 50 ")") ^ ") f`", "down: `D (Suc n) f ==> D n f`"]
  |> x "lemma two: `MH f ==> L 4 f` `MH f ==> L 5 f` sorry"
  |> clean "the constants" |> finish;
fun T () = begin "T" [fix] |> silent;
val red = text "RH red";

val _ = writeln "\n1   a rule with a name: \"with template rule \"grow\", because it exceeds the limit ...\"";
val _ = T () |> cmd "(saturated 2) rh" |> gives "1 the command" 2 [] |> x "declare l2 [template]" |> gives "1 a template rule" 0 [red (with_rule "l2") 2]
  |> x "declare grow [template_chain]" |> gives "1 a chain rule, by the same words" 0 [red (with_rule "grow") 2]
  |> x "declare l3 [template [simp]]" |> gives "1 with a list" 0 [red (with_rule "l3") 2]
  (*a rule that fits the fact itself: its instance is made, and the warning comes too*)
  |> x "declare top [template]" |> gives "1 a rule at the fact itself" 1 [red (with_rule "top") 2] |> clean "1";
(*the number is the limit in force; the chain of `down` ends by itself and is longer than the limits: a rule that goes round, as `grow`, is cut after one round where N leaves room for it*)
val toD = x "declare toD [template_chain]";
val _ = T () |> cmd "(saturated 7) rh" |> gives "1 the limit 7" 2 [] |> toD |> x "declare down [template_chain]" |> says "1 the number is the limit in force" [red (with_rule "down") 7] |> clean "1 the limit 7";
(*once for each fact: two facts with the limits 20 and 40, both cut in one completion*)
val _ = T () |> toD |> cmd "(saturated 20) rh" |> cmd "(saturated 40) rb" |> silent |> x "declare down [template_chain]"
  |> says "1 two facts, each at its own limit" [red (with_rule "down") 20, text "RH blue" (with_rule "down") 40] |> clean "1 two facts";
(*a lemma that is itself the rule: the attribute runs before the fact is bound*)
val _ = T () |> cmd "(saturated 2) rh" |> silent |> x "lemma late [template]: `MH f ==> L 6 f` sorry" |> gives "1 a lemma with the attribute" 0 [red (with_rule "late") 2] |> clean "1 a lemma with the attribute";

(*the name under which the context of the message reads the rule's theorem, with the index of a theorem of a fact of several*)
val _ = writeln "\n2   the name of the rule";
val _ = T () |> cmd "(saturated 2) rh" |> silent |> x "declare two(2) [template]" |> says "2 the second theorem of a fact" [red (with_rule "two(2)") 2];
val _ = T () |> x "locale li = fixes a :: nat" |> x "lemma (in li) law [template]: `MH f ==> L a f` sorry" |> cmd "(saturated 2) rh" |> silent
  (*the warning comes also at an interpretation, where the theory is not visible*)
  |> x "interpretation i: li red ." |> says "2 a rule of a locale at its interpretation" [red (with_rule "i.law") 2] |> clean "2 a rule of a locale";
(*a theorem without a name hint: the binding that an ML caller gave*)
fun by_ml binding st =
  let
    val thy = Toplevel.theory_of st;
    val th = Global_Theory.get_thm thy "l2" OF [@{thm asm_rl}];
  in state_of (Context.theory_map (Template_Rules.add_rule {binding = binding, trigger = 1, chain = NONE, list = []} th) thy) end;
val _ = T () |> cmd "(saturated 2) rh" |> silent |> by_ml (Binding.name "from_ml") |> says "2 the binding of an ML caller" [red (with_rule "from_ml") 2];

(*the proposition of the rule on a line of its own, in quotes, as the fact*)
val _ = writeln "\n3   a rule without a name";
val _ = T () |> cmd "(saturated 2) rh" |> silent |> x "declare l2[of blue, template]" |> gives "3 at another argument: nothing is due" 0 []
  |> x "declare l2[of red, template]" |> gives "3 a rule without a name" 0 [red (nameless "MH red ==> L 2 red") 2] |> clean "3";
val _ = T () |> cmd "(saturated 2) rh" |> silent |> by_ml Binding.empty |> says "3 from ML, with an empty binding" [red (nameless "MH ?f ==> L 2 ?f") 2];

(*at the beginning of a theory: the text for a merge, once for each fact, and nothing else*)
val _ = writeln "\n4   a merge";
val a = begin "A" [fix] |> cmd "(saturated 2) rh" |> cmd "(saturated 3) rb" |> finish;
val b = begin "B" [fix] |> x "declare grow [template_chain]" |> x "declare l2 [template]" |> finish;
fun merged name parents = (Said.log := []; begin name parents |> says ("4 " ^ name) [red merging 2, text "RH blue" merging 3]);
val m1 = merged "M1" [a, b] |> finish; val m2 = merged "M2" [b, a] |> finish;
(*a theory further down that merges theories which both have the stop has nothing due and says nothing*)
val _ = (Said.log := []; begin "N" [m1, m2] |> says "4 further down" []);
(*a parent that lacks a dest rule: the merge's text and not that of a dest rule*)
val _ =
  let
    val a = begin "TA" [fix] |> axioms ["both: `MH x & MH y`"] |> x "axiomatization where toB: `RH f ==> f : {n. MH n}`" |> x "declare toB [template_chain]" |> cmd "(saturated 3) rh" |> finish;
    val b = begin "TB" [fix] |> x "lemma inn [template_argument_dest]: `f : {n. P n} ==> P f` by simp" |> finish;
    val _ = Said.log := [];
  in begin "TC" [a, b] |> says "4 a parent that lacks a dest rule" [red merging 3] end;

(*the fact is printed as the block has it, and the block is not named*)
val _ = writeln "\n5   a fact of a block of a concept";
val blk = x "concept_block C begin" #> x "lemma kk: `RS S red` sorry" #> x "template_instantiation (saturated 2) kk" #> x "end";
val _ = T () |> axioms ["s2m [template_chain]: `RS s f ==> MH f`"] |> blk |> silent |> x "declare l2 [template]" |> says "5 the fact as the block has it" [text "RS S red" (with_rule "l2") 2] |> clean "5";

(*the note applies the list on the theory before it binds the instance; the rule has the name of the instance with the optional segment of the
  rule's theory*)
val _ = writeln "\n6   a rule that a list registers";
val _ = T () |> axioms ["t0: `TR blue`", "mk: `TR g ==> MH f ==> L g f`"] |> x "declare mk [template [template]]" |> cmd "(saturated 2) rh" |> silent |> cmd "t0"
  |> says "6 the instance is the rule" [red (with_rule "t0.T.mk") 2] |> clean "6";
val _ = summary ();
