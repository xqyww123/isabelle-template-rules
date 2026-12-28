(* k1: a rule with its attribute list.  b1: which spellings of a list are one list, and what a merge has of two lists.  C1 to C5, NL: a further list
   reaches a fact recorded before; del, then another list or the same; two theories with a list each. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";

val probe = Theory.end_theory (Context.the_global_context ());
val nat = string_of_int;
fun rules_of st = Tpl.rules_of (Context.Theory (Toplevel.theory_of st))
  |> map (fn r => "[" ^ commas (map (fn s => space_implode " " (#1 (Token.name_of_src s) :: map Token.content_of (Token.args_of_src s))) (#list r)) ^ "]" ^
       (case #chain r of NONE => "" | SOME {bang, qualifier} => (if bang then "!" else " chain") ^ (if qualifier = "" then "" else " " ^ qualifier)));
fun show_rules st = space_implode " " (rules_of st);

(** b1: which lists are one list **)
val st0 = state_of probe |> (fn st => begin "T" [probe])
  |> exec "consts A :: \"nat \<Rightarrow> bool\" B :: \"nat \<Rightarrow> bool\""
  |> exec "axiomatization where foo0: \"A x \<Longrightarrow> B x\" and g: \"A y \<Longrightarrow> B y\"";
(*[simp], [ simp ], [Pure.simp] and the same text written again elsewhere are one list, and [simp] and [simp add] are two*)
val st1 = st0 |> label "\nb1  one declaration, then the same list written again" |> exec "lemma foo [template [simp]]: \"A x \<Longrightarrow> B (x::nat)\" by (rule foo0)"
  |> equal "b1 one declaration, all its applications" show_rules "[Pure.simp]"
  |> exec "declare foo [template [simp]]" |> equal "b1 written again" show_rules "[Pure.simp]"
  |> exec "declare foo [template [ simp ]]" |> equal "b1 [ simp ]" show_rules "[Pure.simp]"
  |> exec "declare foo [template [Pure.simp]]" |> equal "b1 [Pure.simp]" show_rules "[Pure.simp]";
(*the same theorem with another list is a further rule; all are applied, in the order of their declarations*)
val _ = st1 |> label "\nb1  six other lists"
  |> exec "declare foo [template [intro]]" |> exec "declare foo [template [simp, intro]]" |> exec "declare foo [template [intro, simp]]"
  |> exec "declare foo [template [simp add]]" |> exec "declare foo [template]" |> exec "declare foo [template [simplified, simp]]"
  |> clean "b1 six other lists"
  |> equal "b1 six other lists are further rules, in order" show_rules "[Pure.simp] [HOL.intro] [Pure.simp, HOL.intro] [HOL.intro, Pure.simp] [Pure.simp add] [] [Pure.simplified, Pure.simp]"
  |> exec "declare foo [template []]" |> equal "b1 template [] is template" (nat o length o rules_of) "7"
  (*a chain rule, with ! and without, is a rule of its own*)
  |> exec "declare foo [template_chain]" |> exec "declare foo [template_chain!]" |> equal "b1 template, template_chain, template_chain! are three" (nat o length o rules_of) "9";
(*registered again, a rule keeps its place, and its qualifier is replaced*)
val _ = st0 |> label "\nb1  the qualifier of an equal key" |> exec "declare g [template_chain q1]" |> exec "declare g [template_chain q2]"
  |> equal "b1 the qualifier is replaced" show_rules "[] chain q2";
(*where each theory has the rule with another list, the merged theory has both, in either order of the imports; of two entries for the same rule and list that of the first
  import stays*)
val _ = writeln "\nb1  a merge: TA has [simp], TB has [intro], TC has [simp] written again";
val b0 = begin "Bs" [probe] |> exec "consts A :: \"nat \<Rightarrow> bool\" B :: \"nat \<Rightarrow> bool\" C :: \"nat \<Rightarrow> bool\"" |> exec "axiomatization where g: \"A y \<Longrightarrow> B y\" and u: \"A y \<Longrightarrow> C y\"" |> finish;
fun child n t = begin n [b0] |> exec t |> finish;
val a = child "TA" "declare g [template [simp]]"; val b = child "TB" "declare g [template [intro]]"; val c = child "TC" "declare g [template [simp]]";
fun sorted st = space_implode " " (sort_strings (rules_of st));
val _ = begin "M1" [a, b, c] |> equal "b1 merge TA TB TC" sorted "[HOL.intro] [Pure.simp]";
val _ = begin "M2" [c, b, a] |> equal "b1 merge TC TB TA" sorted "[HOL.intro] [Pure.simp]";
val _ = begin "M3" [b, a] |> equal "b1 merge TB TA" sorted "[HOL.intro] [Pure.simp]";
val q1 = child "Q1" "declare g [template_chain q1]"; val q2 = child "Q2" "declare g [template_chain q2]";
val _ = begin "M4" [q1, q2] |> equal "b1 merge, the qualifier of the first import" show_rules "[] chain q1";
val _ = begin "M5" [q2, q1] |> equal "b1 merge, the qualifier of the first import (other order)" show_rules "[] chain q2";

(** lists and recorded facts **)
val t0 = begin "S" [probe]
  |> exec "consts sub :: \"nat \<Rightarrow> bool\" car :: \"nat \<Rightarrow> nat set\" pr :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" H0 :: nat H1 :: nat"
  |> exec "axiomatization where closed: \"sub H \<Longrightarrow> x \<in> car H \<Longrightarrow> y \<in> car H \<Longrightarrow> pr x y \<in> car H\" and h0: \"sub H0\" and h1: \"sub H1\""
  |> finish;
fun add l = exec ("declare closed [template [" ^ l ^ "]]");
val del = exec "declare closed [template del]";
val cmd = fn s => exec ("template_instantiation " ^ s);
(*what the lists did at H: simp, intro*)
fun has H st =
  let
    val ctxt = Toplevel.context_of st;
    val prems = map (Syntax.read_prop ctxt) ["a \<in> car " ^ H, "b \<in> car " ^ H];
    val goal = Syntax.read_prop ctxt ("pr a b \<in> car " ^ H);
    fun proved tac = can (fn () => Goal.prove ctxt ["a", "b"] prems goal tac) ();
    val simp = proved (fn {context, prems} => HEADGOAL (asm_simp_tac (Simplifier.add_simps prems context)));
    val intro = proved (fn {context, prems} => HEADGOAL (Classical.rule_tac context [] [] THEN_ALL_NEW resolve_tac context prems));
  in H ^ ": " ^ commas (map #1 (filter #2 [("intro", intro), ("simp", simp)])) end;
fun hs st = has "H0" st ^ " | " ^ has "H1" st;
fun insts st = space_implode " " (map #1 (facts_with "h0." st @ facts_with "h1." st));
fun made n name st = (verdict (name ^ ": " ^ nat (! Tpl.made) ^ " made") (! Tpl.made = n); Tpl.reset (); st);
(*no recorded fact has met a further list: the completion makes the instance again, counts it and applies the list; nothing is bound where the name
  already holds this very theorem*)
val _ = Tpl.reset ();
val _ = begin "C1" [t0] |> label "\nC1  h0 instantiated, then a further list, then h1"
  |> add "intro" |> cmd "h0" |> equal "C1 after h0" hs "H0: intro | H1: " |> made 1 "C1 h0"
  |> add "simp" |> equal "C1 the further list reaches h0" hs "H0: intro, simp | H1: " |> made 1 "C1 the completion"
  |> cmd "h1" |> equal "C1 after h1" hs "H0: intro, simp | H1: intro, simp" |> made 2 "C1 h1"
  |> equal "C1 names (one name for the two lists)" insts "C1.h0.S.closed C1.h1.S.closed";
val _ = begin "C1r" [t0] |> label "\nC1r the rules first" |> add "intro" |> add "simp" |> cmd "h0" |> cmd "h1"
  |> equal "C1r the same" hs "H0: intro, simp | H1: intro, simp" |> equal "C1r names" insts "C1r.h0.S.closed C1r.h1.S.closed" |> made 4 "C1r";
(*del takes back nothing that was made: the same list registered again makes nothing again, another list reaches the recorded facts*)
val _ = begin "C2" [t0] |> label "\nC2  del, then another list" |> add "intro" |> cmd "h0" |> made 1 "C2 h0" |> del |> equal "C2 after del" show_rules ""
  |> add "simp" |> equal "C2 the other list reaches h0" hs "H0: intro, simp | H1: " |> made 1 "C2 the completion";
val _ = begin "C3" [t0] |> label "\nC3  two lists, del, one of them again" |> add "intro" |> add "simp" |> cmd "h0" |> made 2 "C3 h0" |> del |> add "intro"
  |> equal "C3 nothing taken back" hs "H0: intro, simp | H1: " |> made 0 "C3 the same key after del" |> cmd "h0" |> made 0 "C3 h0 again"
  |> cmd "h1" |> equal "C3 h1 gets what is left" hs "H0: intro, simp | H1: intro" |> made 1 "C3 h1";
(*to replace a list: declare foo [template del, template [simp]]*)
val _ = begin "C5" [t0] |> label "\nC5  del and a list in one declaration" |> add "intro" |> exec "declare closed [template del, template [simp]]" |> clean "C5" |> equal "C5" show_rules "[Pure.simp]";
(*the completion at the beginning of the merge gives each parent's recorded facts the list that they lack, in either order of the imports*)
val _ = writeln "\nC4  two theories with a list each, merged in both orders; h0 recorded before";
val tb0 = begin "T_Base" [t0] |> cmd "h0" |> finish;
val ta = begin "TA" [tb0] |> add "simp" |> finish; val tb = begin "TB" [tb0] |> add "intro" |> cmd "h1" |> finish;
val _ = Tpl.reset ();
(*h0 has met both, h1 (recorded in TB) lacks [simp].  No name is bound for it, since TB.h1.S.closed holds this very theorem*)
val _ = begin "TC" [ta, tb] |> equal "C4 TA TB" hs "H0: intro, simp | H1: intro, simp" |> made 1 "C4 TA TB at the beginning" |> clean "C4 TA TB" |> equal "C4 TA TB names" insts "TA.h0.S.closed TB.h0.S.closed TB.h1.S.closed" |> fulls ".S.closed";
val _ = begin "TD" [tb, ta] |> equal "C4 TB TA" hs "H0: intro, simp | H1: intro, simp" |> made 1 "C4 TB TA at the beginning" |> clean "C4 TB TA" |> equal "C4 TB TA names" insts "TA.h0.S.closed TB.h0.S.closed TB.h1.S.closed" |> fulls ".S.closed";
(*a rule deleted in one parent is back if the other has it*)
val tr = begin "TR" [t0] |> add "simp" |> finish; val td = begin "TDl" [tr] |> del |> finish; val te = begin "TE" [tr] |> finish;
val _ = begin "TF" [td, te] |> equal "C4 a rule deleted in one parent" show_rules "[Pure.simp]";

(*the instance is made again there and the list applied; no name is bound*)
val _ = writeln "\nNL  a list added in a later theory";
val n1 = begin "N1" [t0] |> add "intro" |> cmd "h0" |> finish;
val _ = Tpl.reset ();
val _ = begin "N2" [n1] |> add "simp" |> clean "NL" |> made 1 "NL" |> equal "NL names" insts "N1.h0.S.closed" |> equal "NL the list acts" hs "H0: intro, simp | H1: " |> fulls "h0.";

val _ = writeln ("\nload " ^ load ());
val _ = summary ();
