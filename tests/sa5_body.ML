(* sa5: a loop of template rules in a saturated application, cut after one round: the lasting record, the command written again, another fact, the
   two forms of the command, completions, merges, a proof afterwards, the texts where N is used up *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");
val _ = writeln "BODY";
val g_gen = ("G ?x", "G (Suc ?x)");
fun g_loop fact start next = loop_text fact [(start, [("up", next)], g_gen)];
val lib = begin "Lib" [probe]
  |> x "consts G :: `nat => bool` B :: `nat => bool` W :: `nat => bool` W2 :: `nat => bool` A2 :: `nat => bool` B2 :: `nat => bool` WB :: `nat => bool` D :: `nat => bool` ff :: `nat => nat` a :: nat"
  |> axioms ["g0: `G 0`", "b0: `B 0`", "up: `G x ==> G (Suc x)`", "law: `G x ==> W x`", "law2: `G x ==> W2 x`", "bg: `B x ==> G (Suc x)`", "gb: `G 0 ==> B 0`", "sh: `G 0 ==> G (Suc 0)`",
       "a0: `A2 a`", "r1: `A2 x ==> B2 x`", "r2: `B2 x ==> A2 (ff x)`", "lawb: `B2 x ==> WB x`",
       "gd: `G 0 ==> D (Suc (Suc (Suc (Suc (Suc 0)))))`", "d5: `D (Suc (Suc (Suc (Suc (Suc 0)))))`", "dn: `D (Suc x) ==> D x`"]
  |> x "declare [[quick_and_dirty = true]]" |> finish;
fun T () = begin "T" [lib];
fun chain name = x ("declare " ^ name ^ " [template_chain]");
val law = x "declare law [template]"; val up = chain "up"; val up' = x "declare up [template_chain!]"; val bg = chain "bg"; val gd = chain "gd"; val dn = chain "dn";
val sat = cmd "(saturated) g0";
val pf = x "lemma True" #> x "proof -" #> zero;
val loop0 = g_loop "G 0" "G 0" "G (Suc 0)"; val loop1 = g_loop "G (Suc 0)" "G (Suc 0)" "G (Suc (Suc 0))"; val loop_b = g_loop "B 0" "G (Suc 0)" "G (Suc (Suc 0))";
(*the arguments of the theory's record at which a rule is withheld, with the number of these rules*)
fun withheld_at st =
  let val thy = Toplevel.theory_of st; val {step = {arguments, ...}, ...} = Template_Rules.record_of (Context.Theory thy) in
    Termtab.dest arguments |> map_filter (fn (key, {withheld, ...}) =>
      (case length (Template_Record.Part_Rules.keys withheld) of 0 => NONE | n => SOME (oneline (Syntax.string_of_term_global thy key) ^ ": " ^ nat n)))
    |> commas
  end;
val round1 = "G (Suc 0), W (Suc 0), W 0"; val round2 = "G (Suc (Suc 0)), G (Suc 0), W (Suc (Suc 0)), W (Suc 0), W 0";
fun has name props withheld = equal (name ^ ": the propositions") props_of props #> equal (name ^ ": withheld") withheld_at withheld;

val _ = writeln "\n1  the lasting record";
val one = T () |> law |> up |> zero |> sat |> clean "1" |> gives "1 one round, the loop is said" 3 [loop0] |> has "1" round1 "G (Suc 0): 1";
val gc = cmd "(in lg) (saturated) gc";
val _ = T () |> law |> up |> x "locale lg = fixes c :: nat assumes gc: `G c`" |> zero |> gc |> gives "1' in a named locale" 3 [g_loop "G c" "G c" "G (Suc c)"]
  |> gc |> gives "1' again" 0 [] |> x "context lg begin" |> cmd "(saturated) gc" |> gives "1' in the opened locale" 0 [] |> x "end"
  |> x "declare (in lg) law2 [template]" |> gives "1' a law declared later in the locale" 0 [] |> gc |> gives "1' then the command again" 2 [] |> clean "1' in a named locale";
val _ = T () |> law |> up |> zero |> x "context fixes d :: nat assumes gd': `G d` begin" |> cmd "(saturated) gd'" |> gives "1' in a block" 3 [g_loop "G d" "G d" "G (Suc d)"]
  |> cmd "(saturated) gd'" |> gives "1' again in the block" 0 [] |> x "end" |> clean "1' in a block";

val _ = writeln "\n2  the command written again; another fact; the two forms";
val _ = one |> sat |> gives "2a again at the same N" 0 [] |> cmd "(saturated 200000) g0" |> gives "2a at a larger N" 0 [] |> cmd "(saturated 2) g0" |> gives "2a at a smaller N, no error" 0 [] |> clean "2a";
fun two () = T () |> law |> up |> bg |> zero;
val b = cmd "(saturated) b0";
val _ = two () |> sat |> gives "2b g0" 3 [loop0] |> b |> gives "2b then b0" 1 [] |> has "2b g0, then b0: no second round" round1 "G (Suc 0): 1";
val _ = two () |> b |> gives "2b b0" 4 [loop_b] |> sat |> gives "2b then g0" 2 [] |> has "2b b0, then g0: cut one place later" round2 "G (Suc (Suc 0)): 1";
val _ = two () |> cmd "(saturated) g0 b0" |> gives "2b g0 b0 in one command" 4 [loop0];
val _ = two () |> cmd "(saturated) b0 g0" |> gives "2b b0 g0 in one command" 6 [loop_b] |> clean "2b";
val _ = T () |> law |> up |> zero |> cmd "g0" |> gives "2c the default form" 2 [] |> sat |> gives "2c then the saturated one" 1 [loop0] |> has "2c as the saturated form alone" round1 "G (Suc 0): 1";
val _ = T () |> law |> up' |> zero |> cmd "g0" |> gives "2c with `!`, the default form" 4 [] |> sat |> gives "2c with `!`, then the saturated one" 1 [g_loop "G 0" "G (Suc 0)" "G (Suc (Suc 0))"]
  |> has "2c with `!`: one round further" round2 "G (Suc (Suc 0)): 1";
val _ = T () |> law |> up' |> zero |> sat |> gives "2c with `!`, the saturated form" 3 [loop0] |> cmd "g0" |> gives "2c with `!`, then the default one" 0 [] |> clean "2c";

val _ = writeln "\n3  completions";
val _ = one |> x "declare law2 [template]" |> gives "3a a law declared later: at both arguments of the round" 2 [];
val _ = T () |> law |> zero |> sat |> gives "3b the command first" 1 [] |> up |> gives "3b the rule that goes round declared later" 2 [loop0] |> has "3b as the rules first" round1 "G (Suc 0): 1";
(*a round of two rules*)
val decl = fn "c" => cmd "(saturated) a0" | r => chain r;
val lawb = x "declare lawb [template]";
val a_loop = loop_text "A2 a" [("B2 a", [("r2", "A2 (ff a)"), ("r1", "B2 (ff a)")], ("B2 ?x", "B2 (ff ?x)"))];
val a_round = "A2 (ff a), B2 (ff a), B2 a, WB (ff a), WB a";
val _ = perms ["r1", "r2", "c"] |> List.app (fn order =>
  let val name = "3c " ^ space_implode " " order in
    ignore (T () |> lawb |> zero |> fold decl order |> says (name ^ ": the loop is said once") [a_loop] |> has name a_round "B2 (ff a): 1") end);
(*two theories with half of the round each: 3 made at the merge, as one theory has; the loop is said whatever the visibility*)
fun theory name rs = begin name [lib] |> fold (fn "lawb" => lawb | r => decl r) rs |> finish;
val ta = theory "TA" ["lawb", "r1", "c"]; val tb = theory "TB" ["r2"]; val tb' = theory "TB2" ["r2", "c"];
fun merged name parents = (Tpl.reset (); begin "TC" parents |> gives ("3d " ^ name) 3 [a_loop] |> has ("3d " ^ name) a_round "B2 (ff a): 1");
val tc = merged "TA TB" [ta, tb] |> finish; val _ = merged "TB TA" [tb, ta]; val _ = merged "TA TB2, both with the command" [ta, tb'];
val _ = (Tpl.reset (); begin "TD" [tc] |> gives "3d a theory that imports the merge" 0 []);
(*known: two ways to one argument of the round, where the order decides by one round; the place of the command does not matter in 3e, and it does in 3g, where the longer way came first*)
fun orders name rows = rows |> List.app (fn (order, second) =>
  let
    val row = name ^ " " ^ space_implode " " order; val extra = if member (op =) order "gb" then "B 0, " else "";
    val st = T () |> law |> zero |> fold (fn "c" => sat | r => chain r) order;
  in ignore (st |> has row (extra ^ (if second then round2 else round1)) (if second then "G (Suc (Suc 0)): 1" else "G (Suc 0): 1")) end);
val _ = orders "3e" [(["up", "sh", "c"], false), (["up", "c", "sh"], false), (["sh", "up", "c"], true), (["sh", "c", "up"], true)];
val _ = orders "3g" [(["gb", "bg", "up", "c"], false), (["gb", "bg", "c", "up"], true), (["up", "gb", "bg", "c"], false), (["up", "c", "gb", "bg"], false)];
(*the theory is not visible at an interpretation*)
val _ = T () |> law |> x "locale lo = fixes c :: nat" |> x "lemma (in lo) upl [template_chain]: `G x ==> G (Suc x)` sorry" |> zero |> sat |> gives "3f the command" 1 []
  |> x "interpretation i: lo 0 ." |> gives "3f the rule that goes round declared by an interpretation" 2 [loop_text "G 0" [("G 0", [("i.upl", "G (Suc 0)")], g_gen)]] |> clean "3";

val _ = writeln "\n5  in a proof afterwards";
val by_hand = x "note g0 [apply_templates]";
val _ = one |> pf |> by_hand |> gives "5 the fact by hand" 0 [] |> x "note g0 [apply_templates?]" |> gives "5 automatic" 0 []
  |> x "note g0.up [apply_templates]" |> gives "5 the argument of the cut handed over itself: the next round" 2 [loop1];
val _ = one |> cmd "(saturated) g0.up" |> gives "5' the same by the command" 2 [loop1];
val _ = one |> pf |> x "note law2 [template]" |> by_hand |> gives "5'' a law declared in the proof: at both arguments of the round" 2 [];
val _ = two () |> sat |> pf |> x "note b0 [apply_templates]" |> gives "5'' b0 after the theory's command at g0" 1 [];
val _ = two () |> pf |> x "note b0 [apply_templates]" |> gives "5'' b0 without the theory's command" 4 [loop_b];
val _ = T () |> law |> sat |> pf |> x "note up [template_chain]" |> by_hand |> gives "5'' the rule that goes round declared in the proof" 2 [loop0] |> clean "5";

(*the texts, word for word, where N is used up; the chain of `dn` ends by itself and is longer than N*)
val _ = writeln "\n6  the texts";
fun failed_to_saturate fact n = "Failed to saturate the template application to the following fact   \"" ^ fact ^ "\" because it exceeds the limit " ^ nat n ^
  "; nothing is instantiated. Use (saturated N) to raise the limit";
fun cut fact cause n = "Failed to complete the saturated template application to the following fact   \"" ^ fact ^ "\" " ^ cause ^ ", because it exceeds the limit " ^ nat n ^
  "; the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit";
val d5 = "D (Suc (Suc (Suc (Suc (Suc 0)))))";
val _ = T () |> dn |> zero |> no "6a the error" (failed_to_saturate d5 3) "template_instantiation (saturated 3) d5" |> says "6a nothing else is said" [] |> equal "6a nothing is kept" props_of ""
  |> cmd "(saturated) d5" |> gives "6a with room" 5 [];
val _ = T () |> cmd "(saturated 3) d5" |> zero |> dn |> says "6b a completion that N cuts" [cut d5 "with template rule \"dn\"" 3];
val _ = T () |> law |> up |> dn |> gd |> zero |> no "6c a round that is cut, and N used up: the error" (failed_to_saturate "G 0" 5) "template_instantiation (saturated 5) g0" |> says "6c the loop is not said" []
  |> equal "6c nothing is kept" props_of "";
fun at n = T () |> law |> dn |> gd |> zero |> cmd ("(saturated " ^ nat n ^ ") g0") |> made ("6d the command at N = " ^ nat n) 7 |> up;
val _ = at 7 |> gives "6d N is used up before the round is reached" 1 [cut "G 0" "with template rule \"up\"" 7];
val _ = at 9 |> gives "6d' the round is reached" 2 [loop0];
val ta6 = begin "TA6" [lib] |> law |> cmd "(saturated 6) g0" |> finish; val tb6 = begin "TB6" [lib] |> up |> gd |> dn |> finish;
val _ = (Tpl.reset (); begin "TC6" [ta6, tb6] |> gives "6e a merge whose completion cuts a round and is cut by N" 5 [cut "G 0" "when merging the imported theories" 6, loop0] |> clean "6");
val _ = summary ();
