(* rx2: what a theory gets after `end` of a block with a block-only interpretation, by the form of the command in the block and by where its walk settles
   a rule.  The locale's command stands at the same fact. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rx_pre.ML");
val _ = writeln "BODY";

(*the rule of the block is declared there, so its instance has no name; nothing is on the theory after the locale's command*)
fun start name in_locale made_there =
  begin name [base] |> zero |> x "locale L = fixes c :: nat" |> x "context L begin" |> cmd in_locale |> x "end" |> made (name ^ " in the locale") made_there |> state (name ^ " after the locale") nothing;
fun block name rule in_block n =
  x "context begin" #> x "interpretation i: L 0 sorry" #> (if rule = "" then I else x ("declare " ^ rule ^ " [template]")) #> zero #> cmd in_block #> made (name ^ " the command in the block") n
  #> expect (name ^ " in the block") [("i.f.ca", "B a"), ("f.ca", undef), ("f." ^ (if rule = "" then "r1" else rule), undef)] #> x "end";
(*r2 fits `B a` alone: what the walk saw is written, so where it went as far as `B a` the fact is handed over again*)
fun late name n e = zero #> x "declare r2 [template]" #> made (name ^ " a later rule that fits B a alone") n #> state (name ^ " after the later rule") e;
fun again name in_block n e rows = zero #> cmd in_block #> made (name ^ " the command again on the theory") n #> state (name ^ " at the end") e #> instances (name ^ " at the end") rows #> clean name;
fun scenario name in_locale made_there rule in_block n e rows =
  start name in_locale made_there |> block name rule in_block n |> state (name ^ " after end") e |> instances (name ^ " after end") [] |> rows;
(*the walk of the default form did not see `B a`; that of the saturated form did*)
fun by_command name in_block e n' e' rows = late name 0 e #> again name in_block n' e' rows;
fun by_rule name in_block e' rows = late name 3 e' #> again name in_block 0 e' rows;

(*what the walk saw; of the rules, the hand-ons and the widths what it changed.  The first layer sees `A a` alone*)
fun at_f form width : state = {tops = "A a", arguments = "A a (1 met)", nodes = "A a (0 handed on)", reached = "A a: A a", widths = "A a " ^ nat width ^ " by hand" ^ form, names = "A a as f"};
(*the saturated form sees all three; n: the rules met at `A a`*)
fun saw n form width : state = {tops = "A a", arguments = "A a (" ^ nat n ^ " met), B a (0 met)", nodes = "A a (0 handed on), B a (0 handed on)", reached = "A a: A a; B a: A a; C a: A a",
  widths = "A a " ^ nat width ^ " by hand" ^ form ^ ", B a 0", names = "A a as f"};
(*the saturated form at the end: ca at `A a`, cb and r2 at `B a`; nothing fits `C a`*)
fun whole form width : state = {tops = "A a", arguments = "A a (2 met), B a (2 met)", nodes = "A a (1 handed on), B a (1 handed on)", reached = "A a: A a; B a: A a; C a: A a",
  widths = "A a " ^ nat width ^ " by hand" ^ form ^ ", B a 2", names = "A a as f"};
fun rows name = map (fn s => name ^ ".f.Base." ^ s) ["ca: B a", "cb: C a", "r2: R2 a"];

val _ = writeln "\nS1  (saturated 9) in the locale, the default form in the block, r1 new";
val default_end : state = {tops = "A a", arguments = "A a (2 met)", nodes = "A a (1 handed on)", reached = "A a: A a", widths = "A a 4 by hand", names = "A a as f"};
val _ = scenario "S1" "(saturated 9) f" 2 "r1" "f" 1 (at_f "" 3) (by_command "S1" "f" (at_f "" 3) 1 default_end ["S1.f.Base.ca: B a"]);
(*`(saturated 9) f` in a locale, a block-only `interpretation` and `(saturated 9) f` again in the block, with a rule new there, leave `f` on the theory as saturated with 9; with `(saturated 10)` in the block, with 10*)
val _ = writeln "\nS2  (saturated 9) in both, r1 new";
val _ = scenario "S2" "(saturated 9) f" 2 "r1" "(saturated 9) f" 1 (saw 1 " saturated 9" 3) (by_rule "S2" "(saturated 9) f" (whole " saturated 9" 6) (rows "S2"));
val _ = writeln "\nS3  (saturated 9) in the locale, (saturated 10) in the block, r1 new";
val _ = scenario "S3" "(saturated 9) f" 2 "r1" "(saturated 10) f" 1 (saw 1 " saturated 10" 3) (by_rule "S3" "(saturated 10) f" (whole " saturated 10" 6) (rows "S3"));

(*where the rule of the block fits an argument below the fact, by the saturated form, the arguments on the way are there without a rule met*)
fun below n : state = {tops = "A a", arguments = "A a (0 met), B a (0 met), C a (1 met)", nodes = "A a (0 handed on), B a (0 handed on), C a (0 handed on)", reached = "A a: A a; B a: A a; C a: A a", widths = "A a 3 by hand saturated " ^ nat n ^ ", B a 2, C a 1",
  names = "A a as f"};
fun whole_below n : state = {tops = "A a", arguments = "A a (1 met), B a (2 met), C a (1 met)", nodes = "A a (1 handed on), B a (1 handed on), C a (0 handed on)", reached = "A a: A a; B a: A a; C a: A a",
  widths = "A a 6 by hand saturated " ^ nat n ^ ", B a 4, C a 1", names = "A a as f"};
val _ = writeln "\nS4  (saturated 9) in both, r3 new, which fits C a alone";
val _ = scenario "S4" "(saturated 9) f" 2 "r3" "(saturated 9) f" 1 (below 9) (by_rule "S4" "(saturated 9) f" (whole_below 9) (rows "S4"));
val _ = writeln "\nS5  (saturated 9) in the locale, (saturated 10) in the block, r3 new";
val _ = scenario "S5" "(saturated 9) f" 2 "r3" "(saturated 10) f" 1 (below 10) (by_rule "S5" "(saturated 10) f" (whole_below 10) (rows "S5"));

val _ = writeln "\nS6  the default form in both, r1 new";
val _ = scenario "S6" "f" 1 "r1" "f" 1 (at_f "" 2) (by_command "S6" "f" (at_f "" 2) 1 {tops = "A a", arguments = "A a (2 met)", nodes = "A a (1 handed on)", reached = "A a: A a", widths = "A a 3 by hand", names = "A a as f"} ["S6.f.Base.ca: B a"]);

(*with no new rule the theory has `f` as handed over, saturated with the N of the block's command, and nothing met; the instances of the locale are not in the width*)
val _ = writeln "\nS7  (saturated 9) in the locale, (saturated 10) in the block, no new rule";
val _ = scenario "S7" "(saturated 9) f" 2 "" "(saturated 10) f" 0 (saw 0 " saturated 10" 0) (by_rule "S7" "(saturated 10) f" {tops = "A a", arguments = "A a (1 met), B a (2 met)", nodes = "A a (1 handed on), B a (1 handed on)", reached = "A a: A a; B a: A a; C a: A a",
  widths = "A a 3 by hand saturated 10, B a 2", names = "A a as f"} (rows "S7"));
(*the walk in the block changes nothing, so nothing is written: a later rule makes nothing, and the command on the theory makes all*)
val _ = writeln "\nS8  (saturated 9) in both, no new rule";
val _ = scenario "S8" "(saturated 9) f" 2 "" "(saturated 9) f" 0 nothing (by_command "S8" "(saturated 9) f" nothing 3 {tops = "A a", arguments = "A a (1 met), B a (2 met)", nodes = "A a (1 handed on), B a (1 handed on)", reached = "A a: A a; B a: A a; C a: A a",
  widths = "A a 3 by hand saturated 9, B a 2", names = "A a as f"} (rows "S8"));

(*on a theory alone the default form and then `(saturated 5)`, at which nothing new is made, leave `f` saturated with 5*)
val _ = writeln "\nS9  on a theory alone: the default form, then (saturated 5), one law at A a and no chain rule";
val _ = begin "S9" [base] |> zero |> x "declare ca [template del] cb [template del]" |> x "declare r1 [template]" |> zero
  |> cmd "f" |> made "S9 the default form" 1 |> state "S9 after the default form" (at_f "" 1) |> cmd "(saturated 5) f" |> made "S9 the saturated form" 0 |> state "S9 after the saturated form" (at_f " saturated 5" 1)
  |> instances "S9" ["S9.f.Base.r1: R1 a"] |> clean "S9";

(*the instance is named under the fact, and the theory gets the fact with what this walk settled alone*)
val _ = writeln "\nS10  as S4, r3 declared on the theory before the block, so that it has its name";
val _ = start "S10" "(saturated 9) f" 2 |> x "declare r3 [template]" |> made "S10 r3 on the theory, which has nothing of f" 0
  |> x "context begin" |> x "interpretation i: L 0 sorry" |> zero |> cmd "(saturated 9) f" |> made "S10 the command in the block" 1 |> expect "S10 in the block" [("f.r3", "R3 a"), ("i.f.ca", "B a"), ("f.ca", undef)] |> x "end"
  |> state "S10 after end" (below 9) |> instances "S10 after end" ["S10.f.Base.r3: R3 a"] |> expect "S10 after end" [("f.r3", "R3 a"), ("f.ca", undef)]
  |> late "S10" 3 (whole_below 9) |> again "S10" "(saturated 9) f" 0 (whole_below 9) (rows "S10" @ ["S10.f.Base.r3: R3 a"]) |> expect "S10 at the end" [("f.r3", "R3 a"), ("f.ca", "B a"), ("f.r2", "R2 a")];
val _ = summary ();
