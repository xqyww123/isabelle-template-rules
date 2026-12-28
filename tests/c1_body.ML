(* c1: the warning of a saturated completion that is cut: once for each fact at each declaration or merge whose completion is cut there; a theory
   further down that merges theories which both have the stop makes nothing and says nothing. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val fix = begin "Fix" [probe] |> x "consts RH :: `nat => bool` MH :: `nat => bool` L :: `nat => nat => bool` red :: nat"
  |> x "axiomatization where rh: `RH red` and r2m [template_chain]: `RH f ==> MH f` and lm [template]: `MH f ==> L 1 f` and l2: `MH f ==> L 2 f` and l3: `MH f ==> L 3 f` and l4: `MH f ==> L 4 f` and top: `RH f ==> L 9 f`" |> finish;
val cut = ["because it exceeds the limit 2; the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit"];
(*the warning comes at each declaration whose completion is cut*)
val a = begin "A" [fix] |> label "\n1  (saturated 2) rh, then late laws" |> zero |> cmd "(saturated 2) rh" |> said "1 the command: nothing said" [] |> made "1 the command" 2
  |> x "declare l2 [template]" |> said "1 the first late law: the warning" cut |> made "1 the first late law" 0
  |> x "declare l3 [template]" |> said "1 the second late law: the warning again" cut |> made "1 the second late law" 0
  (*a later rule always reaches the fact itself and nothing below it.  The steps that an earlier cut left may not begin either, and the warning comes
    for them too*)
  |> x "declare top [template]" |> said "1 a late law at the fact itself: the warning too (its completion walks the fact and is refused the steps left before)" cut |> made "1 a late law at the fact itself: its instance made" 1
  |> finish;
val b = begin "B" [fix] |> label "\n   the other parent" |> zero |> cmd "(saturated 2) rh" |> zero |> x "declare l4 [template]" |> said "1 the other parent's late law: the warning" cut |> made "1 the other parent's late law" 0 |> finish;
(*at the beginning of a theory: once for each fact*)
val _ = Tpl.reset ();
val m = begin "M" [a, b] |> label "\n2  the merge of the two" |> said "2 the merge: the warning" cut |> made "2 the merge" 0;
val m1 = finish m;
val _ = Tpl.reset ();
val m2 = begin "M2" [b, a] |> label "   another theory that merges the same two" |> said "2 a second merging theory: the warning" cut |> zero |> finish;
(*a theory further down that merges theories which both have the stop makes nothing*)
val _ = Tpl.reset ();
val n = begin "N" [m1, m2] |> label "   a theory further down that merges theories which both have the stop" |> said "2 further down: nothing said" [] |> made "2 further down: nothing made" 0;
(*the command written again: with the same limit the error, with a larger one it goes on*)
val _ = n |> label "\n3  the command again" |> no "3 the same limit: the error" "Failed to saturate" "template_instantiation (saturated 2) rh" |> zero
  |> cmd "(saturated 100) rh" |> said "3 a larger limit: nothing said" [] |> made "3 a larger limit" 3
  |> x "axiomatization where l5: `MH f ==> L 5 f`" |> x "declare l5 [template]" |> said "3 a later law: completed, nothing said" [] |> made "3 a later law" 1;
(*the limit of the cut is kept with the fact: a walk in a proof under a limit not above it says no stop*)
val _ = a |> (fn thy => begin "P" [thy]) |> label "\n4  after the cut, a walk in a proof under a lower and under a higher limit" |> x "notepad begin" |> zero
  |> x "note rh [apply_templates (limit 1)]" |> said "4 under the limit 1: no stop said" [] |> made "4 under the limit 1" 0
  |> x "note rh [apply_templates]" |> said "4 under forward_app_limit: nothing said" [] |> made "4 under forward_app_limit: the two laws" 2;
(*a late chain rule at a fact that stands at its limit: its instance is made at the fact itself, what it hands on is not opened: cut, and the warning*)
val fix5 = begin "Fix5" [probe] |> x "consts KH :: `nat => bool` MK :: `nat => bool` L :: `nat => nat => bool` red :: nat"
  |> x "axiomatization where kh: `KH red` and t1 [template]: `KH f ==> L 6 f` and t2 [template]: `KH f ==> L 7 f` and k2m: `KH f ==> MK f` and lk [template]: `MK f ==> L 8 f`" |> finish;
val _ = begin "T5" [fix5] |> label "\n5  a late chain rule at a fact that stands at its limit" |> zero |> cmd "(saturated 2) kh" |> said "5 the command: nothing said" [] |> made "5 the command" 2
  |> x "declare k2m [template_chain]" |> said "5 the late chain rule: the warning" cut |> made "5 its instance at the fact itself" 1
  |> equal "5 the law behind it is not made" props_of "L 6 red, L 7 red, MK red";
val _ = summary ();
