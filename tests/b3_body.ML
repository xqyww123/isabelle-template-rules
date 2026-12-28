(* b3: what the command in an unnamed block writes into the theory: what its own walk settled, and nothing else.  Of a fact handed over again
   whose walk changed nothing, nothing is written. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` U :: `nat => bool` D :: `nat => bool` c :: nat d :: nat e :: nat"
  |> x "axiomatization where k: `P c` and k2: `P d` and k3: `P e` and ra: `P x ==> Q x` and rb: `Q x ==> U x` and rd: `P x ==> D x`"
  |> x "locale L = fixes n :: nat assumes h: `P n`"
  |> finish;
fun T () = begin "T" [base] |> x "declare ra [template_chain! [simp]] rb [template [simp]]" |> zero;
fun width name th n st =
  let val thy = Toplevel.theory_of st; val w = Walk_Log.width (Context.Theory thy) (Walk.key_of (Global_Theory.get_thm thy th)) in
    writeln ("      the width of " ^ th ^ " on the theory: " ^ nat w ^ (if w = n then "" else "      <<< expected: " ^ nat n)); verdict name (w = n); st end;
fun handed name b st =
  let val thy = Toplevel.theory_of st; val is = member (op aconv) (Tpl.tops (Context.Theory thy)) (Walk.key_of (Global_Theory.get_thm thy "k2")) in
    writeln ("      the theory has k2 as a fact handed over: " ^ Bool.toString is); verdict name (is = b); st end;

(*S: the walk of the command in the block changes nothing, as the block-only interpretation has brought all of it: the theory does not have the fact as handed over, and a rule
  declared later makes nothing at it until the command is written again*)
val _ = T () |> label "\nS  a walk that changes nothing, then a rule declared on the theory, then the command" |> cmd "(in L) k2" |> x "context begin" |> x "interpretation i: L e by standard (rule k3)"
  |> zero |> cmd "k2" |> made "S the command in the block" 0 |> x "end" |> handed "S the theory does not have k2 as handed over" false
  |> zero |> x "declare rd [template]" |> made "S a rule declared later: nothing at k2" 0 |> expect "S no instance on the theory" [("k2.rd", undef), ("k2.ra", undef)]
  |> cmd "k2" |> made "S the command on the theory" 3 |> clean "S" |> expect "S the instances" [("k2.ra", "Q d"), ("k2.rb", "U d"), ("k2.rd", "D d")];
(*S': the walk changes something: the fact is written with what its walk saw; the rest of its first layer comes with the next hand-over, by a completion at it or by the command*)
val _ = T () |> label "\nS' a walk that changes something, then a rule declared on the theory" |> cmd "(in L) k2" |> x "declare rd [template]" |> x "context begin" |> x "interpretation i: L e by standard (rule k3)"
  |> zero |> cmd "k2" |> made "S' the command in the block" 1 |> x "end" |> handed "S' the theory has k2 as handed over" true
  |> expect "S' on the theory after end" [("k2.rd", "D d"), ("k2.ra", undef), ("k2.rb", undef)]
  |> width "W the width of k2 on the theory: as the walk left it (2 counted in the locale and 1 by this walk)" "k2" 3
  |> x "axiomatization where re: `P x ==> x = x`" |> zero |> x "declare re [template]" |> made "S' a rule declared later: the fact handed over again, its first layer whole" 3
  |> expect "S' after the completion" [("k2.ra", "Q d"), ("k2.rb", "U d"), ("k2.re", "d = d")];
(*W: the widths: the command after the hand-over in a header; one record takes the larger*)
val _ = T () |> label "\nW  the widths: context notes k [apply_templates] = k begin, the command at k, end" |> x "context notes k [apply_templates] = k begin" |> cmd "k" |> x "end"
  |> width "W the width of k on the theory" "k" 2 |> zero |> cmd "k" |> made "W the command again" 0 |> width "W the width after the command again" "k" 2;
val _ = summary ();
