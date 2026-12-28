(* af3_patched: the limit of a walk that begins in the header of a block: forward_app_limit_at_context, whoever hands the
   fact over, unless "(limit N)" is recorded with it; the limit forward_app_limit elsewhere.  A chain of 120 rules, each
   with one instance. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val n = 120;
fun R i = if i = 0 then "P" else "R" ^ nat i;
val base = begin "Base" [probe]
  |> quiet ("consts P :: `nat => bool` X :: `nat => bool` Y :: `nat => bool` Z :: `nat => bool` c :: nat " ^ implode_space (map (fn i => R i ^ " :: `nat => bool`") (1 upto n)))
  |> quiet ("axiomatization where k: `P c` and rx: `P x ==> X x` and xy: `X x ==> Y x` and rz: `P x ==> Z x` and zy: `Z x ==> Y x` and " ^ space_implode " and " (map (fn i => "r" ^ nat i ^ ": `" ^ R (i - 1) ^ " x ==> " ^ R i ^ " x`") (1 upto n)))
  |> quiet ("declare " ^ implode_space (map (fn i => "r" ^ nat i ^ " [template_chain]") (1 upto n))) |> x "locale L = fixes l :: nat assumes hl: `P l`" |> finish;
val a = "auto_apply_templates"; val ac = "auto_apply_templates_at_context";
fun flags fs = if null fs then I else x ("declare " ^ implode_space (map (fn f => "[[" ^ f ^ "]]") fs));
fun T fs = begin "T" [base] |> flags fs |> zero;
fun stop l = "because it exceeds the limit " ^ nat l;
(*what is said, then what is made, since the last such call*)
fun run name l n st = st |> said (name ^ ": what is said") (case l of NONE => [] | SOME l => [stop l]) |> made name n;
fun header att = x ("context fixes n :: nat assumes h" ^ att ^ ": `P n` begin");
val goal = x "lemma assumes g: `P m` shows True";

val _ = T [] |> label "\nL1  by hand, no flag: the high limit in the header, the ordinary one at a goal and in a proof"
  |> header " [apply_templates]" |> run "L1 the header" NONE 120 |> x "end" |> header " [apply_templates?]" |> run "L1 the automatic form" NONE 120 |> x "end"
  |> x "context notes K' [apply_templates] = k begin" |> run "L1 a fact of notes" NONE 120 |> x "end"
  |> x "lemma assumes g [apply_templates]: `P m` shows True" |> run "L1 a goal" (SOME 100) 100 |> x "proof -" |> x "note k [apply_templates]" |> run "L1 a proof" (SOME 100) 100 |> x "show True by simp" |> x "qed" |> clean "L1";
val _ = [[a], [ac], [a, ac]] |> List.app (fn fs => T fs |> label ("\nL2  " ^ commas fs) |> header "" |> run (commas fs ^ ": the header") NONE 120
  |> goal |> run (commas fs ^ ": a goal in the block") (if member (op =) fs a then SOME 100 else NONE) (if member (op =) fs a then 100 else 0) |> x "by simp"
  |> x "end" |> x "context L begin" |> zero |> header "" |> run (commas fs ^ ": a block in a locale") NONE 120 |> x "context fixes m :: nat assumes g: `P m` begin"
  |> run (commas fs ^ ": a nested block") NONE 120 |> x "end" |> x "end" |> x "end" |> clean (commas fs) |> K ());
val _ = T [ac] |> label "\nL3  the option set lower: it cuts, and the stop is said" |> x "declare [[forward_app_limit_at_context = 30]]" |> header "" |> run "L3" (SOME 30) 30 |> x "end"
  |> x "context notes [[forward_app_limit_at_context = 40]] fixes n :: nat assumes h: `P n` begin" |> run "L3 by the header itself" (SOME 40) 40 |> x "end" |> clean "L3";

(*(limit N) on an assumption: the walk of the attribute has N, and so has the later automatic hand-over*)
val _ = [[], [a], [ac], [a, ac]] |> List.app (fn fs => let val s = "L4 " ^ (if null fs then "no flag" else commas fs) in
  T fs |> label ("\n" ^ s) |> header " [apply_templates (limit 50)]" |> run (s ^ ": the header") (SOME 50) 50
  |> x "lemma True" |> x "proof -" |> x "have True using h by simp" |> run (s ^ ": using h in a proof of the block") NONE 0 |> x "show True by simp" |> x "qed" |> x "end"
  |> x "lemma assumes g: `P n` shows True" |> run (s ^ ": the same proposition assumed after end") (if member (op =) fs a then SOME 100 else NONE) (if member (op =) fs a then 100 else 0) |> x "by simp"
  |> clean s |> K () end);
val _ = T [ac] |> label "\nL5  (limit N) above the option; (limit N) in the automatic form" |> x "declare [[forward_app_limit_at_context = 20]]" |> header " [apply_templates (limit 60)]" |> run "L5 above" (SOME 60) 60 |> x "end"
  |> header " [apply_templates? (limit 10)]" |> run "L5 the automatic form" (SOME 10) 10 |> x "end" |> clean "L5";
(*N that does not cut, rules declared in the header, then the hand-over of the flag at a fact that is the assumption: N holds*)
val _ = T [a] |> label "\nL6  N holds at a later hand-over in the header" |> x "declare [[forward_app_limit_at_context = 80]]"
  |> x "context fixes n :: nat assumes h [apply_templates (limit 5)]: `P n` notes h' = h begin" |> run "L6" (SOME 5) 5 |> x "end"
  |> x "context fixes n :: nat assumes h [apply_templates (limit 5)]: `P n` notes h' [apply_templates] = h begin" |> x "end" |> clean "L6"
  |> (fn st => (verdict "L6 by hand without a limit: the option again" (! Tpl.made = 80); Tpl.reset (); st));

val _ = T [ac] |> label "\nL7  a rule declared in the block: the count of the header's fact is held against the limit of the proof" |> header "" |> zero |> x "lemma True" |> x "proof -"
  |> x "note rx [template_chain]" |> x "note xy [template]" |> x "note h [apply_templates]" |> run "L7 at the fact itself, none below" (SOME 100) 1 |> expect "L7" [("h.rx", "X n"), ("h.xy", undef)]
  |> x "note rz [template_chain!]" |> x "note zy [template]" |> zero |> x "note h [apply_templates]" |> made "L7 through template_chain!" 2 |> expect "L7 through template_chain!" [("h.rz", "Z n"), ("h.zy", "Y n"), ("h.xy", undef)] |> x "show True by simp" |> x "qed" |> x "end" |> clean "L7";

val _ = T [a, ac] |> label "\nL8  a header that fails, then a goal" |> no "L8 it fails" "Undefined fact" "context fixes n :: nat assumes h: `P n` notes nope = Nope begin" |> zero |> goal |> run "L8 a goal" (SOME 100) 100 |> x "by simp" |> clean "L8";
val _ = summary ();
