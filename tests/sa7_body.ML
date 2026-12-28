(* sa7: the step of another package in a saturated application: what a completion says of its rounds and stops beside those of the template steps (Q);
   a completion in which N cuts one step while another stops at its own limit (T); two facts of one command that reach one node (F) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` K :: `nat => bool` G :: `nat => bool` gr :: `nat => bool` grp :: `nat => bool` M :: `nat => bool` kk :: `nat => nat` ff :: `nat => nat` a :: nat"
  |> axioms ["h0: `H a`", "k0: `K a`", "tg: `H x ==> gr x`", "tk: `K x ==> gr x`", "hg: `H x ==> G x`", "up: `G x ==> G (ff x)`", "kh1: `K x ==> H x`", "kh2: `K x ==> H (kk x)`",
       "mg: `gr x ==> M x`", "mgp: `grp x ==> M x`", "cend: `gr x ==> grp x`", "grow: `gr x ==> gr (ff x)`", "cup: `gr x ==> grp (kk x)`", "cdown: `grp (kk x) ==> gr (ff x)`"]
  |> limit 20 |> finish;
fun second ask names = (Cpt5.ask := ask; second_rules lib names);
fun T () = begin "T" [lib];
val tg = x "declare tg [template [extract5]]"; val hg = x "declare hg [template_chain]"; val up = x "declare up [template_chain]";
fun merge parents = (Cpt5.reset (); Tpl.reset (); begin "TC" parents);

(*a round that a template step cuts at a saturated fact is said whatever the visibility, one that the step of another package cuts as in every walk; a theory is not visible at its beginning*)
val _ = writeln "\nQ  rounds in a completion at a saturated fact";
val _ = second true ["cup", "cdown"];
val second_loop = loop_text "H a" [("grp (kk a)", [("cdown", "gr (ff a)"), ("cup", "grp (kk (ff a))")], ("grp (kk ?x)", "grp (kk (ff ?x))"))];
val template_loop = loop_text "H a" [("G a", [("up", "G (ff a)")], ("G ?x", "G (ff ?x)"))];
val table = "gr a, gr (ff a), grp (kk a), grp (kk (ff a))";
val _ = T () |> cmd "(saturated) h0" |> anew |> tg |> gives "Q the second package's round, at a declaration" 1 [second_loop] |> equal "Q at a declaration: the table" registered table |> clean "Q";
val ta = T () |> hg |> cmd "(saturated) h0" |> finish; val tb = begin "TB" [lib] |> tg |> finish; val tb' = begin "TB2" [lib] |> tg |> up |> finish;
val _ = merge [ta, tb] |> gives "Q the second package's round, at a merge" 1 [] |> equal "Q at a merge: the table" registered table;
val _ = merge [ta, tb'] |> gives "Q a round of each package, at a merge" 2 [template_loop] |> equal "Q a round of each package: the table" registered table;

(*K a gives H a and H (kk a), 2 of 30.  The late rule gives gr a and gr (kk a), 4 of 30; the step at gr a has its 20 before the 26 left of N, the one at gr (kk a) 6 before its 20.
  Where what was left of N was the smaller, N is used up; elsewhere the step stops at its own limit.  The order of the two messages is left open*)
val _ = writeln "\nT  N cuts one step, another stops at its own limit, in one completion";
val _ = second false ["grow"];
fun cut cause = "Failed to complete the saturated template application to the following fact   \"K a\" " ^ cause ^ ", because it exceeds the limit 30; the instances up to the limit are kept. \
  \Use template_instantiation (saturated N) to raise the limit";
val stop = limit_text' "K a" 20;
fun says_both name texts st =
  let val ws = rev (! Walk_Log.warnings) in
    writeln ("      said: " ^ (if null ws then "nothing" else space_implode "\n            " ws)); verdict name (sort_strings ws = sort_strings texts); st
  end;
val chains = x "declare kh1 [template_chain] kh2 [template_chain]"; val sat30 = cmd "(saturated 30) k0";
val steps = ["gr a: 0 of 20", "gr (kk a): 0 of 6"];
val _ = T () |> chains |> anew |> sat30 |> gives "T the command" 2 [] |> tg |> clean "T" |> begins "T a declaration" ("gr x: 0 of 20" :: steps)
  |> says_both "T a declaration: the cut and the stop are said" [cut "with template rule \"tg\"", stop] |> made "T a declaration" 2 |> recorded "T of the two limits the larger" "k0" (SOME 30, SOME 30);
val ta = T () |> chains |> sat30 |> finish;
val _ = merge [ta, tb] |> begins "T a merge" steps |> gives "T a merge: the cut is said, the stop is not" 2 [cut "when merging the imported theories"];

(*tg and tk both give `gr a`: one step in the walk; each instance is noted with its list, five times: the list of the first is the same application again, from 0, that of the second
  hands the fact over as any hand-over does, from the width*)
val _ = writeln "\nF  two facts of one command that reach one node of the second package";
val _ = second true ["cend"];
fun F law = T () |> tg |> x "declare tk [template [extract5]]" |> x ("declare " ^ law ^ " [template]") |> anew |> cmd "(saturated) h0 k0" |> clean "F";
val _ = F "mgp" |> begins "F the rules end" ("gr a: 0 of 20" :: maps (K ["gr a: 0 of 20", "gr a: 3 of 20"]) (1 upto 5)) |> gives "F the rules end: gr a twice, M a" 3 [] |> puts "F grp a, in the walk and by the note of the first instance" 6
  |> equal "F the table" registered "gr a, grp a" |> recorded "F the first fact" "h0" (SOME 100000, NONE) |> recorded "F the second fact" "k0" (SOME 100000, NONE);
(*where they do not end the stop is said and recorded for the first fact in the order of the command, and the second instance has nothing left at the limit*)
val _ = second false ["grow"];
val stop = limit_text' "H a" 20;
(*the first walk of the note at gr a says nothing, so the next one, a hand-over as any other, says its stop*)
val stop_gr = limit_text' "gr a" 20;
val _ = F "mg" |> gives "F the rules do not end, the command: the stop of each fact once" 22 [stop, stop_gr] |> has_entries "F the rules do not end, the command" 20
  |> recorded "F the rules do not end, the first fact" "h0" (SOME 100000, SOME 20) |> recorded "F the rules do not end, the second fact" "k0" (SOME 100000, NONE)
  |> cmd "(saturated) h0 k0" |> gives "F the command again" 0 [] |> has_entries "F the command again" 20 |> clean "F the command again";
val _ = T () |> tg |> x "declare tk [template [extract5]]" |> anew |> cmd "h0" |> gives "F one command, the default form: the stop" 1 [stop] |> has_entries "F one command, the default form" 20
  |> cmd "k0" |> gives "F then another at the second fact: the stop of gr a" 1 [stop_gr] |> has_entries "F then another at the second fact" 20
  |> recorded "F the default form, the first fact" "h0" (NONE, SOME 20) |> recorded "F the default form, the second fact" "k0" (NONE, NONE) |> clean "F the default form";
val _ = summary ();
