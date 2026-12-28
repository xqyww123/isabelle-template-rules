(* sa1: the step of another package in a saturated application: its own count and limit (S1); its stop (S2); its loops (S3); N used up inside it (S4);
   a completion that N cuts inside it (S5); a round through both packages (S6), and the command written again after it (S7) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val ls = map (fn i => "l" ^ nat i) (1 upto 30);
val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` L :: `nat => nat => bool` gr :: `nat => bool` grp :: `nat => bool` M :: `nat => bool` M2 :: `nat => bool` kk :: `nat => nat` ff :: `nat => nat` a :: nat"
  |> axioms (["h0: `H a`", "tg: `H x ==> gr x`", "tg2: `H x ==> gr (ff x)`", "mg: `gr x ==> M x`", "mg2: `gr x ==> M2 x`", "mgp: `grp x ==> M x`", "ka: `grp (kk a)`",
       "cend: `gr x ==> grp x`", "grow: `gr x ==> gr (ff x)`", "cup: `gr x ==> grp (kk x)`", "cdown: `grp (kk x) ==> gr (ff x)`", "cupw: `gr x ==> grp (kk (ff x))`", "downw: `grp (kk x) ==> gr x`"] @
     map (fn i => "l" ^ nat i ^ ": `H x ==> L " ^ nat i ^ " x`") (1 upto 31))
  |> limit 20 |> finish;
fun second ask names = (Cpt5.ask := ask; second_rules lib names);
(*30 laws at H; the instance `gr x` is handed to the second package; a law at gr and at grp*)
fun T () = begin "T" [lib] |> templates ls |> x "declare tg [template [extract5]] mg [template] mgp [template]" |> anew;
val six = replicate 6 "gr a: 0 of 20";
(*said once, for the fact handed over: the walk that the note begins says nothing*)
val stop = [limit_text' "H a" 20];
fun kept_nothing name = equal (name ^ ": nothing is kept") props_of "";

val _ = writeln "\nS1  the rules of the second package end; when its step begins the count of `H a` is 31, above forward_app_limit";
val _ = second true ["cend"];
val _ = T () |> cmd "(saturated) h0" |> clean "S1" |> begins "S1" six |> gives "S1 30 laws, gr a, M a at gr a and at grp a" 33 [] |> puts "S1 grp a at each call" 6
  |> recorded "S1" "h0" (SOME 100000, NONE);

val _ = writeln "\nS2  its rules do not end, and the loop detection does not see them";
val _ = second false ["grow"];
val s2 = T () |> cmd "(saturated) h0" |> clean "S2" |> begins "S2" six |> gives "S2 30 laws, gr a, M at 20 entries; the stop is said, no error" 51 stop |> puts "S2 19 at each call" 114
  |> recorded "S2" "h0" (SOME 100000, SOME 20);
(*the walk of the command passes `gr a`, which the record has; a completion calls the step, whose count begins at the width of `gr a` that the
  declaration wrote, 40: 20 of the step, 20 M; the walk that the note begins writes none*)
val _ = s2 |> label "   the command again" |> cmd "(saturated) h0" |> clean "S2 again" |> begins "S2 again" [] |> gives "S2 again" 0 [] |> puts "S2 again" 0
  |> recorded "S2 again" "h0" (SOME 100000, SOME 20);
val _ = s2 |> label "   a law of H declared later" |> x "declare l31 [template]" |> clean "S2 a late law of H" |> begins "S2 a late law of H" ["gr a: 40 of 20"]
  |> gives "S2 a late law of H" 1 [] |> puts "S2 a late law of H" 0;
val _ = s2 |> label "   a law at the entries declared later" |> x "declare mg2 [template]" |> clean "S2 a late law of gr" |> begins "S2 a late law of gr" ["gr a: 40 of 20"]
  |> gives "S2 a late law of gr, at the 20 entries" 20 [] |> puts "S2 a late law of gr" 0;
(*under the limit the step has the count of the fact handed over: the width of `H a`, 30 laws, gr a, 20 of the step, 20 M*)
val _ = s2 |> label "   in a proof afterwards" |> x "lemma True" |> x "proof -" |> x "note h0 [apply_templates?]" |> clean "S2 in a proof" |> begins "S2 in a proof" ["gr a: 71 of 20"]
  |> gives "S2 in a proof" 0 [] |> puts "S2 in a proof" 0;
val _ = s2 |> label "   the option at 100, the command again" |> limit 100 |> cmd "(saturated) h0" |> clean "S2 raised" |> begins "S2 raised" []
  |> gives "S2 raised" 0 [] |> puts "S2 raised" 0 |> recorded "S2 raised: the stop at 20 stays" "h0" (SOME 100000, SOME 20)
  (*the step goes on from the width 40, 20 entries and 20 M; the table then has 80 entries*)
  |> x "declare h0.tg [extract5]" |> clean "S2 raised, the instance itself" |> begins "S2 raised, the instance handed to the second package itself" (replicate 5 "gr a: 40 of 100")
  |> equal "S2 raised, the instance itself: the entries on the theory" (nat o number_registered) "80";

val _ = writeln "\nS3  its rules go round, and the loop detection sees the round";
val _ = second true ["cup", "cdown"];
fun round fact = loop_text fact [("grp (kk a)", [("cdown", "gr (ff a)"), ("cup", "grp (kk (ff a))")], ("grp (kk ?x)", "grp (kk (ff ?x))"))];
val _ = T () |> cmd "(saturated 3000) h0" |> clean "S3" |> begins "S3" six
  |> gives "S3 30 laws, gr a, M at gr a, grp (kk a), gr (ff a), grp (kk (ff a)); the loop is said, no error" 35 [round "H a"]
  |> puts "S3 one round at each call" 18 |> recorded "S3" "h0" (SOME 3000, NONE);

val _ = writeln "\nS4  N is used up";
val _ = second false ["grow"];
fun exceeds n = "to the following fact   \"H a\" because it exceeds the limit " ^ nat n ^ "; nothing is instantiated";
val _ = T () |> no "S4 N = 35, used up inside the step: the error" (exceeds 35) "template_instantiation (saturated 35) h0"
  |> begins "S4: 4 are left of N" ["gr a: 0 of 4"] |> says "S4: nothing else is said" [] |> kept_nothing "S4";
val _ = T () |> no "S4' N = 60, the step stops at 20, then the template steps use N up: the error" (exceeds 60) "template_instantiation (saturated 60) h0"
  |> begins "S4'" ["gr a: 0 of 20"] |> says "S4': nothing else is said" [] |> kept_nothing "S4'";
val _ = T () |> cmd "(saturated 100) h0" |> clean "S4''" |> begins "S4''" six |> gives "S4'' N = 100: the stop at 20 is said, no error" 51 stop;

val _ = writeln "\nS5  a completion that N cuts inside the step";
val _ = second true ["cend"];
val s5 = T () |> cmd "(saturated 36) h0" |> clean "S5" |> gives "S5 the command" 33 [] |> puts "S5 the command" 6;
(*the first of the three calls is the reading of the list, on an instance of its own, where a law at gr and one at grp act: 2 of the 3 instances*)
val s5' = s5 |> anew |> x "declare tg2 [template [extract5]]" |> clean "S5 the late rule" |> begins "S5 the late rule" ["gr (ff x): 0 of 20", "gr a: 4 of 4", "gr (ff a): 0 of 0"]
  |> gives "S5 the late rule" 3
      ["Failed to complete the saturated template application to the following fact   \"H a\" with template rule \"tg2\", because it exceeds the limit 36; \
        \the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit"];
(*what the step handed on is opened, and the step is not called; of two limits at which a fact stopped the declaration of the command keeps the
  larger*)
val _ = s5' |> anew |> cmd "(saturated 100) h0" |> clean "S5 a larger N" |> begins "S5 a larger N" []
  |> gives "S5 a larger N: M at gr (ff a)" 1 [] |> puts "S5 a larger N" 0 |> recorded "S5 a larger N" "h0" (SOME 100, SOME 36);

val _ = writeln "\nS6  a round through both packages";
val _ = second true ["cup"];
fun R down = begin "R" [lib] |> x ("declare " ^ down ^ " [template [extract5]]") |> anew;
(*one round, said once, whichever rule the detection withholds; S7: the command written again makes nothing, since the walk that the note begins
  has the chain of the record*)
fun again name st = fold (fn i => cmd "(saturated 300) ka" #> gives ("S7 " ^ name ^ ", the command again, " ^ nat i) 0 []) (1 upto 3) st;
val _ = R "cdown" |> cmd "(saturated 300) ka" |> clean "S6"
  |> gives "S6 the rule to withhold is the template rule: the loop is said, no error" 1
      [loop_text "grp (kk a)" [("grp (kk a)", [("cdown", "gr (ff a)"), ("cup", "grp (kk (ff a))")], ("grp (kk ?x)", "grp (kk (ff ?x))"))]]
  |> again "the template rule" |> clean "S7 the template rule" |> equal "S7 the template rule: the propositions" props_of "gr (ff a)";
val _ = second true ["cupw"];
val _ = R "downw" |> cmd "(saturated 300) ka" |> clean "S6'"
  |> gives "S6' the rule to withhold is that of the second package: the loop is said, no error" 2
      [loop_text "grp (kk a)" [("gr a", [("cupw", "grp (kk (ff a))"), ("downw", "gr (ff a)")], ("gr ?x", "gr (ff ?x)"))]]
  |> again "the second package's rule" |> clean "S7 the second package's rule" |> equal "S7 the second package's rule: the propositions" props_of "gr (ff a), gr a";
val _ = summary ();
