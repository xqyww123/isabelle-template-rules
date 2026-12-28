(* lz1: the records that the commands of a locale leave are joined once, where the record of a proof context is next read, and the contexts made from that
   context share the result; what is made and named is what a join at every opening would give *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]" |> x "consts A :: `nat => bool` B :: `nat => bool` D :: `nat => bool` RA :: `nat => bool` RB :: `nat => bool` RD :: `nat => bool` R :: `nat => bool` a :: nat"
  |> axioms ["fa: `A a`", "fb: `B a`", "fd: `D a`", "ra: `A x ==> RA x`", "rb: `B x ==> RB x`", "rd: `D x ==> RD x`", "late: `A x ==> R x`"] |> x "declare ra [template] rb [template] rd [template]" |> clean "the base" |> finish;
fun T name = begin name [base] |> x "declare [[quick_and_dirty = true]]" |> x "locale L = fixes c :: nat" |> x "locale M = fixes d :: nat" |> silent;
fun nothing_at name facts = fold (fn a => silent #> cmd a #> made (name ^ " the command at " ^ a) 0) facts;
fun nothing_noted name facts = fold (fn a => silent #> x ("note " ^ a ^ " [apply_templates]") #> made (name ^ " " ^ a ^ " handed over") 0) facts;

(*a fact of the theory that the locale's commands handed over makes nothing in the proof: its instances are the interpretation's, under `j.`; a rule declared later in such a proof
  gives its instance under the name of the fact itself*)
val _ = writeln "\nP  interpret in a proof, after two commands in the locale";
val p = T "P" |> cmd "(in L) fa" |> cmd "(in L) fb" |> made "P the commands" 2;
val _ = p |> x "lemma True" |> x "proof -" |> x "interpret j: L 0 sorry" |> nothing_noted "P" ["fa", "fb"] |> expect "P the interpretation's" [("j.fa.ra", "RA a"), ("j.fb.rb", "RB a"), ("fa.ra", undef), ("fb.rb", undef)]
  |> silent |> x "note fd [apply_templates]" |> made "P a fact that the locale does not have" 1 |> x "note late [template]" |> silent |> x "note fa [apply_templates]" |> made "P a later rule" 1
  |> expect "P under the fact" [("fa.late", "R a"), ("j.fa.late", undef), ("fd.rd", "RD a")] |> clean "P";
(*two interpretations, with a hand-over between them that reads the record*)
val _ = p |> cmd "(in M) fd" |> x "lemma True" |> x "proof -" |> x "interpret j: L 0 sorry" |> nothing_noted "P2" ["fa"] |> x "interpret k: M 0 sorry" |> nothing_noted "P2" ["fd", "fb", "fa"] |> clean "P2";

val _ = writeln "\nS  a locale below a sublocale, after commands in the locale, and one more command there afterwards";
val _ = T "S" |> cmd "(in L) fa" |> x "sublocale M < s: L d sorry" |> cmd "(in L) fb" |> made "S the commands" 2 |> x "context M begin" |> nothing_at "S" ["fa", "fb"]
  |> expect "S the sublocale's" [("s.fa.ra", "RA a"), ("s.fb.rb", "RB a"), ("fa.ra", undef)] |> silent |> cmd "fd" |> made "S a fact that the parent does not have" 1 |> x "end"
  |> x "context M begin" |> nothing_at "S again" ["fa", "fb", "fd"] |> x "end" |> silent |> cmd "(in L) fd" |> made "S the parent does not have it" 1 |> clean "S";

(*the record of L is read in the proof of a lemma, in a context made from the one in which M is then interpreted; the two commands of M are applied there one after the other with nothing read between*)
val _ = writeln "\nI  the record read in a proof of the locale; then an interpretation of a locale with two commands";
val i = T "I" |> cmd "(in L) fa" |> cmd "(in M) fb" |> cmd "(in M) fd" |> made "I the commands" 3 |> x "context L begin" |> x "lemma True" |> x "proof -" |> nothing_noted "I in the proof" ["fa"] |> x "show ?thesis .." |> x "qed"
  |> x "interpretation i: M 0 sorry" |> nothing_at "I" ["fa", "fb", "fd"] |> clean "I";
(*the same in a second proof, which has the interpretation too*)
val _ = i |> x "lemma True" |> x "proof -" |> nothing_noted "I in a second proof" ["fa", "fb", "fd"] |> clean "I in a second proof";

(*the header hands the assumption over, so the block has a lasting record of its own; what the interpretation brings goes into both*)
val _ = writeln "\nH  a block whose header hands a fact over, then an interpretation";
val _ = T "H" |> cmd "(in L) fa" |> x "context fixes n :: nat assumes h [apply_templates]: `B n` begin" |> x "interpretation i: L 0 sorry" |> nothing_at "H" ["fa"]
  |> silent |> cmd "h" |> made "H the header's fact, whose instance ends with the block" 1 |> x "end" |> expect "H on the theory" [("h.rb", "B ?n ==> RB ?n")] |> clean "H";

val _ = writeln "\nR  the record read in several contexts made from one opening";
val thy = Toplevel.theory_of (T "R" |> cmd "(in L) fa" |> cmd "(in L) fb" |> made "R the commands" 2 |> clean "R");
fun opened () = Named_Target.init [] (Locale.check_global thy ("L", Position.none)) thy;
fun arguments ctxt = #arguments (#step (Template_Rules.record_of (Context.Proof ctxt)));
fun text ctxt = commas (map (oneline o Syntax.string_of_term ctxt) (Termtab.keys (arguments ctxt)));
fun over a = Context.proof_map (Thm.attribute_declaration (Template_Rules.apply_templates NONE NONE) (Global_Theory.get_thm thy a));
val lthy = opened ();
val (ctxt1, ctxt2) = (Proof_Context.set_mode Proof_Context.mode_schematic lthy, Config.put show_question_marks false lthy);
val _ = verdict "R the arguments of both commands" (text ctxt1 = "A a, B a" andalso text ctxt2 = "A a, B a");
val _ = verdict "R one join for both contexts" (pointer_eq (arguments ctxt1, arguments ctxt2));
val _ = verdict "R another opening has its own" (not (pointer_eq (arguments ctxt1, arguments (opened ()))));
(*each context goes on by itself*)
val _ = verdict "R a hand-over in one" (text (over "fd" ctxt1) = "A a, B a, D a" andalso text ctxt1 = "A a, B a" andalso text ctxt2 = "A a, B a");

val _ = writeln "\nF  in forked proofs";
val lthy' = opened ();
val results = Par_List.map (fn i => let val a = nth ["fa", "fb", "fd"] (i mod 3) in (a, text (over a lthy')) end) (0 upto 23);
val _ = verdict "F 24 hand-overs in parallel, in contexts made from one" (forall (fn (a, s) => s = (if a = "fd" then "A a, B a, D a" else "A a, B a")) results);
(*Isabelle forks a "by" in a worker task, at the third level of parallel_proofs; the tactic, run more than once in a "by", says in which task*)
fun print_task a = "tactic \<open>fn st => (warning (`The walk at a step: the proof of " ^ a ^ " runs in ` ^ the_default `no task` (Option.map Task_Queue.name_of_task (Future.worker_task ()))); Seq.single st)\<close>";
fun forking f x = Future.join (Future.fork (fn () => Interactive.setmp_parallel_proofs 3 f x));
val f = state_of thy |> silent |> forking
 (x ("lemma (in L) q: `A a` by (" ^ print_task "q" ^ ", rule fa [apply_templates])") #> x "context L begin"
  #> x ("lemma q1: `A a & B a` by (" ^ print_task "q1" ^ ", intro conjI fa [apply_templates] fb [apply_templates])"));
val _ = verdict "F the proofs end" (can Thm.consolidate (map (Proof_Context.get_thm (Toplevel.context_of f)) ["q", "q1"]));
val _ = verdict "F they were forked" (eq_set (op =) (! Walk_Log.warnings,
  map (fn a => "The walk at a step: the proof of " ^ a ^ " runs in Proof.future_terminal_proof") ["q", "q1"]));
val _ = f |> nothing_at "F after the proofs" ["fa", "fb"] |> x "end" |> clean "F";
val _ = summary ();
