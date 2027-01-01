(* hw4: is_visible, as the step of another package reads it: whether the context in which the walk began is visible, while
   the step's own context is not; beside what cond_warning says.  At a declaration on a theory; in a proof; in the walk of the
   command and in the first walk of its note, which says nothing; in a completion; on a theory that is not visible, at an
   interpretation and at a merge.  A writing that the step makes with the visibility put back speaks once at each.
   Beside it, an attribute that a list applies while a walk runs on a theory: what it does by when_ended speaks where that
   context is visible; what it does in the list does not.
   Last the signal Template_Rules.running: where it is on and where not. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");
val _ = writeln "BODY";

(*a package whose step writes a table on a theory, as concept's does: what the writing has to say it says where its context
  is visible.  everywhere: the attribute hands over in every context; else where a walk runs and on a theory, as concept's*)
structure Vis =
struct

val everywhere = Unsynchronized.ref false;
val lines = Unsynchronized.ref ([]: string list);
fun say s = Unsynchronized.change lines (cons s);
fun yn b = if b then "yes" else "no";
fun place (Context.Theory _) = "theory" | place (Context.Proof _) = "proof";
val shown = yn o Context_Position.is_visible_generic;
val writingN = "The walk at a step: the writing speaks";
fun writing context =
  (if Context_Position.is_visible_generic context then warning writingN else (); context);
fun step walk context =
  let
    val speaks = Unsynchronized.ref false;
    val _ = Template_Rules.cond_warning walk (fn () => (speaks := true; "the step speaks"));
    val visible = Template_Rules.is_visible walk;
    val _ =
      say ("step " ^ place context ^ ": context " ^ shown context ^ ", is_visible " ^ yn visible ^
        ", speaks " ^ yn (! speaks));
    val _ =
      Template_Rules.at_end walk (fn context' =>
        (say ("at_end: context " ^ shown context' ^ ", is_visible " ^ yn (Template_Rules.is_visible walk));
         context'));
    val written =
      (case context of
        Context.Theory _ =>
          context |> Context_Position.set_visible_generic visible |> writing
          |> Context_Position.restore_visible_generic context
      | Context.Proof _ => context);
    val _ = if Context_Position.is_visible_generic written then say "the step leaves its context visible" else ();
  in
    written |> Template_Rules.when_ended (fn context' =>
      (say ("when_ended: context " ^ shown context'); context'))
  end;
fun node th : Template_Rules.node =
  {kind = "vis", fact = th, form = NONE, data = NONE, one = fn _ => fn _ => fn _ => NONE,
   taken = fn _ => fn _ => fn _ => SOME {all = NONE, step = step}};
fun attribute th context =
  if ! everywhere orelse Config.get_generic context Template_Rules.running orelse Context.cases (K true) (K false) context
  then Template_Rules.hand_over (node th) context else context;

(*an attribute that acts on a theory alone and makes a pass there which speaks where its context is visible, as a rule declared
  late is completed: in the list, or when the running walk has ended*)
val lateN = "The walk at a step: the late pass speaks";
fun late_pass context =
  (if Context_Position.is_visible_generic context then warning lateN else (); context);
fun late deferred (_: thm) context =
  (case context of
    Context.Theory _ =>
      (say ("late: a walk runs " ^ yn (Config.get_generic context Template_Rules.running) ^ ", context " ^ shown context);
       if deferred then Template_Rules.when_ended late_pass context else late_pass context)
  | Context.Proof _ => context);

(*what the signal is at a place*)
fun signal what context =
  (say (what ^ ", " ^ place context ^ ": " ^ yn (Config.get_generic context Template_Rules.running)); context);
fun signals (_: thm) = signal "list" #> Template_Rules.when_ended (signal "when_ended");

end;

val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` gr :: `nat => bool` a :: nat b :: nat"
  |> axioms ["h0: `H a`", "ga: `gr a`", "gb: `gr b`", "tg: `H x ==> gr x`"]
  |> (fn st => state_of (Toplevel.theory_of st
      |> Attrib.setup \<^binding>\<open>vis\<close> (Scan.succeed (Thm.declaration_attribute Vis.attribute)) ""
      |> Attrib.setup \<^binding>\<open>late_now\<close> (Scan.succeed (Thm.declaration_attribute (Vis.late false))) ""
      |> Attrib.setup \<^binding>\<open>signals\<close> (Scan.succeed (Thm.declaration_attribute Vis.signals)) ""
      |> Attrib.setup \<^binding>\<open>late_ended\<close> (Scan.succeed (Thm.declaration_attribute (Vis.late true))) ""))
  |> finish;
fun anew st = (Vis.lines := []; Vis.everywhere := false; zero st);
fun named name = begin name [lib] |> anew;
fun T () = named "T";
fun hidden () = state_of (Context_Position.set_visible_global false (Toplevel.theory_of (T ())));
(*what the steps and their actions saw since the last call*)
fun log st = let val ls = rev (! Vis.lines); val _ = Vis.lines := [] in space_implode "; " ls end;
fun sees name expected = equal name log (space_implode "; " expected);
fun writes name n = says name (replicate n Vis.writingN) #> zero;
fun everywhere st = (Vis.everywhere := true; st);
fun on_thy f st = state_of (Context.theory_map f (Toplevel.theory_of st));
fun the_thm st name = Proof_Context.get_thm (Toplevel.context_of st) name;

val theory_step = ["step theory: context no, is_visible yes, speaks yes", "at_end: context no, is_visible yes", "when_ended: context yes"];
val silent_step = ["step theory: context no, is_visible yes, speaks no", "at_end: context no, is_visible yes", "when_ended: context yes"];
val hidden_step = ["step theory: context no, is_visible no, speaks no", "at_end: context no, is_visible no", "when_ended: context no"];
val proof_step = ["step proof: context no, is_visible yes, speaks yes", "at_end: context no, is_visible yes", "when_ended: context yes"];
(*in a proof context that ends with the command the walk says nothing*)
val level_step = ["step proof: context no, is_visible yes, speaks no", "at_end: context no, is_visible yes", "when_ended: context yes"];
val hidden_proof_step = ["step proof: context no, is_visible no, speaks no", "at_end: context no, is_visible no", "when_ended: context no"];

val _ = writeln "\nA  a declaration on a theory";
val _ = T () |> x "declare ga [vis]" |> sees "A declare" theory_step |> writes "A declare: the writing" 1 |> clean "A";
val _ = T () |> x "lemmas g1 [vis] = ga" |> sees "A lemmas" theory_step |> writes "A lemmas: the writing" 1
  |> x "lemma g2 [vis]: `gr b` by (rule gb)" |> sees "A lemma" theory_step |> writes "A lemma: the writing" 1 |> clean "A lemmas, lemma";
val _ = T () |> x "context begin" |> x "declare ga [vis]" |> sees "A in an unnamed block" theory_step |> writes "A in an unnamed block: the writing" 1
  |> x "end" |> clean "A block";

val _ = writeln "\nB  every application of a declaration at theory level, where the attribute hands over in each: the walks in the proof contexts say nothing";
(*the two partial evaluations (visible, not really visible), the theory, the target context (not visible), the local theory*)
val _ = T () |> everywhere |> x "declare ga [vis]" |> sees "B" (level_step @ level_step @ theory_step @ hidden_proof_step @ level_step)
  |> writes "B: the writing, on the theory alone" 1 |> clean "B";

val _ = writeln "\nC  in a proof";
val _ = T () |> x "lemma True proof -" |> everywhere |> x "note ga [vis]" |> sees "C" proof_step |> writes "C: no writing in a proof" 0 |> clean "C";

val _ = writeln "\nD  the command: its walk, in the context of the command; the first walk of its note, on the theory, which says nothing";
val _ = T () |> x "declare tg [template [vis]]" |> sees "D the reading of the list: no step" [] |> cmd "h0"
  |> sees "D the command" (proof_step @ silent_step) |> writes "D: the writing, once, at the note" 1 |> clean "D";

val _ = writeln "\nE  a completion at a rule declared later";
val _ = T () |> cmd "h0" |> sees "E the command without the rule" [] |> x "declare tg [template [vis]]"
  |> sees "E the completion" theory_step |> writes "E: the writing" 1 |> clean "E";

val _ = writeln "\nF  on a theory that is not visible: the same declarations, the command and the completion";
val _ = hidden () |> x "declare ga [vis]" |> sees "F declare" hidden_step |> x "lemmas g1 [vis] = gb" |> sees "F lemmas" hidden_step
  |> writes "F declarations: no writing" 0 |> clean "F declarations";
val _ = hidden () |> x "declare tg [template [vis]]" |> cmd "h0" |> sees "F the command" (hidden_proof_step @ hidden_step) |> writes "F the command: no writing" 0 |> clean "F the command";
val _ = hidden () |> cmd "h0" |> x "declare tg [template [vis]]" |> sees "F the completion" hidden_step |> writes "F the completion: no writing" 0 |> clean "F the completion";

val _ = writeln "\nG  an interpretation: the theory is not visible there";
val _ = T () |> x "locale L = fixes y :: nat assumes ay: `gr y`" |> x "declare (in L) ay [vis]" |> sees "G the declaration in the locale: no step" []
  |> x "interpretation i: L a by unfold_locales (rule ga)" |> sees "G the interpretation" hidden_step |> writes "G: no writing" 0 |> clean "G";

val _ = writeln "\nH  a completion at the beginning of a theory that merges the fact and the rule";
val t1 = named "T1" |> cmd "h0" |> finish;
val t2 = named "T2" |> x "declare tg [template [vis]]" |> finish;
val _ = anew (T ());
val _ = begin "M" [t1, t2] |> sees "H the merge" hidden_step |> writes "H: no writing" 0
  |> check "H the merged theory is visible again" (Context_Position.is_visible_global o Toplevel.theory_of) |> clean "H";

val _ = writeln "\nI  together, from ML: one walk, one answer for its steps";
val _ = T () |> (fn st => on_thy (Template_Rules.together (Template_Rules.hand_over (Vis.node (the_thm st "ga")) #> Template_Rules.hand_over (Vis.node (the_thm st "gb")))) st)
  |> sees "I" ["step theory: context no, is_visible yes, speaks yes", "step theory: context no, is_visible yes, speaks yes",
      "at_end: context no, is_visible yes", "at_end: context no, is_visible yes", "when_ended: context yes", "when_ended: context yes"]
  |> writes "I: the writing of both steps" 2 |> clean "I";

val _ = writeln "\nJ  beside it: an attribute of a list, applied while a walk runs on a theory (a completion), and by the note of the command, where none runs";
fun passes name n = says name (replicate n Vis.lateN) #> zero;
val in_walk = ["late: a walk runs yes, context no"];
val at_note = ["late: a walk runs no, context yes"];
val _ = T () |> cmd "h0" |> x "declare tg [template [late_now]]" |> sees "J in the list, in a completion" in_walk |> passes "J in the list: nothing said" 0 |> clean "J now";
val _ = T () |> cmd "h0" |> x "declare tg [template [late_ended]]" |> sees "J by when_ended, in a completion" in_walk |> passes "J by when_ended: said" 1 |> clean "J ended";
val _ = T () |> x "declare tg [template [late_now]]" |> cmd "h0" |> sees "J in the list, at the note" at_note |> passes "J at the note: said" 1 |> clean "J now, the command";
val _ = T () |> x "declare tg [template [late_ended]]" |> cmd "h0" |> sees "J by when_ended, at the note" at_note |> passes "J by when_ended at the note: said, at once" 1 |> clean "J ended, the command";
val _ = hidden () |> cmd "h0" |> x "declare tg [template [late_ended]]" |> sees "J on a theory that is not visible" in_walk |> passes "J not visible: nothing said" 0 |> clean "J hidden";

val _ = writeln "\nK  the signal: in the reading of a list, whose context is dropped; in the list of an instance in a walk, and when the walk has ended; at the note of the command; in together";
val _ = T () |> x "declare tg [template [signals]]" |> sees "K the reading" ["list, proof: yes"]
  |> cmd "h0" |> equal "K the command: its walk, then its note" (fn st => (Vis.lines := rev (distinct (op =) (rev (! Vis.lines))); log st))
    "list, proof: yes; when_ended, proof: no; list, proof: no; list, theory: no; when_ended, theory: no" |> clean "K a rule, then the command";
val _ = T () |> cmd "h0" |> x "declare tg [template [signals]]" |> sees "K a completion" ["list, proof: yes", "list, theory: yes", "when_ended, theory: no"] |> clean "K a completion";
val _ = T () |> x "declare tg [template [signals]]" |> x "lemma True proof -" |> sees "K the reading again" ["list, proof: yes"] |> x "note h0 [apply_templates]"
  |> sees "K in a proof" ["list, proof: yes", "when_ended, proof: no"] |> x "note h0 [signals]" |> sees "K after the walk" ["list, proof: no", "when_ended, proof: no"] |> clean "K a proof";
val _ = T () |> (fn st => on_thy (Template_Rules.together (Vis.signal "together" #> Template_Rules.when_ended (Vis.signal "when_ended")) #> Vis.signal "after") st)
  |> sees "K together" ["together, theory: yes", "when_ended, theory: no", "after, theory: no"] |> clean "K together";
val _ = summary ();
