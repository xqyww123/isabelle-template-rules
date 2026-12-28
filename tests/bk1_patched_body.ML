(* bk1: a completion in a block of a concept (emulated), whose walk runs in a context that is not kept, passes a node of the second package that the
   block's record has, as the walk of the command does: its step stopped there at the limit 20, which is then raised to 50.  T: the same on a theory. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val _ = Block.content := [("C", [])];
val lib = begin "Lib" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts H :: `nat => bool` K :: `nat => bool` gr :: `nat => bool` M :: `nat => bool` X :: `nat => bool` ff :: `nat => nat` a :: nat"
  |> axioms ["h0: `H a`", "k0: `K a`", "tg: `H x ==> gr x`", "tk: `K x ==> gr x`", "mg: `gr x ==> M x`", "hx: `H x ==> X x`", "grow: `gr x ==> gr (ff x)`"]
  |> limit 20 |> finish;
val _ = (Cpt5.ask := false; second_rules lib ["grow"]);
fun T () = begin "T" [lib] |> x "declare tg [template [extract5]] mg [template]";
fun began st = (writeln ("      the second package's step began at " ^ (case rev (! Cpt5.began) of [] => "no node" | bs => commas bs) ^ "; " ^ nat (! Cpt5.put) ^ " put"); st);
fun steps name n st = (verdict (name ^ ": the second package's step is called " ^ nat n ^ " times") (length (! Cpt5.began) = n); st);
fun block_widths st =
 (Template_Rules.block_records_of (Context.Theory (Toplevel.theory_of st)) |> List.app (fn ((_, name), {walk = {facts, ...}, ...}) =>
    writeln ("      kept under the block " ^ name ^ ": " ^ commas (Termtab.dest facts |> map (fn (key, {width, stopped, ...}) =>
      oneline (Syntax.string_of_term_global (Toplevel.theory_of st) key) ^ " width " ^ nat width ^ (case stopped of SOME n => " stopped at " ^ nat n | NONE => ""))))); st);
fun instances st = (writeln ("      instances on the theory: " ^ nat (length (bound st))); st);
val stop = limit_text' "H a" 20;
(*the emulation applies the note of the block's command on the theory too, where the record has nothing of the command: there the instance is
  handed to the second package as by any hand-over, which says its own stop; with concept nothing of a block's command is on the theory*)
val stop_emulation = limit_text' "gr a" 20;
fun count_made st = (writeln ("      " ^ nat (! Tpl.made) ^ " made; said: " ^ (case rev (! Walk_Log.warnings) of [] => "nothing" | ws => space_implode " | " ws)); st);
fun in_block form st = st |> x "concept_block C begin" |> x "lemma kk: `H a` by (rule h0)" |> anew |> cmd (form ^ "kk") |> began |> x "end";

val _ = writeln "\nS  the saturated form in the block; the limit raised; a rule due at the block's fact";
val _ = T () |> in_block "(saturated) " |> gives "S the command in the block: the stop" 21 [stop, stop_emulation] |> has_entries "S after the block" 20 |> block_widths |> instances
  |> limit 50 |> anew |> x "declare hx [template]" |> began |> steps "S the completion in the block" 0 |> gives "S the completion in the block: X a" 1 []
  |> has_entries "S after the completion" 20 |> block_widths |> instances |> clean "S";

val _ = writeln "\nD  the default form in the block";
val _ = T () |> in_block "" |> gives "D the command in the block: the stop" 1 [stop, stop_emulation] |> has_entries "D after the block" 20 |> block_widths
  |> limit 50 |> anew |> x "declare hx [template]" |> began |> steps "D the completion in the block" 0 |> gives "D the completion in the block: X a" 1 []
  |> has_entries "D after the completion" 20 |> block_widths |> clean "D";

val _ = writeln "\nN  a rule declared later whose instance is new and has the second package's attribute in its list: the walk and the note";
val _ = T () |> x "concept_block C begin" |> x "lemma kk: `K a` by (rule k0)" |> anew |> cmd "kk" |> x "end" |> gives "N the command in the block: nothing to make" 0 []
  |> anew |> x "declare tk [template [extract5]]" |> began |> steps "N the completion: once for the rule's own check, once in the walk, six times by the note" 8
  |> gives "N the completion in the block: gr a; the stop" 1 [limit_text' "K a" 20, stop_emulation] |> has_entries "N after the completion" 20 |> block_widths |> clean "N";

val _ = writeln "\nT  the same as S and D on a theory, where the context of the completion is kept";
val _ = T () |> anew |> cmd "(saturated) h0" |> began |> gives "T the command: the stop" 21 [stop] |> has_entries "T after the command" 20
  |> limit 50 |> anew |> x "declare hx [template]" |> began |> count_made |> has_entries "T after the completion (saturated): the step goes on from the width 40" 30 |> clean "T";
val _ = T () |> anew |> cmd "h0" |> began |> gives "T' the command: the stop" 1 [stop] |> has_entries "T' after the command" 20
  |> limit 50 |> anew |> x "declare hx [template]" |> began |> count_made |> has_entries "T' after the completion (default form): on to 50" 50 |> clean "T'";
val _ = summary ();
