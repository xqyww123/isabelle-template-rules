(* kx1: the names given under a fact that the declaration of a command writes with its name (K1: where the walk gave no name; K2: the fact whose
   sequence of names a written argument continues); a fact handed over at an argument that another fact's walk opened, on a theory alone, by
   the command (K3) and from ML (K4). *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` R1 :: `nat => bool` R2 :: `nat => bool` ff :: `nat => nat` a :: nat"
  |> axioms ["f: `A a`", "fb: `B a`", "ca: `A x ==> B x`", "cb: `B x ==> C x`", "cc: `A x ==> B (ff x)`", "r1: `A x ==> R1 x`", "r2: `B x ==> R2 x`"]
  |> x "declare ca [template_chain] cb [template_chain]" |> finish;
fun print st t = oneline (Syntax.string_of_term_global (Toplevel.theory_of st) t);
fun record st = Template_Record.get_record (Context.Theory (Toplevel.theory_of st));
fun names st = (writeln ("      the facts of the theory's record: " ^
  (Termtab.dest (#facts (#step (record st))) |> map (fn (key, named as (name, _)) =>
     print st key ^ " as " ^ Thm_Name.print name ^ (if not (Template_Record.Named.defined (#names (#step (record st))) named) then " (no name given)" else " (names given)")) |> commas)); st);
fun tops st = (writeln ("      the facts handed over: " ^ commas (map (print st) (Template_Record.top_arguments (record st)))); st);
fun sets st = (writeln ("      the sets of facts: " ^ (Termtab.dest (#reached (#walk (record st))) |> map (fn (key, (_, roots)) =>
  print st key ^ ": " ^ commas (map (print st) (Termtab.keys roots))) |> sort_strings |> space_implode "; ")); st);
fun instances st = (writeln ("      the instances on the theory: " ^ commas (bound st)); st);
fun said st = (writeln ("      said: " ^ (case rev (! Walk_Log.warnings) of [] => "nothing" | ws => space_implode " | " ws)); st);
val in_locale = x "locale L = fixes c :: nat" #> x "context L begin" #> cmd "(saturated 9) f" #> x "end";
fun in_block text = x "context begin" #> x "interpretation i: L 0 sorry" #> zero #> cmd text #> x "end";

val _ = writeln "\nK1  (saturated 9) f in a locale, (saturated 10) f in a block with a block-only interpretation, no new rule; then a rule at the fact; then the next theory";
val t1 = begin "T1" [base] |> in_locale |> in_block "(saturated 10) f" |> made "K1 the command in the block" 0 |> tops |> names
  |> zero |> x "declare r1 [template]" |> made "K1 a later rule at the fact: ca, cb and r1" 3 |> names |> instances |> finish;
val _ = begin "T2" [t1] |> zero |> x "declare cc [template_chain]" |> made "K1 the next theory, a second chain rule: cc and cb" 2 |> instances
  |> expect "K1 the second instance of cb under f takes the next name" [("f.cb", "C a"), ("f.cb'", "C (ff a)")];

val _ = writeln "\nK2  (saturated 9) f in a locale, the command at fb: `B a` in a block with a block-only interpretation (rx3 X4); then a rule at `B a`; then the next theory";
val u1 = begin "U1" [base] |> in_locale |> in_block "fb" |> made "K2 the command in the block" 0 |> tops |> sets |> names
  |> zero |> x "declare r2 [template]" |> made "K2 a later rule at the fact: cb and r2" 2 |> names |> instances |> finish;
val _ = begin "U2" [u1] |> zero |> x "declare cc [template_chain]" |> cmd "(saturated 9) f" |> instances |> names
  |> expect "K2 the second instances of cb and r2 under f take the next names" [("f.cb", "C a"), ("f.cb'", "C (ff a)"), ("f.r2", "R2 a"), ("f.r2'", "R2 (ff a)")];

val _ = writeln "\nK3  on a theory alone: (saturated 2) f, which reaches `B a` and `C a`; the command at fb: `B a`; then a rule at `B a`";
val _ = begin "V" [base] |> zero |> cmd "(saturated 2) f" |> made "K3 the saturated form" 2 |> cmd "fb" |> made "K3 the command at fb" 0 |> tops |> sets
  |> silent |> x "declare r2 [template]" |> said |> made "K3 the later rule: the first layer of fb, which the command handed over" 1 |> instances;

val _ = writeln "\nK4  the same from ML on the theory";
fun hand depth name fact st =
  let val thy = Toplevel.theory_of st in
    state_of (Context.theory_map (Template_Application.hand_fact {depth = SOME depth, name = SOME (name, 0), base = NONE} Forward_Walk.By_Hand
      (Global_Theory.get_thm thy fact)) thy)
  end;
val _ = begin "W" [base] |> zero |> hand (Forward_Walk.Saturated 2) "f" "f" |> made "K4 the saturated form" 2 |> hand Forward_Walk.First_Layer "fb" "fb" |> made "K4 fb handed over" 0 |> tops |> sets
  |> silent |> x "declare r2 [template]" |> said |> made "K4 the later rule: the first layer of fb" 1 |> instances;
val _ = summary ();
