(* ix1: the index of the opened arguments, by which a rule that is declared later finds them.
   X: single cases; Y: random scenarios (ix_scen.ML), each operation run with the index and with one in which every rule finds every argument;
   without and with a way of fitting. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ix_scen.ML");
val _ = writeln "BODY";

fun record_of block st = Template_Record.record_in block (Context.Theory (Toplevel.theory_of st));
fun index_of block st = Item_Net.content (#index (#step (record_of block st)));
fun print_index st =
  let fun p t = oneline (Syntax.string_of_term_global (Toplevel.theory_of st) t) in
    index_of NONE st |> map (fn (key, ts) => p key ^ ": " ^ space_implode ", " (map p ts)) |> sort_strings |> space_implode "; "
  end;
(*the recorded arguments that a rule finds*)
fun found trigger st =
  let val thy = Toplevel.theory_of st in
    Template_Record.retrieve_arguments (record_of NONE st) (Logic.varify_global (Syntax.read_prop_global thy trigger))
    |> map (oneline o Syntax.string_of_term_global thy) |> sort_strings |> space_implode "; "
  end;
fun T () = begin "T" [scen] |> silent;

val _ = writeln "\nX   single cases";
(*an argument is in the index from the moment a walk at theory level reaches it, also where no rule fits it yet*)
val _ = T () |> cmd "f1 f2 f3" |> equal "X1 the terms with which the store is asked" print_index "A a: A a; A b & B a: A b, B a; ALL x. C x: C ?x"
  |> equal "X1 found for A" (found "A x") "A a; A b & B a" |> equal "X1 found for A b" (found "A b") "A b & B a" |> equal "X1 found for C" (found "C (s x)") "ALL x. C x" |> equal "X1 found for D" (found "D x") "";
(*below a saturated fact every argument*)
val _ = T () |> x "declare c1 [template_chain] c2 [template_chain]" |> cmd "(saturated 9) f1" |> equal "X2 a saturated fact" print_index "A a: A a; B a: B a; C (s a): C (s a)";
(*a change of the table of dest rules: the parts of now*)
val _ = T () |> cmd "f4 f5" |> equal "X3 before" print_index "D a: D a; E b: E b" |> x "declare d2 [template_argument_dest]" |> equal "X3 a dest rule" print_index "D a: D a; E b: B b, C b"
  |> x "declare d2 [template_argument_dest del]" |> equal "X3 taken away" print_index "D a: D a; E b: E b" |> clean "X3";
(*a merge at which a parent lacks a dest rule, in both orders*)
val a = begin "A" [scen] |> cmd "f5 f1" |> finish;
val b = begin "B" [scen] |> x "declare d2 [template_argument_dest]" |> cmd "f5 f4" |> finish;
val merged_index = "A a: A a; D a: D a; E b: B b, C b";
val _ = begin "M1" [a, b] |> equal "X4 a merge" print_index merged_index; val _ = begin "M2" [b, a] |> equal "X4 the other order" print_index merged_index;
(*at the limit 1 one dest step takes `A b & B a` apart, so the fact is recorded as any other.  The case of an argument beyond the limit is X5': a fact
  that is beyond it at its first hand-over is not recorded*)
val _ = T () |> x "declare [[template_argument_dest_limit = 1]]" |> cmd "f2" |> x "declare [[template_argument_dest_limit = 100]]" |> silent |> x "declare r2 [template]" |> made "X5 the limit raised" 1 |> clean "X5";
(*the same where a dest rule is declared while the limit lets nothing be taken apart: at 100 E b has the parts B b and A b*)
val _ = T () |> x "declare d2 [template_argument_dest]" |> cmd "f5" |> x "declare [[template_argument_dest_limit = 1]]" |> x "declare c3 [template_argument_dest]" |> x "declare [[template_argument_dest_limit = 100]]"
  |> silent |> x "declare r1 [template]" |> made "X5' a dest rule in between" 1 |> clean "X5'";
(*a block's arguments stand in the block's own index*)
val _ = T () |> x "concept_block K begin template_instantiation ax end" |> equal "X6 the theory's" print_index "" |> check "X6 the block's" (fn st => map #1 (index_of (SOME ("concept", "K")) st) |> length |> curry (op =) 1)
  |> silent |> x "declare r1 [template]" |> made "X6 a rule finds it" 1 |> clean "X6";

(* random scenarios *)

val _ = writeln "\nY   random scenarios";
val blocks_of = map #1 o Template_Record.block_records;
fun all_keys block context = Termtab.map (K (K ())) (#reached (#walk (Template_Record.record_in block context)));
fun on_blocks f st =
  let val context = Context.Theory (Toplevel.theory_of st)
  in state_of (Context.the_theory (fold (fn block => fn context => f block (all_keys block context) context) (NONE :: map SOME (blocks_of context)) context)) end;
(*the index in which every rule finds every argument; the index computed anew*)
val blind = on_blocks (fn block => fn keys => Template_Record.renew_index block (Termtab.map (K (K [Var (("A", 0), propT)])) keys));
val anew = on_blocks Template_Application.renew_index;
(*every argument reached has an entry: the terms of now, or a term that every rule finds.  Where the dest limit now stops the
  taking apart, which finds nothing, other terms may stand until a change of the table (X5')*)
fun is_right st =
  let
    val eq = eq_set (op aconv);
    fun is_every ts = eq (ts, [Var (("A", 0), propT)]);
    fun right new (key, ts) =
      is_every ts orelse (case AList.lookup (op aconv) new key of SOME ts' => is_every ts' orelse eq (ts, ts') | NONE => false);
    fun right_in block =
      let val index = index_of block st in
        forall (right (index_of block (anew st))) index andalso
        length index = Termtab.size (all_keys block (Context.Theory (Toplevel.theory_of st)))
      end;
  in forall right_in (NONE :: map SOME (blocks_of (Context.Theory (Toplevel.theory_of st)))) end;

val differing = Unsynchronized.ref ([]: string list); val wrong = Unsynchronized.ref ([]: string list);
val operations_run = Unsynchronized.ref 0; val completed = Unsynchronized.ref 0;
fun note_down r text = Unsynchronized.change r (cons text);
fun step text (st, st') =
  let
    val (r, st1) = outcome (operate text st);
    val (r', st1') = outcome (operate text (blind st'));
    val _ = operations_run := ! operations_run + 1;
    val _ = if String.isPrefix "declare" text andalso #5 r > 0 then completed := ! completed + 1 else ();
    val _ = if r = r' then () else note_down differing text;
    val _ = if is_right st1 then () else note_down wrong text;
  in (st1, st1') end;
fun scenario ops sts = fold step ops sts;
fun started name (parents, parents') = (begin name parents, begin name parents');
fun ended (st, st') = (finish st, finish (blind st'));
fun begun name parents =
  let val sts as (st, st') = started name parents in
    if apply2 bound sts |> op = andalso apply2 given_of sts |> op = then () else note_down differing ("the beginning of " ^ name);
    if is_right st then () else note_down wrong ("the beginning of " ^ name); sts
  end;
fun report name st =
 (writeln ("      " ^ nat (! operations_run) ^ " operations, " ^ nat (! completed) ^ " declarations at which something was due");
  List.app (writeln o prefix "      differs: ") (! differing); List.app (writeln o prefix "      index: ") (! wrong);
  verdict (name ^ ": the completion makes what it makes when it goes through all") (null (! differing));
  verdict (name ^ ": the index has the terms of now") (null (! wrong));
  verdict (name ^ ": the scenarios have completions") (! completed > 0);
  differing := []; wrong := []; operations_run := 0; completed := 0; st);
fun on_one_theory name scen n =
 (List.app (fn i => ignore (scenario (operations 14) (started ("S" ^ nat i) ([scen], [scen])))) (1 upto n);
  report name ());
fun with_merges name scen n =
 (List.app (fn i =>
    let
      val (a, a') = scenario (operations 8) (started ("A" ^ nat i) ([scen], [scen])) |> ended;
      val (b, b') = scenario (operations 8) (started ("B" ^ nat i) ([scen], [scen])) |> ended;
      val late = operations 5;
      val (m, m') = begun ("M" ^ nat i) ([a, b], [a', b']) |> scenario late |> ended;
      val _ = begun ("N" ^ nat i) ([b, a], [b', a']) |> scenario late;
    in ignore (begun ("O" ^ nat i) ([b, m], [b', m']) |> scenario (operations 3)) end) (1 upto n);
  report name ());
val _ = seed := 7;
val _ = on_one_theory "Y1 on one theory" scen 40;
val _ = with_merges "Y2 with merges" scen 30;

(*the same with a way of fitting: the index has what it gives for the rules that are declared later*)
val scen_way = begin "Scen_Way" [scen] |> axioms ["w1: `A x ==> D (s x)`", "w2: `B x ==> F (s x)`", "w3: `C x ==> A (s x)`", "w4: `E x ==> C (s (s x))`", "r8: `F x ==> R 8 x`", "r9: `D x ==> R 9 x`"]
  |> (fn st =>
      let
        val thy = Toplevel.theory_of st;
        val ways = map (Global_Theory.get_thm thy) ["w1", "w2", "w3", "w4"];
        fun predicate t = head_of (HOLogic.dest_Trueprop t);
        fun way _ part = filter (fn rule => predicate (Thm.major_prem_of rule) aconv predicate (Thm.concl_of part)) ways;
      in state_of (Context.theory_map (Concept.add_fitting 0 way) thy) end)
  |> x "declare r8 [template]" |> finish;
val _ = begin "T" [scen_way] |> silent |> cmd "f1 f3" |> equal "Y0 the terms with a way of fitting" print_index "A a: A a, D (s a); ALL x. C x: C ?x, A (s ?x1)" |> silent |> x "declare r9 [template]" |> made "Y0 a rule finds it" 1 |> clean "Y0";
val _ = on_one_theory "Y3 with a way of fitting, on one theory" scen_way 20;
val _ = with_merges "Y4 with a way of fitting and merges" scen_way 15;
val _ = summary ();
