(* zt4: a chain rule with the parameter of the locale at a fact without it: the fact arrives as it is, the argument and the instance do not.  The
   instance is made again where the locale is interpreted, and has its name under the fact after the end of the block, with and without a command
   in the locale.  The names in a proof are printed. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` md :: `nat => nat => bool` X :: `nat => nat => bool` Y :: `nat => nat => bool` a :: nat b :: nat zz :: nat"
  |> x "axiomatization where f: `A zz` and pl: `md r m ==> X r m` and pl2: `md r m ==> Y r m`" |> x "locale L = fixes m :: nat"
  |> x "lemma (in L) ca: `A r ==> md r m` sorry" |> finish;
fun ctxt_names st =
  let val ctxt = Toplevel.context_of st in
    Facts.dest_static false [Global_Theory.facts_of (Toplevel.theory_of st)] (Proof_Context.facts_of ctxt)
    |> filter (exists Tpl.is_instance o #2) |> List.app (fn (n, ths) => writeln ("      local " ^ n ^ " = " ^ commas (map (show ctxt) ths)));
    List.app (fn s => writeln ("      theory " ^ s)) (bound st); st
  end;
fun scen name c = label ("\n" ^ name ^ "   " ^ (if c = "" then "(no command in the locale)" else c)) #> (if c = "" then I else x c);
val forms = ["", "template_instantiation (in L) (saturated 9) f"];
fun T () = begin "T" [base] |> x "declare (in L) ca [template_chain]" |> x "declare pl [template]";
(*the block-only interpretation, the command in the block*)
fun one c = T () |> scen "block" c |> x "context begin" |> x "interpretation i: L a ." |> zero |> cmd "(saturated 9) f" |> ctxt_names |> x "end"
  |> expect ("block, after end " ^ c) [("f.pl", "X zz a")] |> ctxt_names;
val _ = List.app (fn c => (one c; ())) forms;
(*a proof that interprets it*)
fun two c = T () |> scen "proof" c |> x "notepad begin" |> x "interpret i: L a ." |> x "note f [apply_templates]" |> ctxt_names
  |> x "interpret j: L b ." |> x "note f [apply_templates]" |> ctxt_names;
val _ = List.app (fn c => (two c; ())) forms;
val _ = summary ();
