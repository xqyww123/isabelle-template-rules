(*  Title:      tests/pre.ML

What most bodies share on top of common.ML.  In the texts a backquote stands for a quote.
*)

val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val nat = string_of_int;
val bq = String.translate (fn #"`" => "\"" | c => str c);
fun x text = exec (bq text);
fun ok name text = passes name (bq text);
fun no name msg text = fails_with name msg (bq text);
fun quiet text st = (case try_exec (bq text) st of (NONE, st') => st' | (SOME e, _) => error (text ^ ": " ^ e));
fun cmd s = exec ("template_instantiation " ^ s);
(*the instances made since the last call, against the expected number*)
fun made name n st =
  let val m = ! Tpl.made; val _ = Tpl.reset () in
    writeln ("      " ^ nat m ^ " made" ^ (if m = n then "" else "      <<< expected: " ^ nat n));
    verdict (name ^ ": " ^ nat n ^ " made") (m = n); st end;
fun zero st = (Tpl.reset (); st);
fun said name ps st =
  let val ws = rev (! Walk_Log.warnings) in
    writeln ("      said: " ^ (if null ws then "nothing" else space_implode " | " ws));
    verdict name (length ws = length ps andalso forall (fn p => exists (String.isSubstring p) ws) ps); st end;
(*the rules of the context at hand and of the theory: the lists; the propositions*)
fun rules_in context = Tpl.rules_of context |> map (fn r => (if #trigger r = 1 then "" else nat (#trigger r) ^ ": ") ^
  show (Context.proof_of context) (Thm.transfer'' context (#th r)));
fun here st = space_implode "; " (rules_in (Context.Proof (Toplevel.context_of st)));
fun on_thy st = space_implode "; " (rules_in (Context.Theory (Toplevel.theory_of st)));
fun src_text (src: Token.src) = space_implode " " (Long_Name.base_name (#1 (Token.name_of_src src)) :: map Token.content_of (Token.args_of_src src));
fun lists_in context = Tpl.rules_of context |> map (fn r => "[" ^ commas (map src_text (#list r)) ^ "]" ^
  (case #chain r of NONE => "" | SOME {bang, qualifier} => (if bang then "!" else " chain") ^ (if qualifier = "" then "" else " " ^ qualifier)));
fun lists_here st = commas (lists_in (Context.Proof (Toplevel.context_of st)));
fun lists_thy st = commas (lists_in (Context.Theory (Toplevel.theory_of st)));
(*the propositions that the rules have given on the theory, by rule; the same without repetition*)
fun given_of st =
  let val thy = Toplevel.theory_of st in
    Tpl.given (Context.Theory thy) |> map (oneline o Syntax.string_of_term_global thy) |> sort_strings
  end;
val props_of = commas o sort_distinct string_ord o given_of;
(*every instance bound on the theory, with its name*)
fun bound st =
  let val ctxt = Toplevel.context_of st in
    Facts.dest_static false [] (Global_Theory.facts_of (Toplevel.theory_of st)) |> filter (exists Tpl.is_instance o #2)
    |> maps (fn (n, ths) => map (fn th => n ^ ": " ^ show ctxt th) ths) |> sort_strings
  end;
fun perms [] = [[]]
  | perms xs = maps (fn x => map (cons x) (perms (remove (op =) x xs))) xs;
fun dec n a = "declare " ^ n ^ " [" ^ a ^ "]";
val probe = Theory.end_theory (Context.the_global_context ());
val _ = Theory.setup I;
