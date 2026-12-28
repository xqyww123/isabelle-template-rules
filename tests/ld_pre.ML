(*  Title:      tests/ld_pre.ML

What the bodies on the loop detection share: the warning of a loop, word for word, and that of a
walk that stops at its limit, in a proof (limit_text) and on a theory and at the command (limit_text').
*)

val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
(*a block: the first fact, the steps, the round in general*)
fun loop_text fact blocks =
  let
    val n = length blocks;
    fun block (start, steps, (a, b)) =
      ["  the round:", "    " ^ start] @ map (fn (rule, prop) => "    by " ^ rule ^ ": " ^ prop) steps @
      ["  in general: " ^ quote a ^ " becomes " ^ quote b];
  in
    oneline (cat_lines
      (["The template application to the following fact", "  " ^ quote fact,
        if n = 1 then "stopped a loop of rules after one round: repeated, the round below would make larger and larger facts without end"
        else "stopped loops of rules after one round, at " ^ nat n ^ " places: repeated, each round below would make larger and larger facts without end"] @
       maps block blocks))
  end;
fun stop_text way fact n =
  "Failed to complete the forward application to the following fact   \"" ^ fact ^ "\" because it exceeds the limit " ^ nat n ^
  "; the facts made up to the limit are kept. Use " ^ way ^ " to raise the limit";
val limit_text = stop_text "apply_templates (limit N)";
val limit_text' = stop_text "declare [[forward_app_limit = N]]";
(*all that was said since the last call of zero, word for word*)
fun says name texts st =
  let val ws = rev (! Walk_Log.warnings) in
    writeln ("      said: " ^ (if null ws then "nothing" else space_implode "\n            " ws));
    if ws = texts then () else writeln ("      <<< expected: " ^ (if null texts then "nothing" else space_implode "\n            " texts));
    verdict name (ws = texts); st
  end;
(*the number of instances and what was said; both are begun anew*)
fun gives name n texts = says (name ^ ": what is said") texts #> made name n;
fun in_proof text = x ("lemma " ^ text ^ " shows True") #> x "proof -";
fun limit n = x ("declare [[forward_app_limit = " ^ nat n ^ "]]");
fun axioms specs = x ("axiomatization where " ^ space_implode " and " specs);
