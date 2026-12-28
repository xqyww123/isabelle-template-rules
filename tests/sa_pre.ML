(*  Title:      tests/sa_pre.ML

What the bodies sa1 to sa4, sa6 to sa9, bk1, cb1, on1 and re1 share: the step of another package, that of Cpt5, inside a saturated application
and below a fact handed over with its first layer only.
On a theory the command applies the list of an instance once in its walk and five times by its note; in a named locale four times by its note.
*)

val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");

(*the rules of the second package, by their names in the theory*)
fun second_rules thy names = Cpt5.rules := map (fn a => (a, Global_Theory.get_thm thy a)) names;
fun anew st = (Cpt5.reset (); zero st);
(*the entries that the rules of the second package gave since the last call*)
fun puts name n st =
  let val m = ! Cpt5.put; val _ = Cpt5.put := 0 in
    writeln ("      " ^ nat m ^ " put by the second package" ^ (if m = n then "" else "      <<< expected: " ^ nat n));
    verdict (name ^ ": " ^ nat n ^ " put") (m = n); st
  end;
(*at which facts its steps began since the last call, each with the count and the limit*)
fun begins name expected st =
  let val steps = rev (! Cpt5.began); val _ = Cpt5.began := [] in
    writeln ("      began at " ^ commas steps ^ (if steps = expected then "" else "      <<< expected: " ^ commas expected));
    verdict (name ^ ": where the steps began") (steps = expected); st
  end;
(*what the theory records of a fact: the N of the saturated form, the limit of its stop*)
fun recorded name fact expected st =
  let
    val key = Tpl.key_of (Proof_Context.get_thm (Toplevel.context_of st) fact);
    val got =
      (case Forward_Walk.lookup_fact (Context.Theory (Toplevel.theory_of st)) key of
        SOME {saturated, stopped, ...} => (saturated, stopped)
      | NONE => (NONE, NONE));
    val print = @{make_string};
  in
    writeln ("      recorded of " ^ fact ^ " " ^ print got ^ (if got = expected then "" else "      <<< expected: " ^ print expected));
    verdict (name ^ ": the record") (got = expected); st
  end;
(*the facts that the second package has registered on the theory, and their number*)
fun known_on_theory st = Termtab.keys (Cpt5.Known.get (Context.Theory (Toplevel.theory_of st)));
fun registered st = commas (map (oneline o Syntax.string_of_term_global (Toplevel.theory_of st)) (known_on_theory st));
val number_registered = length o known_on_theory;
fun has_entries name n =
  equal (name ^ ": the number of entries of the second package") (nat o number_registered) (nat n);
fun templates names = x ("declare " ^ space_implode " " (map (fn a => a ^ " [template]") names));
