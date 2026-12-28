(* nb1: the names of instances and the record, in blocks.
   A: a name that a block binds in its own context alone is in the record of that block alone.
   B: an instance made again gets no second name where a name holds it up to the names of its variables.
   C: the command after a hand-over in the header that left a rule out: the name goes to the command's instance. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val count = Unsynchronized.ref 0;
fun T () = (count := ! count + 1; begin ("T" ^ nat (! count)) [probe] |> x "declare [[quick_and_dirty]]"
  |> x "consts P :: `nat => bool` Q :: `nat => bool` S :: `nat => nat => nat => bool` R2 :: `nat => nat => bool` A :: `nat => bool` f :: `nat => nat` a :: nat"
  |> axioms ["rq: `P x ==> Q x`", "rs: `R2 x z ==> S x z y`", "ch: `P x ==> P (f x)`", "r2p: `R2 x y ==> P x`"]);
(*with the indexes of the schematic variables set to zero*)
fun expect0 name rows st =
  let
    val ctxt = Toplevel.context_of st;
    fun reads0 n =
      (case try (Proof_Context.get_thms ctxt) n of
        SOME ths => commas (map (show ctxt o Drule.zero_var_indexes) ths)
      | NONE => undef);
    val _ = rows |> List.app (fn (n, e) =>
      writeln ("      " ^ n ^ " reads " ^ reads0 n ^ (if reads0 n = e then "" else "      <<< expected: " ^ e)));
  in verdict name (forall (fn (n, e) => reads0 n = e) rows); st end;
(*the names that the theory's record has under the fact, each with what it was given to*)
fun recorded fact st =
  let
    val ctxt = Toplevel.context_of st;
    val {step = {names, ...}, ...} = Template_Rules.record_of (Context.Theory (Toplevel.theory_of st));
  in
    Template_Record.Named.dest names
    |> maps (fn (((a, _), _), names) =>
        if a = fact then Template_Record.dest_names names else [])
    |> map (fn (name, prop) => name ^ ": " ^ oneline (Syntax.string_of_term (Config.put show_markup false ctxt) prop))
    |> sort_strings |> space_implode " | "
  end;

val two_blocks = x "declare rq [template]" #> x "lemma fa: `P a` sorry"
  #> x "context fixes n assumes h: `A n` begin" #> cmd "fa" #> x "end"
  #> x "context fixes m :: nat begin" #> cmd "fa" #> expect "A1 in the second block" [("fa.rq", "Q a"), ("fa.rq'", "Q a")] #> x "end";
val _ = T () |> label "\nA  the command at a fact of the theory in a block with an assumption, then in a block that only fixes" |> two_blocks
  |> expect "A2 on the theory" [("fa.rq", "A ?n ==> Q a"), ("fa.rq'", "Q a")]
  |> equal "A3 the record of the theory" (recorded "fa") "T1.rq': Q a"
  |> label "    a third block, with a further instance at the fact" |> x "context fixes k :: nat begin" |> x "lemmas chk [template_chain] = ch" |> cmd "(saturated 6) fa"
  |> expect "A4 in the third block" [("fa.rq", "Q (f a)"), ("fa.rq'", "Q a"), ("fa.rq'1", "Q (f a)")] |> x "end"
  |> expect "A5 on the theory" [("fa.rq", "A ?n ==> Q a"), ("fa.rq'", "Q a"), ("fa.rq'1", "Q (f a)")];
val _ = T () |> label "\n   the same, then a proof with a further instance" |> two_blocks
  |> x "notepad begin" |> x "note ch [template_chain]" |> x "note fa [apply_templates (limit 3)]"
  |> expect "A6 in the proof" [("fa.rq", "Q (f a)"), ("fa.rq'", "Q a"), ("fa.rq'1", undef)] |> x "end";

val _ = T () |> label "\nB  a fact of a block that fixes its variable, the command there and again on the theory" |> x "declare rq [template]"
  |> x "context fixes n :: nat begin" |> x "lemma fb: `P n` sorry" |> cmd "fb" |> x "end" |> expect0 "B1 after the block" [("fb", "P ?n"), ("fb.rq", "Q ?n")]
  |> zero |> cmd "fb" |> made "B2 made again" 1 |> expect0 "B2 no second name" [("fb.rq", "Q ?n"), ("fb.rq'", undef)];
val _ = T () |> label "\n   two variables" |> x "declare rs [template]"
  |> x "context fixes b c :: nat begin" |> x "lemma fb: `R2 b (Suc c)` sorry" |> cmd "fb" |> x "end"
  |> cmd "fb" |> expect0 "B3" [("fb.rs", "S ?b (Suc ?c) ?y"), ("fb.rs'", undef)];
val _ = T () |> label "\n   a locale with the command, interpreted for a variable, the command at the interpreted fact" |> x "declare rq [template]"
  |> x "locale L = fixes n :: nat assumes p: `P n`" |> x "template_instantiation (in L) p" |> x "interpretation i: L w for w sorry"
  |> expect0 "B4 the interpretation" [("i.p", "P ?w"), ("i.p.rq", "Q ?w")] |> cmd "i.p" |> expect0 "B5 no second name" [("i.p.rq", "Q ?w"), ("i.p.rq'", undef)];

fun U () = T () |> x "declare rq [template] r2p [template_chain]";
val _ = U () |> label "\nC  a hand-over in the header by the form with ?, which leaves rq out at P ?z; then the command"
  |> x "context fixes b assumes h [apply_templates?]: `ALL z. P z & R2 (f z) b` begin" |> expect0 "C1 the header" [("h.rq", "Q (f ?x)"), ("h.rq'", undef)]
  |> cmd "h" |> expect0 "C2 the command" [("h.rq", "Q ?x"), ("h.rq'", undef)] |> x "end"
  |> expect0 "C3 on the theory" [("h.rq", "ALL z. P z & R2 (f z) ?b ==> Q ?x"), ("h.rq'", undef)];
val _ = U () |> label "\n   by hand in the header: the two forms agree"
  |> x "context fixes b assumes h [apply_templates]: `ALL z. P z & R2 (f z) b` begin" |> expect0 "C4 the header" [("h.rq", "Q ?x"), ("h.rq'", "Q (f ?x)")]
  |> cmd "h" |> expect0 "C5 the command" [("h.rq", "Q ?x"), ("h.rq'", "Q (f ?x)")] |> x "end";
val _ = U () |> label "\n   the saturated command after ?"
  |> x "context fixes b assumes h [apply_templates?]: `ALL z. P z & R2 (f z) b` begin"
  |> cmd "(saturated) h" |> expect0 "C6" [("h.rq", "Q ?x"), ("h.rq'", "Q (f ?x)")] |> x "end";
val _ = U () |> label "\n   in a proof: ? and then by hand"
  |> x "notepad begin fix b assume h [apply_templates?]: `ALL z. P z & R2 (f z) b`" |> x "note h [apply_templates]"
  |> expect0 "C7" [("h.rq", "Q (f ?x)"), ("h.rq'", "Q ?x")] |> x "end";
val _ = summary ();
