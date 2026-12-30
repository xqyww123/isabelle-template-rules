(* vn1: a theorem with other names for its schematic variables is the same theorem where a name is asked for.
   A: two rules with one name, as the copies of one law at two sites, whose instances at one fact differ in the name of a variable: one name.
   Q: another theorem of that name between the two.  M: two theories.  T: the name of a type variable.
   P: two facts under one name handed over together.  S: one theorem with two trigger premises.
   U: facts of the user that differ in the name of a variable stay two arguments, each with its instances. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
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
(*the names that the record of the context has under the fact, each with what it was given to*)
fun recorded fact st =
  let
    val ctxt = Toplevel.context_of st;
    val {step = {names, ...}, ...} = Template_Rules.record_of (Context.Proof ctxt);
  in
    Template_Record.Named.dest names
    |> maps (fn (((a, _), _), names) => if a = fact then Template_Record.dest_names names else [])
    |> map (fn (name, prop) => name ^ ": " ^ oneline (Syntax.string_of_term (Config.put show_markup false ctxt) prop))
    |> sort_strings |> space_implode " | "
  end;
(*the simp rules of the context that rewrite the conclusion of the named theorem, up to the names of variables*)
fun simp_rules n st =
  let
    val ctxt = Toplevel.context_of st;
    val prop = HOLogic.dest_Trueprop (Thm.concl_of (Proof_Context.get_thm ctxt n));
    fun rewrites (_, th) =
      (case try Logic.dest_equals (Thm.concl_of th) of
        SOME (lhs, _) => Pattern.equiv (Proof_Context.theory_of ctxt) (lhs, prop)
      | NONE => false);
  in nat (length (filter rewrites (Simplifier.dest_simps (simpset_of ctxt)))) end;
fun arguments st = nat (length (Tpl.opened (Context.Proof (Toplevel.context_of st))));

val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts SG :: `nat => bool` NM :: `nat => bool` M :: `nat => nat => bool` W :: `nat => nat => bool` W2 :: `nat => nat => bool` c :: nat d :: nat"
  |> x "consts P2 :: `nat => bool` Q2 :: `nat => bool` T :: `'a => nat => bool` A1 :: `nat => bool` D0 :: bool f :: `nat => nat`"
  |> axioms ["nsg: `NM x ==> SG x`", "ca: `SG H ==> M x Ha ==> W x H`", "cb: `NM N ==> M x H ==> W x N`", "cc: `NM N ==> W2 x N`",
      "kn: `NM c`", "rq: `P2 u ==> Q2 u`", "pa: `P2 (f x)`", "pb: `P2 (f y)`", "pc: `P2 c`", "pd: `P2 c`", "sy: `A1 x ==> A1 y ==> D0`", "ka: `A1 c`"]
  |> axioms ["ta: `SG H ==> T (z::'a) H`"] |> axioms ["tb: `NM N ==> T (z::'b) N`"] |> clean "the base" |> finish;
(*theorems registered under the one name monoid.mem, as concept registers the copies of one law at its sites*)
fun copies list names st =
  let
    val thy = Toplevel.theory_of st;
    val list' = map (fn a => Attrib.check_src (Proof_Context.init_global thy) (Token.make_src (a, Position.none) [])) list;
    fun add name =
      Template_Rules.add_rule
        {binding = Binding.qualify false "monoid" (Binding.name "mem"), trigger = 1, chain = NONE, list = list'}
        (Global_Theory.get_thm thy name);
  in writeln ("> registered as monoid.mem: " ^ commas names); state_of (Context.theory_of (fold add names (Context.Theory thy))) end;
val chain = x "declare nsg [template_chain!]";
val at_normal = "M ?x ?H ==> W ?x c"; val at_subgroup = "M ?x ?Ha ==> W ?x c";
fun T name = begin "T" [base] |> label ("\n" ^ name) |> chain |> copies ["simp"] ["ca", "cb"] |> zero;

val _ = writeln "\nA  two rules of one name; the fact reaches the second through a chain rule with !";
val _ = T "A1 on a theory" |> x "template_instantiation kn" |> made "A1" 3
  |> expect0 "A1 one name" [("kn.monoid.mem", at_normal), ("kn.monoid.mem'", undef), ("kn.nsg", "SG c")]
  |> equal "A1 the record has the name with both" (recorded "kn") ("Base.nsg: SG c | monoid.mem: " ^ at_normal ^ " | monoid.mem: " ^ at_subgroup)
  |> equal "A1 the second is made and its list applied: the simp rules" (simp_rules "kn.monoid.mem") "2"
  |> ok "A1 where, by the name of the rule that gave the instance" "lemmas w = kn.monoid.mem[where H = d]"
  |> zero |> x "template_instantiation kn" |> made "A1 again" 0 |> clean "A1";
val _ = begin "T" [base] |> label "\nA2 the command first: the completion makes them in the order of the registrations" |> zero |> x "template_instantiation kn" |> chain
  |> copies ["simp"] ["ca"] |> copies ["simp"] ["cb"] |> made "A2" 3 |> expect0 "A2 one name" [("kn.monoid.mem", at_subgroup), ("kn.monoid.mem'", undef)] |> clean "A2";
val _ = T "A3 in a proof" |> x "notepad begin" |> x "note kn [apply_templates]" |> made "A3" 3
  |> expect0 "A3 one name" [("kn.monoid.mem", at_normal), ("kn.monoid.mem'", undef)] |> x "note kn [apply_templates]" |> made "A3 again" 0 |> x "end" |> clean "A3";
val _ = T "A4 in a block with an assumption, and after it" |> x "context fixes n :: nat assumes h: `NM n` begin" |> x "template_instantiation h" |> made "A4" 3
  |> expect0 "A4 in the block" [("h.monoid.mem", "M ?x ?H ==> W ?x n"), ("h.monoid.mem'", undef)] |> x "end"
  |> expect0 "A4 after the block" [("h.monoid.mem", "[| NM ?n; M ?x ?H |] ==> W ?x ?n"), ("h.monoid.mem'", undef)] |> clean "A4";
val _ = T "A5 in a locale, at its interpretation, the command at the interpreted fact" |> x "locale L = fixes n :: nat assumes h: `NM n`" |> x "template_instantiation (in L) h" |> made "A5" 3
  |> x "interpretation i: L c by unfold_locales (rule kn)" |> expect0 "A5 the interpretation" [("i.h.monoid.mem", at_normal), ("i.h.monoid.mem'", undef)]
  |> zero |> x "template_instantiation i.h" |> expect0 "A5 the command" [("i.h.monoid.mem", at_normal), ("i.h.monoid.mem'", undef)] |> clean "A5";

val _ = writeln "\nQ  another theorem of that name between the two takes the next name; the third finds the first";
val _ = begin "T" [base] |> chain |> copies [] ["ca", "cb", "cc"] |> zero |> x "template_instantiation kn" |> made "Q1" 4
  |> expect0 "Q1" [("kn.monoid.mem", at_normal), ("kn.monoid.mem'", "W2 ?x c"), ("kn.monoid.mem'1", undef)] |> clean "Q1";
val _ = begin "T" [base] |> chain |> copies [] ["ca", "cc", "cb"] |> zero |> x "notepad begin" |> x "note kn [apply_templates]" |> made "Q2" 4
  |> expect0 "Q2 the other order, in a proof" [("kn.monoid.mem", "W2 ?x c"), ("kn.monoid.mem'", at_normal), ("kn.monoid.mem'1", undef)] |> x "end" |> clean "Q2";

val _ = writeln "\nM  two theories, each with one of the rules and the command; each with one of the rules, the command in the theory that imports both";
val ma = begin "MA" [base] |> copies ["simp"] ["cb"] |> x "template_instantiation kn" |> finish;
val mb = begin "MB" [base] |> chain |> copies ["simp"] ["ca"] |> x "template_instantiation kn" |> finish;
fun merged name parents =
  begin name parents |> zero |> expect_names (name ^ " each parent's name") "monoid.mem" ["MA.kn.monoid.mem", "MB.kn.monoid.mem"]
  |> x "template_instantiation kn" |> made (name ^ " the command again") 0 |> expect0 (name ^ " no second name") [("kn.monoid.mem'", undef)] |> clean name;
val _ = merged "M1" [ma, mb];
val _ = merged "M2" [mb, ma];
val na = begin "NA" [base] |> copies ["simp"] ["cb"] |> finish;
val nb = begin "NB" [base] |> chain |> copies ["simp"] ["ca"] |> finish;
fun merging name parents =
  begin name parents |> zero |> x "template_instantiation kn" |> made name 3
  |> expect0 name [("kn.monoid.mem", at_normal), ("kn.monoid.mem'", undef)] |> clean name;
val _ = merging "M3" [na, nb];
val _ = merging "M4" [nb, na];

val _ = writeln "\nT  the instances differ in the name of a type variable";
val _ = begin "T" [base] |> chain |> copies [] ["ta", "tb"] |> zero |> x "declare [[show_types]]" |> x "template_instantiation kn" |> made "T1" 3
  |> expect0 "T1 one name" [("kn.monoid.mem", "T (?z::?'b) c"), ("kn.monoid.mem'", undef)] |> clean "T1";

val _ = writeln "\nP  in a proof, two facts under the name h handed over together, whose instances differ in the name of a variable";
val _ = begin "T" [base] |> x "declare rq [template]" |> x "notepad begin" |> zero
  |> (fn st =>
      let
        val ctxt = Toplevel.context_of st;
        val hand = Tpl.hand Walk.By_Hand (SOME "h") o Proof_Context.get_thm ctxt;
        val ctxt' = Context.proof_map (Walk.together (hand "pa" #> hand "pb")) ctxt;
        fun reads n =
          (case try (Proof_Context.get_thms ctxt') n of SOME ths => commas (map (show ctxt' o Drule.zero_var_indexes) ths) | NONE => undef);
        val got = [("h.rq", reads "h.rq"), ("h.rq'", reads "h.rq'")];
        val _ = List.app (fn (n, r) => writeln ("      " ^ n ^ " reads " ^ r)) got;
        val _ = verdict "P1 the later takes no name" (got = [("h.rq", "Q2 (f ?x)"), ("h.rq'", undef)]);
      in st end) |> made "P1" 2 |> clean "P1";

val _ = writeln "\nS  one theorem with two trigger premises";
val _ = begin "T" [base] |> x "declare sy [template on `A1 x`, template on `A1 y`]" |> zero |> x "template_instantiation ka" |> made "S1" 2
  |> expect0 "S1 one name" [("ka.sy", "A1 ?y ==> D0"), ("ka.sy'", undef)] |> clean "S1";

val _ = writeln "\nU  facts of the user: another name for a variable is another argument; the same proposition is the same argument";
val _ = begin "T" [base] |> x "declare rq [template [simp]]" |> zero |> x "template_instantiation pa pb" |> made "U1" 2
  |> expect0 "U1 each fact has its instance" [("pa.rq", "Q2 (f ?x)"), ("pb.rq", "Q2 (f ?y)")] |> equal "U1 two arguments" arguments "2"
  |> equal "U1 the simp rules" (simp_rules "pa.rq") "2"
  |> zero |> x "template_instantiation pc pd" |> made "U2 stated twice" 1 |> expect0 "U2 stated twice" [("pc.rq", "Q2 c"), ("pd.rq", undef)] |> clean "U";
val _ = summary ();
