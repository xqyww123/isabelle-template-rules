(* pr1: the command print_template_rules: each rule as the attribute that declares it, with its trigger premise as the pattern; then the dest rules.
   The qualifier and the names of the attributes stand in quotes, as Isabelle prints a binding and the source of an attribute. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
fun begin name parents = J.begin name parents |> x "declare [[quick_and_dirty = true]]";
fun T () = begin "Hol" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` R :: `nat => bool` S :: `nat => nat => bool` c :: nat d :: nat f :: `nat => nat`"
  |> x "axiomatization where pq: `P x ==> Q x` and pr: `P x ==> R x` and pc: `P c` and pd: `P d` and qs: `Q x ==> S x y`";
fun content s = XML.content_of (YXML.parse_body s);
fun printed st =
  let
    val lines = Unsynchronized.ref ([]: string list); val writeln_fn = ! Private_Output.writeln_fn;
    val _ = Private_Output.writeln_fn := (fn ss => Unsynchronized.change lines (fn ls => ls @ split_lines (content (implode ss))));
    val _ = x "print_template_rules" st;
    val _ = Private_Output.writeln_fn := writeln_fn;
  in filter_out (String.isPrefix "> ") (! lines) end;
fun prints name expected st =
  let val lines = printed st; val ok = lines = expected in
    List.app (fn l => writeln ("      " ^ l)) lines;
    if ok then () else (writeln "      <<< expected:"; List.app (fn l => writeln ("      " ^ l)) expected);
    verdict name ok; st
  end;
val dest =
  ["template dest rules:", "  ?P & ?Q ==> ?P", "  ?P & ?Q ==> ?Q", "  ALL x. ?P x ==> ?P ?x",
   "  [| ?P --> ?Q; ?P |] ==> ?Q", "  [| ALL x:?A. ?P x; ?x : ?A |] ==> ?P ?x"];

val _ = writeln "\nA  no rule";
val _ = T () |> prints "A no rule" ("template rules:" :: dest);

val _ = writeln "\nB  a chain rule, one with `!` and a qualifier, two rules of one theorem, a rule without a name, a dest rule of the user's; then a deletion";
val _ = T ()
  |> x "declare pq [template_chain] qs [template_chain! k.l on `Q _` [intro]]"
  |> x "lemma tw [template on `S x y` [simp], template [where y = c, simp]]: `P x ==> S x y ==> R (f y)` sorry"
  |> x "lemma [template]: `P x ==> S x x` sorry"
  |> x "lemma dst [template_argument_dest]: `R x ==> x = x & Q x` sorry"
  |> prints "B the rules"
     (["template rules:",
       "  pq [template_chain on \"P ?x\"]: P ?x ==> Q ?x",
       "  qs [template_chain! \"k.l\" on \"Q ?x\" [\"HOL.intro\"]]: Q ?x ==> S ?x ?y",
       "  tw [template on \"S ?x ?y\" [\"simp\"]]: [| P ?x; S ?x ?y |] ==> R (f ?y)",
       "  tw [template on \"P ?x\" [\"where\" y = c, \"simp\"]]:",
       "    [| P ?x; S ?x ?y |] ==> R (f ?y)",
       "  [template on \"P ?x\"]: P ?x ==> S ?x ?x"] @ dest @ ["  R ?x ==> ?x = ?x & Q ?x"])
  |> x "declare tw [template del]"
  |> prints "B after the deletion"
     (["template rules:",
       "  pq [template_chain on \"P ?x\"]: P ?x ==> Q ?x",
       "  qs [template_chain! \"k.l\" on \"Q ?x\" [\"HOL.intro\"]]: Q ?x ==> S ?x ?y",
       "  [template on \"P ?x\"]: P ?x ==> S ?x ?x"] @ dest @ ["  R ?x ==> ?x = ?x & Q ?x"]);

val _ = writeln "\nC  in a block with an assumption that is the trigger premise of a rule declared there: it is a premise of the rule as the block has it; after `end` the theory has the exported rule";
val _ = T ()
  |> x "context fixes n assumes h: `P n` begin"
  |> x "lemma a [template on `P n` [simp]]: `S n y ==> Q y` sorry"
  |> prints "C in the block" (["template rules:", "  a [template on \"P n\" [\"simp\"]]: [| S n ?y; P n |] ==> Q ?y"] @ dest)
  |> x "end"
  |> prints "C after end" (["template rules:", "  a [template on \"P ?n\" [\"simp\"]]: [| P ?n; S ?n ?y |] ==> Q ?y"] @ dest);

val _ = writeln "\nD  what is printed can be written: the printed premise selects it, also one with a parameter and an assumption";
val _ = T ()
  |> x "lemma tw [template on `S ?x ?y`]: `P x ==> S x y ==> R (f y)` sorry"
  |> prints "D" (["template rules:", "  tw [template on \"S ?x ?y\"]: [| P ?x; S ?x ?y |] ==> R (f ?y)"] @ dest);
fun nested pattern text =
  T () |> x ("lemma al [template on `" ^ pattern ^ "`]: `Q y ==> (!!x. P x ==> S x y) ==> R y` sorry")
  |> prints text (["template rules:", "  al [template on \"!!x. P x ==> S x ?y\"]:", "    [| Q ?y; !!x. P x ==> S x ?y |] ==> R ?y"] @ dest);
val _ = nested "S _ _" "D selected by its conclusion";
val _ = nested "!!x. P x ==> S x ?y" "D as printed";
val _ = writeln "\nE  in a proof: the rules of the proof context";
val _ = T () |> x "declare pq [template]"
  |> x "lemma `P c ==> R c` proof -" |> x "note pr [template [simp]]"
  |> prints "E" (["template rules:", "  pq [template on \"P ?x\"]: P ?x ==> Q ?x", "  pr [template on \"P ?x\" [\"simp\"]]: P ?x ==> R ?x"] @ dest);
val _ = clean "every command" (begin "E" [probe]);
val _ = summary ();
