(* s20: the pattern of a lemma in a context with `defines` and in inductive commands; an assumption that is not in HHF normal form *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "consts A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` c0 :: nat" |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]"; val out = x "end";
val none = "fits no premise of the template rule";
val stmt = "`A G ==> A H ==> C G` sorry";
fun blk name = T () |> label ("\n" ^ name) |> x "context fixes G :: nat and H defines `H == Suc G` begin";
(*with defines "H == Suc G" the pattern has its right-hand side or _; "A H" is the error that the pattern fits no premise, in a block and in the statement of a lemma*)
val _ = blk "Q1" |> no "Q1 A H at a lemma in a block" none ("lemma l [template on `A H`]: " ^ stmt);
val _ = blk "Q2" |> ok "Q2 A (Suc G)" ("lemma l [template on `A (Suc G)`]: " ^ stmt) |> check "Q2 the rule in the block" (fn st => here st <> "") |> out |> clean "Q2" |> equal "Q2 on the theory the second premise" on_thy "2: [| A ?G; A (Suc ?G) |] ==> C ?G";
val _ = blk "Q2'" |> ok "Q2' A _" ("lemma l [template on `A _`]: " ^ stmt) |> out |> clean "Q2'" |> check "Q2' on the theory a rule" (fn st => on_thy st <> "");
val _ = blk "Q4" |> x ("lemma l: " ^ stmt) |> no "Q4 declare, A H" none "declare l [template on `A H`]" |> ok "Q4 declare, A (Suc G)" "declare l [template on `A (Suc G)`]" |> out |> clean "Q4";
val _ = T () |> label "\nS" |> no "S1 the statement of a lemma, A H" none "lemma l [template on `A H`]: fixes G :: nat defines `H == Suc G` assumes `A G` and `A H` shows `C G` sorry"
  |> ok "S2 the statement of a lemma, A (Suc G)" "lemma l [template on `A (Suc G)`]: fixes G :: nat defines `H == Suc G` assumes `A G` and `A H` shows `C G` sorry" |> check "S2 a rule" (fn st => on_thy st <> "");
(*in the inductive or inductive_set command that defines a predicate or a set a pattern cannot name it: the same error; the rule is declared afterwards*)
val _ = T () |> label "\nJ3  inductive" |> no "J3 the pattern names the predicate" none "inductive ev where z: `ev 0` | s [template on `ev n`]: `B n ==> ev n ==> ev (Suc (Suc n))`"
  |> x "inductive ev where z: `ev 0` | s: `B n ==> ev n ==> ev (Suc (Suc n))`" |> ok "J3 declared afterwards" "declare ev.s [template on `ev n`]" |> equal "J3 the rule" on_thy "2: [| B ?n; ev ?n |] ==> ev (Suc (Suc ?n))";
val _ = T () |> label "\nJ4  inductive_set" |> no "J4 the pattern names the set" none "inductive_set S where z: `0 : S` | s [template on `n : S`]: `B n ==> n : S ==> Suc (Suc n) : S`"
  |> x "inductive_set S where z: `0 : S` | s: `B n ==> n : S ==> Suc (Suc n) : S`" |> ok "J4 declared afterwards" "declare S.s [template on `n : S`]";
(*the assumption A c0 ==> (!!x. B x) is found by its exported form in HHF normal form*)
val _ = T () |> label "\nH1  an assumption that is not in HHF normal form" |> x "context assumes h: `A c0 ==> (!!x. B x)` begin" |> ok "H1" "lemma l [template [simp]]: `C c0` sorry" |> check "H1 the rule in the block, its assumption in front" (fn st => String.isSubstring "==> C c0" (here st))
  (*only the rule is looked at, not its use*)
  |> out |> clean "H1" |> check "H1 the rule on the theory" (fn st => String.isSubstring "==> C c0" (on_thy st));
val _ = T () |> label "\nH9  the trigger premise is another one" |> x "context assumes h: `A c0 ==> (!!x. B x)` begin" |> ok "H9" "lemma l [template on `A n`]: `A n ==> C n` sorry" |> equal "H9 the lemma as it stands" here "A ?n ==> C ?n" |> out |> clean "H9";
val _ = summary ();
