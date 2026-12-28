(* s21: a lemma in an unnamed context is read again at the theory, its pattern too *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "consts A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` c0 :: nat" |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]"; val out = x "end";
val yes = fn n => check n (fn st => here st <> ""); val stays = fn n => check n (fn st => on_thy st <> "");
(*a pattern with a variable of the block has its rule in the block and silently none after `end`; the ways: _ for that name, or lemmas*)
val inv = T () |> x "context fixes inv :: `nat => nat` begin"; val stmt = "`surj inv ==> inj inv ==> bij inv` by (simp add: bij_def)";
val _ = inv |> label "\nM1  the variable inv of the block, the constant inv of Main" |> ok "M1 accepted" ("lemma l [template on `inj inv`]: " ^ stmt) |> yes "M1 the rule in the block" |> out |> clean "M1" |> equal "M1 none after end" on_thy "" |> check "M1 the lemma exists" (fn st => reads st "l" <> undef);
val _ = inv |> label "\nM1_  with _" |> ok "M1_ accepted" ("lemma l [template on `inj _`]: " ^ stmt) |> yes "M1_ in the block" |> out |> clean "M1_" |> stays "M1_ after end";
val _ = inv |> label "\nM1l  with lemmas" |> x ("lemma l: " ^ stmt) |> ok "M1l accepted" "lemmas l' [template on `inj inv`] = l" |> yes "M1l in the block" |> out |> clean "M1l" |> stays "M1l after end";
val _ = T () |> label "\nM2  the same with a name that is no constant" |> x "context fixes h :: `nat => nat` begin" |> ok "M2 accepted" "lemma l [template on `inj h`]: `surj h ==> inj h ==> bij h` by (simp add: bij_def)" |> yes "M2 in the block" |> out |> clean "M2" |> stays "M2 after end";
(*a definition or a notation of the block in the pattern is an error at such a lemma; the ways are the same*)
val dfn = T () |> x "context fixes n :: nat begin" |> x "definition d where `d = Suc n`"; val ds = "`B n ==> A d ==> C n` sorry";
val _ = dfn |> label "\nN2  a definition of the block in the pattern" |> no "N2 at a lemma an error" "" ("lemma l [template on `A d`]: " ^ ds) |> x ("lemma l: " ^ ds) |> ok "N2 with lemmas" "lemmas l' [template on `A d`] = l" |> out |> clean "N2" |> stays "N2 with lemmas after end";
val ntn = T () |> x "context fixes mul :: `nat => nat => nat` (infixl `\<star>` 70) begin"; val ns = "`B x ==> A (x \<star> y) ==> C x` sorry";
val _ = ntn |> label "\nN3  a notation of the block in the pattern" |> no "N3 at a lemma an error" "" ("lemma l [template on `A (x \<star> y)`]: " ^ ns) |> x ("lemma l: " ^ ns) |> ok "N3 with lemmas" "lemmas l' [template on `A (x \<star> y)`] = l" |> out |> clean "N3" |> stays "N3 with lemmas after end";
(*a lemma with an attribute in front of template that Isabelle applies anew at the theory is accepted*)
val _ = T () |> label "\nP1  simplified in front of template" |> x "context fixes n :: nat assumes n1: `1 <= n` begin" |> ok "P1" "lemma l [simplified, template on `A _`]: `B n ==> A (x + 0) ==> C x` sorry" |> yes "P1 in the block" |> out |> clean "P1";
val _ = T () |> label "\nP2  rule_format in front of template" |> x "context assumes h: `ALL x. A x --> B x` begin" |> ok "P2" "lemma l [rule_format, template on `A _`]: `A y ==> C y` sorry" |> yes "P2 in the block" |> out |> clean "P2";
val _ = summary ();
