(* c2: the values in the list of a rule that `lemmas` or `declare` stores on the theory from an unnamed block: the theory gets the attribute's source as
   it was read in the block, so a list that names a fact which depends on the block is an error at the command. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "axiomatization hm :: `(nat => nat) => bool` and f0 :: `nat => nat` and f1 :: `nat => nat` where k0: `hm f0` and k1: `hm f1` and sc: `hm f ==> x = y ==> f x = f y`"
  |> x "locale LL = fixes x y :: nat assumes xy: `x = y`" |> finish;
fun T () = begin "T" [st0] |> zero;
fun rules_thy name n st = (writeln ("      rules of the theory: " ^ (case on_thy st of "" => "none" | s => s)); verdict name (length (Tpl.rules_of (Context.Theory (Toplevel.theory_of st))) = n); st);
val hdr = "context fixes x y :: nat assumes xy: `x = y`";

(*E1: in the body of an unnamed block with an assumption, a list that names a fact resting on it: the error at the command; nothing stays*)
val _ = T () |> label "\nE1  lemmas app [template on `hm _` [OF xy]] = sc in the body of the block" |> x (hdr ^ " begin")
  |> no "E1 the error at the command" "uses the fact   \"x = y\" which depends on this context; the rule cannot be kept outside it" "lemmas app [template on `hm _` [OF xy]] = sc"
  |> no "E1 declare likewise" "uses the fact   \"x = y\" which depends on this context; the rule cannot be kept outside it" "declare sc [template on `hm _` [OF xy]]"
  |> equal "E1 no rule in the block" here "" |> x "end" |> rules_thy "E1 no rule on the theory" 0
  |> zero |> cmd "k0" |> said "E1 nothing said afterwards" [] |> made "E1 nothing made" 0;
(*E2: the way for a rule of the block alone: notes in the header*)
val _ = T () |> label "\nE2  the same rule by notes in the header" |> ok "E2 the header" (hdr ^ " notes app [template on `hm _` [OF xy]] = sc begin")
  |> zero |> cmd "k0" |> clean "E2" |> made "E2 the instance in the block" 1 |> expect "E2 in the block (the rule's name is that of sc)" [("k0.sc", "f0 x = f0 y")]
  |> x "end" |> rules_thy "E2 nothing of the rule on the theory" 0 |> expect "E2 the command's instance after end" [("k0.sc", "?x = ?y ==> f0 ?x = f0 ?y")]
  |> zero |> cmd "k1" |> said "E2 nothing said" [] |> made "E2 no rule: nothing made" 0;
(*E2': a nested header inside the block, for a rule declared in the body*)
val _ = T () |> label "\nE2' a nested header in the body" |> x (hdr ^ " begin") |> ok "E2' the nested header" "context notes app [template on `hm _` [OF xy, simp]] = sc begin"
  |> zero |> x "lemma `f0 x = f0 y` using k0 [apply_templates] by simp" |> clean "E2' a proof in it" |> x "end" |> x "end" |> rules_thy "E2' nothing on the theory" 0;
(*E3: a block that only fixes a variable: the fact named has the fixed variable; the export makes it schematic, the theory's copy would keep it free*)
val _ = T () |> label "\nE3  a block that only fixes: lemmas app [template on `hm _` [OF foo]] = sc, foo: c = c" |> x "context fixes c :: nat begin" |> x "lemma foo: `c = c` by simp"
  |> no "E3 the error at the command" "uses the fact   \"c = c\" which depends on this context; the rule cannot be kept outside it" "lemmas app [template on `hm _` [OF foo]] = sc" |> x "end" |> rules_thy "E3 no rule on the theory" 0;
(*E4: a fact of the theory named in the list of a rule declared in such a block: the export leaves it as it is*)
val _ = T () |> label "\nE4  a fact of the theory in the list" |> x (hdr ^ " begin") |> ok "E4 accepted" "lemmas app [template on `hm _` [OF refl]] = sc" |> x "end" |> rules_thy "E4 the rule on the theory" 1
  |> zero |> cmd "k0" |> said "E4 nothing said" [] |> made "E4 the instance on the theory" 1;
(*E5: a named locale: Isabelle carries the list's values by its morphisms*)
val _ = T () |> label "\nE5  in a named locale, then an interpretation" |> ok "E5 accepted" "lemmas (in LL) app [template on `hm _` [OF xy]] = sc"
  |> x "interpretation i: LL `0::nat` 0 by standard (rule refl)" |> clean "E5" |> zero |> cmd "k1" |> said "E5 nothing said" [] |> made "E5 the interpreted rule's instance" 1
  |> expect "E5 the value carried by the morphism" [("k1.app", "f1 0 = f1 0")];
(*E6: an unnamed block with an assumption inside a named locale: the target is the locale, which gets the values exported*)
val _ = T () |> label "\nE6  an unnamed block with an assumption inside a locale" |> x "context LL begin" |> x "context fixes z :: nat assumes zz: `z = x` begin"
  |> ok "E6 accepted" "lemmas app [template on `hm _` [OF zz]] = sc" |> x "end" |> x "end" |> clean "E6";
val _ = summary ();
