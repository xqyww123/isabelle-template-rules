(* tg1: the tags of Rule_Cases on an instance (the names of its cases and the number of consumed premises), in a proof and by the command in every kind of
   context; and the rule that `cases` finds where the list of the rule is [cases pred: ev]. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
(*"names / number": as Isabelle reads them; the number "none" where the tag is absent*)
fun tags_of st n =
  (case try (Proof_Context.get_thm (Toplevel.context_of st)) n of
    NONE => "undefined"
  | SOME th => space_implode " " (map (#1 o #1) (#1 (Rule_Cases.get th))) ^ " / " ^ consumes st n);
fun tags name rows st =
  (List.app (fn (n, t) =>
    let val t' = tags_of st n in
      writeln ("      " ^ n ^ ":  " ^ t' ^ (if t = t' then "" else "      <<< " ^ t)); verdict (name ^ " " ^ n) (t = t')
    end) rows; st);

val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hm :: `(nat => nat) => bool` ev :: `nat => bool` R :: `nat => bool` f0 :: `nat => nat` f1 :: `nat => nat` c0 :: nat"
  |> x "axiomatization where h0: `hm f0` and e0: `ev c0` and h1: `hm f1`"
  |> x "lemma rc [consumes 2, case_names yes no]: `hm f ==> ev x ==> (ev (f x) ==> R x) ==> (~ ev (f x) ==> R x) ==> R x` sorry"
  |> x "lemma rn [case_names hom yes no]: `hm f ==> (ev (f x) ==> R x) ==> (~ ev (f x) ==> R x) ==> R x` sorry"
  |> x "lemma rd [consumes 2]: `hm f ==> ev (f x) ==> R x` sorry"
  |> x "lemma rp: `hm f ==> ev x ==> R x` sorry"
  |> x "lemma rl [consumes 2, case_names yes no]: `hm f ==> ev x ==> (ev (f x) ==> R x) ==> (~ ev (f x) ==> R x) ==> R x` sorry"
  |> x "lemma ro [consumes 2, case_names yes no]: `hm f ==> ev x ==> (ev (f x) ==> R x) ==> (~ ev (f x) ==> R x) ==> R x` sorry"
  |> x "declare rc [template] rd [template] rp [template on `hm _`] rl [template [OF e0]] ro [template [case_names a b]]"
  |> x "locale L = fixes g :: `nat => nat` assumes hg: `hm g`"
  |> finish;
fun T name = (writeln ("\n--- " ^ name); begin "T" [st0] |> x "declare [[quick_and_dirty = true]]");
fun rows k =
  [(k ^ ".rc", "yes no / 1"), (k ^ ".rd", " / 1"), (k ^ ".rp", "1 / none"), (k ^ ".rl", "1 2 / none"), (k ^ ".ro", "a b / 1")];
val _ = T "a proof" |> x "lemma True" |> x "proof -" |> x "note h0 [apply_templates]" |> tags "proof" (rows "h0");
val _ = T "theory" |> x "template_instantiation h0" |> tags "theory" (rows "h0");
val _ = T "context begin" |> x "context begin" |> x "template_instantiation h0" |> tags "context begin" (rows "h0") |> x "end" |> tags "context begin, after" (rows "h0");
val _ = T "a block" |> x "context fixes n assumes h: `hm n` begin" |> x "template_instantiation h" |> tags "block" (rows "h")
  |> x "end"
  |> tags "block, after end" [("h.rc", "yes no / 2"), ("h.rd", " / 2"), ("h.rp", "1 2 / none"), ("h.rl", "1 2 3 / none")]
  |> x "lemma assumes `hm f0` `ev c0` shows `R c0`"
  |> ok "after end, case yes" "using assms proof (cases rule: h.rc) case yes then have `ev (f0 c0)` . then show ?thesis sorry next case no then show ?thesis sorry qed";
val _ = T "two assumptions, nested" |> x "context fixes n assumes h: `hm n` begin" |> x "context fixes m assumes `ev m` and h': `hm (%_. m)` begin"
  |> x "template_instantiation h'" |> tags "nested, inside" (rows "h'")
  |> x "end" |> tags "nested, after one end" [("h'.rc", "yes no / 3"), ("h'.rd", " / 3")]
  |> x "end" |> tags "nested, after both" [("h'.rc", "yes no / 4"), ("h'.rd", " / 4")];
val use = "lemma assumes `ev c0` shows `R c0` using assms proof (cases rule: hg.rc) case yes then have `ev (g c0)` . then show ?thesis sorry next case no then show ?thesis sorry qed";
val _ = T "a locale" |> x "context L begin" |> x "template_instantiation hg" |> tags "locale" (rows "hg") |> ok "locale, case yes" use |> x "end"
  |> x "context L begin" |> tags "locale, reopened" (rows "hg") |> ok "locale reopened, case yes" use |> x "end"
  |> x "interpretation i: L f0 by unfold_locales (rule h0)" |> tags "interpretation" (rows "i.hg")
  |> x "lemma True" |> x "proof -" |> x "interpret j: L f1 by unfold_locales (rule h1)" |> tags "interpret" (rows "j.hg");

(*a rule with names and without a number: as with a lemma of the block the export puts the premise in front and gives no number*)
val _ = T "names, no number" |> x "declare rn [template]" |> x "context fixes n assumes h: `hm n` begin"
  |> x "lemma l1 [case_names yes no]: `(ev (n x) ==> R x) ==> (~ ev (n x) ==> R x) ==> R x` sorry" |> x "template_instantiation h"
  |> tags "names, no number" [("l1", "yes no / none"), ("h.rn", "yes no / none")]
  |> x "end" |> tags "names, no number, after end" [("l1", "yes no / none"), ("h.rn", "yes no / none")];

val _ = writeln "\n--- the list [cases pred: ev]";
val st1 = begin "S1" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hm :: `(nat => nat) => bool` ev :: `nat => bool` R :: `nat => bool` f0 :: `nat => nat` c0 :: nat"
  |> x "axiomatization where h0: `hm f0` and e0: `ev c0`"
  |> x "lemma rf [consumes 2, case_names yes no]: `hm f ==> ev x ==> (ev (f x) ==> R x) ==> (~ ev (f x) ==> R x) ==> R x` sorry"
  |> x "declare rf [template on `hm _` [cases pred: ev]]"
  |> x "locale L = fixes g :: `nat => nat` assumes hg: `hm g`"
  |> finish;
fun T name = (writeln ("\n--- " ^ name); begin "T" [st1] |> x "declare [[quick_and_dirty = true]]");
fun tags_of_thm th = space_implode " " (map (#1 o #1) (#1 (Rule_Cases.get th))) ^ " / " ^ string_of_int (Rule_Cases.get_consumes th);
fun registered name t st =
  let
    val ctxt = Toplevel.context_of st;
    val rules = Induct.find_casesP ctxt (Syntax.read_prop ctxt "ev c0");
    val t' = commas (map tags_of_thm rules);
  in
    List.app (fn th => writeln ("      " ^ show ctxt th ^ "   " ^ tags_of_thm th)) rules;
    writeln ("      registered: " ^ t'); verdict name (t = t'); st
  end;
val use = "lemma assumes `ev c0` shows `R c0` using assms proof (cases) case yes then have `ev (g c0)` . then show ?thesis sorry next case no then show ?thesis sorry qed";
val _ = T "in a proof" |> x "lemma True" |> x "proof -" |> x "note h0 [apply_templates]" |> registered "list, in a proof" "yes no / 1";
val _ = T "by the command, theory" |> x "template_instantiation h0" |> registered "list, theory" "yes no / 1";
val _ = T "by the command, locale" |> x "context L begin" |> x "template_instantiation hg" |> registered "list, locale" "yes no / 1" |> ok "list, locale, cases" use;
val _ = T "by the command, block" |> x "context fixes n assumes h: `hm n` begin" |> x "template_instantiation h" |> registered "list, block" "yes no / 1"
  |> x "end" |> tags "list, block, after end" [("h.rf", "yes no / 2")];
val _ = summary ();
