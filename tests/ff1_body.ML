(* ff1: no instance and no recorded argument keeps a flex-flex pair: the pair left by RS, by the attribute list of the rule, on the fact that the
   command gets.  The instances are those that Isabelle's "lemmas" gives at the same rule and fact. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "lemma mconst: `mono (%x. k)` by (simp add: mono_def)"
  |> x "lemma mcomp: `mono (%x. f (g x)) ==> x <= y ==> f (g x) <= f (g y)` by (rule monoD)"
  |> x "lemma mbot: `mono (%x::nat. f (g x)) ==> f (g 0) <= f (g 1)` by (rule monoD) auto"
  |> x "axiomatization P :: `nat => bool` where p0: `P 0`"
  |> x "lemma pm: `P n ==> mono (%x::nat. k)` by (simp add: mono_def)"
  |> x "lemma le2: `a <= b ==> ~ b < (a :: 'a :: linorder)` by simp"
  |> x "lemmas i1 = mcomp[OF mconst] and i2 = pm[OF p0, THEN mcomp] and i3 = le2[OF mbot[OF mconst]]" |> clean "the base" |> finish;
fun T () = begin "T" [base] |> silent;
fun block f st = st |> x "context fixes z :: nat begin" |> f |> x "end";
(*the fact that Isabelle's "lemmas" gives, up to renaming of schematic variables, with no pair left*)
fun is_fact name (n, i) = check name (fn st =>
  let val ctxt = Toplevel.context_of st in
    (case try (Proof_Context.get_thms ctxt) n of
      SOME [th] => (writeln ("      " ^ n ^ " reads " ^ show ctxt th); null (Thm.tpairs_of th) andalso same (apply2 Thm.prop_of (th, Proof_Context.get_thm ctxt i)))
    | _ => (writeln ("      " ^ n ^ " is no fact"); false))
  end);
fun row (name, rule, fact, result) =
  let
    val rule_cmd = "declare " ^ rule; val fact_cmd = "template_instantiation " ^ fact;
    fun says_all form = gives (name ^ ", " ^ form) 1 [] #> is_fact (name ^ ", " ^ form) result #> clean (name ^ ", " ^ form);
    val _ = T () |> label ("\n" ^ name) |> x rule_cmd |> x fact_cmd |> says_all "on a theory";
    val _ = T () |> x rule_cmd |> block (x fact_cmd) |> says_all "in a block";
    val _ = T () |> x fact_cmd |> silent |> x rule_cmd |> says_all "the rule later";
  in () end;
val _ = List.app row
 [("the rule leaves the pair", "mcomp [template]", "mconst", ("mconst.mcomp", "i1")),
  ("the list leaves the pair", "pm [template [THEN mcomp]]", "p0", ("p0.pm", "i2")),
  ("the fact has the pair", "le2 [template]", "mbot[OF mconst]", ("mbot.le2", "i3"))];
val _ = T () |> label "\nin a proof" |> x "declare mcomp [template]" |> x "lemma True proof -" |> x "note mconst [apply_templates]" |> gives "in a proof" 1 [] |> is_fact "in a proof" ("mconst.mcomp", "i1")
  |> clean "in a proof";
val _ = T () |> label "\nautomatic: passed over" |> x "declare mcomp [template]" |> x "lemma True proof -" |> x "note mconst [apply_templates?]" |> gives "automatic: passed over" 0 [] |> clean "automatic: passed over";
val _ = summary ();
