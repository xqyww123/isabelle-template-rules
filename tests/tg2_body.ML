(* tg2: the names of the cases on an instance: the trigger premise a case, one that the rule consumes, one without a name, the assumption of a block; by the
   command and in a proof. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

(*the names of the cases with those of their hypotheses, and what is consumed, as Isabelle reads them*)
fun cases_of st n =
  (case try (Proof_Context.get_thm (Toplevel.context_of st)) n of
    SOME th =>
      let val (cases, k) = Rule_Cases.get th in
        nat k ^ ":" ^ implode (map (fn ((name, hyps), _) =>
          " " ^ name ^ (if null hyps then "" else enclose "[" "]" (space_implode " " hyps))) cases)
      end
  | NONE => undef);
fun cases name rows = fold (fn (n, t) => equal (name ^ ": " ^ n) (fn st => cases_of st n) t) rows;

val base = begin "S" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hm :: `(nat => nat) => bool` ev :: `nat => bool` R :: bool f0 :: `nat => nat` c0 :: nat"
  |> x "axiomatization where h0: `hm f0` and e0: `ev c0`"
  |> x "lemma ra [case_names hom yes no, template on `hm f`]: `hm f ==> (ev (f c0) ==> R) ==> (~ ev (f c0) ==> R) ==> R` for f sorry"
  |> x "lemma rb [consumes 1, case_names yes [pos] hom no [neg], template on `hm f`]: `ev c0 ==> (ev (f c0) ==> R) ==> hm f ==> (~ ev (f c0) ==> R) ==> R` for f sorry"
  |> x "lemma rc [consumes 2, case_names yes no, template on `hm f`]: `ev c0 ==> hm f ==> (ev (f c0) ==> R) ==> (~ ev (f c0) ==> R) ==> R` for f sorry"
  |> x "lemma rd [case_names yes, template on `hm f`]: `(ev (f c0) ==> R) ==> (~ ev (f c0) ==> R) ==> hm f ==> R` for f sorry"
  |> x "lemma re [case_names hom, template on `hm f`]: `hm f ==> ev (f c0)` for f sorry"
  |> x "lemma rf [template on `hm f`]: `hm f ==> (ev (f 1) ==> R) ==> (~ ev (f 1) ==> R) ==> R` for f sorry"
  |> x "lemma rg [case_names hom a b, template on `hm f` [case_names s t]]: `hm f ==> (ev (f c0) ==> R) ==> (~ ev (f c0) ==> R) ==> R` for f sorry"
  |> finish;
fun T () = begin "T" [base] |> x "declare [[quick_and_dirty = true]]";
val rows = [("h0.ra", "0: yes no"), ("h0.rb", "1: yes[pos] no[neg]"), ("h0.rc", "1: yes no"),
  ("h0.rd", "0: yes"), ("h0.re", "0:"), ("h0.rf", "0: 1 2"), ("h0.rg", "0: s t")];
fun used name st = st
  |> ok (name ^ ": yes and no, used") "lemma R proof (cases rule: h0.ra) case yes have `ev (f0 c0)` by (rule yes) show ?thesis sorry next case no have `~ ev (f0 c0)` by (rule no) show ?thesis sorry qed"
  |> no (name ^ ": hom is no case") "Undefined case: \"hom\"" "lemma R proof (cases rule: h0.ra) case hom show ?thesis sorry qed";

val _ = T () |> cmd "h0" |> clean "command" |> made "command" 7 |> cases "command" rows |> used "command";
val _ = T () |> x "lemma R" |> x "proof -" |> x "note h0 [apply_templates]" |> clean "proof" |> made "proof" 7
  |> cases "proof" rows;
(*behind `end` Isabelle reads the names of such a rule from the first premise on, the block's own; a number of
  premises counted from behind stays right*)
fun block name atts own inst =
  T () |> label ("      the trigger premise is the assumption of the block, " ^ atts)
  |> x "context fixes f assumes hf: `hm f` begin"
  |> x ("lemma rl [" ^ atts ^ ", template on `hm f`]: `(ev (f 2) ==> R) ==> (~ ev (f 2) ==> R) ==> R` sorry")
  |> tap (x "lemma R" #> x "proof -" #> x "note hf [apply_templates]" #> cases (name ^ ", in it") [("hf.rl", "0: yes no")])
  |> x "end" |> cmd "h0" |> clean name |> cases (name ^ ", behind it") [("rl", own), ("h0.rl", inst)];
val _ = block "block" "consumes -2, case_names yes no" "1: yes no" "0: yes no";
val _ = block "block without a number" "case_names yes no" "0: yes no" "0: no";
val _ = summary ();
