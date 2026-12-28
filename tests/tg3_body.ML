(* tg3: the tags of an instance whose trigger premise is an assumption of the block: those that Isabelle gives to the lemma itself, in the block, by the same
   attribute list. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
fun tags_of st n =
  (case try (Proof_Context.get_thm (Toplevel.context_of st)) n of
    NONE => undef
  | SOME th => consumes st n ^ ":" ^ implode (map (fn ((a, _), _) => " " ^ a) (#1 (Rule_Cases.get th))));
val base = begin "S" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hm :: `(nat => nat) => bool` gg :: `(nat => nat) => bool` ev :: `nat => bool` R :: `nat => bool` f0 :: `nat => nat` c0 :: nat"
  |> x "axiomatization where h0: `hm f0` and e0: `ev c0`" |> finish;
fun T () = begin "T" [base] |> x "declare [[quick_and_dirty = true]]";
fun used a b = "lemma assumes `ev c0` shows `R c0` using assms proof cases case " ^ a ^ " then have `ev (f c0)` . show ?thesis sorry next case " ^ b ^
  " then have `~ ev (f c0)` . show ?thesis sorry qed";
(*a note in a proof keeps the tags; `lemmas` in the block drops them*)
fun like list name st = st |> x ("note own = rl" ^ (if list = "" then "" else " [" ^ list ^ "]"))
  |> (fn st => equal (name ^ ": the tags") (fn st => tags_of st "hf.rl") (tags_of st "own") st);
fun run (tags, list, uses) =
  let
    val name = "[" ^ tags ^ "] with the list [" ^ list ^ "]";
    val stmt = "`ev x ==> (ev (f x) ==> R x) ==> (~ ev (f x) ==> R x) ==> R x` sorry";
    val block = T () |> label ("\n" ^ name) |> x "context fixes f assumes gf: `gg f` and hf: `hm f` begin"
      |> x ("lemma rl [" ^ commas (filter (fn s => s <> "") [tags, "template on `hm _` [" ^ list ^ "]"]) ^ "]: " ^ stmt);
    val _ = block |> x "lemma True" |> x "proof -" |> x "note hf [apply_templates]" |> like list (name ^ ", in a proof");
    val _ = block |> cmd "hf" |> clean name
      |> (case uses of SOME (a, b) => ok (name ^ ": cases by the fact") (used a b) | NONE => I)
      |> x "lemma True" |> x "proof -" |> like list (name ^ ", by the command");
    (*the rule is deleted in the block*)
    val _ = block |> x "declare rl [template del]" |> equal (name ^ ": deleted in the block") here "";
    val _ = T () |> x "context fixes f assumes hf: `hm f` begin"
      |> x ("lemma rl [" ^ commas (filter (fn s => s <> "") [tags, "template on `hm _` [" ^ list ^ "]"]) ^ "]: " ^ stmt)
      |> x "end" |> cmd "h0" |> (fn st => (writeln ("      on the theory: rl " ^ tags_of st "rl" ^ "; h0.rl " ^ tags_of st "h0.rl"); st));
  in () end;
val _ = List.app run
 [("", "", NONE),
  ("", "cases pred: ev", SOME ("1", "2")),
  ("", "induct pred: ev", NONE),
  ("case_names yes no", "", NONE),
  ("case_names yes no", "cases pred: ev", SOME ("yes", "no")),
  ("consumes 1, case_names yes no", "", NONE),
  ("consumes 1, case_names yes no", "cases pred: ev", SOME ("yes", "no")),
  ("consumes -2, case_names yes no", "cases pred: ev", SOME ("yes", "no")),
  ("consumes 0", "", NONE),
  ("consumes 1", "", NONE)];
val _ = summary ();
