(* hd1_patched: the change of Pure alone: the flag of the header of "context ... begin", read by an attribute.  It is set
   around "includes" and the elements, and nowhere else. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val log = Unsynchronized.ref ([]: string list);
fun yes b = if b then "yes" else "no";
val _ = Theory.setup (Attrib.setup \<^binding>\<open>hdr\<close> (Scan.lift Args.name >> (fn s =>
  Thm.declaration_attribute (fn _ => fn context =>
    (log := s ^ " " ^ yes (Context.cases (K false) Proof_Context.is_header context) :: ! log; context)))) "");
val probe = Theory.end_theory (Context.the_global_context ());
fun reads name expected st =
  let val got = commas (distinct (op =) (rev (! log))); val _ = log := [] in
    writeln ("      " ^ got ^ (if got = expected then "" else "      <<< expected: " ^ expected));
    verdict name (got = expected); st
  end;
fun state name st = check name (fn st => not (Proof_Context.is_header (Toplevel.context_of st))) st;

val base = begin "Base" [probe] |> x "consts P :: `nat => bool` c :: nat" |> x "axiomatization where k: `P c`" |> x "bundle bd = k [hdr abd]"
  |> x "locale L = fixes n :: nat assumes h: `P n`" |> finish;
fun T () = begin "T" [base] |> (fn st => (log := []; st));

val _ = T () |> label "\nH1  the header: assumes, defines, notes, an included bundle"
  |> x "context includes bd fixes n :: nat and m :: nat assumes h [hdr aas]: `P n` defines d [hdr adf]: `m == n` notes k' [hdr ant] = k begin"
  |> reads "H1" "abd yes, aas yes, adf yes, ant yes" |> state "H1 in the block"
  |> x "lemma assumes g [hdr goal]: `P x` shows True" |> x "proof -" |> x "note h [hdr pnt]" |> x "have g' [hdr phv]: `P x` by (rule g)" |> x "show True by simp" |> x "qed"
  |> x "declare h [hdr dcl]" |> x "lemmas h' = h [hdr lms]"
  |> reads "H2 a goal, a proof, a declaration in the block" "goal no, pnt no, phv no, dcl no, lms no"
  |> x "context fixes i :: nat assumes h2 [hdr nested]: `P i` begin" |> reads "H3 a nested block" "nested yes" |> state "H3 in the nested block"
  |> x "lemma assumes g [hdr goal]: `P x` shows True by simp" |> reads "H3 a goal in it" "goal no" |> x "end" |> state "H3 after end" |> x "end" |> clean "H1";
val _ = T () |> label "\nH4  a header that fails" |> no "H4 it fails" "Undefined fact" "context assumes h [hdr aas]: `P n` notes nope = Nope begin" |> (fn st => (log := []; st))
  |> x "lemma assumes g [hdr goal]: `P x` shows True by simp" |> reads "H4 a goal after it" "goal no";
val _ = T () |> label "\nH5  a named locale: its declaration, its opening, a block in it, a command in it"
  |> x "locale M = fixes n :: nat assumes h [hdr loc]: `P n`" |> x "context M begin" |> x "end" |> x "lemma (in M) t [hdr lem]: `P n` by (rule h)" |> reads "H5" "loc no, lem no"
  |> x "context L begin" |> x "context fixes i :: nat assumes h2 [hdr nested]: `P i` begin" |> x "end" |> x "end" |> reads "H5 a block in it" "nested yes"
  |> x "class cl = fixes z :: 'a assumes zz [hdr cls]: `z = z`" |> reads "H6 a class" "cls no" |> clean "H5";
val _ = T () |> label "\nH7  the setter and the restorer, for a command of another package" |> (fn st =>
  let val ctxt = Toplevel.context_of st; val ctxt' = Proof_Context.set_header true ctxt in
    verdict "H7 set" (Proof_Context.is_header ctxt');
    verdict "H7 restored to what the context had"
      (not (Proof_Context.is_header (Proof_Context.restore_header ctxt ctxt')) andalso
        Proof_Context.is_header (Proof_Context.restore_header ctxt' ctxt)); st
  end);
val _ = verdict "the package has the reader" (is_some Forward_Walk.is_header);
val _ = summary ();
