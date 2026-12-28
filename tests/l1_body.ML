(* l1: (limit N) kept with the fact (G1 to G5); the merge of two records: the form of the last opening (M, N), the name of an argument that both
   parents have (F).  The attributes `hook` and `at` with in_header emulate the automatic hand-over and the header of a block. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";

val nat = string_of_int;
val in_header = Unsynchronized.ref false;
fun at_header f context =
  if ! in_header then
    context
    |> Config.put_generic Template_Rules.forward_app_limit (Config.get_generic context Template_Rules.forward_app_limit_at_context)
    |> f
    |> Config.put_generic Template_Rules.forward_app_limit (Config.get_generic context Template_Rules.forward_app_limit)
  else f context;
val log = Unsynchronized.ref ([]: (string * int * int) list);   (*who, made, said; latest first*)
fun saying who att = Thm.declaration_attribute (fn th => fn context =>
  let
    val _ = Tpl.reset ();
    val context' = at_header (Thm.attribute_declaration att th) context;
    val r = (who, ! Tpl.made, length (! Walk_Log.warnings));
    val _ = log := r :: ! log;
    val _ = writeln ("      " ^ who ^ ":  " ^ nat (#2 r) ^ " made, " ^ nat (#3 r) ^ " said" ^
      (if #3 r > 0 then " (" ^ space_implode "; " (! Walk_Log.warnings) ^ ")" else ""));
  in context' end);
val hooked = Thm.declaration_attribute (Tpl.hand Walk.Automatic NONE);
val _ = Theory.setup
  (Attrib.setup \<^binding>\<open>hook\<close> (Scan.succeed (saying "the hook" hooked)) "" #>
   Attrib.setup \<^binding>\<open>at\<close> (Scan.lift (Scan.optional (Args.query >> K true) false --
     Scan.option (Args.parens (Args.$$$ "limit" |-- Parse.nat))) >> (fn (q, l) =>
       saying ("apply_templates" ^ (if q then "?" else "") ^ (case l of NONE => "" | SOME n => " (limit " ^ nat n ^ ")"))
         (Tpl.apply_form (if q then Walk.Automatic else Walk.By_Hand) l NONE))) "");
fun runs name expected st =
  let val got = rev (map (fn (_, m, s) => (m, s)) (! log)); val _ = log := [] in
    verdict name (got = expected);
    if got = expected then () else writeln ("      <<< expected: " ^ commas (map (fn (m, s) => nat m ^ " made/" ^ nat s ^ " said") expected)); st
  end;
val base = state_of (Context.the_global_context ())
  |> exec "consts sc :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" R0 :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\""
  |> exec ("consts " ^ implode_space (maps (fn c => [c ^ " :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\"", "E" ^ c ^ " :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\""]) ["A", "B", "C", "D"]));
fun axioms specs st =
  (case try_exec ("axiomatization where " ^ space_implode " and " specs) st of (NONE, st') => st' | (SOME e, _) => error e);
fun law_as flags pred tag i = "law_" ^ tag ^ "_" ^ nat i ^ " " ^ flags ^ ": \"" ^ pred ^ " f \<Longrightarrow> f (sc " ^ nat i ^ " x) = sc " ^ nat i ^ " (f x)\"";
val law = law_as "[template [simp]]";
fun chain name from to = name ^ " [template_chain]: \"" ^ from ^ " f \<Longrightarrow> " ^ to ^ " f\"";
val preds = [("A", 40), ("B", 25), ("C", 2), ("D", 6)];
val fix = base |> axioms (map (law "R0" "r") (1 upto 4))
  |> fold (fn (p, n) => axioms ([chain ("to_" ^ p) "R0" p] @ map (law p p) (1 upto n) @ [chain ("down_" ^ p) p ("E" ^ p)] @ map (law ("E" ^ p) ("E" ^ p)) (1 upto 3))) preds;
val small = base |> axioms (map (law "R0" "r") (1 upto 4) @ [chain "to_C" "R0" "C"] @ map (law "C" "C") (1 upto 2) @
    [chain "down_C" "C" "EC"] @ map (law "EC" "EC") (1 upto 3) @ map (law_as "" "C" "late") (1 upto 15) @ map (law_as "" "EC" "later") (1 upto 15));
val late_rules = "note " ^ implode_space (map (fn i => "law_late_" ^ nat i ^ " [template [simp]]") (1 upto 15) @ map (fn i => "law_later_" ^ nat i ^ " [template [simp]]") (1 upto 15));

(*(limit 50) in a header stops near 50 and stays there: the stop is said once, and the automatic hand-over that follows makes nothing and says
  nothing, in a proof inside the block too; after end a lemma that assumes the same proposition gets its 97 instances*)
fun header text st = let val _ = in_header := true; val st' = exec text st; val _ = in_header := false in st' end;
val _ = fix |> label "\nG1  a header: h [apply_templates (limit 50)], then the hook (at 500)"
  |> header "context fixes p assumes h [at (limit 50), hook]: \"R0 p\" begin" |> runs "G1 the header" [(85, 1), (0, 0)]
  |> exec "lemma True" |> exec "proof -" |> exec "have True using h [hook] by simp" |> runs "G1 a proof in the block" [(0, 0)]
  |> exec "show ?thesis by simp" |> exec "qed" |> exec "end"
  |> exec "lemma assumes k [hook]: \"R0 p\" shows True" |> runs "G1 after end" [(97, 0)];
(*an automatic hand-over of the fact without (limit N) has the recorded N: (limit 20) does not cut, 30 rules are declared, and `using h` makes 13 and
  says the stop; by hand without (limit N) the fact has the limit of the option, and the recorded N is removed*)
val g2 = small |> label "\nG2  (limit 20) that does not cut, 30 rules declared, using h; then by hand without a limit"
  |> exec "lemma assumes a: \"R0 p\" shows True" |> exec "proof -" |> exec "have h [at (limit 20), hook]: \"R0 p\" by (rule a)" |> runs "G2 h" [(11, 0), (0, 0)]
  |> exec late_rules |> exec "have True using h [hook] by simp" |> runs "G2 using h" [(13, 1)];
val _ = g2 |> exec "note h [at, hook]" |> runs "G2 by hand without a limit" [(25, 0), (0, 0)];
(*(limit M) written again records M*)
val _ = g2 |> exec "note h [at (limit 30), hook]" |> runs "G2 (limit 30) written again" [(25, 0), (0, 0)];
val _ = g2 |> exec "note h [at (limit 11), hook]" |> runs "G2 (limit 11) written again" [(0, 1), (0, 0)];
(*(limit N) in the automatic form*)
val _ = fix |> label "\nG3  the automatic form with a limit" |> exec "lemma assumes a: \"R0 p\" shows True" |> exec "proof -"
  |> exec "have h [at ? (limit 10), hook]: \"R0 p\" by (rule a)" |> runs "G3 h" [(11, 1), (0, 0)] |> exec "have True using h [hook] by simp" |> runs "G3 using h" [(0, 0)];
(*the limit belongs to the fact handed over: every other fact has the option, also an argument below the fact when the user states it*)
val _ = fix |> label "\nG4  (limit 10) on h; a fact below h stated by the user" |> exec "lemma assumes a: \"R0 p\" and b: \"A p\" shows True" |> exec "proof -"
  |> exec "have h [at (limit 10), hook]: \"R0 p\" by (rule a)" |> runs "G4 h" [(11, 1), (0, 0)] |> exec "have k [hook]: \"A p\" by (rule b)" |> runs "G4 k" [(44, 0)];
(*the header's limit holds for every walk begun in the header of a block, also for the attribute written there by hand without (limit N); an
  assumption of a goal and a proof have the ordinary limit*)
val _ = fix |> label "\nG5  the header's limit 500 and the proof's 100, set to 50 here for the proof" |> exec "declare [[forward_app_limit = 50]]"
  |> header "context fixes p assumes h [at]: \"R0 p\" begin" |> runs "G5 the header" [(97, 0)] |> exec "end" |> exec "lemma assumes h [at]: \"R0 p\" shows True" |> runs "G5 the assumes of a goal" [(85, 1)];

(** the merge of two records **)
val probe = Theory.end_theory (Context.the_global_context ());
val m0 = begin "M0" [probe]
  |> exec "consts tri :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\" a1 :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\" a2 :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\" a3 :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\" a4 :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\" U1 :: \"nat \<Rightarrow> bool\" U2 :: \"nat \<Rightarrow> bool\" V :: \"nat \<Rightarrow> bool\" W :: \"nat \<Rightarrow> bool\" c :: nat"
  |> exec "axiomatization where tw: \"tri g\" and l1: \"tri f \<Longrightarrow> a1 f\" and l2: \"tri f \<Longrightarrow> a2 f\" and l3: \"tri f \<Longrightarrow> a3 f\" and l4: \"tri f \<Longrightarrow> a4 f\" and u1: \"U1 c\" and u2: \"U2 c\" and uv1: \"U1 x \<Longrightarrow> V x\" and uv2: \"U2 x \<Longrightarrow> V x\" and vw: \"V x \<Longrightarrow> W x\"";
fun auto n st = (writeln ("> the automatic hand-over of " ^ n);
  state_of (Context.theory_map (Tpl.hand Walk.Automatic NONE (Global_Theory.get_thm (Toplevel.theory_of st) n)) (Toplevel.theory_of st)));
fun dec n = exec ("declare " ^ n ^ " [template]");
val cmd = fn s => exec ("template_instantiation " ^ s);
fun insts st = Facts.dest_static false [] (Global_Theory.facts_of (Toplevel.theory_of st)) |> filter (exists Tpl.is_instance o #2)
  |> maps (map (show (Toplevel.context_of st)) o #2) |> distinct (op =) |> sort_strings |> commas;
(*by hand in either parent is by hand in the merge, and a rule met in one parent counts as met over one that the automatic form passed over in the
  other; the same instances in both import orders, and in N what one theory gives*)
val _ = writeln "\nM   the fact tw: tri ?g handed over automatically (the rule is passed over), in PB by the command";
val t0 = m0 |> dec "l1" |> auto "tw" |> equal "M passed over" insts "" |> finish;
val pa = begin "PA" [t0] |> dec "l2" |> finish; val pb = begin "PB" [t0] |> dec "l3" |> cmd "tw" |> equal "M PB" insts "a1 ?f, a3 ?f" |> finish;
val _ = begin "M1" [pa, pb] |> equal "M at the beginning, PA PB" insts "a1 ?f, a2 ?f, a3 ?f" |> dec "l4" |> equal "M then a law, PA PB" insts "a1 ?f, a2 ?f, a3 ?f, a4 ?f";
val _ = begin "M2" [pb, pa] |> equal "M at the beginning, PB PA" insts "a1 ?f, a2 ?f, a3 ?f" |> dec "l4" |> equal "M then a law, PB PA" insts "a1 ?f, a2 ?f, a3 ?f, a4 ?f";
val _ = writeln "\nN   NA: a law and the automatic hand-over again; NB: the command";
val na = begin "NA" [t0] |> dec "l4" |> auto "tw" |> finish; val nb = begin "NB" [t0] |> cmd "tw" |> finish;
val _ = begin "N1" [na, nb] |> equal "N, NA NB" insts "a1 ?f, a4 ?f"; val _ = begin "N2" [nb, na] |> equal "N, NB NA" insts "a1 ?f, a4 ?f";
val _ = m0 |> dec "l1" |> dec "l4" |> auto "tw" |> cmd "tw" |> equal "N, one theory" insts "a1 ?f, a4 ?f";
(*the name of the argument is that of the first import that opened it; where a common ancestor has the argument, both parents have the same*)
val _ = writeln "\nF   V c reached from u1 and from u2 by rules with !, the law vw late";
val f0 = m0 |> exec "declare uv1 [template_chain!] uv2 [template_chain!]";
val w1 = [("u1.vw", "W c"), ("u2.vw", undef)]; val w2 = [("u1.vw", undef), ("u2.vw", "W c")];
val _ = f0 |> cmd "u1" |> cmd "u2" |> dec "vw" |> expect "F one theory, u1 first" w1;
val _ = f0 |> cmd "u2" |> cmd "u1" |> dec "vw" |> expect "F one theory, u2 first" w2;
val f0' = finish f0;
val g1 = begin "GA" [f0'] |> cmd "u1" |> finish; val g2 = begin "GB" [f0'] |> cmd "u2" |> finish;
val _ = begin "F1" [g1, g2] |> dec "vw" |> expect "F imports GA GB" w1; val _ = begin "F2" [g2, g1] |> dec "vw" |> expect "F imports GB GA" w2;
val fc = begin "FC" [f0'] |> cmd "u1" |> finish;
val fa = begin "FA" [fc] |> dec "l1" |> finish; val fb = begin "FB" [fc] |> cmd "u2" |> finish;
val _ = begin "F3" [fa, fb] |> dec "vw" |> expect "F a common ancestor, FA FB" w1; val _ = begin "F4" [fb, fa] |> dec "vw" |> expect "F a common ancestor, FB FA" w1;
val _ = writeln ("\nload " ^ load ());
val _ = summary ();
