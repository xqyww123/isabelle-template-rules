(* n3: the order in which instances are bound and named where a rule with `!` brings in instances at the level
   of the fact (O, S); the list of a rule in a proof and by the command (L); two blocks in a named locale (NB2), the block's own binding (NB3) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
val cmd = fn s => exec ("template_instantiation " ^ s);

(*two rules that end alike: A.law at H, B.law at M; to_m: H ==> M, a chain rule with !*)
val ab =
  let
    val z = begin "Z" [probe] |> exec "consts H :: \"nat \<Rightarrow> bool\" M :: \"nat \<Rightarrow> bool\" V :: \"nat \<Rightarrow> bool\" W :: \"nat \<Rightarrow> bool\" c :: nat"
      |> exec "axiomatization where h: \"H c\" and to_m: \"H x \<Longrightarrow> M x\" and hv: \"H x \<Longrightarrow> V x\" and mw: \"M x \<Longrightarrow> W x\"" |> finish;
    val a = begin "A" [z] |> exec "lemmas law = hv" |> finish; val b = begin "B" [z] |> exec "lemmas law = mw" |> finish;
  in begin "R" [a, b] |> exec "declare A.law [template] to_m [template_chain!] B.law [template]" end;
(*the instances at the fact itself are bound last, so that among rules whose names end alike the short form h.law reads the instance at h itself*)
val _ =
  ab |> label "\nO   A.law at the fact, B.law behind a rule with `!`; within a level the instances at the fact last"
  |> cmd "h" |> clean "O" |> expect "O h.law, the fact last" [("h.law", "V c"), ("h.A.law", "V c"), ("h.B.law", "W c")];


(*the plain name goes to the instance made first, the one nearest the fact*)
val _ =
  begin "R" [probe] |> label "\nS   up! declared before law; what ! hands on is opened after the node's own rules"
  |> exec "axiomatization H :: \"nat \<Rightarrow> bool\" and k0 :: nat and s :: \"nat \<Rightarrow> nat\" where h: \"H k0\" and law: \"H x \<Longrightarrow> x < s x\" and up: \"H x \<Longrightarrow> H (s x)\""
  |> exec "declare up [template_chain!] law [template]" |> cmd "h" |> clean "S"
  |> expect "S h.law nearest the fact" [("h.law", "k0 < s k0"), ("h.law'", "s k0 < s (s k0)")];


(*the list is executed on each instance in order, the rule attributes giving the theorem: the same list in a proof and by the command*)
val ls = begin "R" [probe] |> exec "axiomatization P :: \"nat \<Rightarrow> bool\" and Q :: \"nat \<Rightarrow> bool\" and c :: nat where k: \"P c\" and ra: \"P x \<Longrightarrow> Q x \<and> True\" and rq: \"P x \<Longrightarrow> Q x\"";
fun in_proof list goal st = st |> exec ("declare ra [template [" ^ list ^ "]]") |> exec "notepad begin" |> exec "note k [apply_templates]" |> check ("L [" ^ list ^ "] in a proof") (fn st => (writeln ("      k.ra reads " ^ reads st "k.ra"); true));
fun by_command list st = st |> exec ("declare ra [template [" ^ list ^ "]]") |> cmd "k" |> clean ("L [" ^ list ^ "]");
(*the instance is a simp rule before `simplified` runs, so Isabelle gives True*)
val _ = ls |> label "\nL   a declaration before a rule attribute" |> in_proof "simp, simplified" "" |> expect "L [simp, simplified] in a proof" [("k.ra", "True")];
val _ = ls |> by_command "simp, simplified" |> expect "L [simp, simplified] by the command" [("k.ra", "True")] |> fulls "k.R" |> passes "L [simp, simplified] acts" "lemma \"Q c\" by simp";
(*a mixed attribute before a rule attribute*)
val _ = ls |> label "      a mixed attribute before a rule attribute" |> in_proof "case_names a, simplified" "" |> expect "L [case_names a, simplified] in a proof" [("k.ra", "Q c")];
val _ = ls |> by_command "case_names a, simplified" |> expect "L [case_names a, simplified] by the command" [("k.ra", undef)];
(*such a list makes its instance in a proof and on a theory, there by the completion of a fact handed over before the rule; by the command it fails at
  every instance: the warning, no instance, the rule met*)
val _ = ls |> label "      the same at theory level, the rule after the fact" |> cmd "k" |> exec "declare ra [template [case_names a, simplified]]" |> clean "L on a theory"
  |> expect "L [case_names a, simplified] on a theory" [("k.ra", "Q c")];
val _ = Tpl.reset ();
val _ = ls |> exec "declare ra [template [case_names a, simplified]]" |> cmd "k" |> check "L one warning, nothing made" (fn _ => ! Tpl.made = 0 andalso length (! Walk_Log.warnings) = 1)
  |> cmd "k" |> check "L the rule met: nothing said again" (fn _ => ! Tpl.made = 0 andalso length (! Walk_Log.warnings) = 1);

(*two blocks inside a named locale, each with an assumption g*)
val _ = begin "T1" [probe] |> label "\nNB2 two blocks inside a named locale, each with an assumption g"
  |> exec "axiomatization P :: \"nat \<Rightarrow> bool\" and Q :: \"nat \<Rightarrow> bool\" and e :: nat where pe: \"P e\" and r1 [template]: \"P x \<Longrightarrow> Q x\""
  |> exec "locale base = fixes n :: nat assumes h: \"P n\"" |> exec "context base begin"
  |> exec "context fixes m :: nat assumes g: \"P m\" begin" |> cmd "g" |> exec "end"
  |> exec "context fixes m :: nat assumes g: \"P (Suc m)\" begin" |> cmd "g" |> expect "NB2 in the second block" [("g.r1", "Q (Suc m)")] |> exec "end"
  |> expect "NB2 in the locale" [("g.r1", "P ?m ==> Q ?m"), ("g.r1'", "P (Suc ?m) ==> Q (Suc ?m)")] |> exec "end"
  |> exec "interpretation c: base e by standard (rule pe)" |> clean "NB2" |> expect "NB2 interpreted" [("c.g.r1", "P ?m ==> Q ?m"), ("c.g.r1'", "P (Suc ?m) ==> Q (Suc ?m)")];
(*the name is also bound in the block's own context: it survives later commands and nested blocks and ends with the block*)
val _ = begin "T1" [probe] |> label "\nNB3 the block's own binding"
  |> exec "axiomatization P :: \"nat \<Rightarrow> bool\" and Q :: \"nat \<Rightarrow> bool\" where r1 [template]: \"P x \<Longrightarrow> Q x\""
  |> exec "context fixes m :: nat assumes g: \"P m\" begin" |> cmd "g" |> exec "end"
  |> exec "context fixes m :: nat assumes g: \"P (Suc m)\" begin" |> cmd "g" |> exec "lemma t: True by simp" |> exec "definition \"dd = m\"" |> exec "context fixes z :: nat begin"
  |> expect "NB3 after later commands, in a nested block" [("g.r1", "Q (Suc m)")] |> exec "end" |> exec "end" |> clean "NB3" |> expect "NB3 after end" [("g.r1", "P ?m ==> Q ?m")];
val _ = writeln ("\nload " ^ load ());
val _ = summary ();
