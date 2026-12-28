(* p1: the name of a fact in the names of its instances: the shortest end of its name hint that the context reads as this theorem,
   beside Name_Space.extern_shortest *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
val lib = begin "Lib" [probe]
  |> exec "consts P :: \"nat \<Rightarrow> bool\" Q :: \"nat \<Rightarrow> bool\" e :: nat"
  |> exec "axiomatization where pe: \"P e\" and r1 [template]: \"P x \<Longrightarrow> Q x\""
  |> exec "locale base = fixes n :: nat assumes h: \"P n\""
  |> finish;
fun hint st n = let val th = Proof_Context.get_thm (Toplevel.context_of st) n in
  writeln ("      the hint of " ^ n ^ ": " ^ (if Thm.has_name_hint th then Thm_Name.print (Thm.get_name_hint th) else "none") ^
    ";  extern_shortest: " ^ (if Thm.has_name_hint th then Name_Space.extern_shortest (Toplevel.context_of st)
      (Facts.space_of (Proof_Context.facts_of (Toplevel.context_of st))) (#1 (Thm.get_name_hint th)) else "-")); st end;
val _ =
  begin "T1" [lib] |> label "\nKP  the command at the assumption h of the locale base of Lib, in T1; K the shortest end of the hint that the context reads as this theorem"
  |> exec "context base begin" |> (fn st => hint st "h") |> exec "end"
  |> exec "template_instantiation (in base) h" |> exec "interpretation i: base e by standard (rule pe)"
  |> expect "KP reads" [("i.h.r1", "Q e"), ("base.h.r1", "base ?n ==> Q ?n")] |> fulls "h.Lib.r1"
  |> exec "context base begin" |> expect "KP in base" [("h.r1", "Q n")] |> exec "end"
  (*the interpretation's fact handed over on the theory, and a fact of the theory*)
  (*pe and i.h are one proposition, so one argument, named after the first fact through which it was made*)
  |> (fn st => hint st "i.h") |> exec "template_instantiation i.h pe" |> expect "KP i.h and pe on the theory" [("i.h.r1", "Q e"), ("i.h.r1'", undef), ("pe.r1", undef)];

(*the locale in the theory of the command*)
val _ =
  begin "T2" [lib] |> label "\nKS  a locale of the same theory"
  |> exec "locale b2 = fixes m :: nat assumes g: \"P m\"" |> exec "context b2 begin" |> (fn st => hint st "g") |> exec "end"
  |> exec "template_instantiation (in b2) g" |> exec "context b2 begin"
  |> expect "KS in b2" [("g.r1", "Q m")];

(*a fact that the context reads only by a longer name: fa of TA behind fa of TB*)
val ta = begin "TA" [lib] |> exec "lemmas fa = pe" |> finish;
val tb = begin "TB" [lib] |> exec "axiomatization e2 :: nat where fa: \"P e2\"" |> finish;
val _ =
  begin "D" [ta, tb] |> label "\nKH  fa of TA behind fa of TB"
  |> (fn st => hint st "TA.fa") |> exec "template_instantiation TA.fa" |> exec "template_instantiation fa"
  |> expect "KH" [("TA.fa.r1", "Q e"), ("fa.r1", "Q e2")];
(*in a proof*)

val _ = begin "T3" [lib] |> label "\nKQ  in a proof: an interpreted fact and a local fact"
  |> exec "notepad begin" |> exec "interpret j: base e by standard (rule pe)" |> (fn st => hint st "j.h")
  |> exec "note j.h [apply_templates]" |> expect "KQ j.h" [("j.h.r1", "Q e")]
  |> exec "fix z assume a: \"P z\"" |> (fn st => hint st "a") |> exec "note a [apply_templates]" |> expect "KQ a" [("a.r1", "Q z")];
val _ = summary ();
