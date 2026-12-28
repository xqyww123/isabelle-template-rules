(* bu1: the command in the body of a bundle.  Isar reference manual, "bundle b begin body end": a named fact with attributes is admitted, "but the
   name bindings are not recorded in the bundle"; so the bundle does not say that the instances were made. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts P :: `'a => bool` Q :: `'a => bool` S :: `'a => bool` f :: `'a => 'a` c0 :: nat c1 :: nat"
  |> x "axiomatization where pc: `P c0` and pc1: `P c1` and pq: `P x ==> Q x` and pf: `P x ==> f x = x` and ps: `P x ==> S x`" |> finish;
fun R n = begin n [lib] |> x "declare pf [template [simp]] pq [template]" |> zero;
val sm = "lemma `f c0 = c0` by simp";
val both = [("pc.pf", "f c0 = c0"), ("pc.pq", "Q c0")];
val none = [("pc.pf", undef), ("pc.pq", undef)];
val opened = fn st => commas (map (show (Toplevel.context_of st) o Thm.assume o Thm.cterm_of (Toplevel.context_of st)) (Tpl.opened (Context.Proof (Toplevel.context_of st))));
fun on_theory st = commas (map (oneline o Syntax.string_of_term_global (Toplevel.theory_of st)) (Tpl.opened (Context.Theory (Toplevel.theory_of st))));

val _ = R "A" |> label "\nA0 the control: lemmas in the body of a bundle" |> x "bundle a begin lemmas foo [simp] = pf[OF pc] end" |> expect "A0" [("foo", undef)] |> x "unbundle a" |> expect "A0 unbundled" [("foo", undef)] |> ok "A0 the declaration acts" sm;
val _ = R "B" |> label "\nA  bundle, unbundle on the theory, the command"
  |> x "bundle b begin" |> cmd "pc" |> made "A in the body" 2 |> expect "A in the body" both |> cmd "pc" |> made "A again in the body" 0
  |> x "context begin" |> cmd "pc" |> made "A in a block of the body" 0 |> cmd "pc1" |> made "A another fact there" 2 |> x "end" |> cmd "pc1" |> made "A it is in the body's record" 0
  |> x "end" |> expect "A after end" none |> no "A not active" "" sm |> equal "A the theory's record" on_theory ""
  |> x "unbundle b" |> ok "A the list acts" sm |> ok "A of the nested one too" "lemma `f c1 = c1` by simp" |> equal "A the theory's record, unbundled" on_theory ""
  |> zero |> cmd "pc" |> made "A the command" 2 |> expect "A the command" both |> x "declare ps [template]" |> made "A the completion" 1 |> expect "A completed" [("pc.ps", "S c0")]
  |> cmd "pc" |> made "A once more" 0 |> x "unbundle b" |> cmd "pc" |> made "A unbundled again" 0 |> clean "A";
val _ = R "C" |> label "\nB  open_bundle" |> x "open_bundle b begin" |> cmd "pc" |> x "end" |> ok "B the list acts" sm |> zero |> cmd "pc" |> made "B" 2 |> expect "B" both |> clean "B";
val _ = R "D" |> label "\nC  include and including in a proof, the attribute; a header with includes; a locale" |> x "bundle b begin" |> cmd "pc" |> x "end"
  |> x "lemma True proof - include b" |> zero |> x "have `f c0 = c0` by simp" |> x "note pc [apply_templates]" |> made "C include" 2 |> expect "C include" both |> x "show ?thesis .. qed"
  |> x "context includes b begin" |> zero |> cmd "pc" |> made "C includes" 2 |> expect "C includes" both |> x "end" |> expect "C after end" both |> clean "C";
val _ = R "E" |> x "bundle b begin" |> cmd "pc" |> x "end" |> x "locale L = fixes n :: nat" |> x "context L begin" |> x "unbundle b" |> ok "C the list acts in the locale" sm
  |> zero |> cmd "pc" |> made "C a locale" 2 |> expect "C a locale" both |> x "end" |> x "context L begin" |> expect "C opened again" both |> zero |> cmd "pc" |> made "C opened again" 0 |> x "end" |> clean "C locale";
val _ = R "F" |> label "\nD  a rule declared in the body" |> x "bundle b begin" |> x "declare ps [template]" |> cmd "pc" |> x "end" |> x "unbundle b" |> zero |> cmd "pc" |> made "D" 3 |> expect "D" (("pc.ps", "S c0") :: both) |> clean "D";
val _ = R "G" |> label "\nE  the fact handed over on the theory before" |> cmd "pc" |> zero |> x "bundle b begin" |> cmd "pc" |> made "E in the body" 0 |> expect "E in the body" both |> x "end" |> x "unbundle b" |> expect "E" both |> clean "E";
(*the other targets that are no named target: they define, so their record goes to the theory as before*)
val _ = R "H" |> label "\nF  instantiation and overloading" |> x "class cc = fixes z :: `'a`" |> x "instantiation nat :: cc begin definition z_nat :: nat where `z_nat = 0`" |> zero |> cmd "pc" |> made "F instantiation" 2 |> x "instance .. end"
  |> expect "F instantiation" both |> cmd "pc" |> made "F after it" 0 |> equal "F the theory's record" on_theory "P c0"
  |> x "consts oo :: `'a`" |> x "overloading oon == `oo :: nat` begin definition oon :: nat where `oon = 0`" |> zero |> cmd "pc1" |> made "F overloading" 2 |> x "end" |> cmd "pc1" |> made "F after it" 0 |> clean "F";
val _ = summary ();
