(* nh1: the name hint that an instance carries while its attribute list runs, where the instance is a later one of its sequence of names: the simp rules, a
   simp trace and the names that another package's step gives read it. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val probe = Theory.end_theory (Theory.begin_theory ("Probe2", Position.none) [Theory.end_theory (Context.the_global_context ())]);
(*the simp rules of the context by the names under which a simp trace prints them*)
fun simps piece st =
  let val ctxt = Toplevel.context_of st in
    #simps (Raw_Simplifier.dest_ss (simpset_of ctxt))
    |> filter (fn ((n, _), _) => String.isSubstring piece n)
    |> map (fn ((n, _), th) => n ^ ": " ^ show ctxt th) |> sort_strings |> commas
  end;
val lib = begin "Lib" [probe]
  |> x "consts SM :: `(nat => nat) => bool` MO :: `(nat => nat) => bool` LE :: `(nat => nat) => bool` ZZ :: `(nat => nat) => bool` p :: `nat => nat` q :: `nat => nat`"
  |> x "axiomatization where sh: `SM p & SM q` and to_mono [template_chain]: `SM f ==> MO f` and leD: `MO f ==> LE f = True` and leC: `MO f ==> LE f` and R [template]: `LE f ==> ZZ f`"
  |> finish;
fun T1 () = begin "T1" [lib] |> zero |> (fn st => state_of (Context.theory_map (Cpt.Preds.map (cons "Lib.LE")) (Toplevel.theory_of st)));

val _ = T1 () |> label "\nA  [simp] in the list, the attribute in a proof"
  |> x "declare leD [template [simp]]" |> x "notepad begin" |> x "note sh [apply_templates] = sh"
  |> expect "A reads" [("sh.leD", "LE p = True"), ("sh.leD'", "LE q = True")]
  |> equal "A the simp rules by name" (simps "leD") "local.sh.Lib.leD': LE q == True, local.sh.Lib.leD: LE p == True";
val _ = T1 () |> label "\nB  [simp] in the list, the completion on the theory"
  |> x "template_instantiation (saturated 5) sh" |> x "declare leD [template [simp]]"
  |> expect "B reads" [("sh.leD", "LE p = True"), ("sh.leD'", "LE q = True")]
  |> equal "B the simp rules by name" (simps "leD") "T1.sh.Lib.leD': LE q == True, T1.sh.Lib.leD: LE p == True";
val _ = T1 () |> label "\nB2  [simp] in the list, the command"
  |> x "declare leD [template [simp]]" |> x "template_instantiation (saturated 5) sh"
  |> expect "B2 reads" [("sh.leD", "LE p = True"), ("sh.leD'", "LE q = True")]
  |> equal "B2 the simp rules by name" (simps "leD") "T1.sh.Lib.leD': LE q == True, T1.sh.Lib.leD: LE p == True";

val zz = [("sh.leC", "LE p"), ("sh.leC'", "LE q"), ("sh.Lib.leC.R", "ZZ p"), ("sh.Lib.leC'.R", "ZZ q"), ("sh.Lib.leC.R'", undef)];
val _ = T1 () |> label "\nC  an attribute of a second package in the list, the attribute in a proof"
  |> x "declare leC [template [extract_cx]]" |> x "notepad begin" |> x "note sh [apply_templates] = sh" |> clean "C" |> expect "C" zz;
val _ = T1 () |> label "\nD  the same by the command, saturated"
  |> x "declare leC [template [extract_cx]]" |> x "template_instantiation (saturated 9) sh" |> clean "D" |> expect "D" zz;
val _ = T1 () |> label "\nE  the same by the completion"
  |> x "template_instantiation (saturated 9) sh" |> x "declare leC [template [extract_cx]]" |> clean "E" |> expect "E" zz;
val zr = [("sr.leC", "LE p"), ("sr.leC'", "LE r"), ("sr.Lib.leC.R", "ZZ p"), ("sr.Lib.leC'.R", "ZZ r"), ("sr.Lib.leC.R'", undef)];
val _ = T1 () |> label "\nF  the same by the command in a block"
  |> x "declare leC [template [extract_cx]]" |> x "context fixes r assumes sr: `SM p & SM r` begin" |> x "template_instantiation (saturated 9) sr" |> clean "F" |> expect "F in the block" zr |> x "end"
  |> expect_names "F after end" "T1.sr." ["T1.sr.Lib.leC", "T1.sr.Lib.leC'", "T1.sr.Lib.leC.Lib.R", "T1.sr.Lib.leC'.Lib.R", "T1.sr.Lib.to_mono"];
val _ = T1 () |> label "\nG  a simp trace in a proof" |> x "declare leD [template [simp]]" |> x "lemma `LE q`" |> x "proof -" |> x "note sh [apply_templates] = sh"
  |> x "show `LE q` using [[simp_trace]] by simp";
val _ = summary ();
