(* dd2: generated names: the counts of shortened names at a merge and by the command; the name of an argument that a chain rule handed on and a
   later walk first opens *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "definition ff :: `nat => nat` where `ff x = x`" |> x "definition gg :: `nat => nat` where `gg x = x + x`"
  |> x "lemma leD [template]: `mono (f::nat => nat) ==> f 0 <= f (Suc 0)` by (erule monoD) simp"
  |> x "consts SM :: `(nat => nat) => bool` SN :: `(nat => nat) => bool` Z :: `(nat => nat) => bool` Y :: `(nat => nat) => bool`"
  |> axioms ["to_mono: `SM f ==> mono (f::nat => nat)`", "late: `mono (f::nat => nat) ==> Z f`", "zz: `Z f ==> Y f`",
      "ca: `SM f ==> mono (f::nat => nat)`", "cb: `SN f ==> mono (f::nat => nat)`"]
  |> clean "the base" |> finish;
fun T () = begin "T" [base] |> x "declare [[quick_and_dirty = true]]" |> silent;
fun lem prop st =
  let val thy = Toplevel.theory_of st; val th = Skip_Proof.make_thm thy (Syntax.read_prop_global thy (bq prop))
  in state_of (Context.theory_map (Tpl.hand Walk.Automatic NONE th) thy) end;
(*four propositions with one shortened name*)
fun arg (a, b) e = "ff (gg " ^ e ^ ") + gg (" ^ a ^ " (" ^ b ^ " " ^ e ^ "))";
fun mono p = "mono (%x::nat. " ^ arg p "x" ^ " :: nat)";
fun law p = arg p "0" ^ " <= " ^ arg p "(Suc 0)";
fun late p = "Z (%x. " ^ arg p "x" ^ ")";
val p1 = ("ff", "ff"); val p2 = ("gg", "ff"); val p3 = ("ff", "gg"); val p4 = ("gg", "gg");
val stem = "mono_plus_ff_gg_x_gg_x";
fun counts st =
  #shortened (#step (Template_Rules.record_of (Context.Proof (Toplevel.context_of st)))) |> Symtab.dest |> map (fn (a, n) => a ^ " " ^ nat n) |> commas;
fun at_fact prop = x ("template_instantiation \<open>" ^ prop ^ "\<close>");

val _ = writeln "\nG3  a merge: two parents with E and E_2, then a rule declared in the merging theory";
val a = begin "A" [base] |> x "declare [[quick_and_dirty = true]]" |> lem (mono p1) |> lem (mono p2) |> finish;
val b = begin "B" [base] |> x "declare [[quick_and_dirty = true]]" |> lem (mono p2) |> lem (mono p3) |> finish;
fun merged name parents rows =
  begin name parents |> silent |> x "declare [[quick_and_dirty = true]]" |> equal ("G3 " ^ name ^ " the larger count") counts (stem ^ " 2")
  |> lem (mono p4) |> equal ("G3 " ^ name ^ " a new proposition") counts (stem ^ " 3") |> x "declare late [template]"
  |> expect ("G3 " ^ name) (map (fn (n, p) => (stem ^ n, late p)) rows) |> clean ("G3 " ^ name);
val _ = merged "M1" [a, b] [(".late", p1), ("_2.late", p2), ("_2.late'", p3), ("_3.late", p4)];
val _ = merged "M2" [b, a] [(".late", p2), (".late'", p1), ("_2.late", p3), ("_3.late", p4)];

val _ = writeln "\nG4a  the same assumption without a name in a second block";
val exported = "mono (%x. " ^ arg p1 "x" ^ ") ==> " ^ law p1;
val _ = T () |> x ("context assumes `" ^ mono p1 ^ "` begin") |> at_fact (mono p1) |> x "end" |> equal "G4a the count on the theory" counts (stem ^ " 1")
  |> x ("context assumes `" ^ mono p1 ^ "` begin") |> at_fact (mono p1)
  |> expect "G4a in the second block" [(stem ^ ".leD", exported), (stem ^ "_2.leD", law p1)] |> x "end"
  |> equal "G4a the count after the second block" counts (stem ^ " 2") |> expect "G4a on the theory" [(stem ^ ".leD", exported), (stem ^ "_2.leD", exported)]
  |> expect_names "G4a the names" ".Base.leD" ["T." ^ stem ^ ".Base.leD", "T." ^ stem ^ "_2.Base.leD"] |> clean "G4a";
val _ = writeln "\nG4a'  the same with a whole name (mono ff)";
val _ = T () |> x "context assumes `mono ff` begin" |> at_fact "mono ff" |> x "end"
  |> x "context assumes `mono ff` begin" |> at_fact "mono ff" |> x "end" |> expect_names "G4a' one fact" ".Base.leD" ["T.mono_ff.Base.leD"] |> clean "G4a'";

(*the name of the law at `mono ff`, which the default form hands on and does not open*)
val _ = writeln "\nC1  H6 of gn1: the default form at k, then the saturated form at k'";
fun T_k () = T () |> axioms ["k: `SM ff`", "k': `SM ff & Y gg`"] |> x "declare to_mono [template_chain]";
fun law_of_k name = expect_names name ".Base.leD" ["T.k.Base.leD"] #> expect name [("k.leD", "ff 0 <= ff (Suc 0)"), ("k.to_mono", "mono ff"), ("k'.leD", undef)] #> clean name;
val _ = T_k () |> cmd "k" |> cmd "(saturated 5) k'" |> law_of_k "C1";
val _ = writeln "\nC2  the default form at k and at k', then the saturated form at k'";
val _ = T_k () |> cmd "k" |> cmd "k'" |> cmd "(saturated 5) k'" |> law_of_k "C2";
val _ = writeln "\nC2'  the same handed over from ML on the theory, without the command";
fun hand depth name st =
  let val thy = Toplevel.theory_of st; val th = Global_Theory.get_thm thy name
  in state_of (Context.theory_map (Template_Application.hand_fact {depth = SOME depth, name = NONE, base = NONE} Walk.By_Hand th) thy) end;
val _ = T_k () |> hand Forward_Walk.First_Layer "k" |> hand Forward_Walk.First_Layer "k'" |> hand (Forward_Walk.Saturated 5) "k'" |> law_of_k "C2'";
val _ = writeln "\nC3  two chain rules with qualifiers that give one argument: the saturated form alone";
fun T_kk () = T () |> axioms ["kk: `SM ff & SN ff`"] |> x "declare ca [template_chain qa] cb [template_chain qb]";
fun law_of_kk name = expect_names name ".Base.leD" ["T.kk.qa.Base.leD"] #> expect name [("kk.qa.leD", "ff 0 <= ff (Suc 0)"), ("kk.qb.leD", undef)] #> clean name;
val _ = T_kk () |> cmd "(saturated 5) kk" |> law_of_kk "C3";
val _ = writeln "\nC3'  the default form first, then the saturated form";
val _ = T_kk () |> cmd "kk" |> cmd "(saturated 5) kk" |> law_of_kk "C3'";
val _ = summary ();
