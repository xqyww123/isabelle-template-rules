(* s03: a fact of several parts: its instances are one fact under one name *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val hints = Unsynchronized.ref ([]: string list);
val _ = Theory.setup (Attrib.setup \<^binding>\<open>hint\<close> (Scan.succeed (Thm.declaration_attribute (fn th => fn context =>
  (Unsynchronized.change hints (cons (if Thm.has_name_hint th then Thm_Name.print (Thm.get_name_hint th) else "none")); context)))) "");
val probe = Theory.end_theory (Theory.begin_theory ("Probe2", Position.none) [Theory.end_theory (Context.the_global_context ())]);
val lib = begin "Lib" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` D :: `nat => bool` e :: nat e2 :: nat c :: nat d :: nat"
  |> x "axiomatization where pe: `P e` and pe2: `P e2` and kk: `P c & P d` and r1 [template]: `P x ==> Q x` and rd: `P x ==> D x`"
  |> x "locale two = fixes n :: nat and m :: nat assumes h: `P n & P m`"
  |> finish;
fun T1 () = begin "T1" [lib] |> zero;
val int = x "interpretation i: two e e2 by standard (simp add: pe pe2)";
(*the command at an interpreted fact after the locale's binds no second name*)
val _ = T1 () |> label "\nX3  the locale, the interpretation, the command at i.h" |> cmd "(in two) h" |> int |> expect "X3 the interpretation" [("i.h.r1", "Q e, Q e2")]
  |> cmd "i.h" |> clean "X3" |> expect "X3" [("i.h.r1", "Q e, Q e2"), ("i.h.r1'", undef)] |> expect_names "X3 full names" "T1.i.h" ["T1.i.h", "T1.i.h.Lib.r1"];
(*two blocks with the same assumption: one h.r1 after `end`*)
val _ = T1 () |> label "\nX3b  two blocks with the same assumption of two parts"
  |> x "context fixes n m :: nat assumes h: `P n & P m` begin" |> cmd "h" |> expect "X3b the first block" [("h.r1", "Q n, Q m")] |> x "end"
  |> x "context fixes n m :: nat assumes h: `P n & P m` begin" |> cmd "h" |> expect "X3b the second block" [("h.r1", "Q n, Q m")] |> x "end" |> clean "X3b"
  |> expect "X3b after end" [("h.r1'", undef), ("h.r1'1", undef)] |> expect_names "X3b one name" "T1.h." ["T1.h.Lib.r1"];
(*the command written again in an open block, after a rule declared there: one kk.rx*)
val _ = T1 () |> label "\nK  kk, a rule declared in an open block, the command again" |> cmd "kk" |> x "context begin" |> x "lemma rx [template [simp]]: `P x ==> D x` by (rule rd)" |> zero
  |> cmd "kk" |> expect "K in the block" [("kk.rx", "D c, D d"), ("kk.rx'", undef)] |> x "end" |> clean "K" |> expect_names "K one name" "kk.T1.rx" ["T1.kk.T1.rx"];
(*where one part was handed over before under another fact, only the other part is made, and the name that holds it binds nothing*)
val _ = T1 () |> label "\nY1  one part handed over before under pe" |> cmd "(in two) h" |> int |> cmd "pe" |> zero |> cmd "i.h" |> clean "Y1"
  |> made "Y1 the other part alone" 1 |> expect "Y1" [("pe.r1", "Q e"), ("i.h.r1", "Q e, Q e2"), ("i.h.r1'", undef)];
(*both parts in one command; written again it makes nothing*)
val _ = T1 () |> label "\nY2  i.h without the locale's command, twice" |> int |> cmd "i.h" |> made "Y2 the command" 2 |> cmd "i.h" |> made "Y2 again" 0 |> clean "Y2" |> expect "Y2" [("i.h.r1", "Q e, Q e2"), ("i.h.r1'", undef)];
(*a name that holds one of the two instances in a fact of another statement is not taken for both*)
val _ = T1 () |> label "\nY4  N is a fact of another statement that holds one of the two" |> x "lemmas zz = conjI[OF pe pe2]" |> (fn st => (writeln "> (a fact of another statement, noted under zz.Lib.r1)"; state_of (Toplevel.theory_of st |>
    (fn thy => #2 (Global_Theory.note_thms "" ((fold (Binding.qualify true) ["Lib", "zz"] (Binding.name "r1"), []), [([Global_Theory.get_thm thy "r1" OF [Global_Theory.get_thm thy "pe"]], [])]) thy))))) |> cmd "zz" |> clean "Y4"
  |> expect "Y4 the next name for both" [("zz.r1'", "Q e, Q e2")];
(*while a list runs, each part carries as its name hint the name of the fact*)
val _ = T1 () |> label "\nHN  the hints of the parts" |> x "declare rd [template [hint]]" |> x "notepad begin" |> (fn st => (hints := []; st)) |> x "have hh [apply_templates]: `P e & P e2` using pe pe2 by simp"
  |> expect "HN reads" [("hh.rd", "D e, D e2")] |> equal "HN both parts" (fn _ => commas (rev (! hints))) "local.hh.Lib.rd, local.hh.Lib.rd";
val _ = summary ();
