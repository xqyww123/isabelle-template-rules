(* tg4_patched: the theorems of one indexed fact are handed over together, as the level 0 of one walk.  Where a rule leads
   from one of them to another, what is made at that other one is named after it, in both orders.  Two facts are two walks. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val base = begin "Base" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` R :: `nat => bool` c :: nat"
  |> x "axiomatization where pq: `P x ==> Q x` and qr: `Q x ==> R x`"
  |> x "declare pq [template_chain!] qr [template]" |> finish;
fun T () = begin "T" [base] |> x "declare [[auto_apply_templates]]" |> x "notepad begin" |> zero;

val _ = T () |> label "\nA  the first theorem leads to the second" |> x "assume f: `P c` `Q c`"
  |> expect "A" [("f_1.pq", "Q c"), ("f_2.qr", "R c"), ("f_1.qr", undef)] |> x "end" |> clean "A";
val _ = T () |> label "\nB  the second theorem leads to the first" |> x "assume f: `Q c` `P c`"
  |> expect "B" [("f_2.pq", "Q c"), ("f_1.qr", "R c"), ("f_2.qr", undef)] |> x "end" |> clean "B";
val _ = T () |> label "\nC  two facts" |> x "assume f: `P c` and g: `Q c`"
  |> expect "C" [("f.pq", "Q c"), ("f.qr", "R c"), ("g.qr", undef)] |> x "end" |> clean "C";
val _ = summary ();
