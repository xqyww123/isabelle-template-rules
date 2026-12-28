(* sa4: the width of the fact of a node of another package, at which no template rule is settled, is carried by the declaration of the command: the
   step in a completion begins there.  The command written again passes the node. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` gr :: `nat => bool` grp :: `nat => bool` M :: `nat => bool` M2 :: `nat => bool` ff :: `nat => nat` a :: nat"
  |> axioms ["h0: `H a`", "tg: `H x ==> gr x`", "gp0: `gr x ==> grp x`", "pgrow: `grp x ==> grp (ff x)`", "mgp: `grp x ==> M x`", "mgp2: `grp x ==> M2 x`"]
  |> limit 20 |> finish;
(*the rules of the second package do not end; one law at the entries, none at the instance `gr a`*)
val _ = second_rules lib ["gp0", "pgrow"];
fun T () = begin "T" [lib] |> x "declare tg [template [extract5]] mgp [template]";

(*in the walk `gr a` gets the width 39: 20 of the step, 19 M; the walk that the note begins writes no widths*)
val _ = writeln "\nV  on a theory";
val v = T () |> anew |> cmd "(saturated) h0" |> clean "V" |> begins "V" (replicate 6 "gr a: 0 of 20") |> gives "V gr a, M at 19 entries" 20 [limit_text' "H a" 20]
  |> puts "V 19 at each call" 114;
val _ = v |> cmd "(saturated) h0" |> clean "V again" |> begins "V again" [] |> gives "V again" 0 [] |> puts "V again" 0;
val _ = v |> x "declare mgp2 [template]" |> clean "V a late law" |> begins "V a late law" ["gr a: 39 of 20"] |> gives "V a late law, at the 19 entries" 19 [] |> puts "V a late law" 0;

(*here the note applies the list four times, never on the theory; where the locale is opened again the list is applied once more, with nothing said, and the walk of the command passes the node that the
  record has*)
val _ = writeln "\nW  in a named locale";
val w = T () |> x "locale lo = fixes n :: nat" |> anew |> cmd "(in lo) (saturated) h0" |> clean "W" |> begins "W" (replicate 5 "gr a: 0 of 20") |> gives "W" 20 [limit_text' "H a" 20]
  |> puts "W 19 at each call" 95;
val _ = w |> cmd "(in lo) (saturated) h0" |> clean "W again" |> begins "W again" ["gr a: 0 of 20"] |> gives "W again" 0 [] |> puts "W again, where the locale is opened" 19;
val _ = summary ();
