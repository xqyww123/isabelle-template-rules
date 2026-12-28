(* sa3: the list of an instance applied again by the note of the command, where it hands the instance to another package: the walk that the note
   begins counts from 0 *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val ps = map (fn i => "p" ^ nat i) (1 upto 22);
val hs = map (fn i => "h" ^ nat i) (1 upto 25);
val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` LP :: `nat => nat => bool` gr :: `nat => bool` grp :: `nat => bool` a :: nat"
  |> axioms (["h0: `H a`", "tg: `H x ==> gr x`", "cend: `gr x ==> grp x`", "mgr: `gr x ==> LP 0 x`"] @ map (fn i => "p" ^ nat i ^ ": `grp x ==> LP " ^ nat i ^ " x`") (1 upto 22) @
     map (fn i => "h" ^ nat i ^ ": `H x ==> LP " ^ nat (100 + i) ^ " x`") (1 upto 25))
  |> limit 20 |> finish;
(*the rule of the second package ends: `gr a` gives `grp a`*)
val _ = second_rules lib ["cend"];
fun T laws = begin "T" [lib] |> templates laws |> x "declare tg [template [extract5]]" |> anew;
(*begun: with what count the step in the walk of the command begins.  At each call `grp a` is put, and the theory has it, with nothing said*)
fun case_ name begun n st =
  st |> clean name |> begins name ("gr a: " ^ nat begun ^ " of 20" :: replicate 5 "gr a: 0 of 20") |> gives name n [] |> puts name 6
  |> equal (name ^ ": the second package on the theory") registered "gr a, grp a";

val _ = writeln "\nN1  the saturated form, 22 laws at grp";
val _ = T ps |> cmd "(saturated) h0" |> case_ "N1" 0 23;
val _ = writeln "\nN2  the same with 3 laws at grp";
val _ = T (take 3 ps) |> cmd "(saturated) h0" |> case_ "N2" 0 4;
(*in the default form too the step has a count of its own; behind the first layer nothing is opened*)
val _ = writeln "\nN3  the default form, 22 laws at grp";
val _ = T ps |> cmd "h0" |> case_ "N3" 0 1;
val _ = writeln "\nN4  as N1, with a law at gr too: the width of `gr a` that the command leaves is carried";
val _ = T (ps @ ["mgr"]) |> cmd "(saturated) h0" |> case_ "N4" 0 24;
val _ = writeln "\nN5  as N4, by the default form";
val _ = T (ps @ ["mgr"]) |> cmd "h0" |> case_ "N5" 0 1;
(*the count of `H a` is 26 when the step begins, above the limit*)
val _ = writeln "\nN6  the default form where the fact handed over has 25 laws of its own";
val _ = T (ps @ hs) |> cmd "h0" |> case_ "N6" 0 26;
val _ = summary ();
