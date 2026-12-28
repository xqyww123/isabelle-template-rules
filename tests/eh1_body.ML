(* eh1: the declaration of a command carries the entries that its walk put behind an instance.  When the instance is handed to the second package
   itself, these entries are facts handed over, as where no command came before: a rule declared later, or met at a merge, gives its instance there. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rx_pre.ML");
val _ = writeln "BODY";
val _ = second_rules base ["gp"];
val base2 = begin "Base2" [base] |> x "axiomatization where gk: `gr a`" |> x "declare tg [template [extract5]]" |> finish;
fun T name = begin name [base2] |> anew;
fun handed_over name = equal (name ^ ": the facts handed over") tops;
fun rule_later name = zero #> x "declare mgp [template]" #> made name 1
  #> check (name ^ ": the instance at the entry") (fn st => exists (String.isSuffix ": R1 a") (bound st)) #> clean name;

val _ = writeln "\nA  the fact handed to the package, no command";
val _ = T "A" |> x "declare gk [extract5]" |> handed_over "A" "gr a, grp a" |> rule_later "A";
val _ = writeln "\nB  the command first; then the statement handed over under another name, or by the name of the instance";
val _ = T "B" |> cmd "h" |> handed_over "B the command: its entries are none" "H a" |> x "declare gk [extract5]" |> handed_over "B" "H a, gr a, grp a" |> rule_later "B";
val _ = T "B'" |> cmd "h" |> x "declare h.tg [extract5]" |> handed_over "B'" "H a, gr a, grp a" |> rule_later "B'";
val _ = writeln "\nC  the saturated command first";
val _ = T "C" |> cmd "(saturated 50) h" |> handed_over "C the command" "H a" |> x "declare gk [extract5]" |> handed_over "C" "H a, gr a, grp a" |> rule_later "C";
val _ = writeln "\nD  the fact first, then the command";
val _ = T "D" |> x "declare gk [extract5]" |> cmd "h" |> handed_over "D" "gr a, grp a, H a" |> rule_later "D";
val _ = writeln "\nE  the rule first";
val _ = T "E" |> x "declare mgp [template]" |> cmd "h" |> x "declare gk [extract5]" |> check "E: the instance is there" (fn st => exists (String.isSuffix ": R1 a") (bound st)) |> clean "E";
val _ = writeln "\nF  as B, the rule met at a merge";
val _ =
  let
    val t1 = T "F1" |> cmd "h" |> x "declare gk [extract5]" |> finish;
    val t2 = begin "F2" [base2] |> x "declare mgp [template]" |> zero |> finish;
  in begin "F" [t1, t2] |> made "F" 1 |> check "F: the instance at the entry" (fn st => exists (String.isSuffix ": R1 a") (bound st)) |> clean "F" end;
val _ = summary ();
