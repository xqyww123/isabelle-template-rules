(* sa9: a declaration at theory level whose attribute hands the fact to another package: Isabelle applies it to the theory and to proof contexts of the local
   theory, which end with the command.  The walks there are of one layer and say nothing, and the application on the theory speaks; in a block, a header, a
   named locale and a proof the walk is under the limit and speaks. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val ps = map (fn i => "p" ^ nat i) (1 upto 22);
val lib = begin "Lib" [probe]
  |> x "consts gr :: `nat => bool` grp :: `nat => bool` q :: `nat => bool` qp :: `nat => bool` LP :: `nat => nat => bool` ff :: `nat => nat` a :: nat"
  |> axioms (["gk: `gr a`", "cend: `gr x ==> grp x`", "cq: `q x ==> qp x`", "grow: `gr x ==> gr (ff x)`", "up: `grp x ==> grp (ff x)`", "p0: `grp x ==> LP 0 x`", "tq: `grp x ==> q x`"] @
       map (fn i => "p" ^ nat i ^ ": `grp x ==> LP " ^ nat i ^ " x`") (1 upto 22))
  |> limit 20 |> finish;
val _ = (Cpt5.ask := false; second_rules lib ["cend", "cq"]);
(*up goes round at the entry `grp a`*)
fun T () = begin "T" [lib] |> x "declare up [template_chain] p0 [template]" |> anew;
fun loop fact arg = loop_text fact [("grp " ^ arg, [("up", "grp (ff " ^ arg ^ ")")], ("grp ?x", "grp (ff ?x)"))];
val gk = x "declare gk [extract5]";
val one_layer = "LP 0 a, grp (ff a)";

val _ = writeln "\nY1  at theory level";
val _ = T () |> gk |> clean "Y1" |> says "Y1 nothing is said: one layer has no round" [] |> equal "Y1 the theory has its one layer" props_of one_layer;
val _ = T () |> x "lemma gm [extract5]: `gr a` by (rule gk)" |> clean "Y1'" |> says "Y1' a lemma: nothing is said" [] |> equal "Y1' the theory has its one layer" props_of one_layer;
val _ = writeln "\nY2  in a block";
val _ = T () |> x "context begin" |> gk |> says "Y2 the walk of the block's context is under the limit and speaks" [loop "gr a" "a"] |> x "end" |> equal "Y2 the theory has its one layer" props_of one_layer |> clean "Y2";
val _ = writeln "\nY3  in the header of a block";
val _ = T () |> x "context fixes n :: nat assumes h [extract5]: `gr n` begin" |> says "Y3" [loop "gr n" "n"] |> x "end" |> clean "Y3";
val _ = writeln "\nY4  in a proof";
val _ = T () |> x "lemma True" |> x "proof -" |> x "note gk [extract5]" |> says "Y4" [loop "gr a" "a"] |> clean "Y4";
val _ = writeln "\nY5  in a named locale";
val _ = T () |> x "locale L = fixes n :: nat assumes h: `gr n`" |> anew |> x "declare (in L) h [extract5]" |> says "Y5" [loop "gr n" "n"] |> clean "Y5";

(*22 laws at the entry: the count of `gr a` is 25 when the step at `q a` begins*)
val _ = writeln "\nY6  a stop at theory level";
fun U () = begin "T" [lib] |> anew;
val _ = U () |> templates ps |> x "declare tq [template [extract5]]" |> anew |> gk |> says "Y6 the step at the instance `q a` has its own count: no stop" [] |> clean "Y6";
val _ = second_rules lib ["grow"];
val _ = U () |> gk |> says "Y6' the rules of the second package do not end: the stop is said once, by the application on the theory" [limit_text' "gr a" 20]
  |> equal "Y6' the entries" (nat o number_registered) "20" |> clean "Y6'";
val _ = writeln "\nY7  apply_templates at theory level: the error";
val _ = T () |> no "Y7" "The attribute \"apply_templates\" can only be used in a proof or in the header of a context" "declare gk [apply_templates]";
val _ = summary ();
