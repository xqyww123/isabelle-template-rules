(* z1: the unifier of RS reads the context of the walk, and not that of the theory; what it prints in a walk *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts Q :: `nat => bool` QQ :: `nat => bool` R2 :: `nat => nat => bool` W2 :: `(nat => nat) => bool` gg :: `nat => nat` c0 :: nat d0 :: nat"
  |> clean "the constants" |> finish;
val bound = "Unification bound exceeded -- see unify trace for details";
val none = "No template rule applies to the template argument\n  ";
fun proof st = x "lemma True proof -" st;
val t70 = funpow 70 (fn s => "gg (" ^ s ^ ")") "c0";

(*the bound 0 on the theory, 60 in the proof.  One unifier at 60: f = (%x. gg d0)*)
val _ = writeln "\nA   unify_search_bound = 0 on the theory, 60 in the proof";
fun A form = begin "T" [st0] |> x "declare [[unify_search_bound = 0]]" |> x "axiomatization where deep [template]: `Q (f c0) ==> QQ (f d0)` and qd: `Q (gg d0)`" |> silent
  |> proof |> x "note [[unify_search_bound = 60]]" |> silent |> x ("note qd [apply_templates" ^ form ^ "]");
val _ = A "?" |> gives "A automatic" 1 [] |> expect "A automatic" [("qd.deep", "QQ (gg d0)")];
val _ = A "" |> gives "A by hand" 1 [] |> expect "A by hand" [("qd.deep", "QQ (gg d0)")];
(*the other way round: 60 on the theory, 0 in the proof: no unifier is found, when the size is counted and in RS alike*)
val _ = writeln "\nB   unify_search_bound = 60 on the theory, 0 in the proof";
fun B form = begin "T" [st0] |> x "axiomatization where deep [template]: `Q (f c0) ==> QQ (f d0)` and qd: `Q (gg d0)`" |> silent
  |> proof |> x "note [[unify_search_bound = 0]]" |> silent |> x ("note qd [apply_templates" ^ form ^ "]");
val _ = B "?" |> gives "B automatic" 0 [];
val _ = B "" |> gives "B by hand" 0 [none ^ "`Q (gg d0)`"];

(*the same options on the theory and in the proof, the bound 1: of Q (f (g c0)) and Q (gg c0) one unifier is found, f = (%a. gg c0), and
  two branches of the search pass the bound.  So RS is called, and its own search passes the bound too.  g is left open: an automatic application
  passes over the instance, after RS*)
val _ = writeln "\nC   unify_search_bound = 1 everywhere: one unifier, and the search passes the bound";
val two = "axiomatization where two [template]: `Q (f (g c0)) ==> W2 f` and qc: `Q (gg c0)`";
fun C form = begin "T" [st0] |> x "declare [[unify_search_bound = 1]]" |> x two |> silent |> proof |> silent |> x ("note qc [apply_templates" ^ form ^ "]");
val _ = C "?" |> gives "C automatic" 0 [];
val _ = C "" |> gives "C by hand" 1 [] |> expect "C by hand" [("qc.two", "W2 (%a. gg c0)")];
(*for comparison, Isabelle's own OF, which reads the theory*)
val _ = begin "T" [st0] |> x "declare [[unify_search_bound = 1]]" |> x two |> silent |> label "\nC   for comparison: thm two [OF qc]" |> x "thm two [OF qc]" |> says "C OF prints it, once for each branch" [bound, bound];
(*the command, and a completion on the theory*)
val _ = begin "T" [st0] |> x "declare [[unify_search_bound = 1]]" |> x two |> silent |> label "\nC   the command" |> cmd "qc" |> gives "C the command" 1 [];
val _ = begin "T" [st0] |> x "declare [[unify_search_bound = 1]]" |> x "axiomatization where two: `Q (f (g c0)) ==> W2 f` and qc: `Q (gg c0)` and other [template]: `Q x ==> QQ x`" |> silent
  |> label "\nC   a completion" |> cmd "qc" |> silent |> x "declare two [template]" |> gives "C a completion" 1 [];
val _ = summary ();
