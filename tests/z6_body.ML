(* z6: a variable as an assumption of the trigger premise; the rows say too whether a variable is left open *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hom :: `nat set => nat set => (nat => nat) => bool` img :: `nat set => nat set => (nat => nat) => bool` HP :: `(int => bool) => (int => nat set) => nat set => (int => nat => nat) => bool` Qi :: `int => bool`"
  |> x "consts G :: `int => nat set` K :: `nat set` f :: `int => nat => nat` I :: `int set` G0 :: `nat set` f0 :: `nat => nat`"
  |> clean "the constants" |> finish;
val ax = ax_in st0;
val context = Context.Theory st0 |> Context_Position.set_visible_generic false;
val rP = ax "(PROP ?P ==> hom ?M ?K ?f) ==> PROP ?P ==> img ?M ?K ?f";
val rHP = ax "(!!i. ?P i ==> hom (?G i) ?K (?f i)) ==> HP ?P ?G ?K ?f";
fun R (name, rule, arg, e) = row true context name (rule, 1) (ax arg) e;
val _ = List.app R
 [("PROP ?P, a fact with one premise", rP, "?i : I ==> hom (G ?i) K (f ?i)", Made "?i : I ==> img (G ?i) K (f ?i)"),
  ("PROP ?P, a fact without premises: ?P left open", rP, "hom G0 K f0", Open "PROP ?P ==> img G0 K f0"),
  ("PROP ?P, a fact with two premises: R1", rP, "?i : I ==> Qi ?i ==> hom (G ?i) K (f ?i)", Left),
  (*the assumption closes the premise as it stands: nothing gives the argument's variable, lifted over the parameter, a value*)
  ("?P i, a family over a set", rHP, "?i : I ==> hom (G ?i) K (f ?i)", Made "HP (%i. ?j i : I) (%i. G (?j i)) K (%i. f (?j i))"),
  ("?P i, a family over a predicate", rHP, "Qi ?i ==> hom (G ?i) K (f ?i)", Made "HP (%i. Qi (?j i)) (%i. G (?j i)) K (%i. f (?j i))"),
  ("?P i, a fact without premises: ?P left open", rHP, "hom G0 K f0", Open "HP ?P (%i. G0) K (%i. f0)")];
(*whole hand-overs: where the rule's premise stands, and the tags*)
val _ = begin "T" [st0] |> x "axiomatization where rp [consumes 1, template]: `(PROP P ==> hom M' K' f') ==> PROP P ==> img M' K' f'` and fam: `i : I ==> hom (G i) K (f i)` and plain: `hom G0 K f0`" |> silent
  |> x "lemma True proof -" |> silent |> x "note fam [apply_templates?] plain [apply_templates?]" |> gives "automatic: the family made, the plain fact passed over" 1 []
  |> expect "the instance" [("fam.rp", "?i1 : I ==> img (G ?i1) K (f ?i1)")]
  |> (fn st => (writeln ("      consumes of fam.rp: " ^ nat (Rule_Cases.get_consumes (Proof_Context.get_thm (Toplevel.context_of st) "fam.rp"))); st)) |> x "note plain [apply_templates]" |> gives "by hand at the plain fact" 1 [] |> expect "by hand" [("plain.rp", "PROP ?P ==> img G0 K f0")];
val _ = summary ();
