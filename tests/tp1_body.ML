(* tp1: the trigger premise without a pattern: the marks of the attribute template_parameter, and the premises of the context.  The part with the block of a
   concept needs the dynamic dispatcher (common.ML) and is left out on an Isabelle without it. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val _ = Block.content := [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("M S", [])])]])];
fun lemma_ n a prop = x ("lemma " ^ n ^ " [" ^ a ^ "]: `" ^ prop ^ "` sorry");
fun both name e st = st |> equal (name ^ ", here") here e |> equal (name ^ ", on the theory") on_thy e;
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty]]"
  |> x "consts M :: `nat => bool` N :: `nat => bool` A :: `nat => bool` B :: `nat => bool` W :: `nat => bool` c :: nat"
  |> x "definition Hom :: `nat => nat => nat => bool` where hom_def [template_parameter]: `Hom a b f = (f = a + b)`"
  |> x "definition Iso :: `nat => nat => nat => bool` where iso_def: `Iso a b f = (f = a + b)`"
  |> x "definition homs :: `nat => nat => nat set` where homs_def [template_parameter]: `homs a b == {f. Hom a b f}`"
  |> x "axiomatization where ah: `A x ==> Hom x y f ==> W f` and ai: `A x ==> Iso x y f ==> W f` and hh: `Hom x y f ==> Hom y z g ==> Hom x z (g + f)` and ac: `A c` and hc: `Hom c c c` and w: `W x` and ab: `A x ==> B x`"
  |> clean "the constants" |> finish;
fun T () = begin "T" [base] |> x "declare [[quick_and_dirty]]";
fun refuses name rule reason shown = no name ("The template rule   \"" ^ rule ^ "\" needs a pattern: " ^ reason ^ "   " ^ space_implode "   " (map quote shown) ^ " Write the trigger premise after \"on\"");
val several = "several of its premises are template parameters";

val _ = writeln "\n1  on the theory";
val AH = "2: [| A ?x; Hom ?x ?y ?f |] ==> W ?f"; val AI = "[| A ?x; Iso ?x ?y ?f |] ==> W ?f"; val HH = "[| Hom ?x ?y ?f; Hom ?y ?z ?g |] ==> Hom ?x ?z (?g + ?f)";
val _ = T () |> x "declare ah [template]" |> equal "1 one marked premise" on_thy AH |> cmd "hc" |> expect "1 one marked premise" [("hc.ah", "A c ==> W c")] |> clean "1 one marked premise";
val _ = T () |> lemma_ "v" "template [simp]" "A x ==> Hom x y f ==> W f" |> equal "1 a lemma" on_thy AH |> clean "1 a lemma";
val _ = T () |> x "declare ah [template_chain! q]" |> equal "1 a chain rule" on_thy AH |> clean "1 a chain rule";
val _ = T () |> lemma_ "v" "template" "A x ==> (!!i. B i ==> Hom i x f) ==> W f" |> equal "1 with parameters and assumptions" on_thy "2: [| A ?x; !!i. B i ==> Hom i ?x ?f |] ==> W ?f"
  |> lemma_ "u" "template" "(Hom x x x ==> A x) ==> B x ==> W x" |> equal "1 an assumption of a premise does not count" on_thy "2: [| A ?x; !!i. B i ==> Hom i ?x ?f |] ==> W ?f; [| Hom ?x ?x ?x ==> A ?x; B ?x |] ==> W ?x" |> clean "1 parameters";
val _ = T () |> lemma_ "v" "template" "A x ==> f : homs x y ==> W f" |> equal "1 a member of a marked set" on_thy "2: [| A ?x; ?f : homs ?x ?y |] ==> W ?f"
  |> lemma_ "u" "template" "A x ==> f : {g. Hom x y g} ==> W f" |> equal "1 of another set" on_thy "2: [| A ?x; ?f : homs ?x ?y |] ==> W ?f; [| A ?x; ?f : {g. Hom ?x ?y g} |] ==> W ?f" |> clean "1 members";
val _ = T () |> refuses "1 several" HH several ["Hom ?x ?y ?f", "Hom ?y ?z ?g"] "declare hh [template]" |> refuses "1 several, a chain rule" HH several ["Hom ?x ?y ?f", "Hom ?y ?z ?g"] "declare hh [template_chain! q [simp]]"
  |> refuses "1 several, a lemma" "[| Hom ?x ?y ?f; A ?y; ?g : homs ?y ?z |] ==> W ?g" several ["Hom ?x ?y ?f", "?g : homs ?y ?z"] "lemma v [template [simp]]: `Hom x y f ==> A y ==> g : homs y z ==> W g` sorry"
  |> refuses "1 several, a bundle" HH several ["Hom ?x ?y ?f", "Hom ?y ?z ?g"] "bundle u = hh [template]" |> x "declare hh [template on `Hom y z g`]" |> equal "1 several, a pattern" on_thy ("2: " ^ HH) |> clean "1 several";
val _ = T () |> x "declare ai [template]" |> equal "1 none" on_thy AI |> x "declare ah [template on `A _`]" |> equal "1 a pattern beside a mark" on_thy (AI ^ "; [| A ?x; Hom ?x ?y ?f |] ==> W ?f")
  |> no "1 no premise" "has no premise that could be its trigger premise" "declare w [template]" |> clean "1 none";
val _ = T () |> x "lemma True proof -" |> x "note ah [template]" |> equal "1 in a proof" here AH |> clean "1 in a proof";
val _ = T () |> x "lemma assumes r [template]: `!!x y f. A x ==> Hom x y f ==> B y` shows True proof -" |> equal "1 in a statement" here "2: [| A ?x; Hom ?x ?y ?f |] ==> B ?y" |> clean "1 in a statement";

val _ = writeln "\n2  in an unnamed context";
fun U As = T () |> x ("context fixes a b h assumes " ^ As ^ " begin");
val _ = U "k: `Hom a b h`" |> lemma_ "v" "template [simp]" "A x ==> W (x + h)" |> equal "2 its premise is marked, here" here "2: [| A ?x; Hom a b h |] ==> W (?x + h)"
  |> equal "2 its premise is marked, on the theory" on_thy "[| Hom ?a ?b ?h; A ?x |] ==> W (?x + ?h)" |> x "end" |> cmd "hc" |> expect "2 its premise is marked" [("hc.v", "A ?x ==> W (?x + c)")] |> clean "2 its premise is marked";
val _ = U "k: `A a`" |> lemma_ "v" "template" "B x ==> Hom x y f ==> W f" |> equal "2 one of its own is marked, here" here "2: [| B ?x; Hom ?x ?y ?f |] ==> W ?f"
  |> equal "2 one of its own is marked, on the theory" on_thy "3: [| A ?a; B ?x; Hom ?x ?y ?f |] ==> W ?f" |> x "end" |> clean "2 one of its own";
val _ = U "k: `Hom a b h`" |> refuses "2 both" "Hom ?x ?y ?f ==> W ?f" several ["Hom a b h", "Hom ?x ?y ?f"] "lemma v [template [simp]]: `Hom x y f ==> W f` sorry"
  |> refuses "2 both, a rule of the theory" "[| A ?x; Hom ?x ?y ?f |] ==> W ?f" several ["Hom a b h", "Hom ?x ?y ?f"] "declare ah [template]" |> clean "2 both";
val _ = U "k: `A a`" |> lemma_ "v" "template" "W a" |> equal "2 none, no premise, here" here "A a ==> W a" |> equal "2 none, no premise, on the theory" on_thy "A ?a ==> W ?a" |> x "end" |> cmd "ac" |> expect "2 none, no premise" [("ac.v", "W c")] |> clean "2 none, no premise";
val _ = U "k: `A a`" |> refuses "2 none, with a premise" "B ?x ==> W ?x" "its context has the premise" ["A a"] "lemma v [template]: `B x ==> W x` sorry"
  |> refuses "2 none, with a premise and a list" "B ?x ==> W ?x" "its context has the premise" ["A a"] "lemma v [template [dest]]: `B x ==> W x` sorry"
  |> refuses "2 none, a rule of the theory" "A ?x ==> B ?x" "its context has the premise" ["A a"] "declare ab [template]" |> refuses "2 none, a bundle" "A ?x ==> B ?x" "its context has the premise" ["A a"] "bundle u = ab [template]"
  |> x "lemma v [template on `B _`]: `B x ==> W x` sorry" |> equal "2 none, a pattern" here "B ?x ==> W ?x" |> x "end" |> clean "2 none, with a premise";
val _ = U "k: `A a` and l: `B b`" |> refuses "2 none, two assumptions" "W a" "its context has the premises" ["A a", "B b"] "lemma v [template]: `W a` sorry" |> x "end" |> clean "2 two assumptions";
val _ = U "k: `A a` and l: `Hom a b h`" |> lemma_ "v" "template" "W a" |> equal "2 two assumptions, one marked" on_thy "2: [| A ?a; Hom ?a ?b ?h |] ==> W ?a" |> x "end" |> clean "2 one marked";
val _ = T () |> x "context fixes a :: nat begin" |> lemma_ "v" "template" "B x ==> W (a + x)" |> equal "2 a context without a premise" on_thy "B ?x ==> W (?a + ?x)" |> x "end" |> clean "2 no assumption";

(*concept evaluates the attribute on the local form of a result, with the premise of the block to come, and then on the theorem that it stores*)
val _ = writeln "\n3  in the block of a concept";
fun C () = T () |> x "concept_block C begin";
val _ =
  if is_none (Concept_Functions.lookup probe) then ()
  else
    let
      val _ = C () |> lemma_ "v" "template [simp]" "A x ==> Hom x S f ==> W f" |> both "3 one marked premise" "3: [| M ?S; A ?x; Hom ?x ?S ?f |] ==> W ?f" |> x "end" |> cmd "hc" |> expect "3 one marked premise" [("hc.v", "[| M c; A c |] ==> W c")] |> clean "3 one";
      val _ = C () |> refuses "3 several" "[| Hom ?x ?y ?f; Hom ?y ?z ?g |] ==> W (?g + S)" several ["Hom ?x ?y ?f", "Hom ?y ?z ?g"] "lemma v [template [simp]]: `Hom x y f ==> Hom y z g ==> W (g + S)` sorry" |> clean "3 several";
      val _ = C () |> lemma_ "v" "template [simp]" "W S" |> both "3 none, no premise" "M ?S ==> W ?S" |> x "end" |> clean "3 none, no premise";
      val _ = C () |> refuses "3 none, with a premise" "A ?x ==> W (?x + S)" "its context has the premise" ["M S"] "lemma v [template]: `A x ==> W (x + S)` sorry"
        |> refuses "3 none, a chain rule" "A ?x ==> N S" "its context has the premise" ["M S"] "lemma v [template_chain [simp]]: `A x ==> N S` sorry"
        |> x "lemma v [template on `M _`]: `A x ==> W (x + S)` sorry" |> both "3 none, a pattern" "[| M ?S; A ?x |] ==> W (?x + ?S)" |> x "end" |> clean "3 none, with a premise";
      val _ = C () |> x "context fixes k assumes k: `A k` begin" |> refuses "3 a context in the block" "W (k + S)" "its context has the premises" ["M S", "A k"] "lemma v [template]: `W (k + S)` sorry" |> x "end" |> x "end" |> clean "3 a context in the block";
      val _ = C () |> x "declare ah [template]" |> both "3 a rule of the theory" AH |> x "end" |> clean "3 a rule of the theory";
      val _ = C () |> x "definition P where p_def [template_parameter]: `P x = Hom x S x`" |> lemma_ "v" "template" "A x ==> P x ==> W x"
        |> both "3 a constant defined in the block" "3: [| M ?S; A ?x; C.P ?S ?x |] ==> W ?x" |> x "end" |> clean "3 a constant defined in the block";
      val _ = T () |> x "declare hom_def [template_parameter del]" |> x "consts dummy :: nat" |> x "axiomatization where md: `M x = (x = x)`" |> x "declare md [template_parameter]" |> x "concept_block C begin"
        |> lemma_ "v" "template" "A x ==> W (x + S)" |> both "3 the predicate of the concept is marked" "[| M ?S; A ?x |] ==> W (?x + ?S)" |> x "end" |> clean "3 the predicate is marked";
    in () end;

val _ = writeln "\n4  a template rule in a list: the trigger premise of the outer rule has come";
val rl = "axiomatization where rl: `A x ==> Hom x y f ==> N y ==> Hom y z g ==> W (f + g)`";
val _ = T () |> x rl |> x "declare rl [template on `A _` [template on `Hom _ z _`]]" |> cmd "ac" |> equal "4 a pattern" on_thy "[| A ?x; Hom ?x ?y ?f; N ?y; Hom ?y ?z ?g |] ==> W (?f + ?g); 3: [| Hom c ?y ?f; N ?y; Hom ?y ?z ?g |] ==> W (?f + ?g)" |> clean "4 a pattern";
val _ = T () |> x rl |> x "declare rl [template on `Hom x _ _` [template]]" |> cmd "hc" |> equal "4 the marked one that is left" on_thy "2: [| A ?x; Hom ?x ?y ?f; N ?y; Hom ?y ?z ?g |] ==> W (?f + ?g); 3: [| A c; N c; Hom c ?z ?g |] ==> W (c + ?g)" |> clean "4 the marked one that is left";
val _ = T () |> x rl |> no "4 several are left" "needs a pattern: several of its premises are template parameters   \"Hom x ?y ?f\"   \"Hom ?y ?z ?g\"" "declare rl [template on `A _` [template]]" |> clean "4 several are left";
val _ = T () |> x "declare ah [template [template]]" |> cmd "hc" |> equal "4 none is left" on_thy (AH ^ "; A c ==> W c") |> clean "4 none is left";
fun in_list rule inst msg = "Error in the attribute list of the template rule \<open>" ^ rule ^ "\<close>, applied to its instance \<open>" ^ inst ^ "\<close>: " ^ msg;
val _ = T () |> no "4 no premise is left" (in_list "A ?x ==> B ?x" "B x" "The template rule   \"B x\" has no premise that could be its trigger premise") "declare ab [template [template [simp]]]"
  |> no "4 a pattern that fits none that is left" (in_list "[| A ?x; Hom ?x ?y ?f |] ==> W ?f" "A x ==> W f" "The pattern   \"B _\" fits no premise of the template rule   \"A x ==> W f\"") "declare ah [template [template on `B _` [simp]]]"
  |> equal "4 no rule" on_thy "" |> clean "4 no premise is left";
val _ = U "k: `B a`" |> no "4 the context's premise is still to come" "needs a pattern: its context has the premise   \"B a\"" "lemma v [template [template]]: `A x ==> Hom x y f ==> W f` sorry"
  |> lemma_ "v" "template [template on `A _`]" "A x ==> Hom x y f ==> W f" |> x "end" |> clean "4 the context's premise is still to come";

(*a bundle is declared where the rule has no trigger premise: nothing is said there, and Isabelle closes its list unread*)
val _ = T () |> x "bundle u = w [template [simp]]" |> x "context fixes a assumes k: `A a` begin"
  |> no "4 a list that was closed unread" ("The attribute list of the template rule \<open>A a ==> W ?x\<close> could not be read: Isabelle has evaluated it before the trigger premise was there. " ^
    "Declare the stored theorem in a command of its own: \"lemmas x = ...\" and then \"declare x [template ...]\"") "unbundle u"
  |> x "declare w [template [simp]]" |> equal "4 the way around" on_thy "A ?a ==> W ?x" |> x "end" |> clean "4 a list that was closed unread";

val _ = writeln "\n5  the attribute";
fun bad name prop text = no name ("Bad template parameter: the conclusion is not an equation with a constant other than \"=\" at the head of its left side   \"" ^ prop ^ "\"") text;
val _ = T () |> bad "5 no equation" "A ?x ==> B ?x" "declare ab [template_parameter]" |> bad "5 no constant" "?f ?x = ?f ?x" "lemma v [template_parameter]: `f x = f x` for f by (rule refl)"
  |> bad "5 an abbreviation of an equation" "surj ?f = (ALL y. EX x. y = ?f x)" "declare surj_def [template_parameter]"
  |> bad "5 a constant on the right only" "?x = c" "lemma v [template_parameter]: `x = c` sorry" |> bad "5 del at no equation" "A ?x ==> B ?x" "declare ab [template_parameter del]"
  |> bad "5 in a context" "h = h" "context fixes h :: nat begin lemma v [template_parameter]: `h = h` by (rule refl)" |> clean "5 errors";
val _ = T () |> x "declare hom_def [template_parameter del]" |> x "declare ah [template]" |> equal "5 del" on_thy "[| A ?x; Hom ?x ?y ?f |] ==> W ?f" |> x "declare hom_def [template_parameter add]" |> x "declare ah [template]"
  |> equal "5 add again: a mark does not touch the rule before it" on_thy ("[| A ?x; Hom ?x ?y ?f |] ==> W ?f; " ^ AH) |> clean "5 del";
val _ = T () |> x "lemma v [template_parameter]: `A y ==> Iso a b f = Iso a b f` by (rule refl)" |> x "declare ai [template]" |> equal "5 an equation with a premise" on_thy "2: [| A ?x; Iso ?x ?y ?f |] ==> W ?f" |> clean "5 premise";
val _ = T () |> x "inductive_set evs :: `nat set` where e0: `0 : evs` | es: `n : evs ==> Suc n : evs`" |> x "declare evs.simps [template_parameter]" |> lemma_ "v" "template" "x : S ==> x : evs ==> W x"
  |> equal "5 an equation for the members of a set" on_thy "2: [| ?x : ?S; ?x : evs |] ==> W ?x" |> clean "5 members";
val _ = T () |> x "inductive ev :: `nat => bool` where e0: `ev 0` | es: `ev n ==> ev (Suc n)`" |> x "declare ev.simps [template_parameter]" |> lemma_ "v" "template" "A x ==> ev x ==> W x"
  |> equal "5 inductive" on_thy "2: [| A ?x; ev ?x |] ==> W ?x" |> clean "5 inductive";
val _ = T () |> x "fun odds :: `nat => bool` where `odds 0 = False` | `odds (Suc n) = (~ odds n)`" |> x "declare odds.simps [template_parameter]" |> lemma_ "v" "template" "A x ==> odds x ==> W x"
  |> equal "5 fun" on_thy "2: [| A ?x; odds ?x |] ==> W ?x" |> clean "5 fun";
val _ = T () |> x "primrec oddp :: `nat => bool` where odd0 [template_parameter]: `oddp 0 = False` | `oddp (Suc n) = (~ oddp n)`" |> lemma_ "v" "template" "A x ==> oddp x ==> W x"
  |> equal "5 primrec" on_thy "2: [| A ?x; oddp ?x |] ==> W ?x" |> clean "5 primrec";
val _ = T () |> x "lemma True proof -" |> x "define P where p_def: `P = (%x::nat. x = x)`" |> no "5 a local definition" "Bad template parameter" "note p_def [template_parameter]" |> x "note iso_def [template_parameter]" |> x "note ai [template]"
  |> equal "5 in a proof" here "2: [| A ?x; Iso ?x ?y ?f |] ==> W ?f" |> clean "5 in a proof";

val _ = writeln "\n6  definitions in a local theory: at which levels the constant is marked";
val def = "definition P where p_def [template_parameter]: `P x = Hom x q x`"; fun use n = lemma_ n "template" "A x ==> P x ==> W x";
val _ = T () |> x "context fixes q :: nat begin" |> x def |> use "v" |> equal "6 a context with fixes, here" here "2: [| A ?x; local.P ?x |] ==> W ?x" |> x "end" |> lemma_ "u" "template" "B x ==> P q x ==> W x"
  |> equal "6 a context with fixes, on the theory" on_thy "2: [| A ?x; P ?q ?x |] ==> W ?x; 2: [| B ?x; P ?q ?x |] ==> W ?x" |> clean "6 a context with fixes";
val _ = T () |> x "locale L = fixes q :: nat" |> x "context L begin" |> x def |> use "v" |> equal "6 a locale" here "2: [| A ?x; P ?x |] ==> W ?x" |> x "end" |> equal "6 a locale, on the theory" on_thy "" |> lemma_ "u" "template" "B x ==> L.P q x ==> W x"
  |> equal "6 a locale, no mark on the theory" on_thy "[| B ?x; L.P ?q ?x |] ==> W ?x" |> x "context L begin" |> equal "6 a locale opened again" here "[| B ?x; L.P ?q ?x |] ==> W ?x; 2: [| A ?x; P ?x |] ==> W ?x" |> x "end" |> clean "6 a locale";
val _ = T () |> x "locale L = fixes q :: nat" |> x "definition (in L) p_def [template_parameter]: `P x = Hom x q x`" |> x "lemma (in L) v [template]: `A x ==> P x ==> W x` sorry" |> x "interpretation i: L c ."
  |> equal "6 an interpretation" on_thy "2: [| A ?x; i.P ?x |] ==> W ?x" |> lemma_ "u" "template" "B x ==> L.P q x ==> W x" |> equal "6 the mark comes with it" on_thy "2: [| A ?x; i.P ?x |] ==> W ?x; 2: [| B ?x; L.P ?q ?x |] ==> W ?x" |> clean "6 an interpretation";

val _ = writeln "\n7  theories that are merged, and the same source run again";
val _ =
  let
    val a = T () |> x "declare iso_def [template_parameter]" |> finish;
    val b = begin "B" [base] |> x "declare [[quick_and_dirty]]" |> x "declare hom_def [template_parameter del]" |> x "declare ai [template]" |> finish;
  in
    begin "M" [a, b] |> equal "7 the rule declared without the mark" on_thy AI |> x "declare ai [template] ah [template]"
    |> equal "7 the marks of both" on_thy (AI ^ "; 2: " ^ AI ^ "; " ^ AH) |> clean "7 a merge"
  end;
(*known: the source is evaluated again with the marks that are there then: that of a locale's fact, and one in a list at each instance*)
val _ = T () |> x "locale L = fixes q :: nat" |> x "lemma (in L) v [template]: `A x ==> Iso x q f ==> W f` sorry" |> x "context L begin" |> equal "7 a locale" here "[| A ?x; Iso ?x q ?f |] ==> W ?f" |> x "end"
  |> x "declare iso_def [template_parameter]" |> x "context L begin" |> equal "7 a locale, a mark since" here "2: [| A ?x; Iso ?x q ?f |] ==> W ?f" |> x "end" |> x "interpretation i: L c ." |> equal "7 an interpretation, a mark since" on_thy "2: [| A ?x; Iso ?x c ?f |] ==> W ?f" |> clean "7 a locale";
val _ = T () |> x "locale L = fixes q :: nat" |> x "lemma (in L) v [template [simp]]: `Hom x y f ==> Iso x q f ==> W f` sorry" |> x "declare iso_def [template_parameter]" |> x "context L begin" |> equal "7 a locale, now with two marked premises" here "[| Hom ?x ?y ?f; Iso ?x q ?f |] ==> W ?f" |> x "end"
  |> x "interpretation i: L c ." |> equal "7 an interpretation, now with two marked premises" on_thy "[| Hom ?x ?y ?f; Iso ?x c ?f |] ==> W ?f" |> clean "7 two marked premises";
val _ = T () |> x "lemma v: `Hom x y f ==> Iso x y f ==> W f` sorry" |> x "bundle u = v [template]" |> x "declare iso_def [template_parameter]" |> x "unbundle u" |> equal "7 a bundle, now with two marked premises" on_thy "[| Hom ?x ?y ?f; Iso ?x ?y ?f |] ==> W ?f" |> clean "7 a bundle";
val _ = T () |> x "axiomatization where ri: `A x ==> B y ==> Iso x y f ==> W f`" |> x "declare ri [template on `A _` [template]]" |> x "declare iso_def [template_parameter]" |> cmd "ac"
  |> equal "7 a rule in a list, a mark since" on_thy "[| A ?x; B ?y; Iso ?x ?y ?f |] ==> W ?f; 2: [| B ?y; Iso c ?y ?f |] ==> W ?f" |> clean "7 a rule in a list";
val _ = T () |> x "context notes iso_def [template_parameter] begin" |> lemma_ "v" "template" "A x ==> Iso x y f ==> W f" |> equal "7 a mark of a header, here" here ("2: " ^ AI) |> equal "7 a mark of a header, on the theory" on_thy AI |> x "end" |> clean "7 a mark of a header";
val _ = T () |> x "locale L = fixes q :: nat" |> x "lemma (in L) v [template]: `B x ==> W (x + q)` sorry" |> x "context fixes a assumes k: `A a` begin" |> x "interpretation i: L a ." |> equal "7 an interpretation in a context with a premise" here "B ?x ==> W (?x + a)" |> x "end" |> clean "7 an interpretation in a context";
val _ = T () |> x "locale L = fixes q :: nat" |> x "lemma (in L) v [template]: `B x ==> W (x + q)` sorry" |> x "context fixes a b h assumes k: `Hom a b h` begin" |> x "interpretation i: L a ." |> equal "7 an interpretation in a context with a marked premise" here "2: [| B ?x; Hom a b h |] ==> W (?x + a)" |> x "end" |> clean "7 an interpretation in a context with a marked premise";
val _ = summary ();
