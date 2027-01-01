(* bd2: the trigger premise where concept evaluates the attributes of a block's fact on its local form: it is that of the theorem as it is stored, with the
   premise of the block in front, and the list is read at its instance.  M and N are the predicates of concepts; the trigger premise without a pattern
   is tp1's. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
val _ = Block.content := [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("M S", [])])]])];
(*what the attributes of a list receive*)
val seen = Unsynchronized.ref ([]: string list);
fun see context th = (Unsynchronized.change seen (cons (show (Context.proof_of context) th)); th);
fun sees name props st =
  let val s = distinct (op =) (rev (! seen)); val _ = seen := [] in
    writeln ("      sees: " ^ space_implode " | " s ^ (if s = props then "" else "      <<< expected: " ^ space_implode " | " props)); verdict name (s = props); st end;
fun both name e st = st |> equal (name ^ ", in the block") here e |> equal (name ^ ", on the theory") on_thy e;
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty]]"
  |> x "consts M :: `nat => bool` N :: `nat => bool` K :: `nat => nat => bool` L :: `nat => bool` B :: `nat => bool` W :: `nat => bool` R :: `nat => nat => bool` g :: `nat => nat => nat` c :: nat"
  |> x "axiomatization where mc: `M c` and nc: `N c` and lc: `L c` and kc: `K c c` and wl: `L x ==> W x` and r2: `L x ==> W x ==> B x` and rn: `K x y ==> N x ==> W y ==> B y` and w0: `W c`"
  |> (fn st => state_of (Toplevel.theory_of st
    |> fold (fn c => Concept.add_predicate (Sign.full_bname (Toplevel.theory_of st) c)) ["M", "N"]
    |> Attrib.setup (Binding.name "see") (Scan.succeed (Thm.rule_attribute [] see)) ""))
  |> finish;
fun T () = (seen := []; begin "T" [base]) |> x "declare [[quick_and_dirty]]";
fun C () = T () |> x "concept_block C begin";
fun lemma_ n a prop = x ("lemma " ^ n ^ " [" ^ a ^ "]: `" ^ prop ^ "` sorry");
(*a lemma of the block: the rule that is stored, its list, and the instance at which the list was read*)
fun case_ name a prop (stored, list, read) =
  C () |> label ("\n" ^ name) |> lemma_ "v" a prop |> sees (name ^ ", read at") read |> both name stored |> equal (name ^ ", the list") lists_here list |> x "end" |> clean name;

val _ = writeln "\n1  the list in the block of a concept";
val _ = case_ "1 [dest], one own premise" "template on `M _` [see, dest]" "L x ==> W x" ("[| M ?S; L ?x |] ==> W ?x", "[see, dest]", ["L ?x ==> W ?x"])
  |> cmd "mc" |> expect "1 the instance" [("mc.v", "L ?x ==> W ?x")] |> ok "1 it is a dest rule" "lemma `L c ==> W c` by (drule mc.v)" |> ok "1 by the list" "lemma `L c ==> (W c ==> False) ==> False` by blast";
val _ = case_ "1 [simp], one own premise" "template on `M _` [see, simp]" "L x ==> W x" ("[| M ?S; L ?x |] ==> W ?x", "[see, simp]", ["L ?x ==> W ?x"])
  |> cmd "mc" |> ok "1 by simp" "lemma `L c ==> W c` by simp";
val _ = case_ "1 a pattern that names the variable of the block" "template on `M S` [see, simp]" "L x ==> W x" ("[| M ?S; L ?x |] ==> W ?x", "[see, simp]", ["L ?x ==> W ?x"]);
val _ = case_ "1 [simp], no own premise" "template [see, simp]" "W S" ("M ?S ==> W ?S", "[see, simp]", ["W S"]) |> cmd "mc" |> ok "1 by simp again" "lemma `W c` by simp";
val _ = case_ "1 [intro], no own premise" "template [see, intro]" "W S" ("M ?S ==> W ?S", "[see, intro]", ["W S"]);
val _ = case_ "1 a chain rule" "template_chain q [see, simp]" "N S" ("M ?S ==> N ?S", "[see, simp] chain q", ["N S"]);
val _ = case_ "1 a pattern for the lemma's own premise" "template on `W _` [see, dest]" "L x ==> W x ==> B x" ("3: [| M ?S; L ?x; W ?x |] ==> B ?x", "[see, dest]", ["L x ==> B x"])
  |> cmd "w0" |> expect "1 its instance" [("w0.v", "[| M ?S; L c |] ==> B c")];
val _ = C () |> label "\n1  a lemma that is proved: with the premise of the block as a hypothesis, and without" |> x "lemma v [template on `M _` [see, dest]]: `L x ==> W x` by (insert ax) (erule wl)" |> sees "1 proved" ["L ?x ==> W ?x"]
  |> x "lemma u [template [see, simp]]: `M S` by (rule ax)" |> sees "1 its axiom" ["M S"] |> both "1 proved" "[| M ?S; L ?x |] ==> W ?x; M ?S ==> M ?S" |> clean "1 proved";
val _ = C () |> no "1 a pattern that fits nothing" "fits no premise of the template rule   \"[| M ?S; L ?x |] ==> W ?x\"" "lemma v [template on `B _` [see, simp]]: `L x ==> W x` sorry";

val _ = writeln "\n2  the rule that is kept with the local form: the premise of the block put back as the last one, with the tags and the name of the lemma";
fun tags th = nat (Rule_Cases.get_consumes th) ^ ": " ^ space_implode " " (map (#1 o #1) (#1 (Rule_Cases.get th))) ^ "; " ^ Thm_Name.short (Thm.get_name_hint th);
fun sources ctxt text = #1 (Scan.error (Scan.finite Token.stopper Parse.attribs) (filter Token.is_proper (Token.explode (Thy_Header.get_keywords' ctxt) Position.none text)))
  |> map (Attrib.check_src ctxt);
(*concept's evaluation of an attribute at the local form of a theorem, where the premises As come in front of it*)
fun at_local_form ctxt As a th =
  Attrib.local_notes "" [((Binding.name "h", sources ctxt (bq a)), [([th], [])])] (Block.Coming.put (SOME As) (Context_Position.not_really ctxt)) |> #2;
fun kept name context a prop expected =
  let
    val ctxt = Toplevel.context_of (C () |> context);
    val th = Skip_Proof.make_thm (Proof_Context.theory_of ctxt) (Syntax.read_prop ctxt prop) |> Drule.export_without_context |> Thm.put_name_hint ("T.v", 0);
    val ctxt' = at_local_form ctxt (Assumption.all_assms_of ctxt) a th;
    val got = Tpl.rules_of (Context.Proof ctxt') |> map (fn {th, trigger, ...} => nat trigger ^ ": " ^ show ctxt' (Thm.transfer' ctxt' th) ^ " | " ^ tags th);
  in ignore (T () |> equal name (K (commas got)) expected) end;
val cases_ = "K x y ==> (L x ==> W y) ==> (L y ==> W y) ==> W y"; val cases' = "K ?x ?y; L ?x ==> W ?y; L ?y ==> W ?y";
val _ = kept "2 consumes and case_names" I "[consumes 1, case_names a b, template on `M _`]" cases_ ("4: [| " ^ cases' ^ "; M S |] ==> W ?y | 1: a b; T.v");
val _ = kept "2 none" I "[template]" "W c" "1: M S ==> W c | 0: 1; T.v";
val _ = kept "2 the assumption of a context in the block" (x "context fixes k assumes k: `K k k` begin") "[consumes 1, case_names a b, template on `K k _`]" cases_ ("4: [| " ^ cases' ^ "; K k k |] ==> W ?y | 1: a b; T.v");
val _ = kept "2 an own premise" I "[consumes 1, case_names a b, template on `K _ _`]" cases_ ("1: [| " ^ cases' ^ " |] ==> W ?y | 1: a b; T.v");
val _ = C () |> lemma_ "v" "consumes 1, case_names a b, template on `M _` [see, cases pred: K]" cases_ |> sees "2 at the lemma" ["[| " ^ cases' ^ " |] ==> W ?y"] |> clean "2";

val _ = writeln "\n3  an unnamed context in the block";
fun nested name a (stored, read) =
  C () |> x "context fixes k assumes k: `K k k` begin" |> lemma_ "v" a "L x ==> W x" |> sees (name ^ ", read at") read |> both name stored |> x "end" |> x "end" |> clean name;
val stored = "[| M ?S; K ?k ?k; L ?x |] ==> W ?x"; val whole = "L ?x ==> W ?x";
val _ = nested "3 a pattern for the premise of the block" "template on `M _` [see, dest]" (stored, [whole]) |> cmd "mc" |> expect "3 the block" [("mc.v", "[| K ?k ?k; L ?x |] ==> W ?x")];
val _ = nested "3 a pattern for the assumption of the context" "template on `K _ _` [see, dest]" ("2: " ^ stored, [whole]) |> cmd "kc" |> expect "3 the assumption" [("kc.v", "[| M ?S; L ?x |] ==> W ?x")];
val _ = nested "3 a pattern for the lemma's own premise" "template on `L x` [see, simp]" ("3: " ^ stored, ["W x"]);
(*the premises are looked at as they are stored, with the definitions of the context expanded*)
fun defined name a = T () |> x "definition K' :: `nat => nat => bool` where [template_parameter]: `K' x y = K x y`" |> x "concept_block C begin" |> x "context fixes h defines h_def: `h == K' c` begin"
  |> lemma_ "v" a "L x ==> h x ==> B x" |> sees (name ^ ", read at") ["L x ==> B x"] |> both name "3: [| M ?S; L ?x; K' c ?x |] ==> B ?x" |> x "end" |> x "end" |> clean name;
val _ = defined "3 a pattern, the predicate behind a definition" "template on `K' _ _` [see, simp]";
val _ = defined "3 a mark, the predicate behind a definition" "template [see, simp]";

val _ = writeln "\n4  terms of a list that name the variables of the block";
val _ = C () |> forget |> lemma_ "v" "template on `M _` [shows_arg `g S x`]" "L x ==> R S x" |> args_are "4 in the block" "g S x at L ?x ==> R S ?x"
  |> lemma_ "u" "template on `L x` [shows_arg `g S x`]" "L x ==> R S x" |> args_are "4 at an own premise" "g S x at R S x" |> x "end" |> forget
  |> cmd "mc" |> args_are "4 at a fact" "g c ?x at L ?x ==> R c ?x" |> cmd "lc" |> args_are "4 at the own premise" "g ?S c at M ?S ==> R ?S c";
val _ = C () |> x "context fixes k assumes k: `K k k` begin" |> forget |> lemma_ "v" "template on `M _` [shows_arg `g S k`]" "R S k" |> args_are "4 in a context in the block" "g S k at R S k" |> x "end" |> x "end"
  |> forget |> cmd "mc" |> args_are "4 at the fact" "g c ?k at K ?k ?k ==> R c ?k";

val _ = writeln "\n5  a list inside a list: the trigger premise of the outer rule is no premise of the inner one";
fun inner name context a read = C () |> context |> lemma_ "v" a "L x ==> W x ==> B x" |> sees name read |> x "end" |> clean name;
val _ = C () |> lemma_ "v" "template on `M _` [template [OF w0, see]]" "L x ==> W c ==> B x" |> sees "5 the block's, then the first" ["B x"] |> x "end" |> clean "5 the block's, then the first";
val _ = inner "5 the block's, then the lemma's own" I "template on `M _` [template [see]]" ["W x ==> B x"];
val _ = inner "5 the lemma's own, then the block's" I "template on `L _` [template on `M _` [see]]" ["W x ==> B x"];
val _ = inner "5 three" I "template on `W _` [template on `M _` [template [see]]]" ["B x"];
val k = x "context fixes k assumes k: `K k k` begin"; fun in_k name a read = C () |> k |> lemma_ "v" a "L x ==> W x ==> B x" |> sees name read |> x "end" |> x "end" |> clean name;
val _ = in_k "5 the block's, then the context's" "template on `M _` [template on `K _ _` [see]]" ["[| L ?x; W ?x |] ==> B ?x"];
val _ = in_k "5 the context's, then the block's" "template on `K _ _` [template on `M _` [see]]" ["[| L ?x; W ?x |] ==> B ?x"];
val _ = in_k "5 the two, then the lemma's own" "template on `M _` [template on `K _ _` [template [see]]]" ["W x ==> B x"];
val _ = C () |> lemma_ "v" "template on `M _` [template [see, dest]]" "L x ==> W x ==> B x" |> x "end" |> cmd "mc" |> cmd "lc" |> expect "5 the instances" [("mc.v", "[| L ?x; W ?x |] ==> B ?x"), ("lc.v", "W c ==> B c")];

fun U () = T () |> x "context fixes S assumes ax: `M S` begin";
fun in_u name texts = U () |> x "lemma r: `L x ==> B x` sorry" |> x texts |> x "end" |> cmd "lc" |> cmd "mc" |> ok name "lemma `B c` by simp" |> clean name;
val _ = in_u "5 an unnamed context, lemmas" "lemmas v [template on `L _` [template [simp]]] = r";
val _ = in_u "5 an unnamed context, declare, a pattern for its assumption" "declare r [template on `L _` [template on `M _` [simp]]]";
val _ = U () |> lemma_ "v" "template on `L _` [template on `M _` [OF w0, see]]" "L x ==> W c ==> B x" |> sees "5 an unnamed context, then its assumption" ["B x"] |> x "end" |> clean "5 an unnamed context";
val _ = T () |> lemma_ "v" "template [where y = `c` for x, see]" "L x ==> K x y" |> sees "5 a list fixes the name of a variable of the rule" ["K x c"] |> clean "5 for";
val _ = T () |> x "locale Q = fixes q :: nat assumes q: `M q`" |> x "lemma (in Q) r [template]: `L x ==> B x` sorry" |> x "context fixes S assumes ax: `M S` begin" |> x "lemma True proof -" |> x "interpret Q c sorry"
  |> equal "5 interpret in a proof in an unnamed context" here "L ?x ==> B ?x";

val _ = writeln "\n6  a theorem of the theory declared in the block is stored as it is";
val _ = C () |> x "declare r2 [template [see]]" |> sees "6 declare" ["W x ==> B x"] |> both "6 declare" "[| L ?x; W ?x |] ==> B ?x"
  |> no "6 no premise" "has no premise that could be its trigger premise" "declare w0 [template [simp]]" |> no "6 no premise fits" "fits no premise of the template rule" "declare r2 [template on `M _` [simp]]";

val _ = writeln "\n7  a concept premise that is not the first; whether a predicate is a concept plays no part";
val _ = T () |> x "declare rn [template]" |> equal "7 no pattern" on_thy "[| K ?x ?y; N ?x; W ?y |] ==> B ?y";
val _ = T () |> x "declare rn [template on `N _` [see]]" |> sees "7 on the theory" ["[| K x ?y; W ?y |] ==> B ?y"] |> equal "7 on the theory" on_thy "2: [| K ?x ?y; N ?x; W ?y |] ==> B ?y" |> cmd "nc" |> expect "7 the instance" [("nc.rn", "[| K c ?y; W ?y |] ==> B ?y")] |> clean "7";
val _ = T () |> x "context fixes k assumes k: `L k` begin" |> lemma_ "v" "template on `N x` [see]" "K x y ==> N x ==> B y" |> sees "7 in an unnamed context, and on the theory" ["K x ?y ==> B ?y", "[| L ?k; K x ?y |] ==> B ?y"]
  |> equal "7 in the context" here "2: [| K ?x ?y; N ?x |] ==> B ?y" |> equal "7 on the theory from it" on_thy "3: [| L ?k; K ?x ?y; N ?x |] ==> B ?y" |> x "end" |> clean "7 a context";
val _ = T () |> x "context fixes k assumes k: `L k` and n: `N k` begin" |> lemma_ "v" "template on `N x` [see]" "K x y ==> N x ==> B y" |> sees "7 beside an assumption that is one" ["K x ?y ==> B ?y", "[| L ?k; N ?k; K x ?y |] ==> B ?y"]
  |> equal "7 in that context" here "2: [| K ?x ?y; N ?x |] ==> B ?y" |> equal "7 on the theory" on_thy "4: [| L ?k; N ?k; K ?x ?y; N ?x |] ==> B ?y" |> x "end" |> clean "7 an assumption";
val _ = T () |> x "lemma True proof -" |> x "note rn [template on `N _`]" |> equal "7 in a proof" here "2: [| K ?x ?y; N ?x; W ?y |] ==> B ?y";
val _ = T () |> x "locale Q = fixes q :: nat assumes q: `M q`" |> x "lemma (in Q) v [template on `N _`]: `K x y ==> N x ==> B q` sorry" |> x "context Q begin" |> equal "7 in a locale" here "2: [| K ?x ?y; N ?x |] ==> B q" |> x "end" |> clean "7 a locale";
val _ = T () |> x "lemma v [template on `N _`]: `K x y ==> (!!i. L i ==> N i) ==> B y` sorry" |> equal "7 one with parameters and assumptions" on_thy "2: [| K ?x ?y; !!i. L i ==> N i |] ==> B ?y";
val _ = C () |> lemma_ "v" "template on `N _`" "K x y ==> N x ==> B y" |> both "7 in the block of a concept" "3: [| M ?S; K ?x ?y; N ?x |] ==> B ?y";

(*the context of a header is no local theory*)
val _ = writeln "\n8  the header of a concept";
val _ =
  let
    val st = T ();
    val (_, ctxt0) = Variable.add_fixes ["S"] (Proof_Context.init_global (Toplevel.theory_of st)); val A = Syntax.read_prop ctxt0 "M S";
    val ([_, h], ctxt) = Assumption.add_assumes (map (Thm.cterm_of ctxt0) [A, Syntax.read_prop ctxt0 "L c ==> W S"]) ctxt0;
    val ctxt' = at_local_form ctxt [Thm.cterm_of ctxt A] "[template on `M _` [see, dest]]" h;
  in st |> sees "8 the header" ["L c ==> W S"] |> equal "8 the rule" (fn _ => commas (rules_in (Context.Proof ctxt'))) "2: [| L c; M S |] ==> W S" end;

val _ = writeln "\n9  lemmas, declare and bundle at the local form of a fact of the block: the premise of the block is still to come there too";
(*b has no premise of its own, w one, m is marked*)
fun D () = C () |> x "lemma b: `W S` sorry" |> x "lemma w: `L x ==> W S` sorry" |> x "lemma m: `L x ==> K x y ==> W S` sorry";
fun at_command name text stored read = D () |> label ("\n" ^ name) |> x text |> sees (name ^ ", read at") read |> both name stored |> x "end" |> clean name;
val no_own = "M ?S ==> W ?S"; val an_own = "[| M ?S; L ?x |] ==> W ?S";
val _ = at_command "9 lemmas" "lemmas v [template [see, simp]] = b" no_own ["W S"] |> cmd "mc" |> expect "9 lemmas" [("mc.v", "W c")] |> ok "9 lemmas, by simp" "lemma `W c` by simp";
val _ = at_command "9 declare, a pattern" "declare b [template on `M _` [see, simp]]" no_own ["W S"];
val _ = at_command "9 a chain rule" "lemmas v [template_chain! q [see, simp]] = b" no_own ["W S"];
val _ = at_command "9 an own premise, [dest]" "lemmas v [template on `M _` [see, dest]] = w" an_own ["L ?x ==> W S"] |> cmd "mc" |> ok "9 it is a dest rule" "lemma `L c ==> W c` by (drule mc.v)";
val _ = at_command "9 a pattern for the own premise" "declare w [template on `L _` [see, simp]]" ("2: " ^ an_own) ["W S"];
val _ = at_command "9 a list inside a list, the block's in it" "lemmas v [template on `L _` [template [see, simp]]] = w" ("2: " ^ an_own) ["W S"] |> cmd "lc" |> cmd "mc" |> ok "9 a list inside a list, by simp" "lemma `W c` by simp" |> said "9 a list inside a list, nothing said" [];
val _ = at_command "9 a list inside a list, the block's first" "declare w [template on `M _` [template [see, simp]]]" an_own ["W S"];
val _ = D () |> x "bundle u = b [template [see, simp]]" |> sees "9 bundle, read at" ["W S"] |> both "9 bundle, not included" "" |> x "unbundle u" |> equal "9 bundle, included" here no_own |> x "end" |> clean "9 bundle";
val _ = D () |> k |> x "lemmas v [template on `M _` [see, simp]] = k" |> sees "9 a context in the block, read at" ["K k k"] |> both "9 a context in the block" "[| M ?S; K ?k ?k |] ==> K ?k ?k" |> x "end" |> x "end" |> clean "9 a context in the block";
fun needs rule ps = "The template rule   \"" ^ rule ^ "\" needs a pattern: its context has the premise" ^ (if length ps = 1 then "" else "s") ^ implode (map (fn p => "   \"" ^ p ^ "\"") ps) ^ " Write the trigger premise after \"on\"";
val _ = D () |> no "9 an own premise, no pattern" (needs "L ?x ==> W S" ["M S"]) "lemmas v [template [see, simp]] = w" |> no "9 the same without a list" (needs "L ?x ==> W S" ["M S"]) "declare w [template]"
  |> k |> no "9 two premises to come" (needs "K k k" ["M S", "K k k"]) "lemmas v [template [see, simp]] = k" |> sees "9 no list has been read" [] |> clean "9 no pattern";
fun marked name text stored read = T () |> x "definition K' :: `nat => nat => bool` where [template_parameter]: `K' x y = K x y`" |> x "concept_block C begin" |> x "lemma m: `L x ==> K' x y ==> W S` sorry"
  |> x text |> sees (name ^ ", read at") read |> both name stored |> x "end" |> clean name;
val _ = marked "9 a marked premise, lemmas" "lemmas v [template [see, simp]] = m" "3: [| M ?S; L ?x; K' ?x ?y |] ==> W ?S" ["L x ==> W S"];
val _ = marked "9 a marked premise, declare" "declare m [template [see, simp]]" "3: [| M ?S; L ?x; K' ?x ?y |] ==> W ?S" ["L x ==> W S"];
val _ = marked "9 a marked premise in a list" "lemmas v [template on `M _` [template [see, simp]]] = m" "[| M ?S; L ?x; K' ?x ?y |] ==> W ?S" ["L x ==> W S"];
(*an instance is no declaration that the user writes*)
val _ = T () |> x "declare r2 [template [template [simp]]]" |> x "concept_block C begin" |> x "lemma h: `L S` sorry" |> cmd "h" |> x "end" |> clean "9 the command in the block, a template without a pattern in the list"
  |> equal "9 the rule that it makes" on_thy "[| L ?x; W ?x |] ==> B ?x; [| M ?S; W ?S |] ==> B ?S";

(*the stored form is read at a later opening*)
val _ = C () |> x "lemma b: `W S` sorry" |> x "lemmas v = b" |> x "end" |> x "concept_block C begin" |> x "declare v [template [see, simp]]" |> sees "9 the stored form" ["W Sa"]
  |> both "9 the stored form" "M ?S ==> W ?S" |> equal "9 the stored form, the list" lists_thy "[see, simp]" |> x "end" |> cmd "mc" |> expect "9 the stored form" [("mc.v", "W c")]
  |> ok "9 the stored form, by simp" "lemma `W c` by simp" |> clean "9 the stored form";
val _ = summary ();
