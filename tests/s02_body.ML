(* s02: the two states of the tag that an instance carries: "running" while the note applies the list of the instance, the final one behind it.  A second package,
   whose attribute is extract_cx, does not hand the instance over to the templates in the first state. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe]
  |> x "consts hom :: `nat => bool` grp :: `nat => bool` LG :: `nat => bool` a :: nat k :: `nat => nat`"
  |> x "axiomatization where zh: `hom a` and dom: `hom x ==> grp x` and law: `grp x ==> LG x` and grow: `grp x ==> grp (k x)` and gf: `grp a`"
  |> (fn st => state_of (Context.theory_map (Cpt.Preds.map (cons "Base.grp")) (Toplevel.theory_of st)))
  |> finish;
fun T () = begin "T1" [base] |> zero;
val law = x "declare law [template]"; val dom = x "declare dom [template [extract_cx]]"; val plain = x "declare dom [template]";
val grow = x "declare grow [template [extract_cx]]"; val zh = cmd "zh"; val decl = x "declare zh.Base.dom [extract_cx]";
fun laws st = commas (filter (String.isSubstring "LG") (map #2 (maps (fn (n, ths) => map (fn th => (n, show (Toplevel.context_of st) th)) ths) (facts_with "T1." st))));

(*a law, the rule dom with the second package's attribute in its list and the command, in the six orders: T1.zh.Base.dom alone, no law at it*)
fun six s name fs = T () |> label ("\nA " ^ name) |> fold I fs |> clean ("A " ^ name) |> expect_names ("A " ^ name ^ s) "T1." ["T1.zh.Base.dom"];
val _ = six "" "law dom cmd" [law, dom, zh]; val _ = six "" "dom law cmd" [dom, law, zh]; val _ = six "" "dom cmd law" [dom, zh, law];
val _ = six "" "law cmd dom" [law, zh, dom]; val _ = six "" "cmd law dom" [zh, law, dom]; val _ = six "" "cmd dom law" [zh, dom, law];
(*an explicit declaration of the second package's attribute on the instance still gives the law: with a list without the attribute, then with it*)
val _ = T () |> label "\nB  plain dom, the command, then declare zh.dom [extract_cx]" |> law |> plain |> zh |> equal "B before" laws "" |> decl |> clean "B" |> equal "B the entry's first layer" laws "LG a";
val _ = T () |> label "\nC  dom with the attribute, the command, then declare zh.dom [extract_cx] (O1)" |> law |> dom |> zh |> equal "C before" laws "" |> decl |> clean "C" |> equal "C the entry's first layer" laws "LG a";
(*a rule that feeds itself gives 1 instance in both orders*)
val _ = T () |> label "\nD1  the rule that feeds itself, then the command" |> grow |> zero |> cmd "gf" |> made "D1" 1 |> expect_names "D1 names" "T1." ["T1.gf.Base.grow"];
val _ = T () |> label "\nD2  the command, then the rule" |> cmd "gf" |> zero |> grow |> made "D2" 1 |> expect_names "D2 names" "T1." ["T1.gf.Base.grow"];
(*the fact handed over in a proof after the command still gives the law at the instance*)
val _ = T () |> label "\nE  the fact handed over in a proof after the command" |> law |> dom |> zh |> zero |> x "lemma True" |> x "proof -" |> x "note zh [apply_templates]" |> made "E the law at the entry" 1;
(*the same in a block with an assumption and in a locale, where no walk runs when the list is applied; opening the locale again makes nothing*)
val _ = T () |> label "\nF  a block with an assumption" |> law |> dom |> zero |> x "context fixes n :: nat assumes h: `hom n` begin" |> cmd "h" |> made "F the command" 1 |> equal "F no law in the block" (fn st => reads st "h.dom.law") undef
  |> x "end" |> clean "F" |> expect_names "F after end" "T1." ["T1.h.Base.dom"];
val _ = T () |> label "\nG  a locale" |> law |> dom |> x "locale L = fixes n :: nat assumes h: `hom n`" |> x "context L begin" |> zero |> cmd "h" |> made "G the command" 1 |> x "end"
  |> zero |> x "context L begin" |> made "G opening the locale again" 0 |> x "end" |> x "interpretation i: L a by unfold_locales (rule zh)" |> made "G the interpretation" 0 |> clean "G"
  |> equal "G no law" laws "";

(*the first state stands in front of the declarations left over, the final one behind them.  spy tells, at each application, what tag the theorem carries:
  in the walk none, by the note "running"*)
val log = Unsynchronized.ref ([]: string list);
val spies = Theory.setup (Attrib.setup \<^binding>\<open>spy\<close> (Scan.succeed (Thm.declaration_attribute (fn th => fn context =>
  (Unsynchronized.change log (cons (case Properties.get (Thm.get_tags th) Tpl.instanceN of NONE => "none" | SOME s => quote s)); context)))) "");
val probe' = Theory.end_theory (Theory.begin_theory ("Probe2", Position.none) [Theory.end_theory (Context.the_global_context ())]);
val base' = begin "Base'" [probe'] |> x "axiomatization hom :: `nat => bool` and Q :: `nat => bool` and a :: nat where zh: `hom a` and r: `hom x ==> Q x & True`" |> finish;
(*the applications in the walk (Isabelle's partial evaluation of a list applies a declaration too, as for lemmas) see no tag, all behind them the first state*)
fun in_order _ =
  let val seen = rev (! log); val rest = drop_prefix (fn s => s = "none") seen
  in not (null rest) andalso length rest < length seen andalso forall (fn s => s = "\"running\"") rest end;
fun spied list = (log := []; begin "T1" [base'] |> x ("declare r [template [" ^ list ^ "]]") |> (fn st => (log := []; st)) |> cmd "zh" |> clean ("I [" ^ list ^ "]"));
val _ = writeln "\nI  what a declaration of the list sees";
val s1 = spied "spy" |> check "I [spy] the applications in the walk see no tag, each of the note's its first state" in_order
  |> check "I [spy] the instance has the final state" (fn st => Properties.get (Thm.get_tags (Proof_Context.get_thm (Toplevel.context_of st) "zh.r")) Tpl.instanceN = SOME "");
val _ = writeln ("      " ^ commas (rev (! log)));
val s2 = spied "spy, simplified" |> check "I [spy, simplified] the fact in front of the instance likewise" in_order
  |> expect "I [spy, simplified] the instance" [("zh.r", "Q a")];
val _ = writeln ("      " ^ commas (rev (! log)));
val _ = summary ();
