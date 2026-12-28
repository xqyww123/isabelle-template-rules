(* gn1: the names of the instances of a fact without a name: the name of its proposition, whole or shortened (N), in a proof (P), the numbers of shortened
   names (S), on a theory, by the command, at a completion and at a merge (H) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";

(* N   the name of a proposition *)

val _ = writeln "\nN   the name of a proposition";
val names_ctxt =
  let
    val thy = Toplevel.theory_of (begin "Names" [probe]
      |> x "consts subgroup :: `nat set => nat => bool` carrier :: `nat => nat set` add_monoid :: `nat => nat` normal_subgroup :: `nat set => nat set => nat => nat => bool`"
      |> x "consts group_epimorphism :: `nat => nat => nat => bool` galois_restriction :: `nat => nat => nat => nat` finite_subfield_tower :: `nat => nat => bool`"
      |> x "consts Subgroup :: `nat => nat => nat => nat => bool` subgroup_of_abelian_group :: `nat => bool`" |> clean "N the constants");
    val ctxt0 = Proof_Context.init_global thy;
  in #2 (Variable.add_fixes ["f", "g", "h", "f'", "A", "B", "x", "y", "n", "\<phi>", "f\<^sub>1", "G1", "G2", "N", "J", "G", "R", "H", "K", "E", "F", "composition", "unit", "addition", "zero"] ctxt0) end;
fun name_in ctxt prop expected short =
  let
    val t = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) (bq prop);
    val (a, b) = Template_Names.generated_name ctxt t;
    val ok = a = expected andalso b = short;
  in
    writeln ("      " ^ prop ^ ":  " ^ a ^ (if b then "   (shortened)" else "") ^
      (if ok then "" else "      <<< expected: " ^ expected ^ (if short then "   (shortened)" else "")));
    verdict ("N " ^ prop) ok
  end;
fun whole prop expected = name_in names_ctxt prop expected false;
fun shortened prop expected = name_in names_ctxt prop expected true;
(*the constants and variables of the proposition in the order in which it is written in prefix form*)
val _ = whole "mono (f::nat => nat)" "mono_f";
val _ = whole "subgroup N G" "subgroup_N_G";
val _ = whole "x : carrier G" "member_x_carrier_G";
val _ = whole "(x::nat) + y = y + x" "eq_plus_x_y_plus_y_x";
(*abbreviations are folded first, as the context prints*)
val _ = whole "strict_mono (f::nat => nat)" "strict_mono_f";
val _ = whole "(x::nat) ~= y" "not_equal_x_y";
val _ = whole "A <= (UNIV :: nat set)" "subset_eq_A_UNIV";
(*a schematic variable without its index; a bound variable by the name of its abstraction; types, sorts and the abstraction itself give nothing*)
val _ = whole "mono (%x::nat. f (g x) :: nat)" "mono_f_g_x";
val _ = whole "mono (?f5 :: nat => nat)" "mono_f";
val _ = whole "mono (?h.3 :: nat => nat)" "mono_h";
val _ = whole "!!z. subgroup N z" "all_subgroup_N_z";
(*names that are no plain ASCII identifiers stay*)
val _ = whole "mono (f' :: nat => nat)" "mono_f'";
val _ = whole "mono (\<phi> :: nat => nat)" "mono_\<phi>";
val _ = whole "mono (f\<^sub>1 :: nat => nat)" "mono_f\<^sub>1";
(*characters are counted as Isabelle prints them, a Greek letter as one: 19 here, 43 as text*)
val _ = whole "(\<phi> x :: nat) + \<phi> y = \<phi> x" "eq_plus_\<phi>_x_\<phi>_y_\<phi>_x";
(*23 characters*)
val _ = whole "subgroup J (add_monoid R)" "subgroup_J_add_monoid_R";
(*a name of at most 24 characters stands whole: 24 and 25*)
val _ = whole "(x::nat) < y & y < abc" "conj_less_x_y_less_y_abc";
val _ = shortened "(x::nat) < y & y < abcd" "conj_less_x_y_y_abcd";
(*shortened names: at a leading predicate*)
val _ = shortened "group_epimorphism (galois_restriction K E F) K F" "group_epimorphism_K_E_F";
val _ = shortened "finite_subfield_tower F E" "finite_subfield_tower_F";
val _ = shortened "Subgroup R R addition zero" "Subgroup_R_R_addition";
val _ = shortened "normal_subgroup {n. n = H} {n. n = G} composition unit" "normal_subgroup_n_H_n_G";
(*at operators, numerals, lists and quantifiers*)
val _ = shortened "(x::nat) <= 2" "less_eq_x_numeral_Bit0";
val _ = shortened "(x::nat) + y + n = n + (y + x)" "eq_plus_plus_x_y_n_n_y_x";
val _ = shortened "sorted [x, y, n::nat]" "sorted_Cons_x_Cons_y_n";
val _ = shortened "mono (hd (tl (fst ([G2, G1], [f::nat => nat]))))" "mono_hd_tl_fst_G2_G1_f";
val _ = shortened "mono (%x. f (g (f (g (f (g (f (g (f (g (f (g (f (g (x::nat)))))))))))))) :: nat)" "mono_f_g_f_g_f_g_f_g_f_g";
val _ = shortened "sorted (map f [0::nat, 1, 2] :: nat list)" "sorted_map_f_Cons_zero";
val _ = shortened "ALL x y. x <= y --> f x <= (f y :: nat)" "All_All_x_y_f_x_f_y";
(*the first symbol always stands whole, also where it alone is wider than 24*)
val _ = shortened "subgroup_of_abelian_group (Suc x)" "subgroup_of_abelian_group";
(*a constant of the context, as `interpret p:` gives it, stands with its prefix; a free variable as the context prints it*)
val stL = begin "Loc" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "locale L = fixes f :: `nat => nat` begin definition tw :: `nat => nat` where `tw x = f (f x)` end"
  |> x "lemma fixes f g :: `nat => nat` shows True" |> x "proof -" |> x "interpret p: L f ." |> x "interpret q: L g ." |> x "fix f :: `nat => nat`" |> clean "N a proof";
val ctxtL = Toplevel.context_of stL;
val _ = name_in ctxtL "mono p.tw" "mono_p_tw" false;
val _ = name_in ctxtL "mono (%x. q.tw x + 1)" "mono_plus_q_tw_x_one" false;
val _ = name_in ctxtL "mono f" "mono_f" false;


(* P   facts without a name in a proof *)

val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "definition ff :: `nat => nat` where `ff x = x`" |> x "definition gg :: `nat => nat` where `gg x = x + x`"
  |> x "lemma leD [template]: `mono (f::nat => nat) ==> f 0 <= f (Suc 0)` by (erule monoD) simp"
  |> x "consts SM :: `(nat => nat) => bool` Z :: `(nat => nat) => bool` Y :: `(nat => nat) => bool`"
  |> axioms ["to_mono: `SM f ==> mono (f::nat => nat)`", "late: `mono (f::nat => nat) ==> Z f`", "zz: `Z f ==> Y f`"]
  |> clean "the base" |> finish;
fun T () = begin "T" [base] |> x "declare [[quick_and_dirty = true]]" |> silent;
fun proof st = st |> x "lemma fixes f g :: `nat => nat` assumes a: `mono f` and b: `mono g` shows True" |> x "proof -" |> silent;
fun have prop = x ("have [apply_templates]: `" ^ prop ^ "` sorry");
fun mono e = "mono (%x::nat. " ^ e ^ " :: nat)";
fun leq (a, b) = a ^ " <= " ^ b;
(*25, 26 and 26 characters: plus, times and minus are left out*)
val plus = mono "f (g x) + g (f (g (f x)))"; val times = mono "f (g x) * g (f (g (f x)))"; val minus = mono "f (g x) - g (f (g (f x)))";
fun inst c = leq (apply2 (fn a => "f (g " ^ a ^ ") " ^ c ^ " g (f (g (f " ^ a ^ ")))") ("0", "(Suc 0)"));
val stem = "mono_f_g_x_g_f_g_f_x";
val at_f = "f 0 <= f (Suc 0)"; val at_g = "g 0 <= g (Suc 0)";

val _ = writeln "\nP   in a proof";
(*the fact itself is not bound under the generated name*)
val _ = T () |> proof |> have "mono f" |> gives "P1" 1 [] |> expect "P1 the name" [("mono_f.leD", at_f), ("mono_f", undef)]
  |> ok "P1 a citation" "have `f 0 <= f (Suc 0)` by (rule mono_f.leD)" |> clean "P1";
(*an instance is bound once, under the name that its argument has then: a name that the fact gets later never names its instances*)
val _ = T () |> proof |> have "mono f" |> silent |> x "note hf = this" |> x "note hf [apply_templates]" |> gives "P2 the name comes later" 0 []
  |> expect "P2 the name comes later" [("mono_f.leD", at_f), ("hf.leD", undef)]
  |> x "note late [template]" |> x "note hf [apply_templates]" |> gives "P2 a rule declared then" 1 [] |> expect "P2 a rule declared then" [("mono_f.late", "Z f"), ("hf.late", undef)] |> clean "P2";
val _ = T () |> proof |> x "note b [apply_templates]" |> silent |> have "mono g" |> gives "P2' a name first" 0 [] |> expect "P2' a name first" [("b.leD", at_g), ("mono_g.leD", undef)] |> clean "P2'";
(*so too for a fact that made no instance before its name came*)
val _ = T () |> proof |> x "have [apply_templates?]: `SM f` sorry" |> gives "P3 no rule yet" 0 [] |> x "note hs = this" |> x "note to_mono [template]" |> x "note hs [apply_templates]" |> gives "P3 with a name" 1 []
  |> expect "P3 the generated name stays" [("SM_f.to_mono", "mono f"), ("hs.to_mono", undef)] |> clean "P3";
(*a name that the caller gives comes first*)
val _ = T () |> proof |> x "have [apply_templates K]: `mono f` sorry" |> gives "P4 a name given" 1 [] |> expect "P4 a name given" [("K.leD", at_f), ("mono_f.leD", undef), ("K", undef)] |> clean "P4";
(*behind a chain rule and at a part the name is that of the fact handed over*)
val _ = T () |> x "declare to_mono [template_chain]" |> proof |> have "SM f" |> gives "P5 a chain" 2 [] |> expect "P5 a chain" [("SM_f.to_mono", "mono f"), ("SM_f.leD", at_f)] |> clean "P5";
val _ = T () |> proof |> have "mono f & mono g" |> gives "P5 the parts" 2 [] |> expect "P5 the parts" [("conj_mono_f_mono_g.leD", at_f ^ ", " ^ at_g)] |> clean "P5 the parts";
(*a name is generated only where an instance of a rule that has a name is about to be bound and its argument has none*)
fun name_of prop st =
  let val ctxt = Toplevel.context_of st in
    (case Template_Record.lookup_fact (Template_Record.read_record (Context.Proof ctxt)) (Forward_Walk.key_of (Skip_Proof.make_thm (Proof_Context.theory_of ctxt) (Syntax.read_prop ctxt (bq prop)))) of
      SOME (name, _) => if Thm_Name.is_empty name then "no name" else Thm_Name.short name | NONE => "no fact")
  end;
val _ = T () |> proof |> x "have [apply_templates?]: `Z f` sorry" |> equal "P6 no instance" (name_of "Z f") "no name"
  |> x "note zz[of f, template]" |> x "have [apply_templates?]: `Z f` sorry" |> gives "P6 a rule without a name" 1 [] |> equal "P6 a rule without a name" (name_of "Z f") "no name"
  |> x "note zz [template]" |> x "have [apply_templates?]: `Z f` sorry" |> equal "P6 a rule with a name" (name_of "Z f") "Z_f" |> clean "P6";

val _ = writeln "\nS   shortened names and their numbers";
(*the first proposition of the context that gets a shortened name has it without a number; each further one gets _2, _3, ...*)
val _ = T () |> proof |> have plus |> have times |> have minus |> gives "S1 three propositions" 3 []
  |> expect "S1 the numbers" [(stem ^ ".leD", inst "+"), (stem ^ "_2.leD", inst "*"), (stem ^ "_3.leD", inst "-")]
  (*the record keeps the name with the fact*)
  |> x "note late [template]" |> have times |> gives "S1 the second again" 1 [] |> expect "S1 the second again" [(stem ^ "_2.late", "Z (%x. f (g x) * g (f (g (f x))))"), (stem ^ "_4.late", undef)] |> clean "S1";
(*the numbers go by the order in which each first made an instance*)
val _ = T () |> x "declare leD [template del]" |> proof |> x ("have [apply_templates?]: `" ^ plus ^ "` sorry") |> x "note leD [template]" |> have times |> have plus |> gives "S2" 2 []
  |> expect "S2 the order of the first instance" [(stem ^ ".leD", inst "*"), (stem ^ "_2.leD", inst "+")] |> clean "S2";
(*an instance that its list refuses is none*)
val refuse = Attrib.setup (Binding.name "refuse_sums") (Scan.succeed (Thm.rule_attribute [] (fn _ => fn th =>
  if exists_Const (fn (c, _) => c = \<^const_name>\<open>plus\<close>) (Thm.prop_of th) then error "a sum" else th))) "";
val _ = T () |> (fn st => state_of (refuse (Toplevel.theory_of st))) |> x "declare leD [template del]" |> x "declare late [template [refuse_sums]]" |> proof |> silent |> have plus |> said "S2' the list fails" ["Error in applying the attribute list to the template instance \<open>Z (%x. f (g x) + g (f (g (f x))))\<close>: a sum"]
  |> made "S2' the list fails" 0 |> x "note leD [template]" |> have times
  |> expect "S2' the list fails" [(stem ^ ".leD", inst "*"), (stem ^ "_2.leD", undef)] |> clean "S2'";
(*other facts before it change nothing; a whole name takes no number*)
val _ = T () |> proof |> have "mono g" |> have (mono "g (g x)") |> have plus |> expect "S3 other names before" [(stem ^ ".leD", inst "+"), ("mono_g.leD", at_g), ("mono_g_g_x.leD", "g (g 0) <= g (g (Suc 0))")] |> clean "S3";
(*the count is the context's*)
val _ = T () |> proof |> have plus |> x "{" |> have times |> expect "S4 in the block" [(stem ^ "_2.leD", inst "*")] |> x "}" |> expect "S4 after the block" [(stem ^ "_2.leD", undef)]
  |> have minus |> expect "S4 after the block the count of outside" [(stem ^ "_2.leD", inst "-")] |> clean "S4";
(*two propositions with equal whole names, since f is fixed again: the later replaces the earlier one in its block*)
val _ = T () |> proof |> have "mono f" |> x "{" |> x "fix f :: `nat => nat`" |> have "mono f" |> gives "S5" 2 [] |> ok "S5 inside" "have `f 0 <= f (Suc 0)` by (rule mono_f.leD)" |> x "}"
  |> ok "S5 after it the outer one" "have `f 0 <= f (Suc 0)` by (rule mono_f.leD)" |> clean "S5";


(* H   on a theory, by the command, at a completion, at a merge *)

val _ = writeln "\nH   on a theory";
(*from ML: a theory takes the attribute only through the command*)
fun lem prop st =
  let val thy = Toplevel.theory_of st; val th = Skip_Proof.make_thm thy (Syntax.read_prop_global thy (bq prop))
  in state_of (Context.theory_map (Tpl.hand Walk.Automatic NONE th) thy) end;
(*28 characters and more: the last two constants are left out*)
val tl1 = mono "ff (gg x) + gg (ff (ff x))"; val tl2 = mono "ff (gg x) + gg (gg (ff x))"; val tl3 = mono "ff (gg x) + gg (ff (gg x))"; val tl4 = mono "ff (gg x) + gg (gg (gg x))";
fun tinst (a, b) = leq (apply2 (fn e => "ff (gg " ^ e ^ ") + gg (" ^ a ^ " (" ^ b ^ " " ^ e ^ "))") ("0", "(Suc 0)"));
val stem = "mono_plus_ff_gg_x_gg_x";
val _ = T () |> lem "mono ff" |> lem tl1 |> lem tl2 |> gives "H1" 3 []
  |> expect "H1" [("mono_ff.leD", "ff 0 <= ff (Suc 0)"), (stem ^ ".leD", tinst ("ff", "ff")), (stem ^ "_2.leD", tinst ("gg", "ff"))] |> clean "H1";
(*a completion binds under the name that the record keeps, or generates it then*)
val _ = T () |> lem "SM ff" |> lem "mono ff" |> silent |> x "declare to_mono [template]" |> x "declare late [template]" |> gives "H2 completions" 2 []
  |> expect "H2 completions" [("SM_ff.to_mono", "mono ff"), ("mono_ff.late", "Z ff")] |> clean "H2";
(*the command at an assumption without a name; the name is made in the block and stays*)
val _ = T () |> x "context fixes f :: `nat => nat` assumes `mono f` begin" |> x "template_instantiation \<open>mono f\<close>" |> gives "H3" 1 [] |> expect "H3 in the block" [("mono_f.leD", at_f)] |> x "end"
  |> expect "H3 after it" [("mono_f.leD", "mono ?f ==> ?f 0 <= ?f (Suc 0)")] |> clean "H3";
val _ = T () |> x ("context assumes `" ^ tl1 ^ "` and `" ^ tl2 ^ "` begin") |> x ("template_instantiation \<open>" ^ tl1 ^ "\<close>") |> x ("template_instantiation \<open>" ^ tl2 ^ "\<close>") |> gives "H4" 2 []
  |> expect "H4 two commands in one block" [(stem ^ ".leD", tinst ("ff", "ff")), (stem ^ "_2.leD", tinst ("gg", "ff"))] |> x "end"
  (*the third proposition of the theory with this shortened name: the count goes on, though the facts themselves, assumptions, stay in their blocks*)
  |> x ("context assumes `" ^ tl3 ^ "` begin") |> x ("template_instantiation \<open>" ^ tl3 ^ "\<close>") |> x "end" |> gives "H4 the next block" 1 []
  |> expect "H4 the count goes on in the next block" [(stem ^ "_3.leD", "mono (%x. ff (gg x) + gg (ff (gg x))) ==> " ^ tinst ("ff", "gg")), (stem ^ ".leD'", undef)] |> clean "H4";
(*two counts join to the larger: E and E_2 stand in both parents, so the next is E_3*)
val a = begin "A" [base] |> x "declare [[quick_and_dirty = true]]" |> lem tl1 |> lem tl2 |> finish;
val b = begin "B" [base] |> x "declare [[quick_and_dirty = true]]" |> lem tl2 |> lem tl3 |> finish;
fun merged name parents = begin name parents |> silent |> x "declare [[quick_and_dirty = true]]" |> lem tl4 |> gives ("H5 " ^ name) 1 [] |> expect ("H5 " ^ name) [(stem ^ "_3.leD", tinst ("gg", "gg")), (stem ^ "_4.leD", undef)] |> clean ("H5 " ^ name);
val _ = merged "M1" [a, b]; val _ = merged "M2" [b, a];
(*an argument that a walk of the default form left closed under the fact k, opened later from another fact that gives it too, is k's and gets no name of
  its own*)
val _ = T () |> axioms ["k: `SM ff`", "k': `SM ff & Y gg`"] |> x "declare to_mono [template_chain]" |> x "template_instantiation k" |> gives "H6 the default form" 1 [] |> x "template_instantiation (saturated 5) k'" |> gives "H6 opened from the other" 1 []
  |> expect "H6 the name" [("k.leD", "ff 0 <= ff (Suc 0)"), ("mono_ff.leD", undef), ("k'.leD", undef)] |> clean "H6";
val _ = summary ();
