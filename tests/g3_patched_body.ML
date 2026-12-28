(* g3: the completion at a change of the table of dest rules: at a declaration, at `del`, at a merge; at a saturated fact, where it is cut, where the dest
   limit is reached; in a proof, in an open block and in a block of a concept *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
(*how often an argument is asked what it has to do: a walk*)
val asked = Unsynchronized.ref 0;
fun count_probe w t = (asked := ! asked + 1; Template_Rules.curve w t);
val _ = Block.content := [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("mon S", [])])]])];
val st0 = begin "S0" [probe] |> (fn st => state_of (Context.theory_map (Template_Rules.set_instance_count count_probe) (Toplevel.theory_of st)))
  |> x "declare [[quick_and_dirty = true]]"
  |> x "consts Hom :: `(nat => nat) set` Inj :: `(nat => nat) set` h0 :: `nat => nat` Sa :: `nat set` Tb :: `nat set` a0 :: nat b0 :: nat c0 :: nat c1 :: nat M :: `nat => nat set => bool` L :: `(nat => nat) => bool` J :: `nat => bool` P :: `nat => bool` N :: `nat => bool` Z :: `nat => bool` R :: `nat => nat => bool` K :: `nat => nat => bool` K2 :: `nat => nat => bool` mon :: `nat => bool`"
  |> x "axiomatization where mem_r: `(x::nat) : A ==> M x A` and hom_r: `f : Hom ==> L f` and int_r: `(x::nat) : A Int B ==> J x` and fa: `a0 : Sa Int Tb` and fh: `h0 : Hom Int Inj` and pa: `P a0` and pb: `P b0`"
  |> x "axiomatization where toI: `P x ==> x : Sa Int Tb` and toN: `x : Sa ==> N x` and lawN: `N x ==> Z x` and rnd: `R c0 y ==> R y c0` and lr: `R x y ==> K x y` and lr2: `R x y ==> K2 x y` and r00: `R c0 c0` and r01: `R c0 c1`"
  |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]"; val out = x "end";
val d = " [template_argument_dest]"; val dl = " [template_argument_dest del]";
val dests = x ("declare IntD1" ^ d ^ " IntD2" ^ d); val undests = x ("declare IntD1" ^ dl ^ " IntD2" ^ dl);
fun t n = x ("declare " ^ n ^ " [template]");

(*a dest rule registered late reaches the facts already handed over.  One difference to the other order: an instance that a rule gave at the whole fact before stays*)
val _ = writeln "\n1";
val _ = T () |> t "mem_r" |> dests |> cmd "fa" |> clean "1 the dest rules first" |> equal "1 the dest rules first" props_of "M a0 Sa, M a0 Tb" |> expect "1 the dest rules first: the name" [("fa.mem_r", "M a0 Sa, M a0 Tb")];
val _ = T () |> t "mem_r" |> cmd "fa" |> zero |> dests |> clean "1 late" |> made "1 late" 2 |> equal "1 late: one surplus instance" props_of "M a0 (Sa Int Tb), M a0 Sa, M a0 Tb"
  (*the instances continue the sequence of names of their fact; two declarations, two completions*)
  |> expect "1 late: the names" [("fa.mem_r", "M a0 (Sa Int Tb)"), ("fa.mem_r'", "M a0 Sa"), ("fa.mem_r'1", "M a0 Tb")] |> zero |> cmd "fa" |> made "1 the command again" 0;
val _ = T () |> x "declare mem_r [template [simp]]" |> cmd "fa" |> dests |> ok "1 the list is applied" "lemma `M a0 Sa & M a0 Tb` by simp";
val _ = writeln "\n2";
val _ = T () |> t "hom_r" |> cmd "fh" |> equal "2 before" props_of "" |> dests |> clean "2" |> equal "2 late" props_of "L h0" |> expect "2 late: the name" [("fh.hom_r", "L h0")];
(*rules declared afterwards find the facts by their parts*)
val _ = T () |> label "\n3" |> cmd "fh" |> dests |> zero |> t "hom_r" |> clean "3" |> made "3 the fact, the dest rules, the template rule" 1 |> equal "3" props_of "L h0";
(*after del the template rules that the dest rule had disabled work again at the recorded facts*)
val _ = T () |> label "\n5" |> t "int_r" |> dests |> cmd "fa" |> equal "5 before" props_of "" |> undests |> clean "5" |> equal "5 after del" props_of "J a0" |> expect "5 the name" [("fa.int_r", "J a0")];
val _ = T () |> label "\n5'" |> dests |> cmd "fa" |> undests |> t "int_r" |> clean "5'" |> equal "5' del, then the template rule" props_of "J a0";
val _ = T () |> label "\n5''  one of two removed" |> t "mem_r" |> dests |> cmd "fa" |> zero |> x ("declare IntD1" ^ dl) |> made "5'' its parts are among the former: nothing new" 0 |> x ("declare IntD2" ^ dl) |> made "5'' whole again" 1 |> equal "5''" props_of "M a0 (Sa Int Tb), M a0 Sa, M a0 Tb";

(*a merge of parents whose tables differ, in both import orders; a theory further down has nothing to do*)
val _ = writeln "\n6";
val _ =
  let
    val a = begin "TA" [st0] |> t "hom_r" |> t "mem_r" |> cmd "fh fa" |> finish; val b = begin "TB" [st0] |> dests |> finish;
    val b2 = begin "TB2" [st0] |> dests |> t "hom_r" |> finish; val a2 = begin "TA2" [st0] |> t "mem_r" |> cmd "fh fa" |> finish;
    fun merged name parents =
      let
        val _ = Tpl.reset (); val c = begin name parents;
        val _ = c |> said (name ^ " nothing said") [] |> made name 3 |> equal name props_of "L h0, M a0 (Sa Int Tb), M a0 Sa, M a0 Tb" |> expect (name ^ " the names") [("fh.hom_r", "L h0"), ("fa.mem_r'", "M a0 Sa, M a0 Tb")];
        val _ = asked := 0; val e = begin (name ^ "x") [finish c, b];
        val _ = e |> made (name ^ " a theory further down") 0 |> check (name ^ " a theory further down: nothing is handed over") (fn _ => ! asked = 0);
      in () end;
  in merged "M1" [a, b]; merged "M2" [b, a]; merged "M3" [a2, b2]; merged "M4" [b2, a2] end;
(*a rule deleted in one parent: the merge has it again*)
val _ =
  let
    val a = begin "TA" [st0] |> dests |> t "mem_r" |> finish; val b = begin "TB" [a] |> undests |> cmd "fa" |> finish; val c = begin "TC" [a] |> finish;
    val _ = Tpl.reset ();
  in begin "TD" [b, c] |> made "6' a rule deleted in one parent" 2 |> equal "6'" props_of "M a0 (Sa Int Tb), M a0 Sa, M a0 Tb" end;

(*where the parts do not change, nothing is handed over again*)
val _ = T () |> label "\n7  no change of the parts" |> t "mem_r" |> x "lemma fs: `a0 : Sa` sorry" |> cmd "fs" |> (fn st => (asked := 0; st)) |> zero |> dests |> undests |> check "7 nothing is handed over" (fn _ => ! asked = 0) |> made "7" 0;
(*a rule that is not registered changes nothing; del of a rule that is not in the table neither*)
val _ = T () |> label "\n7'" |> t "mem_r" |> cmd "fa" |> (fn st => (asked := 0; st)) |> no "7' an error" "is not registered" ("declare conjI" ^ d) |> undests |> check "7' nothing is handed over" (fn _ => ! asked = 0);

(*below a saturated fact every opened argument is completed, and the saturated fact itself is handed over again, to the end; an argument that the default form
  handed on and did not open stays so*)
val chains = x "declare toI [template_chain] toN [template_chain]" #> t "mem_r" #> t "lawN";
val _ = writeln "\n8";
val _ = T () |> chains |> dests |> cmd "(saturated) pa" |> clean "8" |> equal "8 saturated, the dest rules first" props_of "M a0 Sa, M a0 Tb, N a0, Z a0, a0 : Sa Int Tb";
val _ = T () |> chains |> cmd "(saturated) pa" |> equal "8 saturated, before" props_of "M a0 (Sa Int Tb), a0 : Sa Int Tb" |> dests |> clean "8 late" |> equal "8 saturated, late: to the end" props_of "M a0 (Sa Int Tb), M a0 Sa, M a0 Tb, N a0, Z a0, a0 : Sa Int Tb"
  |> zero |> cmd "(saturated) pa" |> made "8 the command again" 0;
val _ = T () |> chains |> cmd "pa" |> zero |> dests |> made "8 the default form: what was handed on stays not opened" 0 |> equal "8 the default form" props_of "a0 : Sa Int Tb"
  |> cmd "(saturated) pa" |> equal "8 then saturated" props_of "M a0 Sa, M a0 Tb, N a0, Z a0, a0 : Sa Int Tb";
(*the first layer, with what template_chain! brings in*)
val _ = T () |> x "declare toI [template_chain!] toN [template_chain]" |> t "mem_r" |> t "lawN" |> cmd "pa" |> dests |> clean "8 at distance 0" |> equal "8 at distance 0" props_of "M a0 (Sa Int Tb), M a0 Sa, M a0 Tb, N a0, a0 : Sa Int Tb";
(*at a merge, both import orders*)
val _ =
  let
    val a = begin "TA" [st0] |> chains |> cmd "(saturated) pa" |> finish; val b = begin "TB" [st0] |> dests |> finish;
    fun merged name parents = begin name parents |> equal ("8 " ^ name) props_of "M a0 (Sa Int Tb), M a0 Sa, M a0 Tb, N a0, Z a0, a0 : Sa Int Tb" |> K ();
  in merged "M1" [a, b]; merged "M2" [b, a] end;

(*the warning of a completion that is cut names the dest rule, at del too*)
fun cut cause = "Failed to complete the saturated template application to the following fact   \"P a0\" " ^ cause ^ " because it exceeds the limit 2; the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit";
val small = x "declare toI [template_chain]" #> t "mem_r";
val _ = T () |> label "\n9  a completion that is cut" |> small |> zero |> cmd "(saturated 2) pa" |> said "9 the command" [] |> made "9 the command" 2 |> x ("declare IntD1" ^ d) |> said "9 a dest rule: the warning" [cut "with template dest rule \"IntD1\","] |> made "9 a dest rule" 0
  |> zero |> x ("declare IntD2" ^ d) |> said "9 a second one: the warning again, with its name" [cut "with template dest rule \"IntD2\","] |> zero |> cmd "(saturated 100) pa" |> said "9 the command with a larger limit" [] |> made "9 the command with a larger limit" 2;
val _ = T () |> label "\n9'  del" |> small |> x ("declare IntD1" ^ d) |> cmd "(saturated 2) pa" |> zero |> x ("declare IntD1" ^ dl) |> said "9' del: the warning" [cut "with template dest rule \"IntD1\","] |> made "9' del" 0;
(*a rule without a name*)
val _ = T () |> label "\n9''  a dest rule without a name" |> small |> cmd "(saturated 2) pa" |> zero |> x ("declare IntD1[of _ Sa, template_argument_dest]") |> said "9'' the warning" [cut "with the template dest rule   \"?c : Sa Int ?B ==> ?c : Sa\""];
(*the warning is given at an interpretation too, where the theory is not visible*)
val _ = T () |> label "\n9'''  an interpretation" |> small |> cmd "(saturated 2) pa" |> x "locale li = fixes X :: `nat set`" |> x "lemma (in li) dl [template_argument_dest]: `x : X Int Y ==> x : X` sorry" |> zero |> x "interpretation i: li Sa ." |> clean "9'''" |> said "9''' the warning" [cut "with template dest rule \"i.dl\","];

(*a completion gives the warning of the dest limit where the theory is visible; what is dropped is left, and after del it works again*)
val slow = "Failed to take the following template argument apart   \"R c0 c0\" after 100 dest steps in a row (template_argument_dest_limit = 100); no template rule is applied to it. It stopped at   \"R c0 c0\"";
val _ = T () |> label "\n10  a late dest rule that goes round on a recorded fact" |> t "lr" |> cmd "r00 r01" |> zero |> ok "10 it is registered" ("declare rnd" ^ d) |> said "10 the warning, at the one fact" [slow] |> made "10 the other fact" 1 |> equal "10" props_of "K c0 c0, K c0 c1, K c1 c0"
  |> zero |> t "lr2" |> said "10 a late template rule: nothing said" [] |> made "10 a late template rule" 1 |> zero |> x ("declare rnd" ^ dl) |> said "10 del: nothing said" [] |> made "10 del: it reaches the fact that was dropped" 2 |> equal "10 after del" props_of "K c0 c0, K c0 c1, K c1 c0, K2 c0 c0, K2 c0 c1, K2 c1 c0";
val _ = T () |> label "\n10'  where the theory is not visible" |> t "lr" |> cmd "r00" |> x "locale lc = fixes c :: nat" |> x "lemma (in lc) l [template_argument_dest]: `R c y ==> R y c` sorry" |> zero |> x "interpretation i: lc c0 ." |> clean "10'" |> said "10' nothing said" [];
(*at the beginning of a theory the dest limit is not said*)
val _ =
  let val a = begin "TA" [st0] |> t "lr" |> cmd "r00 r01" |> finish; val b = begin "TB" [st0] |> x ("declare rnd" ^ d) |> finish; val _ = Tpl.reset ();
  in begin "TC" [a, b] |> label "\n10''  at a merge" |> said "10'' nothing said" [] |> made "10'' the other fact" 1 |> x ("declare rnd" ^ dl) |> clean "10''" end;

(*nothing is recorded of a fact that was dropped when it was first handed over, so no declaration finds it; the command written again takes it up*)
val _ = T () |> label "\n10a  dropped at its first hand-over" |> t "lr" |> x ("declare rnd" ^ d) |> zero |> cmd "r00" |> made "10a the command" 0 |> x ("declare rnd" ^ dl) |> made "10a del" 0 |> t "lr2" |> made "10a a late template rule" 0 |> cmd "r00" |> made "10a the command again" 2;
val _ = T () |> label "\n10b  dropped below a saturated fact" |> x "axiomatization where pr: `P x ==> R c0 c0`" |> x "declare pr [template_chain]" |> t "lr" |> x ("declare rnd" ^ d) |> zero |> cmd "(saturated) pa" |> made "10b the command" 1 |> x ("declare rnd" ^ dl) |> made "10b del" 0
  |> t "lr2" |> made "10b a late template rule" 0 |> cmd "(saturated) pa" |> made "10b the command again" 2;

(*below theory level nothing is completed at a declaration: the table of a proof*)
val _ = T () |> label "\n11  in a proof" |> t "hom_r" |> x "lemma True proof -" |> x "note fh [apply_templates]" |> zero |> x ("note IntD1" ^ d) |> made "11 nothing at the declaration" 0 |> x "note fh [apply_templates]" |> made "11 the fact handed over again" 1 |> clean "11";
(*a dest rule declared in a block that is open: the theory's facts are completed*)
val _ = T () |> label "\n12  in an open block" |> t "hom_r" |> cmd "fh" |> x "context fixes G :: nat begin" |> zero |> ok "12" "lemma l [template_argument_dest]: `f : A Int B ==> f : A` sorry" |> made "12" 1 |> expect "12 the instance is there by its name" [("fh.hom_r", "L h0")] |> out |> clean "12";

(*the entries kept under a block's name are due as the theory's own; the block is opened once, and the instances are made in it*)
fun opened name n st = (writeln ("      openings " ^ nat (! Block.openings)); verdict (name ^ ": " ^ nat n ^ " openings") (! Block.openings = n); Block.openings := 0; st);
fun blk st = st |> x "concept_block C begin" |> x "lemma kk: `S : Sa Int Tb` sorry" |> x "template_instantiation kk" |> out;
val _ = T () |> label "\n13  a block of a concept" |> t "mem_r" |> blk |> expect "13 before" [("C.kk.mem_r", "mon ?S ==> M ?S (Sa Int Tb)")] |> opened "13 before" 0 |> zero |> x ("declare IntD1" ^ d) |> clean "13" |> made "13 a dest rule" 1 |> opened "13 a dest rule" 1
  |> expect "13 the instance of the block" [("C.kk.mem_r'", "mon ?S ==> M ?S Sa")] |> x ("declare rnd" ^ d) |> made "13 a dest rule about another constant" 0 |> opened "13 a dest rule about another constant" 0 |> x ("declare IntD1" ^ d) |> made "13 the same dest rule again" 0 |> opened "13 the same dest rule again" 0;
val _ = T () |> t "int_r" |> x ("declare IntD1" ^ d) |> blk |> zero |> x ("declare IntD1" ^ dl) |> made "13 del" 1 |> expect "13 del" [("C.kk.int_r", "mon ?S ==> J ?S")];
val _ =
  let
    val a = begin "TA" [st0] |> t "mem_r" |> blk |> finish; val b = begin "TB" [st0] |> dests |> finish;
    fun merged name parents = (Tpl.reset (); Block.openings := 0; begin name parents |> made ("13 " ^ name) 2 |> opened ("13 " ^ name) 1 |> expect ("13 " ^ name) [("C.kk.mem_r'", "mon ?S ==> M ?S Sa, mon ?S ==> M ?S Tb")] |> K ());
  in merged "M1" [a, b]; merged "M2" [b, a] end;
val _ = summary ();
