(* nc: more than two parents and a rule deleted in one of them; the limit 0; polymorphic rules and arguments; two locales with one
   base name; a bundle that carries `apply_templates` with its argument *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe] |> x "consts A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` a :: nat"
  |> x "axiomatization where ha: `A a` and ab: `A x ==> B x` and bc: `B x ==> C x`" |> finish;
val chain = x "declare ab [template_chain!]"; val law = x "declare bc [template]"; val ha = cmd "ha";

(*at a merge what is due comes from the rules that a parent lacks*)
val _ = writeln "\nP3  three parents: the command, the chain rule, the law";
val [p1, p2, p3] = map (fn (n, f) => begin n [lib] |> f |> finish) [("T1", ha), ("T2", chain), ("T3", law)];
val _ = perms ["1", "2", "3"] |> List.app (fn order =>
  let val name = "P3 " ^ space_implode " " order; val _ = Tpl.reset () in
    begin "T" (map (fn "1" => p1 | "2" => p2 | _ => p3) order) |> made name 2
    |> expect name [("ha.ab", "B a"), ("ha.bc", "C a")] |> ignore
  end);

(*a rule deleted in one parent is back if the other has it; the completion then gives its instance*)
val _ = writeln "\nDEL  a rule deleted in one parent, where the command is";
val with_law = begin "L0" [lib] |> chain |> law |> finish;
val without = begin "TA" [with_law] |> x "declare bc [template del]" |> zero |> ha |> made "DEL without the law" 1 |> finish;
val other = begin "TB" [with_law] |> finish;
val _ = [("TA TB", [without, other]), ("TB TA", [other, without])] |> List.app (fn (order, parents) =>
  let val _ = Tpl.reset () in
    begin "TC" parents |> made ("DEL " ^ order) 1 |> expect ("DEL " ^ order) [("ha.bc", "C a")] |> ignore
  end);

(*at the limit 0 the fact's own step is made and nothing behind it*)
val _ = begin "T" [lib] |> label "\nL0  the limit 0" |> x "declare ab [template_chain]" |> law |> x "declare [[forward_app_limit = 0]]"
  |> x "lemma True" |> x "proof -" |> x "note ha [apply_templates]" |> clean "L0" |> expect "L0" [("ha.ab", "B a"), ("ha.bc", undef)];

(*`RS` unifies the types; one rule at arguments of two types, and at one with a type variable*)
val _ = begin "T" [lib] |> label "\nTY  a polymorphic rule and arguments of several types"
  |> x "consts E :: `'a list => bool` F :: `'a list => bool`"
  |> x "axiomatization where ef: `E xs ==> F (x # xs)` and en: `E [0::nat]` and eb: `E [True]` and ev: `E ([] :: 'a list)`"
  |> x "declare ef [template]" |> zero |> cmd "en eb ev" |> made "TY" 3 |> clean "TY"
  |> expect "TY" [("en.ef", "F [?x, 0]"), ("eb.ef", "F [?x, True]"), ("ev.ef", "F [?x]")];

(*the names are relative to the fact, and an interpretation puts its qualifier in front*)
val loc = x "locale L = fixes n :: nat assumes h: `A n`" #> cmd "(in L) h";
val _ = writeln "\nLL  two locales L of two theories";
val l1 = begin "T1" [with_law] |> loc |> finish; val l2 = begin "T2" [with_law] |> loc |> finish;
val _ = begin "T" [l1, l2] |> x "interpretation i: T1.L a by standard (rule ha)" |> x "interpretation j: T2.L a by standard (rule ha)" |> clean "LL"
  |> expect "LL" [("i.h.ab", "B a"), ("i.h.bc", "C a"), ("j.h.ab", "B a"), ("j.h.bc", "C a")];

(*`include` in a proof acts, without speaking*)
val _ = begin "T" [with_law] |> label "\nBU  a bundle" |> x "bundle bn = ha [apply_templates (limit 1)]" |> x "lemma True" |> x "proof -" |> zero |> x "include bn"
  |> made "BU included in a proof" 2 |> said "BU nothing said" [] |> clean "BU";
val _ = summary ();
