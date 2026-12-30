(* mo1: at a merge the instances are made after what the provider of concept's record does at the beginning of the theory: with the record the package leaves its completion to the provider, who registers it behind its own function of Theory.at_begin;
   a premise that the provider knows only from there on is not left on an instance; a function registered behind the completion, as another package's is, has no order with it, and the premise is left. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
(*a fact that the second package knows from the beginning of the next theory with several parents on*)
val pend = Thm.declaration_attribute (fn th => Cpt.Pending.map (Termtab.update (Thm.prop_of th, th)));
val entered = Unsynchronized.ref 0;
fun at_begin thy =
  let val pending = Cpt.Pending.get (Context.Theory thy) in
    if length (Theory.parents_of thy) < 2 orelse Termtab.is_empty pending then NONE
    else (entered := ! entered + 1; SOME (Termtab.fold (fn (_, th) => Context.the_theory o Cpt.enter th o Context.Theory) pending thy))
  end;
(*as concept will: what it enters at the beginning of a theory it hands over to the templates there*)
fun handing thy = at_begin thy |> Option.map (fn thy' =>
  Context.the_theory (Tpl.hand Walk.Automatic (SOME "kz") (Global_Theory.get_thm thy' "kz") (Context.Theory thy')));
(*own: f is the provider's own function, before the completion; else it is registered behind the completion*)
fun lib_with f own = begin "Lib" [probe] |> x "declare [[quick_and_dirty]]"
  |> (fn st => state_of (Toplevel.theory_of st |> Attrib.setup (Binding.name "pend") (Scan.succeed pend) ""
      |> (if own then Concept.put_at_begin f else Theory.at_begin f)))
  |> x "consts K :: `'a => bool` Q :: `'a => bool` P :: `'a => bool` R :: `'a => bool` z :: nat"
  |> x "axiomatization where kz: `K z` and qz: `Q z` and pq: `K x ==> Q x ==> P x` and kr: `K x ==> R x`" |> clean "the library" |> finish;
val lib = lib_with at_begin;
fun counts name e st = (writeln ("      facts entered at " ^ nat (! entered) ^ " beginnings");
  verdict (name ^ ": entered at " ^ nat e) (! entered = e); entered := 0; st);

val l = lib true;
val ta = begin "TA" [l] |> x "declare pq [template on `Q x`]" |> finish; val tb = begin "TB" [l] |> x "declare kz [pend]" |> cmd "qz" |> finish;
val _ = (entered := 0; Tpl.reset ());
val tc = begin "TC" [ta, tb] |> label "\n1 the rule in one parent, the fact and what the provider knows at the beginning in the other" |> made "1" 1 |> expect "1" [("qz.pq", "P z")] |> counts "1" 1
  |> cmd "qz" |> made "1 the command again" 0 |> clean "1" |> finish;
val _ = begin "TC'" [tb, ta] |> label "\n2 the other order of the parents" |> made "2" 1 |> expect "2" [("qz.pq", "P z")] |> counts "2" 1 |> clean "2";
val _ = begin "TD" [tc, begin "TC2" [tc] |> finish] |> label "\n3 above the merge nothing is lacking" |> made "3" 0 |> expect "3" [("qz.pq", "P z")] |> counts "3" 0 |> clean "3";
val r = begin "R" [l] |> x "declare pq [template on `Q x`]" |> finish; val ra = begin "RA" [r] |> x "declare kz [pend]" |> finish; val rb = begin "RB" [r] |> cmd "qz" |> finish;
val _ = (entered := 0; Tpl.reset ());
val _ = begin "RC" [ra, rb] |> label "\n4 both parents have the rule: the instance of the parent stays" |> made "4" 0 |> expect "4" [("qz.pq", "K z ==> P z")] |> counts "4" 1 |> clean "4";
val x3 = begin "X3" [l] |> x "consts Q3 :: `'a => bool`" |> x "axiomatization where p3: `Q3 x ==> P x`" |> x "declare p3 [template]" |> finish;
val _ = (entered := 0; Tpl.reset ());
val _ = begin "XC" [x3, tb] |> label "\n5 a rule is lacking that fits no fact: nothing is made" |> made "5" 0 |> counts "5" 1 |> clean "5";

val l0 = lib false;
val ta0 = begin "TA" [l0] |> x "declare pq [template on `Q x`]" |> finish; val tb0 = begin "TB" [l0] |> x "declare kz [pend]" |> cmd "qz" |> finish;
val _ = (entered := 0; Tpl.reset ());
val _ = begin "TC" [ta0, tb0] |> label "\n6 the function registered behind the completion: the premise is left" |> made "6" 1 |> expect "6" [("qz.pq", "K z ==> P z")] |> counts "6" 1 |> clean "6";

fun hands name own rows =
  let
    val l = lib_with handing own;
    val ta = begin "TA" [l] |> x "declare pq [template on `Q x`]" |> x "declare kr [template]" |> finish;
    val tb = begin "TB" [l] |> x "declare kz [pend]" |> cmd "qz" |> finish;
    val _ = (entered := 0; Tpl.reset ());
    val _ = begin "TC" [ta, tb] |> label ("\n" ^ name ^ " the parents (TA, TB)") |> made name 2 |> expect name rows |> clean name;
    val _ = (entered := 0; Tpl.reset ());
  in begin "TC'" [tb, ta] |> label ("\n" ^ name ^ " the parents (TB, TA)") |> made (name ^ " the other order") 2 |> expect (name ^ " the other order") rows |> clean (name ^ " the other order") end;
val _ = hands "7 what the provider does at the beginning hands a fact over to the templates;" true [("kz.kr", "R z"), ("qz.pq", "P z")];
val _ = hands "8 the same by a function registered behind the completion;" false [("kz.kr", "R z"), ("qz.pq", "K z ==> P z")];
val _ = summary ();
