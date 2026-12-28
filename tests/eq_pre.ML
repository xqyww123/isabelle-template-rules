(*  Title:      tests/eq_pre.ML

What the body eq2 has: a library of rings over groups and monoids.  A fact `subring R S` hands on
`subgroup (addg R) S` and `submonoid (mulm R) S`, as concept's extraction does; `full_subring` hands on `subring`,
`central_subring` hands on `full_subring`.  Each site has its closure rules: 4 + k at subgroup, 3 at submonoid,
7 + 2k at each of the three ring sites, of which 7 + k say, after the hook, what the rules of the sites handed
on say.  The hook stands for concept's selector rewriting.  In the texts a backquote stands for a quote.
*)

val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");

structure Eq =
struct

(* concept's extraction, in short: the fact and all that the extraction rules give, handed on as one fact *)

val extraction = Unsynchronized.ref ([]: thm list);
fun closure th =
  th :: maps (fn r => (case try (fn () => th RS r) () of SOME th' => closure th' | NONE => [])) (! extraction);
fun node fact : Walk.node =
  {kind = "concept_e", fact = fact, form = NONE, data = NONE,
   one = fn _ => fn _ => fn _ => NONE,
   taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn _ => fn context =>
     Tpl.hand_on {fact = th, name = NONE} (closure th) context}};

(*the same, each entry with the segment of the nested instance that it came through: "add" behind the first
  extraction rule*)
fun closure_q q th =
  (q, th) ::
    flat (map_index (fn (i, r) =>
      (case try (fn () => th RS r) () of
        SOME th' => closure_q (if i = 0 then Binding.name "add" else q) th'
      | NONE => [])) (! extraction));
fun node_q fact : Walk.node =
  {kind = "concept_q", fact = fact, form = NONE, data = NONE,
   one = fn _ => fn _ => fn _ => NONE,
   taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn _ =>
     fold (fn (q, entry) => Template_Rules.hand_on {fact = th, name = NONE, qualifier = q} [entry])
       (closure_q Binding.empty th)}};


(* the selector rewriting *)

val selectors = Unsynchronized.ref (NONE: simpset option);
val hook_calls = Unsynchronized.ref 0;
fun hook ctxt th =
  (hook_calls := ! hook_calls + 1;
   Rule_Cases.save th (Simplifier.simplify (put_simpset (the (! selectors)) ctxt) th));


(* the texts *)

fun mem t = t ^ " : H";
fun group_laws k =
  [("g_closed", "x : H ==> y : H ==> mult G x y : H"), ("g_inv", "x : H ==> inv G x : H"),
   ("g_one", "one G : H"), ("g_div", "x : H ==> y : H ==> mult G x (inv G y) : H")] @
  map (fn i => ("g_w" ^ nat i, "x : H ==> y : H ==> mult G (wd G " ^ nat i ^ " x) y : H")) (1 upto k);
val monoid_laws =
  [("m_closed", "x : H ==> y : H ==> mult G x y : H"), ("m_one", "one G : H"),
   ("m_sq", "x : H ==> mult G x x : H")];
(*the same in the words of a ring, and k laws that only a ring has*)
fun ring_laws k =
  [("add_closed", "x : H ==> y : H ==> add G x y : H"), ("add_inv", "x : H ==> neg G x : H"),
   ("add_one", "zero G : H"), ("add_div", "x : H ==> y : H ==> add G x (neg G y) : H")] @
  map (fn i => ("add_w" ^ nat i, "x : H ==> y : H ==> add G (wd (addg G) " ^ nat i ^ " x) y : H")) (1 upto k) @
  [("closed", "x : H ==> y : H ==> times G x y : H"), ("one", "unit G : H"), ("sq", "x : H ==> times G x x : H")] @
  map (fn i => ("r_w" ^ nat i, "x : H ==> y : H ==> times G (add G x (wd G " ^ nat i ^ " y)) y : H")) (1 upto k);

val sites = ["subring", "full_subring", "central_subring"];
fun site_axioms site pre laws =
  map (fn (name, text) => pre ^ name ^ ": `" ^ site ^ " G H ==> " ^ text ^ "`") laws;
fun rule_names k =
  map (prefix "sg_" o #1) (group_laws k) @ map (prefix "sm_" o #1) monoid_laws @
  maps (fn site => map (prefix (site ^ "_") o #1) (ring_laws k)) sites;

end;

(*the theory with the constants, the rules of the sites not yet declared, and the facts*)
fun eq_base k =
  begin ("Base" ^ nat k) [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x ("consts subring :: `nat => nat set => bool` full_subring :: `nat => nat set => bool`" ^
      " central_subring :: `nat => nat set => bool` subgroup :: `nat => nat set => bool`" ^
      " submonoid :: `nat => nat set => bool` addg :: `nat => nat` mulm :: `nat => nat`" ^
      " mult :: `nat => nat => nat => nat` one :: `nat => nat` inv :: `nat => nat => nat`" ^
      " add :: `nat => nat => nat => nat` zero :: `nat => nat` neg :: `nat => nat => nat`" ^
      " times :: `nat => nat => nat => nat` unit :: `nat => nat` wd :: `nat => nat => nat => nat`" ^
      " U :: `nat => nat set => bool` R :: nat S :: `nat set`")
  |> axioms ["sel_mult: `mult (addg G) x y = add G x y`", "sel_one: `one (addg G) = zero G`",
      "sel_inv: `inv (addg G) x = neg G x`", "sel_times: `mult (mulm G) x y = times G x y`",
      "sel_unit: `one (mulm G) = unit G`"]
  |> axioms ["to_add: `subring G H ==> subgroup (addg G) H`", "to_mul: `subring G H ==> submonoid (mulm G) H`",
      "to_sub: `full_subring G H ==> subring G H`", "to_full: `central_subring G H ==> full_subring G H`"]
  |> axioms (Eq.site_axioms "subgroup" "sg_" (Eq.group_laws k) @ Eq.site_axioms "submonoid" "sm_" Eq.monoid_laws @
      maps (fn site => Eq.site_axioms site (site ^ "_") (Eq.ring_laws k)) Eq.sites)
  |> axioms ["K: `subring R S`", "KF: `full_subring R S`", "KC: `central_subring R S`", "um: `subring G H ==> U G H`"]
  |> (fn st =>
      let val thy = Toplevel.theory_of st in
        Eq.extraction := map (Global_Theory.get_thm thy) ["to_add", "to_mul", "to_sub", "to_full"];
        Eq.selectors :=
          SOME (simpset_of (Simplifier.add_simps
            (map (Global_Theory.get_thm thy) ["sel_mult", "sel_one", "sel_inv", "sel_times", "sel_unit"])
            (put_simpset HOL_basic_ss (Proof_Context.init_global thy))));
        state_of (Context.theory_map (Concept.add_post_processing 5 (instance_hook Eq.hook)) thy)
      end);
fun declare_names list names st = fold (fn name => x ("declare " ^ name ^ " [template " ^ list ^ "]")) names st;
(*each law at the one site that has it first: the laws of a group and of a monoid there, the k laws that only a ring
  has at subring*)
fun once_names k =
  map (prefix "sg_" o #1) (Eq.group_laws k) @ map (prefix "sm_" o #1) Eq.monoid_laws @
  map (fn i => "subring_r_w" ^ nat i) (1 upto k);
val chain_rules = "declare to_add [template_chain! add] to_mul [template_chain!] to_sub [template_chain!] to_full [template_chain!]";
(*the copies of the ring sites under the names of the rules that give the same at what is handed on, with [simp, intro]*)
fun coinciding k st =
  let
    val thy = Toplevel.theory_of st;
    fun same name =
      (case try (unprefix "add_") name of
        SOME a => "sg_g_" ^ a
      | NONE => if member (op =) ["closed", "one", "sq"] name then "sm_m_" ^ name else "subring_" ^ name);
    val list =
      map (fn a => Attrib.check_src (Proof_Context.init_global thy) (Token.make_src (a, Position.none) []))
        ["simp", "intro"];
    fun add site (name, _) =
      Template_Rules.add_rule
        {binding = Template_Rules.rule_binding (Global_Theory.get_thm thy (same name)), trigger = 1, chain = NONE,
          list = list}
        (Global_Theory.get_thm thy (site ^ "_" ^ name));
    val add_all = fold (fn site => fold (add site) (Eq.ring_laws k)) Eq.sites;
  in state_of (Context.theory_of (add_all (Context.Theory thy))) end;
(*every: each site registers its copies; coincide: the same, the names of the copies
  those of the rules at what is handed on; once: each law at one site, the conditions handed on by concept; chain:
  each law at one site, the conditions by chain rules with "!"*)
fun register "every" list k = declare_names list (Eq.rule_names k)
  | register "coincide" list k =
      declare_names list (map (prefix "sg_" o #1) (Eq.group_laws k) @ map (prefix "sm_" o #1) Eq.monoid_laws) #>
      coinciding k
  | register "once" list k = declare_names list (once_names k)
  | register "chain" list k = declare_names list (once_names k) #> x chain_rules
  | register way _ _ = error ("no way " ^ way);

(*the fact handed over in a proof: as concept hands a concept fact over; by the automatic form of the attribute*)
fun hand_e name ctxt =
  Context.the_proof (Walk.hand_over (Eq.node (Proof_Context.get_thm ctxt name)) (Context.Proof ctxt));
fun hand_a name ctxt =
  #2 (Thm.proof_attributes [Tpl.apply_form Walk.Automatic NONE NONE] (Proof_Context.get_thm ctxt name) ctxt);
fun hand_q name ctxt =
  Context.the_proof (Walk.hand_over (Eq.node_q (Proof_Context.get_thm ctxt name)) (Context.Proof ctxt));
fun hand_by "chain" = hand_a
  | hand_by _ = hand_e;
(*CPU time in ms: the least of n runs from the same context*)
fun least n f =
  let
    fun run () = let val t = Timing.start (); val _ = f () in Time.toReal (#cpu (Timing.result t)) * 1000.0 end;
  in fold (fn _ => fn m => Real.min (m, run ())) (1 upto n) (run ()) end;
fun ms r = Real.fmt (StringCvt.FIX (SOME 2)) r;
