(* scen.ML: the cases of w1, which has the list "stated" with which seen_line compares. *)
fun cpu f = let val t = Timing.start () val _ = f () in Time.toReal (#cpu (Timing.result t)) end;
fun load () = hd (split_lines (File.read (Path.explode "/proc/loadavg")));
val nat = string_of_int;
fun oneline s = String.translate (fn #"\n" => " " | c => str c) s;
fun canon s = writeln ("=| " ^ s);
val thy1 = Context.the_global_context ();

fun exec text st =
  fold (fn tr => fn st =>
    (case Toplevel.command_errors tr st of
      (_, SOME st') => st'
    | (errs, NONE) => (writeln ("   ERROR: " ^ oneline (cat_lines (map (#2 o #1) errs))); st)))
    (Outer_Syntax.parse_text (Toplevel.theory_of st)
       (fn () => {skip_theory = false, theory = Toplevel.theory_of st}) Position.start text) st;
val base = Toplevel.make_state (SOME (Context.Theory thy1))
  |> exec "consts sc :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" R0 :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\" W :: \"(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\""
  |> exec ("consts " ^ implode_space (maps (fn c => [c ^ " :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\"", "E" ^ c ^ " :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\""]) ["A", "B", "C", "D"]));
fun axioms specs = exec ("axiomatization where " ^ space_implode " and " specs);
fun law_as flags pred tag i =
  "law_" ^ tag ^ "_" ^ nat i ^ " " ^ flags ^ ": \"" ^ pred ^ " f \<Longrightarrow> f (sc " ^ nat i ^
  " x) = sc " ^ nat i ^ " (f x)\"";
val law = law_as "[template [simp]]";
fun chain_as flags name from to wrap =
  name ^ " " ^ flags ^ ": \"" ^ from ^ " f \<Longrightarrow> " ^ to ^ " (" ^ wrap ^ ")\"";
val chain = chain_as "[template_chain]";
fun in_proof assumes st = st |> exec ("lemma " ^ assumes ^ " shows True") |> exec "proof -" |> Toplevel.context_of;
fun with_limit n = Config.put Walk.forward_app_limit n;
fun hand form ths ctxt = fold (fn th => Context.proof_map (Tpl.hand form NONE th)) ths ctxt;
fun declare flags th ctxt = #2 (Thm.proof_attributes [Tpl.template_list flags] th ctxt);
fun reads ctxt xname =
  (Proof_Context.get_fact ctxt (Facts.named xname)
    |> map (fn th => oneline (Thm.string_of_thm ctxt th)) |> commas)
  handle ERROR msg => "ERROR: " ^ hd (split_lines msg);
fun creads ctxt names = canon ("reads: " ^ commas (map (fn n => n ^ " = " ^ reads ctxt n) names));
fun width_of ctxt th = Walk_Log.width (Context.Proof ctxt) (Tpl.key_of th);
fun widths_of ctxt ths =
  commas (map (fn th => oneline (Syntax.string_of_term ctxt (Thm.concl_of th)) ^ " " ^ nat (width_of ctxt th)) ths);
fun get ctxt = Proof_Context.get_thm ctxt;
fun preds names st =
  let val thy = Toplevel.theory_of st in
    Toplevel.make_state (SOME (Context.Theory
      (Context.theory_map (Cpt.Preds.put (map (Sign.intern_const thy) names)) thy)))
  end;
fun rules2 names st =
  let val thy = Toplevel.theory_of st in
    Toplevel.make_state (SOME (Context.Theory
      (Context.theory_map (Cpt2.Rules.put (map (Global_Theory.get_thm thy) names)) thy)))
  end;
fun extract2 th = Context.proof_map (Cpt2.extract th);
fun reset () = (Tpl.reset (); Cpt.put := 0; Cpt2.reset ());
(*one hand-over: what it made, bound and said*)
fun seen_line label =
  (compare_stated label (! Tpl.made) (length (! Walk_Log.warnings));
  canon (label ^ ": made " ^ nat (! Tpl.made) ^ "; said: " ^
    (if null (! Walk_Log.warnings) then "nothing" else space_implode " / " (rev (! Walk_Log.warnings)))));
fun did label f ctxt =
  let
    val _ = reset ();
    val ctxt' = f ctxt;
    val _ = writeln ("   " ^ label ^ ":  " ^ Tpl.stats () ^
      (if ! Cpt2.calls > 0 then ";  the second package: step called " ^ nat (! Cpt2.calls) ^ ", gave nothing " ^
        nat (! Cpt2.nothing) ^ ", entries " ^ nat (! Cpt2.entries) else ""));
    val _ = seen_line label;
  in ctxt' end;
(*the instances that the context has under a name*)
fun dump label ctxt =
  let
    val named =
      Facts.dest_static false [Global_Theory.facts_of (Proof_Context.theory_of ctxt)] (Proof_Context.facts_of ctxt)
      |> filter (fn (_, ths) => exists Tpl.is_instance ths) |> sort_by #1;
  in
    canon (label ^ ": " ^ nat (length named) ^ " names of instances in the context");
    List.app (fn (name, ths) =>
      canon ("   " ^ name ^ ": " ^ commas (map (oneline o Thm.string_of_thm ctxt) ths))) named
  end;
fun dump_thy label thy =
  let
    val named =
      Facts.dest_static false [] (Global_Theory.facts_of thy)
      |> filter (fn (_, ths) => exists Tpl.is_instance ths) |> sort_by #1;
  in
    canon (label ^ ": " ^ nat (length named) ^ " names of instances in the theory");
    List.app (fn (name, ths) =>
      canon ("   " ^ name ^ ": " ^ commas (map (oneline o Thm.string_of_thm_global thy) ths))) named
  end;
val _ = writeln ("\nVARIANT " ^ variant ^ "; load " ^ load ());

(** I1 to I8: one fact, a tree of chain rules and laws **)

val hv =
  base
  |> axioms (map (law "R0" "r") (1 upto 4) @ [chain "to_A" "R0" "A" "f", chain "to_C" "R0" "C" "f",
      chain "to_B" "R0" "B" "f", chain "to_D" "R0" "D" "f"])
  |> axioms (map (law "A" "a") (1 upto 2) @ map (law "B" "b") (1 upto 40) @ map (law "C" "c") (1 upto 6) @
      map (law "D" "d") (1 upto 25))
  |> axioms (map (fn c => chain ("down_" ^ c) c ("E" ^ c) "f") ["A", "B", "C", "D"])
  |> axioms (maps (fn c => map (law ("E" ^ c) ("e" ^ c)) (1 upto 3)) ["A", "B", "C", "D"])
  |> axioms [law_as "" "ED" "ed" 8];
fun proof n = with_limit n (hv |> in_proof "assumes a: \"R0 (p::nat \<Rightarrow> nat)\"");

val _ = writeln "\nI1  R0 p: 4 laws and chain rules to A (2 laws), C (6), B (40), D (25); below each a predicate with 3 laws; 97 in all";
val _ = List.app (fn n =>
  let val ctxt = proof n; val a = get ctxt "a" in
    ctxt |> did ("I1 limit " ^ nat n) (hand Walk.Automatic [a])
    |> (fn c => (canon ("I1 limit " ^ nat n ^ ": width of R0 p " ^ nat (width_of c a)); dump ("I1 limit " ^ nat n) c))
  end) [100, 64, 32, 16, 0];

val _ = writeln "\nI2  at the limit 32: again; the limit raised to 100; again";
val _ =
  let val ctxt = proof 32; val a = get ctxt "a" in
    ctxt |> did "I2 R0 p handed over at 32" (hand Walk.Automatic [a])
    |> did "I2 the same again" (hand Walk.Automatic [a])
    |> with_limit 100
    |> did "I2 again at the limit 100" (hand Walk.Automatic [a])
    |> (fn c => (canon ("I2 width of R0 p " ^ nat (width_of c a)); c))
    |> did "I2 and again" (hand Walk.Automatic [a])
    |> dump "I2"
  end;

val _ = writeln "\nI3  at the limit 100: a law of ED (the deepest level) declared, R0 p handed over again";
val _ =
  let val ctxt = proof 100; val a = get ctxt "a" in
    ctxt |> did "I3 R0 p handed over" (hand Walk.Automatic [a])
    |> declare ["simp"] (get ctxt "law_ed_8")
    |> did "I3 a law of ED declared, R0 p again" (hand Walk.Automatic [a])
    |> (fn c => (creads c ["a.law_ed_8"]; canon ("I3 width of R0 p " ^ nat (width_of c a)); c))
    |> did "I3 and again" (hand Walk.Automatic [a])
  end;

val small =
  base
  |> axioms (map (law "R0" "r") [1, 2] @ [chain "to_a" "R0" "A" "f"] @ map (law "A" "a") [1, 2] @
      [chain "down_a" "A" "EA" "f", law "EA" "ea" 1])
  |> axioms [law_as "" "R0" "r" 8, law_as "" "EA" "ea" 8];
fun sproof n = with_limit n (small |> in_proof "assumes a: \"R0 (p::nat \<Rightarrow> nat)\" and a2: \"A (p::nat \<Rightarrow> nat)\"");

val _ = writeln "\nI4  R0 p: 2 laws and a chain rule to A (2 laws and a chain rule to EA, 1 law): the names bound when the walk ends";
val _ =
  let val ctxt = sproof 100; val a = get ctxt "a" in
    ctxt |> did "I4 R0 p handed over" (hand Walk.Automatic [a])
    |> (fn c =>
      let val th = get c "a.law_ea_1" in
        creads c ["a.law_ea_1", "a.to_a"];
        canon ("I4 a.law_ea_1 tagged: " ^ Bool.toString (Tpl.is_instance th) ^ ";  name hint: " ^
          (if Thm.has_name_hint th then #1 (Thm.get_name_hint th) else "none"));
        c
      end)
    |> did "I4 a.to_a (a tagged instance) handed over with apply_templates?" (fn c => hand Walk.Automatic [get c "a.to_a"] c)
  end;

val _ = writeln "\nI5  the taking apart of A p reaches the dest limit: the node is dropped when its level begins";
val _ =
  let
    val ctxt = sproof 100; val a = get ctxt "a"; val a2 = get ctxt "a2";
    (*put into the table without the test at the registration, as a merge of theories can bring a loop in*)
    val round = Thm.trivial (Thm.cprop_of a2);
  in
    ctxt |> Context.proof_map (Template_Store.add_dest_rule round)
    |> did "I5 R0 p handed over" (hand Walk.Automatic [a])
    |> (fn c => (creads c ["a.law_a_1"]; canon ("I5 widths: " ^ widths_of c [a, a2]);
        J.verdict "I5 nothing is recorded of the argument that was dropped"
          (not (member (op aconv) (Tpl.opened (Context.Proof c)) (Tpl.key_of a2)) andalso
            not (Termtab.defined (#reached (#walk (Template_Rules.record_of (Context.Proof c)))) (Tpl.key_of a2))); c))
    |> did "I5 the same again (the table still at fault)" (hand Walk.Automatic [a])
    |> Context.proof_map (Template_Store.del_dest_rule round)
    |> did "I5 again, the table mended" (hand Walk.Automatic [a])
    |> (fn c => (creads c ["a.law_a_1"]; canon ("I5 widths: " ^ widths_of c [a, a2]); c))
    |> did "I5 and again" (hand Walk.Automatic [a])
  end;

val _ = writeln "\nI6  a post-processing hook that raises an error at three of the seven instances";
val _ =
  let
    val ctxt0 = sproof 100; val a = get ctxt0 "a";
    val fails = Unsynchronized.ref true;
    val ea1 = Thm.prop_of ((get ctxt0 "a2" RS get ctxt0 "down_a") RS get ctxt0 "law_ea_1");
    fun hook' _ inst = if ! fails andalso Thm.prop_of inst aconv ea1 then error "hook" else inst;
    val ctxt = Context.proof_map (Concept.add_post_processing 2 (instance_hook hook')) ctxt0;
  in
    ctxt |> did "I6 R0 p handed over" (hand Walk.Automatic [a])
    |> (fn c => (creads c ["a.law_ea_1"]; c))
    |> did "I6 the same again (the hook still fails)" (hand Walk.Automatic [a])
    |> (fn c => (fails := false; c))
    |> did "I6 again, the hook mended" (hand Walk.Automatic [a])
    |> (fn c => (creads c ["a.law_ea_1"]; c))
    |> did "I6 and again" (hand Walk.Automatic [a])
    |> dump "I6"
  end;

val _ = writeln "\nI7  at the limit 5: R0 p handed over; then A p, stated by the user, handed over itself";
val _ =
  let
    val ctxt = sproof 5; val a = get ctxt "a"; val a2 = get ctxt "a2";
    val ea = a2 RS get ctxt "down_a";
    fun ws c = (canon ("I7 widths: " ^ widths_of c [a, a2, ea]); c);
  in
    ctxt |> did "I7 R0 p handed over" (hand Walk.Automatic [a]) |> ws
    |> did "I7 A p handed over" (hand Walk.Automatic [a2]) |> ws
    |> (fn c => (creads c ["a.law_ea_1", "a2.law_ea_1"]; c))
    |> declare ["simp"] (get ctxt "law_r_8")
    |> with_limit 7
    |> did "I7 a law of R0 declared, the limit now 7, R0 p again" (hand Walk.Automatic [a]) |> ws
    |> (fn c => (creads c ["a.law_r_8"]; c))
    |> dump "I7"
  end;

val forms =
  let
    val st = base
      |> exec "consts cg :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\""
      |> axioms (map (law "R0" "r") [1, 2] @ [chain "to_a" "R0" "A" "f"] @ map (law "A" "a") [1, 2] @
          [chain_as "[template [extract_cx]]" "to_cg" "R0" "cg" "f", law "cg" "cg" 3, "w: \"R0 g\""]);
    val thy = Toplevel.theory_of st;
  in
    Toplevel.make_state (SOME (Context.Theory
      (Context.theory_map (Cpt.Preds.put [Sign.intern_const thy "cg"]) thy)))
  end;
val _ = writeln "\nI8  w: R0 ?g; R0 has 2 laws, a chain rule to A (2 laws), and a rule to cg whose instance is handed to the second package (cg has 1 law)";
val _ =
  let val ctxt = with_limit 100 (forms |> in_proof "assumes a: \"R0 (p::nat \<Rightarrow> nat)\""); val w = get ctxt "w" in
    ctxt |> did "I8 w handed over with apply_templates?" (hand Walk.Automatic [w])
    |> did "I8 w with apply_templates? again" (hand Walk.Automatic [w])
    |> did "I8 w handed over with apply_templates" (hand Walk.By_Hand [w])
    |> (fn c => (creads c ["w.law_a_1", "w.law_cg_3"]; c))
    |> did "I8 w with apply_templates again" (hand Walk.By_Hand [w])
    |> did "I8 w with apply_templates? after it" (hand Walk.Automatic [w])
    |> dump "I8"
  end;

(** S1 to S5, T1, T2: a second package **)

val fix1 =
  base
  |> exec "consts sw :: \"(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat\" wr :: \"(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat\" p0 :: \"nat \<Rightarrow> nat\""
  |> axioms ["r_a: \"R0 f \<Longrightarrow> A f\"", "r_b: \"R0 f \<Longrightarrow> B f\"", "r_c: \"R0 f \<Longrightarrow> C f\"", "r_d: \"R0 f \<Longrightarrow> D f\"",
       "r_a2: \"R0 f \<Longrightarrow> A (sw f)\"", "r_form: \"R0 (wr f) \<Longrightarrow> R0 f\"", "wr_def: \"wr f = f\""]
  |> axioms (map (fn c => law c (String.map Char.toLower c) 1) ["A", "B", "C", "D"] @ [law "R0" "r" 1])
  |> axioms ["late_a: \"A f \<Longrightarrow> f (sc 9 x) = sc 9 (f x)\"", "h0: \"R0 p0\""];

val _ = writeln "\nS1  h: R0 p; the second package's rules give the entries A p, B p; one law for each; then a law of A is declared in the proof";
val _ =
  let
    val ctxt = with_limit 100 (fix1 |> rules2 ["r_a", "r_b"] |> in_proof "assumes h: \"R0 (p::nat \<Rightarrow> nat)\"");
    val h = get ctxt "h";
    val ctxt1 = ctxt |> did "S1 h handed to the second package" (extract2 h);
    val ctxt2 = ctxt1 |> did "S1 h again, nothing declared" (extract2 h);
    val ctxt3 = ctxt2 |> declare ["simp"] (get ctxt2 "late_a");
    val ctxt4 = ctxt3 |> did "S1 a law of A declared, h again" (extract2 h);
    val ctxt5 = ctxt4 |> did "S1 h again" (extract2 h);
  in dump "S1" ctxt5 end;

val _ = writeln "\nS2  h: R0 p; the second package's rules give A p, B p, C p, D p, one law for each; at the limit 3 its step refuses the entry D p; then the limit is 100";
val _ =
  let
    val ctxt = with_limit 3 (fix1 |> rules2 ["r_a", "r_b", "r_c", "r_d"] |> in_proof "assumes h: \"R0 (p::nat \<Rightarrow> nat)\"");
    val h = get ctxt "h";
    val ctxt1 = ctxt |> did "S2 limit 3, h handed to the second package" (extract2 h);
    val ctxt2 = ctxt1 |> did "S2 limit 3, h again" (extract2 h);
    val ctxt3 = ctxt2 |> with_limit 100 |> did "S2 limit 100, h again" (extract2 h);
    val ctxt4 = ctxt3 |> did "S2 limit 100, h again" (extract2 h);
  in dump "S2" ctxt4 end;

val fixb =
  base
  |> exec "consts S :: \"nat \<Rightarrow> nat \<Rightarrow> bool\" G :: \"nat \<Rightarrow> bool\" L :: \"nat \<Rightarrow> nat \<Rightarrow> bool\""
  |> axioms ["t1 [template]: \"S h g \<Longrightarrow> G g \<Longrightarrow> L h g\""]
  |> preds ["S", "G"];
val _ = writeln "\nS3  the batch sub: S h0 g0, grp: G g0; the rule t1: S ?h ?g ==> G ?g ==> L ?h ?g; the hook of the second package removes a premise that is in its table Known";
val _ = List.app (fn (label, by, f) =>
  let
    val _ = Cpt.known_by := by;
    val ctxt = fixb |> in_proof "assumes sub: \"S (h0::nat) g0\" and grp: \"G (g0::nat)\"";
    val ths = [get ctxt "sub", get ctxt "grp"];
    val _ = reset ();
    val ctxt' = Context.proof_map (Walk.together (f ths)) ctxt;
    val _ = Cpt.known_by := Cpt.At_Step;
  in
    seen_line ("S3 " ^ label); creads ctxt' ["sub.t1"]
  end)
  [("the table written in the step; every fact to the second package, then every fact to the templates",
    Cpt.At_Step, fn ths => fold Cpt.extract ths #> fold (Tpl.hand Walk.Automatic NONE) ths),
   ("the table written at the end of the walk (at_end); the same hand-overs",
    Cpt.At_End, fn ths => fold Cpt.extract ths #> fold (Tpl.hand Walk.Automatic NONE) ths),
   ("the table written by a node of a second kind, handed over between the two halves",
    Cpt.By_Node, fn ths => fold Cpt.extract ths #> fold Cpt.lookup ths #> fold (Tpl.hand Walk.Automatic NONE) ths),
   ("the same, the second package alone takes the facts (no half of the templates)",
    Cpt.By_Node, fn ths => fold Cpt.extract ths #> fold Cpt.lookup ths),
   ("the table written at the end of the walk; the second package alone takes the facts",
    Cpt.At_End, fn ths => fold Cpt.extract ths)];

val _ = writeln "\nS4  h: R0 (wr p); the second package's rule gives the entry R0 p, another form of the fact; one law of R0";
val _ = List.app (fn (label, hooked) =>
  let
    val st = fix1 |> rules2 ["r_form"];
    val thy = Toplevel.theory_of st;
    val wr_def = Global_Theory.get_thm thy "wr_def";
    fun hook ctxt th = Simplifier.simplify (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps [wr_def]) th;
    val st' =
      if hooked then
        Toplevel.make_state (SOME (Context.Theory (Context.theory_map (Concept.add_post_processing 2 (instance_hook hook)) thy)))
      else st;
    val ctxt = with_limit 100 (st' |> in_proof "assumes h: \"R0 (wr (p::nat \<Rightarrow> nat))\"");
    val h = get ctxt "h";
    val ctxt' = ctxt |> did ("S4 " ^ label) (Context.proof_map (Walk.together (Cpt2.extract h #> Tpl.hand Walk.Automatic NONE h)));
  in dump ("S4 " ^ label) ctxt' end)
  [("no post-processing hook", false),
   ("a post-processing hook that rewrites wr ?f to ?f", true)];

val _ = writeln "\nS5  h: R0 p; the second package's rules give the entries A p and A (sw p); one law of A";
val _ =
  let
    val ctxt = with_limit 100 (fix1 |> rules2 ["r_a", "r_a2"] |> in_proof "assumes h: \"R0 (p::nat \<Rightarrow> nat)\" and k: \"A (p::nat \<Rightarrow> nat)\"");
    val h = get ctxt "h";
    val ctxt1 = ctxt |> did "S5 h handed to the second package" (extract2 h);
    val ctxt2 = ctxt1 |> did "S5 then k: A p, stated by the user, handed to the templates (apply_templates?)"
      (Context.proof_map (Tpl.hand Walk.Automatic NONE (get ctxt1 "k")));
  in dump "S5" ctxt2 end;

(*its step is called: every rule of Cpt2.Rules that fits gives an entry, at every call; an entry
  counts where the walk has not got it from this step before (the table Put)*)
structure Cpt3 =
struct
val calls = Unsynchronized.ref 0;
structure Put = Generic_Data
(
  type T = unit Termtab.table;
  val empty = Termtab.empty;
  val merge = Termtab.merge (K true);
);
fun node never_settled fact : Walk.node =
  {kind = "concept3", fact = fact, form = NONE, data = NONE,
   one = fn _ => fn _ => fn _ => NONE,
   taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn w => fn context =>
     let
       val _ = calls := ! calls + 1;
       val _ = if never_settled then say_unfinished w else ();
       val entries = map_filter (fn r => try (fn () => th RS r) ()) (Cpt2.Rules.get context);
     in
       fold (fn e => fn context =>
         let val new = not (Termtab.defined (Put.get context) (Thm.prop_of e)) in
           (if new then Walk.add w 1 else ();
            context |> Put.map (Termtab.update (Thm.prop_of e, ()))
            |> Tpl.hand_on {fact = th, name = NONE} [e])
         end) entries context
     end}};
end;
fun rules2_thy names st =
  let val thy = Toplevel.theory_of st in
    Context.theory_map (Cpt2.Rules.put (map (Global_Theory.get_thm thy) names)) thy
  end;

val _ = writeln "\nT1  on a theory: h0: R0 p0 handed to a second package that takes its fact apart at every call, three times; its rules give A p0, B p0; one law for each";
val _ = List.app (fn (label, never_settled) =>
  let
    val thy0 = rules2_thy ["r_a", "r_b"] fix1;
    val h0 = Global_Theory.get_thm thy0 "h0";
    fun once n thy =
      let
        val _ = (Tpl.reset (); Cpt3.calls := 0);
        val thy' = Context.theory_map (Walk.hand_over (Cpt3.node never_settled h0)) thy;
        val _ = writeln ("   " ^ label ^ ", hand-over " ^ nat n ^ ":  its step called " ^ nat (! Cpt3.calls) ^ ";  templates: " ^ Tpl.stats ());
        val _ = seen_line ("T1 " ^ label ^ ", hand-over " ^ nat n);
        val _ = canon ("T1 " ^ label ^ ", hand-over " ^ nat n ^ ": width of R0 p0 " ^
          nat (Walk_Log.width (Context.Theory thy') (Tpl.key_of h0)));
      in thy' end;
    val thy3 = thy0 |> once 1 |> once 2 |> once 3;
  in dump_thy ("T1 " ^ label) thy3 end)
  [("the step says nothing of itself", false),
   ("the step says unfinished", true)];

val _ = writeln "\nT2  in a proof: h: R0 p; the second package's rules give the entries A p and A (sw p); the law late_a of A";
val _ = List.app (fn (label, f) =>
  let
    val st = Toplevel.make_state (SOME (Context.Theory (rules2_thy ["r_a", "r_a2"] fix1)));
    val ctxt = with_limit 100 (st |> in_proof "assumes h: \"R0 (p::nat \<Rightarrow> nat)\"");
    val h = get ctxt "h";
    val late = get ctxt "late_a";
    val entries = [h RS get ctxt "r_a", h RS get ctxt "r_a2"];
    val _ = reset ();
    val ctxt' = f (h, late, entries) ctxt;
  in
    writeln ("   " ^ label);
    seen_line ("T2 " ^ label); dump ("T2 " ^ label) ctxt'
  end)
  [("the law declared first, then h handed to the second package",
    fn (h, late, _) => declare ["simp"] late #> Context.proof_map (Cpt2.extract h)),
   ("h first, then the law; the two recorded arguments handed over again together",
    fn (h, late, entries) => Context.proof_map (Cpt2.extract h) #> declare ["simp"] late #>
      Context.proof_map (Walk.together (fold (Tpl.hand Walk.Automatic NONE) entries))),
   ("h first, then the law; the two recorded arguments handed over again one after the other",
    fn (h, late, entries) => Context.proof_map (Cpt2.extract h) #> declare ["simp"] late #>
      fold (fn e => Context.proof_map (Tpl.hand Walk.Automatic NONE e)) entries)];

(** U1, U2, U2b, FL: a fact at its limit and a rule declared later **)

val ufix =
  base
  |> axioms (map (law "R0" "r") (1 upto 4) @ [chain "to_A" "R0" "A" "f"] @ map (law "A" "a") (1 upto 2))
  |> axioms ["other: \"W f g \<Longrightarrow> f (sc 9 x) = g x\"", law_as "" "A" "late" 9];
val _ = writeln "\nU1  7 instances, all made at the limit 7; then a template rule about another predicate W; the fact again; the limit 1000";
val _ =
  let
    val c0 = with_limit 7 (ufix |> in_proof "assumes h: \"R0 (p::nat \<Rightarrow> nat)\"");
    val h = get c0 "h";
  in
    c0 |> did "U1 first" (hand Walk.Automatic [h])
    |> did "U1 again" (hand Walk.Automatic [h])
    |> (fn c => declare [] (get c "other") c)
    |> did "U1 a rule about W declared, again" (hand Walk.Automatic [h])
    |> with_limit 1000
    |> did "U1 the limit 1000, again" (hand Walk.Automatic [h])
    |> dump "U1"
  end;
val _ = writeln "\nU2  7 instances, all made at the limit 7; then a law of A declared: again at 7, again at 7, at 8";
val _ =
  let
    val c0 = with_limit 7 (ufix |> in_proof "assumes h: \"R0 (p::nat \<Rightarrow> nat)\"");
    val h = get c0 "h";
  in
    c0 |> did "U2 first" (hand Walk.Automatic [h])
    |> did "U2 again" (hand Walk.Automatic [h])
    |> (fn c => declare ["simp"] (get c "law_late_9") c)
    |> did "U2 a law of A declared, again at 7" (hand Walk.Automatic [h])
    |> did "U2 again at 7" (hand Walk.Automatic [h])
    |> with_limit 8
    |> did "U2 at the limit 8" (hand Walk.Automatic [h])
    |> dump "U2"
  end;
val _ = writeln "\nU2b the same with a law owed at the limit 7: then the fact at the limit 5, at 7 again, at 5, at 7";
val _ =
  let
    val c0 = with_limit 7 (ufix |> in_proof "assumes h: \"R0 (p::nat \<Rightarrow> nat)\"");
    val h = get c0 "h";
  in
    c0 |> did "U2b first" (hand Walk.Automatic [h])
    |> (fn c => declare ["simp"] (get c "law_late_9") c)
    |> did "U2b a law of A declared, again at 7" (hand Walk.Automatic [h])
    |> with_limit 5
    |> did "U2b at the limit 5" (hand Walk.Automatic [h])
    |> with_limit 7
    |> did "U2b at the limit 7 again" (hand Walk.Automatic [h])
    |> with_limit 5
    |> did "U2b at the limit 5 again" (hand Walk.Automatic [h])
    |> with_limit 7
    |> did "U2b at the limit 7 a third time" (hand Walk.Automatic [h])
    |> dump "U2b"
  end;

val _ = writeln "\nFL  the first layer of a fact at its limit: 7 instances made at the limit 7; then a law of R0 itself is declared; the fact again at 7";
val _ =
  let
    val c0 = with_limit 7 (ufix |> axioms [law_as "" "R0" "rlate" 9] |> in_proof "assumes h: \"R0 (p::nat \<Rightarrow> nat)\"");
    val h = get c0 "h";
  in
    c0 |> did "FL first" (hand Walk.Automatic [h])
    |> (fn c => declare ["simp"] (get c "law_rlate_9") c)
    |> did "FL a law of R0 declared, again at 7" (hand Walk.Automatic [h])
    |> (fn c => (creads c ["h.law_rlate_9"]; c))
    |> did "FL again at 7" (hand Walk.Automatic [h])
    |> (fn c => declare ["simp"] (get c "law_late_9") c)
    |> did "FL a law of A declared, again at 7" (hand Walk.Automatic [h])
    |> did "FL again at 7 after it" (hand Walk.Automatic [h])
    |> dump "FL"
  end;

(** B7: a batch in which the first fact has nothing new and is at its limit, and the second
    reaches an argument that the first left **)

val bfix =
  base
  |> axioms (map (law "R0" "r") (1 upto 4) @ [chain "to_A" "R0" "A" "f"] @ map (law "A" "a") (1 upto 2))
  |> axioms [law "B" "b" 1, chain "b_to_A" "B" "A" "f"];
val _ = writeln "\nB7  big: R0 p (4 laws, a chain rule to A p), small: B p (1 law, a chain rule to A p); A has 2 laws; the limit 4";
val _ = List.app (fn (label, order) =>
  let
    val c0 = with_limit 4 (bfix |> in_proof "assumes big: \"R0 (p::nat \<Rightarrow> nat)\" and small: \"B (p::nat \<Rightarrow> nat)\"");
    val big = get c0 "big"; val small = get c0 "small";
    val batch = if order then [big, small] else [small, big];
  in
    c0 |> did ("B7 " ^ label ^ ": big handed over alone") (hand Walk.Automatic [big])
    |> did ("B7 " ^ label ^ ": the batch") (Context.proof_map (Walk.together (fold (Tpl.hand Walk.Automatic NONE) batch)))
    |> (fn c => (creads c ["small.law_a_1", "small.law_a_2", "big.law_a_1"];
         canon ("B7 " ^ label ^ " widths: " ^ widths_of c [big, small]); c))
    |> did ("B7 " ^ label ^ ": small handed over alone after it") (hand Walk.Automatic [small])
    |> (fn c => (creads c ["small.law_a_1", "small.law_a_2"]; c))
    |> dump ("B7 " ^ label)
  end)
  [("big first in the batch", true), ("small first in the batch", false)];

val _ = writeln "\nB7b the same two facts, handed over together the first time; then small alone";
val _ = List.app (fn (label, order) =>
  let
    val c0 = with_limit 4 (bfix |> in_proof "assumes big: \"R0 (p::nat \<Rightarrow> nat)\" and small: \"B (p::nat \<Rightarrow> nat)\"");
    val big = get c0 "big"; val small = get c0 "small";
    val batch = if order then [big, small] else [small, big];
  in
    c0 |> did ("B7b " ^ label ^ ": the batch") (Context.proof_map (Walk.together (fold (Tpl.hand Walk.Automatic NONE) batch)))
    |> (fn c => (creads c ["small.law_a_1", "big.law_a_1"]; canon ("B7b " ^ label ^ " widths: " ^ widths_of c [big, small]); c))
    |> did ("B7b " ^ label ^ ": small handed over alone after it") (hand Walk.Automatic [small])
    |> (fn c => (creads c ["small.law_a_1", "small.law_a_2"]; c))
    |> dump ("B7b " ^ label)
  end)
  [("big first in the batch", true), ("small first in the batch", false)];

(** Z4: a step of another package that left work for the count, and a rule declared later.
    Cpt4 is Cpt2 with one change: where it holds work that it refused at a limit and does not
    go on under the limit of now, it says Walk.left again **)

structure Cpt4 =
struct
fun node again fact : Walk.node =
  {kind = "concept4", fact = fact, form = NONE, data = NONE,
   one = fn _ => fn _ => fn _ => NONE,
   taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn w => fn context =>
     let
       val _ = Cpt2.calls := ! Cpt2.calls + 1;
       val key = Thm.prop_of th;
       val rules = filter (fn r => can (fn () => th RS r) ()) (Cpt2.Rules.get context);
       val start =
         (case Termtab.lookup (Cpt2.Taken.get context) key of
           NONE => SOME 0
         | SOME {applied, capped = SOME l} => if Walk.limit w > l then SOME applied else NONE
         | SOME {capped = NONE, ...} => NONE);
       val holds =
         (case Termtab.lookup (Cpt2.Taken.get context) key of SOME {capped = SOME _, ...} => true | _ => false);
     in
       (case start of
         NONE => (Cpt2.nothing := ! Cpt2.nothing + 1; if again andalso holds then Walk.left w else (); context)
       | SOME n =>
           let
             fun go i [] context = (i, false, context)
               | go i (r :: rs) context =
                   if Walk.count w + 1 > Walk.limit w then (Walk.left w; (i, true, context))
                   else
                     (Walk.add w 1; Cpt2.entries := ! Cpt2.entries + 1;
                      go (i + 1) rs (Tpl.hand_on {fact = th, name = NONE} [th RS r] context));
             val (i, capped, context') = go n (drop n rules) context;
           in
             Cpt2.Taken.map (Termtab.update (key,
               {applied = i, capped = if capped then SOME (Walk.limit w) else NONE})) context'
           end)
     end}};
end;
val zfix =
  base
  |> axioms ["r_a: \"R0 f \<Longrightarrow> A f\"", "r_b: \"R0 f \<Longrightarrow> B f\"", "r_c: \"R0 f \<Longrightarrow> C f\"", "r_d: \"R0 f \<Longrightarrow> D f\""]
  |> axioms [law_as "" "A" "a" 9, law_as "" "D" "d" 9];
val _ = writeln "\nZ4  h: R0 p; the other package's rules give A p, B p, C p, D p; no template rule yet; at the limit 3 its step refuses D p; h again; then a law of A is declared and h handed over at 3; then the limit 100";
val _ = List.app (fn (label, again) =>
  let
    val ctxt = with_limit 3 (zfix |> rules2 ["r_a", "r_b", "r_c", "r_d"] |> in_proof "assumes h: \"R0 (p::nat \<Rightarrow> nat)\"");
    val h = get ctxt "h";
    fun ex c = Context.proof_map (Walk.hand_over (Cpt4.node again h)) c;
  in
    ctxt |> did ("Z4 " ^ label ^ ": limit 3, h handed over") ex
    |> did ("Z4 " ^ label ^ ": limit 3, h again") ex
    |> (fn c => declare ["simp"] (get c "law_a_9") c)
    |> did ("Z4 " ^ label ^ ": a law of A declared, limit 3, h again") ex
    |> did ("Z4 " ^ label ^ ": limit 3, h once more") ex
    |> (fn c => declare ["simp"] (get c "law_d_9") c)
    |> with_limit 100
    |> did ("Z4 " ^ label ^ ": a law of D declared, limit 100, h again") ex
    |> did ("Z4 " ^ label ^ ": limit 100, h once more") ex
    |> dump ("Z4 " ^ label)
  end)
  [("the step is silent about work it holds", false), ("the step says left again for work it holds", true)];

val _ = writeln ("\nload " ^ load ());
