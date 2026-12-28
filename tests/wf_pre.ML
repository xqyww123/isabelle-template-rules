(*  Title:      tests/wf_pre.ML

What the bodies wf1 to wf4 share: a way of fitting that stands for that of concept, and a chain of three predicates with
views between them that stands for a concept with its ancestors: grp G ==> mon (gm G), mon M ==> sg (ms M).
In the texts a backquote stands for a quote.
*)

val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");

(*the way: for a part the rules declared by the attribute "entails" whose first premise has the predicate of the part, in the order of
  their declaration; asked: at which parts it was asked, latest first*)
structure Way =
struct

structure Rules = Generic_Data
(
  type T = thm list;
  val empty = [];
  fun merge (rules1, rules2) = rules1 @ subtract Thm.eq_thm_prop rules1 rules2;
);
val asked = Unsynchronized.ref ([]: string list);
fun predicate t =
  (case try (head_of o HOLogic.dest_Trueprop) t of SOME (Const (c, _)) => SOME c | _ => NONE);
fun way ctxt part =
 (Unsynchronized.change asked (cons (show ctxt part));
  (case predicate (Thm.concl_of part) of
    NONE => []
  | c => filter (fn rule => predicate (Thm.major_prem_of rule) = c) (Rules.get (Context.Proof ctxt))));
val entails = Thm.declaration_attribute (fn th => Rules.map (fn rules => rules @ [Thm.trim_context th]));
val _ =
  Theory.setup
   (Attrib.setup \<^binding>\<open>entails\<close> (Scan.succeed entails) "" #>
    Context.theory_map (Concept.add_fitting 0 way));

end;
(*the parts at which the way was asked since the last call, in their order*)
fun asks name parts st =
  let val got = rev (! Way.asked); val _ = Way.asked := [] in
    writeln ("      the way asked at " ^ (if null got then "nothing" else commas got) ^
      (if got = parts then "" else "      <<< expected: " ^ commas parts));
    verdict (name ^ ": where the way was asked") (got = parts); st
  end;
fun silent st = (Way.asked := []; Said.log := []; Tpl.reset (); st);
(*what names read, with the indexes of the schematic variables set to zero*)
fun expect0 name rows st =
  let
    val ctxt = Toplevel.context_of st;
    fun reads0 n = (case try (Proof_Context.get_thm ctxt) n of SOME th => show ctxt (Drule.zero_var_indexes th) | NONE => undef);
    val _ = rows |> List.app (fn (n, e) => writeln ("      " ^ n ^ " reads " ^ reads0 n ^ (if reads0 n = e then "" else "      <<< expected: " ^ e)));
  in verdict name (forall (fn (n, e) => reads0 n = e) rows); st end;
(*the warnings of loops, which Said.log leaves out, in one line each*)
fun loops name texts st =
  let
    val ws = rev (! Walk_Log.warnings) |> filter (String.isPrefix "The template application to the following fact ");
    val texts' = map (oneline o bq) texts;
  in
    writeln ("      said: " ^ (if null ws then "nothing" else space_implode "\n            " ws) ^
      (if ws = texts' then "" else "\n      <<< expected: " ^ (if null texts' then "nothing" else space_implode "\n            " texts')));
    verdict (name ^ ": the loops") (ws = texts'); st
  end;

val base = begin "Base" [Theory.end_theory (Context.the_global_context ())] |> x "declare [[quick_and_dirty = true]]"
  |> x "typedecl G" |> x "typedecl M" |> x "typedecl S"
  |> x "consts grp :: `G => bool` mon :: `M => bool` sg :: `S => bool` gm :: `G => M` ms :: `M => S` G0 :: G G1 :: G Gf :: `nat => G` F :: `nat => G` I0 :: `nat set` DS :: `nat set => (nat => M) => M`"
  |> x "consts WG :: `G => bool` WM :: `M => bool` WM2 :: `M => bool` WS :: `S => bool` WI :: `nat set => (nat => G) => bool` WP :: `M => M => bool` W0 :: bool U :: `nat => bool` pk :: `G => nat => bool`"
  |> x "consts un :: `M => G` ring :: `M => bool` rg :: `M => M` rm :: `M => M`"
  (*the rules of the way*)
  |> axioms ["grp_mon: `grp G ==> mon (gm G)`", "grp_sg: `grp G ==> sg (ms (gm G))`", "mon_sg: `mon M ==> sg (ms M)`", "ring_mon: `ring M ==> mon (rm M)`"]
  (*template rules*)
  |> axioms ["wg: `grp G ==> WG G`", "wm: `mon M ==> WM M`", "wm2: `mon M ==> WM2 M`", "ws: `sg T ==> WS T`", "wgm: `mon (gm G) ==> WG G`",
      "ds: `(!!i. i : I ==> mon (Mf i)) ==> mon (DS I Mf)`", "wi: `(!!i. i : I ==> grp (H i)) ==> WI I H`", "at0: `mon (gm (F 0)) ==> W0`",
      "wp: `mon M ==> WP M M`", "units: `mon M ==> grp (un M)`", "mr: `mon M ==> ring (rg M)`", "wu: `U n ==> U (n + 1)`"]
  (*dest rules*)
  |> axioms ["pk1: `pk G n ==> grp G`", "pk2: `pk G n ==> U n`"]
  (*facts*)
  |> axioms ["hG: `grp G0`", "hG1: `grp G1`", "hM: `mon (gm G0)`", "fam: `i : I0 ==> grp (Gf i)`", "ball: `ALL i:I0. grp (Gf i)`", "gen: `grp (F n)`", "all: `grp G`",
      "both: `grp G0 & U 3`", "pack: `pk G0 3`"]
  |> clean "the constants" |> finish;
fun declared _ [] = I
  | declared att names = x ("declare " ^ space_implode " " (map (suffix (" [" ^ att ^ "]")) names));
val entails = declared "entails";
val templates = declared "template";
(*the entailments of the chain: from each predicate to all behind it*)
val ancestors = ["grp_mon", "grp_sg", "mon_sg"];
fun T ents rules = begin "T" [base] |> entails ents |> templates rules |> silent;
fun proof st = x "lemma True proof -" st;
fun hand a = x ("note " ^ a ^ " [apply_templates]");
fun auto a = x ("note " ^ a ^ " [apply_templates?]");
(*k gives `L 7` and the entry in one level; the list of the instance of lr at `L 7` declares a rule at mon*)
fun level rules entry = T ancestors rules |> x "consts K :: `nat => bool` L :: `nat => bool`"
  |> axioms ["k: `K 7`", "k1: `K n ==> L n`", "k2: `K n ==> " ^ entry ^ "`", "lr: `L n ==> mon M ==> WM M`"] |> x "declare k1 [template_chain one] k2 [template_chain two] lr [template [template]]" |> silent |> proof |> hand "k";
val none = "No template rule applies to the template argument\n  ";
val none_any = "No template rule applies to any part of the template argument\n  ";
