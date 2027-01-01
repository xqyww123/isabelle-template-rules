(* lf2_patched: the context indexes an instance by its proposition, and the function on indexed facts, which runs there, passes over the instances that a walk
   binds: concept's function does not see them, no template is applied to them a second time, and nothing is said.  An instance that the user cites
   concept's function sees as any fact. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val calls = Unsynchronized.ref ([]: string list);
fun note_call ths ctxt = (Unsynchronized.change calls (cons (commas (map (show ctxt) ths))); ctxt);
fun called name expected st =
  let val got = rev (! calls); val _ = calls := [] in
    writeln ("      concept's function at " ^ (if null got then "nothing" else space_implode " | " got) ^ (if got = expected then "" else "      <<< expected: " ^ space_implode " | " expected));
    verdict name (got = expected); st
  end;
fun walks name n st = let val m = ! Walk_Log.walks in writeln ("      " ^ nat m ^ " walks"); verdict (name ^ ": " ^ nat n ^ " walks") (m = n); st end;
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool` Q :: `nat => bool` R :: `nat => bool` U :: `nat => bool` V :: `nat => bool` c :: nat"
  (*pq and qr: a chain; up: a loop, stopped after one round; dn: one that runs to the limit*)
  |> axioms ["pq: `P x ==> Q x`", "qr: `Q x ==> R x`", "up: `U x ==> U (Suc x)`", "dn: `V x ==> x ~= 0 ==> V (Suc x)`", "k: `P c`", "u: `U c`", "v: `V c`"]
  |> x "declare pq [template_chain] qr [template] up [template_chain] dn [template_chain]" |> clean "the rules"
  |> (fn st => state_of (Context.theory_map (Concept.add_indexed_facts 0 note_call) (Toplevel.theory_of st))) |> finish;
fun T () = begin "T" [st0] |> x "declare [[auto_apply_templates]]" |> silent;
fun proof st = x "lemma True proof -" st |> (fn st => (calls := []; silent st));
val _ = writeln "\nA   a chain rule, the flag on";
val _ = T () |> proof |> x "note h = k" |> walks "A" 1 |> called "A the calls" ["P c"] |> gives "A" 2 [] |> expect "A" [("h.pq", "Q c"), ("h.qr", "R c")] |> ok "A found" "have `R c` by fact" |> clean "A";
val _ = T () |> proof |> x "note k [apply_templates]" |> walks "A by hand" 1 |> called "A by hand, the calls" ["P c"] |> gives "A by hand" 2 [] |> ok "A by hand, found" "have `R c` by fact" |> clean "A by hand";
val _ = writeln "\nB   a loop, the flag on: its warning once, and one round";
val _ = T () |> proof |> x "note h = u" |> walks "B" 1 |> called "B the calls" ["U c"] |> said "B" ["stopped a loop of rules after one round"] |> made "B" 1 |> ok "B found" "have `U (Suc c)` by fact" |> clean "B";
val _ = writeln "\nC   by hand up to the limit: its warning once, and no instance more";
val _ = T () |> x "declare [[forward_app_limit = 3]]" |> proof |> x "note v [apply_templates]" |> walks "C" 1 |> called "C the calls" ["V c"] |> said "C" ["because it exceeds the limit 3"] |> made "C" 3 |> ok "C found" "have `[| c ~= 0; Suc c ~= 0 |] ==> V (Suc (Suc c))` by fact" |> clean "C";

val _ = writeln "\nD   an assumption of a goal and the header of a context";
val _ = T () |> (fn st => (calls := []; st)) |> x "lemma assumes h: `P n` shows `R n`" |> walks "D a goal" 1 |> called "D a goal, the calls" ["P n"] |> gives "D a goal" 2 [] |> ok "D a goal, found" "by fact" |> clean "D a goal";
val _ = T () |> (fn st => (calls := []; st)) |> x "context fixes n :: nat assumes h: `P n` begin" |> walks "D a header" 1 |> called "D a header, the calls" ["P n"] |> gives "D a header" 2 [] |> ok "D found" "lemma `R n` by fact" |> x "end" |> clean "D";

val _ = writeln "\nE   an instance that the user cites: concept's function sees it, no template is applied to it";
val _ = T () |> proof |> x "note h = k" |> silent |> (fn st => (calls := []; st)) |> x "note h.pq" |> called "E a note" ["Q c"] |> x "from h.pq have `Q c` ." |> called "E a fact chained" ["Q c", "Q c"] |> walks "E" 0 |> gives "E" 0 [] |> clean "E";
val _ = summary ();
