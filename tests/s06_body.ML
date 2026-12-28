(* s06: rules with `!` that make a cycle: which instances there are depends on the order of the rules, and at a merge on that of the imports *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
fun bang n = dec n "template_chain!";
val e0 = begin "E0" [probe]
  |> x "consts F :: `nat => bool` A :: `nat => bool` B :: `nat => bool` X :: `nat => bool` W :: `nat => bool` s :: `nat => nat` c :: nat"
  |> x "axiomatization where f0: `F c` and fa: `F x ==> A x` and fb: `F x ==> B x` and ax: `A x ==> X x` and bx: `B x ==> X x` and xa: `X x ==> A (s x)` and xw [template]: `X x ==> W x`" |> finish;
val rs = map bang ["fa", "fb", "ax", "bx", "xa"];
(*of the 120 orders of the five rules 60 give 7 instances and 60 give 9, wherever the command stands*)
fun place p i = take i p @ ["template_instantiation f0"] @ drop i p;
val tab = map (fn p => map (fn i => length (given_of (fold quiet (place p i) (begin "E" [e0])))) (0 upto 5)) (perms rs);
val _ = AList.group (op =) (map (fn ns => (ns, ())) tab) |> List.app (fn (ns, l) => writeln ("      by the place of the command " ^ commas (map nat ns) ^ ": " ^ nat (length l) ^ " orders"));
val _ = verdict "E the place of the command does not matter in any of the 120 orders" (length tab = 120 andalso forall (fn ns => length (distinct (op =) ns) = 1) tab);
val _ = verdict "E 60 orders with 7, 60 with 9" (length (filter (fn ns => hd ns = 7) tab) = 60 andalso length (filter (fn ns => hd ns = 9) tab) = 60);

(*one more rule with `!` declared before the command costs an instance*)
val _ = writeln "\nS  ways of different length";
val q0 = begin "Q0" [probe]
  |> x "consts G :: `nat => bool` P :: `nat => bool` Q :: `nat => bool` X :: `nat => bool` W :: `nat => bool` s :: `nat => nat` t :: `nat => nat` c :: nat"
  |> x ("axiomatization where g0: `G c` and grow: `G x ==> G (s x)` and gp: `G c ==> P c` and pq: `P x ==> Q x` and qx: `Q x ==> X x` and sho: `G (s x) ==> X x` and xg: `X x ==> G (t x)` and gw: `G x ==> W x`") |> finish;
fun q1 () = begin "Q1" [q0] |> fold quiet (map bang ["grow", "gp", "pq", "qx", "xg"] @ [dec "gw" "template"]);
fun has t st = Bool.toString (member (op =) (given_of st) t);
fun ws st = commas (sort_distinct string_ord (filter (String.isPrefix "W") (given_of st)));
val it = "template_instantiation g0";
fun case_ name fs yes = q1 () |> fold quiet fs |> (fn st => (writeln ("      " ^ name ^ ": " ^ ws st); st)) |> equal ("S " ^ name ^ ": W (s (t c))") (has "W (s (t c))") yes;
val _ = case_ "sho before the command" [bang "sho", it] "false";
val _ = case_ "sho after the command" [it, bang "sho"] "true";
val _ = case_ "without sho" [it] "true";

(*at a merge the import order and the place of the command decide: W c alone, or W (s c) too*)
val _ = writeln "\nM  a merge";
val t0 = begin "T0" [e0] |> fold quiet (drop 2 rs) |> finish;
val ta = begin "TA" [t0] |> quiet (bang "fa") |> finish; val tb = begin "TB" [t0] |> quiet (bang "fb") |> finish;
val tac = begin "TAC" [ta] |> cmd "f0" |> finish; val tbc = begin "TBC" [tb] |> cmd "f0" |> finish;
fun m n ps c = let val r = ws (begin "M" ps |> (if c then cmd "f0" else I)) in writeln ("      " ^ n ^ ": " ^ r); r end;
val r = [m "TA TB, the command in the merge" [ta, tb] true, m "TA TBC" [ta, tbc] false, m "TB TA, the command in the merge" [tb, ta] true, m "TB TAC" [tb, tac] false];
val _ = verdict "M each W c alone, or W (s c) too" (forall (fn s => s = "W c" orelse s = "W (s c), W c" orelse s = "W c, W (s c)") r);
val _ = verdict "M the import order decides" (nth r 0 <> nth r 2 orelse nth r 1 <> nth r 3);
val _ = verdict "M the place of the command decides" (nth r 0 <> nth r 1 orelse nth r 2 <> nth r 3);
val _ = summary ();
