(*  Title:      tests/iv_pre.ML

What the bodies iv1 to iv10 share: attributes that take a term or a type as Isabelle's own parsers
give it (Args.term, Args.typ), so that the list of a rule carries it as a value.
  shows_arg t    a declaration that records t and the theorem
  shows_typ T    the same for a type
  shows_ty t     as shows_arg, the term with its type
  put_y t        a rule attribute: the variable ?y of the theorem gets t
*)

val shown = Unsynchronized.ref ([]: string list);
fun record context text th =
  let val ctxt = Config.put show_markup false (Context.proof_of context) in
    Unsynchronized.change shown
      (cons (text ctxt ^ " at " ^ Syntax.string_of_term ctxt (Thm.prop_of th)))
  end;
val _ = Theory.setup
  (Attrib.setup \<^binding>\<open>shows_arg\<close>
    (Args.term >> (fn t => Thm.declaration_attribute (fn th => fn context =>
      (record context (fn ctxt => Syntax.string_of_term ctxt t) th; context)))) "" #>
   Attrib.setup \<^binding>\<open>shows_typ\<close>
    (Args.typ >> (fn T => Thm.declaration_attribute (fn th => fn context =>
      (record context (fn ctxt => Syntax.string_of_typ ctxt T) th; context)))) "" #>
   Attrib.setup \<^binding>\<open>shows_ty\<close>
    (Args.term >> (fn t => Thm.declaration_attribute (fn th => fn context =>
      (record context (fn ctxt => Syntax.string_of_term ctxt t ^ " :: " ^
        Syntax.string_of_typ ctxt (fastype_of t)) th; context)))) "" #>
   Attrib.setup \<^binding>\<open>put_y\<close>
    (Args.term >> (fn t => Thm.rule_attribute [] (fn context => fn th =>
      let
        val thy = Context.theory_of context;
        val y = the (find_first (fn ((x, _), _) => x = "y") (Term.add_vars (Thm.prop_of th) []));
      in Thm.instantiate (TVars.empty, Vars.make1 (y, Thm.global_cterm_of thy t)) th end))) "");

val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");

(*what shows_arg and shows_typ have recorded since the last call*)
fun recorded () = (sort_distinct string_ord (! shown) before shown := []);
fun args st = (writeln ("      recorded: " ^ space_implode " | " (recorded ())); st);
fun args_are name expected st =
  let val got = space_implode " | " (recorded ()) in
    writeln ("      recorded: " ^ got ^ (if got = expected then "" else "      <<< expected: " ^ expected));
    verdict name (got = expected); st
  end;
fun forget st = (shown := []; st);

fun T () = begin "Hol" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` S :: `nat => nat => bool` c :: nat d :: nat f :: `nat => nat` g :: `nat => nat => nat`"
  |> x "consts R :: `'a => 'a => bool` H :: `(nat => nat) => bool` K :: `'a itself => bool` k :: `'a`"
  |> x "axiomatization where pc: `P c` and pd: `P d` and ps: `P x ==> S x y` and qs: `P x ==> Q v ==> S x v` and qx: `Q x` and pv: `P (Suc u)`"
  |> x "axiomatization where rr: `R a a ==> R a b` and r0: `R True True` and r1: `R (0::nat) 0` and hs: `H h ==> S (h 0) y` and hh: `H (%n. Suc (Suc n))`"
  |> x "axiomatization where pp: `P x ==> P x & True` and psuc: `P x ==> P (Suc x)` and qd: `Q d` and q7: `Q 7` and kk: `K TYPE('a) ==> R (k::'a) b` and kb: `K TYPE(bool)`"
  |> x "axiomatization where ts: `P x ==> S x v ==> Q v` and sd7: `S d 7` and qw: `Q w`"
  |> x "axiomatization where pa: `(!!n. P (h n)) ==> S (h (0::nat)) y` and psn: `P (Suc n)` and le: `(a::'a::order) <= a ==> R a b` and l0: `(0::nat) <= 0`"
  |> x "locale L = fixes z :: nat" |> x "locale M = fixes m :: `'a`" |> forget;
