#!/bin/bash
# usage: run.sh <name>
#   evaluates <name>_body.ML in a new theory on Template_Rules, in the console of an Isabelle2026 tree
#   (logic HOL).  The package is loaded from its files, with no build; the output is in out/<name>.out.
#   The name of a body says on which tree it runs: <n>_patched on the tree with the Pure patch of the
#   feature and the dynamic dispatcher, without which the bodies cannot give concept's record (common.ML);
#   <n>_stock on an unpatched one; any other name on both, here on ISABELLE_TREE (unpatched).
#   The run is capped at MEMORY_MAX (10G) and TIMEOUT (600 s).
cd "$(dirname "$0")" || exit 1
TESTS=$PWD
CONTRIB=$(cd ../.. && pwd)
STOCK=$CONTRIB/isabelle-base-features/worktrees/Isabelle2026-try0_interrupt_fix-stock
case "$1" in
  *_patched) IH=$CONTRIB/template_rules/worktrees/Isabelle2026-template_rules ;;
  *_stock) IH=$STOCK ;;
  *) IH=${ISABELLE_TREE:-$STOCK} ;;
esac
mkdir -p out
cat > "out/$1.run.ML" <<EOT
Context.setmp_generic_context (SOME (Context.Theory (Build.get_theory "Main")))
  (fn () =>
    ML_Context.eval_source ML_Compiler.flags (Input.string
      ("ML_Context.eval_file ML_Compiler.flags (Path.explode \"\$TEMPLATE_RULES_TESTS/load.ML\");" ^
       "run_body \"$1\";"))) ()
  handle exn => writeln ("EXCEPTION: " ^ Runtime.exn_message exn);
EOT
echo "TREE $IH" > "out/$1.out"
systemd-run --user --scope -q -p MemoryMax="${MEMORY_MAX:-10G}" -p MemorySwapMax=0 \
  env -i HOME="$HOME" USER="$USER" PATH=/usr/local/bin:/usr/bin:/bin LANG=C.UTF-8 \
  TEMPLATE_RULES_TESTS="$TESTS" PERFORMANT_ISABELLE_ML="$CONTRIB/Performant_Isabelle_ML" \
  nice -n 19 choom -n 1000 -- timeout "${TIMEOUT:-600}" "$IH/bin/isabelle" console -n -l HOL \
  < "out/$1.run.ML" >> "out/$1.out" 2>&1
