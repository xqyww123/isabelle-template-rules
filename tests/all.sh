#!/bin/bash
# usage: all.sh [<name>...]
#   runs the bodies, all of them by default, JOBS (4) at once, each in a console of its own;
#   then one line for each, in the order of the names, and the totals
cd "$(dirname "$0")" || exit 1
mkdir -p out
[ $# -eq 0 ] && set -- $(ls ./*_body.ML | sed 's|^\./||; s|_body\.ML$||')
printf '%s\n' "$@" | xargs -P "${JOBS:-4}" -n 1 ./run.sh
for b in "$@"; do
  s=$(grep -a '^SUMMARY' "out/$b.out")
  [ -z "$s" ] && s="NO SUMMARY $(grep -a -m2 '^EXCEPTION\|ML error' "out/$b.out")"
  echo "$b  $s"
done | tee out/all.txt
awk '/SUMMARY: /{n++; e+=$3; d+=$5} /NO SUMMARY/{f++}
  END{printf "TOTAL %d bodies, %d expectations, %d differ, %d without a summary\n", NR, e, d, f}' out/all.txt
