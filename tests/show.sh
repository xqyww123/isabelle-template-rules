#!/bin/bash
# usage: show.sh <name>
#   the output of a body, without the echo of the files that were loaded and the noise of the console
cd "$(dirname "$0")" || exit 1
awk '/^BODY/{b=1} /^EXCEPTION|^ML error/{b=1} b' "out/$1.out" | grep -v '^### \|^Poly/ML\|^  Context.setmp\|^  handle exn\|^Found near'
