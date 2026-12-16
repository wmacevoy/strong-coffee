#!/bin/sh
# Play: run the claims small against the design and each red case. Needs a strong-domains checkout
# (main ad6e198 was used) at SD; its prover/model/runs.h is patched here as runs.h.diff says (steps
# from PLAY_STEPS, and pub( 1 ) handed as well as pub( 0 )). About a minute; 6 steps is ~11 s a run.
set -e
cd "$(dirname "$0")"
: "${SD:?SD=path to a strong-domains checkout}" "${CXX:=c++}" "${STEPS:=6}"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
mkdir -p "$D/model" && cp -R "$SD/prover/model/." "$D/model/" && cp -R "$SD/prover/trusted" "$D/"
patch -s "$D/model/runs.h" runs.h.diff
for r in design nosalt norestart logger torn forget; do
    mkdir -p "$D/$r"; cp -R Logger.hpp Mirror.hpp Logger_Mirror.claims.cpp strong "$D/$r/"
    [ "$r" = design ] || cp red/$r/*.hpp "$D/$r/"
    "$CXX" -std=c++20 -O2 -DPROOC_RUN -DPLAY_STEPS="$STEPS" -I"$D/model" "$D/$r/Logger_Mirror.claims.cpp" -o "$D/$r/run"
    if "$D/$r/run" > "$D/$r/ran" 2>&1; then echo "$r: holds: $(tail -n 1 "$D/$r/ran")"; else echo "$r: FALSE: $(head -n 1 "$D/$r/ran")"; fi
done
