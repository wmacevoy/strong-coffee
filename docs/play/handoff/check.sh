#!/bin/sh
# Play: run the claims small against the design and each red case. Needs a strong-domains checkout
# at SD (origin/main fa49fa2 was used); its prover/model/runs.h is patched as runs.h.diff says (steps
# from STEPS, and pub( 1 ) handed as well as pub( 0 )).
set -e
cd "$(dirname "$0")"
: "${SD:?SD=path to a strong-domains checkout}" "${CXX:=c++}" "${STEPS:=6}"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
mkdir -p "$D/model" && cp -R "$SD/prover/model/." "$D/model/" && cp -R "$SD/prover/trusted" "$D/"
patch -s "$D/model/runs.h" runs.h.diff
for r in ${CASES:-design origin-ram serve-till-ack remote-ram stale-read req-ram replies-ram}; do
    mkdir -p "$D/$r"; cp -R Origin.hpp Remote.hpp Origin_Remote.claims.cpp strong "$D/$r/"
    [ "$r" = design ] || cp red/$r/*.hpp "$D/$r/"
    "$CXX" -std=c++20 -O2 -DPROOC_RUN -DPLAY_STEPS="$STEPS" -I"$D/model" "$D/$r/Origin_Remote.claims.cpp" -o "$D/$r/run"
    if "$D/$r/run" > "$D/$r/ran" 2>&1; then echo "$r: holds: $(tail -n 1 "$D/$r/ran")"; else echo "$r: FALSE: $(head -n 3 "$D/$r/ran")"; fi
done
