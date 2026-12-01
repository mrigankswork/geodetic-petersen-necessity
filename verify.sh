#!/bin/bash
set -e
cd "$(dirname "$0")"
for f in check_facts check_count verify_certs recheck_main; do echo "== $f"; python3 -I checks/$f.py; done
if grep -nE "\bsorry\b|native_decide|^axiom|implemented_by|\bunsafe\b" lean/*.lean moore-diameter-two/lean/*.lean; then echo "forbidden word"; exit 1; fi
(cd moore-diameter-two/checks && python3 -I lemma_check.py && python3 lemma_check2.py)
echo "== Lean"; lake exe cache get; LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1} lake build
