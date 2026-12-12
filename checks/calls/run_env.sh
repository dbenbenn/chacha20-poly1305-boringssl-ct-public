#!/bin/sh
# Session 13: execute EnvOk/EnvKept (and StaysNested) on the 400-script HWCAP 3 battery, all call specs.
cd "$(dirname "$0")"
SEC=":"
RUNS=driver/runs-strip-h3
LOG=../../driver/battery-strip-h3.log
$SEC --title "CT ChaCha20-Poly1305: shared-environment battery (session 14: + vmlock)" --state running \
  --owner "Claude session (CT env refactor)" --phase "leaf_api_sys=0/400:running" --phase "alloc_err_ctx=0/400:waiting" \
  --note "callprobe ENVFAIL: tp, image perms, FrozenStatic bytes + vmlock zero at entry, kept per call"
SPECS="spec_leaf.txt spec_api.txt spec_sys.txt" python3 check_env.py $LOG $RUNS 400 3 12 > env-h3.log 2>&1
A=$(grep -E '^scripts' env-h3.log)
$SEC --phase "leaf_api_sys=400/400:done:$A" --phase "alloc_err_ctx=0/400:running"
SPECS="spec_below_extra.txt" python3 check_env.py $LOG $RUNS 400 3 12 > env-extra-h3.log 2>&1
B=$(grep -E '^scripts' env-extra-h3.log)
$SEC --phase "alloc_err_ctx=400/400:done:$B" --state done --note "a: $A; b: $B"
