#!/bin/sh
# Session 10: the v3 battery on the stripped executable (same seeds as v3); reports to the monitoring page.
cd "$(dirname "$0")"
SEC=":"
$SEC --title "CT ChaCha20-Poly1305: battery on the stripped ELF (session 10 repair)" --state running \
  --owner "Claude session (CT ChaCha repair rebuild)" \
  --phase "hwcap3=0/400" --phase "hwcap0=0/200" --note "semantics vs qemu vs ref_script, CT-equal pairs"
HWCAP=3 BATTERY_OUT=runs-strip-h3 python3 battery.py 400 12 1000 > battery-strip-h3.log 2>&1
A=$(tail -1 battery-strip-h3.log)
$SEC --phase "hwcap3=400/400:done:$A"
HWCAP=0 BATTERY_OUT=runs-strip-h0 python3 battery.py 200 12 2000 > battery-strip-h0.log 2>&1
B=$(tail -1 battery-strip-h0.log)
$SEC --phase "hwcap0=200/200:done:$B" --state done --note "h3: $A; h0: $B"
