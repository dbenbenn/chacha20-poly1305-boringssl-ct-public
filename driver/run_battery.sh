#!/bin/sh
# Full v3 battery: HWCAP 3 seeds 1000.., HWCAP 0 seeds 2000..; reports to the monitoring page.
cd "$(dirname "$0")"
SEC=":"
$SEC --title "CT ChaCha20-Poly1305: script v3 battery" --state running --owner "Claude session (CT ChaCha item list)" \
  --phase "hwcap3=0/400" --phase "hwcap0=0/200" --note "semantics vs qemu vs ref_script, CT-equal pairs"
HWCAP=3 BATTERY_OUT=runs-v3-h3 python3 battery.py 400 12 1000 > battery-v3-h3.log 2>&1
A=$(tail -1 battery-v3-h3.log)
$SEC --phase "hwcap3=400/400:done:$A"
HWCAP=0 BATTERY_OUT=runs-v3-h0 python3 battery.py 200 12 2000 > battery-v3-h0.log 2>&1
B=$(tail -1 battery-v3-h0.log)
$SEC --phase "hwcap0=200/200:done:$B" --state done --note "h3: $A; h0: $B"
