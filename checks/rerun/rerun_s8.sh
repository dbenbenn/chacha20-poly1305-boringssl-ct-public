#!/usr/bin/env bash
# Session 8: rerun M16/M17 executions after session 7's Ctx/Driver bundle changes.
set -u
cd "$(dirname "$0")/../.."
S=~/.claude/skills/monitor/section.py
mon() { python3 $S set ct-chachapoly-rerun --title "CT ChaCha20-Poly1305: M16/M17 reruns" --state "$1" --note "$2" --owner "Claude session (CT ChaCha mission, session 8)" >/dev/null 2>&1 || true; }
mon running "check_drv battery"
python3 checks/driver/check_drv.py 8 > checks/rerun/drv.out 2>&1; echo "drv rc=$?" >> checks/rerun/summary.txt
mon running "check_drv stops"
python3 checks/driver/check_drv.py 8 stops > checks/rerun/drvstops.out 2>&1; echo "drvstops rc=$?" >> checks/rerun/summary.txt
mon running "check_heapfamily (Ctx battery)"
python3 checks/heap/check_heapfamily.py 8 > checks/rerun/heap.out 2>&1; echo "heap rc=$?" >> checks/rerun/summary.txt
mon done "$(tr "\n" " " < checks/rerun/summary.txt)"; python3 $S set ct-chachapoly-rerun --expires 21600 >/dev/null 2>&1 || true
