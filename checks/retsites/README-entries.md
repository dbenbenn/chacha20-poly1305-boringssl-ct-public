Entries in the return-site table (2026-12-11; Calls read-back noted `CtCallOut` is vacuous for an entry
missing from `returnSiteTable`). Every address given to `CtCall`/`CtCallOut` in lib/ (32 named entries
plus the leaf and pthread entries) is a key of the table, each with a non-empty list. Not keys, by design:
startAddr (CtRun from process start, Sys), mainAddr (MainStop/MainEntry), tlInitAddr, tlDestructorAddr and
nodtorAddr (callback arguments in the pthread contracts, never entries of a call contract).
