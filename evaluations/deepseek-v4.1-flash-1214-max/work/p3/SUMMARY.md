# P3 SUMMARY (guided walk with erasable direction markers)

## Answer status at wrap-up

* **Best verified upper bound: 36 charged steps.**
* **Proven lower bound: ≥ 27 charged steps** (corrected SAT, no earliest-injection
  restriction, H = 12…26 UNSAT).
* H = 27…35 were **not decided** when we stopped; no SAT model with < 36 steps was
  found by any run.  H = 35 UNSAT runs did not finish in the available time.
* Hence the exact minimum is in **[27, 36]**; 36 is the best known solution.

## Verified 36-step solution

Charged actions (E free):
```
E U R E U R R R U R R R R D D D L L L L U U L R U W D L R D R D R R R D D W
```
Compact: `EUREUERRRURRRRDDDLLLLUULRUWDLRDRDRRRDDW`

Injections: p1 before step 1, p2 after step 2, p3 after step 3 (both feasible
earliest boundaries).
Targets: `(9,1)` at step 12, `(9,4)` at step 31, `(9,6)` at step 36.  All three
particles are removed.

Replay:
```
cd work/p3
python verify_solution.py
```
`verify_solution.py` uses `sim.py`, an exact implementation of all rules
(sequential particle reads in injection order, erasure of markers read on B,
target hits in the particle phase, E not advancing particles, guide write after
the particle phase, W counted).

The mechanism that breaks the earlier 41-step lower-bound attempt is a one-step
hand-off.  After arming the B gates for particle 2 the guide waits once at
`(5,1)`; in the next step particle 2 reads the old forward marker `(5,1)=R` and
moves on, and only afterwards does the guide leave and overwrite it.  Particle 2
then follows the pre-written row-1 route through the already-hit `(9,1)` down
column 9 to `(9,4)`, while the guide is free to arm the gates for particle 3.

## Corrected SAT encoding

`p3_sat.py` is the corrected encoding.  Two bugs found during development were
fixed:

1. Injection counter C was not bidirectional.  Now
   `C[t+1][k] ↔ (C[t][k] ∧ ¬inj) ∨ (C[t][k-1] ∧ inj)` (implemented by forward and
   converse clauses).
2. The sign of `inj` in the particle-slot constraints was reversed.  Now for
   `k == i`: `¬C[t][i] ∨ inj ∨ P[t+1][i][N]` and
   `¬C[t][i] ∨ ¬inj ∨ P[t+1][i][s]`.

Self-checks: fixing the actions and injection times of the 36-step solution (and
of the earlier 41-step solution) yields SAT in < 1 s.  The corrected H=36 SAT
runs also produced valid models (see `out_exactearly_h38.txt`,
`out_exactearly_h40.txt`, `out_h41_exactearly.txt` for other verified upper
bounds before 36 was found).

## Lower-bound runs (strict, no early restriction)

Using `python p3_sat.py H --solver cadical195 --stream`, corrected encoding,
goal "all three targets hit by step H", arbitrary injection times:

| H | result | time |
|---|--------|------|
| 12 | UNSAT | 0.54 s |
| 13 | UNSAT | 1.34 s |
| 14 | UNSAT | 1.50 s |
| 15 | UNSAT | 1.52 s |
| 16 | UNSAT | 1.72 s |
| 17 | UNSAT | 3.79 s |
| 18 | UNSAT | 5.25 s |
| 19 | UNSAT | 6.59 s |
| 20 | UNSAT | 9.88 s |
| 21 | UNSAT | 16.96 s |
| 22 | UNSAT | 23.73 s |
| 23 | UNSAT | 42.80 s |
| 24 | UNSAT | 94.62 s |
| 25 | UNSAT | 348.70 s |
| 26 | UNSAT | 554.71 s |

Thus T ≥ 27.  Logs: `out_h25.txt`, `out_h26.txt`; earlier H logs `out24.txt` …
(older logs with H names are from corrected or pre-correction runs—use the ones
matching the table above; the code at `p3_sat.py` is the authoritative corrected
version).  H = 27…35 exact/early SAT searches were still running or unfinished at
wrap-up; they did not produce a < 36 model.  H = 35 UNSAT was not proved.

## What is *not* proved / do not cite

* **Earliest-injection WLOG is not proved.**  Injecting earlier can change which
  particle consumes a shared B marker first; no monotonicity/exchange proof was
  found.  It is safe only as a heuristic for finding upper-bound models.
* **`lower_bound.py` (41-step "lower bound") is invalid.**  The 36-step solution
  is a counterexample to its sequential-escort assumption.  It is retained only as
  a record of the failed reduction and must not be cited as a lower-bound proof.
* No < 36 model was found; the exact minimum remains open in [27, 36] at wrap-up.

## Files

* `solution.txt` — best (36-step) string, injection times, guide trajectory.
* `verify_solution.py` / `sim.py` — replay and exact simulator.
* `p3_sat.py` — corrected SAT encoder and solver driver.
* `out_*.txt`, `sol_*.json` — run logs and SAT models.
* `lower_bound.py` — invalidated lower-bound attempt (see its banner).
* `README.md` — fuller notes.
