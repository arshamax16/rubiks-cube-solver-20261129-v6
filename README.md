# Rubik's Cube Solver v6 — NISS

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/arshamax16/rubiks-cube-solver-20261129-v6/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/arshamax16/rubiks-cube-solver-20261129-v6/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)

A Rubik's Cube solver for the [make.fun bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129): one program answers 10 scrambled cubes in one run, as short as it can in the half-turn metric.

## Approach

Kociemba two-phase search (IDA* over twist/flip/slice, then corner perm / U-D edge perm / slice perm, pruned by runtime-built BFS tables), searched in three orientations (U/D, R/L, F/B axes) plus the inverse cube — and, new in v6, **full NISS (Normal-Inverse Scramble Switching)**: for cubes still at 20 moves, the top 2 backward prefixes Q (ranked by |Q| + h1 of the modified cube C_Q = S · Q⁻¹) are portfolio-searched on the modified cube; a solution of length L on C_Q gives [solution, Q⁻¹] of length L + |Q| on the original.

## Practice results

| Cube | Moves | Points |
|------|-------|--------|
| i001 | 16 | 812,500 |
| i002 | 17 | 822,837 |
| i003 | 18 | 683,951 |
| i004 | 19 | 634,349 |
| i005 | 17 | 908,651 |
| i006 | 19 | 634,349 |
| i007 | 20 | 592,000 |
| i008 | 19 | 698,615 |
| i009 | 20 | 712,000 |
| i010 | 17 | 822,837 |

**Total: 732,209** (v5: 727,974; v4: 689,700). NISS gains exactly one move on one cube (i004: 20 → 19 via Q=[U], rotated frame) — the honest measurement is that NISS barely pays on this engine; see `../work/BUILD-REPORT-V6.md` for the full evidence.

Held-out (24 fresh scrambles, seed 20261201): all valid, mean 17.00 moves, median 17.5, min 13, max 20.

## Run

`main.ts` is a single Node 22 file, stdlib only. It reads `/input/<id>/cube.txt` (or `$MAKEFUN_INPUT_DIR`) and writes `/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`). All search is budgeted by node count only — never the wall clock — so two runs are byte-identical. No network, no randomness.

## License

MIT
