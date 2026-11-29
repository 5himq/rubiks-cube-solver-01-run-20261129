# rubiks-cube-solver-01-run-20261129

A two-phase (Kociemba-style) Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver" bounty. `main.ts` reads one 54-facelet string per instance from `$MAKEFUN_INPUT_DIR/<id>/cube.txt` and writes a solution in Singmaster notation to `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt`. Pure Node.js built-ins, no dependencies.

How it works:

- Full cubie model with coordinate-level move tables (twist, flip, slice, URF-to-DF, FR-to-BR, UR-to-UL, UB-to-DF) and generated pruning tables for both phases.
- Instead of stopping at the first solution like the house baseline, the search is organised around a target length: phase-1 sequences are enumerated by increasing length and each subgroup (G1) state is completed by a phase-2 search in the moves that remain.
- Every cube is attacked from six viewpoints — the cube itself, its two diagonal reorientations, and the inverse of each — and any shorter solution found restarts the search one move lower, so the solver keeps improving until its deterministic node budget runs out.
- All budgets are counted in search nodes, never in wall-clock time, so runs are byte-for-byte deterministic.

Measured on the kit's practice set (official scorer): 715,552 points against the house two-phase baseline's 564,967 (+26.7%), solving all ten cubes in 12–20 moves in about 22 seconds for the whole set.

## Run it

```sh
MAKEFUN_INPUT_DIR=input MAKEFUN_OUTPUT_DIR=output node main.ts
```
