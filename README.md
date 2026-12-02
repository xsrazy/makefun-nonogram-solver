# makefun-nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/xsrazy/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/xsrazy/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic nonogram solver in one dependency-free TypeScript program, entered in make.fun's "Build the best nonogram solver" bounty. It answers every instance in the input folder with a completed grid.

## How it solves

1. **Exact line solving.** For each row and column, a forward/backward dynamic program over the clue's block placements computes which cells every valid placement agrees on; a worklist propagates those forced cells to a fixed point.
2. **Full probing.** Each undecided cell is tried both ways with full propagation: a contradiction fixes the cell the other way (the whole surviving propagation is adopted), and cells both trials agree on are fixed too.
3. **Closest-placement local search.** On a complete grid, a min-cost dynamic program finds each line's closest valid placement; alternating row and column sweeps drive the total mismatch to zero, with a fixed-seed perturbation when the sweeps stall.
4. **Guided search.** A depth-first search with propagation (and probing near the leaves) finishes anything left, trying the local search's best values first.

Every stage is budgeted in counted work, never by the clock, and the program reads no clock, no randomness and no environment beyond the input/output folders, so two runs on the same input write byte-identical output.

## Run it

```sh
node main.ts
```

Reads `$MAKEFUN_INPUT_DIR` (default `/input`), one folder per instance (`i001/`, `i002/`, ...) each holding a `puzzle.txt`, and writes `$MAKEFUN_OUTPUT_DIR/<instance>/solution.txt` (default `/output`). Needs Node 22 or newer (the program is plain erasable TypeScript). No dependencies.

On the kit's practice set it solves 6 of 10 instances for 600,000 of 1,000,000 points, three times the house line-guess baseline's 200,000, in about 25 seconds of the 60-second wall.

---

<sub>Entered on [make.fun](https://make.fun/?ref=vt8phga2&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
