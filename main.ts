// Nonogram solver: exact line solving by dynamic programming, constraint
// propagation across rows and columns, and depth-first search on the most
// constrained cell when propagation stalls. Every puzzle the generator draws
// has at least one solution, and any grid that satisfies every clue scores,
// so the search stops at the first complete grid it finds.
//
// The run is deterministic: no clock, no randomness, and the search budget is
// counted in branch nodes, never in wall time, so two executions of the same
// set write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// One line, solved exactly.
//
// A line is a row or column of n cells with a clue: the lengths of its filled
// blocks, in order. A placement puts the blocks on the line with at least one
// empty cell between neighbours. Given the cells already decided, the solver
// computes which cells are filled in every placement that still fits, and
// which are empty in every one of them; those are forced.
//
// It works on "clean boundaries": a position i with k blocks fully placed in
// the cells before i, and cell i free to start block k. F[i][k] says the
// prefix can reach that boundary. Running the same pass on the reversed line
// gives the mirror table, from which B[i][k] (the suffix from i can place
// blocks k..m-1) is read off. A block start is then feasible when both sides
// agree, and a cell can stay empty when a boundary passes it as a gap.
// ---------------------------------------------------------------------------

const MAXN = 72; // a side is at most 70; slack for the boundary column
const MAXM = 40; // a line of 70 holds at most 35 blocks of length 1
const fwdA = new Uint8Array(MAXN * MAXM);
const fwdB = new Uint8Array(MAXN * MAXM);
const badFill = new Int32Array(MAXN);
const fillDiff = new Int32Array(MAXN + 1);
const lineCells = new Int8Array(MAXN);
const revCells = new Int8Array(MAXN);
const fillPossible = new Uint8Array(MAXN);
const emptyPossible = new Uint8Array(MAXN);

// Forward reachability for one line. cells: length n, values 0/1/2.
// clue: block lengths. Fills F (stride m+1) and returns F[n][m].
function forwardDP(cells: Int8Array, n: number, clue: number[], F: Uint8Array): number {
  const m = clue.length;
  const stride = m + 1;
  F.fill(0, 0, (n + 1) * stride);
  // badFill[i] = number of decided-empty cells among cells[0..i)
  badFill[0] = 0;
  for (let i = 0; i < n; i++) badFill[i + 1] = badFill[i] + (cells[i] === EMPTY ? 1 : 0);
  const fits = (a: number, len: number) => badFill[a + len] - badFill[a] === 0;
  F[0] = 1;
  for (let i = 0; i <= n; i++) {
    for (let k = 0; k <= m; k++) {
      if (!F[i * stride + k]) continue;
      if (i < n && cells[i] !== FILLED) F[(i + 1) * stride + k] = 1;
      if (k < m) {
        const end = i + clue[k];
        if (end <= n && fits(i, clue[k])) {
          if (end === n) F[n * stride + k + 1] = 1;
          else if (cells[end] !== FILLED) F[(end + 1) * stride + k + 1] = 1;
        }
      }
    }
  }
  return F[n * stride + m];
}

// Solve one line against its current cells. Returns -1 on contradiction,
// otherwise the number of newly forced cells; forced values are written back
// into `cells` (only cells that were UNKNOWN change).
function solveLine(cells: Int8Array, n: number, clue: number[]): number {
  const m = clue.length;
  const stride = m + 1;
  if (!forwardDP(cells, n, clue, fwdA)) return -1;
  // Backward table B[i][k] (in fwdB): the suffix starting at i can place
  // blocks k..m-1, with position i free to start block k. Built right to
  // left; its transitions only look at larger positions. (A mirror pass over
  // the reversed line would not do: the forward table's states also force
  // the prefix's last cell empty, which mirrored would wrongly force the
  // suffix's first cell empty and forbid it from starting a block.)
  const B = fwdB;
  B.fill(0, 0, (n + 1) * stride);
  B[n * stride + m] = 1;
  const fits = (a: number, len: number) => badFill[a + len] - badFill[a] === 0;
  for (let i = n - 1; i >= 0; i--) {
    for (let k = 0; k <= m; k++) {
      let ok = 0;
      if (cells[i] !== FILLED && B[(i + 1) * stride + k]) ok = 1;
      if (!ok && k < m) {
        const end = i + clue[k];
        if (end <= n && fits(i, clue[k])) {
          if (end === n) ok = B[n * stride + k + 1];
          else if (cells[end] !== FILLED && B[(end + 1) * stride + k + 1]) ok = 1;
        }
      }
      B[i * stride + k] = ok;
    }
  }
  if (!B[0]) return -1;
  // A block start at p for block k is feasible when the closed prefix
  // reaches p, the block's cells can all be filled, and the suffix after
  // the block (and its trailing gap) can place the rest.
  fillDiff.fill(0, 0, n + 1);
  for (let k = 0; k < m; k++) {
    const len = clue[k];
    for (let p = 0; p + len <= n; p++) {
      if (!fwdA[p * stride + k]) continue;
      let ok = fits(p, len);
      if (ok) {
        const end = p + len;
        if (end === n) ok = B[n * stride + k + 1] === 1;
        else ok = cells[end] !== FILLED && B[(end + 1) * stride + k + 1] === 1;
      }
      if (ok) {
        fillDiff[p] += 1;
        fillDiff[p + len] -= 1;
      }
    }
  }
  let cover = 0;
  for (let j = 0; j < n; j++) {
    cover += fillDiff[j];
    fillPossible[j] = cover > 0 ? 1 : 0;
    emptyPossible[j] = 0;
  }
  // Cell j can stay empty when some count k of placed blocks splits the
  // line there: the prefix [0..j) is decidable with k blocks (ending closed,
  // or with block k-1 ending exactly at j, leaving j as its trailing gap)
  // and the suffix from j+1 places the rest.
  for (let j = 0; j < n; j++) {
    if (cells[j] === FILLED) continue;
    for (let k = 0; k <= m; k++) {
      if (!B[(j + 1) * stride + k]) continue;
      let prefix = fwdA[j * stride + k] === 1;
      if (!prefix && k > 0) {
        const p = j - clue[k - 1];
        prefix = p >= 0 && fwdA[p * stride + k - 1] === 1 && fits(p, clue[k - 1]);
      }
      if (prefix) {
        emptyPossible[j] = 1;
        break;
      }
    }
  }
  let changed = 0;
  for (let j = 0; j < n; j++) {
    if (!fillPossible[j] && !emptyPossible[j]) return -1;
    if (cells[j] === UNKNOWN) {
      if (fillPossible[j] && !emptyPossible[j]) {
        cells[j] = FILLED;
        changed++;
      } else if (emptyPossible[j] && !fillPossible[j]) {
        cells[j] = EMPTY;
        changed++;
      }
    }
  }
  return changed;
}

// ---------------------------------------------------------------------------
// Whole puzzles: propagation over a worklist of lines, then search.
// ---------------------------------------------------------------------------

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

// Propagate line solutions until no line forces another cell. Lines are
// numbered 0..height-1 (rows) then height..height+width-1 (columns); a line
// is re-queued whenever one of its cells changes. Returns false on a
// contradiction, true when a fixed point is reached.
function propagate(p: Puzzle, grid: Int8Array, queue: number[]): boolean {
  const { width: W, height: H } = p;
  const inQueue = new Uint8Array(H + W);
  const q = queue.slice();
  for (const l of q) inQueue[l] = 1;
  let head = 0;
  while (head < q.length) {
    const line = q[head++];
    inQueue[line] = 0;
    const isRow = line < H;
    const idx = isRow ? line : line - H;
    const n = isRow ? W : H;
    const clue = isRow ? p.rows[idx] : p.cols[idx];
    for (let j = 0; j < n; j++) lineCells[j] = isRow ? grid[idx * W + j] : grid[j * W + idx];
    const changed = solveLine(lineCells, n, clue);
    if (changed < 0) return false;
    if (changed > 0) {
      for (let j = 0; j < n; j++) {
        const at = isRow ? idx * W + j : j * W + idx;
        if (grid[at] === UNKNOWN && lineCells[j] !== UNKNOWN) {
          grid[at] = lineCells[j];
          const cross = isRow ? H + j : j;
          if (!inQueue[cross]) {
            inQueue[cross] = 1;
            q.push(cross);
          }
        }
      }
    }
  }
  return true;
}

function fullQueue(p: Puzzle): number[] {
  const q: number[] = [];
  for (let i = 0; i < p.height + p.width; i++) q.push(i);
  return q;
}

// Work budget, counted in propagation trials and search nodes, never in
// wall time: deterministic by construction.
let workLeft = 0;

// ---------------------------------------------------------------------------
// Probing: the inference that cracks planted random puzzles. Line solving
// alone decides almost nothing on a large sparse grid, so for every
// undecided cell both values are tried with full propagation. A value that
// contradicts itself is impossible, so the cell takes the other value (and
// everything that value's propagation forced comes with it). When both
// values survive, any cell the two trials decide the same way holds either
// way and is fixed too. Rounds repeat until a round fixes nothing.
// ---------------------------------------------------------------------------
function probe(p: Puzzle, grid: Int8Array): boolean {
  const { width: W, height: H } = p;
  let changed = true;
  while (changed) {
    changed = false;
    const unknowns: number[] = [];
    for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) unknowns.push(i);
    if (!unknowns.length) return true;
    for (const at of unknowns) {
      if (grid[at] !== UNKNOWN) continue;
      if (workLeft <= 0) return true;
      const x = at % W;
      const y = (at / W) | 0;
      const trials: (Int8Array | null)[] = [];
      for (const value of [FILLED, EMPTY]) {
        workLeft--;
        const trial = grid.slice();
        trial[at] = value;
        trials.push(propagate(p, trial, [y, H + x]) ? trial : null);
        if (workLeft <= 0) break;
      }
      const [asFilled, asEmpty] = trials;
      if (asFilled === null && asEmpty === null) return false; // grid itself is contradictory
      if (asFilled === null || asEmpty === null) {
        const good = (asFilled ?? asEmpty)!;
        for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN && good[i] !== UNKNOWN) grid[i] = good[i];
        changed = true;
      } else if (asFilled && asEmpty) {
        for (let i = 0; i < W * H; i++) {
          if (grid[i] === UNKNOWN && asFilled[i] !== UNKNOWN && asFilled[i] === asEmpty[i]) {
            grid[i] = asFilled[i];
            changed = true;
          }
        }
      }
      if (workLeft <= 0) return true;
    }
    // Fix the cells the round set, to a propagation fixed point, before the
    // next round probes against them.
    if (changed && !propagate(p, grid, fullQueue(p))) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Local search: alternating closest placements. On a complete grid, a
// line's cost is how many of its cells a closest valid placement would
// change; the dynamic program below finds that placement, honouring cells
// propagation already decided. Replacing every row, then every column, by
// its closest placement drives the total cost down; when the sweeps stall
// above zero, a seeded perturbation (a fixed-seed generator, so the run is
// the same every time) knocks the worst lines and the sweeps resume. A grid
// at total cost zero satisfies every clue by construction.
// ---------------------------------------------------------------------------

function mulberry32(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const INF_COST = 1e9;

// One line's closest placement to `cells` (a complete line), honouring
// `fixed` (0 = free, otherwise the value the cell must take). Writes the
// placement into `out` and returns its cost in changed cells.
function lineClosest(
  cells: Int8Array,
  fixed: Int8Array,
  n: number,
  clue: number[],
  out: Int8Array,
  costTable: Int32Array,
): number {
  const m = clue.length;
  const stride = m + 1;
  const C = costTable;
  C.fill(INF_COST, 0, (n + 1) * stride);
  const fillPref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) fillPref[i + 1] = fillPref[i] + (cells[i] === FILLED ? 1 : 0);
  const placeCost = (j: number, v: number) => {
    if (fixed[j] !== UNKNOWN && fixed[j] !== v) return INF_COST;
    return cells[j] === v ? 0 : 1;
  };
  const blockCost = (a: number, len: number) => {
    let cost = 0;
    for (let j = a; j < a + len; j++) {
      if (fixed[j] === EMPTY) return INF_COST;
      if (cells[j] !== FILLED) cost++;
    }
    return cost;
  };
  void fillPref;
  C[0] = 0;
  for (let i = 0; i <= n; i++) {
    for (let k = 0; k <= m; k++) {
      const v = C[i * stride + k];
      if (v >= INF_COST) continue;
      if (i < n) {
        const c = placeCost(i, EMPTY);
        if (c < INF_COST) C[(i + 1) * stride + k] = Math.min(C[(i + 1) * stride + k], v + c);
      }
      if (k < m) {
        const end = i + clue[k];
        if (end <= n) {
          const bc = blockCost(i, clue[k]);
          if (bc < INF_COST) {
            if (end === n) C[n * stride + k + 1] = Math.min(C[n * stride + k + 1], v + bc);
            else {
              const gc = placeCost(end, EMPTY);
              if (gc < INF_COST) C[(end + 1) * stride + k + 1] = Math.min(C[(end + 1) * stride + k + 1], v + bc + gc);
            }
          }
        }
      }
    }
  }
  const total = C[n * stride + m];
  if (total >= INF_COST) return total;
  // Walk back from (n, m), preferring the empty step on ties.
  out.fill(EMPTY, 0, n);
  let i = n;
  let k = m;
  while (i > 0) {
    if (k > 0) {
      const len = clue[k - 1];
      // The last block ends at i (target n) or at i-1 (its trailing gap is i-1).
      let placed = false;
      for (const end of [i, i - 1]) {
        const start = end - len;
        if (start < 0) continue;
        if (end < n && end !== i - 1) continue;
        if (end === i - 1 && i - 1 < 0) continue;
        const bc = blockCost(start, len);
        if (bc >= INF_COST) continue;
        let prev = C[start * stride + k - 1];
        if (prev >= INF_COST) continue;
        let expect = prev + bc;
        if (end === i - 1) {
          const gc = placeCost(end, EMPTY);
          if (gc >= INF_COST) continue;
          expect += gc;
        }
        if (expect === C[i * stride + k]) {
          for (let j = start; j < end; j++) out[j] = FILLED;
          if (end === i - 1) out[end] = EMPTY;
          i = start;
          k = k - 1;
          placed = true;
          break;
        }
      }
      if (placed) continue;
    }
    // Empty step: cell i-1 is empty in the placement.
    if (C[(i - 1) * stride + k] + placeCost(i - 1, EMPTY) === C[i * stride + k]) {
      out[i - 1] = EMPTY;
      i = i - 1;
      continue;
    }
    // Should not happen when total < INF_COST.
    return INF_COST;
  }
  return total;
}

// Drive a complete grid to cost zero by alternating closest placements.
// `base` is the propagated grid (its decided cells stay fixed); unknowns
// start empty. Returns true and writes the solution into `grid` on success.
function localSearch(p: Puzzle, base: Int8Array, grid: Int8Array, guide: Int8Array): boolean {
  const { width: W, height: H } = p;
  const cur = base.slice();
  for (let i = 0; i < W * H; i++) if (cur[i] === UNKNOWN) cur[i] = EMPTY;
  const fixed = base.slice();
  const line = new Int8Array(Math.max(W, H));
  const fixedLine = new Int8Array(Math.max(W, H));
  const placement = new Int8Array(Math.max(W, H));
  const costTable = new Int32Array((Math.max(W, H) + 1) * (MAXM + 1));
  const lineCost = new Float64Array(H + W);
  const totalCost = () => {
    let sum = 0;
    for (let l = 0; l < H + W; l++) {
      if (workLeft <= 0) break;
      workLeft--;
      const isRow = l < H;
      const idx = isRow ? l : l - H;
      const n = isRow ? W : H;
      for (let j = 0; j < n; j++) {
        line[j] = isRow ? cur[idx * W + j] : cur[j * W + idx];
        fixedLine[j] = isRow ? fixed[idx * W + j] : fixed[j * W + idx];
      }
      const c = lineClosest(line, fixedLine, n, isRow ? p.rows[idx] : p.cols[idx], placement, costTable);
      lineCost[l] = c;
      sum += c;
    }
    return sum;
  };
  const sweep = () => {
    let changedAny = false;
    for (let l = 0; l < H + W; l++) {
      if (workLeft <= 0) return changedAny;
      workLeft--;
      const isRow = l < H;
      const idx = isRow ? l : l - H;
      const n = isRow ? W : H;
      for (let j = 0; j < n; j++) {
        line[j] = isRow ? cur[idx * W + j] : cur[j * W + idx];
        fixedLine[j] = isRow ? fixed[idx * W + j] : fixed[j * W + idx];
      }
      lineClosest(line, fixedLine, n, isRow ? p.rows[idx] : p.cols[idx], placement, costTable);
      for (let j = 0; j < n; j++) {
        const at = isRow ? idx * W + j : j * W + idx;
        if (cur[at] !== placement[j]) {
          cur[at] = placement[j];
          changedAny = true;
        }
      }
    }
    return changedAny;
  };
  let cost = totalCost();
  if (cost === 0) {
    grid.set(cur);
    return true;
  }
  let best = cur.slice();
  let bestCost = cost;
  guide.set(best);
  const rand = mulberry32(0x9e3779b9 ^ (W * 1315423911) ^ (H * 2654435761));
  let stalls = 0;
  while (workLeft > 0) {
    const changedAny = sweep();
    cost = totalCost();
    if (cost === 0) {
      grid.set(cur);
      return true;
    }
    if (cost < bestCost) {
      bestCost = cost;
      best = cur.slice();
      guide.set(best);
      stalls = 0;
    } else if (!changedAny || ++stalls >= 3) {
      // Perturb: restore the best grid and flip a few cells in its worst
      // lines, then sweep again.
      cur.set(best);
      const order = Array.from({ length: H + W }, (_, l) => l).sort((a, b) => lineCost[b] - lineCost[a]);
      const flips = 2 + ((rand() * 6) | 0);
      let done = 0;
      for (const l of order) {
        if (done >= flips) break;
        const isRow = l < H;
        const idx = isRow ? l : l - H;
        const n = isRow ? W : H;
        for (let j = 0; j < n && done < flips; j++) {
          const at = isRow ? idx * W + j : j * W + idx;
          if (fixed[at] === UNKNOWN && rand() < 0.35) {
            cur[at] = cur[at] === FILLED ? EMPTY : FILLED;
            done++;
          }
        }
      }
      stalls = 0;
    }
  }
  return false;
}

// Depth-first search with propagation (and, while the grid is still sparse
// enough for probing to pay, probing) at every node. Branches on the
// undecided cell whose row and column together leave the fewest undecided
// cells. Returns a solved grid, or null when this branch (or the budget)
// is exhausted.
function search(p: Puzzle, grid: Int8Array, guide: Int8Array | null = null): Int8Array | null {
  const { width: W, height: H } = p;
  let unknowns = 0;
  for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) unknowns++;
  if (!unknowns) return grid;
  if (unknowns <= 700 && workLeft > 0) {
    if (!probe(p, grid)) return null;
    unknowns = 0;
    for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) unknowns++;
    if (!unknowns) return grid;
  }
  if (workLeft <= 0) return null;
  workLeft -= p.width > 55 ? 10 : 1;
  const rowUnknown = new Int32Array(H);
  const colUnknown = new Int32Array(W);
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++)
      if (grid[y * W + x] === UNKNOWN) {
        rowUnknown[y]++;
        colUnknown[x]++;
      }
  let best = -1;
  let bestScore = Infinity;
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] !== UNKNOWN) continue;
      const s = rowUnknown[y] * colUnknown[x];
      if (s < bestScore) {
        bestScore = s;
        best = y * W + x;
      }
    }
  if (best === -1) return grid;
  const bx = best % W;
  const by = (best / W) | 0;
  const order = guide && guide[best] === EMPTY ? [EMPTY, FILLED] : [FILLED, EMPTY];
  for (const value of order) {
    const next = grid.slice();
    next[best] = value;
    if (propagate(p, next, [by, H + bx])) {
      const found = search(p, next, guide);
      if (found) return found;
    }
    if (workLeft <= 0) return null;
  }
  return null;
}

// Solve one puzzle. Always returns a full grid: the solution when found,
// otherwise the strongest partial grid reached, with unknowns left empty,
// so one hard instance never costs the rest of the set its answers.
function solvePuzzle(p: Puzzle, budget: number): Int8Array {
  workLeft = budget;
  const grid = new Int8Array(p.width * p.height);
  if (!propagate(p, grid, fullQueue(p))) return grid;
  let unknowns = 0;
  for (const v of grid) if (v === UNKNOWN) unknowns++;
  if (!unknowns) return grid;
  if (Math.min(p.width, p.height) <= 55) {
    if (!probe(p, grid)) return grid;
    unknowns = 0;
    for (const v of grid) if (v === UNKNOWN) unknowns++;
    if (!unknowns) return grid;
  }
  const guide = new Int8Array(p.width * p.height);
  const before = workLeft;
  workLeft = Math.min(workLeft, p.width > 55 ? 10000 : 30000);
  const lsSolved = localSearch(p, grid, grid, guide);
  workLeft = before - (Math.min(before, p.width > 55 ? 10000 : 30000) - workLeft);
  if (lsSolved) return grid;
  const solved = search(p, grid, guide);
  return solved ?? grid;
}

// ---------------------------------------------------------------------------
// The set: read every instance under the input directory, answer each one.
// ---------------------------------------------------------------------------

function readPuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l: string) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const budgetFor = (puzzle: Puzzle) => {
  const side = Math.min(puzzle.width, puzzle.height);
  return side <= 30 ? 120000 : side <= 55 ? 30000 : 14000;
};

for (const id of readdirSync(INPUT).sort()) {
  const text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
  const puzzle = readPuzzle(text);
  const grid = solvePuzzle(puzzle, budgetFor(puzzle));
  const rows: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), rows.join('\n') + '\n');
}
