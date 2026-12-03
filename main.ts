// Nonogram solver, written by hand for make.fun nonogram-solver-01-run-20261202.
// One program answers a whole set: exact line solving (prefix/suffix DP over
// block placements, no placement enumeration) to a fixed point, probing
// (look-ahead: try both values of an unknown cell, keep what a contradiction
// proves), then depth-first search branching on single cells, each branch
// re-propagated. Deterministic: fixed iteration orders, no clock, no
// randomness; work is budgeted by counting line solves and search nodes, never
// by wall time, so two runs write identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// Scratch buffers reused by every line solve of one puzzle: no allocation in
// the hot loop. pre[i][p] / suf[i][p] are flat, row-major, strides SN1 / SN2.
interface Scratch {
  maxN: number;
  maxK: number;
  pre: Uint8Array;
  suf: Uint8Array;
  filledPre: Int32Array;
  emptyPre: Int32Array;
  canFill: Uint8Array;
  out: Int8Array;
  line: Int8Array;
}

function makeScratch(maxN: number, maxK: number): Scratch {
  return {
    maxN,
    maxK,
    pre: new Uint8Array((maxK + 1) * (maxN + 1)),
    suf: new Uint8Array((maxK + 1) * (maxN + 2)),
    filledPre: new Int32Array(maxN + 1),
    emptyPre: new Int32Array(maxN + 1),
    canFill: new Uint8Array(maxN),
    out: new Int8Array(maxN),
    line: new Int8Array(maxN),
  };
}

// Exact line analysis: for one line of length n with block clue `blocks` and
// known cells `known`, work out, for every cell, whether it can be filled and
// whether it can be empty in some placement consistent with `known`. Returns
// null when no placement fits (contradiction). Prefix table pre[i][p]: the
// first i blocks fit in the first p cells; suffix table suf[i][p]: blocks i..
// fit in cells [p, n). Range checks use prefix sums of known FILLED / EMPTY.
interface LineAnalysis {
  canFill: Uint8Array;
  canEmpty: Uint8Array;
}

function lineAnalyze(n: number, blocks: number[], known: Int8Array, sc: Scratch): LineAnalysis | null {
  const k = blocks.length;
  const SN1 = sc.maxN + 1, SN2 = sc.maxN + 2;
  const pre = sc.pre, suf = sc.suf;
  const filledPre = sc.filledPre, emptyPre = sc.emptyPre;
  for (let j = 0; j < n; j++) {
    filledPre[j + 1] = filledPre[j] + (known[j] === FILLED ? 1 : 0);
    emptyPre[j + 1] = emptyPre[j] + (known[j] === EMPTY ? 1 : 0);
  }

  for (let p = 0; p <= n; p++) pre[p] = filledPre[p] === 0 ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const len = blocks[i - 1]!;
    const row = i * SN1, prev = (i - 1) * SN1;
    pre[row] = 0;
    for (let p = 1; p <= n; p++) {
      // Skipping cell p-1 means it is empty, so it must not be known filled.
      let ok = known[p - 1] !== FILLED && pre[row + p - 1] === 1;
      if (!ok && p - len >= 0 && emptyPre[p] - emptyPre[p - len] === 0) {
        if (p - len === 0) ok = pre[prev] === 1;
        else if (known[p - len - 1] !== FILLED) ok = pre[prev + p - len - 1] === 1;
      }
      pre[row + p] = ok ? 1 : 0;
    }
  }
  if (pre[k * SN1 + n] !== 1) return null;

  for (let p = 0; p <= n; p++) suf[k * SN2 + p] = filledPre[n] - filledPre[p] === 0 ? 1 : 0;
  suf[k * SN2 + n + 1] = 1;
  for (let i = k - 1; i >= 0; i--) {
    const len = blocks[i]!;
    const row = i * SN2, next = (i + 1) * SN2;
    suf[row + n + 1] = 0;
    for (let p = n; p >= 0; p--) {
      // Skipping cell p means it is empty, so it must not be known filled.
      let ok = known[p] !== FILLED && suf[row + p + 1] === 1;
      if (!ok && p + len <= n && emptyPre[p + len] - emptyPre[p] === 0) {
        const e = p + len;
        if (e === n) ok = suf[next + n] === 1;
        else if (known[e] !== FILLED) ok = suf[next + e + 1] === 1;
      }
      suf[row + p] = ok ? 1 : 0;
    }
  }

  // A cell can be empty when some split puts i blocks before it and the rest
  // after it; it can be filled when some block placed over it fits.
  const canFill = new Uint8Array(n);
  for (let i = 0; i < k; i++) {
    const len = blocks[i]!;
    const prow = i * SN1, srow = (i + 1) * SN2;
    for (let s = 0; s + len <= n; s++) {
      if (emptyPre[s + len] - emptyPre[s] !== 0) continue;
      let preOk = false;
      if (s === 0) preOk = pre[prow] === 1;
      else if (known[s - 1] !== FILLED) preOk = pre[prow + s - 1] === 1;
      if (!preOk) continue;
      const e = s + len;
      let sufOk = false;
      if (e === n) sufOk = suf[srow + n] === 1;
      else if (known[e] !== FILLED) sufOk = suf[srow + e + 1] === 1;
      if (!sufOk) continue;
      for (let j = s; j < e; j++) canFill[j] = 1;
    }
  }
  const canEmpty = new Uint8Array(n);
  for (let j = 0; j < n; j++) {
    // A cell known filled cannot be empty: the split tables only cover the
    // cells on either side of it, so this needs its own check.
    if (known[j] !== FILLED) {
      for (let i = 0; i <= k; i++) {
        if (pre[i * SN1 + j] === 1 && suf[i * SN2 + j + 1] === 1) { canEmpty[j] = 1; break; }
      }
    }
    if (canFill[j] === 0 && canEmpty[j] === 0) return null;
  }
  return { canFill, canEmpty };
}

// Exact line solve: the cells that are the same in every placement consistent
// with `known`. Writes deductions into `sc.out` and returns it, or null on
// contradiction.
function solveLine(n: number, blocks: number[], known: Int8Array, sc: Scratch): Int8Array | null {
  const a = lineAnalyze(n, blocks, known, sc);
  if (a === null) return null;
  const out = sc.out;
  for (let j = 0; j < n; j++) {
    if (a.canFill[j] === 1 && a.canEmpty[j] === 0) out[j] = FILLED;
    else if (a.canFill[j] === 0 && a.canEmpty[j] === 1) out[j] = EMPTY;
    else out[j] = UNKNOWN;
  }
  return out;
}

// Per-puzzle work counters, reset for each puzzle; the budget is counted in
// work, never the clock.
let lineSolves = 0;
let puzzleLineStart = 0;
let searchNodes = 0;
let probes = 0;
// Work budgets, counted in line solves, never the clock: each puzzle gets at
// most 100,000, and the whole set at most 450,000, so the run stays well
// inside the 60-second wall even on a slower machine. The practice set's
// 60-to-70 puzzles need millions of solves even for the kit's own reference
// search, so spending more on them only burns the budget.
const LINE_SOLVE_BUDGET = 100000;
const TOTAL_LINE_SOLVE_BUDGET = 450000;
const SEARCH_NODE_BUDGET = 100000;

// Propagate one puzzle's grid to a fixed point, starting from the dirty lines
// in `queue` (line ids: 0..height-1 are rows, height.. are columns). Returns
// 'solved', 'stuck', 'contradiction' or 'budget'. Applies deductions in place.
function propagate(p: Puzzle, grid: Int8Array, queue: number[], sc: Scratch): string {
  const W = p.width, H = p.height;
  const rowDirty = new Uint8Array(H);
  const colDirty = new Uint8Array(W);
  for (const id of queue) {
    if (id < H) rowDirty[id] = 1; else colDirty[id - H] = 1;
  }
  let head = 0;
  const work: number[] = queue.slice();
  while (head < work.length) {
    const id = work[head++]!;
    const isRow = id < H;
    const idx = isRow ? id : id - H;
    if (isRow) { if (!rowDirty[idx]) continue; rowDirty[idx] = 0; }
    else { if (!colDirty[idx]) continue; colDirty[idx] = 0; }
    const n = isRow ? W : H;
    const blocks = isRow ? p.rows[idx]! : p.cols[idx]!;
    const line = sc.line;
    let unknowns = 0;
    for (let j = 0; j < n; j++) {
      line[j] = isRow ? grid[idx * W + j]! : grid[j * W + idx]!;
      if (line[j] === UNKNOWN) unknowns++;
    }
    // A line with no unknown cell cannot change: it was verified consistent
    // when its last cell was set, so solving it again proves nothing.
    if (unknowns === 0) continue;
    lineSolves++;
    if (lineSolves - puzzleLineStart > LINE_SOLVE_BUDGET || lineSolves > TOTAL_LINE_SOLVE_BUDGET) return 'budget';
    const solved = solveLine(n, blocks, line, sc);
    if (solved === null) return 'contradiction';
    for (let j = 0; j < n; j++) {
      const v = solved[j]!;
      if (v === UNKNOWN) continue;
      const pos = isRow ? idx * W + j : j * W + idx;
      if (grid[pos] === UNKNOWN) {
        grid[pos] = v;
        if (isRow) { if (!colDirty[j]) { colDirty[j] = 1; work.push(H + j); } }
        else if (!rowDirty[j]) { rowDirty[j] = 1; work.push(j); }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  // No unknown cell left: fully-known lines were skipped above, so verify the
  // whole grid against every clue before calling it solved.
  return verifyGrid(p, grid) ? 'solved' : 'contradiction';
}

// Whether a complete grid satisfies every clue.
function verifyGrid(p: Puzzle, grid: Int8Array): boolean {
  const W = p.width, H = p.height;
  const same = (a: number[], b: number[]): boolean =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  const lineClue = (cells: Int8Array): number[] => {
    const out: number[] = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const buf = new Int8Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) buf[x] = grid[y * W + x]!;
    if (!same(lineClue(buf.subarray(0, W)), p.rows[y]!)) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + x]!;
    if (!same(lineClue(buf.subarray(0, H)), p.cols[x]!)) return false;
  }
  return true;
}

// The most constrained line with unknown cells: its id and unknown positions.
// Probing: line solving, then every unknown cell tried both ways. A value
// that contradicts is ruled out and the other trial's whole grid is adopted
// (its deductions are all forced); where neither contradicts, the cells both
// trials agree on are set. Passes repeat until a full pass moves nothing.
// Returns 'solved', 'stuck', 'contradiction' or 'budget'.
function probe(p: Puzzle, grid: Int8Array, sc: Scratch): string {
  const W = p.width, H = p.height;
  let status = propagate(p, grid, allLinesOf(p), sc);
  if (status !== 'stuck') return status;
  for (let moved = true; moved;) {
    moved = false;
    for (let pos = 0; pos < grid.length; pos++) {
      if (grid[pos] !== UNKNOWN) continue;
      const cy = Math.floor(pos / W), cx = pos % W;
      probes++;
      const trialF = grid.slice();
      trialF[pos] = FILLED;
      const a = propagate(p, trialF, [cy, H + cx], sc);
      if (a === 'budget') return 'budget';
      if (a === 'solved') { grid.set(trialF); return 'solved'; }
      probes++;
      const trialE = grid.slice();
      trialE[pos] = EMPTY;
      const b = propagate(p, trialE, [cy, H + cx], sc);
      if (b === 'budget') return 'budget';
      if (b === 'solved' && a === 'contradiction') { grid.set(trialE); return 'solved'; }
      if (a === 'contradiction' && b === 'contradiction') return 'contradiction';
      let changed = false;
      if (a === 'contradiction') { grid.set(trialE); changed = true; }
      else if (b === 'contradiction') { grid.set(trialF); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && trialF[i] !== UNKNOWN && trialF[i] === trialE[i]) {
            grid[i] = trialF[i];
            changed = true;
          }
        }
        if (changed) {
          const r = propagate(p, grid, allLinesOf(p), sc);
          if (r !== 'stuck') return r;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

function allLinesOf(p: Puzzle): number[] {
  const out: number[] = [];
  for (let i = 0; i < p.height + p.width; i++) out.push(i);
  return out;
}

// The unknown cell to branch on: the first unknown cell of the line with the
// fewest unknown cells, rows first, then columns.
function branchCell(p: Puzzle, grid: Int8Array): { cy: number; cx: number } | null {
  const W = p.width, H = p.height;
  let best = -1, bestCount = 1e9;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  if (best < 0) return null;
  return { cy: Math.floor(best / W), cx: best % W };
}

// Depth-first search for a solution: settle each node by probing (line
// solving plus full probing), then branch on the most constrained cell.
function search(p: Puzzle, grid: Int8Array, sc: Scratch): boolean {
  const cell = branchCell(p, grid);
  if (cell === null) return true;
  const { cy, cx } = cell;
  const W = p.width, H = p.height;
  const pos = cy * W + cx;
  for (const value of [FILLED, EMPTY]) {
    if (++searchNodes > SEARCH_NODE_BUDGET) return false;
    const trial = grid.slice();
    trial[pos] = value;
    const status = probe(p, trial, sc);
    if (status === 'solved') { grid.set(trial); return true; }
    if (status === 'stuck' && search(p, trial, sc)) { grid.set(trial); return true; }
  }
  return false;
}

function solvePuzzle(p: Puzzle): { grid: Int8Array; status: string; unknowns: number; lineSolves: number; searchNodes: number; probes: number } {
  puzzleLineStart = lineSolves;
  searchNodes = 0; probes = 0;
  let maxK = 0;
  for (const c of [...p.rows, ...p.cols]) if (c.length > maxK) maxK = c.length;
  const sc = makeScratch(Math.max(p.width, p.height), maxK);
  const grid = new Int8Array(p.width * p.height);
  let status = probe(p, grid, sc);
  if (status === 'stuck') {
    const ok = search(p, grid, sc);
    status = ok ? 'solved' : 'stuck';
  }
  let unknowns = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns++;
  return { grid, status, unknowns, lineSolves: lineSolves - puzzleLineStart, searchNodes, probes };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const t0 = Date.now();
  const { grid, status, unknowns, lineSolves: ls, searchNodes: sn, probes: pr } = solvePuzzle(puzzle);
  if (process.env.NONO_DEBUG) {
    console.error(`${id} ${puzzle.width}x${puzzle.height} status=${status} unknowns=${unknowns} lineSolves=${ls} searchNodes=${sn} probes=${pr} ms=${Date.now() - t0}`);
  }
  const out: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
