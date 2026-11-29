// rubiks-cube-solver-01: a two-phase (Kociemba) Rubik's Cube solver that searches for short
// solutions in the half-turn metric.
//
// Method: Herbert Kociemba's two-phase algorithm. Phase 1 brings the cube into the subgroup
// <U, D, R2, F2, L2, B2> (edge flip and corner twist zero, slice edges in the slice); phase 2
// solves inside that subgroup. Coordinates, move tables and pruning tables are the published
// ones for this algorithm (twist, flip, FRtoBR, URFtoDLF, URtoDF via the URtoUL/UBtoDF merge,
// corner parity), rebuilt from the cubie model at startup.
//
// Where this entry goes beyond a plain first-solution two-phase solver:
//   * The search is a target-length IDA*: for a target T it depth-first searches phase 1 with
//     the phase-1 distance as the bound, and every time the subgroup is reached it runs a
//     phase-2 IDA* in the moves that remain. T starts at 22 and drops by one whenever a
//     solution is found, so the solver keeps proving shorter and shorter solutions.
//   * Every cube is attacked from six views: the three choices of phase-1 axis (whole-cube
//     rotations about the URF-DLB diagonal) times the cube and its inverse. A solution found
//     in a rotated or inverted view is mapped back to the original cube.
//   * All budgets are node counts, never the clock, so two runs write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ cubie model

const FACES = 'URFDLB';
// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

class Cube {
  cp = [0, 1, 2, 3, 4, 5, 6, 7];
  co = [0, 0, 0, 0, 0, 0, 0, 0];
  ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  cornerMultiply(m: (typeof BASIC)[number]) {
    const cp = new Array<number>(8), co = new Array<number>(8);
    for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = this.cp[from]; co[to] = (this.co[from] + m.co[to]) % 3; }
    this.cp = cp; this.co = co;
  }
  edgeMultiply(m: (typeof BASIC)[number]) {
    const ep = new Array<number>(12), eo = new Array<number>(12);
    for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = this.ep[from]; eo[to] = (this.eo[from] + m.eo[to]) % 2; }
    this.ep = ep; this.eo = eo;
  }
  turn(m: number) {
    const face = BASIC[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++) { this.cornerMultiply(face); this.edgeMultiply(face); }
  }
  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
  inverse() {
    const o = new Cube();
    const cpi = new Array<number>(8), epi = new Array<number>(12);
    for (let i = 0; i < 8; i++) cpi[this.cp[i]] = i;
    for (let i = 0; i < 12; i++) epi[this.ep[i]] = i;
    o.cp = cpi; o.ep = epi;
    for (let i = 0; i < 8; i++) o.co[i] = (3 - this.co[cpi[i]]) % 3;
    for (let i = 0; i < 12; i++) o.eo[i] = this.eo[epi[i]];
    return o;
  }
  static fromFacelets(s: string): Cube | null {
    if (!/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set<number>();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j); c.cp[i] = j; c.co[i] = ori;
    }
    const seenE = new Set<number>();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j); c.ep[i] = j; c.eo[i] = o;
    }
    return c;
  }
}

// ------------------------------------------------------------------ coordinates

const Cnk = (n: number, k: number) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const factorial = (n: number) => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
const rotateLeft = (a: number[], l: number, r: number) => { const t = a[l]; for (let i = l; i < r; i++) a[i] = a[i + 1]; a[r] = t; };
const rotateRight = (a: number[], l: number, r: number) => { const t = a[r]; for (let i = r; i > l; i--) a[i] = a[i - 1]; a[l] = t; };

/** Permutation coordinate of the cubies start..end (Lehmer code times the combination of their places). */
function permutationIndex(corners: boolean, start: number, end: number, fromEnd = false) {
  const maxOur = end - start;
  const maxB = factorial(maxOur + 1);
  const maxAll = corners ? 7 : 11;
  const name = corners ? 'cp' : 'ep';
  const our = new Array<number>(maxOur + 1).fill(0);
  return {
    set(cube: Cube, index: number) {
      for (let i = 0; i <= maxOur; i++) our[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = cube[name] as number[];
      for (let i = 0; i <= maxAll; i++) perm[i] = -1;
      for (let j = 1; j <= maxOur; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) { rotateRight(our, 0, j); k--; }
      }
      let x = maxOur;
      if (fromEnd) {
        for (let j = 0; j <= maxAll; j++) {
          const c = Cnk(maxAll - j, x + 1);
          if (a - c >= 0) { perm[j] = our[maxOur - x]; a -= c; x--; }
        }
      } else {
        for (let j = maxAll; j >= 0; j--) {
          const c = Cnk(j, x + 1);
          if (a - c >= 0) { perm[j] = our[x]; a -= c; x--; }
        }
      }
      return cube;
    },
    get(cube: Cube) {
      const perm = cube[name] as number[];
      for (let i = 0; i <= maxOur; i++) our[i] = -1;
      let a = 0, b = 0, x = 0;
      if (fromEnd) {
        for (let j = maxAll; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) { a += Cnk(maxAll - j, x + 1); our[maxOur - x] = perm[j]; x++; }
        }
      } else {
        for (let j = 0; j <= maxAll; j++) {
          if (start <= perm[j] && perm[j] <= end) { a += Cnk(j, x + 1); our[x] = perm[j]; x++; }
        }
      }
      for (let j = maxOur; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) { rotateLeft(our, 0, j); k++; }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}

const COORD = {
  twist: {
    set(cube: Cube, twist: number) {
      let parity = 0;
      for (let i = 6; i >= 0; i--) { const ori = twist % 3; twist = (twist / 3) | 0; cube.co[i] = ori; parity += ori; }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube: Cube) { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i]; return v; },
  },
  flip: {
    set(cube: Cube, flip: number) {
      let parity = 0;
      for (let i = 10; i >= 0; i--) { const ori = flip % 2; flip = (flip / 2) | 0; cube.eo[i] = ori; parity += ori; }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube: Cube) { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i]; return v; },
  },
  URFtoDLF: permutationIndex(true, 0, 5),
  URtoUL: permutationIndex(false, 0, 2),
  UBtoDF: permutationIndex(false, 3, 5),
  URtoDF: permutationIndex(false, 0, 5),
  FRtoBR: permutationIndex(false, 8, 11, true),
};
const cornerParity = (cube: Cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

// ------------------------------------------------------------------ tables

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE1 = 495, N_SLICE2 = 24;
const N_URFtoDLF = 20160, N_URtoDF = 20160;
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
/** Moves allowed after a move of face `last` (6 = none yet): no face twice running, and the
 *  opposite face only in the fixed order (U before D, R before L, F before B). */
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out: number[] = [];
  for (let face = 0; face < 6; face++) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) => Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));

const T = {
  ready: false,
  twist: new Int32Array(0), flip: new Int32Array(0), FRtoBR: new Int32Array(0),
  URFtoDLF: new Int32Array(0), URtoDF: new Int32Array(0), URtoUL: new Int32Array(0), UBtoDF: new Int32Array(0),
  merge: new Int32Array(0),
  sliceTwist: new Uint8Array(0), sliceFlip: new Uint8Array(0),
  sliceURFtoDLFParity: new Uint8Array(0), sliceURtoDFParity: new Uint8Array(0),
};

function moveTable(corners: boolean, coord: 'twist' | 'flip' | 'URFtoDLF' | 'URtoDF' | 'URtoUL' | 'UBtoDF' | 'FRtoBR', size: number) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        if (corners) cube.cornerMultiply(BASIC[j]); else cube.edgeMultiply(BASIC[j]);
        table[i * 18 + j * 3 + k] = COORD[coord].get(cube);
      }
      if (corners) cube.cornerMultiply(BASIC[j]); else cube.edgeMultiply(BASIC[j]);
    }
  }
  return table;
}

function pruningTable(size: number, moves: number[], next: (i: number, m: number) => number) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) { table[j] = depth + 1; done++; }
      }
    }
  }
  return table;
}

function initTables() {
  if (T.ready) return;
  T.twist = moveTable(true, 'twist', N_TWIST);
  T.flip = moveTable(false, 'flip', N_FLIP);
  T.FRtoBR = moveTable(false, 'FRtoBR', 11880);
  T.URFtoDLF = moveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = moveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = moveTable(false, 'URtoUL', 1320);
  T.UBtoDF = moveTable(false, 'UBtoDF', 1320);
  T.merge = new Int32Array(336 * 336);
  const a = new Cube(), b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let clash = false;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { clash = true; break; }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = clash ? -1 : COORD.URtoDF.get(b);
    }
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  T.sliceTwist = pruningTable(N_SLICE1 * N_TWIST, all, (i, m) => {
    const slice = i % N_SLICE1, twist = (i / N_SLICE1) | 0;
    return T.twist[twist * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = pruningTable(N_SLICE1 * N_FLIP, all, (i, m) => {
    const slice = i % N_SLICE1, flip = (i / N_SLICE1) | 0;
    return T.flip[flip * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceURFtoDLFParity = pruningTable(N_SLICE2 * N_URFtoDLF * 2, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % N_SLICE2, c = (i / 2 / N_SLICE2) | 0;
    return (T.URFtoDLF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = pruningTable(N_SLICE2 * N_URtoDF * 2, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % N_SLICE2, c = (i / 2 / N_SLICE2) | 0;
    return (T.URtoDF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.ready = true;
}

// ------------------------------------------------------------------ the search

interface View {
  flip: number; twist: number; slice: number;
  urftodlf: number; frtobr: number; parity: number; urtoul: number; ubtodf: number;
  /** Maps a move made in this view back to a move of the original cube. */
  back: (moves: number[]) => number[];
  lowerBound: number;
}

const dist1 = (flip: number, twist: number, slice: number) =>
  Math.max(T.sliceFlip[flip * N_SLICE1 + slice], T.sliceTwist[twist * N_SLICE1 + slice]);
const dist2 = (urtodf: number, urftodlf: number, frtobr: number, parity: number) =>
  Math.max(T.sliceURtoDFParity[(urtodf * N_SLICE2 + frtobr) * 2 + parity], T.sliceURFtoDLFParity[(urftodlf * N_SLICE2 + frtobr) * 2 + parity]);

/**
 * One target-length attempt in one view: looks for a solution of at most `target` moves,
 * spending at most `budget` search nodes. Phase-1 sequences are enumerated by increasing
 * length (iterative deepening, so the phase-1 distance bound stays tight), and each time
 * the subgroup is reached a phase-2 search runs in the moves that remain. Returns the
 * moves found (in view coordinates) or null; `exhausted` says the whole space up to
 * `target` was searched without success.
 */
function searchTarget(v: View, target: number, budget: number): { moves: number[] | null; nodes: number; exhausted: boolean } {
  const path = new Int8Array(64);
  let spent = 0;
  let aborted = false;
  let found: number[] | null = null;

  // Phase 2 with an exact move count: true when the subgroup state is solved in exactly
  // `togo` further moves (the path is filled from `depth`).
  function phase2(depth: number, togo: number, urtodf: number, urftodlf: number, frtobr: number, parity: number, last: number): boolean {
    if (++spent > budget) { aborted = true; return false; }
    if (togo === 0) return urtodf === 0 && urftodlf === 0 && frtobr === 0 && parity === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, T.URtoDF[urtodf * 18 + m], T.URFtoDLF[urftodlf * 18 + m], T.FRtoBR[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (aborted) return false;
    }
    return false;
  }

  function startPhase2(d1: number): void {
    let urftodlf = v.urftodlf, frtobr = v.frtobr, parity = v.parity, urtoul = v.urtoul, ubtodf = v.ubtodf;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m];
      frtobr = T.FRtoBR[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = T.URtoUL[urtoul * 18 + m];
      ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    if (urtodf < 0) return;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const lo = dist2(urtodf, urftodlf, frtobr, parity);
    for (let l = lo; d1 + l <= target; l++) {
      if (phase2(d1, l, urtodf, urftodlf, frtobr, parity, last)) {
        found = Array.from(path.subarray(0, d1 + l));
        return;
      }
      if (aborted) return;
    }
  }

  function phase1(depth: number, togo: number, flip: number, twist: number, slice: number, last: number): void {
    if (found !== null || aborted) return;
    if (++spent > budget) { aborted = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.flip[flip * 18 + m], T.twist[twist * 18 + m], (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (found !== null || aborted) return;
    }
  }

  for (let d1 = 0; d1 <= target && found === null && !aborted; d1++) {
    phase1(0, d1, v.flip, v.twist, v.slice, 6);
  }
  return { moves: found, nodes: Math.min(spent, budget), exhausted: !aborted && found === null };
}

// ------------------------------------------------------------------ views

/** Facelet permutation of the whole-cube rotation about the URF-DLB axis, (x,y,z)->(z,x,y). */
const RHO = (() => {
  const coord = (i: number): [number[], number[]] => {
    const face = (i / 9) | 0, p = i % 9, r = (p / 3) | 0, c = p % 3;
    switch (face) {
      case 0: return [[c - 1, 1, r - 1], [0, 1, 0]];
      case 1: return [[1, 1 - r, 1 - c], [1, 0, 0]];
      case 2: return [[c - 1, 1 - r, 1], [0, 0, 1]];
      case 3: return [[c - 1, -1, 1 - r], [0, -1, 0]];
      case 4: return [[-1, 1 - r, c - 1], [-1, 0, 0]];
      default: return [[1 - c, 1 - r, -1], [0, 0, -1]];
    }
  };
  const byKey = new Map<string, number>();
  for (let i = 0; i < 54; i++) { const [p, n] = coord(i); byKey.set(p.join(',') + '|' + n.join(','), i); }
  const rho = new Array<number>(54);
  for (let i = 0; i < 54; i++) {
    const [p, n] = coord(i);
    rho[i] = byKey.get([p[2], p[0], p[1]].join(',') + '|' + [n[2], n[0], n[1]].join(','))!;
  }
  return rho;
})();
/** The rotation sends face X's centre to face SIGMA[X]: U->F, R->U, F->R, D->B, L->D, B->L. */
const SIGMA = [2, 0, 1, 5, 3, 4];
const SIGMA_INV = [1, 2, 0, 4, 5, 3];

function rotateFacelets(s: string, times: number): string {
  let cur = s.split('');
  for (let t = 0; t < times; t++) {
    const nxt = new Array<string>(54);
    for (let i = 0; i < 54; i++) nxt[RHO[i]] = cur[i];
    cur = nxt.map((ch) => FACES[SIGMA[FACES.indexOf(ch)]]);
  }
  return cur.join('');
}

const invertMoves = (moves: number[]) => moves.slice().reverse().map((m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3]);

function makeView(cube: Cube, rotTimes: number, inverse: boolean): View {
  const flip = COORD.flip.get(cube), twist = COORD.twist.get(cube);
  const frtobr = COORD.FRtoBR.get(cube);
  const slice = (frtobr / 24) | 0;
  return {
    flip, twist, slice,
    urftodlf: COORD.URFtoDLF.get(cube), frtobr, parity: cornerParity(cube),
    urtoul: COORD.URtoUL.get(cube), ubtodf: COORD.UBtoDF.get(cube),
    lowerBound: dist1(flip, twist, slice),
    back: (moves: number[]) => {
      let mv = inverse ? invertMoves(moves) : moves;
      // Undo the rotations: a move of face f in the rotated frame turns SIGMA^-rotTimes(f)
      // of the original cube.
      for (let t = 0; t < rotTimes; t++) mv = mv.map((m) => SIGMA_INV[(m / 3) | 0] * 3 + (m % 3));
      return mv;
    },
  };
}

function viewsOf(facelets: string): View[] {
  const views: View[] = [];
  for (let rot = 0; rot < 3; rot++) {
    const cube = Cube.fromFacelets(rotateFacelets(facelets, rot));
    if (cube === null) throw new Error('rotated cube.txt names no cube');
    views.push(makeView(cube, rot, false));
    views.push(makeView(cube.inverse(), rot, true));
  }
  return views;
}

// ------------------------------------------------------------------ driver

const MOVE_NAME = (m: number) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

/** Node budget of one target attempt, by round: later rounds dig deeper per attempt. */
const ROUND_BUDGETS = [1_000_000, 3_000_000, 8_000_000, 20_000_000];
const PER_CUBE_BUDGET = 30_000_000;
/** Seed attempts cost at most this per cube (six views at the first round budget). */
const SEED_BUDGET = 6_000_000;
/** Total search nodes for the whole set of ten cubes. */
const GLOBAL_BUDGET = 240_000_000;

function solveCube(facelets: string, cap: number): { moves: number[]; spent: number } {
  const views = viewsOf(facelets);
  let best: number[] | null = null;
  let spent = 0;
  // Seeding: target 22 in each view until one view answers.
  for (const v of views) {
    const r = searchTarget(v, 22, ROUND_BUDGETS[0]);
    spent += r.nodes;
    if (r.moves) { best = v.back(r.moves); break; }
    if (spent > cap) break;
  }
  if (best === null) {
    // No view answered at 22 within the seed budgets: give the identity view one deep attempt.
    const r = searchTarget(views[0], 22, cap);
    spent += r.nodes;
    if (r.moves) best = views[0].back(r.moves);
  }
  if (best === null) return { moves: [], spent };
  // Improvement: rounds over all views at target = best-1, with growing attempt budgets.
  for (let round = 0; round < ROUND_BUDGETS.length && spent <= cap; round++) {
    let improved = false;
    for (const v of views) {
      if (spent > cap) break;
      if (best.length - 1 < v.lowerBound) continue; // this view cannot beat the incumbent
      const r = searchTarget(v, best.length - 1, ROUND_BUDGETS[round]);
      spent += r.nodes;
      if (r.moves) {
        best = v.back(r.moves);
        improved = true;
        break; // restart rounds at the new target with the small budget first
      }
    }
    if (improved) round = -1; // (the for-loop increment makes it 0)
  }
  return { moves: best, spent };
}

// ------------------------------------------------------------------ main

initTables();
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
let globalSpent = 0;
ids.forEach((id, idx) => {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  // Each cube gets its per-cube cap, but the whole set also shares one global budget;
  // whatever happens, enough is reserved to still seed every cube that comes later.
  const reserve = (ids.length - idx - 1) * SEED_BUDGET;
  const cap = Math.min(PER_CUBE_BUDGET, GLOBAL_BUDGET - globalSpent - reserve);
  const { moves, spent } = solveCube(facelets, Math.max(cap, SEED_BUDGET));
  globalSpent += spent;
  if (process.env.SOLVER_DEBUG) console.error(id, 'moves', moves.length, 'nodes', spent, 'global', globalSpent);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(MOVE_NAME).join(' ') + '\n');
});
