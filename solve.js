// A faster drop-in for makefun-diff 1.0.0.
//
// The same patch, the same edit script, less work: every line is interned to
// a small integer once per case, so the search compares integers instead of
// strings; the greedy search keeps each diagonal's furthest point in
// integer vectors instead of a fresh linked path object per step, and the
// script is recovered by walking those vectors backwards under the same
// rule (the deletion when both candidates reach one point, no diagonal
// pruned, every run of equal lines followed as far as it goes). The patch
// is then rendered from the script by the same hunk rule as the reference.

/** The kinds of run in an edit script. */
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A diagonal with no path: below every real furthest point (-1 at least). */
const NONE = -2;

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/**
 * A text's lines, each with its "\n" (the last one without, when the text
 * does not end in one), interned to small integer ids shared by both texts.
 * lines collects the line strings, out their ids.
 */
function tokenize(text, ids, lines, out) {
  let start = 0;
  while (true) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) break;
    const line = text.slice(start, nl + 1);
    lines.push(line);
    let id = ids.get(line);
    if (id === undefined) {
      id = ids.size;
      ids.set(line, id);
    }
    out.push(id);
    start = nl + 1;
  }
  if (start < text.length) {
    const line = text.slice(start);
    lines.push(line);
    let id = ids.get(line);
    if (id === undefined) {
      id = ids.size;
      ids.set(line, id);
    }
    out.push(id);
  }
}

/**
 * The edit script of A into B as runs [{ kind, count }], in order: the
 * reference's greedy search over the diagonals, its deletion-on-ties rule,
 * its snakes, and its first-path-to-both-ends stop, recovered by walking
 * the per-d furthest-point vectors backwards.
 */
function editRuns(A, B) {
  const N = A.length;
  const M = B.length;
  const Vs = [];
  // d = 0: the snake from (-1, -1) on diagonal 0.
  let x = -1;
  let y = -1;
  while (x + 1 < N && y + 1 < M && A[x + 1] === B[y + 1]) {
    x++;
    y++;
  }
  const v0 = new Int32Array(1);
  v0[0] = x;
  Vs.push(v0);
  if (x + 1 >= N && y + 1 >= M) {
    return x >= 0 ? [{ kind: KEEP, count: x + 1 }] : [];
  }
  const maxD = N + M;
  let D = -1;
  let kFinal = 0;
  for (let d = 1; d <= maxD; d++) {
    const v = new Int32Array(2 * d + 1);
    const prev = Vs[d - 1];
    const plen = prev.length;
    let done = false;
    for (let k = -d; k <= d; k += 2) {
      const idx = k + d;
      const rmIdx = idx - 2;
      const adIdx = idx;
      const rmX = rmIdx >= 0 && rmIdx < plen ? prev[rmIdx] : NONE;
      const adX = adIdx >= 0 && adIdx < plen ? prev[adIdx] : NONE;
      const canRemove = rmX !== NONE && rmX + 1 < N;
      const canAdd = adX !== NONE && adX - k < M;
      if (!canRemove && !canAdd) {
        v[idx] = NONE;
        continue;
      }
      let nx;
      if (canRemove && (!canAdd || rmX + 1 >= adX)) nx = rmX + 1;
      else nx = adX;
      let ny = nx - k;
      while (nx + 1 < N && ny + 1 < M && A[nx + 1] === B[ny + 1]) {
        nx++;
        ny++;
      }
      v[idx] = nx;
      if (nx + 1 >= N && ny + 1 >= M) {
        D = d;
        kFinal = k;
        done = true;
        break;
      }
    }
    Vs.push(v);
    if (done) break;
  }
  if (D === -1) throw new Error('makefun-diff: the search ended without reaching both ends');
  // Walk the vectors backwards, re-applying the same choice rule at each step.
  const rev = [];
  let k = kFinal;
  x = Vs[D][kFinal + D];
  for (let d = D; d >= 1; d--) {
    const prev = Vs[d - 1];
    const plen = prev.length;
    const rmIdx = k + d - 2;
    const adIdx = k + d;
    const rmX = rmIdx >= 0 && rmIdx < plen ? prev[rmIdx] : NONE;
    const adX = adIdx >= 0 && adIdx < plen ? prev[adIdx] : NONE;
    const canRemove = rmX !== NONE && rmX + 1 < N;
    const canAdd = adX !== NONE && adX - k < M;
    if (!canRemove && !canAdd) throw new Error('makefun-diff: the search ended without reaching both ends');
    let x0;
    let del;
    if (canRemove && (!canAdd || rmX + 1 >= adX)) {
      x0 = rmX + 1;
      del = true;
    } else {
      x0 = adX;
      del = false;
    }
    const snake = x - x0;
    if (snake > 0) rev.push({ kind: KEEP, count: snake });
    rev.push({ kind: del ? DELETE : INSERT, count: 1 });
    if (del) {
      k = k - 1;
      x = rmX;
    } else {
      k = k + 1;
      x = adX;
    }
  }
  if (x >= 0) rev.push({ kind: KEEP, count: x + 1 });
  rev.reverse();
  // Merge runs of one kind the walk split apart.
  const runs = [];
  for (const r of rev) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input: its patch of { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const ids = new Map();
  const aLines = [];
  const aIds = [];
  const bLines = [];
  const bIds = [];
  tokenize(input.old, ids, aLines, aIds);
  tokenize(input.new, ids, bLines, bIds);
  const A = Int32Array.from(aIds);
  const B = Int32Array.from(bIds);
  const n = A.length;
  const m = B.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  const mid = editRuns(A.subarray(prefix, n - suffix), B.subarray(prefix, m - suffix));
  for (const r of mid) runs.push(r);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', aLines[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', aLines[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', bLines[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', aLines[at]));
  }
  return out.join('');
}
