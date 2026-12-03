// Literal binding. Every symbolic literal the private listing reads is computed from its formula in
// Table L (literal-table.mjs) and compared with the values the SUBJECT ITSELF emits on the path rule.mjs uses:
// layout.mjs geometry(clock,W), program.mjs literal(x,g) on every pool expression, and private.mjs table(g) row by row.
// It also compares rule.mjs `listed` with the printed tuple. No hash, snapshot, saved output or regenerated baseline
// is consulted. Usage: node literals.mjs [clean | - <subject folder>] (default: the archived subject).
// Exit 0 agreement, 3 a difference.
import fs from 'node:fs';
import crypto from 'node:crypto';
import {supp, archive, here, useSubject, asDir, fromHex, resolved} from './subject-loader.mjs';
import {NAMES, formulas, poolValue, native, symbolic, printedValues, publicInputs} from './literal-table.mjs';
import {g as fixtureG, W as fixtureW} from './fixtures.mjs';
const [id = 'clean', source] = process.argv.slice(2);
const edit = null;
const use = useSubject(source ? asDir(source) : archive, false, edit);
const layout = await use('layout.mjs'), program = await use('program.mjs'), priv = await use('private.mjs');
const {listed} = await use('rule.mjs');
const {makeClock} = await import(new URL('native-machine.mjs', supp));
const pub = await publicInputs(supp);
class Difference extends Error {}
let comparisons = 0;
const same = (label, actual, expected) => {
  comparisons++;
  if (actual !== expected) throw new Difference(label + ' expected ' + expected + ' observed ' + actual);
};
const key = x => JSON.stringify(x);
// The pool: every array operand of the listing. Clean: the archived bytes (p.hex with literals.json). Otherwise
// the given subject's own generated rows (what rule.mjs would quote).
const listingRows = id === 'clean' ? fromHex() : program.build().rows;
const pool = [...new Map(listingRows.filter(([, a]) => Array.isArray(a)).map(([, a]) => [key(a), a])).values()];
const poolNames = new Set(pool.filter(x => x[0] === 'geo' || x[0] === 'multiple').map(x => x[1]));
const out = [];
try {
  if (poolNames.size !== 25 || ![...poolNames].every(n => NAMES.includes(n)))
    throw new Difference('pool names ' + [...poolNames].sort().join(',') + ' are not the 25 names of Table L');

  // ---------------------------------------------------------------- native points: fixture and production family
  const fixtureToy = {q: 4n, A: 8n, B: 2n, v: 8n, J0: 2n, evaluatorSteps: 123n};
  const points = [{label: 'fixture', w: 12n, toy: fixtureToy, W: fixtureW}];
  const family = [];
  for (let w = 9n; w <= 300n; w++) family.push(w);
  family.push(512n, 1024n, 2048n, 4096n);
  for (const W of [48n, 2n ** 36n]) for (const w of family) points.push({label: 'w=' + w + ',W=' + W, w, toy: {}, W});
  let used = 0, skipped = 0, rowsChecked = 0;
  for (const pt of points) {
    const R = native(pt.w), {values, clock: mine} = formulas(R, pt.w, pt.W, pt.toy, pub);
    // Admissible geometry only: both bodies with their two pads fit inside one fifth (P_0 >= J+2 and P_0 >= L+2).
    if (pt.label !== 'fixture' && (values.P0 < values.J + 2n || values.P0 < values.L + 2n)) {skipped++; continue}
    used++;
    const clock = makeClock(pt.w, pt.toy);
    for (const n of ['P0', 'P', 'T', 'M', 'H0', 'd0', 'sc', 'C', 'evaluatorSteps'])
      if (clock[n] !== mine[n]) throw Error('Table L misstates the public clock: ' + pt.label + ' ' + n);
    const geo = layout.geometry(clock, pt.W);
    for (const n of NAMES) same(pt.label + '/geometry/' + n, geo[n], values[n]);
    const bigW = pt.W > 4096n;
    for (const x of pool) {
      if (x[0] === 'highBit' && bigW) continue;               // 2^(W-1) at W = 2^36 exceeds the host; see below
      same(pt.label + '/literal/' + key(x), program.literal(x, geo), poolValue(R, values, pt.W, x));
    }
    if (!bigW) {                                              // the production path: private.mjs table(g)
      const t = priv.table(geo);
      priv.code.rows.forEach(([op, arg], i) => {
        same(pt.label + '/table/' + i + '/op', t[i][0], BigInt(op));
        same(pt.label + '/table/' + i + '/' + key(arg), t[i][1], poolValue(R, values, pt.W, arg));
        rowsChecked++;
      });
    }
    if (pt.label === 'fixture') {                             // the certificate's own substitute geometry and resolver
      for (const n of NAMES) if (fixtureG[n] !== values[n]) throw Error('fixtures.mjs g differs from Table L at ' + n);
      const archived = fromHex(), res = resolved(archived, fixtureG);
      archived.forEach(([, a], i) => {if (res[i][1] !== poolValue(R, values, pt.W, a)) throw Error('resolved() row ' + i)});
    }
  }
  out.push('Native: ' + used + ' points (the fixture and ' + (used - 1) + ' admissible production-schedule clocks, w = 9..300 and ' +
    'w = 512, 1024, 2048, 4096, W = 48 and 2^36; ' + skipped + ' inadmissible points skipped), subject geometry() on all 25 names, literal() on all ' +
    pool.length + ' pool expressions (highBit at W = 48 only), table(g) on ' + rowsChecked + ' rows.');
  out.push('Fixture: the certificate\'s own g (fixtures.mjs) and resolver equal Table L on all 25 names and all archived rows.');

  // ---------------------------------------------------------------- production tuple w = 10^10, W = 2^36 (symbolic)
  const w = 10n ** 10n, W = 2n ** 36n, Sym = symbolic(w);
  const {values: prod} = formulas(Sym, w, W, {}, pub);
  const printed = printedValues(Sym);
  for (const n of NAMES) {
    const p = printed.values[n] ?? prod.T;                    // size_T = T
    if (!Sym.eq(prod[n], p)) throw Error('printed value of ' + n + ' differs from its formula at the tuple');
  }
  for (const x of pool) poolValue(Sym, prod, W, x);           // every pool expression is defined at the tuple
  const canon = NAMES.map(n => n + '=' + ['a', 'b', 'c', 'den'].map(f => String(prod[n][f])).join(',')).join(';');
  out.push('Production (w = 10^10, W = 2^36): all 25 formulas evaluated exactly in the form (a 3^w + b 2^w + c)/den and equal to ' +
    'the printed closed forms of Table L; r1 = 7*2^w mod 10^40 = ' + printed.r1 + ', r2 = 3^w mod 10^20 = ' + printed.r2 +
    ', len_T = ' + Sym.show(prod.len_T) + ', J = ' + Sym.show(prod.J) + ', len_counter = ' + Sym.show(prod.len_counter) +
    ', pStart = u - ' + Sym.show(Sym.sub(prod.u, prod.pStart)) + ', sStart = u - ' + Sym.show(Sym.sub(prod.u, prod.sStart)) +
    '; canonical components sha256 ' + crypto.createHash('sha256').update(canon).digest('hex') + '.');

  // Symbolic engine against exact arithmetic, with materialization disabled (interval and power-of-two methods only).
  let symChecks = 0;
  for (const ws of [1201n, 2003n, 4099n, 8009n]) for (const Ws of [48n, 2n ** 36n]) {
    const S0 = symbolic(ws, {materialize: 0n}), a = formulas(S0, ws, Ws, {}, pub).values, b = formulas(native(ws), ws, Ws, {}, pub).values;
    for (const n of NAMES) {
      const x = a[n], v = (x.a * 3n ** ws + x.b * 2n ** ws + x.c);
      if (v % x.den !== 0n || v / x.den !== b[n]) throw Error('symbolic engine differs from exact arithmetic at w=' + ws + ' ' + n);
      symChecks++;
    }
  }
  out.push('Symbolic engine: ' + symChecks + ' exact agreements with BigInt arithmetic at w = 1201, 2003, 4099, 8009 ' +
    '(W = 48 and 2^36), with materialization disabled.');

  // ---------------------------------------------------------------- the production tuple of rule.mjs
  const tuple = {w: 10n ** 10n, n0: 10n ** 6n, bh: 1000100n, vh: 1000100n, sh: 4000101n, mh: 1280137602001n,
    word: 1280137602005n, W: 2n ** 36n, k: 64016881052n};
  for (const [n, v] of Object.entries(tuple)) same('listed/' + n, BigInt(listed[n]), v);
  same('listed/word = mh+4', BigInt(listed.word), BigInt(listed.mh) + 4n);
  same('listed/k = M_l + 10(b_h+5) + 2', BigInt(listed.k), 64006880000n + 10n * (BigInt(listed.bh) + 5n) + 2n);
  same('listed/W = Table L W', BigInt(listed.W), W);
  out.push('rule.mjs listed equals the printed tuple (w, n0, b_h, v_h, s_h, m_h, l_0 = m_h+4, W = 2^36, k = M_l+10(b_h+5)+2).');
  out.push('Not executed: the subject\'s geometry() and literal() at w = 10^10 itself (P_0 = 2^(10^10) and 2^(W-1) exceed the ' +
    'host\'s 2^30-bit BigInt limit); there the binding is the line-by-line reading of geometry() and literal() against Table L ' +
    '(PRIVATE-PROGRAM.md, "The code against Table L"), with the family above as corroboration.');
  console.log([id, 'agree', comparisons].join('\t'));
  for (const l of out) console.log(l);
} catch (e) {
  if (!(e instanceof Difference)) throw e;
  console.log([id, 'DIFFERENCE', comparisons, e.message].join('\t'));
  process.exitCode = 3;
}
