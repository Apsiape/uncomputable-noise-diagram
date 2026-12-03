// Table L of PRIVATE-PROGRAM.md as code: every symbolic literal the private listing reads, with its formula in the
// paper's parameters. Nothing here imports the subject (layout.mjs, program.mjs, private.mjs, rule.mjs) or the
// certificate's fixture geometry. Public inputs: the paper's clock definitions (supplement TUPLE.md, Section 3.1),
// the public packet layout LISTINGS/serializer.json, the row count of LISTINGS/compact-evaluator.json and the flags
// domain of typed-tape.mjs. Each formula is written once and evaluated by two arithmetic backends:
//   native(w)    exact BigInt arithmetic, for every w whose powers fit in memory (fixture and family points);
//   symbolic(w)  exact integers of the form (a*3^w + b*2^w + c)/den with BigInt a, b, c, den, for w = 10^10.
// Floors use residues computed by modular exponentiation; bit lengths of 3^w-dominated values use a rigorous
// interval for log2 3 (atanh series with explicit floor/ceil bounds and tail bound).
import fs from 'node:fs';

// ---------------------------------------------------------------------------------------------- public inputs
export async function publicInputs(supp) {
  const serializer = JSON.parse(fs.readFileSync(new URL('LISTINGS/serializer.json', supp)));
  const evaluator = JSON.parse(fs.readFileSync(new URL('LISTINGS/compact-evaluator.json', supp)));
  const {ISA} = await import(new URL('typed-tape.mjs', supp));
  const S = BigInt(serializer.wordTape.words.length);       // S = 8 tape words
  if (!/K=9 parameter words/.test(serializer.wordTape.choice)) throw Error('parameter word count changed');
  return {serializer, R: BigInt(evaluator.rows.length), F: BigInt(ISA.flagsDomain), S, K: 9n};
}

// The 25 symbolic names of the listing's literal pool, in the order of Table L.
export const NAMES = ['u', 'W', 'P', 'P0', 'T', 'piBias', 'L', 'J', 'pStart', 'sStart', 'd0', 'H0', 'C', 'rep0',
  'len_T', 'size_T', 'len_Prange', 'size_Prange', 'len_Q', 'size_Q', 'len_F', 'size_F', 'len_counter',
  'size_counter', 'evaluatorSteps'];

// Field counts of the private file (PRIVATE-PROGRAM.md section 4): 35 tokens, 55 fixed bits, four W-bit words,
// after X.h is broadcast separately. L = 35 + 55 + 4W.
const PRIVATE_TOKENS = 35n, PRIVATE_BITS = 55n, PRIVATE_WORDS = 4n;

// ---------------------------------------------------------------------------------------------- the formulas
// R: arithmetic backend. w: BigInt. W: BigInt private word width. toy: the same optional overrides as the public
// makeClock (q, A, B, v, d, P0, J0, evaluatorSteps), used only for the certificate's shortened fixture clock.
export function formulas(R, w, W, toy, pub) {
  const k = R.k, add = R.add, sub = R.sub, mul = R.mul, fdiv = R.fdiv;
  const q = k(toy.q ?? w * w), A = k(toy.A ?? w ** 3n), v = k(toy.v ?? w ** 4n), d = k(toy.d ?? 4n * w + 8n);
  const P0 = toy.P0 !== undefined ? k(toy.P0) : R.X();                       // P_0 = 2^w
  const P = mul(k(5n), P0), M = mul(k(128n), d), H0 = add(mul(k(2n), q), k(2n));
  const d0 = mul(add(mul(k(2n), A), k(4n)), H0);                             // d_0 = (2A+4) H_0
  const G = fdiv(mul(k(7n), P), mul(k(5n), v));                              // G = floor(7P/(5v))
  const J0 = toy.J0 !== undefined ? k(toy.J0) : fdiv(R.Y(), q);              // J_0 = floor(3^w/q)
  const E = k(toy.evaluatorSteps ?? w ** 64n);                               // w^64 EVAL ticks
  const C = add(mul(k(64n), P0), E);                                         // C_rep = 64 P_0 + w^64
  const w6 = k(w ** 6n);
  const shrinkEnd = add(add(mul(mul(k(3n), v), G), mul(q, J0)), mul(mul(k(4n), P), q)); // 3vG + qJ_0 + 4Pq
  const sc = mul(d0, shrinkEnd);                                             // s_c
  const T = mul(d0, add(add(add(add(shrinkEnd, mul(k(3n), C)), mul(k(2n), P)), mul(k(8n), w6)), k(10n)));
  const one = k(1n);
  // Public bounded-scalar cardinalities (LISTINGS/serializer.json "size"); Q = R+2 head marks, F = flags domain.
  const size = {T, Prange: mul(k(16n), P0), Q: k(pub.R + 2n), F: k(pub.F), bit: k(2n), counter: add(M, one)};
  const len = Object.fromEntries(Object.entries(size).map(([n, s]) => [n, R.bitlen(sub(s, one))]));
  // J: the public body length, 1 + sum over the serializer's 22 fields of count * width, where a scalar has width
  // bitlength(size-1), a word 2 and a letter 5.
  const sizeKey = {'T': 'T', '16*P0': 'Prange', '2': 'bit', 'Q': 'Q', 'F': 'F', 'M+1': 'counter'};
  let J = k(1n);
  for (const f of pub.serializer.fields) {
    const count = f.repeat === 'S' ? pub.S : f.repeat === 'K' ? pub.K : BigInt(f.repeat ?? 1);
    const width = f.type === 'scalar' ? len[sizeKey[f.size]] : k(f.type === 'word' ? 2n : 5n);
    J = add(J, mul(k(count), width));
  }
  const Wk = k(W), L = add(add(k(PRIVATE_TOKENS), k(PRIVATE_BITS)), mul(k(PRIVATE_WORDS), Wk));
  const u = fdiv(P, k(2n));                                                 // u = P/2, anchor of fifth 2
  const firstPi = pub.serializer.fields.find(f => f.name === 'pi').first;   // "-11*P/10": the public address bias
  if (firstPi !== '-11*P/10') throw Error('serializer address bias changed: ' + firstPi);
  const piBias = fdiv(mul(k(11n), P), k(10n));
  const pStart = add(mul(k(2n), P0), fdiv(sub(P0, J), k(2n)));             // p_* = 2P_0 + floor((P_0-J)/2)
  const sStart = add(mul(k(2n), P0), fdiv(sub(P0, L), k(2n)));             // s_* = 2P_0 + floor((P_0-L)/2)
  const rep0 = add(fdiv(sc, d0), mul(k(4n), w6));                            // b_0 = s_c/d_0 + 4w^6
  const values = {u, W: Wk, P, P0, T, piBias, L, J, pStart, sStart, d0, H0, C, rep0, evaluatorSteps: E};
  for (const n of ['T', 'Prange', 'Q', 'F', 'counter']) {values['len_' + n] = len[n]; values['size_' + n] = size[n]}
  const clock = {P0, P, T, M, H0, d0, sc, C, evaluatorSteps: E};
  return {values, clock};
}

// Value of one pool expression of the listing (literals.json): ['slot',i], ['geo',name], ['repDelta',i],
// ['multiple',name,m], ['highBit'].
export function poolValue(R, values, W, x) {
  if (!Array.isArray(x)) return R.k(BigInt(x));
  const [kind, a, b] = x;
  switch (kind) {
    case 'slot': return R.add(values.u, R.k(BigInt(a)));                    // work cell u+i, 1 <= i <= 605
    case 'geo': if (!(a in values)) throw Error('name outside Table L: ' + a); return values[a];
    case 'repDelta': return R.mul(R.k(BigInt(a)), R.add(values.C, values.P)); // b_i - b_0 = i(C+P)
    case 'multiple': if (!(a in values)) throw Error('name outside Table L: ' + a);
      return R.mul(values[a], R.k(BigInt(b)));                              // span lengths m P_0 and w^64
    case 'highBit': return R.pow2(W - 1n);                                  // 2^(W-1), the division bit test
    default: throw Error('pool expression outside Table L: ' + JSON.stringify(x));
  }
}

// ---------------------------------------------------------------------------------------------- native backend
export function native(w) {
  const k = n => BigInt(n);
  return {
    kind: 'native', k, X: () => 2n ** w, Y: () => 3n ** w, pow2: e => 1n << e,
    add: (a, b) => a + b, sub: (a, b) => a - b, mul: (a, b) => a * b,
    fdiv: (a, b) => {if (b <= 0n) throw Error('divisor'); const q = a / b; return a % b !== 0n && a < 0n ? q - 1n : q},
    bitlen: x => {if (x < 1n) throw Error('bit length of a value below 1'); return BigInt(x.toString(2).length)},
    eq: (a, b) => a === b, show: a => String(a),
  };
}

// ---------------------------------------------------------------------------------------------- symbolic backend
const abs = x => x < 0n ? -x : x;
const gcd = (a, b) => {a = abs(a); b = abs(b); while (b) [a, b] = [b, a % b]; return a};
const blen = x => x === 0n ? 0n : BigInt(abs(x).toString(2).length);
const mod = (x, m) => ((x % m) + m) % m;
function modpow(base, e, m) {let r = 1n % m, b = mod(base, m); while (e > 0n) {if (e & 1n) r = r * b % m; b = b * b % m; e >>= 1n} return r}

// Rigorous fixed-point intervals. A real r is represented by [lo, hi] with lo <= r*2^PREC <= hi.
const PREC = 384n, ONE = 1n << PREC;
const cdiv = (a, b) => -((-a) / b);                        // ceil for b > 0, any sign of a
// atanh(n/m) for 0 <= n/m <= 1/3: lower and upper bounds of 2^PREC * sum z^(2j+1)/(2j+1).
function atanhInterval(n, m) {
  if (!(n >= 0n && 3n * n <= m)) throw Error('atanh argument outside [0,1/3]');
  let lo = 0n, hi = 0n;
  let pl = n * ONE / m, ph = cdiv(n * ONE, m);             // floor and ceil of z*2^PREC
  const z2l = n * n * ONE / (m * m), z2h = cdiv(n * n * ONE, m * m);
  for (let j = 0n; j < 400n; j++) {
    lo += pl / (2n * j + 1n); hi += cdiv(ph, 2n * j + 1n);
    pl = pl * z2l / ONE; ph = cdiv(ph * z2h, ONE);
  }
  hi += cdiv(9n * ph, 8n);                                 // tail sum_{j>=400} z^(2j+1)/(2j+1) <= z^801 * 9/8
  return [lo, hi + 1n];
}
const LN2 = (() => {const [l, h] = atanhInterval(1n, 3n); return [2n * l, 2n * h]})();
// log2(p/q) for positive integers.
export function log2Interval(p, q) {
  if (p <= 0n || q <= 0n) throw Error('log2 of a nonpositive value');
  let e = blen(p) - blen(q);                               // p/q = 2^e * mant, mant in [1/2, 2)
  let num = e >= 0n ? p : p << -e, den = e >= 0n ? q << e : q;
  if (num < den) {e -= 1n; num <<= 1n}                     // now den <= num < 2 den
  const [al, ah] = atanhInterval(num - den, num + den);    // ln(mant) = 2 atanh((mant-1)/(mant+1))
  const lnl = 2n * al, lnh = 2n * ah;
  const fl = lnl * ONE / LN2[1], fh = cdiv(lnh * ONE, LN2[0]);
  return [e * ONE + fl, e * ONE + fh + 1n];
}
export const LOG2_3 = log2Interval(3n, 1n);

// Symbolic integers (a*3^w + b*2^w + c)/den.
export function symbolic(w, {materialize = 100000n} = {}) {
  const S = (a, b, c, den = 1n) => {
    if (den < 0n) {a = -a; b = -b; c = -c; den = -den}
    const g = gcd(gcd(gcd(a, b), c), den) || 1n;
    return {a: a / g, b: b / g, c: c / g, den: den / g};
  };
  const isConst = x => x.a === 0n && x.b === 0n;
  const value = x => {                                      // exact BigInt, only when w is small enough
    if (isConst(x)) {if (x.c % x.den) throw Error('nonintegral'); return x.c / x.den}
    if (w > materialize) throw Error('value not materializable at this w');
    const n = x.a * 3n ** w + x.b * 2n ** w + x.c; if (n % x.den) throw Error('nonintegral'); return n / x.den;
  };
  const residue = (x, m) => {                               // x mod m for an integral symbolic x and integer m > 0
    const M = m * x.den;
    const n = mod(x.a * modpow(3n, w, M) + x.b * modpow(2n, w, M) + x.c, M);
    if (n % x.den) throw Error('symbolic value is not an integer');
    return n / x.den;
  };
  // Bit length by exact comparison with powers of two, or by the log2 interval when 3^w dominates.
  function bitlen(x) {
    if (isConst(x)) {const v = value(x); if (v < 1n) throw Error('bit length below 1'); return blen(v)}
    if (x.a !== 0n) {
      if (x.a < 0n) throw Error('negative leading coefficient');
      // log2 x = w log2 3 + log2(a/den) + log2(1+delta), delta = (b 2^w + c)/(a 3^w).
      const logw = [w * LOG2_3[0], w * LOG2_3[1]];
      const la = log2Interval(x.a, x.den);
      const m = (blen(x.a) - 1n) + logw[0] / ONE - ((blen(x.b) + w > blen(x.c) ? blen(x.b) + w : blen(x.c)) + 1n);
      if (m >= 3n) {                                        // |delta| <= 2^-m, |log2(1+delta)| <= 2^(2-m)
        const slack = m >= PREC + 2n ? 1n : 1n << (PREC - m + 2n);
        const lo = logw[0] + la[0] - slack, hi = logw[1] + la[1] + slack;
        if (lo / ONE === hi / ONE && lo > 0n) return lo / ONE + 1n;
      }
      if (w <= materialize) return blen(value(x));
      throw Error('bit length undecided by the interval');
    }
    // a = 0, b != 0: x = (b 2^w + c)/den. Compare with 2^k = 2^(k-w) 2^w exactly when |c| < 2^w <= 2^k.
    if (x.b > 0n && blen(x.c) < w) {
      const atLeast = kk => {                               // x >= 2^kk ?
        const lead = x.b - (x.den << (kk - w));
        return lead !== 0n ? lead > 0n : x.c >= 0n;
      };
      let kk = w + blen(x.b) - blen(x.den) - 2n;
      if (kk < w) kk = w;
      if (!atLeast(kk)) {if (w <= materialize) return blen(value(x)); throw Error('bit length below estimate')}
      while (atLeast(kk + 1n)) kk++;
      return kk + 1n;
    }
    if (w <= materialize) return blen(value(x));
    throw Error('bit length undecided');
  }
  return {
    kind: 'symbolic', w, S, value, residue, isConst,
    k: n => S(0n, 0n, BigInt(n)), X: () => S(0n, 1n, 0n), Y: () => S(1n, 0n, 0n),
    pow2: e => ({highBit: e}),                              // 2^e kept as an exponent (2^(W-1) at W = 2^36)
    add: (x, y) => S(x.a * y.den + y.a * x.den, x.b * y.den + y.b * x.den, x.c * y.den + y.c * x.den, x.den * y.den),
    sub: (x, y) => S(x.a * y.den - y.a * x.den, x.b * y.den - y.b * x.den, x.c * y.den - y.c * x.den, x.den * y.den),
    mul: (x, y) => {
      if (!isConst(y)) [x, y] = [y, x];
      if (!isConst(y)) throw Error('product of two nonconstant symbolic values');
      return S(x.a * y.c, x.b * y.c, x.c * y.c, x.den * y.den);
    },
    fdiv: (x, y) => {
      if (!isConst(y) || y.den !== 1n || y.c <= 0n) throw Error('symbolic floor needs a positive integer divisor');
      const r = residue(x, y.c);                            // floor(x/m) = (x - (x mod m))/m
      return S(x.a, x.b, x.c - r * x.den, x.den * y.c);
    },
    bitlen: x => S(0n, 0n, bitlen(x)),
    eq: (x, y) => x.highBit !== undefined || y.highBit !== undefined ? x.highBit === y.highBit :
      x.a === y.a && x.b === y.b && x.c === y.c && x.den === y.den,
    show: x => x.highBit !== undefined ? '2^' + x.highBit :
      isConst(x) ? String(value(x)) : `(${x.a}*3^w + ${x.b}*2^w + ${x.c})/${x.den}`,
  };
}

// ---------------------------------------------------------------------------------------------- printed values
// The closed forms printed in the value column of Table L, transcribed as code: X = 2^w, Y = 3^w,
// r1 = 7*2^w mod 10^40 (so 3vG = 21*2^w - 3 r1), r2 = 3^w mod 10^20 (so qJ_0 = 3^w - r2). literals.mjs asserts that
// each equals the corresponding formula above evaluated symbolically at w = 10^10, W = 2^36.
export function printedValues(Sym) {
  const w = 10n ** 10n, W = 2n ** 36n;
  if (Sym.w !== w) throw Error('printed values are for w = 10^10');
  const r1 = Sym.residue(Sym.mul(Sym.k(7n), Sym.X()), 10n ** 40n), r2 = Sym.residue(Sym.Y(), 10n ** 20n);
  const X = Sym.X(), Y = Sym.Y(), k = Sym.k, add = Sym.add, mul = Sym.mul, sub = Sym.sub;
  const d0 = 4n * 10n ** 50n + 4n * 10n ** 30n + 8n * 10n ** 20n + 8n;
  const lenT = 15849625176n, a = 43n, J = lenT + w + 229n;        // J = len_T + w + 143 + 2 len_counter
  const u = Sym.S(0n, 5n, 0n, 2n);                                 // 5 * 2^(w-1)
  return {
    r1, r2,
    values: {
      u, W: k(W), P: mul(k(5n), X), P0: X,
      T: mul(k(d0), add(add(Y, mul(k(2n * 10n ** 21n + 223n), X)), k(3n * 10n ** 640n + 8n * 10n ** 60n + 10n - 3n * r1 - r2))),
      piBias: Sym.S(0n, 11n, 0n, 2n), L: k(4n * W + 90n), J: k(J),
      pStart: sub(u, k((J + 1n) / 2n)), sStart: sub(u, k(2n * W + 45n)),
      d0: k(d0), H0: k(2n * 10n ** 20n + 2n), C: add(mul(k(64n), X), k(10n ** 640n)),
      rep0: add(add(Y, mul(k(2n * 10n ** 21n + 21n), X)), k(4n * 10n ** 60n - 3n * r1 - r2)),
      len_T: k(lenT), size_T: null /* = T */, len_Prange: k(w + 4n), size_Prange: mul(k(16n), X),
      len_Q: k(16n), size_Q: k(44392n), len_F: k(14n), size_F: k(10368n), len_counter: k(a),
      size_counter: k(512n * w + 1025n), evaluatorSteps: k(10n ** 640n),
    },
  };
}
