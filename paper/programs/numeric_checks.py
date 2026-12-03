"""Exact evaluation of the explicit numerical claims of the material new in version 5.0.0.
Run: python programs/numeric_checks.py   (Python 3 standard library only)."""

from fractions import Fraction as Fr
from decimal import Decimal, getcontext
from math import comb
getcontext().prec = 60
results = []

def check(name, ok):
    results.append((name, bool(ok)))

# 1. J_n lies in (log N + (A-2) log 2, log N + A log 2): from eps = N/(e^b+N-1) in (2^-A, 2^(1-A)).
#    Lower: e^b > N 2^(A-1) - N + 1 >= N 2^(A-2); upper: e^b < N 2^A - N + 1 < N 2^A.
ok = True
for N in range(2, 60):
    for A in range(2, 40):
        lo = N * 2 ** (A - 1) - N + 1
        hi = N * 2 ** A - N + 1
        ok &= lo >= N * 2 ** (A - 2) and hi < N * 2 ** A
check('J_n window bounds (integer form)', ok)

# 2. Address field [-11P/10, 21P/10) with P = 5*2^w has 2^(w+4) integers.
ok = True
for w in range(1, 64):
    P = 5 * 2 ** w
    lo, hi = Fr(-11 * P, 10), Fr(21 * P, 10)
    import math
    count = math.ceil(hi) - math.ceil(lo)
    ok &= count == 2 ** (w + 4)
check('address count 2^(w+4)', ok)

# 3. Toom constants: p* = 2^-100 < 1/(32*24^8) and 96 p* < 1/4.
ps = Fr(1, 2 ** 100)
check('p* below Toom threshold', ps < Fr(1, 32 * 24 ** 8))
check('96 p* < 1/4', 96 * ps < Fr(1, 4))
check('4*r*eps with r=24 equals 96 eps', 4 * 24 == 96)

# 4. Odds bound: tanh(2 atanh .52 + 2 atanh(.52*2/3)) < .99  <=>  ((1+x)/(1-x))^2((1+y)/(1-y))^2 < 199.
x = Fr(52, 100); y = x * 2 / 3
odds = ((1 + x) / (1 - x)) ** 2 * ((1 + y) / (1 - y)) ** 2
check('odds equal ((19/6)(101/49))^2', odds == (Fr(19, 6) * Fr(101, 49)) ** 2)
check('((19/6)(101/49))^2 < 199', odds < 199)
check('tanh<.99 iff exp(2A)<199', (Fr(199) - 1) / (Fr(199) + 1) == Fr(99, 100))

# 5. 1 < J_x/J_y < 2 on (0, 0.53]:  atanh t < 2 atanh(2t/3) iff t^2 < 3/4 (exact polynomial identity).
ok = True
for k in range(1, 531):
    t = Fr(k, 1000); u = 2 * t / 3
    lhs = (1 + t) / (1 - t); rhs = ((1 + u) / (1 - u)) ** 2
    ok &= (lhs < rhs) == (t * t < Fr(3, 4)) and lhs < rhs and u < t
    # identity: (1+t)(3-2t)^2 - (1-t)(3+2t)^2 = 8t^3 - 6t
    ok &= (1 + t) * (3 - 2 * t) ** 2 - (1 - t) * (3 + 2 * t) ** 2 == 8 * t ** 3 - 6 * t
check('1 < Jx/Jy < 2 on (0,0.53]', ok)

# 6. Nine field values in units 2J_y ordered as printed for every r in (1,2).
ok = True
for k in range(1, 100):
    r = 1 + Fr(k, 100)
    vals = sorted(a * r + b for a in (-1, 0, 1) for b in (-1, 0, 1))
    ok &= vals == [-r - 1, -r, Fr(-1), 1 - r, Fr(0), r - 1, Fr(1), r, r + 1]
check('nine field values order', ok)

# 7. Critical point on the path x=t, y=2t/3: x+y+xy = 1 exactly at t=1/2, increasing in t.
t = Fr(1, 2)
check('x+y+xy=1 at t=1/2', t + 2 * t / 3 + t * 2 * t / 3 == 1)
check('x+y+xy increasing on (0,1)', all((Fr(k + 1, 100) + Fr(2 * (k + 1), 300) + Fr(k + 1, 100) * Fr(2 * (k + 1), 300))
                                        > (Fr(k, 100) + Fr(2 * k, 300) + Fr(k, 100) * Fr(2 * k, 300)) for k in range(0, 99)))
# equivalence x+y+xy=1 <=> sinh2Jx sinh2Jy = 1 at the critical point: 4xy/((1-x^2)(1-y^2))
xx, yy = Fr(1, 2), Fr(1, 3)
check('sinh(2Jx)sinh(2Jy)=1 at t=1/2', 4 * xx * yy / ((1 - xx ** 2) * (1 - yy ** 2)) == 1)

# 8. Compression rate identity phi(e) = 1-(1-e) sum_{j<L}(ae)^j = (1-a) sum_{j=1}^{L-1} a^{j-1} e^j + a^{L-1} e^L.
ok = True
for L in range(1, 9):
    for nc in range(2, 7):
        a = 1 - Fr(1, nc)
        for k in range(0, 11):
            e = Fr(k, 10)
            left = 1 - (1 - e) * sum((a * e) ** j for j in range(L))
            right = (1 - a) * sum(a ** (j - 1) * e ** j for j in range(1, L)) + a ** (L - 1) * e ** L
            ok &= left == right
        coeffs = [(1 - a) * a ** (j - 1) for j in range(1, L)] + [a ** (L - 1)]
        ok &= sum(coeffs) == 1 and all(c >= 0 for c in coeffs)
check('compression identity and coefficients', ok)

# 9. Bernstein coefficient of p^j at index k in degree N is (k)_j/(N)_j.
def falling(n, j):
    out = 1
    for i in range(j):
        out *= (n - i)
    return out
ok = True
for N in range(1, 10):
    for j in range(0, N + 1):
        for kp in range(0, 7):
            p = Fr(kp, 6)
            s = sum(comb(N, k) * p ** k * (1 - p) ** (N - k) * Fr(falling(k, j), falling(N, j)) for k in range(N + 1))
            ok &= s == p ** j
check('Bernstein coefficients of monomials', ok)

# 10. Voter source: q = (1-s)/(1+s), s = sqrt(1-w^2), solves q = (w^2/4)(1+q)^2; and the selector identity
#     (1-q)/((1+q)(1+w)) = sqrt((1-w)/(1+w)).
ok = True
for k in range(1, 100):
    w = Decimal(k) / Decimal(100)
    s = (1 - w * w).sqrt()
    q = (1 - s) / (1 + s)
    ok &= abs(q - (w * w / 4) * (1 + q) ** 2) < Decimal(10) ** -50
    ok &= abs((1 - q) / ((1 + q) * (1 + w)) - ((1 - w) / (1 + w)).sqrt()) < Decimal(10) ** -50
    ok &= Decimal(0) < q < Decimal(1)
check('voter root and selector identity', ok)

# 11. Selector sign: A+B-sqrt(A^2+B^2) > 0 iff A>0 and B>0, and equals 2AB/(A+B+sqrt(A^2+B^2)).
ok = True
for A in [Decimal(v) / 7 for v in range(-20, 21)]:
    for B in [Decimal(v) / 5 for v in range(-20, 21)]:
        D = (A * A + B * B).sqrt()
        val = A + B - D
        ok &= (val > Decimal(10) ** -40) == (A > 0 and B > 0)
        if A + B + D != 0:
            ok &= abs(val - 2 * A * B / (A + B + D)) < Decimal(10) ** -40
check('selector sign identity', ok)

# 12. 1/(8T) gap: T^-1 sum (a_i - abar)^2 >= (a0-a1)^2/(2T) >= 1/(8T) when a0>=3/4, a1<=1/4.
import itertools
ok = True
grid = [Fr(k, 8) for k in range(9)]
for T in (2, 3, 4):
    for a in itertools.product(grid, repeat=T):
        if a[0] >= Fr(3, 4) and a[1] <= Fr(1, 4):
            abar = sum(a) / T
            gap = sum((ai - abar) ** 2 for ai in a) / T
            ok &= gap >= (a[0] - a[1]) ** 2 / (2 * T) >= Fr(1, 8 * T)
            # tau - sigma on C x C
            ok &= sum(ai * ai for ai in a) / T - abar ** 2 == gap
check('1/(8T) gap', ok)

# 13. Nondecay average (Lemma 15.2 as printed): |M|<=1 gives |Cov|<=1, so the average is at most
#     (2 rho + 1)^2 / L^2 + m^2 / 2, which is < m^2 once L > sqrt(2) (2 rho + 1) / m. Checked at
#     m = 1/4 (Theorem B) and m = 1/8 (Theorem B'), rho in (1, 5, 20), L = 2 (2 rho + 1) / m and larger,
#     and the bound fails at L = (2 rho + 1) / m, so the threshold is of the right order.
ok = True
for m in (Fr(1, 4), Fr(1, 8)):
    for rho in (1, 5, 20):
        for mult in (2, 3, 10):
            L = mult * (2 * rho + 1) * m.denominator
            ok &= Fr((2 * rho + 1) ** 2, L * L) + m * m / 2 < m * m
        L = (2 * rho + 1) * m.denominator
        ok &= not (Fr((2 * rho + 1) ** 2, L * L) + m * m / 2 < m * m)
check('nondecay averaging inequality', ok)

for name, ok in results:
    print(('holds: ' if ok else 'does not hold: ') + name)
n_pass = sum(ok for _, ok in results)
print(f'{n_pass} of {len(results)} claims hold')
raise SystemExit(0 if results and n_pass == len(results) else 1)
