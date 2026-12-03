"""Protected footprint of the organization induction (Appendix B.3, Table 'footprint').

Recomputes the last column of the table from the declared stencils, in exact rational arithmetic
(Python 3 standard library only).  Run:  python programs/footprint.py

Units are rank-j owner units: one owner width P^j and one owner period T^j.  Each item has a
reference tile [0,1) x [0,1) (home 0, work period 0, as fixed in the table).  An extent
(L, R, E, F) describes the region [-L, 1+R) x [-E, 1+F).  'direct' bounds every child-level read
the item makes itself; each call (callee, dx range, dt range) places the reference tile of the
callee at offsets dx in [dx_lo, dx_hi], dt in [dt_lo, dt_hi].  The footprint is

    foot(X) = direct(X)  joined with  (offset + foot(callee))  over all calls of X,

i.e. L = max(L_direct, max(-dx_lo + L_callee)), R = max(R_direct, max(dx_hi + R_callee)),
E = max(E_direct, max(-dt_lo + E_callee)), F = max(F_direct, max(dt_hi + F_callee)).
The call relation is acyclic; the script computes and prints a topological order, the
longest dependency path and every footprint, and compares the protected query with the budgets
608 owner widths and 228 owner periods (Lemma 9.5) after adding the lower collars (< 1 unit) and
one unit of shifted-grid rounding.
"""

from fractions import Fraction as Fr

# item: (lemma(s), direct (L, R, E, F), [(callee, (dx_lo, dx_hi), (dt_lo, dt_hi)), ...])
ITEMS = {
    'OBS':  ('Def. 5.2', (0, 0, 0, 0), []),
    'REL':  ('5.6-5.9', (2, 2, 1, 1), []),
    'SEED': ('5.10, 5.7 paired', (3, 3, 0, 0), [('REL', (-3, 3), (0, 0))]),
    'CW':   ('5.11 clean centre', (1, 1, 0, 0), [('REL', (-1, 1), (0, 0))]),
    'GW':   ('5.11 affected centre', (1, 1, 0, 0),
             [('CW', (-1, 1), (-1, -1)), ('REL', (-1, 1), (0, 0)), ('SEED', (0, 0), (0, 0))]),
    'SI':   ('5.11 strong issue', (1, 1, 0, 1),
             [('GW', (-1, 1), (-1, -1)), ('REL', (-1, 1), (0, 0)), ('SEED', (0, 0), (0, 0))]),
    'CL':   ('5.12', (0, 0, 0, 0), [('SI', (0, 0), (-1, -1))]),
    'SRC':  ('5.13', (2, 2, 1, 0),
             [('SI', (0, 0), (-1, -1)), ('REL', (0, 0), (-1, -1)), ('REL', (0, 0), (0, 0))]),
    'THIN': ('5.15 thin trace', (1, 1, 0, 0), [('REL', (0, 0), (0, 0))]),
    'WIDE': ('5.16', (2, 2, 0, 0), [('SRC', (-2, 2), (0, 0)), ('THIN', (0, 0), (0, 0))]),
    'DEN':  ('5.14, 5.15 density', (2, 2, 0, 1),
             [('SRC', (-2, 2), (0, 0)), ('REL', (0, 0), (0, 0)), ('SI', (0, 0), (0, 0)),
              ('SRC', (0, 0), (1, 1))]),
    'INH':  ('5.17', (2, 2, 1, 1),
             [('SI', (-2, 2), (-1, 1)), ('DEN', (-2, 2), (-1, 1)), ('WIDE', (-2, 2), (0, 1))]),
    'OX':   ('5.18 overlap', (2, 2, 3, 0),
             [('INH', (-2, 2), (-3, 0)), ('SEED', (-2, 2), (-3, 0))]),
    'OT':   ('5.18 middle', (2, 2, 1, 1),
             [('SEED', (0, 0), (-1, -1)), ('REL', (-1, 1), (-1, -1)), ('SI', (-1, 1), (-1, -1)),
              ('CL', (-2, 2), (-1, 1)), ('OX', (-1, 1), (-1, 1))]),
    # Stage A2: CL (-2:2; 0:2) and INH (-2:2; -1:0) for the classification of foreign candidates at the
    # successor's pad before inheritance; attached sources of contenders start within (-3, 3).
    'CMP':  ('5.20', (2, 2, 1, 0),
             [('WIDE', (-2, 2), (-1, 1)), ('THIN', (-2, 2), (-1, 1)), ('SRC', (-3, 3), (-1, 1)),
              ('DEN', (0, 0), (-1, 0)), ('SRC', (0, 0), (0, 0)), ('INH', (0, 0), (0, 0)),
              ('CL', (-2, 2), (0, 2)), ('INH', (-2, 2), (-1, 0)),
              ('SI', (0, 0), (0, 0)), ('SEED', (0, 0), (0, 0)), ('REL', (0, 0), (0, 0))]),
    'CAL':  ('5.21', (3, 3, 0, 0),
             [('CMP', (0, 0), (0, 0)), ('SRC', (-3, 3), (-1, 1)), ('REL', (0, 0), (0, 0)),
              ('SEED', (0, 0), (0, 0)), ('SI', (0, 0), (-1, -1))]),
    'SRV':  ('5.19, 5.22', (1, 1, 0, 0),
             [('CL', (0, 0), (0, 0)), ('SI', (0, 0), (-1, 0)), ('SRC', (0, 0), (0, 0)),
              ('REL', (0, 0), (0, 0)), ('SEED', (0, 0), (0, 0)), ('CAL', (0, 0), (0, 0)),
              ('CMP', (0, 0), (0, 0)), ('INH', (0, 0), (0, 0)),
              ('CL', (-2, 2), (0, 2)), ('INH', (-2, 2), (-1, 0))]),
    # Stage A2: sources meeting the outer 64A pads of the nine homes start within (-6, 6).
    'ADV':  ('5.23, 5.24', (5, 5, 1, 0),
             [('CL', (-6, 6), (-1, 1)), ('SRC', (-2, 2), (0, 0)), ('SI', (0, 0), (0, 0)),
              ('SRV', (0, 0), (0, 0))]),
    'TP':   ('5.25', (2, 3, 1, 1),
             [('SI', (-2, 3), (-1, -1)), ('SEED', (0, 0), (-1, -1)), ('REL', (-2, 3), (-1, -1))]),
    'PQ':   ('Prop. 5.4 at one tile', (4, 4, 0, 0),
             [('CL', (0, 0), (0, 0)), ('OT', (0, 0), (0, 0)), ('OX', (0, 0), (0, 0)),
              ('SRV', (0, 0), (0, 0)), ('SI', (0, 0), (0, 0)), ('ADV', (0, 0), (0, 0))]),
}

BUDGET_WIDTH, BUDGET_PERIOD = 608, 228


def topological_order(items):
    order, state = [], {}

    def visit(x, stack):
        if state.get(x) == 'done':
            return
        if state.get(x) == 'open':
            raise SystemExit('cycle through ' + ' -> '.join(stack + [x]))
        state[x] = 'open'
        for callee, _, _ in items[x][2]:
            if callee not in items:
                raise SystemExit('unknown callee ' + callee)
            visit(callee, stack + [x])
        state[x] = 'done'
        order.append(x)

    for x in items:
        visit(x, [])
    return order


def footprints(items, order):
    foot = {}
    for x in order:
        L, R, E, F = (Fr(v) for v in items[x][1])
        for callee, (a, b), (s, u) in items[x][2]:
            cl, cr, ce, cf = foot[callee]
            L, R = max(L, -a + cl), max(R, b + cr)
            E, F = max(E, -s + ce), max(F, u + cf)
        foot[x] = (L, R, E, F)
    return foot


def longest_path(items, order):
    best = {}
    for x in order:
        tails = [best[c] for c, _, _ in items[x][2]]
        best[x] = [x] + max(tails, key=len) if tails else [x]
    return best


order = topological_order(ITEMS)
foot = footprints(ITEMS, order)
paths = longest_path(ITEMS, order)

print('topological order:', ' '.join(order))
print(f"{'item':5} {'lemma':24} {'direct L R E F':16} footprint L R E F")
for x in order:
    d = ' '.join(str(v) for v in ITEMS[x][1])
    f = ' '.join(str(v) for v in foot[x])
    print(f'{x:5} {ITEMS[x][0]:24} {d:16} {f}')
print('longest dependency path from PQ:', ' -> '.join(paths['PQ']), f'({len(paths["PQ"])} items)')

L, R, E, F = foot['PQ']
reach_w = max(L, R) + 2          # lower collars < 1 unit, shifted-grid rounding 1 unit
reach_t = max(E, F) + 2
print(f'protected query: {L} widths left, {R} right, {E} periods earlier, {F} later')
print(f'with lower collars and rounding: within {reach_w} owner widths and {reach_t} owner periods')
ok = reach_w <= BUDGET_WIDTH and reach_t <= BUDGET_PERIOD
print(f'budgets {BUDGET_WIDTH} widths and {BUDGET_PERIOD} periods:', 'within budget' if ok else 'over budget')
tp = foot['TP']
print(f'two-period item: homes [k{-tp[0]:+}, k{1 + tp[1]:+}) and periods [h{-tp[2]:+}, h{1 + tp[3]:+}), '
      'with k the home of owner 2 and h the period of Lemma 9.25')
# Doubling every direct extent and every offset doubles every footprint (the recursion is
# positively homogeneous), so the budgets hold with a margin of more than a factor 20.
scaled = {x: (lem, tuple(2 * v for v in d), [(c, (2 * a, 2 * b), (2 * s, 2 * u)) for c, (a, b), (s, u) in calls])
          for x, (lem, d, calls) in ITEMS.items()}
f2 = footprints(scaled, order)['PQ']
print('all stencils doubled: protected query', ' '.join(str(v) for v in f2),
      '(doubles the footprint:', all(f2[i] == 2 * foot['PQ'][i] for i in range(4)), ')')
raise SystemExit(0 if ok else 1)
