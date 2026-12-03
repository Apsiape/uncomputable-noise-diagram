"""Exact integer evaluation of the scalar inequalities of the construction at w = 10**10 (Appendix A.1).

Run: python programs/check_constants.py   (Python 3 standard library only; a few seconds).

Three groups of inequalities:
  1. native-geometry inequalities used in Sections 6, 9 and 10 and listed in Table 9 of Appendix A.1;
  2. a clock envelope for ONE conditional choice of the per-repetition allowance, 64*P0 + w**64 Main cycles;
  3. a helper envelope for ONE conditional choice of the helper counts and the offset n0 = 10**6.
Groups 2 and 3 are numerical reservations, not an implementation. Functional correctness, the receiver job-time
premise and the explicit probability prefactors have the status given in Section 6.7 and Appendix A.1 of the paper;
this program does not evaluate them. Comparisons with 2**w and 3**w use exact bit lengths, never the huge numbers
themselves.
"""

from fractions import Fraction

W = 10**10
q, A, B, v = W**2, W**3, 128 * W**2, W**4
d, m, M, delta = 4 * W + 8, W // 5, 128 * (4 * W + 8), 1024 * q
H0 = 2 * q + 2
d0 = (2 * A + 4) * H0
d1 = q * d0
tc = 2 * d + 9 * q + 40
seed_allowance = 200 * A * d1
seed_trials = 6 * seed_allowance + 4 * W**6 + 21
transport = 50 * A * d1 + seed_trials * (5 * d0 + 1) + W**6 + 2 * d0 + 20
search = 3 * v * d0 + 2 * W**6 + 12 * d0
rear_cone = search + 20
count = 0


def power_of_two_exceeds(exp, integer):
    """Test 2**exp > integer using the exact binary length."""
    return integer >= 0 and exp >= integer.bit_length()


def three_halves_power_exceeds(exp, integer):
    """Test (3/2)**exp > integer, using (3/2)**2 > 2: it suffices that 2**(exp // 2) > integer."""
    return power_of_two_exceeds(exp // 2, integer)


def check(label, condition):
    global count
    if not condition:
        raise SystemExit("does not hold: " + label)
    count += 1
    print("holds:", label)


# 1. Native geometry at w = 10**10.
check("Appendix A imposed width", W >= 10**10)
check("Main idle instructions", 2 * A + 2 - 2 * B >= 0)
check("Exception and decoding", d < q // 2 and power_of_two_exceeds(W, 2 * q))
check("Core size", power_of_two_exceeds(W, 24 * A + 11 * q))
check("Common span", 3 * W + 2 * m + 4 + 2 * 608 < d)
check("Collars", 608 < m and 2 * m + 3 <= W and 2 * W // 5 >= 2 * m >= m + 3)
check("24-site run", q - 6 > 24 * (25 * d + 100) + 23)
check("Verifier run", q + 1 - 4 * (M + 1) - 4 > 2 * M + 1)
check("Verifier old and new certification counts",
      M - 25 * d - 102 > 4 * d and M - 2 * (3 * d + 12) > 4 * d)
check("Local response times", d + 4 * q + 11 < 3 * H0 + 1 and tc < 5 * H0
      and 2 * d0 + 10 * H0 < W**6 and W**6 < d1)
check("Long survivor thresholds",
      delta < 16 * B + 2 * d + 24 < 3 * delta
      and 16 * B + 2 * d + 25 < 3 * A and 3 * A > 5 * delta
      and 1000 * 3 * delta < 31 * A)
check("Sterile band and two-sided attempt",
      20 * A - d - 2 > 4 * (4 * B + 4)
      and 3 * delta > 2 * (4 * B + 4) + d + 4
      and 2 * (B - 20) > B + 30 * q + 40
      and 5 * (2 * B + 40 * q + 40) < A)
check("Common seed nonfull allowance", 8 * (3 * A + 3 * delta + 2) + 5 < 100 * A)
check("Transport margins",
      power_of_two_exceeds(W, 12 * A + 4 * q)
      and power_of_two_exceeds(W, 2 * (2 * (transport + 10 * A + 10 * q) + d))
      and power_of_two_exceeds(W, 2 * (12 * A + 4 * q + transport + 10 * A + 10 * q)))
check("Source deficit bound",
      (5 * (4 * d + 12) + 1) * (60 * B + 3 * d + 40) <= 622_161 * A)
check("Remote reach",
      v > 100 * (W + 135 * B + 10)
      and 24 * v > 100 * (220 * A + 2 * W + 21))
density = 2_000_000
check("Inheritance and competitor lower bounds",
      W > 100 * (density + 1_000) and v > 5 * (10 * density + 500) * A)
check("Rear-wall cone", power_of_two_exceeds(W, 20 * (10 * rear_cone + d + 100)))
check("End searches and support",
      46 * q + 2 * d + 76 < 47 * q
      and 96 * q + 55 < 97 * q < B
      and d + q + 42 < 2 * q)
check("Directed advance reserves",
      d + 4 * (q + 20) < 5 * q < v
      and power_of_two_exceeds(W, 50 * v)
      and power_of_two_exceeds(W, 12 * d0 + 40 * q))
check("Stage-zero spare calls", three_halves_power_exceeds(W, q * (50 * A + 26)))
excluded_days = 2 * (50 * A * d1 + seed_allowance + 4 * W**6 + 24)
# T >= 3**W comes from the prescribed stage-zero Main cycles alone; compare with 2**W < T.
fraction = Fraction(275, 1000)
check("Overlap date reserve", power_of_two_exceeds(W,
      (excluded_days * fraction.denominator) // fraction.numerator))
print("Native arithmetic evaluated at w =", W)

# 2. Clock envelope for the conditional allowance 64*P0 + w**64 per repetition.  It does not establish that
# the evaluator described in Section 6.3 completes within this block.
program_polynomial = W**64
non_stage_coefficient = 22 * q
check("Clock envelope: fixed polynomial fits a fifth",
      power_of_two_exceeds(W, 3 * program_polynomial + 8 * W**6 + 10))
check("Clock envelope: non-stage-zero Main-cycle bound",
      21 + 20 * q + 3 * 64 + 10 + 1 <= non_stage_coefficient)
check("Clock envelope: stage-zero fraction above 17/20",
      three_halves_power_exceeds(W, 125 * q))
check("Clock envelope: T < 2**(2*w)",
      power_of_two_exceeds(W // 3, 2 * d0) and power_of_two_exceeds(W, 22 * q))
check("Clock envelope: service-to-first-read separation", 4 * W**6 * d0 > W**6)
check("Clock envelope: final no-birth verifier interval",
      (2 * A + 2 - 2 * B) * H0 > 100 * A + 4 * (M + 1))
check("Clock envelope: verifier intervals separated by more than 3*w**6",
      (4 * W**6 - 2) * d0 > 3 * W**6)

# 3. Helper envelope for one conditional choice of the helper counts.  The finite-machine costs of
# Section 8 and the full test estimates are not certified here.
d_short, decay_short, short_exponent = 36, 1000, 10**6
b_refresh = replica_threshold = short_exponent + 100
reader_count = 4 * short_exponent + 101
d_long = 2 * (b_refresh + 6) + 2
decay_long = 32 * d_long + 32
long_exponent = 1000 * decay_long
channels = 20 * (long_exponent + 100) + 1
separation = 2 + channels * (195 * reader_count + b_refresh + 2 * replica_threshold + 1)
radius = 2 * separation - 1
base_word = channels + 4
offset = 10**6
leaf_degree_plus_one = 100
eta = Fraction(1, 256)

for label, size, decay, exponent in (
    ("short", d_short, decay_short, short_exponent),
    ("long", d_long, decay_long, long_exponent),
):
    check(f"Helper envelope: {label} admission exponents",
          decay > 12 * size + 10
          and exponent > max(8 * size, leaf_degree_plus_one * (decay + 3) + 2 * size))

check("Helper envelope: short-event exponent slack",
      Fraction(reader_count + 1, 4) - 2 * eta > short_exponent + 2
      and b_refresh > 20 and b_refresh - 7 > short_exponent + 2
      and replica_threshold - 8 > short_exponent + 2)
check("Helper envelope: long-event exponent slack",
      Fraction(channels + 1, 20) > long_exponent + 2)
check("Helper envelope: odd counts and base word", reader_count % 2 == channels % 2 == 1
      and base_word >= channels + 4)
check("Helper envelope: lane roles and radius", separation > 1 + channels * (
    195 * reader_count + b_refresh + 2 * replica_threshold + 1) and radius >= 1)
check("Helper envelope: H_n <= p**(-eta) for D0=2**(4*w)",
      power_of_two_exceeds(3 * offset, 2048 * W))

# All-window numerical margins used in the conditional probability estimates (x = log2(1/p) >= 2**100).
x_floor = 1 << 100
role_count = separation - 1
early_age_cycles = (W**6 + 6 * q + 20 + d0 - 1) // d0
check("Early contender travel", (B + 1) * (early_age_cycles + 2) + d + 8 <= 32 * A + 400 * q)
check("Whole stage-zero seed search and spare calls",
      three_halves_power_exceeds(W, q * (50 * A + seed_trials * (5 * d0 + 1) + 26)))
check("All windows satisfy x >= 2**100 and x >= 100*w",
      3 * offset >= 100 and x_floor >= 100 * W)
check("Reader prefactors", 3 * 11 * 8 * (1 << 89) < (1 << 98)
      and 3 * 41 * 32 * (1 << 89) < (1 << 101))
check("Uniform receiver reset coefficient",
      (64 * radius + 1) * role_count * (1 << 110) < (1 << 270)
      and x_floor > 2 * 271)
check("Short and long prefactor slack",
      reader_count + 100 * ((reader_count + 1) // 2) + (9 * channels).bit_length() < (1 << 40)
      and 9 + channels.bit_length() + 3 * replica_threshold < (1 << 40)
      and max(1 << 40, 3 * channels) < x_floor)
check("Reader envelope logarithm at threshold",
      (1 << 70) + (1 << 50) * 103 < x_floor // 16)
check("Cover and rank radius margins", x_floor > 16 * (16 + 56 * W)
      and x_floor > 24 * W + 4)
check("Admission spacing", 17 * x_floor > 101 * (W + 3)
      and (b_refresh + 6 - 17) * x_floor > 101 * (W + 3)
      and (1 << 98) > 100 * (decay_short + 3)
      and decay_short * (1 << 100) > 100 * (decay_long + 3))
check("Nested test, ball-chain and count slack", x_floor > 16 * 5
      and (b_refresh + 8).bit_length() + 101 < x_floor
      and short_exponent > 2 * (4 * d_short + 2)
      and long_exponent > 2 * (4 * d_long + 2))
print(f"{count} integer inequalities hold. Groups 2 and 3 are numerical reservations. Functional correctness, the "
      "receiver job-time premise and the explicit probability prefactors have the status given in Section 6.7 "
      "and Appendix A.1.")
