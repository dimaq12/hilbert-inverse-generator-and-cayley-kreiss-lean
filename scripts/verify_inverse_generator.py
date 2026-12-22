"""Numerical checks for the block construction and its constants.

Every entry of the JSON report records the tested range, the extreme value found
and the bound it is compared with.  These are checks on finite samples, not proofs.
"""
import json
import math
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.linalg import expm, toeplitz

rng = np.random.default_rng(20260812)
REPORT = {}
TOL = 1e-9


def record(name, ok, **data):
    REPORT[name] = {"pass": bool(ok), **data}
    print(("PASS " if ok else "FAIL ") + name, data, flush=True)


def coeff(theta, n):
    a = np.ones(n)
    for r in range(1, n):
        a[r] = a[r - 1] * (theta + r - 1) / r
    return a


def T(theta, n):
    return toeplitz(coeff(theta, n), np.zeros(n))


def norm(M):
    return np.linalg.norm(M, 2)


def y_seq(m):
    """Exact integers y_0 = 1, y_{k+1} = y_k^2 + 1."""
    y = [1]
    while len(y) <= m:
        y.append(y[-1] ** 2 + 1)
    return y


Y = y_seq(18)


def inv(k):
    """1 / y_k as a float (0 on underflow)."""
    return 0.0 if Y[k].bit_length() > 1070 else 1.0 / Y[k]


def lam(k):
    """(-1 + i y_k)^{-1} = -1/y_{k+1} - i y_k/y_{k+1}."""
    return complex(-inv(k + 1), -(1.0 / (Y[k] + inv(k)) if Y[k].bit_length() < 1000 else 0.0))


# Times at which the multipliers exp(t(lambda_k + omega_n)) change: t is comparable to some y_m.
# The second term turns the phase t y_{m-1}/y_m of the factor with index m-1 through a full circle.
C_GRID = [0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 0.7, 0.85, 1.0, 1.2, 1.5, 1.8, 2.1, 2.4, 2.7, 3.0,
          math.pi, 3.6, 4.0, 4.7, 5.5, 2 * math.pi, 8.5, 12.0, 20.0, 45.0]
PHASES = 8


def shifted_exponentials(n):
    """Rows exp(t(lambda_k + omega_n)), k = 1..2n, for times covering every scale y_1..y_{2n+1}.

    Moduli and phases are computed with enough bits to resolve t y_k / y_{k+1} modulo 2 pi."""
    top = 2 * n + 1
    rows, labels = [], []
    with mp.workprec(2 * Y[top].bit_length() + 120):
        y = [mp.mpf(v) for v in Y[:top + 1]]
        two_pi = 2 * mp.pi
        times = [(mp.mpf(i) / 20, f"t={i / 20}") for i in range(1201)]
        times += [(c * y[m] + mp.mpf(j) / PHASES * two_pi * y[m] / y[m - 1], f"c={c:.4g}, m={m}, j={j}")
                  for m in range(1, top + 1) for c in C_GRID for j in range(PHASES)]
        for t, label in times:
            row = np.zeros(2 * n, dtype=complex)
            for k in range(1, 2 * n + 1):
                decay = t * (1 / y[k + 1] - 1 / y[top])
                if decay < 700:
                    phase = float(mp.fmod(t * y[k] / y[k + 1], two_pi))
                    row[k - 1] = math.exp(-float(decay)) * complex(math.cos(phase), -math.sin(phase))
            rows.append(row)
            labels.append(label)
    return np.array(rows), labels


def calculus(xi1, xi2, alpha):
    n = len(xi1)
    P, Q = T(alpha / 2, n), T(-alpha / 2, n)
    s, d = np.diag((xi1 + xi2) / 2), np.diag((xi1 - xi2) / 2)
    return np.block([[P @ s @ Q, P @ d @ P], [Q @ d @ Q, Q @ s @ P]])


def split(v):
    return v[0::2], v[1::2]


ALPHAS = [0.02, 0.1, 0.25, 0.5, 0.75, 0.9, 0.98]

# 1. prefix projections: || T(th) Pi_k T(-th) - Pi_k || <= tan(pi |th|)
worst, best = 0, {}
for a in ALPHAS:
    for sgn in (1, -1):
        th = sgn * a / 2
        for n in (2, 5, 20, 80, 300):
            P, Q = T(th, n), T(-th, n)
            for k in sorted({1, n // 4 or 1, n // 2, max(1, n - 1)}):
                E = P[:, :k] @ Q[:k, :]
                E[:k, :k] -= np.eye(k)
                r = norm(E) / math.tan(math.pi * a / 2)
                worst = max(worst, r)
                best[a] = max(best.get(a, 0), r)
record("prefix_tan_bound", worst <= 1 + TOL, max_ratio=worst, ratio_by_alpha=best)

# 2. tail energy: sum_{r>=1} a_r(th)^2 <= 2 th^2/((1+th)(1-2 th))
w = 0
for a in ALPHAS:
    for th in (a / 2, -a / 2):
        w = max(w, float(np.sum(coeff(th, 200000)[1:] ** 2)) / (2 * th * th / ((1 + th) * (1 - 2 * th))))
record("tail_energy_bound", w <= 1 + TOL, max_ratio=w)

# 3. multiplier factor 2: ||Delta_xi|| <= max|xi| + 2 a/(1-a) Var(xi)
w = 0
for a in ALPHAS:
    for n in (1, 2, 3, 8, 30, 80):
        for trial in range(12):
            m = 2 * n
            if trial < 4:
                xi = (np.arange(m) < rng.integers(1, m + 1)).astype(complex)
            elif trial < 8:
                xi = np.exp(2j * np.pi * rng.random(m)) * (np.abs(np.arange(m) - rng.integers(m)) < 3)
            else:
                xi = np.cumsum(rng.normal(size=m) + 1j * rng.normal(size=m)) / m
            v = float(np.sum(np.abs(np.diff(xi))))
            if v > 0:
                r = (norm(calculus(*split(xi), a)) - np.max(np.abs(xi))) / (v * a / (1 - a))
                w = max(w, r)
record("multiplier_factor", w <= 2, largest_effective_factor=w, bound=2)

# 4. variation factor 4: Var_k exp(t(lambda_k + omega_n)) <= 4, on times reaching all scales
SIZES = range(1, 8)
FLOW = {n: shifted_exponentials(n) for n in SIZES}
wv, at, by_n = 0, None, {}
for n in SIZES:
    rows, labels = FLOW[n]
    V = np.sum(np.abs(np.diff(rows, axis=1)), axis=1)
    i = int(np.argmax(V))
    by_n[n] = float(V[i])
    if V[i] > wv:
        wv, at = float(V[i]), {"n": n, "time": labels[i]}
record("variation_factor", wv <= 4, largest_on_grid=wv, at=at, by_n=by_n, bound=4,
       times_per_n={n: len(FLOW[n][1]) for n in SIZES})

# 5. (||e^{t(A_n+omega_n)}|| - 1)(1-a)/a on the same times; a lower bound for the supremum over t
eff = {}
for n in SIZES:
    eff[n] = max((norm(calculus(*split(row), a)) - 1) * (1 - a) / a for a in ALPHAS for row in FLOW[n][0])
record("effective_C1_on_grid", max(eff.values()) <= 8, by_n=eff, bound=8,
       note="maximum over a finite grid of times, not a supremum over t >= 0")

# 6. exp(pi A_n^{-1}) = e^{-pi} [[0,T(a)],[T(-a),0]] against a direct matrix exponential
w = 0
for a in (0.3, 0.7):
    for n in (1, 2):
        mu = np.array([-1 + 1j * Y[k] for k in range(1, 2 * n + 1)])
        E = expm(np.pi * calculus(*split(mu), a))
        Z = np.zeros((n, n))
        w = max(w, norm(E - math.exp(-math.pi) * np.block([[Z, T(a, n)], [T(-a, n), Z]])))
record("exp_pi_inverse_identity", w < 1e-6, max_error=w)

# 7. growth: ((n+1)/2)^a <= ||T_n(a)|| <= 2 n^a, and the constant C_2
lo, hi, need = 9, 0, 0
for a in ALPHAS + [0.999]:
    for n in (1, 2, 3, 5, 10, 40, 200, 800):
        x = max(norm(T(a, n)), norm(T(-a, n)))
        lo, hi = min(lo, x / ((n + 1) / 2) ** a), max(hi, x / n ** a)
        need = max(need, math.exp(math.pi) * n ** a / x)
x2 = (0.9 + math.sqrt(0.81 + 4)) / 2
record("block_growth", lo >= 1 - TOL and hi <= 2, min_lower_ratio=lo, max_upper_ratio=hi,
       smallest_C2_on_samples=need, two_exp_pi=2 * math.exp(math.pi), exp_pi=math.exp(math.pi))
record("C2_equal_exp_pi_fails", x2 < 2 ** 0.9 and need > math.exp(math.pi),
       n=2, alpha=0.9, norm_T=x2, n_pow_alpha=2 ** 0.9)

# 8. log log(4 y_{2n+1} + 16) <= 2n  (used between the times pi*y_{2n+1})
m = {n: math.log(math.log(4 * Y[2 * n + 1] + 16)) for n in range(1, 8)}
record("loglog_between_times", all(v <= 2 * n for n, v in m.items()), values=m)

# 9. lower growth bound for all t: sup_{n,q>=y_{2n+1}} ||exp((t/q)A_n^{-1})|| >= e^{-pi}(loglog(t+e^e)/4)^a
w = 9e9
for a in ALPHAS:
    for t in np.logspace(-2, 80, 400):
        n = 0
        while n < 5 and math.log(t) >= math.log(math.pi) + math.log(Y[2 * n + 3]):
            n += 1
        v = 1.0 if n == 0 else math.exp(-math.pi) * norm(T(a, n))
        L = math.log(math.log(t + math.exp(math.e)))
        w = min(w, v / L ** a)
record("growth_all_times", w >= math.exp(-math.pi) / 4, smallest_admissible_constant=w,
       proved_constant=math.exp(-math.pi) / 4)

# 10. strong Kreiss failure: 2^{2m} ||R(-3, C_h(q A_n))^{2m}|| -> ||exp(pi A_n^{-1})||, q = ceil(4m/(pi h))
w = 0
a = 0.8
for h in (0.01, 0.5, 1.0, 7.3):
    for n in (1, 2):
        m = 10 ** 9
        q = math.ceil(4 * m / (math.pi * h))
        x = np.array([h * q * lam(k) / 2 for k in range(1, 2 * n + 1)])
        c = (1 + x) / (1 - x)
        val = norm(calculus(*split(np.exp(2 * m * np.log(2 / (-3 - c)))), a))
        lim = math.exp(-math.pi) * max(norm(T(a, n)), norm(T(-a, n)))
        w = max(w, abs(val - lim) / lim)
record("strong_kreiss_limit", w < 1e-3, max_relative_error=w)

# 11. for the bounded operator (+)A_n itself, powers of the Cayley transform on the samples
w = 0
for h in (0.1, 1.0, 5.0, 50.0):
    for a in (0.5, 0.9):
        for n in range(1, 6):
            x = np.array([h * lam(k) / 2 for k in range(1, 2 * n + 1)])
            c = (1 + x) / (1 - x)
            for m in np.unique(np.logspace(0, 14, 120).astype(np.int64)):
                w = max(w, norm(calculus(*split(np.exp(m * np.log(c))), a)) * (1 - a) / a)
record("bounded_generator_cayley_powers_stay_bounded", w < 20, largest_normalised_norm=w,
       range="n <= 5, m <= 1e14, h in {0.1, 1, 5, 50}",
       note="observation on these samples only")

out = Path(__file__).with_name("inverse_generator_verification.json")
allpass = all(v["pass"] for v in REPORT.values())
out.write_text(json.dumps({"all_pass": allpass, "checks": REPORT}, indent=2) + "\n")
print("ALL PASS" if allpass else "FAILURES PRESENT")
sys.exit(0 if allpass else 1)
