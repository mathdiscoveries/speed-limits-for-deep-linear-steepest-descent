#!/usr/bin/env python3
"""Checks for the speed-limit theorem for steepest descent on deep linear networks.

Self-contained, no data files.  The theorem is proved in proof.md; this script
  [A] checks symbolically the exponent identity on which the classification rests;
  [B]-[G] test, in floating point, selected constructions and pointwise
     inequalities used in the proof, on random instances, and integrate the
     flow numerically from unaligned, unbalanced starts.
The labels [A] to [G] and variants such as [B4] and [C2] are those of this
script.  The printed line of each test says what it tests.
Floating-point items are consistency tests, not proofs.
"""
import sys, time
import numpy as np
import sympy as sp

# set numpy to raise for division by zero, overflow and invalid operations;
# its setting for underflow is not changed
np.seterr(divide="raise", over="raise", invalid="raise")
T0 = time.time()
INF = np.inf
rng = np.random.default_rng(20261225)
FAILED = []


def check(name, ok, info=""):
    print(f"{time.time() - T0:5.1f}s " + ("PASS " if ok else "FAIL ") + name + ("  [" + info + "]" if info else ""), flush=True)
    if not ok:
        FAILED.append(name)


def finite(x):
    """Return x if all its entries are finite, and raise an error otherwise."""
    if not np.isfinite(x).all():
        raise FloatingPointError("NaN or infinity in a computed result")
    return x


def low(*v):
    return min(finite(v))


def high(*v):
    return max(finite(v))


inv = lambda p: 0.0 if p == INF else 1.0 / p
conj = lambda p: 1.0 if p == INF else p / (p - 1.0)


def norm(A, p):
    s = finite(np.linalg.svd(A, compute_uv=False))
    return finite(s[0] if p == INF else (s ** p).sum() ** (1 / p))


def fro(A):
    """Frobenius norm, or the Euclidean norm of a vector."""
    return finite(np.linalg.norm(A))


def dual(G, p):
    """Numerical steepest direction for G, a helper of the runs below.

    It evaluates the formula of Lemma 1 in proof.md with computed singular
    values and vectors.  Singular values below 1e-12 times the largest one
    count as 0, and for p=inf the result is 0 on the kernel.  This is not a
    general routine: it does not check its arguments, and nothing is claimed
    for arguments other than those of the calls in this script.
    """
    top = np.abs(G).max()
    if top == 0:
        return np.zeros_like(G)
    U, s, Vt = np.linalg.svd(G / top, full_matrices=False)
    s = finite(s) / s[0]
    s = np.where(s < 1e-12, 0, s)
    if p == INF:
        x = (s > 0).astype(float)
    else:
        x = s ** (1 / (p - 1))
        x = x / (x ** p).sum() ** (1 / p)
    return finite((U * x) @ Vt)


def prods(W, h0):
    """B[l] = W_l...W_1 (B[0]=I), A[l] = W_L...W_{l+1} (A[L]=I)."""
    L = len(W)
    B = [np.eye(h0)]
    for w in W:
        B.append(finite(w @ B[-1]))
    A = [None] * (L + 1)
    A[L] = np.eye(W[-1].shape[0])
    for l in range(L - 1, -1, -1):
        A[l] = finite(A[l + 1] @ W[l])
    return A, B


def grads(W, D):
    A, B = prods(W, W[0].shape[1])
    return [finite(A[l + 1].T @ D @ B[l].T) for l in range(len(W))], B[-1]


ortho = lambda n: finite(np.linalg.qr(rng.standard_normal((n, n)))[0])


def instance(h, s):
    """Random M with singular values s, plus orthonormal frames for every node."""
    F = [ortho(n)[:, :len(s)] for n in h]
    return finite((F[-1] * s) @ F[0].T), F


def aligned(F, sing):
    """W_l = sum_i sing[l][i] u^l_i (u^{l-1}_i)^T."""
    return [finite((F[l + 1] * sing[l]) @ F[l].T) for l in range(len(sing))]


# ---------------------------------------------------------------- [A]
S, p = sp.symbols("S p", positive=True)
d = sp.simplify((2 * S - 1 / p) / (p - 1) - 1 / p - (2 * S - 1) / (p - 1))
check("A  exponent identity (2S-1/p)/(p-1) - 1/p = (2S-1)/(p-1)", d == 0)
t, m, L = sp.symbols("t m L", positive=True)
g = (m - t ** L) ** 2 / 2
check("A2 comparison function: g' = (L/t)(g - m^2/2 + t^(2L)/2)",
      sp.simplify(sp.expand(sp.diff(g, t) - (L / t) * (g - m ** 2 / 2 + t ** (2 * L) / 2))) == 0)

gap = high(*[np.abs(dual(c * np.eye(2), pl) - np.eye(2) / 2 ** inv(pl)).max()
             for c in (5e-324, 1.0, 1e300) for pl in (2, 4, INF)])
check("A3 computed steepest direction of c times the 2x2 identity, c=5e-324, 1, 1e300 and p=2, 4, inf",
      gap < 1e-12, f"{gap:.1e}")

# ---------------------------------------------------------------- [B]
HALF = [(4, 4), (2, INF), (INF, 2), (3, 6), (1.5, INF), (1.2, INF), (6, 6, 6), (INF, 2, INF),
        (3, INF, 6), (4, 8, 8), (8, 8, 8, 8), (2.5, 10)]
NOTHALF = [(2, 2), (3, 3), (8, 8), (4, INF), (1.5, 1.5), (2, 2, 2), (INF, 3, INF), (1.1, 1.3), (5, 20)]
HALF_OK = [P for P in HALF if abs(sum(map(inv, P)) - .5) < 1e-12]
s0 = np.array([3.0, 1.7, 0.6])


def ray(P, s):
    """Unit extremal factors for M: singular values theta^(1/p_l), theta=(s/||M||_q)^q."""
    SS = sum(map(inv, P))
    q = 1 / SS
    th = s ** q / (s ** q).sum()
    return [th ** inv(pl) for pl in P], (s ** q).sum() ** (1 / q)


def ray_defect(P, s, frac=.5):
    LL = len(P)
    M, F = instance([5] + [4] * (LL - 1) + [6], s)
    x, mq = ray(P, s)
    X = aligned(F, x)
    tau = (frac * mq) ** (1 / LL)
    W = [tau * a for a in X]
    G, PP = grads(W, M - prods(W, 5)[1][-1])
    e1 = np.abs(PP - frac * M).max()
    # optimality defect  ||G||_* - <G,X>, relative
    e2 = high(*[1 - (g_ * x_).sum() / norm(g_, conj(pl)) for g_, x_, pl in zip(G, X, P)])
    return e1, e2


w = [high(*ray_defect(P, s0)) for P in HALF_OK]
check("B  S=1/2: the straight ray t*X solves the inclusion", len(w) >= 9 and high(*w) < 1e-12,
      f"{len(w)} exponent lists, max defect {high(*w):.1e}")
w = [high(*ray_defect(P, np.full(3, 1.3))) for P in HALF_OK + NOTHALF]
check("B2 equal singular values: the straight ray solves it for every S", high(*w) < 1e-12)
w = [ray_defect(P, s0)[1] for P in NOTHALF]
check("B3 control: S not in {0,1/2}, unequal values: ray is NOT a solution", low(*w) > 1e-4, f"min defect {low(*w):.2e}")

# S=0: velocities 1 on unfinished modes, 0 on finished ones
bad = 0
for LL in (2, 3, 4):
    M, F = instance([5] + [4] * (LL - 1) + [6], s0)
    for tau in np.linspace(.01, s0[0] ** (1 / LL), 40):
        wv = np.minimum(tau, s0 ** (1 / LL))
        W = aligned(F, [wv] * LL)
        G, PP = grads(W, M - prods(W, 5)[1][-1])
        V = aligned(F, [(tau < s0 ** (1 / LL)).astype(float)] * LL)
        bad = high(bad, *[norm(g_, 1) - (g_ * v).sum() for g_, v in zip(G, V)])
    bad = high(bad, np.abs(PP - M).max())
check("B4 S=0: the explicit mode-by-mode solution reaches M at ||M||_inf^(1/L)", bad < 1e-12, f"{bad:.1e}")

# ---------------------------------------------------------------- [C]
worstH = worstJ = worstF = 1e9
for _ in range(3000):
    P = HALF_OK[rng.integers(len(HALF_OK))]
    LL = len(P)
    h = rng.integers(1, 5, LL + 1)
    W = [rng.standard_normal((h[l + 1], h[l])) * np.exp(rng.normal()) for l in range(LL)]
    M = rng.standard_normal((h[-1], h[0])) * np.exp(rng.normal())
    n = np.array([norm(a, pl) for a, pl in zip(W, P)])
    Q = n.prod()
    PP = prods(W, h[0])[1][-1]
    worstH = low(worstH, 1 - fro(PP) / Q)
    G, _ = grads(W, M - PP)
    G0, _ = grads(W, M)
    V = [dual(a, pl) for a, pl in zip(G, P)]
    a_ = (M * PP).sum()
    lhs = sum((x * v).sum() for x, v in zip(G0, V))
    rhs = ((a_ - 2 * Q ** 2) / n).sum()
    worstJ = low(worstJ, (lhs - rhs) / (abs(lhs) + abs(rhs)))
    f = .5 * fro(M - PP) ** 2
    tt = n.max()
    lhs = -sum(norm(x, conj(pl)) for x, pl in zip(G, P))
    rhs = LL / tt * (f - .5 * fro(M) ** 2 + .5 * tt ** (2 * LL))
    worstF = low(worstF, (rhs - lhs) / (abs(lhs) + abs(rhs)))
check("C  ||P||_F <= prod ||W_l||_{p_l} when S=1/2", worstH > -1e-12)
check("C2 d<M,P>/dt >= sum_l (<M,P>-2Q^2)/||W_l||", worstJ > -1e-12)
check("C3 f' <= (L/t)(f - m^2/2 + t^(2L)/2) when ||W_l|| <= t", worstF > -1e-12)
worst = 1e9
for _ in range(2000):   # general S, including quasi-norms 1/S < 1
    LL = rng.integers(2, 5)
    P = [INF if rng.random() < .25 else 1 + rng.exponential(2) + .02 for _ in range(LL)]
    P[0] = 1.5 if all(x == INF for x in P) else P[0]
    h = rng.integers(1, 5, LL + 1)
    W = [rng.standard_normal((h[l + 1], h[l])) for l in range(LL)]
    q = 1 / sum(map(inv, P))
    # keep only the h.min() singular values that can be nonzero: rounding noise
    # 1e-16 raised to a power q < 1 would otherwise be visible
    sv = finite(np.linalg.svd(prods(W, h[0])[1][-1], compute_uv=False))[:h.min()]
    worst = low(worst, 1 - (sv ** q).sum() ** (1 / q) / np.prod([norm(a, pl) for a, pl in zip(W, P)]))
check("C4 ||P||_{1/S} <= prod ||W_l||_{p_l} for general exponents", worst > -1e-12)

# ---------------------------------------------------------------- [D]
cnt, wc = 0, 0
for P in HALF_OK:
    LL = len(P)
    for k in range(1, 8):       # every nonempty subset I of the three modes
        I = np.array([(k >> i) & 1 for i in range(3)], float)
        M, F = instance([5] + [4] * (LL - 1) + [6], s0)
        MI = finite((F[-1] * (s0 * I)) @ F[0].T)
        mi = fro(MI)
        X = aligned(F, [np.where(I > 0, (s0 / mi) ** (2 * inv(pl)), 0) for pl in P])
        G, PP = grads(X, M)
        dft = high(*[norm(a, conj(pl)) - (a * x).sum() for a, x, pl in zip(G, X, P)])
        wc = high(wc, dft, np.abs(PP - MI / mi).max(), abs((M * PP).sum() - mi))
        cnt += 1
check("D  critical tuples of J from mode subsets: P=M_I/||M_I||, J=||M_I||", wc < 1e-10, f"{cnt} tuples")
near = []
for P in [(4, 4), (3, 6), (2, INF), (6, 6, 6), (4, 8, 8)]:
    LL = len(P)
    vals = [fro(s0 * [(k >> i) & 1 for i in range(3)]) for k in range(1, 8)]
    for _ in range(4):
        M, F = instance([4] + [3] * (LL - 1) + [4], s0)
        W = [rng.standard_normal((3 if l < LL - 1 else 4, 3 if l else 4)) for l in range(LL)]
        W = [a / norm(a, pl) for a, pl in zip(W, P)]
        for _ in range(1500):   # discretised homogeneous flow, in logarithmic time
            G, _ = grads(W, M)
            W = [a + .03 * dual(g_, pl) for a, g_, pl in zip(W, G, P)]
            W = [a / norm(a, pl) for a, pl in zip(W, P)]
        J = (M * prods(W, 4)[1][-1]).sum()
        near.append(low(*[abs(J - v) for v in vals]))
check("D2 homogeneous flow from random starts ends at a listed critical value", high(*near) < 1e-3, f"max gap {high(*near):.1e}")

# ---------------------------------------------------------------- [E]
def flow_sup(M, W, P, Tend, rel=.01, cap=.0015, eps=1.):
    W = [eps * a for a in W]
    mm, LL, tt, sup = fro(M), len(P), 0., 0.
    while tt < Tend:
        G, PP = grads(W, M - prods(W, M.shape[1])[1][-1])
        sup = high(sup, fro(PP - low(1, tt ** LL / mm) * M))
        dt = min(cap, rel * (tt + eps))
        W = [a + dt * dual(g_, pl) for a, g_, pl in zip(W, G, P)]
        tt += dt
    return sup / mm


sE = np.array([1.5, 0.8])
mE = fro(sE)
thr = np.sqrt(mE ** 2 - sE[-1] ** 2)
rows, ok = [], True
for P in [(4, 4), (3, 6), (2, INF), (6, 6, 6), (4, 8, 8)]:
    LL = len(P)
    M, F = instance([3] + [2] * (LL - 1) + [3], sE)
    X = aligned(F, [(sE / mE) ** (2 * inv(pl)) for pl in P])
    while True:                 # unaligned start with J only a little above the threshold
        W = [x + rng.uniform(.2, .8) * rng.standard_normal(x.shape) for x in X]
        W = [a / norm(a, pl) for a, pl in zip(W, P)]
        J = (M * prods(W, 3)[1][-1]).sum()
        if thr + .02 < J < thr + .10:
            break
    W[0] = W[0] * .05           # strongly unbalanced layers
    e = [flow_sup(M, W, P, mE ** (1 / LL) + .3, eps=x) for x in (.3, .03, .003)]
    rows.append(e)
    ok &= e[2] < e[0] and e[2] < .03
    print(f"     p={P}: J={J:.3f} (threshold {thr:.3f}, max {mE:.3f}); sup error/||M|| for eps=.3,.03,.003:",
          " ".join(f"{v:.4f}" for v in e))
check("E  S=1/2: sup error shrinks with eps from unaligned unbalanced starts", ok)

# ---------------------------------------------------------------- [F]
bad = 0
for P in HALF_OK:
    LL = len(P)
    M, F = instance([5] + [4] * (LL - 1) + [6], s0)
    I = np.array([1, 1, 0.])
    mi = fro(s0 * I)
    x = [np.where(I > 0, (s0 / mi) ** (2 * inv(pl)), 0) for pl in P]
    X = aligned(F, x)
    bad = high(bad, abs((M * prods(X, 5)[1][-1]).sum() - np.sqrt((s0 ** 2).sum() - s0[-1] ** 2)))
    for tau in np.linspace(.05, 1, 9) * mi ** (1 / LL):
        W = [tau * a for a in X]
        G, PP = grads(W, M - prods(W, 5)[1][-1])
        if tau < .999 * mi ** (1 / LL):
            bad = high(bad, *[norm(a, conj(pl)) - (a * b).sum() for a, b, pl in zip(G, X, P)])
    bad = high(bad, *[np.abs(a).max() for a in G], abs(fro(M - PP) - s0[-1]))
check("F  start with J equal to the threshold: stalls for ever at distance s_r from M", bad < 1e-10, f"{bad:.1e}")

# ---------------------------------------------------------------- [G]
def best_ratio(P, s, delta=.002, eps=1e-4, n=400, cap=2e-4, rel=4e-3):
    """Least hitting time / T_* over n balanced aligned starts (two modes, equal
    exponents), midpoint rule, all starts integrated together."""
    LL, pp = len(P), P[0]
    q = pp / LL
    Ts = (s ** q).sum() ** (1 / q / LL)
    x = 1 / (1 + np.exp(-np.linspace(-9, 9, n)))
    w = np.stack([x, 1 - x]) ** (1 / pp) * eps
    s_ = s[:, None]

    def v(w):
        g_ = (s_ - w ** LL) * w ** (LL - 1)
        g_ = g_ / np.abs(g_).max(0)
        a = np.abs(g_) ** (1 / (pp - 1))
        return np.sign(g_) * a / (a ** pp).sum(0) ** (1 / pp)
    tt = 0.
    while tt < 4 * Ts:
        if (finite(np.linalg.norm(s_ - w ** LL, axis=0)) <= delta * fro(s)).any():
            return tt / Ts
        dt = min(cap, rel * (tt + eps))
        w = w + dt * v(w + dt / 2 * v(w))
        tt += dt
    raise RuntimeError("no start came within delta of M before time 4 T_*")


sG = np.array([2.0, 1.0])
res = {P: best_ratio(P, sG) for P in [(2, 2), (3, 3), (4, 4), (8, 8), (2, 2, 2)]}
print("     best aligned hitting time / T_* (delta=.002, eps=1e-4):", {k: round(float(v), 4) for k, v in res.items()})
check("G  aligned two-mode search: S=1/2 gives ratio <= 1, S in {1,2/3,1/4,3/2} gives ratio > 1.01",
      res[(4, 4)] <= 1 and low(*[v for k, v in res.items() if k != (4, 4)]) > 1.01)

print(f"time {time.time() - T0:.1f}s;", "ALL CHECKS PASSED" if not FAILED else f"FAILED: {FAILED}")
sys.exit(1 if FAILED else 0)
