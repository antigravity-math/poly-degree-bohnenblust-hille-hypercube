#!/usr/bin/env python3
"""Deterministic verification of Blei 3-block, non-homogeneous L^1-L^inf BH,
PairProd tightness witness, and degree-logarithmic FEI bounds
for PolyDBohnenblustHille.lean and ZeroBHDegreeLogFEI.lean."""

import math
import random


def walsh_transform(vals):
    a = list(vals)
    n = len(a).bit_length() - 1
    h = 1
    while h < len(a):
        for i in range(0, len(a), h * 2):
            for j in range(i, i + h):
                u, v = a[j], a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h *= 2
    scale = 1.0 / (1 << n)
    return [x * scale for x in a]


def fourier_entropy_nats(fhat):
    H = 0.0
    for c in fhat:
        w = c * c
        if w > 1e-30:
            H -= w * math.log(w)
    return H


def total_influence(fhat):
    return sum(S.bit_count() * (c * c) for S, c in enumerate(fhat))


def test_blei_three_block():
    print("[1/3] Checking Blei 3-block mixed-norm inequality...")
    rng = random.Random(2026)
    # Asymmetric exponents u1, u2, u3 in (0, 2) with exact Blei weights:
    # theta_j * (1/u_j - 1/2) = const => all three balance equations equal 1/qstar
    u1, u2, u3 = 1.0, 4.0 / 3.0, 1.5
    inv_gaps = [1.0 / (1.0 / u - 0.5) for u in (u1, u2, u3)]
    s_inv = sum(inv_gaps)
    th1, th2, th3 = [g / s_inv for g in inv_gaps]
    inv_q = th1 / 2.0 + th2 / u2 + th3 / u3
    assert abs(inv_q - (th1 / u1 + th2 / 2.0 + th3 / u3)) < 1e-12
    assert abs(inv_q - (th1 / u1 + th2 / u2 + th3 / 2.0)) < 1e-12
    qstar = 1.0 / inv_q

    for m in [2, 3, 4]:
        for _ in range(10):
            A = [[[rng.uniform(-2.0, 2.0) for _ in range(m)] for _ in range(m)] for _ in range(m)]
            lhs = (sum(abs(A[i][j][k]) ** qstar for i in range(m) for j in range(m) for k in range(m))) ** (1.0 / qstar)
            # X_1: inner L^2 over i, outer L^{u1} over (j, k)
            x1 = (sum((sum(A[i][j][k] ** 2 for i in range(m)) ** (u1 / 2.0)) for j in range(m) for k in range(m))) ** (1.0 / u1)
            x2 = (sum((sum(A[i][j][k] ** 2 for j in range(m)) ** (u2 / 2.0)) for i in range(m) for k in range(m))) ** (1.0 / u2)
            x3 = (sum((sum(A[i][j][k] ** 2 for k in range(m)) ** (u3 / 2.0)) for i in range(m) for j in range(m))) ** (1.0 / u3)
            rhs = (x1 ** th1) * (x2 ** th2) * (x3 ** th3)
            assert lhs <= rhs + 1e-11, f"Blei 3-block violated: {lhs} > {rhs}"
    print("  PASS")


def test_pairprod_tightness_and_polyD_BH():
    print("[2/3] Checking PairProd(d) witness and poly(D) L^1-L^inf BH bound...")
    # PairProd(d) on 2d variables: prod_{j=1}^d ((x_{2j-1} + x_{2j}) / 2)
    # ||g||_inf = 1, ||g||_1 = 2^{-d}, ||g||_2 = 2^{-d/2}, so ||g||_2 / ||g||_1 = 2^{d/2}.
    # Level-d spectral sum: sum_{|S|=d} |g_hat(S)|^{2 - 1/(d+1)} = 2^d * (2^{-d})^{(2d+1)/(d+1)} = 2^{-d^2/(d+1)}
    # Meanwhile ||g||_1 * ||g||_inf^{d/(d+1)} = 2^{-d}, so ratio = 2^{d/(d+1)} < 2!
    for d in [1, 2, 3, 4]:
        n = 2 * d
        N = 1 << n
        vals = []
        for x in range(N):
            prod = 1.0
            for j in range(d):
                a = 1.0 if ((x >> (2 * j)) & 1) == 0 else -1.0
                b = 1.0 if ((x >> (2 * j + 1)) & 1) == 0 else -1.0
                prod *= 0.5 * (a + b)
            vals.append(prod)
        fhat = walsh_transform(vals)
        l1 = sum(abs(v) for v in vals) / N
        linf = max(abs(v) for v in vals)
        l2 = math.sqrt(sum(v * v for v in vals) / N)
        assert abs(l2 / l1 - (2.0 ** (d / 2.0))) < 1e-12
        q_d = 2.0 - 1.0 / (d + 1)
        lhs = sum(abs(c) ** q_d for S, c in enumerate(fhat) if S.bit_count() == d)
        rhs_tight = l1 * (linf ** (d / (d + 1.0)))
        ratio = lhs / rhs_tight
        assert abs(ratio - (2.0 ** (d / (d + 1.0)))) < 1e-12
        # Explicit Lean bound with C_BH = 1
        poly_const = 30.0 * (d ** 14) * (d ** 5.5) * ((1.0 + math.log(d)) ** 6)
        assert lhs <= poly_const * rhs_tight + 1e-12
    print("  PASS")


def test_degree_log_FEI():
    print("[3/3] Checking degree-logarithmic FEI bounds on Boolean functions...")
    for n in [1, 2, 3, 4]:
        N = 1 << n
        funcs = [
            [1.0] * N,
            [1.0 if (x & 1) == 0 else -1.0 for x in range(N)],
            [1.0 if x.bit_count() % 2 == 0 else -1.0 for x in range(N)],
            [-1.0 if x == N - 1 else 1.0 for x in range(N)],
        ]
        for f in funcs:
            fhat = walsh_transform(f)
            D = max((S.bit_count() for S, c in enumerate(fhat) if abs(c) > 1e-12), default=0)
            H = fourier_entropy_nats(fhat)
            I = total_influence(fhat)
            if D >= 2:
                bound_polyD = (27.0 * math.log(D) + 12.0 * math.log(1.0 + math.log(D)) + 15.0) * I
                assert H <= bound_polyD + 1e-12
            elif D == 1:
                assert abs(H) < 1e-12 and abs(I - 1.0) < 1e-12
            else:
                assert abs(H) < 1e-12 and abs(I) < 1e-12
    print("  PASS")


if __name__ == "__main__":
    test_blei_three_block()
    test_pairprod_tightness_and_polyD_BH()
    test_degree_log_FEI()
    print("All Paper 2 checks passed.")
