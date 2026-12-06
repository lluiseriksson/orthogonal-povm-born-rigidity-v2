#!/usr/bin/env python3
"""Zero-float exact symbolic and rational verification suite for
ARR-2026-0DZQ2WNKPW8GCTPA (v2):
Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace
Rank-One POVM Orbits in Dimension Five and Above.

Strictly uses exact integer, Fraction, and SymPy symbolic arithmetic only.
"""
from __future__ import annotations

import json
from fractions import Fraction
from math import comb
from pathlib import Path

import sympy as sp


def legendre_seq(x: Fraction, k_max: int) -> list[Fraction]:
    """Exact Legendre polynomials P_0(x), ..., P_{k_max}(x) via 3-term recurrence."""
    seq = [Fraction(1, 1)]
    if k_max == 0:
        return seq
    seq.append(x)
    for n in range(1, k_max):
        nxt = ((2 * n + 1) * x * seq[n] - n * seq[n - 1]) / (n + 1)
        seq.append(nxt)
    return seq


def q_kd_seq(d: int, t: Fraction, k_max: int) -> list[Fraction]:
    """Exact normalized Jacobi values Q_{k,d}(t) for 0 <= k <= k_max.

    Uses the exact contiguous recurrence:
      (1 - t) Q_{k,d}(t) = ((d - 2) / (2k + d - 1)) * (Q_{k,d-1}(t) - Q_{k+1,d-1}(t))
    starting from Q_{k,2}(t) = P_k(2t - 1), and the endpoint identities
    Q_{k,d}(1) = 1, Q_{k,d}(0) = (-1)^k / C(d + k - 2, k).
    """
    if d < 2:
        raise ValueError("d must be >= 2")
    if t == 1:
        return [Fraction(1, 1) for _ in range(k_max + 1)]
    if t == 0:
        return [Fraction((-1) ** k, comb(d + k - 2, k)) for k in range(k_max + 1)]
    cur = legendre_seq(2 * t - 1, k_max + d - 2)
    denom_1mt = 1 - t
    for dim in range(3, d + 1):
        need = k_max + (d - dim)
        nxt = [
            Fraction(dim - 2, 2 * k + dim - 1) * (cur[k] - cur[k + 1]) / denom_1mt
            for k in range(need + 1)
        ]
        cur = nxt
    return cur


def verify_symbolic_identities() -> dict:
    """Verify all symbolic polynomial and rational identities in SymPy."""
    d = sp.Symbol("d", integer=True, positive=True)
    k = sp.Symbol("k", integer=True, nonnegative=True)
    r = sp.Symbol("r", integer=True, positive=True)
    t = sp.Symbol("t")
    eps = sp.Symbol("eps")

    # 1. Exact contiguous numerator algebraic identity (Lemma 4.1 core)
    lhs_num = sp.expand((k - r + 1) * (k + d - 2) - (k + 1) * (k + d + r - 2))
    rhs_num = sp.expand(-r * (2 * k + d - 1))
    assert sp.simplify(lhs_num - rhs_num) == 0

    # 2. Exact contiguous identity (1-t) Q_{k,d}(t) = ((d-2)/(2k+d-1))*(Q_{k,d-1}(t) - Q_{k+1,d-1}(t))
    for dv in range(3, 8):
        for kv in range(0, 7):
            q_kd = sp.jacobi(kv, dv - 2, 0, 2 * t - 1) / sp.binomial(dv + kv - 2, kv)
            q_km = sp.jacobi(kv, dv - 3, 0, 2 * t - 1) / sp.binomial(dv + kv - 3, kv)
            q_kp = sp.jacobi(kv + 1, dv - 3, 0, 2 * t - 1) / sp.binomial(dv + kv - 2, kv + 1)
            diff = sp.simplify((1 - t) * q_kd - sp.Rational(dv - 2, 2 * kv + dv - 1) * (q_km - q_kp))
            assert diff == 0

    # 3. Harmonic dimension identity D_{k,d} = ((d+2k-1)/(d-1)) C(d+k-2, k)^2
    for dv in range(2, 9):
        for kv in range(1, 7):
            d1 = sp.binomial(dv + kv - 1, kv) ** 2 - sp.binomial(dv + kv - 2, kv - 1) ** 2
            d2 = sp.Rational(dv + 2 * kv - 1, dv - 1) * sp.binomial(dv + kv - 2, kv) ** 2
            assert d1 == d2

    # 4. General-d degree-3 polynomial Q_{3,d}(t) and ONB / simplex formulas
    q3_t = (
        1
        - 3 * (d + 2) / (d - 1) * (1 - t)
        + 3 * (d + 2) * (d + 3) / ((d - 1) * d) * (1 - t) ** 2
        - (d + 2) * (d + 3) * (d + 4) / ((d - 1) * d * (d + 1)) * (1 - t) ** 3
    )
    for dv in range(2, 10):
        q3_jac = sp.jacobi(3, dv - 2, 0, 2 * t - 1) / sp.binomial(dv + 1, 3)
        assert sp.simplify(q3_t.subs(d, dv) - q3_jac) == 0

    # ONB degree-3 gap: d * (1 - (d-1)/C(d+1, 3)) = d - 6/(d+1)
    g3_onb = sp.simplify(d * (1 + (d - 1) * q3_t.subs(t, 0)))
    gamma_onb = d - sp.Integer(6) / (d + 1)
    assert sp.simplify(g3_onb - gamma_onb) == 0

    # Simplex degree-3 value: g_3^{simp}(d) = (d+3)(d^4 - 4d^3 + 7d^2 + 2d - 8)/d^4
    g3_simp = sp.simplify((d ** 2 / (d + 1)) * (1 + d * q3_t.subs(t, 1 / d ** 2)))
    g3_simp_target = (d + 3) * (d ** 4 - 4 * d ** 3 + 7 * d ** 2 + 2 * d - 8) / d ** 4
    assert sp.simplify(g3_simp - g3_simp_target) == 0

    # Theorem 5.2 comparison identities
    diff_simp_onb = sp.factor(sp.together(g3_simp - gamma_onb))
    expected_diff_simp = -(d + 2) * (d + 3) * (d ** 3 - 5 * d ** 2 + d + 4) / (d ** 4 * (d + 1))
    assert sp.simplify(diff_simp_onb - expected_diff_simp) == 0

    diff_ceil_onb = sp.factor(sp.together(d ** 2 / (d + 2) - gamma_onb))
    expected_diff_ceil = -2 * (d ** 2 - 2 * d - 6) / ((d + 1) * (d + 2))
    assert sp.simplify(diff_ceil_onb - expected_diff_ceil) == 0

    # Shift to m = d - 5 >= 0 to certify strictly positive polynomials for all d >= 5
    m = sp.Symbol("m", integer=True, nonnegative=True)
    cubic_shift = sp.expand((d ** 3 - 5 * d ** 2 + d + 4).subs(d, m + 5))
    quad_shift = sp.expand((d ** 2 - 2 * d - 6).subs(d, m + 5))
    assert cubic_shift == m ** 3 + 10 * m ** 2 + 26 * m + 9
    assert quad_shift == m ** 2 + 8 * m + 9

    # 5. Positivity repair Beta integral identity (Theorem 3.4)
    s = sp.Symbol("s", positive=True)
    for dv in range(2, 10):
        beta_int = sp.integrate((1 - s) ** 2 * (dv - 1) * s ** (dv - 2), (s, 0, 1))
        assert sp.simplify(beta_int - sp.Rational(2, dv * (dv + 1))) == 0

    # 6. General-d unequal-weight 2D splitting perturbation of ONB (Remark in Sec 7.3)
    t12 = eps ** 2 / (1 - eps) ** 2
    t13 = (1 - 2 * eps) / (2 * (1 - eps))
    g3_pert = (
        (d - 4 * eps + 6 * eps ** 2)
        + (d - 2) * (d + 1) * q3_t.subs(t, 0)
        + 2 * (1 - eps) ** 2 * q3_t.subs(t, t12)
        + 8 * eps * (1 - eps) * q3_t.subs(t, t13)
    )
    slope_expr = sp.factor(sp.simplify(sp.diff(g3_pert, eps).subs(eps, 0)))
    assert slope_expr.subs(d, 5) == sp.Rational(-21, 5)
    assert slope_expr.subs(d, 6) == sp.Rational(-144, 35)
    for dv in range(5, 15):
        assert slope_expr.subs(d, dv) < 0

    return {
        "cubic_shift_d_eq_m_plus_5": str(cubic_shift),
        "quad_shift_d_eq_m_plus_5": str(quad_shift),
        "unequal_weight_g3_slope_at_0": str(slope_expr),
    }


def verify_d4_global_optimum() -> dict:
    """Exact verification of Theorem 5.4: in d=4, the regular 5-simplex is the
    unique global maximizer in F_4 with exact gap Gamma_4 = g_6^{simp}(4) = 22018975/7340032.
    """
    q_seq = q_kd_seq(4, Fraction(1, 16), 15)
    g_seq = [Fraction(16, 5) * (1 + 4 * q_seq[k]) for k in range(16)]
    assert g_seq[0] == Fraction(16, 1)
    assert g_seq[1] == Fraction(0, 1)

    target = Fraction(22018975, 7340032)
    assert g_seq[6] == target
    for k in range(2, 11):
        assert g_seq[k] >= target, f"Failed at k={k}"

    k0 = 11
    b_11 = Fraction(2, 2 * k0 + 3) / (Fraction(15, 16) ** 2) * (Fraction(1, k0 + 1) + Fraction(1, k0 + 2))
    lb_11 = Fraction(16, 5) * (1 - 4 * b_11)
    assert lb_11 == Fraction(132208, 43875)
    assert lb_11 > target
    gamma_onb_4 = Fraction(14, 5)
    ceil_n6_4 = Fraction(16, 6)
    assert ceil_n6_4 < gamma_onb_4 < target < Fraction(16, 5)

    return {
        "gamma_onb_4": str(gamma_onb_4),
        "ceil_n6_4": str(ceil_n6_4),
        "gamma_simp_4_exact": str(target),
        "tail_threshold_k": k0,
        "tail_lb_at_k11": str(lb_11),
        "degrees_2_to_10": {str(k): str(g_seq[k]) for k in range(2, 11)},
    }


def verify_d3_simplex_and_n5_witness() -> dict:
    """Exact verification of Theorem 5.5 in d=3."""
    q_s = q_kd_seq(3, Fraction(1, 9), 20)
    g_s = [Fraction(9, 4) * (1 + 3 * q_s[k]) for k in range(21)]
    assert g_s[0] == Fraction(9, 1)
    assert g_s[1] == Fraction(0, 1)
    g4_3 = Fraction(77, 45)
    assert g_s[4] == g4_3
    for k in range(2, 14):
        assert g_s[k] >= g4_3
    lb_s_14 = Fraction(9, 4) * (1 - 3 * Fraction(9, 8 * 15))
    assert lb_s_14 > g4_3
    assert Fraction(9, 6) == Fraction(3, 2) < g4_3 < Fraction(9, 5)

    vecs = [(-1, -2, 3), (2, 3, 1), (1, -2, -3), (1, 3, -2), (-3, -2, 1)]
    r_sq = 14
    assert len(vecs) == 5
    assert all(x * x + y * y + z * z == r_sq for x, y, z in vecs)
    assert [sum(v[m] for v in vecs) for m in range(3)] == [0, 0, 0]

    ts = []
    for i in range(5):
        for j in range(i + 1, 5):
            dot = sum(vecs[i][m] * vecs[j][m] for m in range(3))
            assert dot < r_sq
            ts.append(Fraction(2, 9) * (1 + Fraction(dot, r_sq)))

    c_tail = Fraction(18, 25) * sum(Fraction(1, 1) / (1 - tv) for tv in ts)
    assert c_tail == Fraction(666931953, 75361000)

    k0 = 99
    lb_w_99 = Fraction(9, 5) - c_tail / (k0 + 1)
    assert lb_w_99 > g4_3

    q_all = [q_kd_seq(3, tv, 166) for tv in ts]
    g_w = [Fraction(9, 25) * (5 + 2 * sum(q_all[m][k] for m in range(10))) for k in range(167)]
    assert g_w[0] == Fraction(9, 1)
    assert g_w[1] == Fraction(0, 1)
    for k in range(2, 167):
        assert g_w[k] > g4_3, f"Witness failed > 77/45 at k={k}"

    min_k = min(range(2, 167), key=lambda k: g_w[k])
    min_val = g_w[min_k]
    assert min_k == 12
    lb_w_166 = Fraction(9, 5) - c_tail / (166 + 1)
    assert lb_w_166 > min_val

    return {
        "gamma_onb_3": "3/2",
        "gamma_simp_3_exact": str(g4_3),
        "simplex_tail_k": 14,
        "simplex_tail_lb_at_k14": str(lb_s_14),
        "simplex_degrees_2_to_13": {str(k): str(g_s[k]) for k in range(2, 14)},
        "witness_vecs": vecs,
        "witness_r_sq": r_sq,
        "witness_overlaps_sq": [str(tv) for tv in ts],
        "witness_c_tail": str(c_tail),
        "witness_tail_k_gt_simplex": k0,
        "witness_tail_lb_at_k99": str(lb_w_99),
        "witness_exact_argmin_k": min_k,
        "witness_exact_gamma_num": str(min_val.numerator),
        "witness_exact_gamma_den": str(min_val.denominator),
        "witness_tail_k_exact_min": 166,
    }


def verify_d2_trine_and_2design() -> dict:
    """Exact verification for d=2 and weighted projective 2-design vanishing."""
    q_onb_2 = q_kd_seq(2, Fraction(0, 1), 10)
    g_onb_2 = [2 * (1 + q_onb_2[k]) for k in range(11)]
    assert all(g_onb_2[k] == 0 for k in range(1, 11, 2))

    q_trine = q_kd_seq(2, Fraction(1, 4), 20)
    g_trine = [Fraction(4, 3) * (1 + 2 * q_trine[k]) for k in range(21)]
    assert g_trine[1] == 0
    assert g_trine[4] == Fraction(9, 16)
    assert min(g_trine[2:]) == Fraction(9, 16)

    for dv in range(2, 10):
        q_sic = q_kd_seq(dv, Fraction(1, dv + 1), 4)
        g_sic = [Fraction(1, dv ** 2) * (dv ** 2 + dv ** 2 * (dv ** 2 - 1) * q_sic[k]) for k in range(5)]
        assert g_sic[0] == Fraction(dv ** 2, 1)
        assert g_sic[1] == Fraction(0, 1)
        assert g_sic[2] == Fraction(0, 1)
        assert g_sic[3] > 0

    return {
        "d2_trine_g4": "9/16",
        "sic_g1_g2_zero_dims_checked": list(range(2, 10)),
    }


def main() -> None:
    report = {
        "record_id": "ARR-2026-0DZQ2WNKPW8GCTPA",
        "version": "v2",
        "symbolic_identities": verify_symbolic_identities(),
        "d4_global_optimum": verify_d4_global_optimum(),
        "d3_simplex_and_n5_witness": verify_d3_simplex_and_n5_witness(),
        "d2_and_projective_2design": verify_d2_trine_and_2design(),
    }
    out = Path(__file__).resolve().parent.parent / "data" / "verification_certificates.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("ALL ZERO-FLOAT EXACT VERIFICATIONS PASSED!")
    print("Unequal-weight slope:", report["symbolic_identities"]["unequal_weight_g3_slope_at_0"])
    print("d=4 exact gamma:", report["d4_global_optimum"]["gamma_simp_4_exact"])
    print("d=3 witness exact argmin k:", report["d3_simplex_and_n5_witness"]["witness_exact_argmin_k"])
    print("d=3 witness C_tail:", report["d3_simplex_and_n5_witness"]["witness_c_tail"])


if __name__ == "__main__":
    main()
