#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures and deterministic seeded diagnostics
for ARR-2026-0DZQ2WNKPW8GCTPA (v2).
"""
from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from exact_verify import q_kd_seq

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
DATA_DIR = ROOT / "data"
FIG_DIR.mkdir(parents=True, exist_ok=True)
DATA_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def compute_exact_curves(k_max: int = 24) -> dict:
    """Compute exact spectra from exact_verify.q_kd_seq."""
    res = {}
    for d in [3, 4, 5, 6]:
        q_onb = q_kd_seq(d, Fraction(0, 1), k_max)
        g_onb = [float(d * (1 + (d - 1) * q_onb[k])) for k in range(k_max + 1)]

        q_simp = q_kd_seq(d, Fraction(1, d * d), k_max)
        g_simp = [float(Fraction(d * d, d + 1) * (1 + d * q_simp[k])) for k in range(k_max + 1)]

        q_sic = q_kd_seq(d, Fraction(1, d + 1), k_max)
        g_sic = [float(Fraction(1, d * d) * (d * d + d * d * (d * d - 1) * q_sic[k])) for k in range(k_max + 1)]

        res[d] = {"onb": g_onb, "simp": g_simp, "sic": g_sic}

    # d=3, N=5 witness F_{3,5}^* (R=14)
    vecs = [(-1, -2, 3), (2, 3, 1), (1, -2, -3), (1, 3, -2), (-3, -2, 1)]
    ts = []
    for i in range(5):
        for j in range(i + 1, 5):
            dot = sum(vecs[i][m] * vecs[j][m] for m in range(3))
            ts.append(Fraction(2, 9) * (1 + Fraction(dot, 14)))
    q_all = [q_kd_seq(3, tv, k_max) for tv in ts]
    g_w = [float(Fraction(9, 25) * (5 + 2 * sum(q_all[m][k] for m in range(10)))) for k in range(k_max + 1)]
    res[3]["witness_n5"] = g_w
    return res


def make_figure1(curves: dict) -> None:
    """Figure 1: 2x2 panel of all-degree spectra g_k(F) for d = 3, 4, 5, 6."""
    ks = np.arange(2, 21)
    fig, axes = plt.subplots(2, 2, figsize=(10.2, 6.6), dpi=300)
    dims = [3, 4, 5, 6]
    panel_labels = ["(a)", "(b)", "(c)", "(d)"]
    titles = [
        r"$d=3$: $N=5$ witness beats simplex & ONB",
        r"$d=4$: Regular $5$-simplex uniquely optimal",
        r"$d=5$: Sharp transition — ONB uniquely optimal",
        r"$d=6$: ONB dominates all overcomplete seeds",
    ]

    for ax, d, plab, ttl in zip(axes.flat, dims, panel_labels, titles):
        onb = np.array(curves[d]["onb"][2:21])
        simp = np.array(curves[d]["simp"][2:21])
        sic = np.array(curves[d]["sic"][2:21])

        ax.plot(ks, onb, "-o", color="#1b4f72", lw=1.7, ms=4.0, label=rf"ONB ($N={d}$)")
        ax.plot(ks, simp, "-s", color="#b03a2e", lw=1.7, ms=3.8, label=rf"Regular simplex ($N={d+1}$)")
        if d == 3:
            wit = np.array(curves[3]["witness_n5"][2:21])
            ax.plot(ks, wit, "-^", color="#1e8449", lw=1.7, ms=4.0, label=r"Witness $F_{3,5}^\star$ ($N=5$)")
        ax.plot(ks, sic, "--d", color="#7d3c98", lw=1.3, ms=3.4, alpha=0.85, label=rf"SIC 2-design ($N={d**2}$, $g_2=0$)")

        # Reference horizontal lines
        gamma_onb = d - 6.0 / (d + 1.0)
        ceil_d2 = d * d / (d + 2.0)
        ax.axhline(gamma_onb, color="#1b4f72", ls=":", lw=1.1, alpha=0.75)
        ax.axhline(ceil_d2, color="#616a6b", ls="-.", lw=1.0, alpha=0.75,
                   label=rf"Ceiling $d^2/(d+2)={d**2}/{d+2}$")

        # Mark minima
        ax.scatter([3], [gamma_onb], color="#1b4f72", s=45, zorder=6, edgecolors="white", lw=0.7)
        if d == 3:
            ax.scatter([4], [77.0 / 45.0], color="#b03a2e", s=45, zorder=6, edgecolors="white", lw=0.7)
            ax.scatter([12], [curves[3]["witness_n5"][12]], color="#1e8449", s=48, zorder=6, edgecolors="white", lw=0.7)
        elif d == 4:
            ax.scatter([6], [22018975.0 / 7340032.0], color="#b03a2e", s=48, zorder=6, edgecolors="white", lw=0.7)
        else:
            ax.scatter([3], [curves[d]["simp"][3]], color="#b03a2e", s=45, zorder=6, edgecolors="white", lw=0.7)

        ax.set_title(f"{plab} {ttl}", pad=7, fontweight="bold")
        ax.set_xlabel(r"Projective harmonic degree $k$")
        ax.set_ylabel(r"Squared singular value $g_k(F)$")
        ax.set_xticks(range(2, 21, 2))
        ax.grid(True, ls=":", alpha=0.35)
        ax.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor="#d5d8dc")

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig1_spectra.pdf", bbox_inches="tight")
    plt.close(fig)


def make_figure2() -> dict:
    """Figure 2: (a) Dimension-by-dimension phase diagram d=2..12;
    (b) Quantitative positivity-repair upper bound & empirical negative-cap envelope.
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.3), dpi=300)

    # Panel (a): Phase diagram d = 2..12
    ds = np.arange(2, 13)
    gamma_onb = [d - 6.0 / (d + 1.0) for d in ds]
    ceil_n_d2 = [d * d / (d + 2.0) for d in ds]
    # Exact/tight simplex gaps: for d=2: 9/16; d=3: 77/45; d=4: 22018975/7340032; d>=5: g_3^{simp}(d)
    gamma_simp_ub = []
    for d in ds:
        if d == 2:
            gamma_simp_ub.append(9.0 / 16.0)
        elif d == 3:
            gamma_simp_ub.append(77.0 / 45.0)
        elif d == 4:
            gamma_simp_ub.append(22018975.0 / 7340032.0)
        else:
            # g_3^{simp}(d) is exact upper bound (and in fact minimum for d>=5)
            g3 = (d + 3) * (d**4 - 4 * d**3 + 7 * d**2 + 2 * d - 8) / (d**4)
            gamma_simp_ub.append(g3)

    ax1.axvspan(1.7, 4.5, color="#fdebd0", alpha=0.45, label=r"Overcomplete wins ($d \leq 4$)")
    ax1.axvspan(4.5, 12.3, color="#d6eaf8", alpha=0.42, label=r"ONB uniquely optimal ($d \geq 5$)")
    ax1.axvline(4.5, color="#2c3e50", ls="--", lw=1.1)

    ax1.plot(ds, gamma_onb, "-o", color="#1b4f72", lw=2.0, ms=5.0, label=r"ONB $\gamma^{\mathrm{ONB}}(d)=d-\frac{6}{d+1}$")
    ax1.plot(ds, gamma_simp_ub, "-s", color="#b03a2e", lw=1.8, ms=4.5, label=r"Regular $(d+1)$-simplex ($g_{k_*}^{\mathrm{simp}}$)")
    ax1.plot(ds[1:], ceil_n_d2[1:], "--^", color="#5d6d7e", lw=1.4, ms=4.0, label=r"$N \geq d+2$ ceiling $d^2/(d+2)$")
    ax1.scatter([3], [1.74657503], color="#1e8449", marker="*", s=130, zorder=8,
                edgecolors="black", lw=0.5, label=r"$d=3, N=5$ witness $F_{3,5}^\star$ ($\approx 1.7466$)")

    ax1.set_title(r"(a) Exact phase transition across dimension $d$", pad=7, fontweight="bold")
    ax1.set_xlabel(r"Hilbert-space dimension $d$")
    ax1.set_ylabel(r"All-degree Born-rigidity gap $\gamma(F)$")
    ax1.set_xticks(ds)
    ax1.set_xlim(1.7, 12.3)
    ax1.set_ylim(-0.2, 12.2)
    ax1.grid(True, ls=":", alpha=0.35)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.93, edgecolor="#d5d8dc", fontsize=7.6)

    # Panel (b): Positivity repair Theorem 3.4 bound vs empirical negative-cap lower envelope
    # For A = diag(-eta, (1+eta)/(d-1), ..., (1+eta)/(d-1)) and f = max(0, q_A) in [0,1]:
    # ||f - q_A||_2 = ||(q_A)_-||_2 = sqrt(2/(d(d+1))) * eta^{(d+1)/2} / (eta + (1+eta)/(d-1))^{(d-1)/2}
    # and ||q_A - q_rho||_2 for rho = A_+ / Tr(A_+) = diag(0, 1/(d-1), ..., 1/(d-1)):
    # A - rho = diag(-eta, eta/(d-1), ..., eta/(d-1)) => Tr((A-rho)^2) = eta^2 * d/(d-1)
    # => ||q_A - q_rho||_2 = eta / sqrt((d-1)(d+1))!
    deltas = np.logspace(-5, -1, 200)
    colors = {3: "#1e8449", 4: "#b03a2e", 5: "#1b4f72", 6: "#7d3c98"}
    diag_repair = {}

    for d in [3, 4, 5, 6]:
        ub = deltas + (d - 1) * (deltas ** (2.0 / (d + 1.0)))
        ax2.loglog(deltas, ub, "-", color=colors[d], lw=1.7,
                   label=rf"Thm 3.4 bound ($d={d}$)")

        # Exact negative-cap realization f = max(0, q_A) for spectrum (-eta, (1+eta)/(d-1), ...)
        etas = np.logspace(-3.5, -0.4, 60)
        M_vals = (1.0 + etas) / (d - 1.0)
        delta_emp = np.sqrt(2.0 / (d * (d + 1.0))) * (etas ** ((d + 1.0) / 2.0)) / ((etas + M_vals) ** ((d - 1.0) / 2.0))
        repair_emp = np.sqrt(delta_emp**2 + (etas**2) / ((d - 1.0) * (d + 1.0)))
        mask = (delta_emp >= 1e-5) & (delta_emp <= 1e-1)
        ax2.loglog(delta_emp[mask], repair_emp[mask], "--", color=colors[d], lw=1.2, alpha=0.8)
        diag_repair[f"d={d}"] = {
            "sample_delta": float(delta_emp[mask][len(delta_emp[mask]) // 2]),
            "exact_cap_dist_to_rho": float(repair_emp[mask][len(repair_emp[mask]) // 2]),
            "thm34_upper_bound": float(
                delta_emp[mask][len(delta_emp[mask]) // 2]
                + (d - 1) * (delta_emp[mask][len(delta_emp[mask]) // 2] ** (2.0 / (d + 1.0)))
            ),
        }

    ax2.plot([], [], "--", color="#424949", lw=1.2, label=r"Realized cap $f=(q_A)_+$ (exact slope $\frac{2}{d+1}$)")
    ax2.set_title(r"(b) Positivity repair: $\|f - q_\rho\|_{L^2}$ vs affine defect $\delta$", pad=7, fontweight="bold")
    ax2.set_xlabel(r"Affine $L^2$ defect $\delta = \|f - q_A\|_{L^2(X_d)}$")
    ax2.set_ylabel(r"Physical Born-cone distance $\|f - q_\rho\|_{L^2(X_d)}$")
    ax2.grid(True, which="both", ls=":", alpha=0.35)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.93, edgecolor="#d5d8dc", fontsize=7.5)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig2_phase_repair.pdf", bbox_inches="tight")
    plt.close(fig)
    return diag_repair


def run_seeded_haar_diagnostics(seed: int = 20261206) -> dict:
    """Deterministic seeded Monte Carlo check of Theorem 3.1 (Haar average vs exact g_k(F))
    and Proposition 3.5 (exactness on a finite unitary 2-design: single-qubit Clifford group).
    """
    rng = np.random.default_rng(seed)

    # 1. Haar Monte Carlo check for d=4 ONB and regular 5-simplex at k=2,3
    # Using zonal harmonic f_k(x) = sqrt(D_{k,d}) Q_{k,d}(|<e_0, x>|^2), ||f_k||_{L^2} = 1!
    d = 4
    n_samples = 20000
    # Sample Haar unitaries U in U(4) via QR decomposition with positive R diag
    Z = (rng.normal(size=(n_samples, d, d)) + 1j * rng.normal(size=(n_samples, d, d))) / np.sqrt(2.0)
    Q_mats, R_mats = np.linalg.qr(Z)
    diag_R = np.diagonal(R_mats, axis1=1, axis2=2)
    phases = diag_R / np.abs(diag_R)
    U_haar = Q_mats * phases[:, None, :]

    # For f_k(x) = sqrt(D_{k,4}) Q_{k,4}(|x_0|^2):
    # D_{2,4} = C(5,2)^2 - C(4,1)^2 = 100 - 16 = 84
    # D_{3,4} = C(6,3)^2 - C(5,2)^2 = 400 - 100 = 300
    # Q_{2,4}(t) = 10 t^2 - 8 t + 1? Check: 2F1(-2, 5; 3; 1-t) = 1 - 2*(5/3)(1-t) + (5*6/(3*4))(1-t)^2
    #            = 1 - 10/3 (1-t) + 5/2 (1-t)^2
    def Q2_4(t):
        u = 1.0 - t
        return 1.0 - (10.0 / 3.0) * u + 2.5 * (u ** 2)

    def Q3_4(t):
        u = 1.0 - t
        return 1.0 - 6.0 * u + 10.5 * (u ** 2) - 5.6 * (u ** 3)

    # ONB seed: e_0, e_1, e_2, e_3 with w_i = 1
    # (T_ONB f_k)(U) = sum_{i=0}^3 f_k(U e_i) -> |<e_0, U e_i>|^2 = |U_{0, i}|^2
    t_onb = np.abs(U_haar[:, 0, :]) ** 2  # (n_samples, 4)
    tf2_onb = np.sqrt(84.0) * np.sum(Q2_4(t_onb), axis=1)
    tf3_onb = np.sqrt(300.0) * np.sum(Q3_4(t_onb), axis=1)
    mc_g2_onb = float(np.mean(tf2_onb ** 2))
    mc_g3_onb = float(np.mean(tf3_onb ** 2))
    # Exact: g_2^{ONB}(4) = 4*(1 + 3/6) = 6.0, g_3^{ONB}(4) = 4 - 6/5 = 2.8

    # 2. Exact finite unitary (2K)-design check (Proposition 3.5) in d=2 for K=2:
    # The 60-element projective icosahedral subgroup (binary icosahedral group 2I / {+-I})
    # is a unitary 5-design (>= 2K = 4), so it reproduces g_2 EXACTLY for all K=2 harmonics!
    phi = (1.0 + np.sqrt(5.0)) / 2.0
    # Generators of binary icosahedral group in SU(2):
    # q1 = (phi/2) + (1/(2*phi)) i + (1/2) j  -> SU(2) matrix [[a + i b, c + i d], [-c + i d, a - i b]]
    def su2_from_quat(a, b, c, d_):
        return np.array([[a + 1j * b, c + 1j * d_], [-c + 1j * d_, a - 1j * b]], dtype=complex)
    gens = [
        su2_from_quat(0.5, 0.5, 0.5, 0.5),
        su2_from_quat(phi / 2.0, 1.0 / (2.0 * phi), 0.5, 0.0),
    ]
    group = [np.eye(2, dtype=complex)]
    def in_proj_group(M, grp):
        for G in grp:
            if abs(np.trace(M.conj().T @ G)) > 2.0 - 1e-9:
                return True
        return False
    queue = [np.eye(2, dtype=complex)]
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = cur @ g
            if not in_proj_group(nxt, group):
                group.append(nxt)
                queue.append(nxt)
    assert len(group) == 60
    # Test trine seed in C^2 on k=2 zonal harmonic f_2(x) = sqrt(5) P_2(2|x_0|^2 - 1)
    trine = [
        np.array([1.0, 0.0], dtype=complex),
        np.array([0.5, np.sqrt(3.0) / 2.0], dtype=complex),
        np.array([0.5, -np.sqrt(3.0) / 2.0], dtype=complex),
    ]
    vals_cliff = []
    for U in group:
        s_u = 0.0
        for x in trine:
            ux = U @ x
            t = abs(ux[0]) ** 2
            p2 = 0.5 * (3.0 * (2.0 * t - 1.0) ** 2 - 1.0)
            s_u += (2.0 / 3.0) * np.sqrt(5.0) * p2
        vals_cliff.append(s_u ** 2)
    cliff_g2_trine = float(np.mean(vals_cliff))
    # Exact g_2^{trine}(2) = (4/3)*(1 + 2 * P_2(-1/2)) = (4/3)*(1 + 2*(-1/8)) = 1.0

    return {
        "seed": seed,
        "haar_mc_samples": n_samples,
        "d4_onb_g2_exact": 6.0,
        "d4_onb_g2_mc": round(mc_g2_onb, 4),
        "d4_onb_g3_exact": 2.8,
        "d4_onb_g3_mc": round(mc_g3_onb, 4),
        "icosahedral_5design_size": len(group),
        "d2_trine_g2_exact": 1.0,
        "d2_trine_g2_icosahedral_5design": round(cliff_g2_trine, 12),
    }


def main() -> None:
    curves = compute_exact_curves(24)
    make_figure1(curves)
    repair_diag = make_figure2()
    haar_diag = run_seeded_haar_diagnostics()
    out = DATA_DIR / "diagnostics.json"
    out.write_text(json.dumps({"positivity_repair_check": repair_diag, "haar_and_design_check": haar_diag}, indent=2) + "\n", encoding="utf-8")
    print("FIGURES AND SEEDED DIAGNOSTICS GENERATED SUCCESSFULLY!")
    print(json.dumps(haar_diag, indent=2))


if __name__ == "__main__":
    main()
