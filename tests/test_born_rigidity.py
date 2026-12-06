"""Pytest verification suite for ARR-2026-0DZQ2WNKPW8GCTPA (v2)."""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify
import generate_figures


def test_zero_float_ast_audit() -> None:
    violations = ast_zero_float_audit.audit_file(ROOT / "src" / "exact_verify.py")
    assert violations == [], f"Float violations found: {violations}"


def test_symbolic_identities_exact() -> None:
    res = exact_verify.verify_symbolic_identities()
    assert res["cubic_shift_d_eq_m_plus_5"] == "m**3 + 10*m**2 + 26*m + 9"
    assert res["quad_shift_d_eq_m_plus_5"] == "m**2 + 8*m + 9"
    assert res["unequal_weight_g3_slope_at_0"] == "-3*(d - 2)*(d + 2)*(d + 3)/(d*(d - 1)*(d + 1))"


def test_d4_global_optimum_exact() -> None:
    res = exact_verify.verify_d4_global_optimum()
    assert res["gamma_simp_4_exact"] == "22018975/7340032"
    assert res["tail_threshold_k"] == 11
    assert Fraction(res["tail_lb_at_k11"]) > Fraction(22018975, 7340032)


def test_d3_simplex_and_n5_witness_exact() -> None:
    res = exact_verify.verify_d3_simplex_and_n5_witness()
    assert res["gamma_simp_3_exact"] == "77/45"
    assert res["witness_exact_argmin_k"] == 12
    assert res["witness_c_tail"] == "666931953/75361000"
    gamma_w = Fraction(int(res["witness_exact_gamma_num"]), int(res["witness_exact_gamma_den"]))
    assert gamma_w > Fraction(77, 45)
    assert gamma_w < Fraction(9, 5)


def test_d2_trine_and_2design_exact() -> None:
    res = exact_verify.verify_d2_trine_and_2design()
    assert res["d2_trine_g4"] == "9/16"
    assert res["sic_g1_g2_zero_dims_checked"] == list(range(2, 10))


def test_seeded_haar_and_icosahedral_5design() -> None:
    diag = generate_figures.run_seeded_haar_diagnostics(seed=20261206)
    assert diag["icosahedral_5design_size"] == 60
    assert abs(diag["d2_trine_g2_icosahedral_5design"] - 1.0) < 1e-10
    assert abs(diag["d4_onb_g2_mc"] - 6.0) < 0.25
    assert abs(diag["d4_onb_g3_mc"] - 2.8) < 0.15


def test_certificates_json_present() -> None:
    cert = json.loads((ROOT / "data" / "verification_certificates.json").read_text(encoding="utf-8"))
    assert cert["record_id"] == "ARR-2026-0DZQ2WNKPW8GCTPA"
    assert cert["version"] == "v2"
