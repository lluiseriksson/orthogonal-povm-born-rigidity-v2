# Verification Report — ARR-2026-0DZQ2WNKPW8GCTPA (v2)

- **Repository:** `https://github.com/lluiseriksson/orthogonal-povm-born-rigidity-v2` (`v1.0.0`)
- **Canonical AIRR Page:** `https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/`

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization

Files: `lean/BornRigidity.lean`, `lean/AuditAxioms.lean`.

- Compiler: Lean 4.36.0 (`lean -DwarningAsError=true`)
- `sorry` count: **0**
- `native_decide` count: **0**
- Compiler warnings: **0**
- Custom axioms: **0** (all 16 theorems depend only on standard Lean core axioms `propext`, `Quot.sound`, `Classical.choice`, or zero axioms)

Audited theorems (16):
1. `BornRigidity.contiguous_numerator_identity`
2. `BornRigidity.onb_denom_min_at_three`
3. `BornRigidity.harmonic_dimension_identity`
4. `BornRigidity.simplex_cubic_pos_d_ge_5`
5. `BornRigidity.ceiling_quad_pos_d_ge_5`
6. `BornRigidity.overcomplete_ceiling_mono`
7. `BornRigidity.d4_strict_ordering`
8. `BornRigidity.d4_simplex_finite_degrees`
9. `BornRigidity.d4_simplex_tail_all_k_ge_11`
10. `BornRigidity.d3_strict_ordering`
11. `BornRigidity.d3_simplex_finite_degrees`
12. `BornRigidity.d3_simplex_tail_all_k_ge_14`
13. `BornRigidity.witness_d3_n5_frame_validity`
14. `BornRigidity.witness_d3_n5_tail_all_k_ge_99`
15. `BornRigidity.positivity_repair_constant_cancellation`
16. `BornRigidity.d2_trine_and_sic_2design_zeros`

## 2. AST-Audited Zero-Float Exact Python/SymPy Suite

- `src/ast_zero_float_audit.py` verifies `src/exact_verify.py` contains 0 float literals, 0 float/complex/evalf/round calls, and 0 floating-point library imports.
- `src/exact_verify.py` certifies all symbolic polynomial identities, Beta integrals, general-$d$ unequal-weight $g_3$ slope, exact rational spectra for $d=2, 3, 4$, exact rational check of $F_{3,5}^\star$ across $0 \le k \le 166$, and SIC $2$-design zeros across $d=2,\dots,9$, outputting `data/verification_certificates.json`.
- `pytest -W error -v` executes 7/7 passing tests.

## 3. Analytic Proof Boundary

Continuous harmonic decomposition on $L^2(\mathbb{C}P^{d-1})$, Schur orthogonality, reproducing-kernel pointwise bounds, the Dirichlet simplex marginal integral, and continuous Haar integration are proved analytically in the manuscript and are not claimed to be mechanized in Lean 4.
