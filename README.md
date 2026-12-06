# Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Canonical AIRR Record:** [`ARR-2026-0DZQ2WNKPW8GCTPA` (v2)](https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/)
- **Release Tag:** `v1.0.1`

## Summary of Results

1. **Exact Seed-Orbit Spectrum & Sharp Inverse Bound (Theorems 3.1 & 3.3):** On $L^2(\mathbb{C}P^{d-1})$ ($d \ge 2$), the orbit-normalization transform $T_F$ has squared singular value $g_k(F) = \sum_{i,j} w_i w_j Q_{k,d}(|\langle x_i, x_j\rangle|^2)$ on $\mathcal{H}_k$, giving sharp $L^2$ inverse constant $\gamma(F)^{-1/2}$ ($\gamma = \inf_{k\ge 2} g_k$).
2. **Quantitative Positivity Repair (Theorem 3.4) & Finite Unitary $(2K)$-Designs (Proposition 3.5):** For $f\colon \mathbb{C}P^{d-1} \to [0,1]$, $\mathrm{dist}_{L^2}(f, \mathcal{B}_+) \le \delta + (d-1)\delta^{2/(d+1)}$ with sharp exponent $2/(d+1)$; any finite unitary $(2K)$-design preserves the exact inverse constant on $K$-bandlimited responses.
3. **Elementary Non-Asymptotic Contiguous Jacobi Decay (Lemma 4.1 & Proposition 4.2):** $|Q_{k,d}(t)| \le (d-2)!/((k+1)^{d-2}(1-t)^{d-2})$ for $d \ge 3$, yielding $\lim_{k\to\infty} g_k(F) = \sum_s \beta_s^2$ ($d^2/N$ for outcome-simple equal-trace seeds).
4. **Complete Phase Diagram for $d \ge 3$ (Theorems 5.2, 5.4, 5.5):**
   - $d \ge 5$: Orthonormal bases ($N=d$) uniquely maximize $\gamma(F)$ with $\Gamma_d = d - 6/(d+1)$.
   - $d = 4$: The regular $5$-simplex ($N=5$) uniquely maximizes $\gamma(F)$ with $\Gamma_4 = 22018975/7340032 \approx 2.99985 > 14/5 = \gamma^{\mathrm{ONB}}(4)$.
   - $d = 3$: Regular $4$-simplex achieves $77/45 > 3/2$ (eliminating $N=3$ and $N \ge 6$), and the explicit integer-Bloch Naimark-complement witness $F_{3,5}^\star$ achieves $\gamma(F_{3,5}^\star) = g_{12} \approx 1.74658 > 77/45$, forcing $N^*(3) = 5$.
5. **Projective $2$-Design Obstruction (Proposition 6.1):** Every weighted complex projective $2$-design (including SIC-POVMs and complete MUBs) has $g_2(F) = 0$ and $\gamma(F) = 0$.

## Reproducing All Checks

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 verification (0 sorry, 0 warnings, 0 custom axioms)
cd lean
lean -DwarningAsError=true -o BornRigidity.olean BornRigidity.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. Zero-float AST audit, exact SymPy/Fraction certificates, figures, and pytest
python3 src/ast_zero_float_audit.py
python3 src/exact_verify.py
python3 src/generate_figures.py
pytest -W error -v
```
