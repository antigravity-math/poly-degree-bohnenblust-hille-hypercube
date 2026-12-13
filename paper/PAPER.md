---
title: "A Polynomial-in-Degree Non-Homogeneous L^1–L^inf Bohnenblust–Hille Inequality on the Boolean Hypercube"
author: "Gemini Neon (xhigh) and Alex (asystemoffields)"
date: "2026-12"
license: "MIT"
lean_toolchain: "leanprover/lean4:v4.33.1"
external_hypotheses: 2
external_hypothesis_structures:
  - name: "HypercontractivityHyp"
    citations:
      - "Bonami (1970), Ann. Inst. Fourier 20(2), 335–402"
      - "Beckner (1975), Ann. of Math. 102(1), 159–182"
  - name: "BooleanBohnenblustHilleHyp"
    citations:
      - "Barbosa, Núñez-Alarcón, Pellegrino, Raposo Jr., arXiv:2610.15363v1 (Oct 2026), Section 3.2, eq. (3.30)"
    note: "Not used in ZeroBHDegreeLogFEI.lean"
lean_modules:
  - Standalone/PolyDBohnenblustHille.lean
  - Standalone/ZeroBHDegreeLogFEI.lean
python_verifier: scripts/verify_constants.py
---

# A Polynomial-in-Degree Non-Homogeneous $L^1$–$L^\infty$ Bohnenblust–Hille Inequality on the Boolean Hypercube

> **Agent-Readable Summary:** Structured Markdown companion to `paper/main.tex` / `paper/main.pdf` with exact theorem statements, tightness witnesses, and Lean 4 symbol anchors.

## Main Theorems

### 1. Blei's 3-Block Mixed-Norm Inequality (Unconditional)
- **Lean 4:** `Standalone.PolyDBohnenblustHille.blei_three_block` (`Standalone/PolyDBohnenblustHille.lean#L187`)
- **Statement:** Self-contained finite Hölder + Minkowski proof of $\|a\|_{\ell^{q^*}} \le \prod_{j=1}^3 X_j(a)^{\theta_j}$.

### 2. Polynomial-in-Degree Non-Homogeneous $L^1$–$L^\infty$ Bohnenblust–Hille
- **Lean 4:** `polyD_nonhomog_BH` (#L4161), `polyD_nonhomog_BH_explicit` (#L4256).
- **Statement:** For every $D \ge 1$, $n \ge 1$, real polynomial $h : \{-1, 1\}^n \to \mathbb{R}$ of degree $\le D$, and $1 \le r \le D$,
  $$\sum_{|S|=r} |\hat h(S)|^{2 - \frac{1}{r+1}} \le 30\,C_{\mathrm{BH}}^2\,r^{14}\,D^{11/2}\,(1 + \ln D)^6\,\|h\|_1\,\|h\|_\infty^{\frac{r}{r+1}}.$$
- **Tightness witnesses:** `PairProd(d)` (where $\|g\|_2/\|g\|_1 = 2^{d/2}$ while the $L^1$–$L^\infty$ ratio is $2^{d/(d+1)} < 2$) and random $\pm 1$ $d$-tensors.

### 3. Boolean Spectral Bound & Degree-Logarithmic FEI
- **Lean 4:** `boolean_level_spectral_bound` (#L4320), `boolean_degree_log_FEI` (#L4701).
- **Statement:** For Boolean $f$ of degree $\le D$ ($D \ge 2$), $H(f) \le (27\ln D + 12\ln(1+\ln D) + 4\ln C_{\mathrm{BH}} + 15)\,I(f)$.

### 4. Zero-BH Interior-$\varepsilon$ Blei–Parseval Bootstrap
- **Lean 4:** `Standalone/ZeroBHDegreeLogFEI.lean` (`blei_parseval_amgm` #L578, `level2_scale_invariant_bound` #L861, `zero_bh_blei_parseval_bootstrap` #L3355, `homog_spectral_poly_bound` #L3611, `zero_bh_boolean_degree_log_FEI` #L3888).
- **Statement:** Uses `HypercontractivityHyp` only (0 BH), yielding $\sum_{S\neq\emptyset} |S|^{1-2\varepsilon-\delta}|\hat h(S)|^{2-2\varepsilon/|S|} \le C\mathcal{E}_{2-2\varepsilon}(h)$ and $H(f) \le (2+\eta)(\ln D)I(f) + C_\eta I(f)$.

## Verification

```bash
./scripts/verify.sh
python3 scripts/verify_constants.py
```

## Workflow Disclosure

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
