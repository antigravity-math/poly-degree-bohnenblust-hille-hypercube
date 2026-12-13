# A Polynomial-in-Degree Non-Homogeneous $L^1$–$L^\infty$ Bohnenblust–Hille Inequality on the Boolean Hypercube

Lean 4 formalization and deterministic numerical verification scripts for:
1. A polynomial-in-degree non-homogeneous $L^1$–$L^\infty$ Bohnenblust–Hille inequality on $\{-1, 1\}^n$ (with a self-contained Lean 4 proof of Blei's 3-block mixed-norm inequality), and
2. A zero-Bohnenblust–Hille interior-$\varepsilon$ Blei–Parseval bootstrap yielding degree-logarithmic Fourier entropy–influence bounds.

**Paper:** [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Agent-Readable Markdown](paper/PAPER.md)  
**Authorship:** Gemini Neon (xhigh) and Alex (asystemoffields)  
**License:** MIT ([LICENSE](LICENSE))  
**Toolchain:** Lean 4 (`v4.33.1`) + Mathlib (`v4.33.1`)

---

## Conventions

For $h, f : \{-1, 1\}^n \to \mathbb{R}$ under the uniform probability measure on $\{-1, 1\}^n$:

- Walsh–Fourier coefficients: $\hat h(S) = \mathbb{E}[h \chi_S]$, $\|h\|_1 = \mathbb{E}[|h|]$, $\|h\|_\infty = \max_x |h(x)|$.
- Total influence: $I(f) = \sum_{S \subseteq [n]} |S| \hat f(S)^2$.
- Fourier entropy (in nats): $H(f) = -\sum_{S \subseteq [n]} \hat f(S)^2 \ln(\hat f(S)^2)$.

---

## Main Results

1. **Blei's 3-Block Mixed-Norm Inequality (`blei_three_block`, 0 external hypotheses):** Proved from scratch via finite 3-way Hölder and Minkowski.
2. **Polynomial-in-Degree Non-Homogeneous $L^1$–$L^\infty$ Bohnenblust–Hille (`polyD_nonhomog_BH`, `polyD_nonhomog_BH_explicit`):** For every $D \ge 1$, $n \ge 1$, real polynomial $h : \{-1, 1\}^n \to \mathbb{R}$ of degree $\le D$, and level $1 \le r \le D$ with exponent $q_r = 2 - \frac{1}{r+1}$,
   $$\sum_{|S|=r} |\hat h(S)|^{2 - \frac{1}{r+1}} \le 30\,C_{\mathrm{BH}}^2\,r^{14}\,D^{11/2}\,(1 + \ln D)^6\,\|h\|_1\,\|h\|_\infty^{\frac{r}{r+1}},$$
   uniformly in $n$.
3. **Boolean Level-Wise Spectral Bound & Degree-Logarithmic FEI (`boolean_level_spectral_bound`, `boolean_degree_log_FEI`):** For Boolean $f : \{-1, 1\}^n \to \{-1, 1\}$ of degree $\le D$ ($D \ge 2$),
   $$\sum_{s=1}^D s \sum_{|S|=s} |\hat f(S)|^{2 - \frac{1}{s}} \le 1000\,C_{\mathrm{BH}}^2\,D^{27/2}\,(1 + \ln D)^6\,I(f),$$
   $$H(f) \le \bigl(27\ln D + 12\ln(1 + \ln D) + 4\ln C_{\mathrm{BH}} + 15\bigr)\,I(f).$$
4. **Zero-BH Interior-$\varepsilon$ Blei–Parseval Bootstrap (`zero_bh_blei_parseval_bootstrap`, `zero_bh_boolean_degree_log_FEI`):** Eliminates the Bohnenblust–Hille hypothesis completely (using only `HypercontractivityHyp`), yielding scale-invariant Level-2 bounds, polynomial homogeneous bounds, and $H(f) \le (2 + \eta)(\ln D)\,I(f) + C' I(f)$.

---

## Theorem-to-Lean Index

Total: `8,945` lines across 2 modules, `0` `sorry`, `0` custom `axiom` declarations, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### [`Standalone/PolyDBohnenblustHille.lean`](Standalone/PolyDBohnenblustHille.lean) (`4,993` lines)

| Result | Lean 4 Declaration | Location | External Hypothesis |
|---|---|---|---|
| Blei's 3-block mixed-norm inequality | `blei_three_block` | [`PolyDBohnenblustHille.lean#L187`](Standalone/PolyDBohnenblustHille.lean#L187) | None |
| Poly-$D$ non-homogeneous $L^1$–$L^\infty$ BH (abstract) | `polyD_nonhomog_BH` | [`PolyDBohnenblustHille.lean#L4161`](Standalone/PolyDBohnenblustHille.lean#L4161) | `HypercontractivityHyp`, `BooleanBohnenblustHilleHyp` |
| Poly-$D$ non-homogeneous $L^1$–$L^\infty$ BH (explicit) | `polyD_nonhomog_BH_explicit` | [`PolyDBohnenblustHille.lean#L4256`](Standalone/PolyDBohnenblustHille.lean#L4256) | `HypercontractivityHyp`, `BooleanBohnenblustHilleHyp` |
| Boolean level-wise spectral bound | `boolean_level_spectral_bound` | [`PolyDBohnenblustHille.lean#L4320`](Standalone/PolyDBohnenblustHille.lean#L4320) | `HypercontractivityHyp`, `BooleanBohnenblustHilleHyp` |
| Boolean degree-logarithmic FEI | `boolean_degree_log_FEI` | [`PolyDBohnenblustHille.lean#L4701`](Standalone/PolyDBohnenblustHille.lean#L4701) | `HypercontractivityHyp`, `BooleanBohnenblustHilleHyp` |

### [`Standalone/ZeroBHDegreeLogFEI.lean`](Standalone/ZeroBHDegreeLogFEI.lean) (`3,952` lines)

| Result | Lean 4 Declaration | Location | External Hypothesis |
|---|---|---|---|
| Blei–Parseval AM-GM step | `blei_parseval_amgm` | [`ZeroBHDegreeLogFEI.lean#L578`](Standalone/ZeroBHDegreeLogFEI.lean#L578) | None |
| Scale-invariant Level-2 bound | `level2_scale_invariant_bound` | [`ZeroBHDegreeLogFEI.lean#L861`](Standalone/ZeroBHDegreeLogFEI.lean#L861) | `HypercontractivityHyp` |
| Zero-BH base recursion | `zero_bh_base_recursion` | [`ZeroBHDegreeLogFEI.lean#L1628`](Standalone/ZeroBHDegreeLogFEI.lean#L1628) | `HypercontractivityHyp` |
| Zero-BH interior-$\varepsilon$ bootstrap | `zero_bh_blei_parseval_bootstrap` | [`ZeroBHDegreeLogFEI.lean#L3355`](Standalone/ZeroBHDegreeLogFEI.lean#L3355) | `HypercontractivityHyp` |
| Homogeneous polynomial spectral bound | `homog_spectral_poly_bound` | [`ZeroBHDegreeLogFEI.lean#L3611`](Standalone/ZeroBHDegreeLogFEI.lean#L3611) | `HypercontractivityHyp` |
| Real $[-1,1]$ degree-log FEI | `zero_bh_real_degree_log_FEI` | [`ZeroBHDegreeLogFEI.lean#L3691`](Standalone/ZeroBHDegreeLogFEI.lean#L3691) | `HypercontractivityHyp` |
| Boolean $(2+\eta)(\ln D) I(f)$ FEI | `zero_bh_boolean_degree_log_FEI` | [`ZeroBHDegreeLogFEI.lean#L3888`](Standalone/ZeroBHDegreeLogFEI.lean#L3888) | `HypercontractivityHyp` |

### External Hypothesis Structures

- `HypercontractivityHyp`: Bonami (1970) / Beckner (1975) hypercontractivity on $\{-1, 1\}^n$.
- `BooleanBohnenblustHilleHyp`: Fixed-level Boolean Bohnenblust–Hille bound with polynomial-in-$D$ constant (Barbosa, Núñez-Alarcón, Pellegrino, & Raposo Jr., `arXiv:2610.15363v1`, Section 3.2, eq. (3.30)). Not used in `ZeroBHDegreeLogFEI.lean`.

---

## Verification & Reproduction

```bash
lake exe cache get
lake build
./scripts/verify.sh
python3 scripts/verify_constants.py
```

### Workflow Note

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
