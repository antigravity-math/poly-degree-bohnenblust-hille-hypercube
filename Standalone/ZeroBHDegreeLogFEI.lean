import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Standalone.PolyDBohnenblustHille

/-!
# Zero-BH Interior-ε Blei–Parseval Bootstrap & Sharp `(2 + η) (log D) I(f)` Degree-`D` FEI

This file formalizes **Theorem R4-1** and its flagship corollaries (**Corollaries R4-1a, R4-1c,
and R4-1d**) from Round 4 (`fei-xhigh-global`), **eliminating the external Bohnenblust–Hille
hypothesis (`BooleanBohnenblustHilleHyp`) completely** and reducing the leading
degree-`D` FEI constant by **13.5×** (from `27` down to `2 + η` for arbitrary `η > 0`):

- **ONLY external hypothesis:** `HypercontractivityHyp` (Bonami 1970 / Beckner 1975 hypercontractivity
  on `{-1, 1}^n`, imported from `Standalone.PolyDBohnenblustHille`, passed as an explicit structure
  parameter — ZERO `axiom` declarations, ZERO `BooleanBohnenblustHilleHyp`!).

## Main Verified Results (all strictly `[propext, Classical.choice, Quot.sound]`)
1. **`blei_parseval_amgm` (Lemma R4-1.1 — 100% self-contained, 0 external hypotheses):**
   Exact `L`-block mixed-norm Blei–Parseval–AMGM identity with exact cancellation weights
   `β_j = s_j / ((L - 1) r)` for all `L ≥ 2`, `ε ∈ (0, 1/2)`.
2. **`level2_scale_invariant_bound` (Scale-Invariant Level-2 Spectral Bound):**
   For ALL real `h : Cube n → ℝ` (unbounded!) and `ε ∈ (0, 1/2)`:
   `∑_{|S| = 2} |ĥ(S)|^{2 - ε} ≤ (1 - 2ε)^{-(1 - ε)} ‖h^{=2}‖_2^ε · E_{2 - 2ε}(h)`.
3. **`zero_bh_base_recursion` (Lemma R4-1.2):**
   Zero-BH `L = 2` base-case recursion proving `B_r(h)^{q_r} ≤ C_r(ε) E_{2 - 2ε}(h)` for all
   fixed `r ≥ 1` and all `h : Cube n → [-1, 1]`.
4. **`zero_bh_blei_parseval_bootstrap` (Theorem R4-1):**
   For every `ε ∈ (0, 1/2)` and every `δ > 0`, there exists a dimension-free, degree-free constant
   `C > 0` such that for ALL `n : ℕ` and ALL `h : Cube n → [-1, 1]`:
   `∑_{S ≠ ∅} |S|^{1 - 2ε - δ} |ĥ(S)|^{2 - 2ε/|S|} ≤ C · E_{2 - 2ε}(h)`.
5. **`homog_spectral_poly_bound` (Homogeneous Polynomial Spectral Bound):**
   For every real homogeneous degree-`D` (`D ≥ 1`) polynomial `g : Cube n → [-1, 1]`:
   `∑_{|S| = D} |ĝ(S)|^{2 - 2ε/D} ≤ C · D^{2ε + δ} · (1 / D) E_{2 - 2ε}(g)`.
6. **`zero_bh_real_degree_log_FEI` & `zero_bh_boolean_degree_log_FEI` (Zero-BH Degree-Logarithmic FEI):**
   For every Boolean `f : Cube n → {-1, 1}` of degree `≤ D` (`D ≥ 1`) and every `η > 0`,
   there exists `C' > 0` (independent of `n` and `D`) such that:
   `H(f) ≤ (2 + η) (log D) I(f) + C' I(f)`.
-/

namespace Standalone.ZeroBHDegreeLogFEI

open scoped BigOperators
open Finset Standalone.PolyDBohnenblustHille

/-! ### Section 1: Core Definitions & Derivative Energy Identities -/

/-- Level-`r` interior-`ε` exponent `q_r(ε) = 2 - 2ε / r`. -/
noncomputable def qEps (ε : ℝ) (r : ℕ) : ℝ :=
  2 - 2 * ε / (r : ℝ)

/-- Level-`r` spectral sum `B_r(h)^{q_r(ε)} = ∑_{|S| = r} |ĥ(S)|^{q_r(ε)}`. -/
noncomputable def levelSumQε (ε : ℝ) (r : ℕ) {n : ℕ} (h : Cube n → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, |fourierCoeff h S| ^ qEps ε r

/-- `L^p` discrete derivative energy `E_p(h) = ∑_{i=1}^n ‖D_i h‖_p^p`. -/
noncomputable def derivEnergy (p : ℝ) {n : ℕ} (h : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, (lpNorm p (discreteDeriv i h)) ^ p

/-- Non-empty-mode Fourier entropy `H_{≠ ∅}(h) = ∑_{S ≠ ∅} ĥ(S)^2 log(1 / ĥ(S)^2)`. -/
noncomputable def fourierEntropyNonempty {n : ℕ} (h : Cube n → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
    (fourierCoeff h S) ^ 2 * Real.log (1 / (fourierCoeff h S) ^ 2)

private lemma qEps_gt_one {ε : ℝ} {r : ℕ} (hε1 : ε < 1 / 2) (hr : 1 ≤ r) :
    1 < qEps ε r := by
  unfold qEps
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h1 : 2 * ε / (r : ℝ) < 1 := by
    rw [div_lt_one hr_pos]; linarith
  linarith

private lemma qEps_lt_two {ε : ℝ} {r : ℕ} (hε0 : 0 < ε) (hr : 1 ≤ r) :
    qEps ε r < 2 := by
  unfold qEps
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hpos : 0 < 2 * ε / (r : ℝ) := by positivity
  linarith

private lemma qEps_pos {ε : ℝ} {r : ℕ} (hε1 : ε < 1 / 2) (hr : 1 ≤ r) :
    0 < qEps ε r :=
  lt_trans zero_lt_one (qEps_gt_one hε1 hr)

private lemma lpNorm_rpow_self {n : ℕ} {p : ℝ} (hp : 0 < p) (f : Cube n → ℝ) :
    (lpNorm p f) ^ p = expectation (fun x => |f x| ^ p) := by
  unfold lpNorm
  have hnn : 0 ≤ expectation (fun x => |f x| ^ p) :=
    expectation_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) p
  rw [← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma derivEnergy_nonneg {p : ℝ} {n : ℕ} (h : Cube n → ℝ) :
    0 ≤ derivEnergy p h :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (lpNorm_nonneg p _) p

private lemma levelSumQε_nonneg (ε : ℝ) (r : ℕ) {n : ℕ} (h : Cube n → ℝ) :
    0 ≤ levelSumQε ε r h :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

/-- Exact derivative energy identity for sections across any bipartition `(I, univ \ I)`:
`E_{y ∈ Cube (Iᶜ)}[E_p(h(·, y))] = ∑_{i ∈ I} ‖D_i h‖_p^p`. -/
private lemma expectation_derivEnergy_section {n : ℕ} {p : ℝ} (hp : 0 < p)
    (I : Finset (Fin n)) (h : Cube n → ℝ) :
    expectation (fun y : Cube (Finset.univ \ I).card =>
      derivEnergy p (fun x : Cube I.card => h (mergeBipart I x y))) =
    ∑ i ∈ I, (lpNorm p (discreteDeriv i h)) ^ p := by
  unfold derivEnergy
  rw [expectation_sum]
  have hper : ∀ a : Fin I.card,
      expectation (fun y : Cube (Finset.univ \ I).card =>
        (lpNorm p (discreteDeriv a (fun x : Cube I.card => h (mergeBipart I x y)))) ^ p) =
      (lpNorm p (discreteDeriv ((I.orderIsoOfFin rfl) a).1 h)) ^ p := by
    intro a
    set i : Fin n := ((I.orderIsoOfFin rfl) a).1
    have hiI : i ∈ I := ((I.orderIsoOfFin rfl) a).2
    simp_rw [lpNorm_rpow_self hp]
    rw [expectation_bipart I (fun z => |discreteDeriv i h z| ^ p)]
    congr 1; funext y; congr 1; funext x
    have hderiv_eq :
        discreteDeriv a (fun x' : Cube I.card => h (mergeBipart I x' y)) x =
        discreteDeriv i h (mergeBipart I x y) := by
      unfold discreteDeriv
      have hupd : ∀ b : Bool,
          mergeBipart I (Function.update x a b) y = Function.update (mergeBipart I x y) i b := by
        intro b; ext j; unfold mergeBipart
        by_cases hjI : j ∈ I
        · by_cases hji : j = i
          · subst hji
            simp only [hjI, ↓reduceDIte, Function.update_self]
            have hsym : (I.orderIsoOfFin rfl).symm ⟨i, hjI⟩ = a :=
              (I.orderIsoOfFin rfl).symm_apply_apply a
            rw [hsym, Function.update_self]
          · simp only [hjI, ↓reduceDIte, Function.update_of_ne hji]
            have hne : (I.orderIsoOfFin rfl).symm ⟨j, hjI⟩ ≠ a := fun heq => hji (by
              have h1 := congrArg (fun c => ((I.orderIsoOfFin rfl) c).1) heq
              simpa [i] using h1)
            rw [Function.update_of_ne hne]
        · have hji : j ≠ i := fun heq => hjI (heq ▸ hiI)
          simp only [hjI, ↓reduceDIte, Function.update_of_ne hji]
      dsimp only
      rw [hupd true, hupd false]
    rw [hderiv_eq]
  simp_rw [hper]
  let eI : Fin I.card ≃ {i : Fin n // i ∈ I} := (I.orderIsoOfFin rfl).toEquiv
  change ∑ a : Fin I.card, (lpNorm p (discreteDeriv (eI a).1 h)) ^ p =
    ∑ i ∈ I, (lpNorm p (discreteDeriv i h)) ^ p
  rw [Fintype.sum_equiv eI _ (fun j : {i : Fin n // i ∈ I} => (lpNorm p (discreteDeriv j.1 h)) ^ p)
    (fun _ => rfl)]
  exact Finset.sum_coe_sort I (fun i => (lpNorm p (discreteDeriv i h)) ^ p)

/-- Level-1 Fourier coefficient is bounded by `‖D_i h‖_p` for every `p ≥ 1`. -/
private lemma abs_fourierCoeff_singleton_le_lpNorm_deriv {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    (h : Cube n → ℝ) (i : Fin n) :
    |fourierCoeff h {i}| ≤ lpNorm p (discreteDeriv i h) := by
  have hp0 : 0 < p := by linarith
  have hfc : fourierCoeff h {i} = expectation (discreteDeriv i h) := by
    have h1 := fourierCoeff_discreteDeriv i h ∅
    simp only [Finset.notMem_empty, ↓reduceIte] at h1
    rw [show ({i} : Finset (Fin n)) = insert i ∅ by rfl, ← h1]
    unfold fourierCoeff
    have hchi : ∀ x : Cube n, chi ∅ x = 1 := fun x => by unfold chi; simp
    simp_rw [hchi, mul_one]
  rw [hfc]
  have h1 : |expectation (discreteDeriv i h)| ≤ l1Norm (discreteDeriv i h) := by
    unfold expectation l1Norm
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have h2 : l1Norm (discreteDeriv i h) ≤ lpNorm p (discreteDeriv i h) := by
    by_cases hp_eq : p = 1
    · subst hp_eq; unfold l1Norm lpNorm; simp
    · have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp_eq)
      set q : ℝ := p / (p - 1)
      have hq_gt : 1 < q := by
        dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
      have hpq : 1 / p + 1 / q = 1 := by
        dsimp only [q]; field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]; ring
      have h_hold := expectation_mul_le_lpNorm (fun x => |discreteDeriv i h x|) (fun _ => (1 : ℝ))
        hp0 (lt_trans zero_lt_one hq_gt) hpq
      have hL : expectation (fun x => |discreteDeriv i h x| * 1) = l1Norm (discreteDeriv i h) := by
        simp [l1Norm]
      have hR1 : lpNorm p (fun x => |discreteDeriv i h x|) = lpNorm p (discreteDeriv i h) := by
        unfold lpNorm; simp_rw [abs_abs]
      have hR2 : lpNorm q (fun _ : Cube n => (1 : ℝ)) = 1 := by
        unfold lpNorm; simp [expectation_const]
      rw [hL, hR1, hR2, mul_one] at h_hold
      exact h_hold
  exact h1.trans h2

/-- Base level `r = 1`: `B_1(h)^{2 - 2ε} ≤ E_{2 - 2ε}(h)` (for ALL real `h`, even unbounded!). -/
private lemma levelSumQε_one_le_derivEnergy {n : ℕ} {ε : ℝ} (hε1 : ε < 1 / 2) (h : Cube n → ℝ) :
    levelSumQε ε 1 h ≤ derivEnergy (2 - 2 * ε) h := by
  have hp1 : 1 ≤ 2 - 2 * ε := by linarith
  have hp0 : 0 < 2 - 2 * ε := by linarith
  have hq1 : qEps ε 1 = 2 - 2 * ε := by unfold qEps; simp
  unfold levelSumQε derivEnergy
  rw [hq1]
  -- Bijection `Fin n ≃ powersetCard 1 Finset.univ` via `i ↦ {i}`!
  have hbij : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 1, |fourierCoeff h S| ^ (2 - 2 * ε) =
      ∑ i : Fin n, |fourierCoeff h {i}| ^ (2 - 2 * ε) := by
    symm
    refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩
    · intro i₁ _ i₂ _ heq; exact Finset.singleton_injective heq
    · intro S hS
      rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2 with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ _, rfl⟩
    · intro i _; rfl
  rw [hbij]
  refine Finset.sum_le_sum fun i _ =>
    Real.rpow_le_rpow (abs_nonneg _) (abs_fourierCoeff_singleton_le_lpNorm_deriv hp1 h i) hp0.le

/-- For `h` with `linfNorm h ≤ 1` and `p ∈ (0, 2]`, `totalInfluenceF h ≤ derivEnergy p h`. -/
private lemma totalInfluenceF_le_derivEnergy {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    {h : Cube n → ℝ} (hinf : linfNorm h ≤ 1) :
    totalInfluenceF h ≤ derivEnergy p h := by
  rw [← sum_coordInfluenceF h]
  unfold derivEnergy
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lpNorm_rpow_self hp0]
  have hci : coordInfluenceF h i = expectation (fun x => (discreteDeriv i h x) ^ 2) := by
    rw [parseval (discreteDeriv i h)]
    unfold coordInfluenceF
    -- Re-index `{S | i ∈ S}` ↔ `{T | i ∉ T}` via `S ↦ S.erase i`!
    symm
    have hsplit : ∑ T : Finset (Fin n), (fourierCoeff (discreteDeriv i h) T) ^ 2 =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => i ∉ T),
          (fourierCoeff h (insert i T)) ^ 2 := by
      have h1 : ∀ T : Finset (Fin n),
          (fourierCoeff (discreteDeriv i h) T) ^ 2 =
            if i ∉ T then (fourierCoeff h (insert i T)) ^ 2 else 0 := by
        intro T; rw [fourierCoeff_discreteDeriv]; split_ifs <;> ring
      simp_rw [h1, ← Finset.sum_filter]
    rw [hsplit]
    refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
    · intro T hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_insert_self _ _⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : i ∉ T₁ := (Finset.mem_filter.mp hT₁).2
      have h2 : i ∉ T₂ := (Finset.mem_filter.mp hT₂).2
      have := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro S hS
      have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
      exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
        Finset.insert_erase hiS⟩
    · intro _ _; rfl
  rw [hci]
  refine expectation_mono fun x => ?_
  have habs_le1 : |discreteDeriv i h x| ≤ 1 := by
    unfold discreteDeriv
    have h1 := abs_le_linfNorm h (Function.update x i true)
    have h2 := abs_le_linfNorm h (Function.update x i false)
    have htri : |h (Function.update x i true) - h (Function.update x i false)| ≤
        |h (Function.update x i true)| + |h (Function.update x i false)| := abs_sub _ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [← sq_abs, ← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) habs_le1 hp0.le hp2

/-- For Boolean `f` (`f(x) ∈ {-1, 1}`) and any `p > 0`, `derivEnergy p f = totalInfluenceF f`. -/
private lemma derivEnergy_boolean_eq_totalInfluence {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    {f : Cube n → ℝ} (hb : isBoolean f) :
    derivEnergy p f = totalInfluenceF f := by
  rw [← sum_coordInfluenceF f]
  unfold derivEnergy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lpNorm_rpow_self hp0]
  have hpt : ∀ x : Cube n, |discreteDeriv i f x| ^ p = |discreteDeriv i f x| := by
    intro x
    unfold discreteDeriv
    rcases hb (Function.update x i true) with h1 | h1 <;>
    rcases hb (Function.update x i false) with h2 | h2 <;>
    (simp [h1, h2, Real.zero_rpow hp0.ne']; try norm_num)
  simp_rw [hpt]
  exact l1Norm_discreteDeriv_eq_influence i hb

/-! ### Section 2: General `L`-Block Mixed-Norm Blei–Parseval–AMGM (`Lemma R4-1.1`) -/

/-- General weighted `N`-term Hölder inequality via weighted AM–GM (`0` induction needed!):
for `θ : Fin N → ℝ` with `0 < θ j`, `∑ j, θ j = 1`, and nonnegative `f : Fin N → α → ℝ`:
`∑ x ∈ s, ∏ j, (f j x) ^ (θ j) ≤ ∏ j, (∑ x ∈ s, f j x) ^ (θ j)`. -/
private lemma finset_holder_weighted {N : ℕ} {α : Type*} (s : Finset α)
    (θ : Fin N → ℝ) (hθ_pos : ∀ j, 0 < θ j) (hθ_sum : ∑ j : Fin N, θ j = 1)
    (f : Fin N → α → ℝ) (hf : ∀ j, ∀ x ∈ s, 0 ≤ f j x) :
    ∑ x ∈ s, ∏ j : Fin N, (f j x) ^ (θ j) ≤
      ∏ j : Fin N, (∑ x ∈ s, f j x) ^ (θ j) := by
  by_cases hzero : ∃ j₀ : Fin N, ∑ x ∈ s, f j₀ x = 0
  · rcases hzero with ⟨j₀, hj₀⟩
    have hf0 : ∀ x ∈ s, f j₀ x = 0 := fun x hx =>
      (Finset.sum_eq_zero_iff_of_nonneg (hf j₀)).mp hj₀ x hx
    have hlhs : ∑ x ∈ s, ∏ j : Fin N, (f j x) ^ (θ j) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        rw [hf0 x hx, Real.zero_rpow (hθ_pos j₀).ne'])
    rw [hlhs]
    exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (Finset.sum_nonneg (hf j)) _
  · push Not at hzero
    have hS_pos : ∀ j : Fin N, 0 < ∑ x ∈ s, f j x := fun j =>
      lt_of_le_of_ne (Finset.sum_nonneg (hf j)) (Ne.symm (hzero j))
    set P : ℝ := ∏ j : Fin N, (∑ x ∈ s, f j x) ^ (θ j)
    have hP_pos : 0 < P := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hS_pos j) _
    have hpt : ∀ x ∈ s,
        (∏ j : Fin N, (f j x) ^ (θ j)) / P ≤ ∑ j : Fin N, θ j * (f j x / ∑ y ∈ s, f j y) := by
      intro x hx
      have hdiv : (∏ j : Fin N, (f j x) ^ (θ j)) / P =
          ∏ j : Fin N, (f j x / ∑ y ∈ s, f j y) ^ (θ j) := by
        dsimp only [P]
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ => (Real.div_rpow (hf j x hx) (hS_pos j).le _).symm
      rw [hdiv]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ θ
        (fun j => f j x / ∑ y ∈ s, f j y)
        (fun j _ => (hθ_pos j).le) hθ_sum
        (fun j _ => div_nonneg (hf j x hx) (hS_pos j).le)
    have hsum_le : (∑ x ∈ s, ∏ j : Fin N, (f j x) ^ (θ j)) / P ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ x ∈ s, (∏ j : Fin N, (f j x) ^ (θ j)) / P
          ≤ ∑ x ∈ s, ∑ j : Fin N, θ j * (f j x / ∑ y ∈ s, f j y) := Finset.sum_le_sum hpt
        _ = ∑ j : Fin N, θ j * ((∑ x ∈ s, f j x) / ∑ y ∈ s, f j y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, Finset.sum_div]
        _ = ∑ j : Fin N, θ j := Finset.sum_congr rfl fun j _ => by
            rw [div_self (hS_pos j).ne', mul_one]
        _ = 1 := hθ_sum
    exact (div_le_one hP_pos).mp hsum_le

/-- Recursive iterated mixed norm `‖a‖_{ℓ^{p_0}(U_0) ⋯ ℓ^{p_{m-1}}(U_{m-1})}` on finite `m`-arrays. -/
noncomputable def iterNorm {α : Type*} :
    ∀ {m : ℕ}, (Fin m → Finset α) → (Fin m → ℝ) → ((Fin m → α) → ℝ) → ℝ
  | 0, _, _, a => |a Fin.elim0|
  | _ + 1, U, p, a =>
      (∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun k => p k.succ)
        (fun rest => a (Fin.cons x rest))) ^ (p 0)) ^ ((p 0)⁻¹)

private lemma iterNorm_nonneg {α : Type*} :
    ∀ {m : ℕ} (U : Fin m → Finset α) (p : Fin m → ℝ) (a : (Fin m → α) → ℝ),
      0 ≤ iterNorm U p a
  | 0, _, _, _ => abs_nonneg _
  | _ + 1, _, _, _ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (iterNorm_nonneg _ _ _) _) _

/-- Constant-exponent `iterNorm` equals the flat `ℓ^q` norm on `Fintype.piFinset U`. -/
private lemma iterNorm_const_rpow {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (U : Fin m → Finset α) {q : ℝ} (_hq : 0 < q) (a : (Fin m → α) → ℝ),
      (iterNorm U (fun _ => q) a) ^ q = ∑ u ∈ Fintype.piFinset U, |a u| ^ q
  | 0, U, q, _hq, a => by
      simp only [iterNorm]
      have hpi : Fintype.piFinset U = {Fin.elim0} := by
        ext u; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim _ _, fun _ k => k.elim0⟩
      rw [hpi, Finset.sum_singleton]
  | m + 1, U, q, hq, a => by
      simp only [iterNorm]
      have hnn : 0 ≤ ∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun _ => q)
          (fun rest => a (Fin.cons x rest))) ^ q :=
        Finset.sum_nonneg fun x _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _
      rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hq.ne', Real.rpow_one]
      simp_rw [iterNorm_const_rpow (fun k => U k.succ) hq]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [Fintype.mem_piFinset] at h2 ⊢
        intro k; refine Fin.cases h1 (fun j => h2 j) k
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (by simpa using congrFun heq 0)
          (funext fun j => by simpa using congrFun heq j.succ)
      · intro u hu
        rw [Fintype.mem_piFinset] at hu
        exact ⟨(u 0, fun j => u j.succ),
          Finset.mem_product.mpr ⟨hu 0, Fintype.mem_piFinset.mpr fun j => hu j.succ⟩,
          by ext k; refine Fin.cases rfl (fun _ => rfl) k⟩
      · intro _ _; rfl

/-- Multilinear `N`-term mixed-norm Hölder inequality for `iterNorm` (induction on `m`). -/
private lemma iterNorm_holder {α : Type*} {N : ℕ}
    (θ : Fin N → ℝ) (hθ_pos : ∀ j, 0 < θ j) (hθ_sum : ∑ j : Fin N, θ j = 1) :
    ∀ {m : ℕ} (U : Fin m → Finset α) (P : Fin N → Fin m → ℝ) (r : Fin m → ℝ)
      (_hP : ∀ j k, 0 < P j k) (_hr : ∀ k, (r k)⁻¹ = ∑ j : Fin N, θ j / P j k)
      (a : (Fin m → α) → ℝ),
      iterNorm U r a ≤ ∏ j : Fin N, (iterNorm U (P j) a) ^ (θ j)
  | 0, U, P, r, _hP, _hr, a => by
      simp only [iterNorm]
      by_cases ha0 : |a Fin.elim0| = 0
      · rw [ha0]
        have hN : Nonempty (Fin N) := by
          by_contra hem; have : IsEmpty (Fin N) := not_nonempty_iff.mp hem
          simp at hθ_sum
        rcases hN with ⟨j₀⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (Real.zero_rpow (hθ_pos j₀).ne')]
      · have hapos : 0 < |a Fin.elim0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ha0)
        rw [← Real.rpow_sum_of_pos hapos, hθ_sum, Real.rpow_one]
  | m + 1, U, P, r, hP, hr, a => by
      have hr0_inv_pos : 0 < (r 0)⁻¹ := by
        rw [hr 0]
        have hN : Nonempty (Fin N) := by
          by_contra hem; have : IsEmpty (Fin N) := not_nonempty_iff.mp hem
          simp at hθ_sum
        rcases hN with ⟨j₀⟩
        exact lt_of_lt_of_le (div_pos (hθ_pos j₀) (hP j₀ 0))
          (Finset.single_le_sum (fun j _ => div_nonneg (hθ_pos j).le (hP j 0).le) (Finset.mem_univ j₀))
      have hr0_pos : 0 < r 0 := inv_pos.mp hr0_inv_pos
      set w : Fin N → ℝ := fun j => r 0 * θ j / P j 0
      have hw_pos : ∀ j, 0 < w j := fun j => div_pos (mul_pos hr0_pos (hθ_pos j)) (hP j 0)
      have hw_sum : ∑ j : Fin N, w j = 1 := by
        dsimp only [w]
        have hrew : ∀ j : Fin N, r 0 * θ j / P j 0 = r 0 * (θ j / P j 0) := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, ← hr 0, mul_inv_cancel₀ hr0_pos.ne']
      have hinner : ∀ x ∈ U 0,
          (iterNorm (fun k => U k.succ) (fun k => r k.succ) (fun rest => a (Fin.cons x rest))) ^ (r 0) ≤
            ∏ j : Fin N, ((iterNorm (fun k => U k.succ) (fun k => P j k.succ)
              (fun rest => a (Fin.cons x rest))) ^ (P j 0)) ^ (w j) := by
        intro x _
        have hih := iterNorm_holder θ hθ_pos hθ_sum (fun k => U k.succ) (fun j k => P j k.succ)
          (fun k => r k.succ) (fun j k => hP j k.succ) (fun k => hr k.succ)
          (fun rest => a (Fin.cons x rest))
        calc (iterNorm (fun k => U k.succ) (fun k => r k.succ) (fun rest => a (Fin.cons x rest))) ^ (r 0)
            ≤ (∏ j : Fin N, (iterNorm (fun k => U k.succ) (fun k => P j k.succ)
                (fun rest => a (Fin.cons x rest))) ^ (θ j)) ^ (r 0) :=
              Real.rpow_le_rpow (iterNorm_nonneg _ _ _) hih hr0_pos.le
          _ = ∏ j : Fin N, ((iterNorm (fun k => U k.succ) (fun k => P j k.succ)
                (fun rest => a (Fin.cons x rest))) ^ (θ j)) ^ (r 0) :=
              (Real.finsetProd_rpow _ _ (fun j _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _) _).symm
          _ = ∏ j : Fin N, ((iterNorm (fun k => U k.succ) (fun k => P j k.succ)
                (fun rest => a (Fin.cons x rest))) ^ (P j 0)) ^ (w j) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              have hnn := iterNorm_nonneg (fun k => U k.succ) (fun k => P j k.succ)
                (fun rest => a (Fin.cons x rest))
              rw [← Real.rpow_mul hnn, ← Real.rpow_mul hnn]
              congr 1; dsimp only [w]; field_simp [(hP j 0).ne']
      have hsum :
          ∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun k => r k.succ)
            (fun rest => a (Fin.cons x rest))) ^ (r 0) ≤
          ∏ j : Fin N, (∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun k => P j k.succ)
            (fun rest => a (Fin.cons x rest))) ^ (P j 0)) ^ (w j) :=
        (Finset.sum_le_sum hinner).trans
          (finset_holder_weighted (U 0) w hw_pos hw_sum _
            (fun j x _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _))
      simp only [iterNorm]
      calc (∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun k => r k.succ)
              (fun rest => a (Fin.cons x rest))) ^ (r 0)) ^ (r 0)⁻¹
          ≤ (∏ j : Fin N, (∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun k => P j k.succ)
              (fun rest => a (Fin.cons x rest))) ^ (P j 0)) ^ (w j)) ^ (r 0)⁻¹ :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _)
              hsum hr0_inv_pos.le
        _ = ∏ j : Fin N, ((∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun k => P j k.succ)
              (fun rest => a (Fin.cons x rest))) ^ (P j 0)) ^ (w j)) ^ (r 0)⁻¹ :=
            (Real.finsetProd_rpow _ _ (fun j _ => Real.rpow_nonneg
              (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _) _) _).symm
        _ = ∏ j : Fin N, ((∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun k => P j k.succ)
              (fun rest => a (Fin.cons x rest))) ^ (P j 0)) ^ (P j 0)⁻¹) ^ (θ j) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            have hnn : 0 ≤ ∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun k => P j k.succ)
                (fun rest => a (Fin.cons x rest))) ^ (P j 0) :=
              Finset.sum_nonneg fun x _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _
            rw [← Real.rpow_mul hnn, ← Real.rpow_mul hnn]
            congr 1; dsimp only [w]; field_simp [hr0_pos.ne', (hP j 0).ne']

/-- Minkowski norm-swapping: moving `ℓ^2` at slot `j` inward past `ℓ^q` (`0 < q ≤ 2`). -/
private lemma iterNorm_swap_two_inward {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (U : Fin (m + 1) → Finset α) (j : Fin (m + 1)) {q : ℝ}
      (_hq0 : 0 < q) (_hq2 : q ≤ 2) (a : (Fin (m + 1) → α) → ℝ),
      (iterNorm U (fun k => if k = j then (2 : ℝ) else q) a) ^ q ≤
        ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => U (j.succAbove k)),
          (∑ x ∈ U j, (a (Fin.insertNth j x u_rest)) ^ 2) ^ (q / 2)
  | 0, U, j, q, hq0, _hq2, a => by
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      simp only [iterNorm, ↓reduceIte]
      have hnn : 0 ≤ ∑ x ∈ U 0, |a (Fin.cons x Fin.elim0)| ^ (2 : ℝ) :=
        Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
      rw [← Real.rpow_mul hnn, show (2 : ℝ)⁻¹ * q = q / 2 by ring]
      have hpi : Fintype.piFinset (fun k : Fin 0 => U ((0 : Fin 1).succAbove k)) = {Fin.elim0} := by
        ext u; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim _ _, fun _ k => k.elim0⟩
      rw [hpi, Finset.sum_singleton]
      have hsum : ∑ x ∈ U 0, |a (Fin.cons x Fin.elim0)| ^ (2 : ℝ) =
          ∑ x ∈ U 0, (a (Fin.insertNth 0 x Fin.elim0)) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Real.rpow_two, sq_abs]
        congr 2; ext k; refine Fin.cases ?_ (fun j => j.elim0) k
        simp
      rw [hsum]
  | m + 1, U, j, q, hq0, hq2, a => by
      refine Fin.cases ?_ ?_ j
      · -- Case `j = 0`: swap `ℓ^2(U 0)` inward past `ℓ^q(U 1 ... U (m+1))` in ONE call to `finset_minkowski_two_over_u`!
        conv_lhs => rw [iterNorm]
        simp only [↓reduceIte]
        have hconst : (fun k : Fin (m + 1) => if k.succ = (0 : Fin (m + 2)) then (2 : ℝ) else q) = fun _ => q := by
          funext k; simp [Fin.succ_ne_zero k]
        rw [hconst]
        have hnn : 0 ≤ ∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun _ => q)
            (fun rest => a (Fin.cons x rest))) ^ (2 : ℝ) :=
          Finset.sum_nonneg fun x _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _
        rw [← Real.rpow_mul hnn, show (2 : ℝ)⁻¹ * q = q / 2 by ring]
        have hrew : ∀ x ∈ U 0,
            (iterNorm (fun k => U k.succ) (fun _ => q) (fun rest => a (Fin.cons x rest))) ^ (2 : ℝ) =
            (∑ rest ∈ Fintype.piFinset (fun k => U k.succ), |a (Fin.cons x rest)| ^ q) ^ (2 / q) := by
          intro x _
          rw [← iterNorm_const_rpow (fun k => U k.succ) hq0]
          rw [← Real.rpow_mul (iterNorm_nonneg _ _ _), mul_div_cancel₀ _ hq0.ne']
        rw [Finset.sum_congr rfl hrew]
        have hmink := finset_minkowski_two_over_u
          (Fintype.piFinset (fun k : Fin (m + 1) => U k.succ)) (U 0)
          (fun rest x => |a (Fin.cons x rest)|) (fun _ _ _ _ => abs_nonneg _) hq0 hq2
        have hsq : ∀ rest ∈ Fintype.piFinset (fun k : Fin (m + 1) => U k.succ),
            ∑ x ∈ U 0, |a (Fin.cons x rest)| ^ 2 = ∑ x ∈ U 0, (a (Fin.insertNth 0 x rest)) ^ 2 := by
          intro rest _; refine Finset.sum_congr rfl fun x _ => ?_
          rw [sq_abs]; congr 2; ext k; refine Fin.cases (by simp) (fun l => by simp) k
        calc (∑ x ∈ U 0, (∑ rest ∈ Fintype.piFinset (fun k => U k.succ), |a (Fin.cons x rest)| ^ q) ^ (2 / q)) ^ (q / 2)
            ≤ ∑ rest ∈ Fintype.piFinset (fun k => U k.succ), (∑ x ∈ U 0, |a (Fin.cons x rest)| ^ 2) ^ (q / 2) := hmink
          _ = ∑ rest ∈ Fintype.piFinset (fun k => U ((0 : Fin (m + 2)).succAbove k)),
                (∑ x ∈ U 0, (a (Fin.insertNth 0 x rest)) ^ 2) ^ (q / 2) :=
              Finset.sum_congr rfl fun rest hrest => by rw [hsq rest hrest]
      · -- Case `j = j'.succ`: outer slot `0` has exponent `q`, apply IH inside!
        intro j'
        conv_lhs => rw [iterNorm]
        have h0ne : (0 : Fin (m + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        simp only [h0ne, ↓reduceIte]
        have hnn : 0 ≤ ∑ x ∈ U 0, (iterNorm (fun k => U k.succ)
            (fun k => if k.succ = j'.succ then (2 : ℝ) else q) (fun rest => a (Fin.cons x rest))) ^ q :=
          Finset.sum_nonneg fun x _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _
        rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
        have hfeq : (fun k : Fin (m + 1) => if k.succ = j'.succ then (2 : ℝ) else q) =
            (fun k : Fin (m + 1) => if k = j' then (2 : ℝ) else q) := by
          funext k; simp [Fin.succ_inj]
        rw [hfeq]
        have hih_sum :
            ∑ x ∈ U 0, (iterNorm (fun k => U k.succ) (fun k => if k = j' then (2 : ℝ) else q)
              (fun rest => a (Fin.cons x rest))) ^ q ≤
            ∑ x ∈ U 0, ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => U (j'.succAbove k).succ),
              (∑ y ∈ U j'.succ, (a (Fin.cons x (Fin.insertNth j' y u_rest))) ^ 2) ^ (q / 2) :=
          Finset.sum_le_sum fun x _ =>
            iterNorm_swap_two_inward (fun k => U k.succ) j' hq0 hq2 (fun rest => a (Fin.cons x rest))
        refine hih_sum.trans_eq ?_
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rw [Fintype.mem_piFinset] at h2 ⊢
          intro k
          refine Fin.cases ?_ ?_ k
          · simpa [Fin.succ_succAbove_zero] using h1
          · intro k'; simpa [Fin.succ_succAbove_succ] using h2 k'
        · intro p₁ _ p₂ _ heq
          exact Prod.ext (by simpa using congrFun heq 0)
            (funext fun k => by simpa using congrFun heq k.succ)
        · intro u_rest hu
          rw [Fintype.mem_piFinset] at hu
          refine ⟨(u_rest 0, fun k => u_rest k.succ),
            Finset.mem_product.mpr ⟨by simpa [Fin.succ_succAbove_zero] using hu 0,
              Fintype.mem_piFinset.mpr fun k => by simpa [Fin.succ_succAbove_succ] using hu k.succ⟩,
            by ext k; refine Fin.cases rfl (fun _ => rfl) k⟩
        · intro p _
          congr 1; refine Finset.sum_congr rfl fun y _ => ?_
          congr 2; ext k
          refine Fin.cases ?_ ?_ k
          · simp
          · intro k'
            by_cases hkj : k' = j'
            · subst hkj; simp
            · have : ∃ l : Fin m, j'.succAbove l = k' := Fin.exists_succAbove_eq hkj
              rcases this with ⟨l, rfl⟩
              simp [Fin.insertNth_apply_succAbove]

/-- **Lemma R4-1.1 (Elementary `L`-Block Mixed-Norm Blei–Parseval–AMGM Identity, Zero External Hypotheses):**
For any `L = m + 1 ≥ 2` (`1 ≤ m`), `ε ∈ (0, 1/2)`, positive integers `d : Fin (m + 1) → ℕ`
(`1 ≤ d j`), `r := ∑ j, d j`, `s j := r - d j`, and any finite `(m + 1)`-dimensional real array
`a : (Fin (m + 1) → α) → ℝ` on `Fintype.piFinset U` with `∑ u ∈ piFinset U, (a u)^2 ≤ 1`:
```
∑ u ∈ piFinset U, |a u|^{q_r(ε)} ≤
  ∑ j : Fin (m + 1), (s j / (m * r)) * ∑_{u_rest} (∑_{x ∈ U j} a(insertNth j x u_rest)^2)^{q_{s_j}(ε) / 2}.
``` -/
theorem blei_parseval_amgm {α : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (U : Fin (m + 1) → Finset α) (d : Fin (m + 1) → ℕ) (hd : ∀ j, 1 ≤ d j)
    (a : (Fin (m + 1) → α) → ℝ)
    (hl2 : ∑ u ∈ Fintype.piFinset U, (a u) ^ 2 ≤ 1) :
    let r : ℕ := ∑ j : Fin (m + 1), d j
    let s : Fin (m + 1) → ℕ := fun j => r - d j
    ∑ u ∈ Fintype.piFinset U, |a u| ^ qEps ε r ≤
      ∑ j : Fin (m + 1), ((s j : ℝ) / ((m : ℝ) * (r : ℝ))) *
        ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => U (j.succAbove k)),
          (∑ x ∈ U j, (a (Fin.insertNth j x u_rest)) ^ 2) ^ (qEps ε (s j) / 2) := by
  intro r s
  have hr_ge : m + 1 ≤ r := by
    calc m + 1 = ∑ _j : Fin (m + 1), 1 := by simp
      _ ≤ ∑ j : Fin (m + 1), d j := Finset.sum_le_sum fun j _ => hd j
  have hs_ge1 : ∀ j : Fin (m + 1), 1 ≤ s j := fun j => by
    have hsum : d j + ∑ l ∈ Finset.univ.erase j, d l = r :=
      Finset.add_sum_erase Finset.univ d (Finset.mem_univ j)
    have hne : (Finset.univ.erase j : Finset (Fin (m + 1))).Nonempty := by
      have hcard : (Finset.univ.erase j : Finset (Fin (m + 1))).card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
      exact Finset.card_pos.mp (by omega)
    rcases hne with ⟨l₀, hl₀⟩
    have hle : d l₀ ≤ ∑ l ∈ Finset.univ.erase j, d l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl₀
    have := hd l₀
    dsimp only [s]; omega
  have hs_sum : ∑ j : Fin (m + 1), (s j : ℝ) = (m : ℝ) * (r : ℝ) := by
    have hnat : ∑ j : Fin (m + 1), s j = m * r := by
      have h1 : ∑ j : Fin (m + 1), (s j + d j) = ∑ _j : Fin (m + 1), r :=
        Finset.sum_congr rfl fun j _ => by
          have hdj : d j ≤ r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          dsimp only [s]; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
      have h2 : ∑ j : Fin (m + 1), d j = r := rfl
      rw [h2] at h1; linarith
    exact_mod_cast hnat
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set Lr : ℝ := (m : ℝ) + 1
  set D_den : ℝ := (m : ℝ) * (r : ℝ) - Lr * ε
  have hD_pos : 0 < D_den := by
    have h1 : ∑ j : Fin (m + 1), ((s j : ℝ) - ε) = D_den := by
      rw [Finset.sum_sub_distrib, hs_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp only [D_den, Lr]; push_cast; ring
    rw [← h1]
    have hterm : ∀ j : Fin (m + 1), (1 / 2 : ℝ) < (s j : ℝ) - ε := fun j => by
      have h1 : (1 : ℝ) ≤ (s j : ℝ) := by exact_mod_cast hs_ge1 j
      linarith
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / 2)
      ((hterm 0).le.trans (Finset.single_le_sum (f := fun j : Fin (m + 1) => (s j : ℝ) - ε)
        (fun j _ => by linarith [hterm j]) (Finset.mem_univ (0 : Fin (m + 1)))))
  set θ : Fin (m + 1) → ℝ := fun j => ((s j : ℝ) - ε) / D_den
  have hθ_pos : ∀ j, 0 < θ j := fun j => by
    dsimp only [θ]
    have h1 : (1 : ℝ) ≤ (s j : ℝ) := by exact_mod_cast hs_ge1 j
    exact div_pos (by linarith) hD_pos
  have hθ_sum : ∑ j : Fin (m + 1), θ j = 1 := by
    dsimp only [θ]; rw [← Finset.sum_div, Finset.sum_sub_distrib, hs_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show (m : ℝ) * (r : ℝ) - ((m + 1 : ℕ) : ℝ) * ε = D_den by
      dsimp only [D_den, Lr]; push_cast; ring, div_self hD_pos.ne']
  set qstar_inv : ℝ := 1 / 2 + (m : ℝ) * ε / (2 * D_den)
  have hqstar_inv_pos : 0 < qstar_inv := by dsimp only [qstar_inv]; positivity
  set qstar : ℝ := qstar_inv⁻¹
  have hqstar_pos : 0 < qstar := inv_pos.mpr hqstar_inv_pos
  set P : Fin (m + 1) → Fin (m + 1) → ℝ := fun j k => if k = j then 2 else qEps ε (s j)
  have hP_pos : ∀ j k, 0 < P j k := fun j k => by
    dsimp only [P]; split_ifs
    · norm_num
    · exact qEps_pos hε1 (hs_ge1 j)
  have hinv_slot : ∀ k : Fin (m + 1), qstar⁻¹ = ∑ j : Fin (m + 1), θ j / P j k := by
    intro k
    dsimp only [qstar]; rw [inv_inv]
    have hdiff : ∀ j : Fin (m + 1), θ j / qEps ε (s j) - θ j / 2 = ε / (2 * D_den) := by
      intro j
      dsimp only [θ, qEps]
      have hs_pos : (0 : ℝ) < (s j : ℝ) := by exact_mod_cast (by have := hs_ge1 j; omega : 0 < s j)
      have hse_ne : (s j : ℝ) - ε ≠ 0 := by
        have h1 : (1 : ℝ) ≤ (s j : ℝ) := by exact_mod_cast hs_ge1 j
        linarith
      have hq_ne : 2 - 2 * ε / (s j : ℝ) ≠ 0 := (qEps_pos hε1 (hs_ge1 j)).ne'
      field_simp [hs_pos.ne', hD_pos.ne', hse_ne, hq_ne]
      ring
    have hpt : ∀ j : Fin (m + 1),
        θ j / P j k = θ j / 2 + (if j = k then 0 else ε / (2 * D_den)) := by
      intro j; dsimp only [P]
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [if_neg (Ne.symm hjk), if_neg hjk]; linarith [hdiff j]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div, hθ_sum]
    have hsum_ne : ∑ j : Fin (m + 1), (if j = k then (0 : ℝ) else ε / (2 * D_den)) =
        (m : ℝ) * ε / (2 * D_den) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl, zero_add]
      have h1 : ∀ j ∈ Finset.univ.erase k, (if j = k then (0 : ℝ) else ε / (2 * D_den)) = ε / (2 * D_den) :=
        fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    rw [hsum_ne]
  have hblei := iterNorm_holder θ hθ_pos hθ_sum U P (fun _ => qstar) hP_pos hinv_slot a
  set qr : ℝ := qEps ε r
  have hqr_pos : 0 < qr := qEps_pos hε1 (by omega)
  set lam : ℝ := ε / ((m : ℝ) * ((r : ℝ) - ε))
  have hre_pos : 0 < (r : ℝ) - ε := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have h1mlam_eq : 1 - lam = D_den / ((m : ℝ) * ((r : ℝ) - ε)) := by
    dsimp only [lam, D_den, Lr]; field_simp [hm_pos.ne', hre_pos.ne']; ring
  have h1mlam_pos : 0 < 1 - lam := by rw [h1mlam_eq]; positivity
  have hinterp_inv : qr⁻¹ = (1 - lam) * qstar⁻¹ + lam * (2 : ℝ)⁻¹ := by
    dsimp only [qr, qEps, qstar, qstar_inv]
    rw [inv_inv, h1mlam_eq]
    dsimp only [lam]
    have hq_ne : 2 - 2 * ε / (r : ℝ) ≠ 0 := (qEps_pos hε1 (by omega)).ne'
    field_simp [hr_pos.ne', hD_pos.ne', hm_pos.ne', hre_pos.ne', hq_ne]
    ring
  have hparseval_interp :
      ∑ u ∈ Fintype.piFinset U, |a u| ^ qr ≤ (iterNorm U (fun _ => qstar) a) ^ (qr * (1 - lam)) := by
    have h1 : ∀ u ∈ Fintype.piFinset U,
        |a u| ^ qr = (|a u| ^ qstar) ^ (qr * (1 - lam) / qstar) * ((a u) ^ 2) ^ (qr * lam / 2) := by
      intro u _
      rw [← Real.rpow_mul (abs_nonneg _), ← sq_abs (a u), ← Real.rpow_two,
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add' (abs_nonneg _)]
      · congr 1
        have hsum : qstar * (qr * (1 - lam) / qstar) + 2 * (qr * lam / 2) = qr := by
          field_simp [hqstar_pos.ne']; ring
        exact hsum.symm
      · have hsum : qstar * (qr * (1 - lam) / qstar) + 2 * (qr * lam / 2) = qr := by
          field_simp [hqstar_pos.ne']; ring
        rw [hsum]; exact hqr_pos.ne'
    have hw_sum : qr * (1 - lam) / qstar + qr * lam / 2 = 1 := by
      have hq := congrArg (fun x => qr * x) hinterp_inv
      rw [mul_inv_cancel₀ hqr_pos.ne'] at hq
      calc qr * (1 - lam) / qstar + qr * lam / 2
          = qr * ((1 - lam) * qstar⁻¹ + lam * (2 : ℝ)⁻¹) := by ring
        _ = 1 := hq.symm
    have h2 : ∑ u ∈ Fintype.piFinset U, |a u| ^ qr ≤
        (∑ u ∈ Fintype.piFinset U, |a u| ^ qstar) ^ (qr * (1 - lam) / qstar) *
        (∑ u ∈ Fintype.piFinset U, (a u) ^ 2) ^ (qr * lam / 2) := by
      rw [Finset.sum_congr rfl h1]
      have hhold := finset_holder_weighted (Fintype.piFinset U)
        (![qr * (1 - lam) / qstar, qr * lam / 2])
        (fun i => by
          fin_cases i
          · exact div_pos (mul_pos hqr_pos h1mlam_pos) hqstar_pos
          · exact div_pos (mul_pos hqr_pos hlam_pos) two_pos)
        (by simp [Fin.sum_univ_two, hw_sum])
        (![fun u => |a u| ^ qstar, fun u => (a u) ^ 2])
        (fun i u _ => by fin_cases i; exact Real.rpow_nonneg (abs_nonneg _) _; exact sq_nonneg _)
      simpa [Fin.prod_univ_two] using hhold
    have hl2_rpow : (∑ u ∈ Fintype.piFinset U, (a u) ^ 2) ^ (qr * lam / 2) ≤ 1 := by
      calc _ ≤ (1 : ℝ) ^ (qr * lam / 2) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2 (by positivity)
        _ = 1 := Real.one_rpow _
    have hqstar_eq : (∑ u ∈ Fintype.piFinset U, |a u| ^ qstar) ^ (qr * (1 - lam) / qstar) =
        (iterNorm U (fun _ => qstar) a) ^ (qr * (1 - lam)) := by
      rw [← iterNorm_const_rpow U hqstar_pos a, ← Real.rpow_mul (iterNorm_nonneg _ _ _),
          mul_div_cancel₀ _ hqstar_pos.ne']
    calc ∑ u ∈ Fintype.piFinset U, |a u| ^ qr
        ≤ (iterNorm U (fun _ => qstar) a) ^ (qr * (1 - lam)) * 1 := by
          rw [← hqstar_eq]
          exact h2.trans (mul_le_mul_of_nonneg_left hl2_rpow (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _))
      _ = _ := mul_one _
  set β : Fin (m + 1) → ℝ := fun j => (s j : ℝ) / ((m : ℝ) * (r : ℝ))
  have hβ_pos : ∀ j, 0 < β j := fun j => by
    dsimp only [β]
    have hs_pos : (0 : ℝ) < (s j : ℝ) := by exact_mod_cast (by have := hs_ge1 j; omega : 0 < s j)
    positivity
  have hβ_sum : ∑ j : Fin (m + 1), β j = 1 := by
    dsimp only [β]; rw [← Finset.sum_div, hs_sum]
    exact div_self (mul_pos hm_pos hr_pos).ne'
  have hexp_cancel : ∀ j : Fin (m + 1),
      qr * (1 - lam) * θ j = β j * qEps ε (s j) := by
    intro j
    rw [h1mlam_eq]
    dsimp only [qr, θ, β, qEps]
    have hs_pos : (0 : ℝ) < (s j : ℝ) := by exact_mod_cast (by have := hs_ge1 j; omega : 0 < s j)
    field_simp [hr_pos.ne', hs_pos.ne', hm_pos.ne', hre_pos.ne', hD_pos.ne']
  calc ∑ u ∈ Fintype.piFinset U, |a u| ^ qr
      ≤ (iterNorm U (fun _ => qstar) a) ^ (qr * (1 - lam)) := hparseval_interp
    _ ≤ (∏ j : Fin (m + 1), (iterNorm U (P j) a) ^ (θ j)) ^ (qr * (1 - lam)) :=
        Real.rpow_le_rpow (iterNorm_nonneg _ _ _) hblei (mul_pos hqr_pos h1mlam_pos).le
    _ = ∏ j : Fin (m + 1), ((iterNorm U (P j) a) ^ (qEps ε (s j))) ^ (β j) := by
        rw [← Real.finsetProd_rpow _ _ (fun j _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _) _]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hnn := iterNorm_nonneg U (P j) a
        rw [← Real.rpow_mul hnn, ← Real.rpow_mul hnn]
        congr 1; linarith [hexp_cancel j]
    _ ≤ ∑ j : Fin (m + 1), β j * (iterNorm U (P j) a) ^ (qEps ε (s j)) :=
        Real.geom_mean_le_arith_mean_weighted Finset.univ β
          (fun j => (iterNorm U (P j) a) ^ (qEps ε (s j)))
          (fun j _ => (hβ_pos j).le) hβ_sum
          (fun j _ => Real.rpow_nonneg (iterNorm_nonneg _ _ _) _)
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (iterNorm_swap_two_inward U j (qEps_pos hε1 (hs_ge1 j)) (qEps_lt_two hε0 (hs_ge1 j)).le a)
          (hβ_pos j).le

/-! ### Section 2b: Simultaneous & Single-Level Bonami–Beckner Parseval Helpers -/

private lemma l2Norm_homogPart_sq {m : ℕ} (t : ℕ) (G : Cube m → ℝ) :
    (l2Norm (homogPart t G)) ^ 2 =
      ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard t, (fourierCoeff G T) ^ 2 := by
  unfold l2Norm
  rw [Real.sq_sqrt (expectation_nonneg fun _ => sq_nonneg _), parseval]
  have hpt : ∀ T : Finset (Fin m),
      (fourierCoeff (homogPart t G) T) ^ 2 = if T.card = t then (fourierCoeff G T) ^ 2 else 0 := by
    intro T; rw [fourierCoeff_homogPart]; split_ifs <;> ring
  simp_rw [hpt, ← Finset.sum_filter]
  congr 1; ext T; simp [Finset.mem_powersetCard]

/-- Simultaneous Bonami–Beckner Parseval inequality: for `1 < p ≤ 2` and any `G : Cube m → ℝ`,
`∑_{t = 0}^m (p - 1)^t ‖G^{=t}‖_2^2 ≤ ‖G‖_p^2`. -/
private lemma bonami_beckner_simultaneous (hhyp : HypercontractivityHyp)
    {m : ℕ} {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (G : Cube m → ℝ) :
    ∑ t ∈ Finset.range (m + 1), (p - 1) ^ t * (l2Norm (homogPart t G)) ^ 2 ≤ (lpNorm p G) ^ 2 := by
  have hbb := hhyp.contract_to_two G hp1 hp2
  have hsq : (l2Norm (noiseOp (Real.sqrt (p - 1)) G)) ^ 2 ≤ (lpNorm p G) ^ 2 :=
    sq_le_sq' (by linarith [l2Norm_nonneg (noiseOp (Real.sqrt (p - 1)) G), lpNorm_nonneg p G]) hbb
  refine le_trans ?_ hsq
  have hparseval :
      (l2Norm (noiseOp (Real.sqrt (p - 1)) G)) ^ 2 =
        ∑ S : Finset (Fin m), (p - 1) ^ S.card * (fourierCoeff G S) ^ 2 := by
    unfold l2Norm
    rw [Real.sq_sqrt (expectation_nonneg fun _ => sq_nonneg _), parseval]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul,
        Real.sq_sqrt (by linarith : 0 ≤ p - 1)]
  rw [hparseval]
  have hgroup :
      ∑ t ∈ Finset.range (m + 1), (p - 1) ^ t * (l2Norm (homogPart t G)) ^ 2 =
        ∑ S : Finset (Fin m), (p - 1) ^ S.card * (fourierCoeff G S) ^ 2 := by
    simp_rw [l2Norm_homogPart_sq, Finset.mul_sum]
    have hcard_mem : ∀ S : Finset (Fin m), S.card ∈ Finset.range (m + 1) := fun S =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin m) => S.card) (fun S _ => hcard_mem S)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hflt : (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = t) =
        (Finset.univ : Finset (Fin m)).powersetCard t := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hflt]
    refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
  exact hgroup.le

/-- Single-level Bonami–Beckner bound: for `1 < p ≤ 2`, any `t : ℕ`, and any `G : Cube m → ℝ`,
`‖G^{=t}‖_2^2 ≤ (p - 1) ^ (-(t : ℝ)) * ‖G‖_p^2`. -/
private lemma bonami_beckner_level (hhyp : HypercontractivityHyp)
    {m : ℕ} {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (t : ℕ) (G : Cube m → ℝ) :
    (l2Norm (homogPart t G)) ^ 2 ≤ (p - 1) ^ (-(t : ℝ)) * (lpNorm p G) ^ 2 := by
  have hp1_pos : 0 < p - 1 := by linarith
  by_cases htm : m < t
  · have h0 : (l2Norm (homogPart t G)) ^ 2 = 0 := by
      rw [l2Norm_homogPart_sq, Finset.powersetCard_eq_empty.mpr (by simpa using htm), Finset.sum_empty]
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg hp1_pos.le _) (sq_nonneg _)
  · push Not at htm
    have hsim := bonami_beckner_simultaneous hhyp hp1 hp2 G
    have hsingle : (p - 1) ^ t * (l2Norm (homogPart t G)) ^ 2 ≤ (lpNorm p G) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun k => (p - 1) ^ k * (l2Norm (homogPart k G)) ^ 2)
        (fun k _ => mul_nonneg (pow_nonneg hp1_pos.le _) (sq_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le htm))) hsim
    have hpow_pos : 0 < (p - 1) ^ t := pow_pos hp1_pos t
    have hinv : (p - 1) ^ (-(t : ℝ)) = ((p - 1) ^ t)⁻¹ := by
      rw [Real.rpow_neg hp1_pos.le, Real.rpow_natCast]
    rw [hinv]
    calc (l2Norm (homogPart t G)) ^ 2
        = ((p - 1) ^ t)⁻¹ * ((p - 1) ^ t * (l2Norm (homogPart t G)) ^ 2) := by
            field_simp [hpow_pos.ne']
      _ ≤ ((p - 1) ^ t)⁻¹ * (lpNorm p G) ^ 2 :=
            mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr hpow_pos.le)

/-! ### Section 3: Scale-Invariant Level-2 Spectral Bound -/

/-- **Scale-Invariant Level-2 Spectral Bound:**
For **every** `n : ℕ`, **every** real function `h : Cube n → ℝ` (unbounded!), and **every**
`ε ∈ (0, 1/2)` (setting `p := 2 - 2ε`), using ONLY Bonami–Beckner hypercontractivity:
```
∑_{|S| = 2} |ĥ(S)|^{2 - ε} ≤ (1 - 2ε)^{-(1 - ε)} · ‖h^{=2}‖_2^ε · E_{2 - 2ε}(h).
``` -/
theorem level2_scale_invariant_bound (hhyp : HypercontractivityHyp)
    {n : ℕ} (h : Cube n → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, |fourierCoeff h S| ^ (2 - ε) ≤
      (1 - 2 * ε) ^ (-(1 - ε)) * (l2Norm (homogPart 2 h)) ^ ε * derivEnergy (2 - 2 * ε) h := by
  set p : ℝ := 2 - 2 * ε
  have hp1 : 1 < p := by dsimp only [p]; linarith
  have hp2 : p ≤ 2 := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  -- Fixed-bipartition `(A, B)` bound (`B = univ \ A`):
  have hbipart : ∀ A : Finset (Fin n),
      let B := Finset.univ \ A
      ∑ i ∈ A, ∑ j ∈ B, |fourierCoeff h {i, j}| ^ (2 - ε) ≤
        (1 / 2 : ℝ) * (1 - 2 * ε) ^ (-(1 - ε)) * (l2Norm (homogPart 2 h)) ^ ε *
          derivEnergy p h := by
    intro A B
    set r : Fin n → ℝ := fun i => Real.sqrt (∑ j ∈ B, (fourierCoeff h {i, j}) ^ 2)
    set c : Fin n → ℝ := fun j => Real.sqrt (∑ i ∈ A, (fourierCoeff h {i, j}) ^ 2)
    have hr_nn : ∀ i, 0 ≤ r i := fun _ => Real.sqrt_nonneg _
    have hc_nn : ∀ j, 0 ≤ c j := fun _ => Real.sqrt_nonneg _
    -- Step 1: 4-term weighted Hölder with weights `((1-ε)/2, (1-ε)/2, ε/2, ε/2)` over `A × B`!
    set S_r : ℝ := ∑ i ∈ A, (r i) ^ p
    set S_c : ℝ := ∑ j ∈ B, (c j) ^ p
    set S_M : ℝ := ∑ i ∈ A, ∑ j ∈ B, (fourierCoeff h {i, j}) ^ 2
    have h4holder : ∑ i ∈ A, ∑ j ∈ B, |fourierCoeff h {i, j}| ^ (2 - ε) ≤
        S_r ^ (1 / 2 : ℝ) * S_c ^ (1 / 2 : ℝ) * S_M ^ (ε / 2) := by
      have hpt : ∀ p_ij ∈ A ×ˢ B,
          |fourierCoeff h {p_ij.1, p_ij.2}| ^ (2 - ε) =
            ((if r p_ij.1 = 0 then (0 : ℝ) else (fourierCoeff h {p_ij.1, p_ij.2}) ^ 2 / (r p_ij.1) ^ (2 * ε))) ^ ((1 - ε) / 2) *
            ((if c p_ij.2 = 0 then (0 : ℝ) else (fourierCoeff h {p_ij.1, p_ij.2}) ^ 2 / (c p_ij.2) ^ (2 * ε))) ^ ((1 - ε) / 2) *
            ((r p_ij.1) ^ p * (c p_ij.2) ^ p) ^ (ε / 2) *
            ((fourierCoeff h {p_ij.1, p_ij.2}) ^ 2) ^ (ε / 2) := by
        intro ⟨i, j⟩ hij
        rcases Finset.mem_product.mp hij with ⟨hiA, hjB⟩
        by_cases hM0 : fourierCoeff h {i, j} = 0
        · simp [hM0, Real.zero_rpow (by linarith : (2 - ε) ≠ 0),
                Real.zero_rpow (by linarith : (ε / 2) ≠ 0)]
        · have hM_pos : 0 < |fourierCoeff h {i, j}| := abs_pos.mpr hM0
          have hr_pos : 0 < r i := Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_ne_zero hM0)
            (Finset.single_le_sum (f := fun j' => (fourierCoeff h {i, j'}) ^ 2) (fun _ _ => sq_nonneg _) hjB))
          have hc_pos : 0 < c j := Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_ne_zero hM0)
            (Finset.single_le_sum (f := fun i' => (fourierCoeff h {i', j}) ^ 2) (fun _ _ => sq_nonneg _) hiA))
          rw [if_neg hr_pos.ne', if_neg hc_pos.ne']
          rw [Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hr_pos.le _),
              Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hc_pos.le _),
              Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hc_pos.le _)]
          rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hc_pos.le,
              ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hc_pos.le]
          have hr_exp : p * (ε / 2) = 2 * ε * ((1 - ε) / 2) := by dsimp only [p]; ring
          rw [hr_exp]
          have hr_ne : (r i) ^ (2 * ε * ((1 - ε) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
          have hc_ne : (c j) ^ (2 * ε * ((1 - ε) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
          have hcancel :
              ((fourierCoeff h {i, j}) ^ 2) ^ ((1 - ε) / 2) / (r i) ^ (2 * ε * ((1 - ε) / 2)) *
              (((fourierCoeff h {i, j}) ^ 2) ^ ((1 - ε) / 2) / (c j) ^ (2 * ε * ((1 - ε) / 2))) *
              ((r i) ^ (2 * ε * ((1 - ε) / 2)) * (c j) ^ (2 * ε * ((1 - ε) / 2))) *
              ((fourierCoeff h {i, j}) ^ 2) ^ (ε / 2) =
              ((fourierCoeff h {i, j}) ^ 2) ^ ((1 - ε) / 2) *
              ((fourierCoeff h {i, j}) ^ 2) ^ ((1 - ε) / 2) *
              ((fourierCoeff h {i, j}) ^ 2) ^ (ε / 2) := by
            field_simp [hr_ne, hc_ne]
          rw [hcancel, ← sq_abs (fourierCoeff h {i, j}), ← Real.rpow_two,
              ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hM_pos.le,
              ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
          congr 1; ring
      rw [← Finset.sum_product', Finset.sum_congr rfl hpt]
      have hhold := finset_holder_weighted (A ×ˢ B)
        (![(1 - ε) / 2, (1 - ε) / 2, ε / 2, ε / 2])
        (fun k => by fin_cases k <;> dsimp <;> linarith)
        (by simp [Fin.sum_univ_four]; ring)
        (![fun z => if r z.1 = 0 then (0 : ℝ) else (fourierCoeff h {z.1, z.2}) ^ 2 / (r z.1) ^ (2 * ε),
           fun z => if c z.2 = 0 then (0 : ℝ) else (fourierCoeff h {z.1, z.2}) ^ 2 / (c z.2) ^ (2 * ε),
           fun z => (r z.1) ^ p * (c z.2) ^ p,
           fun z => (fourierCoeff h {z.1, z.2}) ^ 2])
        (fun k z _ => by
          fin_cases k <;> dsimp
          · split_ifs; exact le_rfl; positivity
          · split_ifs; exact le_rfl; positivity
          · positivity
          · exact sq_nonneg _)
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue] at hhold
      have hsum1 : ∑ z ∈ A ×ˢ B, (if r z.1 = 0 then (0 : ℝ) else (fourierCoeff h {z.1, z.2}) ^ 2 / (r z.1) ^ (2 * ε)) = S_r := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hri : r i = 0
        · simp [hri, Real.zero_rpow hp_pos.ne']
        · have hr_pos : 0 < r i := lt_of_le_of_ne (hr_nn i) (Ne.symm hri)
          simp only [hri, ↓reduceIte]
          rw [← Finset.sum_div]
          have hsq : ∑ j ∈ B, (fourierCoeff h {i, j}) ^ 2 = (r i) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; dsimp only [r]
            exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
          rw [hsq, ← Real.rpow_sub hr_pos]
      have hsum2 : ∑ z ∈ A ×ˢ B, (if c z.2 = 0 then (0 : ℝ) else (fourierCoeff h {z.1, z.2}) ^ 2 / (c z.2) ^ (2 * ε)) = S_c := by
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hcj : c j = 0
        · simp [hcj, Real.zero_rpow hp_pos.ne']
        · have hc_pos : 0 < c j := lt_of_le_of_ne (hc_nn j) (Ne.symm hcj)
          simp only [hcj, ↓reduceIte]
          rw [← Finset.sum_div]
          have hsq : ∑ i ∈ A, (fourierCoeff h {i, j}) ^ 2 = (c j) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; dsimp only [c]
            exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
          rw [hsq, ← Real.rpow_sub hc_pos]
      have hsum3 : ∑ z ∈ A ×ˢ B, (r z.1) ^ p * (c z.2) ^ p = S_r * S_c := by
        rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      have hsum4 : ∑ z ∈ A ×ˢ B, (fourierCoeff h {z.1, z.2}) ^ 2 = S_M := by
        rw [Finset.sum_product]
      rw [hsum1, hsum2, hsum3, hsum4] at hhold
      have hSr_nn : 0 ≤ S_r := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hr_nn _) _
      have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hc_nn _) _
      have hcomb : S_r ^ ((1 - ε) / 2) * S_c ^ ((1 - ε) / 2) * (S_r * S_c) ^ (ε / 2) =
          S_r ^ (1 / 2 : ℝ) * S_c ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow hSr_nn hSc_nn]
        have h1 : S_r ^ ((1 - ε) / 2) * S_r ^ (ε / 2) = S_r ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add' hSr_nn (by linarith)]; congr 1; ring
        have h2 : S_c ^ ((1 - ε) / 2) * S_c ^ (ε / 2) = S_c ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add' hSc_nn (by linarith)]; congr 1; ring
        calc _ = (S_r ^ ((1 - ε) / 2) * S_r ^ (ε / 2)) * (S_c ^ ((1 - ε) / 2) * S_c ^ (ε / 2)) := by ring
          _ = _ := by rw [h1, h2]
      calc ∑ x ∈ A ×ˢ B, _
          ≤ S_r ^ ((1 - ε) / 2) * S_c ^ ((1 - ε) / 2) * (S_r * S_c) ^ (ε / 2) * S_M ^ (ε / 2) := hhold
        _ = S_r ^ (1 / 2 : ℝ) * S_c ^ (1 / 2 : ℝ) * S_M ^ (ε / 2) := by rw [hcomb]
    -- Step 2: `S_M ≤ ‖h^{=2}‖_2^2` and AM–GM `S_r^{1/2} S_c^{1/2} ≤ (S_r + S_c) / 2`!
    have hSM_le : S_M ≤ (l2Norm (homogPart 2 h)) ^ 2 := by
      rw [l2Norm_homogPart_sq]
      dsimp only [S_M]; rw [← Finset.sum_product']
      have hinj : Set.InjOn (fun z : Fin n × Fin n => ({z.1, z.2} : Finset (Fin n))) (A ×ˢ B : Finset _) := by
        intro z₁ hz₁ z₂ hz₂ heq
        dsimp only at heq
        rcases Finset.mem_product.mp hz₁ with ⟨h1A, h1B⟩
        rcases Finset.mem_product.mp hz₂ with ⟨h2A, h2B⟩
        have hdisj : Disjoint A B := disjoint_sdiff_self_right
        have h1_in : z₁.1 ∈ ({z₂.1, z₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
        have h2_in : z₁.2 ∈ ({z₂.1, z₂.2} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h1eq : z₁.1 = z₂.1 := by
          rcases Finset.mem_insert.mp h1_in with h | h
          · exact h
          · exfalso; exact Finset.disjoint_left.mp hdisj h1A (Finset.mem_singleton.mp h ▸ h2B)
        have h2eq : z₁.2 = z₂.2 := by
          rcases Finset.mem_insert.mp h2_in with h | h
          · exfalso; exact Finset.disjoint_right.mp hdisj h1B (h ▸ h2A)
          · exact Finset.mem_singleton.mp h
        exact Prod.ext h1eq h2eq
      have hsub : (A ×ˢ B).image (fun z : Fin n × Fin n => ({z.1, z.2} : Finset (Fin n))) ⊆
          (Finset.univ : Finset (Fin n)).powersetCard 2 := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨⟨i, j⟩, hij, rfl⟩
        rcases Finset.mem_product.mp hij with ⟨hiA, hjB⟩
        have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hjB).2 (h ▸ hiA)
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
      rw [← Finset.sum_image (f := fun S => (fourierCoeff h S) ^ 2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hAMGM : S_r ^ (1 / 2 : ℝ) * S_c ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (S_r + S_c) := by
      have hSr_nn : 0 ≤ S_r := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hr_nn _) _
      have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hc_nn _) _
      have hsq : 0 ≤ (S_r ^ (1 / 2 : ℝ) - S_c ^ (1 / 2 : ℝ)) ^ 2 := sq_nonneg _
      have h1 : (S_r ^ (1 / 2 : ℝ)) ^ 2 = S_r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hSr_nn]; norm_num
      have h2 : (S_c ^ (1 / 2 : ℝ)) ^ 2 = S_c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hSc_nn]; norm_num
      nlinarith
    -- Step 3: Degree-1 Bonami–Beckner bounds `S_r ≤ (1 - 2ε)^{-(1-ε)} ∑_{i∈A} ‖D_i h‖_p^p` and symmetrically for `S_c`!
    have hside_bound : ∀ (I : Finset (Fin n)),
        ∑ i ∈ I, (Real.sqrt (∑ j ∈ Finset.univ \ I, (fourierCoeff h {i, j}) ^ 2)) ^ p ≤
          (1 - 2 * ε) ^ (-(1 - ε)) * ∑ i ∈ I, (lpNorm p (discreteDeriv i h)) ^ p := by
      intro I
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hiI => ?_
      set a : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨i, hiI⟩
      set G : Cube (Finset.univ \ I).card → ℝ :=
        fun y => fourierCoeff (fun x : Cube I.card => h (mergeBipart I x y)) {a}
      have hG_level1 :
          ∑ j ∈ Finset.univ \ I, (fourierCoeff h {i, j}) ^ 2 = (l2Norm (homogPart 1 G)) ^ 2 := by
        rw [l2Norm_homogPart_sq]
        refine Finset.sum_bij
          (fun j hj => ({((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨j, hj⟩} : Finset (Fin (Finset.univ \ I).card)))
          ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton _⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : ((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨j₁, hj₁⟩ =
              ((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨j₂, hj₂⟩ :=
            Finset.singleton_injective heq
          have h2 : (⟨j₁, hj₁⟩ : {x : Fin n // x ∈ Finset.univ \ I}) = ⟨j₂, hj₂⟩ :=
            ((Finset.univ \ I).orderIsoOfFin rfl).symm.injective h1
          exact congrArg Subtype.val h2
        · intro T hT
          rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2 with ⟨b, rfl⟩
          set j : Fin n := ((Finset.univ \ I).orderIsoOfFin rfl b).1
          have hj : j ∈ Finset.univ \ I := ((Finset.univ \ I).orderIsoOfFin rfl b).2
          refine ⟨j, hj, ?_⟩
          have hsym : ((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨j, hj⟩ = b :=
            ((Finset.univ \ I).orderIsoOfFin rfl).symm_apply_apply b
          rw [hsym]
        · intro j hj
          set b : Fin (Finset.univ \ I).card := ((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨j, hj⟩
          have hfc := fourierCoeff_section_fourierCoeff I h {a} {b}
          have hliftA : liftSubset I {a} = {i} := by
            unfold liftSubset; simp only [Finset.image_singleton]
            congr 1
            have h1 := (I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiI⟩
            exact congrArg Subtype.val h1
          have hliftB : liftSubset (Finset.univ \ I) {b} = {j} := by
            unfold liftSubset; simp only [Finset.image_singleton]
            congr 1
            have h1 := ((Finset.univ \ I).orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩
            exact congrArg Subtype.val h1
          rw [hliftA, hliftB, Finset.singleton_union] at hfc
          dsimp only [G]
          rw [hfc]
      -- Apply degree-1 Bonami–Beckner to `G`:
      have hbb1 : (l2Norm (homogPart 1 G)) ^ 2 ≤ (1 - 2 * ε) ^ (-(1 : ℝ)) * (lpNorm p G) ^ 2 := by
        have h1 := bonami_beckner_level hhyp hp1 hp2 1 G
        simpa [p, show (2 - 2 * ε) - 1 = 1 - 2 * ε by ring] using h1
      -- Bound `(lpNorm p G) ^ p ≤ (lpNorm p (discreteDeriv i h)) ^ p`:
      have hGp_le : (lpNorm p G) ^ p ≤ (lpNorm p (discreteDeriv i h)) ^ p := by
        rw [lpNorm_rpow_self hp_pos, lpNorm_rpow_self hp_pos, expectation_bipart I]
        refine expectation_mono fun y => ?_
        have h1 : |G y| ≤ lpNorm p (discreteDeriv a (fun x : Cube I.card => h (mergeBipart I x y))) :=
          abs_fourierCoeff_singleton_le_lpNorm_deriv hp1.le _ a
        have h2 : |G y| ^ p ≤ (lpNorm p (discreteDeriv a (fun x : Cube I.card => h (mergeBipart I x y)))) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) h1 hp_pos.le
        rw [lpNorm_rpow_self hp_pos] at h2
        refine h2.trans_eq ?_
        congr 1; funext x; congr 1; congr 1
        unfold discreteDeriv
        have hupd : ∀ b : Bool,
            mergeBipart I (Function.update x a b) y = Function.update (mergeBipart I x y) i b := by
          intro b; ext k; unfold mergeBipart
          by_cases hkI : k ∈ I
          · by_cases hki : k = i
            · subst hki
              simp only [hkI, ↓reduceDIte, Function.update_self]
              have hsame : (I.orderIsoOfFin rfl).symm ⟨k, hkI⟩ = a := rfl
              rw [hsame, Function.update_self]
            · simp only [hkI, ↓reduceDIte, Function.update_of_ne hki]
              have hne : (I.orderIsoOfFin rfl).symm ⟨k, hkI⟩ ≠ a := fun heq => hki (by
                have h1 := congrArg (fun c => ((I.orderIsoOfFin rfl) c).1) heq
                have h2 : ((I.orderIsoOfFin rfl) a).1 = i := congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiI⟩)
                have h3 : ((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm ⟨k, hkI⟩)).1 = k :=
                  congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨k, hkI⟩)
                exact h3.symm.trans (h1.trans h2))
              rw [Function.update_of_ne hne]
          · have hki : k ≠ i := fun heq => hkI (heq ▸ hiI)
            simp only [hkI, ↓reduceDIte, Function.update_of_ne hki]
        dsimp only
        rw [hupd true, hupd false]
      -- Combine: `√(‖G^{=1}‖_2^2)^p ≤ ((1-2ε)^{-1} ‖G‖_p^2)^{p/2} = (1-2ε)^{-(1-ε)} ‖G‖_p^p ≤ (1-2ε)^{-(1-ε)} ‖D_i h‖_p^p`!
      have h12e_pos : 0 < 1 - 2 * ε := by linarith
      rw [hG_level1]
      have hsqrt_le : Real.sqrt ((l2Norm (homogPart 1 G)) ^ 2) ≤
          (1 - 2 * ε) ^ (-(1 / 2 : ℝ)) * lpNorm p G := by
        have h1 : Real.sqrt ((l2Norm (homogPart 1 G)) ^ 2) ≤
            Real.sqrt ((1 - 2 * ε) ^ (-(1 : ℝ)) * (lpNorm p G) ^ 2) := Real.sqrt_le_sqrt hbb1
        refine h1.trans_eq ?_
        rw [Real.sqrt_mul (Real.rpow_nonneg h12e_pos.le _), Real.sqrt_sq (lpNorm_nonneg p G),
            Real.sqrt_eq_rpow, ← Real.rpow_mul h12e_pos.le]
        congr 2; ring
      calc (Real.sqrt ((l2Norm (homogPart 1 G)) ^ 2)) ^ p
          ≤ ((1 - 2 * ε) ^ (-(1 / 2 : ℝ)) * lpNorm p G) ^ p :=
            Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le hp_pos.le
        _ = (1 - 2 * ε) ^ (-(1 - ε)) * (lpNorm p G) ^ p := by
            rw [Real.mul_rpow (Real.rpow_nonneg h12e_pos.le _) (lpNorm_nonneg p G),
                ← Real.rpow_mul h12e_pos.le]
            congr 2; dsimp only [p]; ring
        _ ≤ (1 - 2 * ε) ^ (-(1 - ε)) * (lpNorm p (discreteDeriv i h)) ^ p :=
            mul_le_mul_of_nonneg_left hGp_le (Real.rpow_nonneg h12e_pos.le _)
    have hA_bd : S_r ≤ (1 - 2 * ε) ^ (-(1 - ε)) * ∑ i ∈ A, (lpNorm p (discreteDeriv i h)) ^ p :=
      hside_bound A
    have hB_bd : S_c ≤ (1 - 2 * ε) ^ (-(1 - ε)) * ∑ j ∈ B, (lpNorm p (discreteDeriv j h)) ^ p := by
      have hBA : Finset.univ \ B = A := by ext i; simp [B]
      have hB0 := hside_bound B
      rw [hBA] at hB0
      have hcomm : ∀ j ∈ B, ∑ i ∈ A, (fourierCoeff h {i, j}) ^ 2 = ∑ i ∈ A, (fourierCoeff h {j, i}) ^ 2 :=
        fun j _ => Finset.sum_congr rfl fun i _ => by rw [Finset.pair_comm]
      dsimp only [S_c, c]
      calc ∑ j ∈ B, (Real.sqrt (∑ i ∈ A, (fourierCoeff h {i, j}) ^ 2)) ^ p
          = ∑ j ∈ B, (Real.sqrt (∑ i ∈ A, (fourierCoeff h {j, i}) ^ 2)) ^ p :=
            Finset.sum_congr rfl fun j hj => by rw [hcomm j hj]
        _ ≤ _ := hB0
    have hAB_sum : ∑ i ∈ A, (lpNorm p (discreteDeriv i h)) ^ p + ∑ j ∈ B, (lpNorm p (discreteDeriv j h)) ^ p =
        derivEnergy p h := by
      unfold derivEnergy
      have hdisj : Disjoint A B := disjoint_sdiff_self_right
      have hunion : A ∪ B = Finset.univ := by ext i; simp [B]
      rw [← Finset.sum_union hdisj, hunion]
    have hSM_rpow : S_M ^ (ε / 2) ≤ (l2Norm (homogPart 2 h)) ^ ε := by
      have hnn : 0 ≤ S_M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc S_M ^ (ε / 2) ≤ ((l2Norm (homogPart 2 h)) ^ 2) ^ (ε / 2) :=
            Real.rpow_le_rpow hnn hSM_le (by positivity)
        _ = (l2Norm (homogPart 2 h)) ^ ε := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (l2Norm_nonneg _)]; congr 1; ring
    calc ∑ i ∈ A, ∑ j ∈ B, |fourierCoeff h {i, j}| ^ (2 - ε)
        ≤ ((1 / 2 : ℝ) * (S_r + S_c)) * (l2Norm (homogPart 2 h)) ^ ε :=
          h4holder.trans (mul_le_mul hAMGM hSM_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _) (by
            have hSr_nn : 0 ≤ S_r := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hr_nn _) _
            have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hc_nn _) _
            linarith))
      _ ≤ ((1 / 2 : ℝ) * ((1 - 2 * ε) ^ (-(1 - ε)) * derivEnergy p h)) * (l2Norm (homogPart 2 h)) ^ ε := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (Real.rpow_nonneg (l2Norm_nonneg _) _)
          have hsum_bd : S_r + S_c ≤ (1 - 2 * ε) ^ (-(1 - ε)) *
              (∑ i ∈ A, (lpNorm p (discreteDeriv i h)) ^ p + ∑ j ∈ B, (lpNorm p (discreteDeriv j h)) ^ p) := by
            linarith [hA_bd, hB_bd]
          rwa [hAB_sum] at hsum_bd
      _ = _ := by ring
  -- Step 4: Average `hbipart` over all `A : Finset (Fin n)` (each pair `{i, j}` is ordered-split by `2^{n-1}` subsets `A`)!
  have havg :
      ∑ A : Finset (Fin n), ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, |fourierCoeff h {i, j}| ^ (2 - ε) =
      (2 : ℝ) ^ (n - 1) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, |fourierCoeff h S| ^ (2 - ε) := by
    by_cases hn2 : n < 2
    · have hemp : (Finset.univ : Finset (Fin n)).powersetCard 2 = ∅ := by
        rw [Finset.powersetCard_eq_empty]; simp; omega
      have hL0 : ∀ A : Finset (Fin n), ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, |fourierCoeff h {i, j}| ^ (2 - ε) = 0 := by
        intro A
        by_cases hA : A = ∅
        · simp [hA]
        · have hB : Finset.univ \ A = ∅ := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
            rcases Finset.nonempty_iff_ne_empty.mpr hA with ⟨i₀, hi₀⟩
            have : j = i₀ := by ext; omega
            exact this ▸ hi₀
          simp [hB]
      simp_rw [hL0, Finset.sum_const_zero]
      rw [hemp, Finset.sum_empty, mul_zero]
    · push Not at hn2
      -- Rewrite LHS as `∑ S ∈ powersetCard 2 univ, (#{A | S ∩ A = {i} or {j}}) * |ĥ(S)|^{2-ε}`!
      have hcount : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          (∑ A : Finset (Fin n),
            (∑ i ∈ A, ∑ j ∈ Finset.univ \ A, if ({i, j} : Finset (Fin n)) = S then (1 : ℝ) else 0)) =
          (2 : ℝ) ^ (n - 1) := by
        intro S hS
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨a, b, hab, rfl⟩
        have hperA : ∀ A : Finset (Fin n),
            (∑ i ∈ A, ∑ j ∈ Finset.univ \ A, if ({i, j} : Finset (Fin n)) = {a, b} then (1 : ℝ) else 0) =
            if (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) then (1 : ℝ) else 0 := by
          intro A
          by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
          · simp only [ha, hb, not_true_eq_false, and_false, or_self, ↓reduceIte]
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => if_neg fun heq => ?_
            have hj_in : j ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rcases Finset.mem_insert.mp hj_in with rfl | h
            · exact (Finset.mem_sdiff.mp hj).2 ha
            · exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mp h ▸ hb)
          · simp only [ha, hb, not_false_eq_true, and_true, true_or, ↓reduceIte]
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hjb; exact if_neg fun heq => hjb (by
                  have h1 : j ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  have h2 : a ≠ j := fun h => (Finset.mem_sdiff.mp (by assumption)).2 (h ▸ ha)
                  rcases Finset.mem_insert.mp h1 with h3 | h3
                  · exact absurd h3.symm h2
                  · exact Finset.mem_singleton.mp h3)
              · intro hb'; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩) hb'
            · intro i hi hia
              refine Finset.sum_eq_zero fun j _ => if_neg fun heq => ?_
              have hi_in : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp hi_in with h | h
              · exact hia h
              · exact hb (Finset.mem_singleton.mp h ▸ hi)
            · intro ha'; exact absurd ha ha'
          · simp only [ha, hb, not_false_eq_true, and_true, or_true, ↓reduceIte]
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp [Finset.pair_comm]
              · intro j hj hja; exact if_neg fun heq => hja (by
                  have h1 : j ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  have h2 : b ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hb)
                  rcases Finset.mem_insert.mp h1 with h3 | h3
                  · exact h3
                  · exact absurd (Finset.mem_singleton.mp h3).symm h2)
              · intro ha'; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩) ha'
            · intro i hi hib
              refine Finset.sum_eq_zero fun j _ => if_neg fun heq => ?_
              have hi_in : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp hi_in with h | h
              · exact ha (h ▸ hi)
              · exact hib (Finset.mem_singleton.mp h)
            · intro hb'; exact absurd hb hb'
          · simp only [ha, hb, false_and, or_self, ↓reduceIte]
            refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => if_neg fun heq => ?_
            have hi_in : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hi_in with rfl | h
            · exact ha hi
            · exact hb (Finset.mem_singleton.mp h ▸ hi)
        simp_rw [hperA, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        -- Bijection `{A | a ∈ A ∧ b ∉ A ∨ b ∈ A ∧ a ∉ A} ≃ Bool × powerset (univ \ {a, b})`!
        have hcard_flt : ((Finset.univ : Finset (Finset (Fin n))).filter
            (fun A => (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A))).card = 2 ^ (n - 1) := by
          let R : Finset (Fin n) := Finset.univ \ {a, b}
          have hRcard : R.card = n - 2 := by
            dsimp only [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, Finset.card_pair hab]
          have hbij : ((Finset.univ : Finset (Finset (Fin n))).filter
              (fun A => (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A))).card =
              ((Finset.univ : Finset Bool) ×ˢ R.powerset).card := by
            refine Finset.card_bij (fun A _ => (decide (a ∈ A), A \ {a, b})) ?_ ?_ ?_
            · intro A _
              exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr
                (fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩)⟩
            · intro A₁ hA₁ A₂ hA₂ heq
              have h1 := (Finset.mem_filter.mp hA₁).2
              have h2 := (Finset.mem_filter.mp hA₂).2
              have hdec : decide (a ∈ A₁) = decide (a ∈ A₂) := congrArg Prod.fst heq
              have hsdiff : A₁ \ {a, b} = A₂ \ {a, b} := congrArg Prod.snd heq
              ext x
              by_cases hxa : x = a
              · subst hxa; simpa using hdec
              · by_cases hxb : x = b
                · subst hxb
                  have ha_iff : a ∈ A₁ ↔ a ∈ A₂ := by simpa using hdec
                  tauto
                · have hxnot : x ∉ ({a, b} : Finset (Fin n)) := by simp [hxa, hxb]
                  have := Finset.ext_iff.mp hsdiff x
                  simpa [Finset.mem_sdiff, hxnot] using this
            · intro ⟨flag, T⟩ hT
              have hTR : T ⊆ R := Finset.mem_powerset.mp (Finset.mem_product.mp hT).2
              have haT : a ∉ T := fun h => by
                have := (Finset.mem_sdiff.mp (hTR h)).2; simp at this
              have hbT : b ∉ T := fun h => by
                have := (Finset.mem_sdiff.mp (hTR h)).2; simp at this
              cases flag
              · refine ⟨insert b T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨Finset.mem_insert_self _ _,
                  by simp [hab, haT]⟩⟩, Prod.ext (by simp [hab, haT]) ?_⟩
                ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | hxT, hnot⟩
                  · exfalso; exact hnot (Or.inr rfl)
                  · exact hxT
                · intro hxT; refine ⟨Or.inr hxT, ?_⟩
                  rintro (rfl | rfl)
                  · exact haT hxT
                  · exact hbT hxT
              · refine ⟨insert a T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨Finset.mem_insert_self _ _,
                  by simp [Ne.symm hab, hbT]⟩⟩, Prod.ext (by simp) ?_⟩
                ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | hxT, hnot⟩
                  · exfalso; exact hnot (Or.inl rfl)
                  · exact hxT
                · intro hxT; refine ⟨Or.inr hxT, ?_⟩
                  rintro (rfl | rfl)
                  · exact haT hxT
                  · exact hbT hxT
          rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powerset, hRcard,
              ← pow_succ']
          congr 1; omega
        exact_mod_cast hcard_flt
      calc ∑ A : Finset (Fin n), ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, |fourierCoeff h {i, j}| ^ (2 - ε)
          = ∑ A : Finset (Fin n), ∑ i ∈ A, ∑ j ∈ Finset.univ \ A,
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
                (if ({i, j} : Finset (Fin n)) = S then (1 : ℝ) else 0) * |fourierCoeff h S| ^ (2 - ε) := by
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun i hiA =>
              Finset.sum_congr rfl fun j hjB => ?_
            have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hjB).2 (h ▸ hiA)
            have hmem : ({i, j} : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
            rw [Finset.sum_eq_single ({i, j} : Finset (Fin n))]
            · simp
            · intro S _ hSne; rw [if_neg (Ne.symm hSne), zero_mul]
            · intro hnot; exact absurd hmem hnot
        _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
              (∑ A : Finset (Fin n), ∑ i ∈ A, ∑ j ∈ Finset.univ \ A,
                if ({i, j} : Finset (Fin n)) = S then (1 : ℝ) else 0) * |fourierCoeff h S| ^ (2 - ε) := by
            have hswap1 : ∀ A : Finset (Fin n),
                ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
                  (if ({i, j} : Finset (Fin n)) = S then (1 : ℝ) else 0) * |fourierCoeff h S| ^ (2 - ε) =
                ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
                  ∑ i ∈ A, ∑ j ∈ Finset.univ \ A,
                    (if ({i, j} : Finset (Fin n)) = S then (1 : ℝ) else 0) * |fourierCoeff h S| ^ (2 - ε) := by
              intro A
              trans (∑ i ∈ A, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∑ j ∈ Finset.univ \ A,
                (if ({i, j} : Finset (Fin n)) = S then (1 : ℝ) else 0) * |fourierCoeff h S| ^ (2 - ε))
              · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
              · exact Finset.sum_comm
            simp_rw [hswap1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => by simp_rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ (n - 1) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, |fourierCoeff h S| ^ (2 - ε) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S hS => by rw [hcount S hS]
  by_cases hn2 : n < 2
  · have hemp : (Finset.univ : Finset (Fin n)).powersetCard 2 = ∅ := by
      rw [Finset.powersetCard_eq_empty]; simp; omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (l2Norm_nonneg _) _))
      (derivEnergy_nonneg h)
  · push Not at hn2
    have hsum_A : ∑ A : Finset (Fin n), ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, |fourierCoeff h {i, j}| ^ (2 - ε) ≤
        (2 : ℝ) ^ n * ((1 / 2 : ℝ) * (1 - 2 * ε) ^ (-(1 - ε)) * (l2Norm (homogPart 2 h)) ^ ε * derivEnergy p h) := by
      calc _ ≤ ∑ _A : Finset (Fin n), ((1 / 2 : ℝ) * (1 - 2 * ε) ^ (-(1 - ε)) *
              (l2Norm (homogPart 2 h)) ^ ε * derivEnergy p h) := Finset.sum_le_sum fun A _ => hbipart A
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
            norm_cast
    rw [havg] at hsum_A
    have hpow : (2 : ℝ) ^ n * (1 / 2 : ℝ) = (2 : ℝ) ^ (n - 1) := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hmul : (2 : ℝ) ^ (n - 1) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, |fourierCoeff h S| ^ (2 - ε) ≤
        (2 : ℝ) ^ (n - 1) * ((1 - 2 * ε) ^ (-(1 - ε)) * (l2Norm (homogPart 2 h)) ^ ε * derivEnergy p h) := by
      refine hsum_A.trans_eq ?_
      calc (2 : ℝ) ^ n * ((1 / 2 : ℝ) * (1 - 2 * ε) ^ (-(1 - ε)) * (l2Norm (homogPart 2 h)) ^ ε * derivEnergy p h)
          = ((2 : ℝ) ^ n * (1 / 2 : ℝ)) * ((1 - 2 * ε) ^ (-(1 - ε)) * (l2Norm (homogPart 2 h)) ^ ε * derivEnergy p h) := by ring
        _ = (2 : ℝ) ^ (n - 1) * ((1 - 2 * ε) ^ (-(1 - ε)) * (l2Norm (homogPart 2 h)) ^ ε * derivEnergy p h) := by rw [hpow]
    exact le_of_mul_le_mul_left hmul hpos

/-! ### Section 4: Section-Projection Helpers & Zero-BH `L = 2` Base-Case Recursion (`Lemma R4-1.2`) -/

/-- `liftSubset I` is a bijection from `(univ : Finset (Fin I.card)).powersetCard s` to `I.powersetCard s`. -/
private lemma sum_powersetCard_liftSubset {n : ℕ} (I : Finset (Fin n)) (s : ℕ)
    (F : Finset (Fin n) → ℝ) :
    ∑ T ∈ I.powersetCard s, F T =
      ∑ V ∈ (Finset.univ : Finset (Fin I.card)).powersetCard s, F (liftSubset I V) := by
  symm
  refine Finset.sum_bij (fun V _ => liftSubset I V) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro V hV
    have hcard : V.card = s := (Finset.mem_powersetCard.mp hV).2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      unfold liftSubset at hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact ((I.orderIsoOfFin rfl) a).2
    · unfold liftSubset
      rw [Finset.card_image_of_injective V (fun a b hab =>
        (I.orderIsoOfFin rfl).injective (Subtype.ext hab)), hcard]
  · intro V₁ _ V₂ _ heq
    ext a
    constructor
    · intro ha
      have hmem : ((I.orderIsoOfFin rfl) a).1 ∈ liftSubset I V₂ := by
        rw [← heq]; exact Finset.mem_image_of_mem _ ha
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hab⟩
      have : b = a := (I.orderIsoOfFin rfl).injective (Subtype.ext hab)
      exact this ▸ hb
    · intro ha
      have hmem : ((I.orderIsoOfFin rfl) a).1 ∈ liftSubset I V₁ := by
        rw [heq]; exact Finset.mem_image_of_mem _ ha
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hab⟩
      have : b = a := (I.orderIsoOfFin rfl).injective (Subtype.ext hab)
      exact this ▸ hb
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTI, hTcard⟩
    let V : Finset (Fin I.card) :=
      T.attach.image (fun x => (I.orderIsoOfFin rfl).symm ⟨x.1, hTI x.2⟩)
    have hVcard : V.card = s := by
      dsimp only [V]
      rw [Finset.card_image_of_injective _ (fun x y hxy => by
        have h1 := ((I.orderIsoOfFin rfl).symm.injective hxy)
        exact Subtype.ext (congrArg (fun z : {i : Fin n // i ∈ I} => z.1) h1)), Finset.card_attach, hTcard]
    refine ⟨V, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hVcard⟩, ?_⟩
    ext x
    unfold liftSubset
    simp only [V, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ⟨y, hyT, rfl⟩, rfl⟩
      have h1 : ((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm ⟨y, hTI hyT⟩)).1 = y :=
        congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨y, hTI hyT⟩)
      rw [h1]; exact hyT
    · intro hxT
      refine ⟨(I.orderIsoOfFin rfl).symm ⟨x, hTI hxT⟩, ⟨x, hxT, rfl⟩, ?_⟩
      exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hTI hxT⟩)

/-- Exact Parseval identification for section Fourier coefficients across any bipartition `(I, univ \ I)`:
`‖G_V^{=t}‖_2^2 = ∑_{W ⊆ univ \ I, |W| = t} ĥ(liftSubset I V ∪ W)^2`. -/
private lemma section_l2_homog_sq {n : ℕ} (I : Finset (Fin n)) (h : Cube n → ℝ)
    (V : Finset (Fin I.card)) (t : ℕ) :
    (l2Norm (homogPart t (fun y : Cube (Finset.univ \ I).card =>
        fourierCoeff (fun x : Cube I.card => h (mergeBipart I x y)) V))) ^ 2 =
      ∑ W ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (liftSubset I V ∪ W)) ^ 2 := by
  rw [l2Norm_homogPart_sq, sum_powersetCard_liftSubset (Finset.univ \ I) t]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [fourierCoeff_section_fourierCoeff I h V W]

/-- Sum of `L^q` section norms equals the expectation of `levelSumQε` over the complementary cube. -/
private lemma sum_section_lpNorm_eq_expectation_levelSumQε {n : ℕ} (I : Finset (Fin n))
    (h : Cube n → ℝ) {ε : ℝ} (hε1 : ε < 1 / 2) {s : ℕ} (hs : 1 ≤ s) :
    ∑ V ∈ (Finset.univ : Finset (Fin I.card)).powersetCard s,
      (lpNorm (qEps ε s) (fun y : Cube (Finset.univ \ I).card =>
        fourierCoeff (fun x : Cube I.card => h (mergeBipart I x y)) V)) ^ (qEps ε s) =
    expectation (fun y : Cube (Finset.univ \ I).card =>
      levelSumQε ε s (fun x : Cube I.card => h (mergeBipart I x y))) := by
  have hq0 : 0 < qEps ε s := qEps_pos hε1 hs
  simp_rw [lpNorm_rpow_self hq0]
  rw [← expectation_sum]
  rfl

/-- Reusable bipartition Bonami–Beckner bound across `(I, univ \ I)` at fixed levels `(s, t)`. -/
private lemma bipart_section_bonami_beckner_sum (hhyp : HypercontractivityHyp)
    {n : ℕ} (I : Finset (Fin n)) (h : Cube n → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    ∑ T ∈ I.powersetCard s,
      (∑ W ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (T ∪ W)) ^ 2) ^ (qEps ε s / 2) ≤
    (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * (t : ℝ) * qEps ε s) *
      expectation (fun y : Cube (Finset.univ \ I).card =>
        levelSumQε ε s (fun x : Cube I.card => h (mergeBipart I x y))) := by
  have hq1 : 1 < qEps ε s := qEps_gt_one hε1 hs
  have hq2 : qEps ε s ≤ 2 := (qEps_lt_two hε0 hs).le
  have hq0 : 0 < qEps ε s := lt_trans zero_lt_one hq1
  have hq1_eq : qEps ε s - 1 = 1 - 2 * ε / (s : ℝ) := by unfold qEps; ring
  have hbase_pos : 0 < 1 - 2 * ε / (s : ℝ) := by rw [← hq1_eq]; linarith
  rw [sum_powersetCard_liftSubset I s, ← sum_section_lpNorm_eq_expectation_levelSumQε I h hε1 hs,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun V _ => ?_
  set G : Cube (Finset.univ \ I).card → ℝ :=
    fun y => fourierCoeff (fun x : Cube I.card => h (mergeBipart I x y)) V
  rw [← section_l2_homog_sq I h V t]
  have hbb := bonami_beckner_level hhyp hq1 hq2 t G
  rw [hq1_eq] at hbb
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hbb (by positivity : (0 : ℝ) ≤ qEps ε s / 2)
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hbase_pos.le _) (sq_nonneg _),
      ← Real.rpow_mul hbase_pos.le, ← Real.rpow_natCast (lpNorm (qEps ε s) G),
      ← Real.rpow_mul (lpNorm_nonneg _ _)]
  congr 1
  · congr 1; ring
  · congr 1; push_cast; ring

/-- Recursive base-case constant `C_r(ε)` for `L = 2` zero-BH recursion (`Lemma R4-1.2`). -/
noncomputable def zeroBHBaseConst (ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | r + 2 =>
      (1 - ((2 : ℝ) ^ (r + 1))⁻¹)⁻¹ *
        ∑ s ∈ (Finset.Icc 1 (r + 1)).attach,
          ((s.1 : ℝ) / ((r + 2 : ℕ) : ℝ)) *
            (1 - 2 * ε / (s.1 : ℝ)) ^ (-(1 / 2 : ℝ) * (((r + 2) - s.1 : ℕ) : ℝ) * qEps ε s.1) *
            zeroBHBaseConst ε s.1
termination_by r => r
decreasing_by
  have := (Finset.mem_Icc.mp s.2).2
  omega

private lemma zeroBHBaseConst_succ_succ (ε : ℝ) (r : ℕ) :
    zeroBHBaseConst ε (r + 2) =
      (1 - ((2 : ℝ) ^ (r + 1))⁻¹)⁻¹ *
        ∑ s ∈ Finset.Icc 1 (r + 1),
          ((s : ℝ) / ((r + 2 : ℕ) : ℝ)) *
            (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * (((r + 2) - s : ℕ) : ℝ) * qEps ε s) *
            zeroBHBaseConst ε s := by
  rw [zeroBHBaseConst]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (r + 1)) (fun s =>
    ((s : ℝ) / ((r + 2 : ℕ) : ℝ)) *
      (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * (((r + 2) - s : ℕ) : ℝ) * qEps ε s) *
      zeroBHBaseConst ε s)

private lemma zeroBHBaseConst_pos {ε : ℝ} (hε1 : ε < 1 / 2) :
    ∀ r : ℕ, 0 < zeroBHBaseConst ε r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => rw [zeroBHBaseConst]; norm_num
    | 1 => rw [zeroBHBaseConst]; norm_num
    | k + 2 =>
      rw [zeroBHBaseConst_succ_succ]
      have hden_pos : 0 < 1 - ((2 : ℝ) ^ (k + 1))⁻¹ := by
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hinv : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        linarith
      refine mul_pos (inv_pos.mpr hden_pos) ?_
      refine Finset.sum_pos (fun s hs => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hsk⟩
      have hbase_pos : 0 < 1 - 2 * ε / (s : ℝ) := by
        have hq := qEps_gt_one hε1 hs1; unfold qEps at hq; linarith
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hr_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      exact mul_pos (mul_pos (div_pos hs_pos hr_pos) (Real.rpow_pos_of_pos hbase_pos _)) (ih s (by omega))

/-- Counting lemma for `L = 2` bipartition splitting: for any `S ⊆ Fin n` with `|S| = r ≥ 2`,
the number of subsets `A ⊆ Fin n` with `1 ≤ |S ∩ A| ≤ r - 1` is `2 ^ n - 2 * 2 ^ (n - r)`. -/
private lemma card_split_bipartitions {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun A => 1 ≤ (S ∩ A).card ∧ (S ∩ A).card ≤ S.card - 1)).card =
    (2 ^ S.card - 2) * 2 ^ (n - S.card) := by
  let R : Finset (Fin n) := Finset.univ \ S
  have hRcard : R.card = n - S.card := by
    dsimp only [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  let P_mid : Finset (Finset (Fin n)) := S.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ S.card - 1)
  have hPmid_card : P_mid.card = 2 ^ S.card - 2 := by
    have hcomp : P_mid ∪ {∅, S} = S.powerset := by
      ext T
      simp only [P_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hTS, _⟩ | rfl | rfl)
        · exact hTS
        · exact Finset.empty_subset _
        · exact Finset.Subset.refl _
      · intro hTS
        by_cases hT0 : T = ∅
        · exact Or.inr (Or.inl hT0)
        · by_cases hTS_eq : T = S
          · exact Or.inr (Or.inr hTS_eq)
          · refine Or.inl ⟨hTS, ?_, ?_⟩
            · exact Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
            · have hlt : T.card < S.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hTS_eq⟩)
              omega
    have hdisj : Disjoint P_mid {∅, S} := by
      rw [Finset.disjoint_right]
      intro T hT hmem
      have hcard := (Finset.mem_filter.mp hmem).2
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · simp at hcard
      · rcases Finset.mem_singleton.mp hT' with rfl; omega
    have hpair_card : ({∅, S} : Finset (Finset (Fin n))).card = 2 :=
      Finset.card_pair (fun heq => by rw [← heq] at hS; simp at hS)
    have hsum := congrArg Finset.card hcomp
    rw [Finset.card_union_of_disjoint hdisj, hpair_card, Finset.card_powerset] at hsum
    omega
  have hbij : ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun A => 1 ≤ (S ∩ A).card ∧ (S ∩ A).card ≤ S.card - 1)).card =
      (P_mid ×ˢ R.powerset).card := by
    refine Finset.card_bij (fun A _ => (S ∩ A, A \ S)) ?_ ?_ ?_
    · intro A hA
      have hc := (Finset.mem_filter.mp hA).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left, hc⟩,
         Finset.mem_powerset.mpr (fun x hx =>
           Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩)⟩
    · intro A₁ _ A₂ _ heq
      have h1 : S ∩ A₁ = S ∩ A₂ := congrArg Prod.fst heq
      have h2 : A₁ \ S = A₂ \ S := congrArg Prod.snd heq
      ext x
      by_cases hxS : x ∈ S
      · have := Finset.ext_iff.mp h1 x; simpa [hxS] using this
      · have := Finset.ext_iff.mp h2 x; simpa [hxS] using this
    · intro ⟨T, U⟩ hTU
      rcases Finset.mem_product.mp hTU with ⟨hT, hU⟩
      have hTsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hTcard := (Finset.mem_filter.mp hT).2
      have hUsub : U ⊆ R := Finset.mem_powerset.mp hU
      have hdisj : Disjoint S U := by
        rw [Finset.disjoint_right]
        intro x hxU hxS; exact (Finset.mem_sdiff.mp (hUsub hxU)).2 hxS
      have hinter : S ∩ (T ∪ U) = T := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxS, hxT | hxU⟩
          · exact hxT
          · exact absurd hxS (Finset.disjoint_right.mp hdisj hxU)
        · intro hxT; exact ⟨hTsub hxT, Or.inl hxT⟩
      have hsdiff : (T ∪ U) \ S = U := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxT | hxU, hxnotS⟩
          · exact absurd (hTsub hxT) hxnotS
          · exact hxU
        · intro hxU; exact ⟨Or.inr hxU, Finset.disjoint_right.mp hdisj hxU⟩
      refine ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinter]; exact hTcard⟩,
        Prod.ext hinter hsdiff⟩
  rw [hbij, Finset.card_product, hPmid_card, Finset.card_powerset, hRcard]

/-- **Lemma R4-1.2 (Zero-BH `L = 2` Base-Case Recursion for All Fixed `r ≥ 1`):**
Using ONLY Bonami–Beckner hypercontractivity (`HypercontractivityHyp`, ZERO Bohnenblust–Hille!),
for every `ε ∈ (0, 1/2)`, every `r ≥ 1`, every `n : ℕ`, and every `h : Cube n → [-1, 1]`:
```
B_r(h)^{q_r(ε)} ≤ zeroBHBaseConst ε r * E_{2 - 2ε}(h).
``` -/
theorem zero_bh_base_recursion (hhyp : HypercontractivityHyp)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ r : ℕ, 1 ≤ r → ∀ {n : ℕ} (h : Cube n → ℝ), linfNorm h ≤ 1 →
      levelSumQε ε r h ≤ zeroBHBaseConst ε r * derivEnergy (2 - 2 * ε) h := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 n h hinf
    set p : ℝ := 2 - 2 * ε
    have hp0 : 0 < p := by dsimp only [p]; linarith
    match r with
    | 0 => omega
    | 1 =>
      rw [zeroBHBaseConst, one_mul]
      exact levelSumQε_one_le_derivEnergy hε1 h
    | k + 2 =>
      set r₀ : ℕ := k + 2
      -- Fixed bipartition `A : Finset (Fin n)` bound!
      have hbipart : ∀ A : Finset (Fin n),
          ∑ d₁ ∈ Finset.Icc 1 (k + 1),
            ∑ W ∈ A.powersetCard d₁, ∑ V ∈ (Finset.univ \ A).powersetCard (r₀ - d₁),
              |fourierCoeff h (W ∪ V)| ^ qEps ε r₀ ≤
          (∑ s ∈ Finset.Icc 1 (k + 1),
            ((s : ℝ) / ((r₀ : ℕ) : ℝ)) *
              (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * ((r₀ - s : ℕ) : ℝ) * qEps ε s) *
              zeroBHBaseConst ε s) * derivEnergy p h := by
        intro A
        set B : Finset (Fin n) := Finset.univ \ A
        -- For each `d₁ ∈ Icc 1 (k + 1)`, apply `blei_parseval_amgm` at `m = 1` (`L = 2`)!
        have hper_d : ∀ d₁ ∈ Finset.Icc 1 (k + 1),
            ∑ W ∈ A.powersetCard d₁, ∑ V ∈ B.powersetCard (r₀ - d₁),
              |fourierCoeff h (W ∪ V)| ^ qEps ε r₀ ≤
            (((r₀ - d₁ : ℕ) : ℝ) / ((r₀ : ℕ) : ℝ)) *
              (1 - 2 * ε / ((r₀ - d₁ : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ) * (d₁ : ℝ) * qEps ε (r₀ - d₁)) *
              zeroBHBaseConst ε (r₀ - d₁) * (∑ i ∈ B, (lpNorm p (discreteDeriv i h)) ^ p) +
            ((d₁ : ℝ) / ((r₀ : ℕ) : ℝ)) *
              (1 - 2 * ε / (d₁ : ℝ)) ^ (-(1 / 2 : ℝ) * ((r₀ - d₁ : ℕ) : ℝ) * qEps ε d₁) *
              zeroBHBaseConst ε d₁ * (∑ i ∈ A, (lpNorm p (discreteDeriv i h)) ^ p) := by
          intro d₁ hd₁
          rcases Finset.mem_Icc.mp hd₁ with ⟨hd₁_1, hd₁_k⟩
          set d₂ : ℕ := r₀ - d₁
          have hd₂_1 : 1 ≤ d₂ := by dsimp only [d₂, r₀]; omega
          have hd_sum : d₁ + d₂ = r₀ := by dsimp only [d₂, r₀]; omega
          let U : Fin 2 → Finset (Finset (Fin n)) := ![A.powersetCard d₁, B.powersetCard d₂]
          let d : Fin 2 → ℕ := ![d₁, d₂]
          let a : (Fin 2 → Finset (Fin n)) → ℝ := fun u => fourierCoeff h (u 0 ∪ u 1)
          have hd_ge1 : ∀ j : Fin 2, 1 ≤ d j := fun j => by fin_cases j <;> simpa [d] using (by assumption)
          have hr_eq : ∑ j : Fin 2, d j = r₀ := by simp [d, Fin.sum_univ_two, hd_sum]
          have hl2 : ∑ u ∈ Fintype.piFinset U, (a u) ^ 2 ≤ 1 := by
            have hinj : Set.InjOn (fun u : Fin 2 → Finset (Fin n) => u 0 ∪ u 1) (Fintype.piFinset U : Set _) := by
              intro u₁ hu₁ u₂ hu₂ heq
              dsimp only at heq
              have h10 : u₁ 0 ⊆ A := (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₁) 0)).1
              have h11 : u₁ 1 ⊆ B := (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₁) 1)).1
              have h20 : u₂ 0 ⊆ A := (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₂) 0)).1
              have h21 : u₂ 1 ⊆ B := (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₂) 1)).1
              have hdisj : Disjoint A B := disjoint_sdiff_self_right
              have hAeq : u₁ 0 = u₂ 0 := by
                have h1' : (u₁ 0 ∪ u₁ 1) ∩ A = u₁ 0 := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨hx0 | hx1, hxA⟩
                    · exact hx0
                    · exact absurd hxA (Finset.disjoint_right.mp hdisj (h11 hx1))
                  · intro hx0; exact ⟨Or.inl hx0, h10 hx0⟩
                have h2' : (u₂ 0 ∪ u₂ 1) ∩ A = u₂ 0 := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨hx0 | hx1, hxA⟩
                    · exact hx0
                    · exact absurd hxA (Finset.disjoint_right.mp hdisj (h21 hx1))
                  · intro hx0; exact ⟨Or.inl hx0, h20 hx0⟩
                rw [← h1', ← h2', heq]
              have hBeq : u₁ 1 = u₂ 1 := by
                have h1' : (u₁ 0 ∪ u₁ 1) ∩ B = u₁ 1 := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨hx0 | hx1, hxB⟩
                    · exact absurd hxB (Finset.disjoint_left.mp hdisj (h10 hx0))
                    · exact hx1
                  · intro hx1; exact ⟨Or.inr hx1, h11 hx1⟩
                have h2' : (u₂ 0 ∪ u₂ 1) ∩ B = u₂ 1 := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨hx0 | hx1, hxB⟩
                    · exact absurd hxB (Finset.disjoint_left.mp hdisj (h20 hx0))
                    · exact hx1
                  · intro hx1; exact ⟨Or.inr hx1, h21 hx1⟩
                rw [← h1', ← h2', heq]
              funext j; fin_cases j; exact hAeq; exact hBeq
            calc ∑ u ∈ Fintype.piFinset U, (a u) ^ 2
                = ∑ S ∈ (Fintype.piFinset U).image (fun u => u 0 ∪ u 1), (fourierCoeff h S) ^ 2 :=
                  (Finset.sum_image (f := fun S => (fourierCoeff h S) ^ 2) hinj).symm
              _ ≤ ∑ S : Finset (Fin n), (fourierCoeff h S) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
              _ = expectation (fun x => (h x) ^ 2) := (parseval h).symm
              _ ≤ expectation (fun _ : Cube n => (1 : ℝ)) := by
                  refine expectation_mono fun x => ?_
                  have hx : |h x| ≤ 1 := (abs_le_linfNorm h x).trans hinf
                  rw [← sq_abs (h x)]; nlinarith [abs_nonneg (h x)]
              _ = 1 := expectation_const 1
          have hblei := blei_parseval_amgm (by norm_num : 1 ≤ 1) hε0 hε1 U d hd_ge1 a hl2
          -- Rewrite LHS of `hblei` to `∑ W ∈ A.powersetCard d₁, ∑ V ∈ B.powersetCard d₂, |ĥ(W ∪ V)|^{q_{r₀}}`!
          have hlhs_eq :
              ∑ u ∈ Fintype.piFinset U, |a u| ^ qEps ε (∑ j : Fin 2, d j) =
                ∑ W ∈ A.powersetCard d₁, ∑ V ∈ B.powersetCard d₂, |fourierCoeff h (W ∪ V)| ^ qEps ε r₀ := by
            rw [hr_eq, ← Finset.sum_product']
            refine Finset.sum_bij (fun u _ => (u 0, u 1)) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro u hu
              exact Finset.mem_product.mpr ⟨(Fintype.mem_piFinset.mp hu) 0, (Fintype.mem_piFinset.mp hu) 1⟩
            · intro u₁ _ u₂ _ heq
              funext j; fin_cases j
              · exact congrArg Prod.fst heq
              · exact congrArg Prod.snd heq
            · intro ⟨W, V⟩ hWV
              rcases Finset.mem_product.mp hWV with ⟨hW, hV⟩
              refine ⟨![W, V], Fintype.mem_piFinset.mpr (fun j => by fin_cases j; exact hW; exact hV), rfl⟩
          -- Expand `Fin.sum_univ_two` on RHS of `hblei`!
          have hrhs0 :
              ∑ u_rest ∈ Fintype.piFinset (fun k : Fin 1 => U ((0 : Fin 2).succAbove k)),
                (∑ x ∈ U 0, (a (Fin.insertNth 0 x u_rest)) ^ 2) ^ (qEps ε ((∑ j : Fin 2, d j) - d 0) / 2) =
              ∑ V ∈ B.powersetCard d₂,
                (∑ W ∈ A.powersetCard d₁, (fourierCoeff h (V ∪ W)) ^ 2) ^ (qEps ε d₂ / 2) := by
            have hs0 : (∑ j : Fin 2, d j) - d 0 = d₂ := by rw [hr_eq]; simp [d, d₂]
            rw [hs0]
            refine Finset.sum_bij (fun u_rest _ => u_rest 0) ?_ ?_ ?_ ?_
            · intro u_rest hu; simpa [U] using (Fintype.mem_piFinset.mp hu) 0
            · intro u₁ _ u₂ _ heq; funext k; rw [Fin.eq_zero k]; exact heq
            · intro V hV
              refine ⟨fun _ => V, Fintype.mem_piFinset.mpr fun k => by rw [Fin.eq_zero k]; simpa [U] using hV, rfl⟩
            · intro u_rest _; congr 1
              refine Finset.sum_congr rfl fun W _ => ?_
              dsimp only [a]; rw [Finset.union_comm]; congr 2
          have hrhs1 :
              ∑ u_rest ∈ Fintype.piFinset (fun k : Fin 1 => U ((1 : Fin 2).succAbove k)),
                (∑ x ∈ U 1, (a (Fin.insertNth 1 x u_rest)) ^ 2) ^ (qEps ε ((∑ j : Fin 2, d j) - d 1) / 2) =
              ∑ W ∈ A.powersetCard d₁,
                (∑ V ∈ B.powersetCard d₂, (fourierCoeff h (W ∪ V)) ^ 2) ^ (qEps ε d₁ / 2) := by
            have hs1 : (∑ j : Fin 2, d j) - d 1 = d₁ := by rw [hr_eq]; simp [d, d₂, r₀]; omega
            rw [hs1]
            refine Finset.sum_bij (fun u_rest _ => u_rest 0) ?_ ?_ ?_ ?_
            · intro u_rest hu; simpa [U] using (Fintype.mem_piFinset.mp hu) 0
            · intro u₁ _ u₂ _ heq; funext k; rw [Fin.eq_zero k]; exact heq
            · intro W hW
              refine ⟨fun _ => W, Fintype.mem_piFinset.mpr fun k => by rw [Fin.eq_zero k]; simpa [U] using hW, rfl⟩
            · intro _ _; rfl
          -- Apply `bipart_section_bonami_beckner_sum` + IH to both terms!
          have hterm0 :
              ∑ V ∈ B.powersetCard d₂,
                (∑ W ∈ A.powersetCard d₁, (fourierCoeff h (V ∪ W)) ^ 2) ^ (qEps ε d₂ / 2) ≤
              (1 - 2 * ε / (d₂ : ℝ)) ^ (-(1 / 2 : ℝ) * (d₁ : ℝ) * qEps ε d₂) *
                zeroBHBaseConst ε d₂ * ∑ i ∈ B, (lpNorm p (discreteDeriv i h)) ^ p := by
            have hBA : Finset.univ \ B = A := by ext x; simp [B]
            have hsum_eq :
                ∑ V ∈ B.powersetCard d₂,
                  (∑ W ∈ A.powersetCard d₁, (fourierCoeff h (V ∪ W)) ^ 2) ^ (qEps ε d₂ / 2) =
                ∑ V ∈ B.powersetCard d₂,
                  (∑ W ∈ (Finset.univ \ B).powersetCard d₁, (fourierCoeff h (V ∪ W)) ^ 2) ^ (qEps ε d₂ / 2) := by
              rw [hBA]
            rw [hsum_eq]
            have hbb := bipart_section_bonami_beckner_sum hhyp B h hε0 hε1 hd₂_1 d₁
            have hih_exp :
                expectation (fun y : Cube (Finset.univ \ B).card =>
                  levelSumQε ε d₂ (fun x : Cube B.card => h (mergeBipart B x y))) ≤
                zeroBHBaseConst ε d₂ * ∑ i ∈ B, (lpNorm p (discreteDeriv i h)) ^ p := by
              rw [← expectation_derivEnergy_section hp0 B h, ← expectation_smul]
              refine expectation_mono fun y => ih d₂ (by dsimp only [d₂, r₀]; omega) hd₂_1 _
                ((linfNorm_section_le B h y).trans hinf)
            calc _ ≤ (1 - 2 * ε / (d₂ : ℝ)) ^ (-(1 / 2 : ℝ) * (d₁ : ℝ) * qEps ε d₂) *
                  (zeroBHBaseConst ε d₂ * ∑ i ∈ B, (lpNorm p (discreteDeriv i h)) ^ p) :=
                hbb.trans (mul_le_mul_of_nonneg_left hih_exp
                  (Real.rpow_nonneg (by have hq := qEps_gt_one hε1 hd₂_1; unfold qEps at hq; linarith) _))
              _ = _ := by ring
          have hterm1 :
              ∑ W ∈ A.powersetCard d₁,
                (∑ V ∈ B.powersetCard d₂, (fourierCoeff h (W ∪ V)) ^ 2) ^ (qEps ε d₁ / 2) ≤
              (1 - 2 * ε / (d₁ : ℝ)) ^ (-(1 / 2 : ℝ) * (d₂ : ℝ) * qEps ε d₁) *
                zeroBHBaseConst ε d₁ * ∑ i ∈ A, (lpNorm p (discreteDeriv i h)) ^ p := by
            have hbb := bipart_section_bonami_beckner_sum hhyp A h hε0 hε1 hd₁_1 d₂
            have hih_exp :
                expectation (fun y : Cube (Finset.univ \ A).card =>
                  levelSumQε ε d₁ (fun x : Cube A.card => h (mergeBipart A x y))) ≤
                zeroBHBaseConst ε d₁ * ∑ i ∈ A, (lpNorm p (discreteDeriv i h)) ^ p := by
              rw [← expectation_derivEnergy_section hp0 A h, ← expectation_smul]
              refine expectation_mono fun y => ih d₁ (by dsimp only [r₀]; omega) hd₁_1 _
                ((linfNorm_section_le A h y).trans hinf)
            calc _ ≤ (1 - 2 * ε / (d₁ : ℝ)) ^ (-(1 / 2 : ℝ) * (d₂ : ℝ) * qEps ε d₁) *
                  (zeroBHBaseConst ε d₁ * ∑ i ∈ A, (lpNorm p (discreteDeriv i h)) ^ p) :=
                hbb.trans (mul_le_mul_of_nonneg_left hih_exp
                  (Real.rpow_nonneg (by have hq := qEps_gt_one hε1 hd₁_1; unfold qEps at hq; linarith) _))
              _ = _ := by ring
          dsimp only at hblei
          rw [hlhs_eq, Fin.sum_univ_two] at hblei
          rw [hrhs0, hrhs1, hr_eq] at hblei
          have hs0' : r₀ - d 0 = d₂ := by simp [d, d₂]
          have hs1' : r₀ - d 1 = d₁ := by simp [d, d₂, r₀]; omega
          rw [hs0', hs1'] at hblei
          simp only [Nat.cast_one, one_mul] at hblei
          calc ∑ W ∈ A.powersetCard d₁, ∑ V ∈ B.powersetCard d₂, |fourierCoeff h (W ∪ V)| ^ qEps ε r₀
              ≤ ((d₂ : ℝ) / (r₀ : ℝ)) *
                  ((1 - 2 * ε / (d₂ : ℝ)) ^ (-(1 / 2 : ℝ) * (d₁ : ℝ) * qEps ε d₂) *
                    zeroBHBaseConst ε d₂ * ∑ i ∈ B, (lpNorm p (discreteDeriv i h)) ^ p) +
                ((d₁ : ℝ) / (r₀ : ℝ)) *
                  ((1 - 2 * ε / (d₁ : ℝ)) ^ (-(1 / 2 : ℝ) * (d₂ : ℝ) * qEps ε d₁) *
                    zeroBHBaseConst ε d₁ * ∑ i ∈ A, (lpNorm p (discreteDeriv i h)) ^ p) :=
                hblei.trans (add_le_add
                  (mul_le_mul_of_nonneg_left hterm0 (by positivity))
                  (mul_le_mul_of_nonneg_left hterm1 (by positivity)))
            _ = _ := by ring
        -- Sum `hper_d` over `d₁ ∈ Icc 1 (k + 1)` and re-index `s = r₀ - d₁` in the first sum!
        have hsum_d := Finset.sum_le_sum hper_d
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_d
        have hreindex :
            ∑ d₁ ∈ Finset.Icc 1 (k + 1),
              (((r₀ - d₁ : ℕ) : ℝ) / ((r₀ : ℕ) : ℝ)) *
                (1 - 2 * ε / ((r₀ - d₁ : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ) * (d₁ : ℝ) * qEps ε (r₀ - d₁)) *
                zeroBHBaseConst ε (r₀ - d₁) =
            ∑ s ∈ Finset.Icc 1 (k + 1),
              ((s : ℝ) / ((r₀ : ℕ) : ℝ)) *
                (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * ((r₀ - s : ℕ) : ℝ) * qEps ε s) *
                zeroBHBaseConst ε s := by
          refine Finset.sum_bij (fun d₁ _ => r₀ - d₁) ?_ ?_ ?_ ?_
          · intro d₁ hd₁; rcases Finset.mem_Icc.mp hd₁ with ⟨h1, hk⟩
            exact Finset.mem_Icc.mpr ⟨by dsimp only [r₀]; omega, by dsimp only [r₀]; omega⟩
          · intro d₁ hd₁ d₁' hd₁' heq
            rcases Finset.mem_Icc.mp hd₁ with ⟨_, hk⟩
            rcases Finset.mem_Icc.mp hd₁' with ⟨_, hk'⟩
            dsimp only [r₀] at heq; omega
          · intro s hs; rcases Finset.mem_Icc.mp hs with ⟨h1, hk⟩
            refine ⟨r₀ - s, Finset.mem_Icc.mpr ⟨by dsimp only [r₀]; omega, by dsimp only [r₀]; omega⟩,
              by dsimp only [r₀]; omega⟩
          · intro d₁ hd₁; rcases Finset.mem_Icc.mp hd₁ with ⟨_, hk⟩
            have hsub : r₀ - (r₀ - d₁) = d₁ := by dsimp only [r₀]; omega
            rw [hsub]
        rw [hreindex] at hsum_d
        have hAB : ∑ i ∈ B, (lpNorm p (discreteDeriv i h)) ^ p +
            ∑ i ∈ A, (lpNorm p (discreteDeriv i h)) ^ p = derivEnergy p h := by
          unfold derivEnergy
          have hdisj : Disjoint B A := disjoint_sdiff_self_left
          have hunion : B ∪ A = Finset.univ := by ext i; simp [B]
          rw [← Finset.sum_union hdisj, hunion]
        refine hsum_d.trans_eq ?_
        rw [← mul_add, hAB]
      -- Average `hbipart` over all `A : Finset (Fin n)`!
      have havg :
          ∑ A : Finset (Fin n), ∑ d₁ ∈ Finset.Icc 1 (k + 1),
            ∑ W ∈ A.powersetCard d₁, ∑ V ∈ (Finset.univ \ A).powersetCard (r₀ - d₁),
              |fourierCoeff h (W ∪ V)| ^ qEps ε r₀ =
          ((2 : ℝ) ^ n * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)) * levelSumQε ε r₀ h := by
        by_cases hnr : n < r₀
        · have hemp : (Finset.univ : Finset (Fin n)).powersetCard r₀ = ∅ := by
            rw [Finset.powersetCard_eq_empty]; simp; omega
          have hL0 : ∀ A : Finset (Fin n), ∀ d₁ ∈ Finset.Icc 1 (k + 1),
              ∑ W ∈ A.powersetCard d₁, ∑ V ∈ (Finset.univ \ A).powersetCard (r₀ - d₁),
                |fourierCoeff h (W ∪ V)| ^ qEps ε r₀ = 0 := by
            intro A d₁ hd₁
            have hsum_card : A.card + (Finset.univ \ A).card = n := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
              have := Finset.card_le_univ A; simp only [Fintype.card_fin] at this; omega
            by_cases hA : A.card < d₁
            · rw [Finset.powersetCard_eq_empty.mpr hA, Finset.sum_empty]
            · have hB : (Finset.univ \ A).card < r₀ - d₁ := by omega
              simp [Finset.powersetCard_eq_empty.mpr hB]
          have hlhs0 : ∑ A : Finset (Fin n), ∑ d₁ ∈ Finset.Icc 1 (k + 1),
              ∑ W ∈ A.powersetCard d₁, ∑ V ∈ (Finset.univ \ A).powersetCard (r₀ - d₁),
                |fourierCoeff h (W ∪ V)| ^ qEps ε r₀ = 0 :=
            Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun d₁ hd₁ => hL0 A d₁ hd₁
          rw [hlhs0]; unfold levelSumQε; rw [hemp, Finset.sum_empty, mul_zero]
        · push Not at hnr
          -- For each `A`, the triple sum equals `∑ S ∈ powersetCard r₀ univ with 1 ≤ |S ∩ A| ≤ k + 1, |ĥ(S)|^{q_{r₀}}`!
          have hperA : ∀ A : Finset (Fin n),
              ∑ d₁ ∈ Finset.Icc 1 (k + 1),
                ∑ W ∈ A.powersetCard d₁, ∑ V ∈ (Finset.univ \ A).powersetCard (r₀ - d₁),
                  |fourierCoeff h (W ∪ V)| ^ qEps ε r₀ =
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r₀,
                if 1 ≤ (S ∩ A).card ∧ (S ∩ A).card ≤ k + 1 then |fourierCoeff h S| ^ qEps ε r₀ else 0 := by
            intro A
            rw [← Finset.sum_filter]
            -- Bijection from `Σ d₁ ∈ Icc 1 (k+1), (A.powersetCard d₁ ×ˢ (univ \ A).powersetCard (r₀ - d₁))` to filtered `powersetCard r₀`!
            have hsigma :
                ∑ d₁ ∈ Finset.Icc 1 (k + 1),
                  ∑ W ∈ A.powersetCard d₁, ∑ V ∈ (Finset.univ \ A).powersetCard (r₀ - d₁),
                    |fourierCoeff h (W ∪ V)| ^ qEps ε r₀ =
                ∑ p ∈ (Finset.Icc 1 (k + 1)).sigma (fun d₁ => A.powersetCard d₁ ×ˢ (Finset.univ \ A).powersetCard (r₀ - d₁)),
                  |fourierCoeff h (p.2.1 ∪ p.2.2)| ^ qEps ε r₀ := by
              rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl fun d₁ _ => by rw [Finset.sum_product]
            rw [hsigma]
            refine Finset.sum_bij (fun p _ => p.2.1 ∪ p.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro ⟨d₁, ⟨W, V⟩⟩ hp
              rcases Finset.mem_sigma.mp hp with ⟨hd₁, hWV⟩
              rcases Finset.mem_Icc.mp hd₁ with ⟨hd₁_1, hd₁_k⟩
              rcases Finset.mem_product.mp hWV with ⟨hW, hV⟩
              rcases Finset.mem_powersetCard.mp hW with ⟨hWA, hWcard⟩
              rcases Finset.mem_powersetCard.mp hV with ⟨hVB, hVcard⟩
              dsimp only at hWA hWcard hVB hVcard hd₁_1 hd₁_k
              have hdisjWV : Disjoint W V :=
                Disjoint.mono hWA hVB disjoint_sdiff_self_right
              have hcard_u : (W ∪ V).card = r₀ := by
                rw [Finset.card_union_of_disjoint hdisjWV, hWcard, hVcard]; dsimp only [r₀]; omega
              have hinter : (W ∪ V) ∩ A = W := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union]
                constructor
                · rintro ⟨hxW | hxV, hxA⟩
                  · exact hxW
                  · exact absurd hxA (Finset.mem_sdiff.mp (hVB hxV)).2
                · intro hxW; exact ⟨Or.inl hxW, hWA hxW⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_u⟩, ?_⟩
              rw [hinter, hWcard]; exact ⟨hd₁_1, hd₁_k⟩
            · intro ⟨d₁, ⟨W₁, V₁⟩⟩ hp₁ ⟨d₂, ⟨W₂, V₂⟩⟩ hp₂ heq
              rcases Finset.mem_sigma.mp hp₁ with ⟨_, hWV₁⟩
              rcases Finset.mem_sigma.mp hp₂ with ⟨_, hWV₂⟩
              rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV₁).1 with ⟨hW₁A, hW₁c⟩
              rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV₁).2 with ⟨hV₁B, _⟩
              rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV₂).1 with ⟨hW₂A, hW₂c⟩
              rcases Finset.mem_powersetCard.mp (Finset.mem_product.mp hWV₂).2 with ⟨hV₂B, _⟩
              dsimp only at hW₁A hW₁c hV₁B hW₂A hW₂c hV₂B heq
              have hW : W₁ = W₂ := by
                have h1' : (W₁ ∪ V₁) ∩ A = W₁ := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨hxW | hxV, hxA⟩; exact hxW; exact absurd hxA (Finset.mem_sdiff.mp (hV₁B hxV)).2
                  · intro hxW; exact ⟨Or.inl hxW, hW₁A hxW⟩
                have h2' : (W₂ ∪ V₂) ∩ A = W₂ := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨hxW | hxV, hxA⟩; exact hxW; exact absurd hxA (Finset.mem_sdiff.mp (hV₂B hxV)).2
                  · intro hxW; exact ⟨Or.inl hxW, hW₂A hxW⟩
                rw [← h1', ← h2', heq]
              have hV : V₁ = V₂ := by
                have h1' : (W₁ ∪ V₁) \ A = V₁ := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                  constructor
                  · rintro ⟨hxW | hxV, hxnotA⟩; exact absurd (hW₁A hxW) hxnotA; exact hxV
                  · intro hxV; exact ⟨Or.inr hxV, (Finset.mem_sdiff.mp (hV₁B hxV)).2⟩
                have h2' : (W₂ ∪ V₂) \ A = V₂ := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                  constructor
                  · rintro ⟨hxW | hxV, hxnotA⟩; exact absurd (hW₂A hxW) hxnotA; exact hxV
                  · intro hxV; exact ⟨Or.inr hxV, (Finset.mem_sdiff.mp (hV₂B hxV)).2⟩
                rw [← h1', ← h2', heq]
              have hd : d₁ = d₂ := by rw [← hW₁c, ← hW₂c, hW]
              subst hd; subst hW; subst hV; rfl
            · intro S hS
              rcases Finset.mem_filter.mp hS with ⟨hSp, hc1, hck⟩
              have hScard : S.card = r₀ := (Finset.mem_powersetCard.mp hSp).2
              refine ⟨⟨(S ∩ A).card, (S ∩ A, S \ A)⟩, ?_, by ext x; by_cases hx : x ∈ A <;> simp [hx]⟩
              refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hck⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
              · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩
              · refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
                dsimp only
                have hadd : (S ∩ A).card + (S \ A).card = S.card := Finset.card_inter_add_card_sdiff S A
                omega
          simp_rw [hperA]
          rw [Finset.sum_comm]
          unfold levelSumQε
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hScard : S.card = r₀ := (Finset.mem_powersetCard.mp hS).2
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard_eq : ((Finset.univ : Finset (Finset (Fin n))).filter
              (fun A => 1 ≤ (S ∩ A).card ∧ (S ∩ A).card ≤ k + 1)).card =
              (2 ^ r₀ - 2) * 2 ^ (n - r₀) := by
            have h1 := card_split_bipartitions S (by rw [hScard]; dsimp only [r₀]; omega)
            rw [hScard] at h1
            have hrsub : r₀ - 1 = k + 1 := by dsimp only [r₀]; omega
            rw [hrsub] at h1
            exact h1
          rw [hcard_eq]
          have h2le : 2 ≤ 2 ^ r₀ := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by norm_num) (by dsimp only [r₀]; omega)
          rw [Nat.cast_mul, Nat.cast_sub h2le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
          have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ r₀ * (2 : ℝ) ^ (n - r₀) := by
            rw [← pow_add, Nat.add_sub_of_le hnr]
          have hpow_r : (2 : ℝ) ^ r₀ = 2 * (2 : ℝ) ^ (k + 1) := by
            dsimp only [r₀]; rw [pow_succ']
          rw [hpow_split, hpow_r]
          have h2k_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          field_simp [h2k_ne]
      -- Conclude from `havg` + summing `hbipart` over all `A : Finset (Fin n)`!
      have hsumA :
          ∑ A : Finset (Fin n), ∑ d₁ ∈ Finset.Icc 1 (k + 1),
            ∑ W ∈ A.powersetCard d₁, ∑ V ∈ (Finset.univ \ A).powersetCard (r₀ - d₁),
              |fourierCoeff h (W ∪ V)| ^ qEps ε r₀ ≤
          (2 : ℝ) ^ n * ((∑ s ∈ Finset.Icc 1 (k + 1),
            ((s : ℝ) / ((r₀ : ℕ) : ℝ)) *
              (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * ((r₀ - s : ℕ) : ℝ) * qEps ε s) *
              zeroBHBaseConst ε s) * derivEnergy p h) := by
        calc _ ≤ ∑ _A : Finset (Fin n), ((∑ s ∈ Finset.Icc 1 (k + 1),
              ((s : ℝ) / ((r₀ : ℕ) : ℝ)) *
                (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * ((r₀ - s : ℕ) : ℝ) * qEps ε s) *
                zeroBHBaseConst ε s) * derivEnergy p h) := Finset.sum_le_sum fun A _ => hbipart A
          _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
              norm_cast
      rw [havg] at hsumA
      have hden_pos : 0 < 1 - ((2 : ℝ) ^ (k + 1))⁻¹ := by
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hinv : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        linarith
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hstep : (1 - ((2 : ℝ) ^ (k + 1))⁻¹) * levelSumQε ε r₀ h ≤
          (∑ s ∈ Finset.Icc 1 (k + 1),
            ((s : ℝ) / ((r₀ : ℕ) : ℝ)) *
              (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * ((r₀ - s : ℕ) : ℝ) * qEps ε s) *
              zeroBHBaseConst ε s) * derivEnergy p h := by
        rw [mul_assoc] at hsumA
        exact le_of_mul_le_mul_left hsumA h2n_pos
      rw [show r₀ = k + 2 from rfl, zeroBHBaseConst_succ_succ]
      calc levelSumQε ε r₀ h
          = (1 - ((2 : ℝ) ^ (k + 1))⁻¹)⁻¹ * ((1 - ((2 : ℝ) ^ (k + 1))⁻¹) * levelSumQε ε r₀ h) :=
              (inv_mul_cancel_left₀ hden_pos.ne' (levelSumQε ε r₀ h)).symm
        _ ≤ (1 - ((2 : ℝ) ^ (k + 1))⁻¹)⁻¹ * ((∑ s ∈ Finset.Icc 1 (k + 1),
              ((s : ℝ) / ((r₀ : ℕ) : ℝ)) *
                (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * ((r₀ - s : ℕ) : ℝ) * qEps ε s) *
                zeroBHBaseConst ε s) * derivEnergy p h) :=
              mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hden_pos.le)
        _ = _ := by ring

/-! ### Section 5: Theorem R4-1 (Zero-BH Interior-ε Blei–Parseval Bootstrap) -/

/-- Exact exponential MGF of block size `|S ∩ φ⁻¹(j)|` over uniform `L`-colorings `φ : Fin n → Fin L`. -/
private lemma coloring_mgf_identity {n L : ℕ} (S : Finset (Fin n)) (j : Fin L) (t : ℝ) :
    ∑ φ : Fin n → Fin L, Real.exp (t * ((S.filter (fun i => φ i = j)).card : ℝ)) =
      (L : ℝ) ^ (n - S.card) * ((L : ℝ) - 1 + Real.exp t) ^ S.card := by
  have hL_pos : 0 < L := Fin.pos j
  have hpt : ∀ φ : Fin n → Fin L,
      Real.exp (t * ((S.filter (fun i => φ i = j)).card : ℝ)) =
        ∏ i : Fin n, if i ∈ S then (if φ i = j then Real.exp t else 1) else 1 := by
    intro φ
    have hsum : t * ((S.filter (fun i => φ i = j)).card : ℝ) =
        ∑ i : Fin n, if i ∈ S then (if φ i = j then t else 0) else 0 := by
      have h1 : ∑ i : Fin n, (if i ∈ S then (if φ i = j then t else 0) else 0) =
          ∑ i ∈ S.filter (fun i => φ i = j), t := by
        calc ∑ i : Fin n, (if i ∈ S then (if φ i = j then t else 0) else 0)
            = ∑ i : Fin n, if i ∈ S ∧ φ i = j then t else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hiS : i ∈ S <;> by_cases hφ : φ i = j <;> simp [hiS, hφ]
          _ = ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i ∈ S ∧ φ i = j), t :=
              (Finset.sum_filter _ _).symm
          _ = ∑ i ∈ S.filter (fun i => φ i = j), t := by congr 1; ext i; simp
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hiS : i ∈ S <;> by_cases hφ : φ i = j <;> simp [hiS, hφ]
  simp_rw [hpt]
  rw [← Fintype.prod_sum (fun (i : Fin n) (c : Fin L) =>
    if i ∈ S then (if c = j then Real.exp t else (1 : ℝ)) else 1)]
  have hinner : ∀ i : Fin n,
      (∑ c : Fin L, if i ∈ S then (if c = j then Real.exp t else (1 : ℝ)) else 1) =
        if i ∈ S then (L : ℝ) - 1 + Real.exp t else (L : ℝ) := by
    intro i
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl]
      have hne : ∀ c ∈ Finset.univ.erase j, (if c = j then Real.exp t else (1 : ℝ)) = 1 :=
        fun c hc => if_neg (Finset.ne_of_mem_erase hc)
      rw [Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      ring
    · simp only [hiS, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [hinner]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc1 : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
    have : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
    rw [this]
  have hc2 : (Finset.univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
    have : Finset.univ.filter (fun i : Fin n => i ∉ S) = Finset.univ \ S := by ext i; simp
    rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  rw [hc1, hc2, mul_comm]

/-- Elementary two-sided multiplicative Chernoff bound for uniform `L`-colorings (`η ∈ (0, 1/16]`). -/
private lemma card_balanced_colorings {n m r : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin n)} (hS : S.card = r)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) :
    let L : ℕ := m + 1
    let good : Finset (Fin n → Fin L) :=
      Finset.univ.filter fun φ => ∀ j : Fin L,
        (1 - η) * ((r : ℝ) / (L : ℝ)) ≤ ((S.filter (fun i => φ i = j)).card : ℝ) ∧
        ((S.filter (fun i => φ i = j)).card : ℝ) ≤ (1 + η) * ((r : ℝ) / (L : ℝ))
    (1 - 2 * (L : ℝ) * Real.exp (-(η ^ 2 * (r : ℝ) / (5 * (L : ℝ))))) * ((L : ℝ) ^ n) ≤ (good.card : ℝ) := by
  intro L good
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hmgf_le : ∀ (j : Fin L) (t : ℝ),
      ∑ φ : Fin n → Fin L, Real.exp (t * ((S.filter (fun i => φ i = j)).card : ℝ)) ≤
        Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp t - 1)) * (L : ℝ) ^ n := by
    intro j t
    rw [coloring_mgf_identity S j t, hS]
    have hpow_split : (L : ℝ) ^ n = (L : ℝ) ^ (n - r) * (L : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel (hS ▸ hSn)]
    rw [hpow_split]
    have hbase_nn : 0 ≤ (L : ℝ) - 1 + Real.exp t := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      linarith [Real.exp_pos t]
    have hdiv : (L : ℝ) - 1 + Real.exp t = (L : ℝ) * (1 + (Real.exp t - 1) / (L : ℝ)) := by
      field_simp [hL_pos.ne']; ring
    rw [hdiv, mul_pow]
    have hstep : (1 + (Real.exp t - 1) / (L : ℝ)) ^ r ≤ Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp t - 1)) := by
      have h1 : 1 + (Real.exp t - 1) / (L : ℝ) ≤ Real.exp ((Real.exp t - 1) / (L : ℝ)) := by
        linarith [Real.add_one_le_exp ((Real.exp t - 1) / (L : ℝ))]
      have hnn : 0 ≤ 1 + (Real.exp t - 1) / (L : ℝ) := by
        have h2 : (L : ℝ) * (1 + (Real.exp t - 1) / (L : ℝ)) = (L : ℝ) - 1 + Real.exp t := hdiv.symm
        nlinarith
      calc (1 + (Real.exp t - 1) / (L : ℝ)) ^ r
          ≤ (Real.exp ((Real.exp t - 1) / (L : ℝ))) ^ r := pow_le_pow_left₀ hnn h1 r
        _ = Real.exp ((r : ℝ) * ((Real.exp t - 1) / (L : ℝ))) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp t - 1)) := by congr 1; ring
    calc (L : ℝ) ^ (n - r) * ((L : ℝ) ^ r * (1 + (Real.exp t - 1) / (L : ℝ)) ^ r)
        = (1 + (Real.exp t - 1) / (L : ℝ)) ^ r * ((L : ℝ) ^ (n - r) * (L : ℝ) ^ r) := by ring
      _ ≤ Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp t - 1)) * ((L : ℝ) ^ (n - r) * (L : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
  -- Per-color upper tail (`t = η / 2`)!
  have hupper : ∀ j : Fin L,
      ((Finset.univ.filter fun φ : Fin n → Fin L =>
        (1 + η) * ((r : ℝ) / (L : ℝ)) < ((S.filter (fun i => φ i = j)).card : ℝ)).card : ℝ) ≤
      Real.exp (-(η ^ 2 * (r : ℝ) / (5 * (L : ℝ)))) * (L : ℝ) ^ n := by
    intro j
    set t : ℝ := η / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have hexp_t : Real.exp t - 1 ≤ t / (1 - t) := by
      have h1mt : 0 < 1 - t := by dsimp only [t]; linarith
      have hle : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
        calc Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
          _ ≤ (1 - t)⁻¹ := inv_anti₀ h1mt hle
      have hsub : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1mt.ne']; ring
      linarith
    have hexp_bound : Real.exp t - 1 - (1 + η) * t ≤ -(η ^ 2 / 5) := by
      have h1mt : 0 < 1 - t := by dsimp only [t]; linarith
      have h1 : t / (1 - t) - (1 + η) * t ≤ -(η ^ 2 / 5) := by
        rw [div_sub' h1mt.ne', div_le_iff₀ h1mt]
        dsimp only [t]; nlinarith
      linarith
    set badU : Finset (Fin n → Fin L) :=
      Finset.univ.filter fun φ => (1 + η) * ((r : ℝ) / (L : ℝ)) < ((S.filter (fun i => φ i = j)).card : ℝ)
    set thr : ℝ := t * ((1 + η) * ((r : ℝ) / (L : ℝ)))
    have hmarkov : (badU.card : ℝ) * Real.exp thr ≤
        ∑ φ : Fin n → Fin L, Real.exp (t * ((S.filter (fun i => φ i = j)).card : ℝ)) := by
      calc (badU.card : ℝ) * Real.exp thr
          = ∑ _φ ∈ badU, Real.exp thr := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ φ ∈ badU, Real.exp (t * ((S.filter (fun i => φ i = j)).card : ℝ)) := by
            refine Finset.sum_le_sum fun φ hφ => Real.exp_le_exp.mpr ?_
            have hgt := (Finset.mem_filter.mp hφ).2
            exact (mul_lt_mul_of_pos_left hgt ht_pos).le
        _ ≤ ∑ φ : Fin n → Fin L, Real.exp (t * ((S.filter (fun i => φ i = j)).card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
    have hcomb := hmarkov.trans (hmgf_le j t)
    have hdiv : (badU.card : ℝ) ≤
        Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp t - 1) - thr) * (L : ℝ) ^ n := by
      have hepos : 0 < Real.exp thr := Real.exp_pos _
      rw [Real.exp_sub]
      have h1 : (badU.card : ℝ) ≤ (Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp t - 1)) * (L : ℝ) ^ n) / Real.exp thr :=
        (le_div_iff₀ hepos).mpr hcomb
      linarith [show (Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp t - 1)) * (L : ℝ) ^ n) / Real.exp thr =
        Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp t - 1)) / Real.exp thr * (L : ℝ) ^ n by ring]
    refine hdiv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
    have hrew : ((r : ℝ) / (L : ℝ)) * (Real.exp t - 1) - thr =
        ((r : ℝ) / (L : ℝ)) * (Real.exp t - 1 - (1 + η) * t) := by dsimp only [thr]; ring
    rw [hrew]
    calc ((r : ℝ) / (L : ℝ)) * (Real.exp t - 1 - (1 + η) * t)
        ≤ ((r : ℝ) / (L : ℝ)) * (-(η ^ 2 / 5)) := mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = -(η ^ 2 * (r : ℝ) / (5 * (L : ℝ))) := by ring
  -- Per-color lower tail (`t = -η`)!
  have hlower : ∀ j : Fin L,
      ((Finset.univ.filter fun φ : Fin n → Fin L =>
        ((S.filter (fun i => φ i = j)).card : ℝ) < (1 - η) * ((r : ℝ) / (L : ℝ))).card : ℝ) ≤
      Real.exp (-(η ^ 2 * (r : ℝ) / (5 * (L : ℝ)))) * (L : ℝ) ^ n := by
    intro j
    have hexp_neg : Real.exp (-η) ≤ 1 - η + (2 / 3 : ℝ) * η ^ 2 := by
      have hsum3 : 1 + η + η ^ 2 / 2 ≤ Real.exp η := by
        have h := Real.sum_le_exp_of_nonneg hη0.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hprod : 1 ≤ (1 - η + (2 / 3 : ℝ) * η ^ 2) * (1 + η + η ^ 2 / 2) := by
        nlinarith [sq_nonneg η, sq_nonneg (η ^ 2)]
      have hpoly_pos : 0 < 1 + η + η ^ 2 / 2 := by positivity
      have hmul_le : 1 ≤ (1 - η + (2 / 3 : ℝ) * η ^ 2) * Real.exp η :=
        hprod.trans (mul_le_mul_of_nonneg_left hsum3 (by nlinarith))
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos η)).mpr (by linarith)
    have hexp_bound : Real.exp (-η) - 1 + η * (1 - η) ≤ -(η ^ 2 / 5) := by nlinarith
    set badL : Finset (Fin n → Fin L) :=
      Finset.univ.filter fun φ => ((S.filter (fun i => φ i = j)).card : ℝ) < (1 - η) * ((r : ℝ) / (L : ℝ))
    set thr : ℝ := (-η) * ((1 - η) * ((r : ℝ) / (L : ℝ)))
    have hmarkov : (badL.card : ℝ) * Real.exp thr ≤
        ∑ φ : Fin n → Fin L, Real.exp ((-η) * ((S.filter (fun i => φ i = j)).card : ℝ)) := by
      calc (badL.card : ℝ) * Real.exp thr
          = ∑ _φ ∈ badL, Real.exp thr := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ φ ∈ badL, Real.exp ((-η) * ((S.filter (fun i => φ i = j)).card : ℝ)) := by
            refine Finset.sum_le_sum fun φ hφ => Real.exp_le_exp.mpr ?_
            have hlt := (Finset.mem_filter.mp hφ).2
            nlinarith
        _ ≤ ∑ φ : Fin n → Fin L, Real.exp ((-η) * ((S.filter (fun i => φ i = j)).card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
    have hcomb := hmarkov.trans (hmgf_le j (-η))
    have hdiv : (badL.card : ℝ) ≤
        Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp (-η) - 1) - thr) * (L : ℝ) ^ n := by
      have hepos : 0 < Real.exp thr := Real.exp_pos _
      rw [Real.exp_sub]
      have h1 : (badL.card : ℝ) ≤ (Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp (-η) - 1)) * (L : ℝ) ^ n) / Real.exp thr :=
        (le_div_iff₀ hepos).mpr hcomb
      linarith [show (Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp (-η) - 1)) * (L : ℝ) ^ n) / Real.exp thr =
        Real.exp (((r : ℝ) / (L : ℝ)) * (Real.exp (-η) - 1)) / Real.exp thr * (L : ℝ) ^ n by ring]
    refine hdiv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
    have hrew : ((r : ℝ) / (L : ℝ)) * (Real.exp (-η) - 1) - thr =
        ((r : ℝ) / (L : ℝ)) * (Real.exp (-η) - 1 + η * (1 - η)) := by dsimp only [thr]; ring
    rw [hrew]
    calc ((r : ℝ) / (L : ℝ)) * (Real.exp (-η) - 1 + η * (1 - η))
        ≤ ((r : ℝ) / (L : ℝ)) * (-(η ^ 2 / 5)) := mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = -(η ^ 2 * (r : ℝ) / (5 * (L : ℝ))) := by ring
  -- Union bound over all `j : Fin L`!
  have hbad_sub : Finset.univ \ good ⊆
      Finset.univ.biUnion (fun j : Fin L =>
        (Finset.univ.filter fun φ : Fin n → Fin L =>
          ((S.filter (fun i => φ i = j)).card : ℝ) < (1 - η) * ((r : ℝ) / (L : ℝ))) ∪
        (Finset.univ.filter fun φ : Fin n → Fin L =>
          (1 + η) * ((r : ℝ) / (L : ℝ)) < ((S.filter (fun i => φ i = j)).card : ℝ))) := by
    intro φ hφ
    have hnot : ¬ ∀ j : Fin L,
        (1 - η) * ((r : ℝ) / (L : ℝ)) ≤ ((S.filter (fun i => φ i = j)).card : ℝ) ∧
        ((S.filter (fun i => φ i = j)).card : ℝ) ≤ (1 + η) * ((r : ℝ) / (L : ℝ)) := by
      intro hall; exact (Finset.mem_sdiff.mp hφ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    push Not at hnot
    rcases hnot with ⟨j, hj⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    by_cases h1 : (1 - η) * ((r : ℝ) / (L : ℝ)) ≤ ((S.filter (fun i => φ i = j)).card : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj h1⟩)
    · push Not at h1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
  have hbad_card : ((Finset.univ \ good).card : ℝ) ≤
      2 * (L : ℝ) * Real.exp (-(η ^ 2 * (r : ℝ) / (5 * (L : ℝ)))) * (L : ℝ) ^ n := by
    have h1 : (Finset.univ \ good).card ≤
        ∑ j : Fin L,
          ((Finset.univ.filter fun φ : Fin n → Fin L =>
            ((S.filter (fun i => φ i = j)).card : ℝ) < (1 - η) * ((r : ℝ) / (L : ℝ))).card +
           (Finset.univ.filter fun φ : Fin n → Fin L =>
            (1 + η) * ((r : ℝ) / (L : ℝ)) < ((S.filter (fun i => φ i = j)).card : ℝ)).card) :=
      (Finset.card_le_card hbad_sub).trans
        ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun j _ => Finset.card_union_le _ _))
    have h1R : ((Finset.univ \ good).card : ℝ) ≤
        ∑ j : Fin L,
          (((Finset.univ.filter fun φ : Fin n → Fin L =>
            ((S.filter (fun i => φ i = j)).card : ℝ) < (1 - η) * ((r : ℝ) / (L : ℝ))).card : ℝ) +
           ((Finset.univ.filter fun φ : Fin n → Fin L =>
            (1 + η) * ((r : ℝ) / (L : ℝ)) < ((S.filter (fun i => φ i = j)).card : ℝ)).card : ℝ)) := by
      exact_mod_cast h1
    calc ((Finset.univ \ good).card : ℝ)
        ≤ ∑ _j : Fin L, (2 * Real.exp (-(η ^ 2 * (r : ℝ) / (5 * (L : ℝ)))) * (L : ℝ) ^ n) :=
          h1R.trans (Finset.sum_le_sum fun j _ => by linarith [hlower j, hupper j])
      _ = 2 * (L : ℝ) * Real.exp (-(η ^ 2 * (r : ℝ) / (5 * (L : ℝ)))) * (L : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htot : (good.card : ℝ) + ((Finset.univ \ good).card : ℝ) = (L : ℝ) ^ n := by
    have hnat : good.card + (Finset.univ \ good).card = L ^ n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le (by
            have := Finset.card_le_univ good
            simpa [Fintype.card_fun, Fintype.card_fin] using this)]
    exact_mod_cast hnat
  linarith

/-- Step 2 helper: Simultaneous Bonami–Beckner + 1D Hölder over any degree window `W ⊆ [0, t_max]`. -/
private lemma simultaneous_bonami_beckner_window (hhyp : HypercontractivityHyp)
    {m : ℕ} (G : Cube m → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {s : ℕ} (hs : 1 ≤ s) (W : Finset ℕ) (t_max : ℝ) (hW : ∀ t ∈ W, (t : ℝ) ≤ t_max) :
    ∑ t ∈ W, ((l2Norm (homogPart t G)) ^ 2) ^ (qEps ε s / 2) ≤
      ((W.card : ℝ) ^ (ε / (s : ℝ))) *
        (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * t_max * qEps ε s) *
        (lpNorm (qEps ε s) G) ^ (qEps ε s) := by
  set q : ℝ := qEps ε s
  have hq1 : 1 < q := qEps_gt_one hε1 hs
  have hq2 : q ≤ 2 := (qEps_lt_two hε0 hs).le
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  set τsq : ℝ := 1 - 2 * ε / (s : ℝ)
  have hτ_eq : q - 1 = τsq := by dsimp only [q, qEps, τsq]; ring
  have hτ_pos : 0 < τsq := by linarith
  have hτ_le1 : τsq ≤ 1 := by
    dsimp only [τsq]
    have hpos : 0 < 2 * ε / (s : ℝ) := by positivity
    linarith
  -- Pull out `τsq ^ (-(1/2) * t_max * q)` term-by-term!
  have hpull :
      ∑ t ∈ W, ((l2Norm (homogPart t G)) ^ 2) ^ (q / 2) ≤
        τsq ^ (-(1 / 2 : ℝ) * t_max * q) *
          ∑ t ∈ W, (τsq ^ t * (l2Norm (homogPart t G)) ^ 2) ^ (q / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hτ_mono : τsq ^ t_max ≤ τsq ^ (t : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (hW t ht)
    have h1 : (l2Norm (homogPart t G)) ^ 2 ≤ τsq ^ (-t_max) * (τsq ^ t * (l2Norm (homogPart t G)) ^ 2) := by
      have hmul : 1 ≤ τsq ^ (-t_max) * τsq ^ (t : ℝ) := by
        rw [Real.rpow_neg hτ_pos.le]
        exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos hτ_pos _)).mpr hτ_mono
      rw [← Real.rpow_natCast τsq t]
      calc (l2Norm (homogPart t G)) ^ 2
          = 1 * (l2Norm (homogPart t G)) ^ 2 := (one_mul _).symm
        _ ≤ (τsq ^ (-t_max) * τsq ^ (t : ℝ)) * (l2Norm (homogPart t G)) ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = τsq ^ (-t_max) * (τsq ^ (t : ℝ) * (l2Norm (homogPart t G)) ^ 2) := by ring
    have hrpow := Real.rpow_le_rpow (sq_nonneg _) h1 (by positivity : (0 : ℝ) ≤ q / 2)
    refine hrpow.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hτ_pos.le _) (mul_nonneg (pow_nonneg hτ_pos.le _) (sq_nonneg _)),
        ← Real.rpow_mul hτ_pos.le]
    congr 2; ring
  -- 2-term Hölder over `t ∈ W` with weights `ε / s` and `q / 2`!
  have hw_sum : ε / (s : ℝ) + q / 2 = 1 := by
    dsimp only [q, qEps]; field_simp [hs_pos.ne']; ring
  have hhold :
      ∑ t ∈ W, (τsq ^ t * (l2Norm (homogPart t G)) ^ 2) ^ (q / 2) ≤
        ((W.card : ℝ) ^ (ε / (s : ℝ))) *
          (∑ t ∈ W, τsq ^ t * (l2Norm (homogPart t G)) ^ 2) ^ (q / 2) := by
    have h2 := finset_holder2 W (fun _ => (1 : ℝ)) (fun t => τsq ^ t * (l2Norm (homogPart t G)) ^ 2)
      (fun _ _ => zero_le_one) (fun t _ => mul_nonneg (pow_nonneg hτ_pos.le _) (sq_nonneg _))
      (div_pos hε0 hs_pos) (by positivity) hw_sum
    simpa [Real.one_rpow, Finset.sum_const, nsmul_eq_mul] using h2
  -- Simultaneous Bonami–Beckner bounds `∑_{t ∈ W} τsq^t ‖G^{=t}‖_2^2 ≤ ‖G‖_q^2`!
  have hsim_W : ∑ t ∈ W, τsq ^ t * (l2Norm (homogPart t G)) ^ 2 ≤ (lpNorm q G) ^ 2 := by
    have hzero_gt : ∀ t ∈ W, m < t → τsq ^ t * (l2Norm (homogPart t G)) ^ 2 = 0 := by
      intro t _ htm
      rw [l2Norm_homogPart_sq, Finset.powersetCard_eq_empty.mpr (by simpa using htm), Finset.sum_empty, mul_zero]
    have hsplit : ∑ t ∈ W, τsq ^ t * (l2Norm (homogPart t G)) ^ 2 =
        ∑ t ∈ W ∩ Finset.range (m + 1), τsq ^ t * (l2Norm (homogPart t G)) ^ 2 := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun t ht hnot => ?_
      have htm : m < t := by
        have : t ∉ Finset.range (m + 1) := fun hr => hnot (Finset.mem_inter.mpr ⟨ht, hr⟩)
        rw [Finset.mem_range] at this; omega
      exact hzero_gt t ht htm
    rw [hsplit]
    have hsub : ∑ t ∈ W ∩ Finset.range (m + 1), τsq ^ t * (l2Norm (homogPart t G)) ^ 2 ≤
        ∑ t ∈ Finset.range (m + 1), τsq ^ t * (l2Norm (homogPart t G)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun t _ _ => mul_nonneg (pow_nonneg hτ_pos.le _) (sq_nonneg _)
    have hbb := bonami_beckner_simultaneous hhyp hq1 hq2 G
    rw [hτ_eq] at hbb
    exact hsub.trans hbb
  have hsim_rpow : (∑ t ∈ W, τsq ^ t * (l2Norm (homogPart t G)) ^ 2) ^ (q / 2) ≤ (lpNorm q G) ^ q := by
    calc _ ≤ ((lpNorm q G) ^ 2) ^ (q / 2) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hτ_pos.le _) (sq_nonneg _))
            hsim_W (by positivity)
      _ = (lpNorm q G) ^ q := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (lpNorm_nonneg _ _)]; congr 1; ring
  calc ∑ t ∈ W, ((l2Norm (homogPart t G)) ^ 2) ^ (q / 2)
      ≤ τsq ^ (-(1 / 2 : ℝ) * t_max * q) * (((W.card : ℝ) ^ (ε / (s : ℝ))) * (lpNorm q G) ^ q) :=
        hpull.trans (mul_le_mul_of_nonneg_left
          (hhold.trans (mul_le_mul_of_nonneg_left hsim_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
          (Real.rpow_nonneg hτ_pos.le _))
    _ = _ := by ring

/-- Elementary log-contraction inequality (`0` calculus!):
for `u ∈ (0, 1/3]`, `(1 - u / 2) * (-Real.log (1 - u)) ≤ u + u ^ 3`. -/
private lemma log_contraction_elementary {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 3) :
    (1 - u / 2) * (-Real.log (1 - u)) ≤ u + u ^ 3 := by
  set v : ℝ := u + u ^ 2 / 2 + u ^ 3
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hsum4 : 1 + v + v ^ 2 / 2 + v ^ 3 / 6 ≤ Real.exp v := by
    have h := Real.sum_le_exp_of_nonneg hv_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpoly : 1 ≤ (1 - u) * (1 + v + v ^ 2 / 2 + v ^ 3 / 6) := by
    have htrunc : 1 + u + u ^ 2 / 2 + u ^ 3 + (u + u ^ 2 / 2) ^ 2 / 2 + u ^ 3 / 6 ≤
        1 + v + v ^ 2 / 2 + v ^ 3 / 6 := by
      dsimp only [v]; nlinarith [sq_nonneg u, sq_nonneg (u ^ 2), sq_nonneg (u ^ 3)]
    have hmul : 1 ≤ (1 - u) * (1 + u + u ^ 2 / 2 + u ^ 3 + (u + u ^ 2 / 2) ^ 2 / 2 + u ^ 3 / 6) := by
      have hexp : (1 - u) * (1 + u + u ^ 2 / 2 + u ^ 3 + (u + u ^ 2 / 2) ^ 2 / 2 + u ^ 3 / 6) - 1 =
          u ^ 3 * (2 / 3 - 37 / 24 * u - 1 / 8 * u ^ 2) := by ring
      have hbrack : 0 ≤ 2 / 3 - 37 / 24 * u - 1 / 8 * u ^ 2 := by
        have hu2 : u ^ 2 ≤ 1 / 9 := by nlinarith
        linarith
      nlinarith [pow_pos hu0 3]
    exact hmul.trans (mul_le_mul_of_nonneg_left htrunc (by linarith))
  have h1mu_pos : 0 < 1 - u := by linarith
  have hexp_ge : (1 - u)⁻¹ ≤ Real.exp v :=
    (inv_le_iff_one_le_mul₀ h1mu_pos).mpr (by
      calc 1 ≤ (1 - u) * (1 + v + v ^ 2 / 2 + v ^ 3 / 6) := hpoly
        _ ≤ (1 - u) * Real.exp v := mul_le_mul_of_nonneg_left hsum4 h1mu_pos.le
        _ = Real.exp v * (1 - u) := mul_comm _ _)
  have hlog_le : -Real.log (1 - u) ≤ v := by
    have h1 := Real.log_le_log (inv_pos.mpr h1mu_pos) hexp_ge
    rwa [Real.log_inv, Real.log_exp] at h1
  calc (1 - u / 2) * (-Real.log (1 - u))
      ≤ (1 - u / 2) * v := mul_le_mul_of_nonneg_left hlog_le (by linarith)
    _ = u + 3 / 4 * u ^ 3 - u ^ 4 / 2 := by dsimp only [v]; ring
    _ ≤ u + u ^ 3 := by nlinarith [pow_pos hu0 3]

/-- Elementary `1 - x ≥ exp (-2 x)` for `0 ≤ x ≤ 1 / 2`. -/
private lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have hsum3 : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * x) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpoly : 1 ≤ (1 - x) * (1 + 2 * x + 2 * x ^ 2) := by
    have : (1 - x) * (1 + 2 * x + 2 * x ^ 2) - 1 = x * (1 - 2 * x ^ 2) := by ring
    nlinarith [sq_nonneg x]
  have h1mx : 0 < 1 - x := by linarith
  rw [Real.exp_neg]
  have h1 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hsum3 h1mx.le)
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith [mul_comm (1 - x) (Real.exp (2 * x))])

/-- Step 1 helper: for a fixed coloring `φ : Fin n → Fin (m + 1)` and fixed level `r ≥ 2(m+1)`,
groups balanced `S` (`|S| = r`) by multidegree `d ∈ D_bal r` and applies `blei_parseval_amgm`. -/
private lemma fixed_coloring_step1
    {n m r : ℕ} (hm : 1 ≤ m) (hr : 2 * (m + 1) ≤ r)
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (_hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (h : Cube n → ℝ) (hinf : linfNorm h ≤ 1)
    (φ : Fin n → Fin (m + 1)) :
    let L : ℕ := m + 1
    let A : Fin L → Finset (Fin n) := fun j => Finset.univ.filter (fun i => φ i = j)
    let isBal : Finset (Fin n) → Prop := fun S =>
      ∀ j : Fin L,
        (1 - η) * ((r : ℝ) / (L : ℝ)) ≤ ((S.filter (fun i => φ i = j)).card : ℝ) ∧
        ((S.filter (fun i => φ i = j)).card : ℝ) ≤ (1 + η) * ((r : ℝ) / (L : ℝ))
    let D_bal : Finset (Fin L → ℕ) :=
      (Fintype.piFinset (fun _ : Fin L => Finset.Icc 1 r)).filter fun d =>
        (∑ j : Fin L, d j = r) ∧
        ∀ j : Fin L, (1 - η) * ((r : ℝ) / (L : ℝ)) ≤ (d j : ℝ) ∧
          (d j : ℝ) ≤ (1 + η) * ((r : ℝ) / (L : ℝ))
    ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter isBal,
      |fourierCoeff h S| ^ qEps ε r ≤
    ∑ j : Fin L, ∑ d ∈ D_bal,
      (((r - d j : ℕ) : ℝ) / ((m : ℝ) * (r : ℝ))) *
        ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => (A (j.succAbove k)).powersetCard (d (j.succAbove k))),
          (∑ x ∈ (A j).powersetCard (d j),
            (fourierCoeff h ((Finset.univ.biUnion u_rest) ∪ x)) ^ 2) ^ (qEps ε (r - d j) / 2) := by
  intro L A isBal D_bal
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hA_disj : ∀ j₁ j₂ : Fin L, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hmaps : ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter isBal,
      (fun j : Fin L => (S ∩ A j).card) ∈ D_bal := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hSbal⟩
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hSp).2
    have hfilt_eq : ∀ j : Fin L, S ∩ A j = S.filter (fun i => φ i = j) := fun j => by
      ext i; simp [A]
    have hsum_card : ∑ j : Fin L, (S ∩ A j).card = r := by
      have hbi : Finset.univ.biUnion (fun j : Fin L => S ∩ A j) = S := by
        ext i; simp [A]
      calc ∑ j : Fin L, (S ∩ A j).card
          = (Finset.univ.biUnion (fun j : Fin L => S ∩ A j)).card :=
            (Finset.card_biUnion fun j₁ _ j₂ _ hne =>
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hA_disj j₁ j₂ hne)).symm
        _ = S.card := by rw [hbi]
        _ = r := hScard
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ⟨?_, ?_⟩, hsum_card, ?_⟩
    · have h1 := (hSbal j).1
      rw [← hfilt_eq j] at h1
      have hrL : (2 : ℝ) ≤ (r : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ hL_pos]
        have : 2 * L ≤ r := by dsimp only [L]; omega
        exact_mod_cast (by linarith : 2 * L ≤ r)
      have hgt1 : (1 : ℝ) < ((S ∩ A j).card : ℝ) := by nlinarith
      by_contra hlt; push Not at hlt
      have h0 : (S ∩ A j).card = 0 := by omega
      rw [h0, Nat.cast_zero] at hgt1; linarith
    · calc (S ∩ A j).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        _ = r := hScard
    · intro j; dsimp only; rw [hfilt_eq j]; exact hSbal j
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hper_d : ∀ d ∈ D_bal,
      ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter isBal).filter
          (fun S => (fun j : Fin L => (S ∩ A j).card) = d),
        |fourierCoeff h S| ^ qEps ε r ≤
      ∑ j : Fin L,
        (((r - d j : ℕ) : ℝ) / ((m : ℝ) * (r : ℝ))) *
          ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => (A (j.succAbove k)).powersetCard (d (j.succAbove k))),
            (∑ x ∈ (A j).powersetCard (d j),
              (fourierCoeff h ((Finset.univ.biUnion u_rest) ∪ x)) ^ 2) ^ (qEps ε (r - d j) / 2) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_pi, hd_sum, _⟩
    have hd_ge1 : ∀ j : Fin L, 1 ≤ d j := fun j => (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hd_pi) j)).1
    let U : Fin L → Finset (Finset (Fin n)) := fun j => (A j).powersetCard (d j)
    let a : (Fin L → Finset (Fin n)) → ℝ := fun u => fourierCoeff h (Finset.univ.biUnion u)
    have hbi_inj : Set.InjOn (fun u : Fin L → Finset (Fin n) => Finset.univ.biUnion u)
        (Fintype.piFinset U : Set _) := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      funext j
      have hu1_sub : ∀ l, u₁ l ⊆ A l := fun l => (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₁) l)).1
      have hu2_sub : ∀ l, u₂ l ⊆ A l := fun l => (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₂) l)).1
      have h1 : (Finset.univ.biUnion u₁) ∩ A j = u₁ j := by
        ext i; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨l, hil⟩, hiAj⟩
          by_cases hlj : l = j
          · exact hlj ▸ hil
          · exact absurd hiAj (Finset.disjoint_left.mp (hA_disj l j hlj) (hu1_sub l hil))
        · intro hij; exact ⟨⟨j, hij⟩, hu1_sub j hij⟩
      have h2 : (Finset.univ.biUnion u₂) ∩ A j = u₂ j := by
        ext i; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨l, hil⟩, hiAj⟩
          by_cases hlj : l = j
          · exact hlj ▸ hil
          · exact absurd hiAj (Finset.disjoint_left.mp (hA_disj l j hlj) (hu2_sub l hil))
        · intro hij; exact ⟨⟨j, hij⟩, hu2_sub j hij⟩
      rw [← h1, ← h2, heq]
    have hfiber_eq :
        ∑ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard r).filter isBal).filter
            (fun S => (fun j : Fin L => (S ∩ A j).card) = d),
          |fourierCoeff h S| ^ qEps ε r =
        ∑ u ∈ Fintype.piFinset U, |a u| ^ qEps ε r := by
      symm
      refine Finset.sum_bij (fun u _ => Finset.univ.biUnion u) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u hu
        have hu_sub : ∀ l, u l ⊆ A l := fun l => (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu) l)).1
        have hu_card : ∀ l, (u l).card = d l := fun l => (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu) l)).2
        have hinter : ∀ j, (Finset.univ.biUnion u) ∩ A j = u j := fun j => by
          ext i; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨l, hil⟩, hiAj⟩
            by_cases hlj : l = j
            · exact hlj ▸ hil
            · exact absurd hiAj (Finset.disjoint_left.mp (hA_disj l j hlj) (hu_sub l hil))
          · intro hij; exact ⟨⟨j, hij⟩, hu_sub j hij⟩
        have hucard : (Finset.univ.biUnion u).card = r := by
          rw [Finset.card_biUnion]
          · simp_rw [hu_card]; exact hd_sum
          · intro j₁ _ j₂ _ hne; exact Disjoint.mono (hu_sub j₁) (hu_sub j₂) (hA_disj j₁ j₂ hne)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hucard⟩, ?_⟩, ?_⟩
        · intro j
          have hf : (Finset.univ.biUnion u).filter (fun i => φ i = j) = u j := by
            rw [← hinter j]; ext i; simp [A]
          rw [hf, hu_card j]
          exact (Finset.mem_filter.mp hd).2.2 j
        · funext j; rw [hinter j, hu_card j]
      · intro u₁ hu₁ u₂ hu₂ heq; exact hbi_inj hu₁ hu₂ heq
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨_, hSd⟩
        refine ⟨fun j => S ∩ A j, Fintype.mem_piFinset.mpr fun j => Finset.mem_powersetCard.mpr
          ⟨Finset.inter_subset_right, congrFun hSd j⟩, ?_⟩
        ext i; simp [A]
    have hl2 : ∑ u ∈ Fintype.piFinset U, (a u) ^ 2 ≤ 1 := by
      calc ∑ u ∈ Fintype.piFinset U, (a u) ^ 2
          = ∑ S ∈ (Fintype.piFinset U).image (fun u => Finset.univ.biUnion u), (fourierCoeff h S) ^ 2 :=
            (Finset.sum_image (f := fun S => (fourierCoeff h S) ^ 2) hbi_inj).symm
        _ ≤ ∑ S : Finset (Fin n), (fourierCoeff h S) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ = expectation (fun x => (h x) ^ 2) := (parseval h).symm
        _ ≤ expectation (fun _ : Cube n => (1 : ℝ)) := by
            refine expectation_mono fun x => ?_
            have hx : |h x| ≤ 1 := (abs_le_linfNorm h x).trans hinf
            rw [← sq_abs (h x)]; nlinarith [abs_nonneg (h x)]
        _ = 1 := expectation_const 1
    rw [hfiber_eq]
    have hblei := blei_parseval_amgm hm hε0 hε1 U d hd_ge1 a hl2
    dsimp only at hblei
    rw [hd_sum] at hblei
    refine hblei.trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun u_rest _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [a]; congr 2
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨l, hil⟩
      by_cases hlj : l = j
      · subst hlj; exact Or.inr (by simpa using hil)
      · rcases Fin.exists_succAbove_eq hlj with ⟨k, rfl⟩
        exact Or.inl ⟨k, by simpa [Fin.insertNth_apply_succAbove] using hil⟩
    · rintro (⟨k, hik⟩ | hix)
      · exact ⟨j.succAbove k, by simpa [Fin.insertNth_apply_succAbove] using hik⟩
      · exact ⟨j, by simpa using hix⟩
  exact (Finset.sum_le_sum hper_d).trans_eq Finset.sum_comm

/-- Step 2a helper: Disjoint-packing injection `(r, d, u_rest) ↦ (r - d j, biUnion u_rest, d j)` for fixed `j`. -/
private lemma fixed_coloring_disjoint_pack
    {n m R₀ D s₀ : ℕ} (hm : 15 ≤ m) (hR₀ : 2 * (m + 1) ≤ R₀) (hs₀_ge : 3 ≤ s₀)
    {ε δ η : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hs₀_le : (s₀ : ℝ) ≤ (1 - (1 + η) / ((m + 1 : ℕ) : ℝ)) * (R₀ : ℝ))
    (h : Cube n → ℝ) (φ : Fin n → Fin (m + 1)) (j : Fin (m + 1)) :
    let L : ℕ := m + 1
    let α : ℝ := 1 - 2 * ε - δ
    let A : Fin L → Finset (Fin n) := fun l => Finset.univ.filter (fun i => φ i = l)
    let Ac : Finset (Fin n) := Finset.univ \ A j
    let D_bal : ℕ → Finset (Fin L → ℕ) := fun r =>
      (Fintype.piFinset (fun _ : Fin L => Finset.Icc 1 r)).filter fun d =>
        (∑ l : Fin L, d l = r) ∧
        ∀ l : Fin L, (1 - η) * ((r : ℝ) / (L : ℝ)) ≤ (d l : ℝ) ∧
          (d l : ℝ) ≤ (1 + η) * ((r : ℝ) / (L : ℝ))
    let W_win : ℕ → Finset ℕ := fun s =>
      (Finset.range (D + 1)).filter fun t => 1 ≤ t ∧ (t : ℝ) ≤ ((1 + η) / ((m : ℝ) - η)) * (s : ℝ)
    ∑ r ∈ Finset.Icc R₀ D, ∑ d ∈ D_bal r,
      (r : ℝ) ^ α * (((r - d j : ℕ) : ℝ) / ((m : ℝ) * (r : ℝ))) *
        ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => (A (j.succAbove k)).powersetCard (d (j.succAbove k))),
          (∑ x ∈ (A j).powersetCard (d j),
            (fourierCoeff h ((Finset.univ.biUnion u_rest) ∪ x)) ^ 2) ^ (qEps ε (r - d j) / 2) ≤
    ((1 / (m : ℝ)) * (((m : ℝ) + η) / (L : ℝ)) ^ (2 * ε + δ)) *
      ∑ s ∈ Finset.Icc s₀ D, (s : ℝ) ^ α *
        ∑ T ∈ Ac.powersetCard s,
          ∑ t ∈ W_win s,
            (∑ x ∈ (A j).powersetCard t, (fourierCoeff h (T ∪ x)) ^ 2) ^ (qEps ε s / 2) := by
  intro L α A Ac D_bal W_win
  set C_wt : ℝ := (((m : ℝ) + η) / (L : ℝ)) ^ (2 * ε + δ)
  have hCwt_nn : 0 ≤ C_wt := Real.rpow_nonneg (by positivity) _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hm_sub_η_pos : 0 < (m : ℝ) - η := by
    have : (15 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hA_disj : ∀ j₁ j₂ : Fin L, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  let dom := (Finset.Icc R₀ D).sigma fun r =>
    (D_bal r).sigma fun d =>
      Fintype.piFinset (fun k : Fin m => (A (j.succAbove k)).powersetCard (d (j.succAbove k)))
  let cod := (Finset.Icc s₀ D).sigma fun s =>
    (Ac.powersetCard s) ×ˢ (W_win s)
  have hdom_eq :
      ∑ r ∈ Finset.Icc R₀ D, ∑ d ∈ D_bal r,
        (r : ℝ) ^ α * (((r - d j : ℕ) : ℝ) / ((m : ℝ) * (r : ℝ))) *
          ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => (A (j.succAbove k)).powersetCard (d (j.succAbove k))),
            (∑ x ∈ (A j).powersetCard (d j),
              (fourierCoeff h ((Finset.univ.biUnion u_rest) ∪ x)) ^ 2) ^ (qEps ε (r - d j) / 2) =
      ∑ z ∈ dom,
        (z.1 : ℝ) ^ α * (((z.1 - z.2.1 j : ℕ) : ℝ) / ((m : ℝ) * (z.1 : ℝ))) *
          (∑ x ∈ (A j).powersetCard (z.2.1 j),
            (fourierCoeff h ((Finset.univ.biUnion z.2.2) ∪ x)) ^ 2) ^ (qEps ε (z.1 - z.2.1 j) / 2) := by
    dsimp only [dom]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
  have hcod_eq :
      ((1 / (m : ℝ)) * C_wt) *
        ∑ s ∈ Finset.Icc s₀ D, (s : ℝ) ^ α *
          ∑ T ∈ Ac.powersetCard s,
            ∑ t ∈ W_win s,
              (∑ x ∈ (A j).powersetCard t, (fourierCoeff h (T ∪ x)) ^ 2) ^ (qEps ε s / 2) =
      ∑ w ∈ cod,
        ((1 / (m : ℝ)) * C_wt) * (w.1 : ℝ) ^ α *
          (∑ x ∈ (A j).powersetCard w.2.2, (fourierCoeff h (w.2.1 ∪ x)) ^ 2) ^ (qEps ε w.1 / 2) := by
    dsimp only [cod]; rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by dsimp only; ring
  rw [hdom_eq, hcod_eq]
  let f_map : (Σ r : ℕ, Σ _d : Fin L → ℕ, Fin m → Finset (Fin n)) →
      (Σ _s : ℕ, Finset (Fin n) × ℕ) :=
    fun z => ⟨z.1 - z.2.1 j, (Finset.univ.biUnion z.2.2, z.2.1 j)⟩
  have hterm_le : ∀ z ∈ dom,
      (z.1 : ℝ) ^ α * (((z.1 - z.2.1 j : ℕ) : ℝ) / ((m : ℝ) * (z.1 : ℝ))) *
        (∑ x ∈ (A j).powersetCard (z.2.1 j),
          (fourierCoeff h ((Finset.univ.biUnion z.2.2) ∪ x)) ^ 2) ^ (qEps ε (z.1 - z.2.1 j) / 2) ≤
      ((1 / (m : ℝ)) * C_wt) * ((f_map z).1 : ℝ) ^ α *
        (∑ x ∈ (A j).powersetCard (f_map z).2.2,
          (fourierCoeff h ((f_map z).2.1 ∪ x)) ^ 2) ^ (qEps ε (f_map z).1 / 2) := by
    intro ⟨r, ⟨d, u_rest⟩⟩ hz
    rcases Finset.mem_sigma.mp hz with ⟨hr, hz2⟩
    rcases Finset.mem_sigma.mp hz2 with ⟨hd, _⟩
    rcases Finset.mem_Icc.mp hr with ⟨hrR₀, _⟩
    rcases Finset.mem_filter.mp hd with ⟨hd_pi, hd_sum, hd_bal⟩
    dsimp only [f_map] at hrR₀ hd_pi hd_sum hd_bal ⊢
    set s : ℕ := r - d j
    have hdj_le : d j ≤ r := by
      rw [← hd_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hsr_pos : (0 : ℝ) < (r : ℝ) := by
      have : 1 ≤ r := by omega
      positivity
    have hs_ge_s0 : (s₀ : ℝ) ≤ (s : ℝ) := by
      have hdj_ub := (hd_bal j).2
      have hs_cast : (s : ℝ) = (r : ℝ) - (d j : ℝ) := Nat.cast_sub hdj_le
      have hrR₀R : (R₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrR₀
      have hfac_pos : 0 < 1 - (1 + η) / (L : ℝ) := by
        have : (16 : ℝ) ≤ (L : ℝ) := by dsimp only [L]; exact_mod_cast (by omega : 16 ≤ m + 1)
        rw [sub_pos, div_lt_one hL_pos]; linarith
      calc (s₀ : ℝ) ≤ (1 - (1 + η) / (L : ℝ)) * (R₀ : ℝ) := hs₀_le
        _ ≤ (1 - (1 + η) / (L : ℝ)) * (r : ℝ) := mul_le_mul_of_nonneg_left hrR₀R hfac_pos.le
        _ = (r : ℝ) - (1 + η) * ((r : ℝ) / (L : ℝ)) := by ring
        _ ≤ (r : ℝ) - (d j : ℝ) := by linarith
        _ = (s : ℝ) := hs_cast.symm
    have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < (s₀ : ℝ)) hs_ge_s0
    have hwt_le : (r : ℝ) ^ α * ((s : ℝ) / ((m : ℝ) * (r : ℝ))) ≤ ((1 / (m : ℝ)) * C_wt) * (s : ℝ) ^ α := by
      have hdj_lb := (hd_bal j).1
      have hs_cast : (s : ℝ) = (r : ℝ) - (d j : ℝ) := Nat.cast_sub hdj_le
      have hsr_le : (s : ℝ) / (r : ℝ) ≤ ((m : ℝ) + η) / (L : ℝ) := by
        rw [div_le_div_iff₀ hsr_pos hL_pos]
        have hL_eq : (L : ℝ) = (m : ℝ) + 1 := by dsimp only [L]; push_cast; ring
        have h1 : (1 - η) * (r : ℝ) ≤ (d j : ℝ) * (L : ℝ) := by
          have hdiv : (1 - η) * (r : ℝ) / (L : ℝ) ≤ (d j : ℝ) := by
            linarith [show (1 - η) * ((r : ℝ) / (L : ℝ)) = (1 - η) * (r : ℝ) / (L : ℝ) by ring]
          exact (div_le_iff₀ hL_pos).mp hdiv
        nlinarith
      have hexp_eq : (r : ℝ) ^ α * ((s : ℝ) / ((m : ℝ) * (r : ℝ))) =
          (1 / (m : ℝ)) * ((s : ℝ) / (r : ℝ)) ^ (2 * ε + δ) * (s : ℝ) ^ α := by
        have h1 : (s : ℝ) ^ (2 * ε + δ) * (s : ℝ) ^ α = (s : ℝ) := by
          rw [← Real.rpow_add hs_pos]; dsimp only [α]
          rw [show 2 * ε + δ + (1 - 2 * ε - δ) = (1 : ℝ) by ring, Real.rpow_one]
        have h2 : (r : ℝ) ^ α * (r : ℝ) ^ (2 * ε + δ) = (r : ℝ) := by
          rw [← Real.rpow_add hsr_pos]; dsimp only [α]
          rw [show 1 - 2 * ε - δ + (2 * ε + δ) = (1 : ℝ) by ring, Real.rpow_one]
        have hrp_ne : (r : ℝ) ^ (2 * ε + δ) ≠ 0 := (Real.rpow_pos_of_pos hsr_pos _).ne'
        have hra_ne : (r : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hsr_pos _).ne'
        calc (r : ℝ) ^ α * ((s : ℝ) / ((m : ℝ) * (r : ℝ)))
            = (1 / (m : ℝ)) * (((r : ℝ) ^ α * (s : ℝ)) / (r : ℝ)) := by ring
          _ = (1 / (m : ℝ)) * (((r : ℝ) ^ α * ((s : ℝ) ^ (2 * ε + δ) * (s : ℝ) ^ α)) /
                ((r : ℝ) ^ α * (r : ℝ) ^ (2 * ε + δ))) := by rw [h1, h2]
          _ = (1 / (m : ℝ)) * ((s : ℝ) ^ (2 * ε + δ) / (r : ℝ) ^ (2 * ε + δ)) * (s : ℝ) ^ α := by
              field_simp [hm_pos.ne', hra_ne, hrp_ne]
          _ = (1 / (m : ℝ)) * ((s : ℝ) / (r : ℝ)) ^ (2 * ε + δ) * (s : ℝ) ^ α := by
              rw [Real.div_rpow hs_pos.le hsr_pos.le]
      rw [hexp_eq]
      have hrpow_le : ((s : ℝ) / (r : ℝ)) ^ (2 * ε + δ) ≤ C_wt :=
        Real.rpow_le_rpow (div_nonneg hs_pos.le hsr_pos.le) hsr_le (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
        (Real.rpow_nonneg hs_pos.le _)
    exact mul_le_mul_of_nonneg_right hwt_le (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
  refine (Finset.sum_le_sum hterm_le).trans ?_
  have hmaps_cod : ∀ z ∈ dom, f_map z ∈ cod := by
    intro ⟨r, ⟨d, u_rest⟩⟩ hz
    rcases Finset.mem_sigma.mp hz with ⟨hr, hz2⟩
    rcases Finset.mem_sigma.mp hz2 with ⟨hd, hu_rest⟩
    rcases Finset.mem_Icc.mp hr with ⟨hrR₀, hrD⟩
    rcases Finset.mem_filter.mp hd with ⟨hd_pi, hd_sum, hd_bal⟩
    dsimp only [f_map, cod] at hrR₀ hrD hd_pi hd_sum hd_bal hu_rest ⊢
    set s : ℕ := r - d j
    have hdj_1 : 1 ≤ d j := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hd_pi) j)).1
    have hdj_le : d j ≤ r := by
      rw [← hd_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hs_ge_s0 : s₀ ≤ s := by
      have hs_R : (s₀ : ℝ) ≤ (s : ℝ) := by
        have hdj_ub := (hd_bal j).2
        have hs_cast : (s : ℝ) = (r : ℝ) - (d j : ℝ) := Nat.cast_sub hdj_le
        have hrR₀R : (R₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrR₀
        have hfac_pos : 0 < 1 - (1 + η) / (L : ℝ) := by
          have : (16 : ℝ) ≤ (L : ℝ) := by dsimp only [L]; exact_mod_cast (by omega : 16 ≤ m + 1)
          rw [sub_pos, div_lt_one hL_pos]; linarith
        calc (s₀ : ℝ) ≤ (1 - (1 + η) / (L : ℝ)) * (R₀ : ℝ) := hs₀_le
          _ ≤ (1 - (1 + η) / (L : ℝ)) * (r : ℝ) := mul_le_mul_of_nonneg_left hrR₀R hfac_pos.le
          _ = (r : ℝ) - (1 + η) * ((r : ℝ) / (L : ℝ)) := by ring
          _ ≤ (r : ℝ) - (d j : ℝ) := by linarith
          _ = (s : ℝ) := hs_cast.symm
      exact_mod_cast hs_R
    have hu_sub : ∀ k : Fin m, u_rest k ⊆ A (j.succAbove k) := fun k =>
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu_rest) k)).1
    have hu_card : ∀ k : Fin m, (u_rest k).card = d (j.succAbove k) := fun k =>
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu_rest) k)).2
    have hT_sub : Finset.univ.biUnion u_rest ⊆ Ac := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨k, _, hik⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Finset.disjoint_left.mp (hA_disj (j.succAbove k) j (Fin.succAbove_ne j k)) (hu_sub k hik)
    have hT_card : (Finset.univ.biUnion u_rest).card = s := by
      rw [Finset.card_biUnion]
      · simp_rw [hu_card]
        have hsum_split : d j + ∑ k : Fin m, d (j.succAbove k) = r := by
          rw [← hd_sum, Fin.sum_univ_succAbove d j]
        omega
      · intro k₁ _ k₂ _ hne
        exact Disjoint.mono (hu_sub k₁) (hu_sub k₂)
          (hA_disj (j.succAbove k₁) (j.succAbove k₂) (fun h => hne (Fin.succAbove_right_injective h)))
    have ht_ub : (d j : ℝ) ≤ ((1 + η) / ((m : ℝ) - η)) * (s : ℝ) := by
      have hdj_ub := (hd_bal j).2
      have hs_cast : (s : ℝ) = (r : ℝ) - (d j : ℝ) := Nat.cast_sub hdj_le
      have hL_eq : (L : ℝ) = (m : ℝ) + 1 := by dsimp only [L]; push_cast; ring
      have hmul : (d j : ℝ) * (L : ℝ) ≤ (1 + η) * (r : ℝ) := by
        have hdiv : (d j : ℝ) ≤ (1 + η) * (r : ℝ) / (L : ℝ) := by
          linarith [show (1 + η) * ((r : ℝ) / (L : ℝ)) = (1 + η) * (r : ℝ) / (L : ℝ) by ring]
        exact (le_div_iff₀ hL_pos).mp hdiv
      have h1 : ((m : ℝ) - η) * (d j : ℝ) ≤ (1 + η) * (s : ℝ) := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hm_sub_η_pos]; linarith
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hs_ge_s0, by dsimp only [s]; omega⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), hdj_1, ht_ub⟩
  have hinj_dom : Set.InjOn f_map (dom : Set _) := by
    intro ⟨r₁, ⟨d₁, u₁⟩⟩ hz₁ ⟨r₂, ⟨d₂, u₂⟩⟩ hz₂ heq
    rcases Finset.mem_sigma.mp hz₁ with ⟨_, hz₁'⟩
    rcases Finset.mem_sigma.mp hz₁' with ⟨hd₁, hu₁⟩
    rcases Finset.mem_sigma.mp hz₂ with ⟨_, hz₂'⟩
    rcases Finset.mem_sigma.mp hz₂' with ⟨hd₂, hu₂⟩
    dsimp only [f_map] at hd₁ hu₁ hd₂ hu₂ heq
    have hd₁_le : d₁ j ≤ r₁ := by
      rw [← (Finset.mem_filter.mp hd₁).2.1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hd₂_le : d₂ j ≤ r₂ := by
      rw [← (Finset.mem_filter.mp hd₂).2.1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hs_eq : r₁ - d₁ j = r₂ - d₂ j := congrArg Sigma.fst heq
    have hT_eq : Finset.univ.biUnion u₁ = Finset.univ.biUnion u₂ := by
      have := congrArg (fun w : Σ _s : ℕ, Finset (Fin n) × ℕ => w.2.1) heq
      simpa [f_map] using this
    have ht_eq : d₁ j = d₂ j := by
      have := congrArg (fun w : Σ _s : ℕ, Finset (Fin n) × ℕ => w.2.2) heq
      simpa [f_map] using this
    have hr_eq : r₁ = r₂ := by omega
    have hu1_sub : ∀ k, u₁ k ⊆ A (j.succAbove k) := fun k =>
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₁) k)).1
    have hu2_sub : ∀ k, u₂ k ⊆ A (j.succAbove k) := fun k =>
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₂) k)).1
    have hu1_card : ∀ k, (u₁ k).card = d₁ (j.succAbove k) := fun k =>
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₁) k)).2
    have hu2_card : ∀ k, (u₂ k).card = d₂ (j.succAbove k) := fun k =>
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hu₂) k)).2
    have hu_eq : u₁ = u₂ := by
      funext k
      have h1 : (Finset.univ.biUnion u₁) ∩ A (j.succAbove k) = u₁ k := by
        ext i; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨k', hik'⟩, hiA⟩
          by_cases hkk : k' = k
          · exact hkk ▸ hik'
          · exact absurd hiA (Finset.disjoint_left.mp
              (hA_disj (j.succAbove k') (j.succAbove k) (fun h => hkk (Fin.succAbove_right_injective h)))
              (hu1_sub k' hik'))
        · intro hik; exact ⟨⟨k, hik⟩, hu1_sub k hik⟩
      have h2 : (Finset.univ.biUnion u₂) ∩ A (j.succAbove k) = u₂ k := by
        ext i; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨k', hik'⟩, hiA⟩
          by_cases hkk : k' = k
          · exact hkk ▸ hik'
          · exact absurd hiA (Finset.disjoint_left.mp
              (hA_disj (j.succAbove k') (j.succAbove k) (fun h => hkk (Fin.succAbove_right_injective h)))
              (hu2_sub k' hik'))
        · intro hik; exact ⟨⟨k, hik⟩, hu2_sub k hik⟩
      rw [← h1, ← h2, hT_eq]
    have hd_eq : d₁ = d₂ := by
      funext l
      by_cases hlj : l = j
      · exact hlj ▸ ht_eq
      · rcases Fin.exists_succAbove_eq hlj with ⟨k, rfl⟩
        rw [← hu1_card k, ← hu2_card k, hu_eq]
    subst hr_eq; subst hd_eq; subst hu_eq; rfl
  rw [← Finset.sum_image (f := fun w : Σ _s : ℕ, Finset (Fin n) × ℕ =>
    ((1 / (m : ℝ)) * C_wt) * (w.1 : ℝ) ^ α *
      (∑ x ∈ (A j).powersetCard w.2.2, (fourierCoeff h (w.2.1 ∪ x)) ^ 2) ^ (qEps ε w.1 / 2)) hinj_dom]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hmaps_cod)
    (fun w _ _ => mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCwt_nn) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))

/-- Step 1–2 fixed-coloring bootstrap inequality for Theorem R4-1 (disjoint packing + simultaneous
Bonami–Beckner + pointwise complement-derivative sum `(1 / m) ∑_j ∑_{i ∉ A_j} ‖D_i h‖_p^p = E_p(h)`). -/
private lemma fixed_coloring_bootstrap_step (hhyp : HypercontractivityHyp)
    {n m R₀ D s₀ : ℕ} (hm : 15 ≤ m) (hR₀ : 2 * (m + 1) ≤ R₀) (hs₀_ge : 3 ≤ s₀)
    {ε δ η F_max Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hF_nn : 0 ≤ F_max) (_hΛ_nn : 0 ≤ Λ)
    (hs₀_le : (s₀ : ℝ) ≤ (1 - (1 + η) / ((m + 1 : ℕ) : ℝ)) * (R₀ : ℝ))
    (hF_bound : ∀ s : ℕ, s₀ ≤ s →
      ((s : ℝ) ^ (ε / (s : ℝ))) *
        (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) * qEps ε s) ≤ F_max)
    (hΛ : ∀ {k : ℕ} (g : Cube k → ℝ), linfNorm g ≤ 1 → degLe D g →
      ∑ s ∈ Finset.Icc 1 D, (s : ℝ) ^ (1 - 2 * ε - δ) * levelSumQε ε s g ≤
        Λ * derivEnergy (2 - 2 * ε) g)
    (h : Cube n → ℝ) (hinf : linfNorm h ≤ 1) (hdeg : degLe D h)
    (φ : Fin n → Fin (m + 1)) :
    let L : ℕ := m + 1
    let α : ℝ := 1 - 2 * ε - δ
    let isBal : ℕ → Finset (Fin n) → Prop := fun r S =>
      ∀ j : Fin L,
        (1 - η) * ((r : ℝ) / (L : ℝ)) ≤ ((S.filter (fun i => φ i = j)).card : ℝ) ∧
        ((S.filter (fun i => φ i = j)).card : ℝ) ≤ (1 + η) * ((r : ℝ) / (L : ℝ))
    ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α *
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter (isBal r),
          |fourierCoeff h S| ^ qEps ε r ≤
      ((((m : ℝ) + η) / (L : ℝ)) ^ (2 * ε + δ) * F_max) * Λ * derivEnergy (2 - 2 * ε) h := by
  intro L α isBal
  set p : ℝ := 2 - 2 * ε
  have hp0 : 0 < p := by dsimp only [p]; linarith
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_sub_η_pos : 0 < (m : ℝ) - η := by
    have : (15 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let A : Fin L → Finset (Fin n) := fun j => Finset.univ.filter (fun i => φ i = j)
  let Ac : Fin L → Finset (Fin n) := fun j => Finset.univ \ A j
  let D_bal : ℕ → Finset (Fin L → ℕ) := fun r =>
    (Fintype.piFinset (fun _ : Fin L => Finset.Icc 1 r)).filter fun d =>
      (∑ j : Fin L, d j = r) ∧
      ∀ j : Fin L, (1 - η) * ((r : ℝ) / (L : ℝ)) ≤ (d j : ℝ) ∧
        (d j : ℝ) ≤ (1 + η) * ((r : ℝ) / (L : ℝ))
  have houter_le :
      ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α *
          ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter (isBal r),
            |fourierCoeff h S| ^ qEps ε r ≤
      ∑ j : Fin L, ∑ r ∈ Finset.Icc R₀ D, ∑ d ∈ D_bal r,
        (r : ℝ) ^ α * (((r - d j : ℕ) : ℝ) / ((m : ℝ) * (r : ℝ))) *
          ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => (A (j.succAbove k)).powersetCard (d (j.succAbove k))),
            (∑ x ∈ (A j).powersetCard (d j),
              (fourierCoeff h ((Finset.univ.biUnion u_rest) ∪ x)) ^ 2) ^ (qEps ε (r - d j) / 2) := by
    calc _ ≤ ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α *
            ∑ j : Fin L, ∑ d ∈ D_bal r,
              (((r - d j : ℕ) : ℝ) / ((m : ℝ) * (r : ℝ))) *
                ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => (A (j.succAbove k)).powersetCard (d (j.succAbove k))),
                  (∑ x ∈ (A j).powersetCard (d j),
                    (fourierCoeff h ((Finset.univ.biUnion u_rest) ∪ x)) ^ 2) ^ (qEps ε (r - d j) / 2) :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
            (fixed_coloring_step1 hm1 (le_trans hR₀ (Finset.mem_Icc.mp hr).1) hε0 hε1 hη0 hη1 h hinf φ)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => by ring
  set C_wt : ℝ := (((m : ℝ) + η) / (L : ℝ)) ^ (2 * ε + δ)
  have hCwt_nn : 0 ≤ C_wt := Real.rpow_nonneg (by positivity) _
  have hper_j : ∀ j : Fin L,
      ∑ r ∈ Finset.Icc R₀ D, ∑ d ∈ D_bal r,
        (r : ℝ) ^ α * (((r - d j : ℕ) : ℝ) / ((m : ℝ) * (r : ℝ))) *
          ∑ u_rest ∈ Fintype.piFinset (fun k : Fin m => (A (j.succAbove k)).powersetCard (d (j.succAbove k))),
            (∑ x ∈ (A j).powersetCard (d j),
              (fourierCoeff h ((Finset.univ.biUnion u_rest) ∪ x)) ^ 2) ^ (qEps ε (r - d j) / 2) ≤
      ((1 / (m : ℝ)) * C_wt * F_max) * Λ * ∑ i ∈ Ac j, (lpNorm p (discreteDeriv i h)) ^ p := by
    intro j
    let W_win : ℕ → Finset ℕ := fun s =>
      (Finset.range (D + 1)).filter fun t => 1 ≤ t ∧ (t : ℝ) ≤ ((1 + η) / ((m : ℝ) - η)) * (s : ℝ)
    have hpack := fixed_coloring_disjoint_pack (D := D) hm hR₀ hs₀_ge hε0 hδ0 hη0 hη1 hs₀_le h φ j
    -- Step 2b: Apply `simultaneous_bonami_beckner_window` for every `s ∈ Icc s₀ D` and `T ∈ (Ac j).powersetCard s`!
    have hbb_j :
        ∑ s ∈ Finset.Icc s₀ D, (s : ℝ) ^ α *
          ∑ T ∈ (Ac j).powersetCard s,
            ∑ t ∈ W_win s,
              (∑ x ∈ (A j).powersetCard t, (fourierCoeff h (T ∪ x)) ^ 2) ^ (qEps ε s / 2) ≤
        F_max * expectation (fun y : Cube (Finset.univ \ Ac j).card =>
          ∑ s ∈ Finset.Icc 1 D, (s : ℝ) ^ α *
            levelSumQε ε s (fun x : Cube (Ac j).card => h (mergeBipart (Ac j) x y))) := by
      have hAc_compl : Finset.univ \ Ac j = A j := by ext i; simp [Ac]
      have hper_s : ∀ s ∈ Finset.Icc s₀ D,
          ∑ T ∈ (Ac j).powersetCard s,
            ∑ t ∈ W_win s,
              (∑ x ∈ (A j).powersetCard t, (fourierCoeff h (T ∪ x)) ^ 2) ^ (qEps ε s / 2) ≤
          F_max * expectation (fun y : Cube (Finset.univ \ Ac j).card =>
            levelSumQε ε s (fun x : Cube (Ac j).card => h (mergeBipart (Ac j) x y))) := by
        intro s hs
        rcases Finset.mem_Icc.mp hs with ⟨hs_s0, _⟩
        have hs1 : 1 ≤ s := by omega
        have hW_card : (W_win s).card ≤ s := by
          have hsub : W_win s ⊆ Finset.Icc 1 s := by
            intro t ht
            rcases Finset.mem_filter.mp ht with ⟨_, ht1, htub⟩
            have hfrac_le1 : (1 + η) / ((m : ℝ) - η) ≤ 1 := by
              rw [div_le_one hm_sub_η_pos]
              have : (15 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              linarith
            have htR : (t : ℝ) ≤ (s : ℝ) := htub.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) s])
            exact Finset.mem_Icc.mpr ⟨ht1, by exact_mod_cast htR⟩
          calc (W_win s).card ≤ (Finset.Icc 1 s).card := Finset.card_le_card hsub
            _ = s := by simp
        rw [sum_powersetCard_liftSubset (Ac j) s,
            ← sum_section_lpNorm_eq_expectation_levelSumQε (Ac j) h hε1 hs1, Finset.mul_sum]
        refine Finset.sum_le_sum fun V _ => ?_
        set G : Cube (Finset.univ \ Ac j).card → ℝ :=
          fun y => fourierCoeff (fun x : Cube (Ac j).card => h (mergeBipart (Ac j) x y)) V
        have hrew : ∀ t ∈ W_win s,
            (∑ x ∈ (A j).powersetCard t, (fourierCoeff h (liftSubset (Ac j) V ∪ x)) ^ 2) ^ (qEps ε s / 2) =
            ((l2Norm (homogPart t G)) ^ 2) ^ (qEps ε s / 2) := by
          intro t _; congr 1
          rw [section_l2_homog_sq (Ac j) h V t, hAc_compl]
        rw [Finset.sum_congr rfl hrew]
        have hsim := simultaneous_bonami_beckner_window hhyp G hε0 hε1 hs1 (W_win s)
          (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) (fun t ht => (Finset.mem_filter.mp ht).2.2)
        have hW_rpow : ((W_win s).card : ℝ) ^ (ε / (s : ℝ)) ≤ (s : ℝ) ^ (ε / (s : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hW_card) (by positivity)
        have hF_s := hF_bound s hs_s0
        have hcoeff_le :
            ((W_win s).card : ℝ) ^ (ε / (s : ℝ)) *
              (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) * qEps ε s) ≤ F_max :=
          (mul_le_mul_of_nonneg_right hW_rpow
            (Real.rpow_nonneg (by have hq := qEps_gt_one hε1 hs1; unfold qEps at hq; linarith) _)).trans hF_s
        exact hsim.trans (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg (lpNorm_nonneg _ _) _))
      calc ∑ s ∈ Finset.Icc s₀ D, (s : ℝ) ^ α *
              ∑ T ∈ (Ac j).powersetCard s,
                ∑ t ∈ W_win s,
                  (∑ x ∈ (A j).powersetCard t, (fourierCoeff h (T ∪ x)) ^ 2) ^ (qEps ε s / 2)
          ≤ ∑ s ∈ Finset.Icc s₀ D, (s : ℝ) ^ α *
              (F_max * expectation (fun y : Cube (Finset.univ \ Ac j).card =>
                levelSumQε ε s (fun x : Cube (Ac j).card => h (mergeBipart (Ac j) x y)))) :=
            Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hper_s s hs) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = F_max * ∑ s ∈ Finset.Icc s₀ D,
              expectation (fun y : Cube (Finset.univ \ Ac j).card =>
                (s : ℝ) ^ α * levelSumQε ε s (fun x : Cube (Ac j).card => h (mergeBipart (Ac j) x y))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [expectation_smul]; ring
        _ ≤ F_max * ∑ s ∈ Finset.Icc 1 D,
              expectation (fun y : Cube (Finset.univ \ Ac j).card =>
                (s : ℝ) ^ α * levelSumQε ε s (fun x : Cube (Ac j).card => h (mergeBipart (Ac j) x y))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; omega, (Finset.mem_Icc.mp hs).2⟩)
              (fun s _ _ => expectation_nonneg fun y =>
                mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (levelSumQε_nonneg _ _ _))) hF_nn
        _ = _ := by rw [expectation_sum]
    -- Step 2c: Apply `hΛ` to each section `h_y` and `expectation_derivEnergy_section`!
    have hexp_Λ :
        expectation (fun y : Cube (Finset.univ \ Ac j).card =>
          ∑ s ∈ Finset.Icc 1 D, (s : ℝ) ^ α *
            levelSumQε ε s (fun x : Cube (Ac j).card => h (mergeBipart (Ac j) x y))) ≤
        Λ * ∑ i ∈ Ac j, (lpNorm p (discreteDeriv i h)) ^ p := by
      rw [← expectation_derivEnergy_section hp0 (Ac j) h, ← expectation_smul]
      refine expectation_mono fun y =>
        hΛ (fun x : Cube (Ac j).card => h (mergeBipart (Ac j) x y))
          ((linfNorm_section_le (Ac j) h y).trans hinf)
          (degLe_section (Ac j) hdeg y)
    calc _ ≤ ((1 / (m : ℝ)) * C_wt) * (F_max * (Λ * ∑ i ∈ Ac j, (lpNorm p (discreteDeriv i h)) ^ p)) :=
          hpack.trans (mul_le_mul_of_nonneg_left
            (hbb_j.trans (mul_le_mul_of_nonneg_left hexp_Λ hF_nn))
            (mul_nonneg (by positivity) hCwt_nn))
      _ = _ := by ring
  -- Step 3: Sum `hper_j` over `j : Fin L` and cancel `(1 / m) * m = 1`!
  have hderiv_sum :
      ∑ j : Fin L, ∑ i ∈ Ac j, (lpNorm p (discreteDeriv i h)) ^ p = (m : ℝ) * derivEnergy p h := by
    have hrew : ∀ j : Fin L, ∑ i ∈ Ac j, (lpNorm p (discreteDeriv i h)) ^ p =
        ∑ i : Fin n, if φ i ≠ j then (lpNorm p (discreteDeriv i h)) ^ p else 0 := fun j => by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp [Ac, A]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    unfold derivEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hflt : (Finset.univ : Finset (Fin L)).filter (fun j => φ i ≠ j) = Finset.univ.erase (φ i) := by
      ext j; simp [ne_comm]
    rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    dsimp only [L]; rw [Nat.add_sub_cancel]
  calc ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α *
          ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter (isBal r),
            |fourierCoeff h S| ^ qEps ε r
      ≤ ∑ j : Fin L, ((1 / (m : ℝ)) * C_wt * F_max) * Λ * ∑ i ∈ Ac j, (lpNorm p (discreteDeriv i h)) ^ p :=
        houter_le.trans (Finset.sum_le_sum fun j _ => hper_j j)
    _ = ((1 / (m : ℝ)) * C_wt * F_max) * Λ * ((m : ℝ) * derivEnergy p h) := by
        rw [← Finset.mul_sum, hderiv_sum]
    _ = (C_wt * F_max) * Λ * derivEnergy p h := by
        field_simp [hm_pos.ne']

/-- Uniform-in-`s ≥ s₀` Bonami–Beckner ceiling bound (`F_max`) for Theorem R4-1 Step 3. -/
private lemma bootstrap_F_bound {m s₀ s : ℕ} (hm15 : 15 ≤ m) (hs₀_ge9 : 9 ≤ s₀) (hs : s₀ ≤ s)
    {ε δ' η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hs₀_sq : (16 * ((m + 1 : ℕ) : ℝ) / δ') ^ 2 ≤ (s₀ : ℝ)) :
    ((s : ℝ) ^ (ε / (s : ℝ))) *
      (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) * qEps ε s) ≤
    Real.exp (δ' / (8 * ((m + 1 : ℕ) : ℝ)) + ((1 + η) / ((m : ℝ) - η)) * (2 * ε) + δ' / (8 * ((m + 1 : ℕ) : ℝ))) := by
  set L : ℕ := m + 1
  have hL16 : 16 ≤ L := by dsimp only [L]; omega
  have hm_sub_η_pos : 0 < (m : ℝ) - η := by
    have : (15 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm15
    linarith
  have hs_ge9 : 9 ≤ s := le_trans hs₀_ge9 hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have h16L : 16 * (L : ℝ) / δ' ≤ Real.sqrt (s : ℝ) := by
    have hsq : (16 * (L : ℝ) / δ') ^ 2 ≤ (s : ℝ) := hs₀_sq.trans (Nat.cast_le.mpr hs)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * (L : ℝ) / δ')]
    exact Real.sqrt_le_sqrt hsq
  have hlog_s : ε * Real.log (s : ℝ) / (s : ℝ) ≤ δ' / (8 * (L : ℝ)) := by
    have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
    have hlog_le : Real.log (s : ℝ) ≤ 2 * Real.sqrt (s : ℝ) := by
      have h1 : Real.log (Real.sqrt (s : ℝ)) ≤ Real.sqrt (s : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log (s : ℝ) = 2 * Real.log (Real.sqrt (s : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt hs_pos.le]
        rw [Real.log_pow]; push_cast; ring
      linarith
    have hdiv : ε * Real.log (s : ℝ) / (s : ℝ) ≤ 1 / Real.sqrt (s : ℝ) := by
      have hnum : ε * Real.log (s : ℝ) ≤ Real.sqrt (s : ℝ) := by nlinarith
      rw [div_le_div_iff₀ hs_pos hsqrt_pos]
      calc ε * Real.log (s : ℝ) * Real.sqrt (s : ℝ)
          ≤ Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) := mul_le_mul_of_nonneg_right hnum hsqrt_pos.le
        _ = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
        _ = 1 * (s : ℝ) := (one_mul _).symm
    have hrec : 1 / Real.sqrt (s : ℝ) ≤ δ' / (16 * (L : ℝ)) := by
      rw [div_le_div_iff₀ hsqrt_pos (by positivity)]
      have h1 := (div_le_iff₀ hδ0).mp h16L
      linarith
    have hhalf : δ' / (16 * (L : ℝ)) ≤ δ' / (8 * (L : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact hdiv.trans (hrec.trans hhalf)
  set u : ℝ := 2 * ε / (s : ℝ)
  have hu0 : 0 < u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 / 3 := by
    dsimp only [u]; rw [div_le_iff₀ hs_pos]
    have : (9 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge9
    linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  have hlog_bb :
      (-(1 / 2 : ℝ) * (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) * qEps ε s) * Real.log (1 - u) ≤
        ((1 + η) / ((m : ℝ) - η)) * (2 * ε) + δ' / (8 * (L : ℝ)) := by
    have hrew : (-(1 / 2 : ℝ) * (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) * qEps ε s) * Real.log (1 - u) =
        ((1 + η) / ((m : ℝ) - η)) * (s : ℝ) * ((1 - u / 2) * (-Real.log (1 - u))) := by
      dsimp only [qEps, u]; ring
    rw [hrew]
    have hlc := log_contraction_elementary hu0 hu1
    have hstep : ((1 + η) / ((m : ℝ) - η)) * (s : ℝ) * ((1 - u / 2) * (-Real.log (1 - u))) ≤
        ((1 + η) / ((m : ℝ) - η)) * (2 * ε) + ((1 + η) / ((m : ℝ) - η)) * ((s : ℝ) * u ^ 3) := by
      have h1 := mul_le_mul_of_nonneg_left hlc (by positivity : 0 ≤ ((1 + η) / ((m : ℝ) - η)) * (s : ℝ))
      refine h1.trans_eq ?_
      have hsu : (s : ℝ) * u = 2 * ε := by dsimp only [u]; field_simp [hs_pos.ne']
      calc ((1 + η) / ((m : ℝ) - η)) * (s : ℝ) * (u + u ^ 3)
          = ((1 + η) / ((m : ℝ) - η)) * ((s : ℝ) * u) + ((1 + η) / ((m : ℝ) - η)) * ((s : ℝ) * u ^ 3) := by ring
        _ = _ := by rw [hsu]
    have herr : ((1 + η) / ((m : ℝ) - η)) * ((s : ℝ) * u ^ 3) ≤ δ' / (8 * (L : ℝ)) := by
      have hfac1 : (1 + η) / ((m : ℝ) - η) ≤ 1 := by
        rw [div_le_one hm_sub_η_pos]
        have : (15 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm15
        linarith
      have hsu3 : (s : ℝ) * u ^ 3 ≤ 1 / (s : ℝ) ^ 2 := by
        dsimp only [u]
        have h2e : (2 * ε) ^ 3 ≤ 1 := by
          have hlt : 2 * ε ≤ 1 := by linarith
          calc (2 * ε) ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hlt 3
            _ = 1 := one_pow 3
        have hrew2 : (s : ℝ) * (2 * ε / (s : ℝ)) ^ 3 = (2 * ε) ^ 3 / (s : ℝ) ^ 2 := by
          field_simp [hs_pos.ne']
        rw [hrew2]
        exact div_le_div_of_nonneg_right h2e (sq_nonneg _)
      have hs_inv2 : 1 / (s : ℝ) ^ 2 ≤ δ' / (8 * (L : ℝ)) := by
        have hs_ge1 : (16 * (L : ℝ) / δ') ^ 2 ≤ (s : ℝ) := hs₀_sq.trans (Nat.cast_le.mpr hs)
        have hbig : 8 * (L : ℝ) / δ' ≤ (s : ℝ) ^ 2 := by
          have h1 : 1 ≤ 16 * (L : ℝ) / δ' := by
            rw [one_le_div hδ0]
            have : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL16
            linarith
          have h2 : 16 * (L : ℝ) / δ' ≤ (16 * (L : ℝ) / δ') ^ 2 := by nlinarith
          have h3 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by
            have : (9 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge9
            nlinarith
          have h8 : 8 * (L : ℝ) / δ' ≤ 16 * (L : ℝ) / δ' :=
            div_le_div_of_nonneg_right (by linarith : 8 * (L : ℝ) ≤ 16 * (L : ℝ)) hδ0.le
          linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (by positivity)]
        have := (div_le_iff₀ hδ0).mp hbig
        linarith
      calc ((1 + η) / ((m : ℝ) - η)) * ((s : ℝ) * u ^ 3)
          ≤ 1 * (1 / (s : ℝ) ^ 2) := mul_le_mul hfac1 hsu3 (by positivity) zero_le_one
        _ = 1 / (s : ℝ) ^ 2 := one_mul _
        _ ≤ δ' / (8 * (L : ℝ)) := hs_inv2
    linarith
  rw [Real.rpow_def_of_pos hs_pos, Real.rpow_def_of_pos h1mu_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul1 : Real.log (s : ℝ) * (ε / (s : ℝ)) = ε * Real.log (s : ℝ) / (s : ℝ) := by ring
  have hmul2 : Real.log (1 - u) * (-(1 / 2 : ℝ) * (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) * qEps ε s) =
      (-(1 / 2 : ℝ) * (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) * qEps ε s) * Real.log (1 - u) := by ring
  rw [hmul1, hmul2]; linarith

/-- Explicit contraction verification `κ = (C_wt * F_max) / p_land < 1` for Theorem R4-1 Step 3. -/
private lemma bootstrap_kappa_lt_one {m : ℕ}
    {ε δ' p_land : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (hm_gt : 12 / δ' < (m : ℝ) - δ' / 16)
    (hpland_ge : Real.exp (-(δ' / (8 * ((m + 1 : ℕ) : ℝ)))) ≤ p_land) :
    ((((m : ℝ) + δ' / 16) / ((m + 1 : ℕ) : ℝ)) ^ (2 * ε + δ') *
      Real.exp (δ' / (8 * ((m + 1 : ℕ) : ℝ)) + ((1 + δ' / 16) / ((m : ℝ) - δ' / 16)) * (2 * ε) +
        δ' / (8 * ((m + 1 : ℕ) : ℝ)))) / p_land < 1 := by
  set Lr : ℝ := ((m + 1 : ℕ) : ℝ)
  set η : ℝ := δ' / 16
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 / 16 := by dsimp only [η]; linarith
  have hL_eq : Lr = (m : ℝ) + 1 := by dsimp only [Lr]; push_cast; ring
  have hL_pos : 0 < Lr := by rw [hL_eq]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm_sub_η_pos : 0 < (m : ℝ) - η := lt_trans (div_pos (by norm_num) hδ0) hm_gt
  have hpland_pos : 0 < p_land := lt_of_lt_of_le (Real.exp_pos _) hpland_ge
  have hCwt_le : (((m : ℝ) + η) / Lr) ^ (2 * ε + δ') ≤ Real.exp (-((1 - η) * (2 * ε + δ') / Lr)) := by
    have hbase_le : ((m : ℝ) + η) / Lr ≤ Real.exp (-((1 - η) / Lr)) := by
      have hrew : ((m : ℝ) + η) / Lr = -((1 - η) / Lr) + 1 := by
        calc ((m : ℝ) + η) / Lr = (Lr - (1 - η)) / Lr := by rw [hL_eq]; ring
          _ = Lr / Lr - (1 - η) / Lr := sub_div _ _ _
          _ = -((1 - η) / Lr) + 1 := by rw [div_self hL_pos.ne']; ring
      rw [hrew]; exact Real.add_one_le_exp _
    have hbase_nn : 0 ≤ ((m : ℝ) + η) / Lr :=
      div_nonneg (add_nonneg (Nat.cast_nonneg m) hη0.le) hL_pos.le
    have hexp_nn : 0 ≤ 2 * ε + δ' := add_nonneg (mul_nonneg two_pos.le hε0.le) hδ0.le
    calc (((m : ℝ) + η) / Lr) ^ (2 * ε + δ')
        ≤ (Real.exp (-((1 - η) / Lr))) ^ (2 * ε + δ') := Real.rpow_le_rpow hbase_nn hbase_le hexp_nn
      _ = Real.exp (-((1 - η) / Lr) * (2 * ε + δ')) := (Real.exp_mul _ _).symm
      _ = Real.exp (-((1 - η) * (2 * ε + δ') / Lr)) := by congr 1; ring
  have hgap : (5 : ℝ) * δ' / (8 * Lr) <
      (1 - η) * (2 * ε + δ') / Lr - ((1 + η) / ((m : ℝ) - η)) * (2 * ε) := by
    have hrew : (1 - η) * (2 * ε + δ') / Lr - ((1 + η) / ((m : ℝ) - η)) * (2 * ε) =
        (δ' * (1 - η) - 4 * ε * η - 2 * ε * (1 + η) ^ 2 / ((m : ℝ) - η)) / Lr := by
      field_simp [hL_pos.ne', hm_sub_η_pos.ne']
      rw [hL_eq]; ring
    rw [hrew]
    have hnum : (5 : ℝ) / 8 * δ' < δ' * (1 - η) - 4 * ε * η - 2 * ε * (1 + η) ^ 2 / ((m : ℝ) - η) := by
      have h4e : 4 * ε * η < 2 * η := by nlinarith only [hε1, hη0]
      have hsq : (1 + η) ^ 2 < 3 / 2 := by nlinarith only [hη0, hη1]
      have h2e : 2 * ε * (1 + η) ^ 2 < 3 / 2 := by nlinarith only [hε0, hε1, hsq]
      have hdiv : 2 * ε * (1 + η) ^ 2 / ((m : ℝ) - η) < δ' / 8 := by
        rw [div_lt_iff₀ hm_sub_η_pos]
        have h1 : 12 < ((m : ℝ) - η) * δ' := (div_lt_iff₀ hδ0).mp hm_gt
        nlinarith only [h2e, h1]
      have hη_eq : η = δ' / 16 := rfl
      nlinarith only [h4e, hdiv, hη_eq, hδ0, hδ1]
    rw [show (5 : ℝ) * δ' / (8 * Lr) = ((5 : ℝ) / 8 * δ') / Lr by ring]
    exact div_lt_div_of_pos_right hnum hL_pos
  have hκ_le :
      ((((m : ℝ) + η) / Lr) ^ (2 * ε + δ') *
        Real.exp (δ' / (8 * Lr) + ((1 + η) / ((m : ℝ) - η)) * (2 * ε) + δ' / (8 * Lr))) / p_land ≤
      Real.exp (-(δ' / (4 * Lr))) := by
    rw [div_le_iff₀ hpland_pos]
    calc (((m : ℝ) + η) / Lr) ^ (2 * ε + δ') *
            Real.exp (δ' / (8 * Lr) + ((1 + η) / ((m : ℝ) - η)) * (2 * ε) + δ' / (8 * Lr))
        ≤ Real.exp (-((1 - η) * (2 * ε + δ') / Lr)) *
            Real.exp (δ' / (8 * Lr) + ((1 + η) / ((m : ℝ) - η)) * (2 * ε) + δ' / (8 * Lr)) :=
          mul_le_mul_of_nonneg_right hCwt_le (Real.exp_pos _).le
      _ = Real.exp (-((1 - η) * (2 * ε + δ') / Lr) +
            (δ' / (8 * Lr) + ((1 + η) / ((m : ℝ) - η)) * (2 * ε) + δ' / (8 * Lr))) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(δ' / (4 * Lr)) + -(δ' / (8 * Lr))) := by
          refine Real.exp_le_exp.mpr ?_
          have h58 : (5 : ℝ) * δ' / (8 * Lr) = δ' / (4 * Lr) + δ' / (8 * Lr) + δ' / (8 * Lr) + δ' / (8 * Lr) := by ring
          linarith only [hgap, h58]
      _ = Real.exp (-(δ' / (4 * Lr))) * Real.exp (-(δ' / (8 * Lr))) := Real.exp_add _ _
      _ ≤ Real.exp (-(δ' / (4 * Lr))) * p_land := mul_le_mul_of_nonneg_left hpland_ge (Real.exp_pos _).le
  exact lt_of_le_of_lt hκ_le (Real.exp_lt_one_iff.mpr (by
    have hpos : 0 < δ' / (4 * Lr) := div_pos hδ0 (mul_pos (by norm_num) hL_pos)
    linarith only [hpos]))

/-- Explicit contraction parameters for Theorem R4-1 (`Step 3`): for every `ε ∈ (0, 1/2)` and
`δ' ∈ (0, 1]`, constructs universal `m ≥ 15`, `s₀ ≥ 3`, `R₀ ≥ 2(m+1)`, `η ∈ (0, 1/16]`, `F_max ≥ 0`,
`p_land > 0` with contraction factor `κ = (((m+η)/(m+1))^{2ε+δ'} * F_max) / p_land < 1`. -/
private lemma bootstrap_contraction_params {ε δ' : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    ∃ (m s₀ R₀ : ℕ) (η F_max p_land : ℝ),
      15 ≤ m ∧ 2 * (m + 1) ≤ R₀ ∧ 3 ≤ s₀ ∧
      0 < η ∧ η ≤ 1 / 16 ∧ 0 ≤ F_max ∧ 0 < p_land ∧
      (s₀ : ℝ) ≤ (1 - (1 + η) / ((m + 1 : ℕ) : ℝ)) * (R₀ : ℝ) ∧
      p_land = 1 - 2 * ((m + 1 : ℕ) : ℝ) * Real.exp (-(η ^ 2 * (R₀ : ℝ) / (5 * ((m + 1 : ℕ) : ℝ)))) ∧
      (∀ s : ℕ, s₀ ≤ s →
        ((s : ℝ) ^ (ε / (s : ℝ))) *
          (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) * qEps ε s) ≤ F_max) ∧
      ((((m : ℝ) + η) / ((m + 1 : ℕ) : ℝ)) ^ (2 * ε + δ') * F_max) / p_land < 1 := by
  set η : ℝ := δ' / 16
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 / 16 := by dsimp only [η]; linarith
  set m : ℕ := Nat.ceil (12 / δ') + 3
  have hm15 : 15 ≤ m := by
    have h12R : (12 : ℝ) ≤ (Nat.ceil (12 / δ') : ℝ) :=
      le_trans (by rw [le_div_iff₀ hδ0]; linarith) (Nat.le_ceil (12 / δ'))
    have h12 : 12 ≤ Nat.ceil (12 / δ') := by exact_mod_cast h12R
    dsimp only [m]; omega
  set L : ℕ := m + 1
  have hL16 : 16 ≤ L := by dsimp only [L]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hm_sub_η_gt : 12 / δ' < (m : ℝ) - η := by
    have hceil : 12 / δ' ≤ (Nat.ceil (12 / δ') : ℝ) := Nat.le_ceil _
    have hm_cast : (m : ℝ) = (Nat.ceil (12 / δ') : ℝ) + 3 := by dsimp only [m]; push_cast; ring
    linarith
  set s₀ : ℕ := max 9 (Nat.ceil ((16 * (L : ℝ) / δ') ^ 2))
  have hs₀_ge3 : 3 ≤ s₀ := by dsimp only [s₀]; omega
  have hs₀_ge9 : 9 ≤ s₀ := le_max_left _ _
  have hs₀_sq : (16 * (L : ℝ) / δ') ^ 2 ≤ (s₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 9 _))
  set R_chern : ℕ := Nat.ceil (5 * (L : ℝ) / η ^ 2 * max (4 * (L : ℝ)) (32 * (L : ℝ) ^ 2 / δ'))
  set R₀ : ℕ := max (2 * L) (max (2 * s₀) R_chern)
  have hR₀_2L : 2 * L ≤ R₀ := le_max_left _ _
  have hR₀_2s0 : 2 * s₀ ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₀_ch : R_chern ≤ R₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs₀_le : (s₀ : ℝ) ≤ (1 - (1 + η) / (L : ℝ)) * (R₀ : ℝ) := by
    have hL16R : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL16
    have hfac : (1 / 2 : ℝ) ≤ 1 - (1 + η) / (L : ℝ) := by
      have h1 : (1 + η) / (L : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hL_pos]; linarith
      linarith
    have h2s0R : (2 : ℝ) * (s₀ : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_2s0
    nlinarith [Nat.cast_nonneg (α := ℝ) s₀]
  set F_max : ℝ := Real.exp (δ' / (8 * (L : ℝ)) + ((1 + η) / ((m : ℝ) - η)) * (2 * ε) + δ' / (8 * (L : ℝ)))
  have hF_nn : 0 ≤ F_max := (Real.exp_pos _).le
  have hF_bound : ∀ s : ℕ, s₀ ≤ s →
      ((s : ℝ) ^ (ε / (s : ℝ))) *
        (1 - 2 * ε / (s : ℝ)) ^ (-(1 / 2 : ℝ) * (((1 + η) / ((m : ℝ) - η)) * (s : ℝ)) * qEps ε s) ≤ F_max :=
    fun _ hs => bootstrap_F_bound hm15 hs₀_ge9 hs hε0 hε1 hδ0 hδ1 hη0 hη1 hs₀_sq
  set p_land : ℝ := 1 - 2 * (L : ℝ) * Real.exp (-(η ^ 2 * (R₀ : ℝ) / (5 * (L : ℝ))))
  have hbad_small : 2 * (L : ℝ) * Real.exp (-(η ^ 2 * (R₀ : ℝ) / (5 * (L : ℝ)))) ≤
      min (1 / 2 : ℝ) (δ' / (16 * (L : ℝ))) := by
    set Y : ℝ := η ^ 2 * (R₀ : ℝ) / (5 * (L : ℝ))
    have hY_ge : max (4 * (L : ℝ)) (32 * (L : ℝ) ^ 2 / δ') ≤ Y := by
      have h1 : 5 * (L : ℝ) / η ^ 2 * max (4 * (L : ℝ)) (32 * (L : ℝ) ^ 2 / δ') ≤ (R₀ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hR₀_ch)
      dsimp only [Y]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (L : ℝ))]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η ^ 2)
      have hrew : η ^ 2 * (5 * (L : ℝ) / η ^ 2 * max (4 * (L : ℝ)) (32 * (L : ℝ) ^ 2 / δ')) =
          max (4 * (L : ℝ)) (32 * (L : ℝ) ^ 2 / δ') * (5 * (L : ℝ)) := by
        field_simp [(pow_pos hη0 2).ne']
      linarith
    have hY_pos : 0 < Y := lt_of_lt_of_le (lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * (L : ℝ)) (le_max_left _ _)) hY_ge
    have hexp_inv : Real.exp (-Y) ≤ Y⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hY_pos (by linarith [Real.add_one_le_exp Y])
    refine le_min ?_ ?_
    · have hY4 : 4 * (L : ℝ) ≤ Y := (le_max_left _ _).trans hY_ge
      calc 2 * (L : ℝ) * Real.exp (-Y)
          ≤ 2 * (L : ℝ) * Y⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ ≤ 2 * (L : ℝ) * (4 * (L : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hY4) (by positivity)
        _ = 1 / 2 := by field_simp [hL_pos.ne']; ring
    · have hY32 : 32 * (L : ℝ) ^ 2 / δ' ≤ Y := (le_max_right _ _).trans hY_ge
      calc 2 * (L : ℝ) * Real.exp (-Y)
          ≤ 2 * (L : ℝ) * Y⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ ≤ 2 * (L : ℝ) * (32 * (L : ℝ) ^ 2 / δ')⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hY32) (by positivity)
        _ = δ' / (16 * (L : ℝ)) := by field_simp [hL_pos.ne', hδ0.ne']; ring
  have hpland_ge : Real.exp (-(δ' / (8 * (L : ℝ)))) ≤ p_land := by
    set x_bad : ℝ := 2 * (L : ℝ) * Real.exp (-(η ^ 2 * (R₀ : ℝ) / (5 * (L : ℝ))))
    have h1 := one_sub_ge_exp_neg_two_mul (by positivity : 0 ≤ x_bad) (hbad_small.trans (min_le_left _ _))
    have h2 : -(δ' / (8 * (L : ℝ))) ≤ -(2 * x_bad) := by
      have := hbad_small.trans (min_le_right _ _)
      linarith [show 2 * (δ' / (16 * (L : ℝ))) = δ' / (8 * (L : ℝ)) by ring]
    exact (Real.exp_le_exp.mpr h2).trans h1
  have hpland_pos : 0 < p_land := lt_of_lt_of_le (Real.exp_pos _) hpland_ge
  have hκ_lt1 := bootstrap_kappa_lt_one hε0 hε1 hδ0 hδ1 hm_sub_η_gt hpland_ge
  exact ⟨m, s₀, R₀, η, F_max, p_land, hm15, hR₀_2L, hs₀_ge3, hη0, hη1, hF_nn, hpland_pos,
    hs₀_le, rfl, hF_bound, hκ_lt1⟩

/-- **Theorem R4-1 (Zero-BH Interior-ε Blei–Parseval Bootstrap):**
Using **ONLY Bonami–Beckner hypercontractivity (`HypercontractivityHyp`, ZERO Bohnenblust–Hille!)**,
for every `ε ∈ (0, 1/2)` and every `δ > 0`, there exists a dimension-free, degree-free constant
`C > 0` such that for **all** `n : ℕ` and **all** real functions `h : Cube n → [-1, 1]`:
```
∑_{S ≠ ∅} |S|^{1 - 2ε - δ} |ĥ(S)|^{2 - 2ε / |S|} ≤ C · E_{2 - 2ε}(h).
``` -/
theorem zero_bh_blei_parseval_bootstrap (hhyp : HypercontractivityHyp)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} (h : Cube n → ℝ), linfNorm h ≤ 1 →
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (S.card : ℝ) ^ (1 - 2 * ε - δ) * |fourierCoeff h S| ^ qEps ε S.card ≤
            C * derivEnergy (2 - 2 * ε) h := by
  -- Reduce to `δ' := min δ 1 ∈ (0, 1]`!
  suffices hred : ∀ {δ' : ℝ}, 0 < δ' → δ' ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {n : ℕ} (h : Cube n → ℝ), linfNorm h ≤ 1 →
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (S.card : ℝ) ^ (1 - 2 * ε - δ') * |fourierCoeff h S| ^ qEps ε S.card ≤
              C * derivEnergy (2 - 2 * ε) h by
    rcases hred (lt_min hδ0 zero_lt_one) (min_le_right δ 1) with ⟨C, hC_pos, hC⟩
    refine ⟨C, hC_pos, fun h hinf => ?_⟩
    refine le_trans (Finset.sum_le_sum fun S hS => ?_) (hC h hinf)
    have hSne : S ≠ ∅ := Finset.ne_of_mem_erase hS
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by linarith [min_le_left δ 1])
  intro δ' hδ0 hδ1
  set p : ℝ := 2 - 2 * ε
  set α : ℝ := 1 - 2 * ε - δ'
  rcases bootstrap_contraction_params hε0 hε1 hδ0 hδ1 with
    ⟨m, s₀, R₀, η, F_max, p_land, hm15, hR₀_2L, hs₀_ge3, hη0, hη1, hF_nn, hpland_pos,
      hs₀_le, hpland_eq, hF_bound, hκ_lt1⟩
  set L : ℕ := m + 1
  set C_wt : ℝ := (((m : ℝ) + η) / (L : ℝ)) ^ (2 * ε + δ')
  set κ : ℝ := (C_wt * F_max) / p_land
  have hκ_nn : 0 ≤ κ := div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hF_nn) hpland_pos.le
  -- Low-degree constant `M₀` and dimension/degree-free supremum bootstrap `Λ_D ≤ M₀ / (1 - κ)`!
  set M₀ : ℝ := 1 + ∑ r ∈ Finset.Icc 1 (R₀ - 1), (r : ℝ) ^ α * zeroBHBaseConst ε r
  have hM₀_pos : 0 < M₀ := by
    have hnn : 0 ≤ ∑ r ∈ Finset.Icc 1 (R₀ - 1), (r : ℝ) ^ α * zeroBHBaseConst ε r :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (zeroBHBaseConst_pos hε1 r).le
    dsimp only [M₀]; linarith
  set C_final : ℝ := M₀ / (1 - κ)
  have hC_pos : 0 < C_final := div_pos hM₀_pos (by linarith)
  -- Prove the degree-`D` bound `∑_{r=1}^D r^α B_r(h)^{q_r} ≤ C_final * E_p(h)` for EVERY `D ≥ 1`!
  have hdeg_bound : ∀ D : ℕ, 1 ≤ D →
      ∀ {n : ℕ} (h : Cube n → ℝ), linfNorm h ≤ 1 → degLe D h →
        ∑ r ∈ Finset.Icc 1 D, (r : ℝ) ^ α * levelSumQε ε r h ≤ C_final * derivEnergy p h := by
    intro D hD1
    -- Define the bounded-above set `S_D` of all realized ratios!
    let S_D : Set ℝ :=
      { x : ℝ | x = 0 ∨ ∃ (k : ℕ) (g : Cube k → ℝ), linfNorm g ≤ 1 ∧ degLe D g ∧
        0 < derivEnergy p g ∧
        x = (∑ r ∈ Finset.Icc 1 D, (r : ℝ) ^ α * levelSumQε ε r g) / derivEnergy p g }
    have hSD_ne : S_D.Nonempty := ⟨0, Or.inl rfl⟩
    have hSD_bdd : BddAbove S_D := by
      refine ⟨∑ r ∈ Finset.Icc 1 D, (r : ℝ) ^ α * zeroBHBaseConst ε r, ?_⟩
      rintro x (rfl | ⟨k, g, hginf, _, hgE, rfl⟩)
      · exact Finset.sum_nonneg fun r _ =>
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (zeroBHBaseConst_pos hε1 r).le
      · rw [div_le_iff₀ hgE, Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        calc (r : ℝ) ^ α * levelSumQε ε r g
            ≤ (r : ℝ) ^ α * (zeroBHBaseConst ε r * derivEnergy p g) :=
              mul_le_mul_of_nonneg_left (zero_bh_base_recursion hhyp hε0 hε1 r hr1 g hginf)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = (r : ℝ) ^ α * zeroBHBaseConst ε r * derivEnergy p g := by ring
    set Λ : ℝ := sSup S_D
    have hΛ_nn : 0 ≤ Λ := le_csSup hSD_bdd (Or.inl rfl)
    have hΛ_prop : ∀ {k : ℕ} (g : Cube k → ℝ), linfNorm g ≤ 1 → degLe D g →
        ∑ r ∈ Finset.Icc 1 D, (r : ℝ) ^ α * levelSumQε ε r g ≤ Λ * derivEnergy p g := by
      intro k g hginf hgdeg
      rcases eq_or_lt_of_le (derivEnergy_nonneg (p := p) g) with hE0 | hEpos
      · have hzero : ∀ r ∈ Finset.Icc 1 D, levelSumQε ε r g = 0 := fun r hr => by
          have h1 := zero_bh_base_recursion hhyp hε0 hε1 r (Finset.mem_Icc.mp hr).1 g hginf
          rw [← hE0, mul_zero] at h1
          exact le_antisymm h1 (levelSumQε_nonneg _ _ _)
        rw [Finset.sum_eq_zero fun r hr => by rw [hzero r hr, mul_zero], ← hE0, mul_zero]
      · have hmem : (∑ r ∈ Finset.Icc 1 D, (r : ℝ) ^ α * levelSumQε ε r g) / derivEnergy p g ∈ S_D :=
          Or.inr ⟨k, g, hginf, hgdeg, hEpos, rfl⟩
        exact (div_le_iff₀ hEpos).mp (le_csSup hSD_bdd hmem)
    -- Show every `(k, g)` satisfies `∑_{r=1}^D r^α B_r(g)^{q_r} ≤ (M₀ + κ * Λ) * E_p(g)`!
    have hboot_g : ∀ {k : ℕ} (g : Cube k → ℝ), linfNorm g ≤ 1 → degLe D g →
        ∑ r ∈ Finset.Icc 1 D, (r : ℝ) ^ α * levelSumQε ε r g ≤ (M₀ + κ * Λ) * derivEnergy p g := by
      intro k g hginf hgdeg
      -- Split `Icc 1 D` into `Icc 1 (min D (R₀ - 1))` and `Icc R₀ D`!
      have hsplit :
          ∑ r ∈ Finset.Icc 1 D, (r : ℝ) ^ α * levelSumQε ε r g =
            (∑ r ∈ Finset.Icc 1 (min D (R₀ - 1)), (r : ℝ) ^ α * levelSumQε ε r g) +
            (∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α * levelSumQε ε r g) := by
        have hdisj : Disjoint (Finset.Icc 1 (min D (R₀ - 1))) (Finset.Icc R₀ D) := by
          rw [Finset.disjoint_left]; intro r hr1 hr2
          have := (Finset.mem_Icc.mp hr1).2
          have := (Finset.mem_Icc.mp hr2).1
          omega
        have hunion : Finset.Icc 1 (min D (R₀ - 1)) ∪ Finset.Icc R₀ D = Finset.Icc 1 D := by
          ext r; simp only [Finset.mem_union, Finset.mem_Icc]
          have : 1 ≤ R₀ := by omega
          omega
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsplit]
      -- Low block `≤ M₀ * E_p(g)`!
      have hlow : ∑ r ∈ Finset.Icc 1 (min D (R₀ - 1)), (r : ℝ) ^ α * levelSumQε ε r g ≤
          M₀ * derivEnergy p g := by
        have hsub : Finset.Icc 1 (min D (R₀ - 1)) ⊆ Finset.Icc 1 (R₀ - 1) := by
          intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 (min_le_right _ _)⟩
        calc ∑ r ∈ Finset.Icc 1 (min D (R₀ - 1)), (r : ℝ) ^ α * levelSumQε ε r g
            ≤ ∑ r ∈ Finset.Icc 1 (min D (R₀ - 1)), (r : ℝ) ^ α * (zeroBHBaseConst ε r * derivEnergy p g) :=
              Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
                (zero_bh_base_recursion hhyp hε0 hε1 r (Finset.mem_Icc.mp hr).1 g hginf)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = (∑ r ∈ Finset.Icc 1 (min D (R₀ - 1)), (r : ℝ) ^ α * zeroBHBaseConst ε r) * derivEnergy p g := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
          _ ≤ (∑ r ∈ Finset.Icc 1 (R₀ - 1), (r : ℝ) ^ α * zeroBHBaseConst ε r) * derivEnergy p g :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
                  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (zeroBHBaseConst_pos hε1 r).le)
                (derivEnergy_nonneg g)
          _ ≤ M₀ * derivEnergy p g :=
              mul_le_mul_of_nonneg_right (by dsimp only [M₀]; linarith) (derivEnergy_nonneg g)
      -- High block `≤ κ * Λ * E_p(g)` by averaging `fixed_coloring_bootstrap_step` over all `φ : Fin k → Fin L`!
      have hhigh : ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α * levelSumQε ε r g ≤
          κ * Λ * derivEnergy p g := by
        let isBal : (Fin k → Fin L) → ℕ → Finset (Fin k) → Prop := fun φ r S =>
          ∀ j : Fin L,
            (1 - η) * ((r : ℝ) / (L : ℝ)) ≤ ((S.filter (fun i => φ i = j)).card : ℝ) ∧
            ((S.filter (fun i => φ i = j)).card : ℝ) ≤ (1 + η) * ((r : ℝ) / (L : ℝ))
        have havg_lb :
            (p_land * (L : ℝ) ^ k) * ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α * levelSumQε ε r g ≤
            ∑ φ : Fin k → Fin L, ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α *
              ∑ S ∈ ((Finset.univ : Finset (Fin k)).powersetCard r).filter (isBal φ r),
                |fourierCoeff g S| ^ qEps ε r := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun r hr => ?_
          have hrR₀ : R₀ ≤ r := (Finset.mem_Icc.mp hr).1
          rw [← Finset.mul_sum]
          have hinner_lb :
              (p_land * (L : ℝ) ^ k) * levelSumQε ε r g ≤
              ∑ φ : Fin k → Fin L,
                ∑ S ∈ ((Finset.univ : Finset (Fin k)).powersetCard r).filter (isBal φ r),
                  |fourierCoeff g S| ^ qEps ε r := by
            have hswap :
                ∑ φ : Fin k → Fin L,
                  ∑ S ∈ ((Finset.univ : Finset (Fin k)).powersetCard r).filter (isBal φ r),
                    |fourierCoeff g S| ^ qEps ε r =
                ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
                  (((Finset.univ.filter fun φ : Fin k → Fin L => isBal φ r S).card : ℝ)) *
                    |fourierCoeff g S| ^ qEps ε r := by
              simp_rw [Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hswap]; unfold levelSumQε; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun S hS => ?_
            have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
            have hch := card_balanced_colorings (by omega : 1 ≤ m) hScard hη0 hη1
            have hmono : p_land ≤ 1 - 2 * (L : ℝ) * Real.exp (-(η ^ 2 * (r : ℝ) / (5 * (L : ℝ)))) := by
              rw [hpland_eq]
              have hle : -(η ^ 2 * (r : ℝ) / (5 * (L : ℝ))) ≤ -(η ^ 2 * (R₀ : ℝ) / (5 * (L : ℝ))) := by
                have hrR₀R : (R₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrR₀
                have hdiv : η ^ 2 * (R₀ : ℝ) / (5 * (L : ℝ)) ≤ η ^ 2 * (r : ℝ) / (5 * (L : ℝ)) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrR₀R (sq_nonneg _)) (by positivity)
                linarith
              have hexp := Real.exp_le_exp.mpr hle
              nlinarith
            have hcard_ge : p_land * (L : ℝ) ^ k ≤
                ((Finset.univ.filter fun φ : Fin k → Fin L => isBal φ r S).card : ℝ) :=
              (mul_le_mul_of_nonneg_right hmono (by positivity)).trans hch
            exact mul_le_mul_of_nonneg_right hcard_ge (Real.rpow_nonneg (abs_nonneg _) _)
          calc p_land * (L : ℝ) ^ k * ((r : ℝ) ^ α * levelSumQε ε r g)
              = (r : ℝ) ^ α * ((p_land * (L : ℝ) ^ k) * levelSumQε ε r g) := by ring
            _ ≤ (r : ℝ) ^ α * ∑ φ : Fin k → Fin L,
                  ∑ S ∈ ((Finset.univ : Finset (Fin k)).powersetCard r).filter (isBal φ r),
                    |fourierCoeff g S| ^ qEps ε r :=
                mul_le_mul_of_nonneg_left hinner_lb (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have havg_ub :
            ∑ φ : Fin k → Fin L, ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α *
              ∑ S ∈ ((Finset.univ : Finset (Fin k)).powersetCard r).filter (isBal φ r),
                |fourierCoeff g S| ^ qEps ε r ≤
            (L : ℝ) ^ k * ((C_wt * F_max) * Λ * derivEnergy p g) := by
          calc _ ≤ ∑ _φ : Fin k → Fin L, ((C_wt * F_max) * Λ * derivEnergy p g) :=
                Finset.sum_le_sum fun φ _ =>
                  fixed_coloring_bootstrap_step hhyp hm15 hR₀_2L hs₀_ge3 hε0 hε1 hδ0 hδ1 hη0 hη1
                    hF_nn hΛ_nn hs₀_le hF_bound hΛ_prop g hginf hgdeg φ
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        have hcomb := havg_lb.trans havg_ub
        have hLk_pos : (0 : ℝ) < (L : ℝ) ^ k := by positivity
        have hpl_step : p_land * ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α * levelSumQε ε r g ≤
            (C_wt * F_max) * Λ * derivEnergy p g := by
          have h1 : (L : ℝ) ^ k * (p_land * ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α * levelSumQε ε r g) ≤
              (L : ℝ) ^ k * ((C_wt * F_max) * Λ * derivEnergy p g) := by
            linarith [show (p_land * (L : ℝ) ^ k) * ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α * levelSumQε ε r g =
              (L : ℝ) ^ k * (p_land * ∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α * levelSumQε ε r g) by ring]
          exact le_of_mul_le_mul_left h1 hLk_pos
        dsimp only [κ]
        have hdiv := (le_div_iff₀ hpland_pos).mpr (by linarith :
          (∑ r ∈ Finset.Icc R₀ D, (r : ℝ) ^ α * levelSumQε ε r g) * p_land ≤
            (C_wt * F_max) * Λ * derivEnergy p g)
        linarith [show (C_wt * F_max) * Λ * derivEnergy p g / p_land =
          (C_wt * F_max) / p_land * Λ * derivEnergy p g by ring]
      linarith
    -- Close the bootstrap: `Λ ≤ M₀ + κ * Λ → Λ ≤ M₀ / (1 - κ) = C_final`!
    have hΛ_le : Λ ≤ M₀ + κ * Λ := by
      refine csSup_le hSD_ne ?_
      rintro x (rfl | ⟨k, g, hginf, hgdeg, hgE, rfl⟩)
      · exact add_nonneg hM₀_pos.le (mul_nonneg hκ_nn hΛ_nn)
      · exact (div_le_iff₀ hgE).mpr (hboot_g g hginf hgdeg)
    have hΛ_C : Λ ≤ C_final := by
      dsimp only [C_final]
      rw [le_div_iff₀ (by linarith : 0 < 1 - κ)]
      nlinarith
    intro n h hinf hdeg
    exact (hΛ_prop h hinf hdeg).trans (mul_le_mul_of_nonneg_right hΛ_C (derivEnergy_nonneg h))
  -- Step E: Apply `hdeg_bound` at `D = max n 1` for arbitrary `n` and `h : Cube n → [-1, 1]`!
  refine ⟨C_final, hC_pos, fun {n} h hinf => ?_⟩
  set D : ℕ := max n 1
  have hD1 : 1 ≤ D := le_max_right n 1
  have hdeg : degLe D h := fun S hS => by
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  have hgroup :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
        (S.card : ℝ) ^ α * |fourierCoeff h S| ^ qEps ε S.card =
      ∑ r ∈ Finset.Icc 1 D, (r : ℝ) ^ α * levelSumQε ε r h := by
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, S.card ∈ Finset.Icc 1 D := by
      intro S hS
      have hSne : S ≠ ∅ := Finset.ne_of_mem_erase hS
      have h1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have h2 : S.card ≤ D := le_trans (by simpa using Finset.card_le_univ S) (le_max_left n 1)
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    unfold levelSumQε; rw [Finset.mul_sum]
    have hflt : ((Finset.univ : Finset (Finset (Fin n))).erase ∅).filter (fun S => S.card = r) =
        (Finset.univ : Finset (Fin n)).powersetCard r := by
      ext S; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · exact And.right
      · intro hcard; exact ⟨fun h0 => by rw [h0] at hcard; simp at hcard; omega, hcard⟩
    rw [hflt]
    refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hgroup]
  exact hdeg_bound D hD1 h hinf hdeg

/-! ### Section 6: Corollaries R4-1c (Polynomial Homogeneous Conjecture 4.3) & R4-1d (Zero-BH `(2 + η) (log D) I(f)` FEI) -/

/-- **Homogeneous Polynomial `D^{2ε + δ}` Spectral Bound:**
For every `ε ∈ (0, 1/2)` and `δ > 0`, there exists a universal constant `C > 0` (independent of
dimension `n` and degree `D`) such that for every homogeneous degree-`D` (`D ≥ 1`) real polynomial
`g : Cube n → [-1, 1]` (using ONLY `HypercontractivityHyp`, ZERO Bohnenblust–Hille!):
```
∑_{|S| = D} |ĝ(S)|^{2 - 2ε / D} ≤ C · D^{2ε + δ} · (1 / D) · E_{2 - 2ε}(g).
``` -/
theorem homog_spectral_poly_bound (hhyp : HypercontractivityHyp)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n D : ℕ}, 1 ≤ D → ∀ (g : Cube n → ℝ), linfNorm g ≤ 1 →
        levelSumQε ε D g ≤ C * (D : ℝ) ^ (2 * ε + δ) * ((1 / (D : ℝ)) * derivEnergy (2 - 2 * ε) g) := by
  rcases zero_bh_blei_parseval_bootstrap hhyp hε0 hε1 hδ0 with ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, fun {n D} hD1 g hinf => ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hsub : (Finset.univ : Finset (Fin n)).powersetCard D ⊆
      (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
    intro S hS
    have hcard : S.card = D := (Finset.mem_powersetCard.mp hS).2
    exact Finset.mem_erase.mpr ⟨fun h0 => by rw [h0] at hcard; simp at hcard; omega, Finset.mem_univ _⟩
  have hle_sum : (D : ℝ) ^ (1 - 2 * ε - δ) * levelSumQε ε D g ≤
      C * derivEnergy (2 - 2 * ε) g := by
    unfold levelSumQε
    rw [Finset.mul_sum]
    have hrew : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard D,
          (D : ℝ) ^ (1 - 2 * ε - δ) * |fourierCoeff g S| ^ qEps ε D =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard D,
          (S.card : ℝ) ^ (1 - 2 * ε - δ) * |fourierCoeff g S| ^ qEps ε S.card :=
      Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)).trans (hC g hinf)
  have hDpow_pos : 0 < (D : ℝ) ^ (1 - 2 * ε - δ) := Real.rpow_pos_of_pos hD_pos _
  have hinv_eq : ((D : ℝ) ^ (1 - 2 * ε - δ))⁻¹ = (D : ℝ) ^ (2 * ε + δ) * (1 / (D : ℝ)) := by
    rw [← Real.rpow_neg hD_pos.le, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hD_pos]
    congr 1; ring
  calc levelSumQε ε D g
      = ((D : ℝ) ^ (1 - 2 * ε - δ))⁻¹ * ((D : ℝ) ^ (1 - 2 * ε - δ) * levelSumQε ε D g) :=
        (inv_mul_cancel_left₀ hDpow_pos.ne' _).symm
    _ ≤ ((D : ℝ) ^ (1 - 2 * ε - δ))⁻¹ * (C * derivEnergy (2 - 2 * ε) g) :=
        mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hDpow_pos.le)
    _ = C * (D : ℝ) ^ (2 * ε + δ) * ((1 / (D : ℝ)) * derivEnergy (2 - 2 * ε) g) := by
        rw [hinv_eq]; ring

/-- Elementary finite Jensen inequality for `Real.log` (`0` convexity API needed!):
for nonnegative weights `w` with `∑_{i ∈ s} w i = 1` and `x i > 0` whenever `w i > 0`,
`∑_{i ∈ s} w i * Real.log (x i) ≤ Real.log (∑_{i ∈ s} w i * x i)`. -/
private lemma finset_log_jensen {α : Type*} (s : Finset α) (w x : α → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hx_nn : ∀ i ∈ s, 0 ≤ x i) (hx_pos : ∀ i ∈ s, 0 < w i → 0 < x i) :
    ∑ i ∈ s, w i * Real.log (x i) ≤ Real.log (∑ i ∈ s, w i * x i) := by
  set M : ℝ := ∑ i ∈ s, w i * x i
  have hM_pos : 0 < M := by
    have hex : ∃ i₀ ∈ s, 0 < w i₀ := by
      by_contra hno; push Not at hno
      have h0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hno i hi) (hw_nn i hi)
      linarith
    rcases hex with ⟨i₀, hi₀, hw₀⟩
    exact lt_of_lt_of_le (mul_pos hw₀ (hx_pos i₀ hi₀ hw₀))
      (Finset.single_le_sum (f := fun i => w i * x i)
        (fun i hi => mul_nonneg (hw_nn i hi) (hx_nn i hi)) hi₀)
  have hpt : ∀ i ∈ s, w i * Real.log (x i) ≤ w i * Real.log M + w i * (x i / M - 1) := by
    intro i hi
    rcases eq_or_lt_of_le (hw_nn i hi) with hw0 | hwpos
    · rw [← hw0]; simp
    · have hxi : 0 < x i := hx_pos i hi hwpos
      have h1 : Real.log (x i / M) ≤ x i / M - 1 := Real.log_le_sub_one_of_pos (div_pos hxi hM_pos)
      rw [Real.log_div hxi.ne' hM_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hwpos.le
      linarith
  calc ∑ i ∈ s, w i * Real.log (x i)
      ≤ ∑ i ∈ s, (w i * Real.log M + w i * (x i / M - 1)) := Finset.sum_le_sum hpt
    _ = (∑ i ∈ s, w i) * Real.log M + ((∑ i ∈ s, w i * x i) / M - ∑ i ∈ s, w i) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        have hrew : ∀ i ∈ s, w i * (x i / M - 1) = (w i * x i) / M - w i := fun i _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.sum_div]
    _ = Real.log M := by rw [hw_sum, one_mul, div_self hM_pos.ne', sub_self, add_zero]

/-- **Zero-BH Real `[-1, 1]` Degree-`D` Fourier Entropy–Energy Bound:**
Using **ONLY Bonami–Beckner hypercontractivity (`HypercontractivityHyp`, ZERO Bohnenblust–Hille!)**,
for every `ε ∈ (0, 1/2)` and every `δ > 0`, there exists a constant `C' > 0` (independent of
dimension `n` and degree `D`) such that for **all** `n : ℕ`, **all** `D ≥ 1`, and **all** real
functions `h : Cube n → [-1, 1]` of degree `≤ D`:
```
H_{≠ ∅}(h) ≤ (2 + δ / ε) · (log D) · E_{2 - 2ε}(h) + C' · E_{2 - 2ε}(h).
``` -/
theorem zero_bh_real_degree_log_FEI (hhyp : HypercontractivityHyp)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {n D : ℕ}, 1 ≤ D → ∀ (h : Cube n → ℝ), linfNorm h ≤ 1 → degLe D h →
        fourierEntropyNonempty h ≤
          (2 + δ / ε) * Real.log (D : ℝ) * derivEnergy (2 - 2 * ε) h +
            C' * derivEnergy (2 - 2 * ε) h := by
  rcases zero_bh_blei_parseval_bootstrap hhyp hε0 hε1 hδ0 with ⟨C, hC_pos, hC⟩
  set C' : ℝ := max 1 ((Real.log (max C 1) + 1) / ε)
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C', hC'_pos, fun {n D} hD1 h hinf hdeg => ?_⟩
  set p : ℝ := 2 - 2 * ε
  have hp0 : 0 < p := by dsimp only [p]; linarith
  have hp2 : p ≤ 2 := by dsimp only [p]; linarith
  have hE2_le_Ep : totalInfluenceF h ≤ derivEnergy p h :=
    totalInfluenceF_le_derivEnergy hp0 hp2 hinf
  have hI_nn : 0 ≤ totalInfluenceF h := by
    unfold totalInfluenceF
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hEp_nn : 0 ≤ derivEnergy p h := derivEnergy_nonneg h
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD_ge1
  rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
  · -- Case `totalInfluenceF h = 0`: every nonempty mode `ĥ(S) = 0`, so `H_{≠ ∅}(h) = 0`!
    have hcoeff0 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, fourierCoeff h S = 0 := by
      intro S hS
      have hterm0 : (S.card : ℝ) * (fourierCoeff h S) ^ 2 = 0 := by
        have hsum0 : ∑ T : Finset (Fin n), (T.card : ℝ) * (fourierCoeff h T) ^ 2 = 0 := hI0.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).mp
          hsum0 S (Finset.mem_univ S)
      have hSc_pos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
      rcases mul_eq_zero.mp hterm0 with h0 | h0
      · exact absurd h0 hSc_pos.ne'
      · exact sq_eq_zero_iff.mp h0
    have hH0 : fourierEntropyNonempty h = 0 := by
      unfold fourierEntropyNonempty
      exact Finset.sum_eq_zero fun S hS => by rw [hcoeff0 S hS]; simp
    rw [hH0]
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) hlogD_nn) hEp_nn)
      (mul_nonneg hC'_pos.le hEp_nn)
  · -- Case `totalInfluenceF h > 0`: Jensen on `w_S = |S| ĥ(S)^2 / totalInfluenceF h`!
    set I : ℝ := totalInfluenceF h
    set U_ne : Finset (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).erase ∅
    let w : Finset (Fin n) → ℝ := fun S => (S.card : ℝ) * (fourierCoeff h S) ^ 2 / I
    let x : Finset (Fin n) → ℝ := fun S =>
      if fourierCoeff h S = 0 then 0 else |fourierCoeff h S| ^ (-(2 * ε / (S.card : ℝ)))
    have hw_nn : ∀ S ∈ U_ne, 0 ≤ w S := fun S _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hIpos.le
    have hw_sum : ∑ S ∈ U_ne, w S = 1 := by
      dsimp only [w]; rw [← Finset.sum_div]
      have hnum : ∑ S ∈ U_ne, (S.card : ℝ) * (fourierCoeff h S) ^ 2 = I := by
        dsimp only [I, totalInfluenceF, U_ne]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
        simp
      rw [hnum, div_self hIpos.ne']
    have hx_nn : ∀ S ∈ U_ne, 0 ≤ x S := fun S _ => by
      dsimp only [x]; split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (abs_nonneg _) _
    have hx_pos : ∀ S ∈ U_ne, 0 < w S → 0 < x S := fun S _ hwS => by
      have hfc_ne : fourierCoeff h S ≠ 0 := fun h0 => by
        dsimp only [w] at hwS; rw [h0] at hwS; simp at hwS
      dsimp only [x]; rw [if_neg hfc_ne]
      exact Real.rpow_pos_of_pos (abs_pos.mpr hfc_ne) _
    -- Exact identity: `fourierEntropyNonempty h = (I / ε) * ∑_{S ∈ U_ne} w S * Real.log (x S)`!
    have hH_eq : fourierEntropyNonempty h = (I / ε) * ∑ S ∈ U_ne, w S * Real.log (x S) := by
      unfold fourierEntropyNonempty
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      by_cases h0 : fourierCoeff h S = 0
      · simp [h0, w, x]
      · have hSc_pos : (0 : ℝ) < (S.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
        have hlog_x : Real.log (x S) = (ε / (S.card : ℝ)) * Real.log (1 / (fourierCoeff h S) ^ 2) := by
          dsimp only [x]; rw [if_neg h0, Real.log_rpow (abs_pos.mpr h0), one_div, Real.log_inv,
            ← sq_abs (fourierCoeff h S), Real.log_pow]
          push_cast; ring
        rw [hlog_x]; dsimp only [w]
        field_simp [hIpos.ne', hε0.ne', hSc_pos.ne']
    -- Exact inner sum: `∑_{S ∈ U_ne} w S * x S ≤ C * D^{2ε + δ} * E_p(h) / I`!
    have hM_le : ∑ S ∈ U_ne, w S * x S ≤ max C 1 * (D : ℝ) ^ (2 * ε + δ) * (derivEnergy p h / I) := by
      have hterm : ∀ S ∈ U_ne,
          w S * x S ≤ ((D : ℝ) ^ (2 * ε + δ) / I) *
            ((S.card : ℝ) ^ (1 - 2 * ε - δ) * |fourierCoeff h S| ^ qEps ε S.card) := by
        intro S hS
        by_cases h0 : fourierCoeff h S = 0
        · simp only [w, x, h0, sq, mul_zero, zero_div, ↓reduceIte, abs_zero]
          exact mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hIpos.le)
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg le_rfl _))
        · have hS_leD : S.card ≤ D := by
            by_contra hgt; push Not at hgt
            exact h0 (hdeg S hgt)
          have hSc_pos : (0 : ℝ) < (S.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
          have hfc_pos : 0 < |fourierCoeff h S| := abs_pos.mpr h0
          have hwx : w S * x S = (S.card : ℝ) / I * |fourierCoeff h S| ^ qEps ε S.card := by
            dsimp only [w, x, qEps]; rw [if_neg h0]
            have hpow : (fourierCoeff h S) ^ 2 * |fourierCoeff h S| ^ (-(2 * ε / (S.card : ℝ))) =
                |fourierCoeff h S| ^ (2 - 2 * ε / (S.card : ℝ)) := by
              rw [← sq_abs (fourierCoeff h S), ← Real.rpow_two, ← Real.rpow_add hfc_pos]
              congr 1
            calc (S.card : ℝ) * (fourierCoeff h S) ^ 2 / I * |fourierCoeff h S| ^ (-(2 * ε / (S.card : ℝ)))
                = (S.card : ℝ) / I * ((fourierCoeff h S) ^ 2 * |fourierCoeff h S| ^ (-(2 * ε / (S.card : ℝ)))) := by ring
              _ = _ := by rw [hpow]
          rw [hwx]
          have hcard_le : (S.card : ℝ) ≤ (D : ℝ) ^ (2 * ε + δ) * (S.card : ℝ) ^ (1 - 2 * ε - δ) := by
            have h1 : (S.card : ℝ) = (S.card : ℝ) ^ (2 * ε + δ) * (S.card : ℝ) ^ (1 - 2 * ε - δ) := by
              rw [← Real.rpow_add hSc_pos, show 2 * ε + δ + (1 - 2 * ε - δ) = (1 : ℝ) by ring, Real.rpow_one]
            conv_lhs => rw [h1]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hSc_pos.le (Nat.cast_le.mpr hS_leD) (by positivity))
              (Real.rpow_nonneg hSc_pos.le _)
          calc (S.card : ℝ) / I * |fourierCoeff h S| ^ qEps ε S.card
              ≤ ((D : ℝ) ^ (2 * ε + δ) * (S.card : ℝ) ^ (1 - 2 * ε - δ)) / I *
                  |fourierCoeff h S| ^ qEps ε S.card :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcard_le hIpos.le)
                  (Real.rpow_nonneg hfc_pos.le _)
            _ = _ := by ring
      calc ∑ S ∈ U_ne, w S * x S
          ≤ ∑ S ∈ U_ne, ((D : ℝ) ^ (2 * ε + δ) / I) *
              ((S.card : ℝ) ^ (1 - 2 * ε - δ) * |fourierCoeff h S| ^ qEps ε S.card) :=
            Finset.sum_le_sum hterm
        _ = ((D : ℝ) ^ (2 * ε + δ) / I) *
              ∑ S ∈ U_ne, (S.card : ℝ) ^ (1 - 2 * ε - δ) * |fourierCoeff h S| ^ qEps ε S.card :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((D : ℝ) ^ (2 * ε + δ) / I) * (C * derivEnergy p h) :=
            mul_le_mul_of_nonneg_left (hC h hinf) (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hIpos.le)
        _ ≤ ((D : ℝ) ^ (2 * ε + δ) / I) * (max C 1 * derivEnergy p h) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left C 1) hEp_nn)
              (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hIpos.le)
        _ = max C 1 * (D : ℝ) ^ (2 * ε + δ) * (derivEnergy p h / I) := by ring
    -- Apply Jensen + `(log R) / R ≤ 1` (`R = E_p(h) / I ≥ 1`)!
    have hM_pos : 0 < ∑ S ∈ U_ne, w S * x S := by
      have hex : ∃ S₀ ∈ U_ne, 0 < w S₀ := by
        by_contra hno; push Not at hno
        have h0 : ∑ S ∈ U_ne, w S = 0 := Finset.sum_eq_zero fun S hS => le_antisymm (hno S hS) (hw_nn S hS)
        linarith
      rcases hex with ⟨S₀, hS₀, hw₀⟩
      exact lt_of_lt_of_le (mul_pos hw₀ (hx_pos S₀ hS₀ hw₀))
        (Finset.single_le_sum (f := fun S => w S * x S)
          (fun S hS => mul_nonneg (hw_nn S hS) (hx_nn S hS)) hS₀)
    have hlogM_le : Real.log (∑ S ∈ U_ne, w S * x S) ≤
        Real.log (max C 1) + (2 * ε + δ) * Real.log (D : ℝ) + Real.log (derivEnergy p h / I) := by
      have hmaxC_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hR_pos : 0 < derivEnergy p h / I := div_pos (lt_of_lt_of_le hIpos hE2_le_Ep) hIpos
      calc Real.log (∑ S ∈ U_ne, w S * x S)
          ≤ Real.log (max C 1 * (D : ℝ) ^ (2 * ε + δ) * (derivEnergy p h / I)) :=
            Real.log_le_log hM_pos hM_le
        _ = Real.log (max C 1) + Real.log ((D : ℝ) ^ (2 * ε + δ)) + Real.log (derivEnergy p h / I) := by
            rw [Real.log_mul (mul_pos hmaxC_pos (Real.rpow_pos_of_pos hD_pos _)).ne' hR_pos.ne',
                Real.log_mul hmaxC_pos.ne' (Real.rpow_pos_of_pos hD_pos _).ne']
        _ = Real.log (max C 1) + (2 * ε + δ) * Real.log (D : ℝ) + Real.log (derivEnergy p h / I) := by
            rw [Real.log_rpow hD_pos]
    have hjen := finset_log_jensen U_ne w x hw_nn hw_sum hx_nn hx_pos
    have hlogR_le : I * Real.log (derivEnergy p h / I) ≤ derivEnergy p h := by
      have hR_pos : 0 < derivEnergy p h / I := div_pos (lt_of_lt_of_le hIpos hE2_le_Ep) hIpos
      have h1 : Real.log (derivEnergy p h / I) ≤ derivEnergy p h / I - 1 :=
        Real.log_le_sub_one_of_pos hR_pos
      have h2 := mul_le_mul_of_nonneg_left h1 hIpos.le
      rw [mul_sub, mul_div_cancel₀ _ hIpos.ne', mul_one] at h2
      linarith
    have hlogC_nn : 0 ≤ Real.log (max C 1) := Real.log_nonneg (le_max_right C 1)
    rw [hH_eq]
    calc (I / ε) * ∑ S ∈ U_ne, w S * Real.log (x S)
        ≤ (I / ε) * (Real.log (max C 1) + (2 * ε + δ) * Real.log (D : ℝ) + Real.log (derivEnergy p h / I)) :=
          mul_le_mul_of_nonneg_left (hjen.trans hlogM_le) (div_nonneg hIpos.le hε0.le)
      _ = ((2 * ε + δ) / ε) * Real.log (D : ℝ) * I + (Real.log (max C 1) / ε) * I +
            (I * Real.log (derivEnergy p h / I)) / ε := by ring
      _ ≤ ((2 * ε + δ) / ε) * Real.log (D : ℝ) * derivEnergy p h +
            (Real.log (max C 1) / ε) * derivEnergy p h + derivEnergy p h / ε := by
          have h1 : ((2 * ε + δ) / ε) * Real.log (D : ℝ) * I ≤
              ((2 * ε + δ) / ε) * Real.log (D : ℝ) * derivEnergy p h :=
            mul_le_mul_of_nonneg_left hE2_le_Ep (mul_nonneg (by positivity) hlogD_nn)
          have h2 : (Real.log (max C 1) / ε) * I ≤ (Real.log (max C 1) / ε) * derivEnergy p h :=
            mul_le_mul_of_nonneg_left hE2_le_Ep (div_nonneg hlogC_nn hε0.le)
          have h3 : (I * Real.log (derivEnergy p h / I)) / ε ≤ derivEnergy p h / ε :=
            div_le_div_of_nonneg_right hlogR_le hε0.le
          linarith
      _ = (2 + δ / ε) * Real.log (D : ℝ) * derivEnergy p h +
            ((Real.log (max C 1) + 1) / ε) * derivEnergy p h := by
          have hcoef : (2 * ε + δ) / ε = 2 + δ / ε := by field_simp [hε0.ne']
          rw [hcoef]; ring
      _ ≤ (2 + δ / ε) * Real.log (D : ℝ) * derivEnergy p h + C' * derivEnergy p h := by
          have hle : (Real.log (max C 1) + 1) / ε ≤ C' := le_max_right _ _
          linarith [mul_le_mul_of_nonneg_right hle hEp_nn]

/-- **Zero-BH `(2 + η) (log D) I(f)` Boolean Fourier Entropy–Influence Bound:**
Using **ONLY Bonami–Beckner hypercontractivity (`HypercontractivityHyp`, ZERO Bohnenblust–Hille!)**,
for every `η > 0`, there exists a universal constant `C' > 0` (independent of dimension `n` and
degree `D`) such that for **every** Boolean function `f : Cube n → {-1, 1}` of degree `≤ D` (`D ≥ 1`):
```
H(f) ≤ (2 + η) · (log D) · I(f) + C' · I(f).
```
This reduces the leading constant from `27` down to `2 + η` while
eliminating `BooleanBohnenblustHilleHyp` completely! -/
theorem zero_bh_boolean_degree_log_FEI (hhyp : HypercontractivityHyp)
    {η : ℝ} (hη0 : 0 < η) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {n D : ℕ}, 1 ≤ D → ∀ (f : Cube n → ℝ), isBoolean f → degLe D f →
        fourierEntropy f ≤ (2 + η) * Real.log (D : ℝ) * totalInfluenceF f + C' * totalInfluenceF f := by
  rcases zero_bh_real_degree_log_FEI hhyp (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by linarith : 0 < η / 4) with ⟨C₀, hC₀_pos, hC₀⟩
  refine ⟨C₀ + 1, by linarith, fun {n D} hD1 f hb hdeg => ?_⟩
  have hinf : linfNorm f ≤ 1 := by
    unfold linfNorm
    by_cases hne : (Finset.univ : Finset (Cube n)).Nonempty
    · rw [Finset.sup'_le_iff]
      intro x _
      rcases hb x with h1 | h1 <;> simp [h1]
    · exact absurd ⟨fun _ => false, Finset.mem_univ _⟩ hne
  have hEp : derivEnergy (2 - 2 * (1 / 4 : ℝ)) f = totalInfluenceF f :=
    derivEnergy_boolean_eq_totalInfluence (by norm_num) hb
  have hne_bound := hC₀ hD1 f hinf hdeg
  rw [hEp, show (2 : ℝ) + (η / 4) / (1 / 4) = 2 + η by ring] at hne_bound
  -- Bound the empty-mode entropy term `f̂(∅)^2 log(1 / f̂(∅)^2) ≤ 1 - f̂(∅)^2 ≤ totalInfluenceF f`!
  have hempty_le : (fourierCoeff f ∅) ^ 2 * Real.log (1 / (fourierCoeff f ∅) ^ 2) ≤ totalInfluenceF f := by
    have hparseval1 : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
      rw [← parseval f]
      have hsq1 : ∀ x : Cube n, (f x) ^ 2 = 1 := fun x => by rcases hb x with h1 | h1 <;> simp [h1]
      simp_rw [hsq1]; exact expectation_const 1
    have h1sub : 1 - (fourierCoeff f ∅) ^ 2 ≤ totalInfluenceF f := by
      have hsplit : (fourierCoeff f ∅) ^ 2 +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2 = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun S => (fourierCoeff f S) ^ 2) (Finset.mem_univ ∅), hparseval1]
      have hne_le_I : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2 ≤
          totalInfluenceF f := by
        unfold totalInfluenceF
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
        refine Finset.sum_le_sum fun S hS => ?_
        have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
        nlinarith [sq_nonneg (fourierCoeff f S)]
      linarith
    by_cases h0 : fourierCoeff f ∅ = 0
    · rw [h0]; simp only [sq, mul_zero, zero_mul]
      unfold totalInfluenceF
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · have ha_pos : 0 < (fourierCoeff f ∅) ^ 2 := sq_pos_of_ne_zero h0
      have hlog : Real.log (1 / (fourierCoeff f ∅) ^ 2) ≤ 1 / (fourierCoeff f ∅) ^ 2 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos ha_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
      rw [mul_sub, mul_one_div_cancel ha_pos.ne', mul_one] at hmul
      exact hmul.trans h1sub
  have hH_split : fourierEntropy f =
      (fourierCoeff f ∅) ^ 2 * Real.log (1 / (fourierCoeff f ∅) ^ 2) + fourierEntropyNonempty f := by
    unfold fourierEntropy fourierEntropyNonempty
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  rw [hH_split]
  linarith

#print axioms blei_parseval_amgm
#print axioms level2_scale_invariant_bound
#print axioms zero_bh_base_recursion
#print axioms zero_bh_blei_parseval_bootstrap
#print axioms homog_spectral_poly_bound
#print axioms zero_bh_real_degree_log_FEI
#print axioms zero_bh_boolean_degree_log_FEI

end Standalone.ZeroBHDegreeLogFEI
