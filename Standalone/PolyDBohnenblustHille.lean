import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Polynomial-in-Degree Non-Homogeneous L¹–L∞ Boolean Bohnenblust–Hille & Degree-Logarithmic FEI

This file formalizes:
1. **Blei's 3-Block Mixed-Norm Inequality (`blei_three_block`)** — proved directly from finite
   3-way Hölder and finite Minkowski (`0` external hypotheses).
2. **Polynomial-in-Degree Non-Homogeneous L¹–L∞ Bohnenblust–Hille (`polyD_nonhomog_BH`)** — full
   linear-in-`L^1` section-Tonelli + Blei–BH exact `∑ β_j = 1` cancellation + `B_D`-absorbing
   bootstrap (`γ = 7`, `r ≥ 3`, contraction `< 1/3`):
   ```
   ∑_{|S|=r} |ĥ(S)|^{2 - 1/(r+1)} ≤ C · r^{14} · D^{11/2} · (1 + log D)^6 · ‖h‖_1 · ‖h‖_∞^{r/(r+1)}.
   ```
3. **Theorem A (`boolean_level_spectral_bound`, `γ = 4`, `r ≥ 4`)** & **Theorem B
   (`boolean_degree_log_FEI`)**: For every Boolean function `f : Cube n → ℝ` of degree `≤ D`
   (`D ≥ 2`),
   ```
   H(f) ≤ (27 · log D + 12 · log (1 + log D) + C_B) · I(f).
   ```

## External Published Inputs (Explicit Hypothesis Records — Zero `axiom` Declarations)
- `HypercontractivityHyp`: Bonami–Beckner `(2, p)` and `(p', 2)` hypercontractivity on the
  Boolean hypercube `{-1, 1}^n` (Bonami 1970, *Ann. Inst. Fourier* 20(2):335–402; Beckner 1975,
  *Ann. of Math.* 102(1):159–182).
- `BooleanBohnenblustHilleHyp`: Level-`r` (`p_r = 2r / (r + 1)`) non-homogeneous Boolean
  Bohnenblust–Hille inequality of Barbosa–Núñez-Alarcón–Pellegrino–Raposo Jr.
  (`arXiv:2610.15363v1`, Oct 11, 2026), **Section 3.2, eq. (3.30)** (`q = 2`,
  `W_2(r) = r (1 + log r)`, `A_2 = 1`), giving `B_D ≤ C_BH · D^{5/2} · (1 + log D)^3`.
-/

namespace Standalone.PolyDBohnenblustHille

open scoped BigOperators
open Finset

/-! ### Section 1: Finite Hölder, Minkowski, and Blei's 3-Block Inequality (0 External Hypotheses) -/

/-- Weighted 2-way Hölder inequality on a finite set:
for `a, b ≥ 0` and `α, β > 0` with `α + β = 1`,
`∑ i ∈ s, a i ^ α * b i ^ β ≤ (∑ i ∈ s, a i) ^ α * (∑ i ∈ s, b i) ^ β`. -/
lemma finset_holder2 {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) :
    ∑ i ∈ s, a i ^ α * b i ^ β ≤ (∑ i ∈ s, a i) ^ α * (∑ i ∈ s, b i) ^ β := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have ha0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    have hlhs : ∑ i ∈ s, a i ^ α * b i ^ β = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, Real.zero_rpow hα.ne', zero_mul]
    rw [hlhs, ← hA0, Real.zero_rpow hα.ne', zero_mul]
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have hb0 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0.symm
    have hlhs : ∑ i ∈ s, a i ^ α * b i ^ β = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hb0 i hi, Real.zero_rpow hβ.ne', mul_zero]
    rw [hlhs, ← hB0, Real.zero_rpow hβ.ne', mul_zero]
  have hstep : ∑ i ∈ s, (a i / A) ^ α * (b i / B) ^ β ≤ 1 := by
    calc ∑ i ∈ s, (a i / A) ^ α * (b i / B) ^ β
        ≤ ∑ i ∈ s, (α * (a i / A) + β * (b i / B)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le
            (div_nonneg (ha i hi) hApos.le) (div_nonneg (hb i hi) hBpos.le) hsum
      _ = α * (∑ i ∈ s, a i / A) + β * (∑ i ∈ s, b i / B) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = α * (A / A) + β * (B / B) := by rw [← Finset.sum_div, ← Finset.sum_div]
      _ = 1 := by rw [div_self hApos.ne', div_self hBpos.ne']; linarith
  have hfactor :
      ∑ i ∈ s, a i ^ α * b i ^ β =
        (A ^ α * B ^ β) * ∑ i ∈ s, (a i / A) ^ α * (b i / B) ^ β := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.div_rpow (ha i hi) hApos.le, Real.div_rpow (hb i hi) hBpos.le]
    have hAα : A ^ α ≠ 0 := (Real.rpow_pos_of_pos hApos α).ne'
    have hBβ : B ^ β ≠ 0 := (Real.rpow_pos_of_pos hBpos β).ne'
    field_simp [hAα, hBβ]
  rw [hfactor]
  calc (A ^ α * B ^ β) * ∑ i ∈ s, (a i / A) ^ α * (b i / B) ^ β
      ≤ (A ^ α * B ^ β) * 1 :=
        mul_le_mul_of_nonneg_left hstep (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _))
    _ = A ^ α * B ^ β := mul_one _

/-- Weighted 3-way Hölder inequality on a finite set:
for `a, b, c ≥ 0` and `α, β, γ > 0` with `α + β + γ = 1`,
`∑ i ∈ s, a i ^ α * b i ^ β * c i ^ γ ≤ (∑ a) ^ α * (∑ b) ^ β * (∑ c) ^ γ`. -/
lemma finset_holder3 {ι : Type*} (s : Finset ι) (a b c : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1) :
    ∑ i ∈ s, a i ^ α * b i ^ β * c i ^ γ ≤
      (∑ i ∈ s, a i) ^ α * (∑ i ∈ s, b i) ^ β * (∑ i ∈ s, c i) ^ γ := by
  have hαβ : 0 < α + β := by linarith
  have h1 : α / (α + β) + β / (α + β) = 1 := by field_simp [hαβ.ne']
  have h2 : (α + β) + γ = 1 := hsum
  have hrew : ∀ i ∈ s,
      a i ^ α * b i ^ β * c i ^ γ =
        (a i ^ (α / (α + β)) * b i ^ (β / (α + β))) ^ (α + β) * c i ^ γ := by
    intro i hi
    rw [Real.mul_rpow (Real.rpow_nonneg (ha i hi) _) (Real.rpow_nonneg (hb i hi) _),
      ← Real.rpow_mul (ha i hi), ← Real.rpow_mul (hb i hi),
      div_mul_cancel₀ _ hαβ.ne', div_mul_cancel₀ _ hαβ.ne']
  rw [Finset.sum_congr rfl hrew]
  have hstep1 := finset_holder2 s
    (fun i => a i ^ (α / (α + β)) * b i ^ (β / (α + β))) c
    (fun i hi => mul_nonneg (Real.rpow_nonneg (ha i hi) _) (Real.rpow_nonneg (hb i hi) _))
    hc hαβ hγ h2
  have hstep2 := finset_holder2 s a b ha hb (div_pos hα hαβ) (div_pos hβ hαβ) h1
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i hi =>
      mul_nonneg (Real.rpow_nonneg (ha i hi) _) (Real.rpow_nonneg (hb i hi) _))
    hstep2 hαβ.le
  rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg ha) _)
      (Real.rpow_nonneg (Finset.sum_nonneg hb) _),
    ← Real.rpow_mul (Finset.sum_nonneg ha), ← Real.rpow_mul (Finset.sum_nonneg hb),
    div_mul_cancel₀ _ hαβ.ne', div_mul_cancel₀ _ hαβ.ne'] at hpow
  exact hstep1.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (Finset.sum_nonneg hc) _))

/-- Finite Minkowski inequality for `p ≥ 1`:
`(∑ y ∈ t, (∑ x ∈ s, f x y) ^ p) ^ (1 / p) ≤ ∑ x ∈ s, (∑ y ∈ t, f x y ^ p) ^ (1 / p)`. -/
lemma finset_minkowski_rpow {α β : Type*} [DecidableEq α]
    (s : Finset α) (t : Finset β) (f : α → β → ℝ)
    (hf : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ f x y) {p : ℝ} (hp : 1 ≤ p) :
    (∑ y ∈ t, (∑ x ∈ s, f x y) ^ p) ^ (1 / p) ≤
      ∑ x ∈ s, (∑ y ∈ t, (f x y) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hp_pos.ne', Finset.sum_const_zero, one_div,
      Real.zero_rpow (inv_pos.mpr hp_pos).ne', le_refl]
  | @insert a s ha ih =>
    have hf_s : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ f x y := fun x hx => hf x (mem_insert_of_mem hx)
    have hf_a : ∀ y ∈ t, 0 ≤ f a y := hf a (mem_insert_self a s)
    have hsum_ins : ∀ y ∈ t, ∑ x ∈ insert a s, f x y = f a y + ∑ x ∈ s, f x y :=
      fun y _ => Finset.sum_insert ha
    have hrew :
        (∑ y ∈ t, (∑ x ∈ insert a s, f x y) ^ p) ^ (1 / p) =
        (∑ y ∈ t, |f a y + ∑ x ∈ s, f x y| ^ p) ^ (1 / p) := by
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hsum_ins y hy, abs_of_nonneg (add_nonneg (hf_a y hy) (Finset.sum_nonneg fun x hx => hf_s x hx y hy))]
    rw [hrew, Finset.sum_insert ha]
    have htri := Real.Lp_add_le t (fun y => f a y) (fun y => ∑ x ∈ s, f x y) hp
    have habs1 : ∑ y ∈ t, |f a y| ^ p = ∑ y ∈ t, (f a y) ^ p :=
      Finset.sum_congr rfl fun y hy => by rw [abs_of_nonneg (hf_a y hy)]
    have habs2 : ∑ y ∈ t, |∑ x ∈ s, f x y| ^ p = ∑ y ∈ t, (∑ x ∈ s, f x y) ^ p :=
      Finset.sum_congr rfl fun y hy => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun x hx => hf_s x hx y hy)]
    rw [habs1, habs2] at htri
    linarith [htri, ih hf_s]

/-- Commuting `ℓ^2` inside `ℓ^u` (`1 ≤ u ≤ 2`):
`(∑ y ∈ t, (∑ x ∈ s, (f x y) ^ u) ^ (2 / u)) ^ (u / 2) ≤ ∑ x ∈ s, (∑ y ∈ t, (f x y) ^ 2) ^ (u / 2)`. -/
lemma finset_minkowski_two_over_u {α β : Type*} [DecidableEq α]
    (s : Finset α) (t : Finset β) (f : α → β → ℝ)
    (hf : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ f x y) {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) :
    (∑ y ∈ t, (∑ x ∈ s, (f x y) ^ u) ^ (2 / u)) ^ (u / 2) ≤
      ∑ x ∈ s, (∑ y ∈ t, (f x y) ^ 2) ^ (u / 2) := by
  have hp : 1 ≤ 2 / u := (one_le_div hu0).mpr hu2
  have h1p : 1 / (2 / u) = u / 2 := by field_simp [hu0.ne']
  have h := finset_minkowski_rpow s t (fun x y => (f x y) ^ u)
    (fun x hx y hy => Real.rpow_nonneg (hf x hx y hy) u) hp
  rw [h1p] at h
  have hrew : ∀ x ∈ s, ∑ y ∈ t, ((f x y) ^ u) ^ (2 / u) = ∑ y ∈ t, (f x y) ^ 2 := by
    intro x hx
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Real.rpow_mul (hf x hx y hy), mul_div_cancel₀ _ hu0.ne', Real.rpow_two]
  calc (∑ y ∈ t, (∑ x ∈ s, (f x y) ^ u) ^ (2 / u)) ^ (u / 2)
      ≤ ∑ x ∈ s, (∑ y ∈ t, ((f x y) ^ u) ^ (2 / u)) ^ (u / 2) := h
    _ = ∑ x ∈ s, (∑ y ∈ t, (f x y) ^ 2) ^ (u / 2) :=
        Finset.sum_congr rfl fun x hx => by rw [hrew x hx]

/-- **Blei's 3-Block Mixed-Norm Inequality** (proved directly from finite Hölder & Minkowski,
zero external hypotheses):
For any finite index sets `ι₁, ι₂, ι₃`, any 3-tensor `a : ι₁ → ι₂ → ι₃ → ℝ`, exponents
`u₁, u₂, u₃ ∈ (0, 2]`, and positive weights `θ₁, θ₂, θ₃ > 0` with `θ₁ + θ₂ + θ₃ = 1` such that
`θ₁/2 + θ₂/u₂ + θ₃/u₃ = 1/q*`, `θ₁/u₁ + θ₂/2 + θ₃/u₃ = 1/q*`, `θ₁/u₁ + θ₂/u₂ + θ₃/2 = 1/q*`,
we have `‖a‖_{ℓ^{q*}} ≤ X₁(a)^{θ₁} · X₂(a)^{θ₂} · X₃(a)^{θ₃}`. -/
theorem blei_three_block {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
    (a : ι₁ → ι₂ → ι₃ → ℝ)
    {u₁ u₂ u₃ θ₁ θ₂ θ₃ qstar : ℝ}
    (hu₁0 : 0 < u₁) (_hu₁2 : u₁ ≤ 2)
    (hu₂0 : 0 < u₂) (hu₂2 : u₂ ≤ 2)
    (hu₃0 : 0 < u₃) (hu₃2 : u₃ ≤ 2)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) (hθsum : θ₁ + θ₂ + θ₃ = 1)
    (hq : 0 < qstar)
    (heq₁ : θ₁ / 2 + θ₂ / u₂ + θ₃ / u₃ = 1 / qstar)
    (heq₂ : θ₁ / u₁ + θ₂ / 2 + θ₃ / u₃ = 1 / qstar)
    (heq₃ : θ₁ / u₁ + θ₂ / u₂ + θ₃ / 2 = 1 / qstar) :
    (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ qstar) ^ (1 / qstar) ≤
      ((∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ 2) ^ (u₁ / 2)) ^ (1 / u₁)) ^ θ₁ *
      ((∑ i₁ ∈ s₁, ∑ i₃ ∈ s₃, (∑ i₂ ∈ s₂, |a i₁ i₂ i₃| ^ 2) ^ (u₂ / 2)) ^ (1 / u₂)) ^ θ₂ *
      ((∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, (∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ 2) ^ (u₃ / 2)) ^ (1 / u₃)) ^ θ₃ := by
  -- Work at the qstar-th power level, then raise to 1/qstar at the end
  have h1sum : qstar * θ₁ / 2 + qstar * θ₂ / u₂ + qstar * θ₃ / u₃ = 1 := by
    calc qstar * θ₁ / 2 + qstar * θ₂ / u₂ + qstar * θ₃ / u₃
        = qstar * (θ₁ / 2 + θ₂ / u₂ + θ₃ / u₃) := by ring
      _ = qstar * (1 / qstar) := by rw [heq₁]
      _ = 1 := mul_one_div_cancel hq.ne'
  have h2sum : qstar * θ₁ / u₁ + qstar * θ₂ / 2 + qstar * θ₃ / u₃ = 1 := by
    calc qstar * θ₁ / u₁ + qstar * θ₂ / 2 + qstar * θ₃ / u₃
        = qstar * (θ₁ / u₁ + θ₂ / 2 + θ₃ / u₃) := by ring
      _ = qstar * (1 / qstar) := by rw [heq₂]
      _ = 1 := mul_one_div_cancel hq.ne'
  have h3sum : qstar * θ₁ / u₁ + qstar * θ₂ / u₂ + qstar * θ₃ / 2 = 1 := by
    calc qstar * θ₁ / u₁ + qstar * θ₂ / u₂ + qstar * θ₃ / 2
        = qstar * (θ₁ / u₁ + θ₂ / u₂ + θ₃ / 2) := by ring
      _ = qstar * (1 / qstar) := by rw [heq₃]
      _ = 1 := mul_one_div_cancel hq.ne'
  -- Step 1: 3-way Hölder over i₁
  have hstep1 : ∀ i₂ ∈ s₂, ∀ i₃ ∈ s₃,
      ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ qstar ≤
        (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ (2 : ℝ)) ^ (qstar * θ₁ / 2) *
        (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ u₂) ^ (qstar * θ₂ / u₂) *
        (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ u₃) ^ (qstar * θ₃ / u₃) := by
    intro i₂ _ i₃ _
    have hsplit : ∀ i₁ ∈ s₁,
        |a i₁ i₂ i₃| ^ qstar =
          (|a i₁ i₂ i₃| ^ (2 : ℝ)) ^ (qstar * θ₁ / 2) *
          (|a i₁ i₂ i₃| ^ u₂) ^ (qstar * θ₂ / u₂) *
          (|a i₁ i₂ i₃| ^ u₃) ^ (qstar * θ₃ / u₃) := by
      intro i₁ _
      have habs := abs_nonneg (a i₁ i₂ i₃)
      rw [← Real.rpow_mul habs, ← Real.rpow_mul habs, ← Real.rpow_mul habs,
        mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        mul_div_cancel₀ _ hu₂0.ne', mul_div_cancel₀ _ hu₃0.ne',
        ← Real.rpow_add' habs, ← Real.rpow_add' habs]
      · congr 1; nlinarith [hθsum]
      · positivity
      · positivity
    rw [Finset.sum_congr rfl hsplit]
    exact finset_holder3 s₁
      (fun i₁ => |a i₁ i₂ i₃| ^ (2 : ℝ))
      (fun i₁ => |a i₁ i₂ i₃| ^ u₂)
      (fun i₁ => |a i₁ i₂ i₃| ^ u₃)
      (fun i₁ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun i₁ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun i₁ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity) (by positivity) (by positivity) h1sum
  -- Step 2: Sum over i₂ using 3-way Hölder + Minkowski on the u₂ factor
  have hstep2 : ∀ i₃ ∈ s₃,
      ∑ i₂ ∈ s₂, ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ qstar ≤
        (∑ i₂ ∈ s₂, (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ 2) ^ (u₁ / 2)) ^ (qstar * θ₁ / u₁) *
        (∑ i₁ ∈ s₁, (∑ i₂ ∈ s₂, |a i₁ i₂ i₃| ^ 2) ^ (u₂ / 2)) ^ (qstar * θ₂ / u₂) *
        (∑ i₂ ∈ s₂, ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ u₃) ^ (qstar * θ₃ / u₃) := by
    intro i₃ hi₃
    set A₁ : ι₂ → ℝ := fun i₂ => (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ 2) ^ (u₁ / 2)
    set B₂ : ι₂ → ℝ := fun i₂ => (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ u₂) ^ (2 / u₂)
    set C₃ : ι₂ → ℝ := fun i₂ => ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ u₃
    have hA₁_nn : ∀ i₂ ∈ s₂, 0 ≤ A₁ i₂ := fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    have hB₂_nn : ∀ i₂ ∈ s₂, 0 ≤ B₂ i₂ := fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
    have hC₃_nn : ∀ i₂ ∈ s₂, 0 ≤ C₃ i₂ := fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    have hterm : ∀ i₂ ∈ s₂,
        ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ qstar ≤
          (A₁ i₂) ^ (qstar * θ₁ / u₁) * (B₂ i₂) ^ (qstar * θ₂ / 2) * (C₃ i₂) ^ (qstar * θ₃ / u₃) := by
      intro i₂ hi₂
      have h1 := hstep1 i₂ hi₂ i₃ hi₃
      have hA : (A₁ i₂) ^ (qstar * θ₁ / u₁) = (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ (2 : ℝ)) ^ (qstar * θ₁ / 2) := by
        dsimp only [A₁]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Real.rpow_two]
        congr 1; field_simp [hu₁0.ne']
      have hB : (B₂ i₂) ^ (qstar * θ₂ / 2) = (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ u₂) ^ (qstar * θ₂ / u₂) := by
        dsimp only [B₂]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
        congr 1; field_simp [hu₂0.ne']
      rw [hA, hB]; exact h1
    have hhold2 := (Finset.sum_le_sum hterm).trans
      (finset_holder3 s₂ A₁ B₂ C₃ hA₁_nn hB₂_nn hC₃_nn
        (by positivity) (by positivity) (by positivity) h2sum)
    -- Apply Minkowski to (∑ i₂, B₂ i₂) ^ (qstar * θ₂ / 2)
    have hmink2 :
        (∑ i₂ ∈ s₂, B₂ i₂) ^ (qstar * θ₂ / 2) ≤
          (∑ i₁ ∈ s₁, (∑ i₂ ∈ s₂, |a i₁ i₂ i₃| ^ 2) ^ (u₂ / 2)) ^ (qstar * θ₂ / u₂) := by
      have hm := finset_minkowski_two_over_u s₁ s₂ (fun i₁ i₂ => |a i₁ i₂ i₃|)
        (fun _ _ _ _ => abs_nonneg _) hu₂0 hu₂2
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg hB₂_nn) _) hm (by positivity : 0 ≤ qstar * θ₂ / u₂)
      rw [← Real.rpow_mul (Finset.sum_nonneg hB₂_nn)] at hpow
      have hexp : u₂ / 2 * (qstar * θ₂ / u₂) = qstar * θ₂ / 2 := by field_simp [hu₂0.ne']
      rw [hexp] at hpow
      exact hpow
    calc ∑ i₂ ∈ s₂, ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ qstar
        ≤ (∑ i₂ ∈ s₂, A₁ i₂) ^ (qstar * θ₁ / u₁) * (∑ i₂ ∈ s₂, B₂ i₂) ^ (qstar * θ₂ / 2) *
            (∑ i₂ ∈ s₂, C₃ i₂) ^ (qstar * θ₃ / u₃) := hhold2
      _ ≤ (∑ i₂ ∈ s₂, A₁ i₂) ^ (qstar * θ₁ / u₁) *
            (∑ i₁ ∈ s₁, (∑ i₂ ∈ s₂, |a i₁ i₂ i₃| ^ 2) ^ (u₂ / 2)) ^ (qstar * θ₂ / u₂) *
            (∑ i₂ ∈ s₂, C₃ i₂) ^ (qstar * θ₃ / u₃) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hmink2 (Real.rpow_nonneg (Finset.sum_nonneg hA₁_nn) _)
          · exact Real.rpow_nonneg (Finset.sum_nonneg hC₃_nn) _
  -- Step 3: Sum over i₃ using 3-way Hölder + Minkowski on the u₃ factor
  set P₁ : ι₃ → ℝ := fun i₃ => ∑ i₂ ∈ s₂, (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ 2) ^ (u₁ / 2)
  set P₂ : ι₃ → ℝ := fun i₃ => ∑ i₁ ∈ s₁, (∑ i₂ ∈ s₂, |a i₁ i₂ i₃| ^ 2) ^ (u₂ / 2)
  set P₃ : ι₃ → ℝ := fun i₃ => (∑ i₂ ∈ s₂, ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ u₃) ^ (2 / u₃)
  have hP₁_nn : ∀ i₃ ∈ s₃, 0 ≤ P₁ i₃ := fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hP₂_nn : ∀ i₃ ∈ s₃, 0 ≤ P₂ i₃ := fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hP₃_nn : ∀ i₃ ∈ s₃, 0 ≤ P₃ i₃ := fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have hstep3_pt : ∀ i₃ ∈ s₃,
      ∑ i₂ ∈ s₂, ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ qstar ≤
        (P₁ i₃) ^ (qstar * θ₁ / u₁) * (P₂ i₃) ^ (qstar * θ₂ / u₂) * (P₃ i₃) ^ (qstar * θ₃ / 2) := by
    intro i₃ hi₃
    have h2 := hstep2 i₃ hi₃
    have hP3 : (P₃ i₃) ^ (qstar * θ₃ / 2) =
        (∑ i₂ ∈ s₂, ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ u₃) ^ (qstar * θ₃ / u₃) := by
      dsimp only [P₃]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; field_simp [hu₃0.ne']
    rw [hP3]; exact h2
  have hhold3 := (Finset.sum_le_sum hstep3_pt).trans
    (finset_holder3 s₃ P₁ P₂ P₃ hP₁_nn hP₂_nn hP₃_nn
      (by positivity) (by positivity) (by positivity) h3sum)
  -- Apply Minkowski over (s₁ ×ˢ s₂) and s₃ to P₃
  have hmink3 :
      (∑ i₃ ∈ s₃, P₃ i₃) ^ (qstar * θ₃ / 2) ≤
        (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, (∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ 2) ^ (u₃ / 2)) ^ (qstar * θ₃ / u₃) := by
    have hm := finset_minkowski_two_over_u (s₁ ×ˢ s₂) s₃ (fun p i₃ => |a p.1 p.2 i₃|)
      (fun _ _ _ _ => abs_nonneg _) hu₃0 hu₃2
    have hprod_sum : ∀ i₃ ∈ s₃,
        ∑ p ∈ s₁ ×ˢ s₂, |a p.1 p.2 i₃| ^ u₃ = ∑ i₂ ∈ s₂, ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ u₃ := by
      intro i₃ _
      rw [Finset.sum_product, Finset.sum_comm]
    have hlhs_eq : ∑ i₃ ∈ s₃, (∑ p ∈ s₁ ×ˢ s₂, |a p.1 p.2 i₃| ^ u₃) ^ (2 / u₃) = ∑ i₃ ∈ s₃, P₃ i₃ :=
      Finset.sum_congr rfl fun i₃ hi₃ => by rw [hprod_sum i₃ hi₃]
    have hrhs_eq :
        ∑ p ∈ s₁ ×ˢ s₂, (∑ i₃ ∈ s₃, |a p.1 p.2 i₃| ^ 2) ^ (u₃ / 2) =
        ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, (∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ 2) ^ (u₃ / 2) :=
      Finset.sum_product _ _ _
    rw [hlhs_eq, hrhs_eq] at hm
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg hP₃_nn) _) hm
      (by positivity : 0 ≤ qstar * θ₃ / u₃)
    rw [← Real.rpow_mul (Finset.sum_nonneg hP₃_nn)] at hpow
    have hexp : u₃ / 2 * (qstar * θ₃ / u₃) = qstar * θ₃ / 2 := by field_simp [hu₃0.ne']
    rw [hexp] at hpow
    exact hpow
  -- Reorder sums to match target
  have hsum_reorder :
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ qstar =
      ∑ i₃ ∈ s₃, ∑ i₂ ∈ s₂, ∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ qstar := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hP1_comm : ∑ i₃ ∈ s₃, P₁ i₃ = ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ 2) ^ (u₁ / 2) :=
    Finset.sum_comm
  have hP2_comm : ∑ i₃ ∈ s₃, P₂ i₃ = ∑ i₁ ∈ s₁, ∑ i₃ ∈ s₃, (∑ i₂ ∈ s₂, |a i₁ i₂ i₃| ^ 2) ^ (u₂ / 2) :=
    Finset.sum_comm
  have hqpow :
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ qstar ≤
        (∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ 2) ^ (u₁ / 2)) ^ (qstar * θ₁ / u₁) *
        (∑ i₁ ∈ s₁, ∑ i₃ ∈ s₃, (∑ i₂ ∈ s₂, |a i₁ i₂ i₃| ^ 2) ^ (u₂ / 2)) ^ (qstar * θ₂ / u₂) *
        (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, (∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ 2) ^ (u₃ / 2)) ^ (qstar * θ₃ / u₃) := by
    rw [hsum_reorder, ← hP1_comm, ← hP2_comm]
    exact hhold3.trans (mul_le_mul_of_nonneg_left hmink3
      (mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg hP₁_nn) _)
        (Real.rpow_nonneg (Finset.sum_nonneg hP₂_nn) _)))
  -- Raise both sides to 1 / qstar
  have hfinal := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (abs_nonneg _) _)
    hqpow (one_div_pos.mpr hq).le
  set S₁ := ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ 2) ^ (u₁ / 2)
  set S₂ := ∑ i₁ ∈ s₁, ∑ i₃ ∈ s₃, (∑ i₂ ∈ s₂, |a i₁ i₂ i₃| ^ 2) ^ (u₂ / 2)
  set S₃ := ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, (∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ 2) ^ (u₃ / 2)
  have hS₁ : 0 ≤ S₁ := by rw [← hP1_comm]; exact Finset.sum_nonneg hP₁_nn
  have hS₂ : 0 ≤ S₂ := by rw [← hP2_comm]; exact Finset.sum_nonneg hP₂_nn
  have hS₃ : 0 ≤ S₃ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hrhs_eq :
      (S₁ ^ (qstar * θ₁ / u₁) * S₂ ^ (qstar * θ₂ / u₂) * S₃ ^ (qstar * θ₃ / u₃)) ^ (1 / qstar) =
        (S₁ ^ (1 / u₁)) ^ θ₁ * (S₂ ^ (1 / u₂)) ^ θ₂ * (S₃ ^ (1 / u₃)) ^ θ₃ := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hS₁ _) (Real.rpow_nonneg hS₂ _))
        (Real.rpow_nonneg hS₃ _),
      Real.mul_rpow (Real.rpow_nonneg hS₁ _) (Real.rpow_nonneg hS₂ _),
      ← Real.rpow_mul hS₁, ← Real.rpow_mul hS₂, ← Real.rpow_mul hS₃,
      ← Real.rpow_mul hS₁, ← Real.rpow_mul hS₂, ← Real.rpow_mul hS₃]
    have he1 : qstar * θ₁ / u₁ * (1 / qstar) = 1 / u₁ * θ₁ := by field_simp [hq.ne', hu₁0.ne']
    have he2 : qstar * θ₂ / u₂ * (1 / qstar) = 1 / u₂ * θ₂ := by field_simp [hq.ne', hu₂0.ne']
    have he3 : qstar * θ₃ / u₃ * (1 / qstar) = 1 / u₃ * θ₃ := by field_simp [hq.ne', hu₃0.ne']
    rw [he1, he2, he3]
  rw [hrhs_eq] at hfinal
  exact hfinal

/-! ### Section 2: Hypercube Fourier Analysis on `Cube n := Fin n → Bool` -/

/-- The `n`-dimensional Boolean hypercube `{-1, 1}^n`, represented as `Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} (if x i then 1 else -1)`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, if x i then (1 : ℝ) else -1

/-- Uniform expectation on `Cube n`. -/
noncomputable def expectation {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, f x

/-- Walsh–Fourier coefficient `f̂(S) = E_x[f(x) χ_S(x)]`. -/
noncomputable def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  expectation fun x => f x * chi S x

/-- `L^1` norm `‖f‖_1 = E_x[|f(x)|]`. -/
noncomputable def l1Norm {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  expectation fun x => |f x|

/-- `L^2` norm `‖f‖_2 = √(E_x[f(x)^2])`. -/
noncomputable def l2Norm {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  Real.sqrt (expectation fun x => (f x) ^ 2)

/-- `L^p` norm `‖f‖_p = (E_x[|f(x)|^p])^(1/p)` for `p > 0`. -/
noncomputable def lpNorm {n : ℕ} (p : ℝ) (f : Cube n → ℝ) : ℝ :=
  (expectation fun x => |f x| ^ p) ^ (1 / p)

/-- `L^∞` norm `‖f‖_∞ = max_x |f(x)|`. -/
noncomputable def linfNorm {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x => |f x|

/-- Bonami–Beckner noise operator `(T_ρ f)(x) = ∑_S ρ^|S| f̂(S) χ_S(x)`. -/
noncomputable def noiseOp {n : ℕ} (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff f S * chi S x

/-- Homogeneous degree-`r` part `f^{=r}(x) = ∑_{|S| = r} f̂(S) χ_S(x)`. -/
noncomputable def homogPart {n : ℕ} (r : ℕ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, fourierCoeff f S * chi S x

/-- Degree at most `D`: all Walsh–Fourier coefficients of degree `> D` vanish. -/
def degLe {n : ℕ} (D : ℕ) (f : Cube n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), D < S.card → fourierCoeff f S = 0

/-- Boolean-valued predicate `f(x) ∈ {-1, 1}`. -/
def isBoolean {n : ℕ} (f : Cube n → ℝ) : Prop :=
  ∀ x : Cube n, f x = 1 ∨ f x = -1

/-- Coordinate discrete derivative `D_i f(x) = (f(x^{i→1}) - f(x^{i→-1})) / 2`. -/
noncomputable def discreteDeriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  (f (Function.update x i true) - f (Function.update x i false)) / 2

/-- Coordinate influence `I_i(f) = ∑_{S ∋ i} f̂(S)^2`. -/
noncomputable def coordInfluenceF {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun S => i ∈ S), (fourierCoeff f S) ^ 2

/-- Total Fourier influence `I(f) = ∑_S |S| f̂(S)^2`. -/
noncomputable def totalInfluenceF {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2

/-- Fourier entropy `H(f) = ∑_S f̂(S)^2 log(1 / f̂(S)^2)` (in nats). -/
noncomputable def fourierEntropy {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2)

/-- Level-`r` exponents `p_r = 2r / (r + 1)`, `q_r = (2r + 1) / (r + 1)`, `τ_r = √(r / (r + 1))`. -/
noncomputable def pExp (r : ℕ) : ℝ := (2 * (r : ℝ)) / ((r : ℝ) + 1)
noncomputable def qExp (r : ℕ) : ℝ := (2 * (r : ℝ) + 1) / ((r : ℝ) + 1)
noncomputable def tauVal (r : ℕ) : ℝ := Real.sqrt ((r : ℝ) / ((r : ℝ) + 1))

/-- Level-`r` `ℓ^{q_r}` spectral sum `B_r(h)^{q_r} = ∑_{|S| = r} |ĥ(S)|^{q_r}`. -/
noncomputable def levelSumQ {n : ℕ} (r : ℕ) (h : Cube n → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, |fourierCoeff h S| ^ qExp r

/-- Level-`r` `ℓ^{p_r}` spectral norm `A_r(h) = (∑_{|S| = r} |ĥ(S)|^{p_r})^{1 / p_r}`. -/
noncomputable def levelNormP {n : ℕ} (r : ℕ) (h : Cube n → ℝ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, |fourierCoeff h S| ^ pExp r) ^ (1 / pExp r)

/-! #### Basic Hypercube Fourier Lemmas -/

lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : chi S x * chi S x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  cases x i <;> norm_num

lemma qExp_pos (r : ℕ) : 0 < qExp r := by unfold qExp; positivity
lemma tauVal_nonneg (r : ℕ) : 0 ≤ tauVal r := Real.sqrt_nonneg _
lemma levelSumQ_nonneg {n : ℕ} (r : ℕ) (h : Cube n → ℝ) : 0 ≤ levelSumQ r h :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∏ i ∈ S, (if x i then (1 : ℝ) else -1) =
      (∏ i ∈ S \ T, if x i then (1 : ℝ) else -1) * (∏ i ∈ S ∩ T, if x i then (1 : ℝ) else -1) := by
    rw [← Finset.prod_union (disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, (if x i then (1 : ℝ) else -1) =
      (∏ i ∈ T \ S, if x i then (1 : ℝ) else -1) * (∏ i ∈ S ∩ T, if x i then (1 : ℝ) else -1) := by
    rw [Finset.inter_comm, ← Finset.prod_union (disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  rw [h1, h2]
  have hsq : (∏ i ∈ S ∩ T, if x i then (1 : ℝ) else -1) *
      (∏ i ∈ S ∩ T, if x i then (1 : ℝ) else -1) = 1 := chi_sq (S ∩ T) x
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := rfl
  rw [hsd, Finset.prod_union (disjoint_sdiff_sdiff)]
  calc (∏ i ∈ S \ T, if x i then (1 : ℝ) else -1) * (∏ i ∈ S ∩ T, if x i then (1 : ℝ) else -1) *
        ((∏ i ∈ T \ S, if x i then (1 : ℝ) else -1) * (∏ i ∈ S ∩ T, if x i then (1 : ℝ) else -1))
      = (∏ i ∈ S \ T, if x i then (1 : ℝ) else -1) * (∏ i ∈ T \ S, if x i then (1 : ℝ) else -1) *
        ((∏ i ∈ S ∩ T, if x i then (1 : ℝ) else -1) * (∏ i ∈ S ∩ T, if x i then (1 : ℝ) else -1)) := by ring
    _ = _ := by rw [hsq, mul_one]

lemma expectation_const {n : ℕ} (c : ℝ) : expectation (n := n) (fun _ => c) = c := by
  unfold expectation
  simp [Fintype.card_bool, Fintype.card_fin]

lemma expectation_add {n : ℕ} (f g : Cube n → ℝ) :
    expectation (fun x => f x + g x) = expectation f + expectation g := by
  unfold expectation
  rw [Finset.sum_add_distrib, mul_add]

lemma expectation_smul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    expectation (fun x => c * f x) = c * expectation f := by
  unfold expectation
  rw [← Finset.mul_sum]; ring

lemma expectation_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cube n → ℝ) :
    expectation (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expectation (f i) := by
  unfold expectation
  rw [Finset.sum_comm, Finset.mul_sum]

lemma expectation_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectation f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

lemma expectation_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    expectation f ≤ expectation g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma expectation_chi {n : ℕ} (S : Finset (Fin n)) :
    expectation (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    have h1 : chi (∅ : Finset (Fin n)) = fun _ => 1 := by funext x; unfold chi; simp
    rw [if_pos rfl, h1, expectation_const]
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    unfold expectation
    have hsum0 : ∑ x : Cube n, chi S x = 0 := by
      -- Involution x ↦ Function.update x i (!x i) negates chi S x
      let flip : Cube n ≃ Cube n :=
        { toFun := fun x => Function.update x i (!x i)
          invFun := fun x => Function.update x i (!x i)
          left_inv := fun x => by
            funext j; by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          right_inv := fun x => by
            funext j; by_cases hji : j = i
            · subst hji; simp
            · simp [hji] }
      have hneg : ∀ x : Cube n, chi S (flip x) = -chi S x := by
        intro x
        unfold chi
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
        have hrest :
            ∏ j ∈ S.erase i, (if flip x j then (1 : ℝ) else -1) =
            ∏ j ∈ S.erase i, (if x j then (1 : ℝ) else -1) :=
          Finset.prod_congr rfl fun j hj => by
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [flip, hne]
        rw [hrest]
        have hhead : (if flip x i then (1 : ℝ) else -1) = -(if x i then (1 : ℝ) else -1) := by
          cases hx : x i <;> simp [flip, hx]
        rw [hhead]; ring
      have hsum_neg : ∑ x : Cube n, chi S x = ∑ x : Cube n, -chi S x := by
        calc ∑ x : Cube n, chi S x
            = ∑ x : Cube n, chi S (flip x) :=
              (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
          _ = ∑ x : Cube n, -chi S x := Finset.sum_congr rfl fun x _ => hneg x
      rw [Finset.sum_neg_distrib] at hsum_neg
      linarith
    rw [hsum0, mul_zero]

lemma chi_orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    expectation (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have h : (fun x => chi S x * chi T x) = chi (symmDiff S T) := funext (chi_mul_chi S T)
  simp only [h, expectation_chi, Finset.symmDiff_eq_empty]

lemma fourier_inversion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi S x := by
  unfold fourierCoeff expectation
  have hrew :
      ∑ S : Finset (Fin n), (((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * chi S y) * chi S x =
      ((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    calc ∑ S : Finset (Fin n), (((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * chi S y) * chi S x
        = ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), ∑ y : Cube n, f y * (chi S y * chi S x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun y _ => by ring
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, ∑ S : Finset (Fin n), f y * (chi S y * chi S x) := by
          rw [Finset.sum_comm]
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
          congr 1; refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]
  have hdelta : ∀ y : Cube n,
      ∑ S : Finset (Fin n), chi S y * chi S x = if y = x then (2 : ℝ) ^ n else 0 := by
    intro y
    have hprod : ∑ S : Finset (Fin n), chi S y * chi S x =
        ∏ i : Fin n, (1 + (if y i then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)) := by
      have h := Finset.prod_add (s := (Finset.univ : Finset (Fin n)))
        (f := fun _ => (1 : ℝ))
        (g := fun i => (if y i then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1))
      rw [h]
      have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
        ext S; simp
      rw [hpow]
      refine Finset.sum_nbij' (fun S => Finset.univ \ S) (fun S => Finset.univ \ S) ?_ ?_ ?_ ?_ ?_
      · intro S _; simp
      · intro S _; simp
      · intro S _; ext i; simp
      · intro S _; ext i; simp
      · intro S _
        have hcomp : Finset.univ \ (Finset.univ \ S) = S := by ext i; simp
        rw [hcomp, Finset.prod_const_one, one_mul, Finset.prod_mul_distrib]
        rfl
    rw [hprod]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl]
      have h2 : ∀ i : Fin n,
          1 + (if y i then (1 : ℝ) else -1) * (if y i then (1 : ℝ) else -1) = 2 := by
        intro i; cases y i <;> norm_num
      simp_rw [h2]; simp
    · rw [if_neg hyx]
      have hex : ∃ i : Fin n, y i ≠ x i := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (mem_univ i) ?_
      cases h1 : y i <;> cases h2 : x i <;> simp_all
  simp_rw [hdelta]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2]
  · intro y _ hyx; simp [hyx]
  · intro h; exact absurd (mem_univ x) h

lemma plancherel {n : ℕ} (f g : Cube n → ℝ) :
    expectation (fun x => f x * g x) = ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  have hrew : (fun x => f x * g x) =
      (fun x => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (fourierCoeff f S * fourierCoeff g T) * (chi S x * chi T x)) := by
    funext x
    conv_lhs => rw [fourier_inversion f x, fourier_inversion g x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hrew, expectation_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [expectation_sum]
  have hinner : ∀ T : Finset (Fin n),
      expectation (fun x => (fourierCoeff f S * fourierCoeff g T) * (chi S x * chi T x)) =
        if S = T then fourierCoeff f S * fourierCoeff g T else 0 := by
    intro T
    rw [expectation_smul, chi_orthogonality]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; rw [if_neg hTS.symm]
  · intro h; exact absurd (mem_univ S) h

lemma parseval {n : ℕ} (f : Cube n → ℝ) :
    expectation (fun x => (f x) ^ 2) = ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by
  have := plancherel f f
  simpa only [sq] using this

lemma fourierCoeff_linear_comb {n : ℕ} (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => ∑ T : Finset (Fin n), c T * chi T x) S = c S := by
  unfold fourierCoeff
  have hrew : (fun x => (∑ T : Finset (Fin n), c T * chi T x) * chi S x) =
      fun x => ∑ T : Finset (Fin n), c T * (chi T x * chi S x) := by
    funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ => by ring
  rw [hrew, expectation_sum]
  have hinner : ∀ T : Finset (Fin n),
      expectation (fun x => c T * (chi T x * chi S x)) = if T = S then c T else 0 := by
    intro T; rw [expectation_smul, chi_orthogonality]; split_ifs <;> ring
  simp_rw [hinner]
  simp

lemma fourierCoeff_noiseOp {n : ℕ} (ρ : ℝ) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (noiseOp ρ f) S = ρ ^ S.card * fourierCoeff f S := by
  unfold noiseOp
  exact fourierCoeff_linear_comb (fun T => ρ ^ T.card * fourierCoeff f T) S

lemma fourierCoeff_homogPart {n : ℕ} (r : ℕ) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (homogPart r f) S = if S.card = r then fourierCoeff f S else 0 := by
  have hrew : homogPart r f = fun x =>
      ∑ T : Finset (Fin n), (if T.card = r then fourierCoeff f T else 0) * chi T x := by
    funext x
    unfold homogPart
    symm
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = r) =
        (Finset.univ : Finset (Fin n)).powersetCard r := by
      ext T; simp [Finset.mem_powersetCard]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
  rw [hrew]
  exact fourierCoeff_linear_comb (fun T => if T.card = r then fourierCoeff f T else 0) S

lemma noiseOp_comp {n : ℕ} (ρ₁ ρ₂ : ℝ) (f : Cube n → ℝ) :
    noiseOp ρ₁ (noiseOp ρ₂ f) = noiseOp (ρ₁ * ρ₂) f := by
  funext x
  change ∑ S : Finset (Fin n), ρ₁ ^ S.card * fourierCoeff (noiseOp ρ₂ f) S * chi S x =
    ∑ S : Finset (Fin n), (ρ₁ * ρ₂) ^ S.card * fourierCoeff f S * chi S x
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_noiseOp, mul_pow]
  ring

lemma noiseOp_one {n : ℕ} (f : Cube n → ℝ) : noiseOp 1 f = f := by
  funext x
  unfold noiseOp
  simp only [one_pow, one_mul]
  exact (fourier_inversion f x).symm

lemma noiseOp_homogPart {n : ℕ} (ρ : ℝ) (r : ℕ) (f : Cube n → ℝ) :
    noiseOp ρ (homogPart r f) = fun x => ρ ^ r * homogPart r f x := by
  funext x
  unfold noiseOp homogPart
  rw [Finset.mul_sum]
  have hrew :
      ∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff (homogPart r f) S * chi S x =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ρ ^ r * (fourierCoeff f S * chi S x) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hcard : S.card = r := (Finset.mem_powersetCard.mp hS).2
      rw [fourierCoeff_homogPart, if_pos hcard, hcard]; ring
    · intro S _ hnot
      have hne : S.card ≠ r := fun h => hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
      rw [fourierCoeff_homogPart, if_neg hne, mul_zero, zero_mul]
  exact hrew

lemma lpNorm_nonneg {n : ℕ} (p : ℝ) (f : Cube n → ℝ) : 0 ≤ lpNorm p f :=
  Real.rpow_nonneg (expectation_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma l1Norm_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ l1Norm f :=
  expectation_nonneg fun _ => abs_nonneg _

lemma l2Norm_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

lemma linfNorm_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ linfNorm f := by
  unfold linfNorm
  have x0 : Cube n := fun _ => false
  exact (abs_nonneg (f x0)).trans (Finset.le_sup' (fun x => |f x|) (mem_univ x0))

lemma abs_le_linfNorm {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : |f x| ≤ linfNorm f :=
  Finset.le_sup' (fun y => |f y|) (mem_univ x)

lemma lpNorm_two_eq_l2Norm {n : ℕ} (f : Cube n → ℝ) : lpNorm 2 f = l2Norm f := by
  unfold lpNorm l2Norm
  rw [Real.sqrt_eq_rpow]
  congr 1
  unfold expectation
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only; rw [Real.rpow_two, sq_abs]

lemma lpNorm_smul {n : ℕ} {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (f : Cube n → ℝ) :
    lpNorm p (fun x => c * f x) = c * lpNorm p f := by
  unfold lpNorm
  have hrew : (fun x => |c * f x| ^ p) = fun x => c ^ p * |f x| ^ p := by
    funext x
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  rw [hrew, expectation_smul, Real.mul_rpow (Real.rpow_nonneg hc p)
    (expectation_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Hölder inequality for expectations on `Cube n`:
for `p, q > 1` with `1/p + 1/q = 1`, `E[f g] ≤ ‖f‖_p ‖g‖_q`. -/
lemma expectation_mul_le_lpNorm {n : ℕ} (f g : Cube n → ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1) :
    expectation (fun x => f x * g x) ≤ lpNorm p f * lpNorm q g := by
  have hstep1 : expectation (fun x => f x * g x) ≤ expectation (fun x => |f x| * |g x|) :=
    expectation_mono fun x => by
      calc f x * g x ≤ |f x * g x| := le_abs_self _
        _ = |f x| * |g x| := abs_mul _ _
  have hstep2 : expectation (fun x => |f x| * |g x|) ≤ lpNorm p f * lpNorm q g := by
    unfold lpNorm expectation
    have hrew : ∀ x : Cube n, |f x| * |g x| = (|f x| ^ p) ^ (1 / p) * (|g x| ^ q) ^ (1 / q) := by
      intro x
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hp.ne', mul_one_div_cancel hq.ne', Real.rpow_one, Real.rpow_one]
    simp_rw [hrew]
    have hhold := finset_holder2 Finset.univ (fun x => |f x| ^ p) (fun x => |g x| ^ q)
      (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
      (one_div_pos.mpr hp) (one_div_pos.mpr hq) hpq
    have h2n_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
    rw [Real.mul_rpow h2n_nn (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow h2n_nn (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _)]
    have h2pow : (((2 : ℝ) ^ n)⁻¹) ^ (1 / p) * (((2 : ℝ) ^ n)⁻¹) ^ (1 / q) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹), hpq, Real.rpow_one]
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, (|f x| ^ p) ^ (1 / p) * (|g x| ^ q) ^ (1 / q)
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((∑ x : Cube n, |f x| ^ p) ^ (1 / p) *
            (∑ x : Cube n, |g x| ^ q) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hhold h2n_nn
      _ = ((((2 : ℝ) ^ n)⁻¹) ^ (1 / p) * (((2 : ℝ) ^ n)⁻¹) ^ (1 / q)) *
            ((∑ x : Cube n, |f x| ^ p) ^ (1 / p) * (∑ x : Cube n, |g x| ^ q) ^ (1 / q)) := by rw [h2pow]
      _ = (((2 : ℝ) ^ n)⁻¹ ^ (1 / p) * (∑ x : Cube n, |f x| ^ p) ^ (1 / p)) *
            (((2 : ℝ) ^ n)⁻¹ ^ (1 / q) * (∑ x : Cube n, |g x| ^ q) ^ (1 / q)) := by ring
  exact hstep1.trans hstep2

/-- Discrete derivative Fourier formula: `widehat{D_i f}(T) = if i ∈ T then 0 else f̂(insert i T)`. -/
lemma fourierCoeff_discreteDeriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (discreteDeriv i f) T = if i ∈ T then 0 else fourierCoeff f (insert i T) := by
  have hpoint : ∀ x : Cube n,
      discreteDeriv i f x =
        ∑ S : Finset (Fin n), if i ∈ S then fourierCoeff f S * chi (S.erase i) x else 0 := by
    intro x
    unfold discreteDeriv
    conv_lhs => rw [fourier_inversion f (Function.update x i true),
      fourier_inversion f (Function.update x i false)]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hiS : i ∈ S
    · rw [if_pos hiS]
      have hchi_t : chi S (Function.update x i true) = chi (S.erase i) x := by
        unfold chi
        rw [← Finset.mul_prod_erase S _ hiS, Function.update_self, if_pos rfl, one_mul]
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      have hchi_f : chi S (Function.update x i false) = -chi (S.erase i) x := by
        unfold chi
        rw [← Finset.mul_prod_erase S _ hiS, Function.update_self]
        simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [hchi_t, hchi_f]; ring
    · rw [if_neg hiS]
      have hchi_eq : chi S (Function.update x i true) = chi S (Function.update x i false) := by
        unfold chi
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := fun h => hiS (h ▸ hj)
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      rw [hchi_eq]; ring
  have hrew : discreteDeriv i f = fun x =>
      ∑ U : Finset (Fin n), (if i ∈ U then 0 else fourierCoeff f (insert i U)) * chi U x := by
    funext x
    rw [hpoint x]
    rw [← Finset.sum_filter]
    symm
    have hfilt :
        ∑ U : Finset (Fin n), (if i ∈ U then 0 else fourierCoeff f (insert i U)) * chi U x =
        ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => i ∉ U),
          fourierCoeff f (insert i U) * chi U x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_nbij' (fun U => insert i U) (fun S => S.erase i) ?_ ?_ ?_ ?_ ?_
    · intro U _; simp
    · intro S _; simp
    · intro U hU; exact erase_insert (mem_filter.mp hU).2
    · intro S hS; exact insert_erase (mem_filter.mp hS).2
    · intro U hU
      rw [erase_insert (mem_filter.mp hU).2]
  rw [hrew]
  exact fourierCoeff_linear_comb (fun U => if i ∈ U then 0 else fourierCoeff f (insert i U)) T

lemma degLe_discreteDeriv {n D : ℕ} (i : Fin n) {f : Cube n → ℝ} (hdeg : degLe D f) :
    degLe (D - 1) (discreteDeriv i f) := by
  intro T hT
  rw [fourierCoeff_discreteDeriv]
  split_ifs with hiT
  · rfl
  · apply hdeg (insert i T)
    rw [Finset.card_insert_of_notMem hiT]
    omega

lemma linfNorm_discreteDeriv_le_one {n : ℕ} (i : Fin n) {f : Cube n → ℝ} (hb : isBoolean f) :
    linfNorm (discreteDeriv i f) ≤ 1 := by
  unfold linfNorm
  rw [Finset.sup'_le_iff]
  intro x _
  unfold discreteDeriv
  rcases hb (Function.update x i true) with h1 | h1 <;>
    rcases hb (Function.update x i false) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

lemma l1Norm_discreteDeriv_eq_influence {n : ℕ} (i : Fin n) {f : Cube n → ℝ} (hb : isBoolean f) :
    l1Norm (discreteDeriv i f) = coordInfluenceF f i := by
  have habs_eq_sq : ∀ x : Cube n, |discreteDeriv i f x| = (discreteDeriv i f x) ^ 2 := by
    intro x
    unfold discreteDeriv
    rcases hb (Function.update x i true) with h1 | h1 <;>
      rcases hb (Function.update x i false) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  unfold l1Norm
  simp_rw [habs_eq_sq]
  rw [parseval]
  unfold coordInfluenceF
  have h1 :
      ∑ T : Finset (Fin n), (fourierCoeff (discreteDeriv i f) T) ^ 2 =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => i ∉ T),
        (fourierCoeff f (insert i T)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [fourierCoeff_discreteDeriv]
    split_ifs <;> simp
  rw [h1]
  refine Finset.sum_nbij' (fun T => insert i T) (fun S => S.erase i) ?_ ?_ ?_ ?_ ?_
  · intro T _; simp
  · intro S _; simp
  · intro T hT; exact erase_insert (mem_filter.mp hT).2
  · intro S hS; exact insert_erase (mem_filter.mp hS).2
  · intro _ _; rfl

lemma sum_coordInfluenceF {n : ℕ} (f : Cube n → ℝ) :
    ∑ i : Fin n, coordInfluenceF f i = totalInfluenceF f := by
  unfold coordInfluenceF totalInfluenceF
  have h1 : ∀ i : Fin n,
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun S => i ∈ S), (fourierCoeff f S) ^ 2 =
      ∑ S : Finset (Fin n), if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by
    intro i
    rw [Finset.sum_filter]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext S; simp
    rw [hpow]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-! ### Section 3: Bipartition Sections & External Hypothesis Records (0 `axiom`s) -/

/-- Merge `x : Cube I.card` and `y : Cube (Finset.univ \ I).card` into `Cube n`. -/
def mergeBipart {n : ℕ} (I : Finset (Fin n))
    (x : Cube I.card) (y : Cube (Finset.univ \ I).card) (j : Fin n) : Bool :=
  if hj : j ∈ I then
    x ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩)
  else
    y (((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩)

/-- Equivalence `Cube n ≃ Cube I.card × Cube (univ \ I).card`. -/
def bipartEquiv {n : ℕ} (I : Finset (Fin n)) :
    Cube n ≃ Cube I.card × Cube (Finset.univ \ I).card where
  toFun z :=
    (fun t => z ((I.orderIsoOfFin rfl) t).1,
     fun s => z (((Finset.univ \ I).orderIsoOfFin rfl) s).1)
  invFun p := mergeBipart I p.1 p.2
  left_inv z := by
    funext j
    dsimp only [mergeBipart]
    split_ifs with hj
    · exact congrArg (fun a : {k // k ∈ I} => z a.1) ((I.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
    · exact congrArg (fun a : {k // k ∈ Finset.univ \ I} => z a.1)
        (((Finset.univ \ I).orderIsoOfFin rfl).apply_symm_apply ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩)
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext t
    · simp only [mergeBipart, Finset.coe_mem, ↓reduceDIte]
      exact congrArg x ((I.orderIsoOfFin rfl).symm_apply_apply t)
    · have hnot : (((Finset.univ \ I).orderIsoOfFin rfl) t).1 ∉ I :=
        (mem_sdiff.mp (((Finset.univ \ I).orderIsoOfFin rfl) t).2).2
      simp only [mergeBipart, hnot, ↓reduceDIte]
      exact congrArg y (((Finset.univ \ I).orderIsoOfFin rfl).symm_apply_apply t)

/-- Embed a subset `A : Finset (Fin I.card)` back into `I ⊆ Fin n`. -/
def liftSubset {n : ℕ} (I : Finset (Fin n)) (A : Finset (Fin I.card)) : Finset (Fin n) :=
  A.image fun t => ((I.orderIsoOfFin rfl) t).1

lemma liftSubset_card {n : ℕ} (I : Finset (Fin n)) (A : Finset (Fin I.card)) :
    (liftSubset I A).card = A.card := by
  unfold liftSubset
  rw [Finset.card_image_of_injective]
  intro t₁ t₂ h
  exact (I.orderIsoOfFin rfl).injective (Subtype.ext h)

lemma liftSubset_subset {n : ℕ} (I : Finset (Fin n)) (A : Finset (Fin I.card)) :
    liftSubset I A ⊆ I := by
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩
  exact ((I.orderIsoOfFin rfl) t).2

lemma liftSubset_bijective_powersetCard {n : ℕ} (I : Finset (Fin n)) (s : ℕ) :
    ((Finset.univ : Finset (Fin I.card)).powersetCard s).image (liftSubset I) =
      I.powersetCard s := by
  ext S
  simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨A, hAcard, rfl⟩
    exact ⟨liftSubset_subset I A, by rw [liftSubset_card, hAcard]⟩
  · rintro ⟨hSI, hScard⟩
    refine ⟨Finset.univ.filter (fun t => ((I.orderIsoOfFin rfl) t).1 ∈ S), ?_, ?_⟩
    · have hcard : (Finset.univ.filter (fun t : Fin I.card => ((I.orderIsoOfFin rfl) t).1 ∈ S)).card = S.card := by
        refine Finset.card_bij (fun t _ => ((I.orderIsoOfFin rfl) t).1) ?_ ?_ ?_
        · intro t ht; exact (mem_filter.mp ht).2
        · intro t₁ _ t₂ _ h; exact (I.orderIsoOfFin rfl).injective (Subtype.ext h)
        · intro j hj
          refine ⟨(I.orderIsoOfFin rfl).symm ⟨j, hSI hj⟩, ?_, ?_⟩
          · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
            have heq : ((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm ⟨j, hSI hj⟩)).1 = j :=
              congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨j, hSI hj⟩)
            rw [heq]; exact hj
          · exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨j, hSI hj⟩)
      rw [hcard, hScard]
    · ext j
      simp only [liftSubset, Finset.mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hj
        refine ⟨(I.orderIsoOfFin rfl).symm ⟨j, hSI hj⟩, ?_, ?_⟩
        · have := congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨j, hSI hj⟩)
          simpa [this] using hj
        · exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨j, hSI hj⟩)

/-- Product of Walsh characters across a bipartition `(I, univ \ I)`. -/
lemma chi_mergeBipart {n : ℕ} (I : Finset (Fin n))
    (A : Finset (Fin I.card)) (B : Finset (Fin (Finset.univ \ I).card))
    (x : Cube I.card) (y : Cube (Finset.univ \ I).card) :
    chi (liftSubset I A ∪ liftSubset (Finset.univ \ I) B) (mergeBipart I x y) =
      chi A x * chi B y := by
  have hdisj : Disjoint (liftSubset I A) (liftSubset (Finset.univ \ I) B) :=
    Disjoint.mono (liftSubset_subset I A) (liftSubset_subset (Finset.univ \ I) B)
      disjoint_sdiff_self_right
  unfold chi
  rw [Finset.prod_union hdisj]
  congr 1
  · unfold liftSubset
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun t _ => ?_
      have hm : ((I.orderIsoOfFin rfl) t).1 ∈ I := ((I.orderIsoOfFin rfl) t).2
      simp only [mergeBipart, hm, ↓reduceDIte]
      have hsym : (I.orderIsoOfFin rfl).symm ⟨((I.orderIsoOfFin rfl) t).1, hm⟩ = t :=
        (I.orderIsoOfFin rfl).symm_apply_apply t
      rw [hsym]
    · intro t₁ _ t₂ _ h; exact (I.orderIsoOfFin rfl).injective (Subtype.ext h)
  · unfold liftSubset
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun t _ => ?_
      have hm : (((Finset.univ \ I).orderIsoOfFin rfl) t).1 ∉ I :=
        (mem_sdiff.mp (((Finset.univ \ I).orderIsoOfFin rfl) t).2).2
      simp only [mergeBipart, hm, ↓reduceDIte]
      have hsym : ((Finset.univ \ I).orderIsoOfFin rfl).symm
          ⟨(((Finset.univ \ I).orderIsoOfFin rfl) t).1,
            mem_sdiff.mpr ⟨mem_univ _, hm⟩⟩ = t :=
        ((Finset.univ \ I).orderIsoOfFin rfl).symm_apply_apply t
      rw [hsym]
    · intro t₁ _ t₂ _ h; exact ((Finset.univ \ I).orderIsoOfFin rfl).injective (Subtype.ext h)

/-- Fubini expectation across a bipartition `(I, univ \ I)`. -/
lemma expectation_bipart {n : ℕ} (I : Finset (Fin n)) (f : Cube n → ℝ) :
    expectation f = expectation (fun y : Cube (Finset.univ \ I).card =>
      expectation (fun x : Cube I.card => f (mergeBipart I x y))) := by
  unfold expectation
  have hcard : I.card + (Finset.univ \ I).card = n := by
    rw [Finset.card_sdiff_of_subset (subset_univ I), Finset.card_fin]
    have hle : I.card ≤ n := by simpa using Finset.card_le_univ I
    omega
  have hpow : (2 : ℝ) ^ (Finset.univ \ I).card * (2 : ℝ) ^ I.card = (2 : ℝ) ^ n := by
    rw [← pow_add, add_comm, hcard]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, hpow]
  congr 1
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (bipartEquiv I).symm _ _ fun _ => rfl).symm

/-- Fourier coefficient of the section `y ↦ ĥ(·, y)(A)` at mode `B` equals `ĥ(lift A ∪ lift B)`. -/
lemma fourierCoeff_section_fourierCoeff {n : ℕ} (I : Finset (Fin n)) (h : Cube n → ℝ)
    (A : Finset (Fin I.card)) (B : Finset (Fin (Finset.univ \ I).card)) :
    fourierCoeff (fun y : Cube (Finset.univ \ I).card =>
      fourierCoeff (fun x : Cube I.card => h (mergeBipart I x y)) A) B =
      fourierCoeff h (liftSubset I A ∪ liftSubset (Finset.univ \ I) B) := by
  unfold fourierCoeff
  rw [expectation_bipart I]
  congr 1; funext y
  dsimp only
  rw [mul_comm, ← expectation_smul]
  congr 1; funext x
  rw [chi_mergeBipart]
  ring

/-- Degree bound is preserved under restricting to any section `h(·, y)`. -/
lemma degLe_section {n D : ℕ} (I : Finset (Fin n)) {h : Cube n → ℝ} (hdeg : degLe D h)
    (y : Cube (Finset.univ \ I).card) :
    degLe D (fun x : Cube I.card => h (mergeBipart I x y)) := by
  intro A hA
  set G : Cube (Finset.univ \ I).card → ℝ :=
    fun y' => fourierCoeff (fun x : Cube I.card => h (mergeBipart I x y')) A
  change G y = 0
  rw [fourier_inversion G y]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [fourierCoeff_section_fourierCoeff]
  have hdisj : Disjoint (liftSubset I A) (liftSubset (Finset.univ \ I) B) :=
    Disjoint.mono (liftSubset_subset I A) (liftSubset_subset (Finset.univ \ I) B)
      disjoint_sdiff_self_right
  have hgt : D < (liftSubset I A ∪ liftSubset (Finset.univ \ I) B).card := by
    rw [Finset.card_union_of_disjoint hdisj, liftSubset_card, liftSubset_card]
    omega
  rw [hdeg _ hgt, zero_mul]

/-- `L^∞` norm does not increase under restricting to a section `h(·, y)`. -/
lemma linfNorm_section_le {n : ℕ} (I : Finset (Fin n)) (h : Cube n → ℝ)
    (y : Cube (Finset.univ \ I).card) :
    linfNorm (fun x : Cube I.card => h (mergeBipart I x y)) ≤ linfNorm h := by
  unfold linfNorm
  rw [Finset.sup'_le_iff]
  intro x _
  exact abs_le_linfNorm h (mergeBipart I x y)

/-! #### Explicit External Hypothesis Structures (Zero `axiom` Declarations) -/

/-- **Bonami–Beckner Hypercontractivity** on the Boolean hypercube `{-1, 1}^n`
(Bonami 1970, *Ann. Inst. Fourier* 20(2):335–402; Beckner 1975, *Ann. of Math.* 102(1):159–182;
O'Donnell, *Analysis of Boolean Functions*, Ch. 9). -/
structure HypercontractivityHyp : Prop where
  contract_to_two :
    ∀ {n : ℕ} (F : Cube n → ℝ) {p : ℝ}, 1 < p → p ≤ 2 →
      l2Norm (noiseOp (Real.sqrt (p - 1)) F) ≤ lpNorm p F
  contract_from_two :
    ∀ {n : ℕ} (F : Cube n → ℝ) {p' : ℝ}, 2 ≤ p' →
      lpNorm p' (noiseOp ((p' - 1) ^ (-(1 / 2 : ℝ))) F) ≤ l2Norm F

/-- **Fixed-Level Non-Homogeneous Boolean Bohnenblust–Hille Inequality**
of Barbosa–Núñez-Alarcón–Pellegrino–Raposo Jr. (`arXiv:2610.15363v1`, Oct 11, 2026),
**Section 3.2, eq. (3.30)** (`q = 2`, `W_2(r) = r (1 + log r)`, `A_2 = 1`),
retaining the exact level-`r` exponent `p_r = 2r / (r + 1)` for every `1 ≤ r ≤ D`. -/
structure BooleanBohnenblustHilleHyp (D : ℕ) (B_D : ℝ) : Prop where
  one_le : 1 ≤ B_D
  bound :
    ∀ {n : ℕ} (h : Cube n → ℝ), degLe D h → ∀ r : ℕ, 1 ≤ r → r ≤ D →
      levelNormP r h ≤ B_D * linfNorm h

/-! ### Section 4: Line 1 (Uniform Finiteness & Base-Level `L^2` Bound) -/

/-- Line 1a: For any degree-`≤ D` (`D ≥ 1`) polynomial `h` on `Cube n`,
`‖h‖_2 ≤ 3 ^ D * ‖h‖_1` (via `(4, 2)` hypercontractivity and Hölder). -/
lemma l2Norm_le_three_pow_l1Norm (hhyp : HypercontractivityHyp)
    {n D : ℕ} (h : Cube n → ℝ) (hdeg : degLe D h) :
    l2Norm h ≤ (3 : ℝ) ^ D * l1Norm h := by
  -- ‖h‖_4 ≤ ‖T_{√3} h‖_2 ≤ 3^{D/2} ‖h‖_2
  have h4 : lpNorm 4 h ≤ (3 : ℝ) ^ ((D : ℝ) / 2) * l2Norm h := by
    have hcomp : noiseOp ((4 - 1 : ℝ) ^ (-(1 / 2 : ℝ))) (noiseOp (Real.sqrt 3) h) = h := by
      rw [noiseOp_comp]
      have hprod : ((4 - 1 : ℝ) ^ (-(1 / 2 : ℝ))) * Real.sqrt 3 = 1 := by
        rw [show (4 - 1 : ℝ) = 3 by norm_num, Real.sqrt_eq_rpow,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        norm_num
      rw [hprod, noiseOp_one]
    have hhc := hhyp.contract_from_two (noiseOp (Real.sqrt 3) h) (p' := 4) (by norm_num)
    rw [hcomp] at hhc
    have hT2 : l2Norm (noiseOp (Real.sqrt 3) h) ≤ (3 : ℝ) ^ ((D : ℝ) / 2) * l2Norm h := by
      unfold l2Norm
      rw [parseval, parseval]
      have hsq : ∑ S : Finset (Fin n), (fourierCoeff (noiseOp (Real.sqrt 3) h) S) ^ 2 ≤
          (3 : ℝ) ^ D * ∑ S : Finset (Fin n), (fourierCoeff h S) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S _ => ?_
        rw [fourierCoeff_noiseOp, mul_pow]
        by_cases hSD : S.card ≤ D
        · have hpow : (Real.sqrt 3 ^ S.card) ^ 2 = (3 : ℝ) ^ S.card := by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
          rw [hpow]
          have hle : (3 : ℝ) ^ S.card ≤ (3 : ℝ) ^ D :=
            pow_le_pow_right₀ (by norm_num) hSD
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        · push Not at hSD
          rw [hdeg S hSD]; simp
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (by positivity)] at hsqrt
      have h3 : Real.sqrt ((3 : ℝ) ^ D) = (3 : ℝ) ^ ((D : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1; ring
      rw [h3] at hsqrt
      exact hsqrt
    exact hhc.trans hT2
  -- Hölder: ‖h‖_2^2 = E[|h|^{2/3} |h|^{4/3}] ≤ ‖h‖_1^{2/3} ‖h‖_4^{4/3}
  have hholder : (l2Norm h) ^ 2 ≤ (l1Norm h) ^ (2 / 3 : ℝ) * (lpNorm 4 h) ^ (4 / 3 : ℝ) := by
    have h2sq : (l2Norm h) ^ 2 = expectation (fun x => |h x| ^ (2 / 3 : ℝ) * |h x| ^ (4 / 3 : ℝ)) := by
      unfold l2Norm
      rw [Real.sq_sqrt (expectation_nonneg fun _ => sq_nonneg _)]
      congr 1; funext x
      rw [← Real.rpow_add' (abs_nonneg _), show (2 / 3 : ℝ) + 4 / 3 = 2 by norm_num, Real.rpow_two, sq_abs]
      norm_num
    rw [h2sq]
    have hm := expectation_mul_le_lpNorm (fun x => |h x| ^ (2 / 3 : ℝ)) (fun x => |h x| ^ (4 / 3 : ℝ))
      (p := 3 / 2) (q := 3) (by norm_num) (by norm_num) (by norm_num)
    have hp1 : lpNorm (3 / 2) (fun x => |h x| ^ (2 / 3 : ℝ)) = (l1Norm h) ^ (2 / 3 : ℝ) := by
      unfold lpNorm l1Norm
      have hrew : (fun x => |(|h x| ^ (2 / 3 : ℝ))| ^ (3 / 2 : ℝ)) = fun x => |h x| := by
        funext x
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      rw [hrew]; norm_num
    have hp2 : lpNorm 3 (fun x => |h x| ^ (4 / 3 : ℝ)) = (lpNorm 4 h) ^ (4 / 3 : ℝ) := by
      unfold lpNorm
      have hrew : (fun x => |(|h x| ^ (4 / 3 : ℝ))| ^ (3 : ℝ)) = fun x => |h x| ^ (4 : ℝ) := by
        funext x
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      rw [hrew, ← Real.rpow_mul (expectation_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      norm_num
    rw [hp1, hp2] at hm
    exact hm
  -- Combine hholder and h4
  rcases eq_or_lt_of_le (l2Norm_nonneg h) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by positivity) (l1Norm_nonneg h)
  · have h4pow : (lpNorm 4 h) ^ (4 / 3 : ℝ) ≤
        ((3 : ℝ) ^ ((D : ℝ) / 2) * l2Norm h) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (lpNorm_nonneg 4 h) h4 (by norm_num)
    rw [Real.mul_rpow (by positivity) (l2Norm_nonneg h),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h4pow
    have hcomb : (l2Norm h) ^ 2 ≤
        (l1Norm h) ^ (2 / 3 : ℝ) * ((3 : ℝ) ^ (2 * (D : ℝ) / 3) * (l2Norm h) ^ (4 / 3 : ℝ)) := by
      have hexp : (D : ℝ) / 2 * (4 / 3) = 2 * (D : ℝ) / 3 := by ring
      rw [hexp] at h4pow
      exact hholder.trans (mul_le_mul_of_nonneg_left h4pow (Real.rpow_nonneg (l1Norm_nonneg h) _))
    -- Divide by (l2Norm h)^(4/3) > 0, leaving (l2Norm h)^(2/3) ≤ (3^D * l1Norm h)^(2/3)
    have hdiv : (l2Norm h) ^ (2 / 3 : ℝ) ≤ ((3 : ℝ) ^ D * l1Norm h) ^ (2 / 3 : ℝ) := by
      have hl43_pos : 0 < (l2Norm h) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hpos _
      have hmul_eq : (l2Norm h) ^ (2 / 3 : ℝ) * (l2Norm h) ^ (4 / 3 : ℝ) = (l2Norm h) ^ 2 := by
        rw [← Real.rpow_add hpos, show (2 / 3 : ℝ) + 4 / 3 = 2 by norm_num, Real.rpow_two]
      have hrhs_eq : ((3 : ℝ) ^ D * l1Norm h) ^ (2 / 3 : ℝ) =
          (l1Norm h) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (2 * (D : ℝ) / 3) := by
        rw [Real.mul_rpow (by positivity) (l1Norm_nonneg h), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        have : (D : ℝ) * (2 / 3) = 2 * (D : ℝ) / 3 := by ring
        rw [this]; ring
      rw [hrhs_eq]
      nlinarith [hl43_pos, hmul_eq, hcomb]
    -- Raise to 3/2
    have h32 := Real.rpow_le_rpow (Real.rpow_nonneg (l2Norm_nonneg h) _) hdiv (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul (l2Norm_nonneg h), ← Real.rpow_mul (mul_nonneg (by positivity) (l1Norm_nonneg h))] at h32
    simpa only [show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one] using h32

/-- Line 1b: For every `D ≥ 1`, every `degLe D h`, and every `1 ≤ r ≤ D`,
`‖h^{=r}‖_2 ≤ 9 * D^(r/2) * ‖h‖_1`. -/
lemma l2Norm_homogPart_le (hhyp : HypercontractivityHyp)
    {n D r : ℕ} (hD : 1 ≤ D) (h : Cube n → ℝ) (hdeg : degLe D h) :
    l2Norm (homogPart r h) ≤ 9 * (D : ℝ) ^ ((r : ℝ) / 2) * l1Norm h := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  set p : ℝ := 1 + 1 / (D : ℝ)
  set p' : ℝ := (D : ℝ) + 1
  have hp_pos : 0 < p := by positivity
  have hp'_ge2 : 2 ≤ p' := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hpq : 1 / p + 1 / p' = 1 := by
    dsimp only [p, p']
    have hD1 : (D : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hD_pos.ne', hD1]
  -- Log-convexity: ‖h‖_p ≤ ‖h‖_1^{1 - 2/(D+1)} ‖h‖_2^{2/(D+1)} ≤ 9 ‖h‖_1
  have hlp : lpNorm p h ≤ 9 * l1Norm h := by
    have hθ1 : 0 < (D - 1 : ℝ) / (D + 1) → True := fun _ => trivial
    -- Handle D = 1 separately (p = 2, so ‖h‖_2 ≤ 3^1 ‖h‖_1 ≤ 9 ‖h‖_1)
    by_cases hD1 : D = 1
    · subst hD1
      have hp2 : p = 2 := by dsimp only [p]; norm_num
      rw [hp2, lpNorm_two_eq_l2Norm]
      have h21 := l2Norm_le_three_pow_l1Norm hhyp h hdeg
      have hl1 := l1Norm_nonneg h
      norm_num at h21; linarith
    · have hD2 : 2 ≤ D := by omega
      have hDm1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
        linarith
      set α : ℝ := ((D : ℝ) - 1) / (D : ℝ)
      set β : ℝ := 1 / (D : ℝ)
      -- Wait: |h|^p = |h|^{1 - 1/D} * |h|^{2/D} -> with exponents a = (D-1)/(D+1), b = 2/(D+1)?
      -- Check: (D-1)/D * 1 + (1/D) * 2 = (D + 1) / D = p!
      have hab : α + β = 1 := by dsimp only [α, β]; field_simp [hD_pos.ne']; ring
      have hexp_p : α * 1 + β * 2 = p := by dsimp only [α, β, p]; field_simp [hD_pos.ne']; ring
      have hhold : expectation (fun x => |h x| ^ p) ≤
          (l1Norm h) ^ α * (expectation (fun x => (h x) ^ 2)) ^ β := by
        have hrew : ∀ x : Cube n, |h x| ^ p = (|h x|) ^ α * ((h x) ^ 2) ^ β := by
          intro x
          rw [← sq_abs (h x), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
            ← Real.rpow_add' (abs_nonneg _)]
          · congr 1; linarith [hexp_p]
          · positivity
        unfold l1Norm expectation
        simp_rw [hrew]
        have hh := finset_holder2 Finset.univ (fun x => |h x|) (fun x => (h x) ^ 2)
          (fun _ _ => abs_nonneg _) (fun _ _ => sq_nonneg _) (by positivity) (by positivity) hab
        have h2n_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
        rw [Real.mul_rpow h2n_nn (Finset.sum_nonneg fun _ _ => abs_nonneg _),
          Real.mul_rpow h2n_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have h2pow : (((2 : ℝ) ^ n)⁻¹) ^ α * (((2 : ℝ) ^ n)⁻¹) ^ β = ((2 : ℝ) ^ n)⁻¹ := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹), hab, Real.rpow_one]
        calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, |h x| ^ α * ((h x) ^ 2) ^ β
            ≤ ((2 : ℝ) ^ n)⁻¹ * ((∑ x : Cube n, |h x|) ^ α * (∑ x : Cube n, (h x) ^ 2) ^ β) :=
              mul_le_mul_of_nonneg_left hh h2n_nn
          _ = ((((2 : ℝ) ^ n)⁻¹) ^ α * (((2 : ℝ) ^ n)⁻¹) ^ β) *
                ((∑ x : Cube n, |h x|) ^ α * (∑ x : Cube n, (h x) ^ 2) ^ β) := by rw [h2pow]
          _ = (((2 : ℝ) ^ n)⁻¹ ^ α * (∑ x : Cube n, |h x|) ^ α) *
                (((2 : ℝ) ^ n)⁻¹ ^ β * (∑ x : Cube n, (h x) ^ 2) ^ β) := by ring
      have hpow_inv := Real.rpow_le_rpow
        (expectation_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        hhold (one_div_pos.mpr hp_pos).le
      rw [Real.mul_rpow (Real.rpow_nonneg (l1Norm_nonneg h) _)
          (Real.rpow_nonneg (expectation_nonneg fun _ => sq_nonneg _) _),
        ← Real.rpow_mul (l1Norm_nonneg h),
        ← Real.rpow_mul (expectation_nonneg fun _ => sq_nonneg _)] at hpow_inv
      have hl2_sq : expectation (fun x => (h x) ^ 2) = (l2Norm h) ^ 2 :=
        (Real.sq_sqrt (expectation_nonneg fun _ => sq_nonneg _)).symm
      rw [hl2_sq, ← Real.rpow_two, ← Real.rpow_mul (l2Norm_nonneg h)] at hpow_inv
      have h21 := l2Norm_le_three_pow_l1Norm hhyp h hdeg
      have h2pow_le := Real.rpow_le_rpow (l2Norm_nonneg h) h21 (by positivity : 0 ≤ 2 * (β * (1 / p)))
      rw [Real.mul_rpow (by positivity) (l1Norm_nonneg h), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h2pow_le
      have hexp_sum : α * (1 / p) + 2 * (β * (1 / p)) = 1 := by
        dsimp only [α, β, p]
        have hD1ne : (D : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hD_pos.ne', hD1ne]; ring
      have h3exp : (D : ℝ) * (2 * (β * (1 / p))) ≤ 2 := by
        dsimp only [β, p]
        have hD1pos : (0 : ℝ) < (D : ℝ) + 1 := by linarith
        have hrew : (D : ℝ) * (2 * (1 / (D : ℝ) * (1 / (1 + 1 / (D : ℝ))))) =
            2 * (D : ℝ) / ((D : ℝ) + 1) := by field_simp [hD_pos.ne', hD1pos.ne']
        rw [hrew, div_le_iff₀ hD1pos]; linarith
      have h3le9 : (3 : ℝ) ^ ((D : ℝ) * (2 * (β * (1 / p)))) ≤ 9 := by
        calc (3 : ℝ) ^ ((D : ℝ) * (2 * (β * (1 / p))))
            ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3exp
          _ = 9 := by norm_num
      calc lpNorm p h
          ≤ (l1Norm h) ^ (α * (1 / p)) * (l2Norm h) ^ (2 * (β * (1 / p))) := hpow_inv
        _ ≤ (l1Norm h) ^ (α * (1 / p)) *
              ((3 : ℝ) ^ ((D : ℝ) * (2 * (β * (1 / p)))) * (l1Norm h) ^ (2 * (β * (1 / p)))) :=
            mul_le_mul_of_nonneg_left h2pow_le (Real.rpow_nonneg (l1Norm_nonneg h) _)
        _ = (3 : ℝ) ^ ((D : ℝ) * (2 * (β * (1 / p)))) *
              ((l1Norm h) ^ (α * (1 / p)) * (l1Norm h) ^ (2 * (β * (1 / p)))) := by ring
        _ = (3 : ℝ) ^ ((D : ℝ) * (2 * (β * (1 / p)))) * l1Norm h := by
            rw [← Real.rpow_add' (l1Norm_nonneg h) (by linarith [hexp_sum]), hexp_sum, Real.rpow_one]
        _ ≤ 9 * l1Norm h := mul_le_mul_of_nonneg_right h3le9 (l1Norm_nonneg h)
  -- Hypercontractivity on homogPart r h: ‖h^{=r}‖_{p'} ≤ D^{r/2} ‖h^{=r}‖_2
  have hhc_homog : lpNorm p' (homogPart r h) ≤ (D : ℝ) ^ ((r : ℝ) / 2) * l2Norm (homogPart r h) := by
    have hhc := hhyp.contract_from_two (homogPart r h) hp'_ge2
    rw [noiseOp_homogPart] at hhc
    have hbase : p' - 1 = (D : ℝ) := by dsimp only [p']; ring
    rw [hbase] at hhc
    have hcoeff_pos : 0 < ((D : ℝ) ^ (-(1 / 2 : ℝ))) ^ r := by positivity
    rw [lpNorm_smul (by linarith : 0 < p') hcoeff_pos.le] at hhc
    have hinv : ((D : ℝ) ^ ((r : ℝ) / 2)) * (((D : ℝ) ^ (-(1 / 2 : ℝ))) ^ r) = 1 := by
      rw [← Real.rpow_natCast ((D : ℝ) ^ (-(1 / 2 : ℝ))) r,
        ← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos]
      have : (r : ℝ) / 2 + -(1 / 2 : ℝ) * (r : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left hhc (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ ((r : ℝ) / 2))
    rw [← mul_assoc, hinv, one_mul] at hmul
    exact hmul
  -- Duality: ‖h^{=r}‖_2^2 = ⟨h, h^{=r}⟩ ≤ ‖h‖_p ‖h^{=r}‖_{p'}
  have hinner_eq : (l2Norm (homogPart r h)) ^ 2 = expectation (fun x => h x * homogPart r h x) := by
    unfold l2Norm
    rw [Real.sq_sqrt (expectation_nonneg fun _ => sq_nonneg _), parseval, plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_homogPart]
    split_ifs <;> ring
  have hdual : (l2Norm (homogPart r h)) ^ 2 ≤
      9 * (D : ℝ) ^ ((r : ℝ) / 2) * l1Norm h * l2Norm (homogPart r h) := by
    rw [hinner_eq]
    calc expectation (fun x => h x * homogPart r h x)
        ≤ lpNorm p h * lpNorm p' (homogPart r h) :=
          expectation_mul_le_lpNorm h (homogPart r h) hp_pos (by linarith) hpq
      _ ≤ (9 * l1Norm h) * ((D : ℝ) ^ ((r : ℝ) / 2) * l2Norm (homogPart r h)) :=
          mul_le_mul hlp hhc_homog (lpNorm_nonneg p' _) (mul_nonneg (by norm_num) (l1Norm_nonneg h))
      _ = 9 * (D : ℝ) ^ ((r : ℝ) / 2) * l1Norm h * l2Norm (homogPart r h) := by ring
  rcases eq_or_lt_of_le (l2Norm_nonneg (homogPart r h)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by positivity) (l1Norm_nonneg h)
  · nlinarith

/-- Line 1c: Cauchy–Schwarz base bound for every `1 ≤ r ≤ D` when `‖h‖_∞ ≤ 1`:
`B_r(h)^{q_r} ≤ 9 * B_D^{p_r / 2} * D^{r / 2} * ‖h‖_1`. -/
lemma levelSumQ_le_base (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D)
    {n r : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ D)
    (h : Cube n → ℝ) (hdeg : degLe D h) (hinf : linfNorm h ≤ 1) :
    levelSumQ r h ≤ 9 * B_D ^ (pExp r / 2) * (D : ℝ) ^ ((r : ℝ) / 2) * l1Norm h := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp_pos : 0 < pExp r := by unfold pExp; positivity
  have hqp : qExp r = pExp r / 2 + 1 := by
    unfold qExp pExp; field_simp [(by linarith : (r : ℝ) + 1 ≠ 0)]; ring
  -- Cauchy–Schwarz: ∑ |ĥ(S)|^{p_r/2 + 1} ≤ (∑ |ĥ(S)|^{p_r})^{1/2} * (∑ |ĥ(S)|^2)^{1/2}
  have hCS : levelSumQ r h ≤ (levelNormP r h) ^ (pExp r / 2) * l2Norm (homogPart r h) := by
    unfold levelSumQ
    have hsplit : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        |fourierCoeff h S| ^ qExp r =
          (|fourierCoeff h S| ^ pExp r) ^ (1 / 2 : ℝ) * ((fourierCoeff h S) ^ 2) ^ (1 / 2 : ℝ) := by
      intro S _
      rw [← Real.rpow_mul (abs_nonneg _), ← sq_abs (fourierCoeff h S), ← Real.rpow_two,
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add' (abs_nonneg _)]
      · congr 1; linarith [hqp]
      · positivity
    rw [Finset.sum_congr rfl hsplit]
    have h2 := finset_holder2 ((Finset.univ : Finset (Fin n)).powersetCard r)
      (fun S => |fourierCoeff h S| ^ pExp r)
      (fun S => (fourierCoeff h S) ^ 2)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun _ _ => sq_nonneg _)
      (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hA_eq : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        |fourierCoeff h S| ^ pExp r) ^ (1 / 2 : ℝ) = (levelNormP r h) ^ (pExp r / 2) := by
      unfold levelNormP
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; field_simp [hp_pos.ne']
    have hL2_eq : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (fourierCoeff h S) ^ 2) ^ (1 / 2 : ℝ) = l2Norm (homogPart r h) := by
      unfold l2Norm
      rw [parseval, Real.sqrt_eq_rpow]
      congr 1
      symm
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun S hS => ?_
        rw [fourierCoeff_homogPart, if_pos (Finset.mem_powersetCard.mp hS).2]
      · intro S _ hnot
        have hne : S.card ≠ r := fun hc => hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩)
        rw [fourierCoeff_homogPart, if_neg hne, sq, mul_zero]
    rw [hA_eq, hL2_eq] at h2
    exact h2
  have hAr : levelNormP r h ≤ B_D := by
    calc levelNormP r h ≤ B_D * linfNorm h := hbh.bound h hdeg r hr1 hrD
      _ ≤ B_D * 1 := mul_le_mul_of_nonneg_left hinf (by linarith [hbh.one_le])
      _ = B_D := mul_one _
  have hAr_pow : (levelNormP r h) ^ (pExp r / 2) ≤ B_D ^ (pExp r / 2) :=
    Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
      hAr (by positivity)
  have hL2 := l2Norm_homogPart_le hhyp hD (r := r) h hdeg
  calc levelSumQ r h
      ≤ (levelNormP r h) ^ (pExp r / 2) * l2Norm (homogPart r h) := hCS
    _ ≤ B_D ^ (pExp r / 2) * (9 * (D : ℝ) ^ ((r : ℝ) / 2) * l1Norm h) :=
        mul_le_mul hAr_pow hL2 (l2Norm_nonneg _) (Real.rpow_nonneg (by linarith [hbh.one_le]) _)
    _ = 9 * B_D ^ (pExp r / 2) * (D : ℝ) ^ ((r : ℝ) / 2) * l1Norm h := by ring

/-! ### Section 5: Weight, Bootstrap Constant `Λ_D`, and Line 2 (Linear-in-`L^1` Section Estimate) -/

/-- The BH-absorbing level weight `w(r) = r^γ * B_D^(-1/r)` for `r ≥ 1`. -/
noncomputable def levelWeight (γ B_D : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) ^ γ * B_D ^ (-(1 : ℝ) / (r : ℝ))

lemma levelWeight_pos {γ B_D : ℝ} {r : ℕ} (hB : 0 < B_D) (hr : 1 ≤ r) :
    0 < levelWeight γ B_D r := by
  unfold levelWeight
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  exact mul_pos (Real.rpow_pos_of_pos hr_pos γ) (Real.rpow_pos_of_pos hB _)

/-- Weighted bootstrap functional `Φ_{D, γ}(h) = ∑_{r=1}^D B_r(h)^{q_r} / w(r)^{q_r}`. -/
noncomputable def weightedSpec (D : ℕ) (γ B_D : ℝ) {n : ℕ} (h : Cube n → ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 D, levelSumQ r h / (levelWeight γ B_D r) ^ qExp r

/-- Uniform supremum `Λ_D(γ)` over all dimensions `n ≥ 0`, degree `≤ D`, `‖h‖_∞ ≤ 1`, `‖h‖_1 > 0`. -/
noncomputable def lambdaD (D : ℕ) (γ B_D : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (n : ℕ) (h : Cube n → ℝ),
    degLe D h ∧ linfNorm h ≤ 1 ∧ 0 < l1Norm h ∧ v = weightedSpec D γ B_D h / l1Norm h}

/-- Uniform finiteness of `Λ_D(γ)` across all `n` (Line 1 conclusion). -/
lemma lambdaD_bddAbove (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D) (γ : ℝ) :
    BddAbove {v : ℝ | ∃ (n : ℕ) (h : Cube n → ℝ),
      degLe D h ∧ linfNorm h ≤ 1 ∧ 0 < l1Norm h ∧ v = weightedSpec D γ B_D h / l1Norm h} := by
  refine ⟨∑ r ∈ Finset.Icc 1 D,
    (9 * B_D ^ (pExp r / 2) * (D : ℝ) ^ ((r : ℝ) / 2)) / (levelWeight γ B_D r) ^ qExp r, ?_⟩
  rintro v ⟨n, h, hdeg, hinf, hl1, rfl⟩
  unfold weightedSpec
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrD : r ≤ D := (Finset.mem_Icc.mp hr).2
  have hw_pos : 0 < (levelWeight γ B_D r) ^ qExp r :=
    Real.rpow_pos_of_pos (levelWeight_pos (by linarith [hbh.one_le]) hr1) _
  have hbase := levelSumQ_le_base hhyp hbh hD hr1 hrD h hdeg hinf
  rw [div_div, div_le_div_iff₀ (mul_pos hw_pos hl1) hw_pos]
  nlinarith [hbase, hw_pos]

lemma lambdaD_nonneg (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D) (γ : ℝ) :
    0 ≤ lambdaD D γ B_D := by
  have hmem : (0 : ℝ) ∈ {v : ℝ | ∃ (n : ℕ) (h : Cube n → ℝ),
      degLe D h ∧ linfNorm h ≤ 1 ∧ 0 < l1Norm h ∧ v = weightedSpec D γ B_D h / l1Norm h} := by
    refine ⟨0, fun _ => 1, ?_, ?_, ?_, ?_⟩
    · intro S hS
      have hcard0 : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
      omega
    · unfold linfNorm; simp
    · unfold l1Norm; rw [show (fun _ : Cube 0 => |(1 : ℝ)|) = fun _ => 1 by funext _; norm_num,
        expectation_const]; norm_num
    · unfold weightedSpec levelSumQ
      have h0 : ∑ r ∈ Finset.Icc 1 D,
          (∑ S ∈ (Finset.univ : Finset (Fin 0)).powersetCard r, |fourierCoeff (fun _ => (1 : ℝ)) S| ^ qExp r) /
          (levelWeight γ B_D r) ^ qExp r = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hemp : (Finset.univ : Finset (Fin 0)).powersetCard r = ∅ := by
          ext S; simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
          intro ⟨_, hcard⟩
          have : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
          omega
        rw [hemp, Finset.sum_empty, zero_div]
      rw [h0, zero_div]
  exact le_csSup (lambdaD_bddAbove hhyp hbh hD γ) hmem

lemma weightedSpec_le_lambdaD (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D) (γ : ℝ)
    {n : ℕ} (h : Cube n → ℝ) (hdeg : degLe D h) (hinf : linfNorm h ≤ 1) :
    weightedSpec D γ B_D h ≤ lambdaD D γ B_D * l1Norm h := by
  rcases eq_or_lt_of_le (l1Norm_nonneg h) with h0 | hpos
  · have hall0 : ∀ x : Cube n, h x = 0 := by
      have hsum0 : ∑ x : Cube n, |h x| = 0 := by
        unfold l1Norm expectation at h0
        have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
        nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Cube n))) fun x _ => abs_nonneg (h x)]
      intro x
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg (h y)).mp hsum0 x (mem_univ x))
    have hcoeff0 : ∀ S : Finset (Fin n), fourierCoeff h S = 0 := fun S => by
      unfold fourierCoeff expectation
      simp [hall0]
    have hws0 : weightedSpec D γ B_D h = 0 := by
      unfold weightedSpec levelSumQ
      refine Finset.sum_eq_zero fun r hr => ?_
      have hqpos : 0 < qExp r := by unfold qExp; positivity
      simp [hcoeff0, Real.zero_rpow hqpos.ne']
    rw [hws0, ← h0, mul_zero]
  · have hle : weightedSpec D γ B_D h / l1Norm h ≤ lambdaD D γ B_D :=
      le_csSup (lambdaD_bddAbove hhyp hbh hD γ) ⟨n, h, hdeg, hinf, hpos, rfl⟩
    exact (div_le_iff₀ hpos).mp hle

/-- Bipartition mixed norm `Y_{I; s, t} = [∑_{S ⊆ I, |S|=s} (∑_{T ⊆ Iᶜ, |T|=t} ĥ(S ∪ T)^2)^{q_s/2}]^{1/q_s}`. -/
noncomputable def bipartMixedY {n : ℕ} (I : Finset (Fin n)) (s t : ℕ) (h : Cube n → ℝ) : ℝ :=
  (∑ S ∈ I.powersetCard s,
    (∑ T ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (S ∪ T)) ^ 2) ^ (qExp s / 2)) ^ (1 / qExp s)

/-- **Line 2 (Linear-in-`L^1` Simultaneous Section Estimate):**
For any bipartition `I ⊆ Fin n`, any `degLe D h` with `‖h‖_∞ ≤ 1`:
`∑_{s=1}^D w(s)^{-q_s} (∑_{t=0}^{D-s} τ_s^{2t} Y_{I; s, t}^2)^{q_s/2} ≤ Λ_D(γ) · ‖h‖_1`. -/
lemma linear_L1_section_estimate (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D) (γ : ℝ)
    {n : ℕ} (I : Finset (Fin n)) (h : Cube n → ℝ) (hdeg : degLe D h) (hinf : linfNorm h ≤ 1) :
    ∑ s ∈ Finset.Icc 1 D,
      (1 / (levelWeight γ B_D s) ^ qExp s) *
        (∑ t ∈ Finset.range (D - s + 1), (tauVal s) ^ (2 * t) * (bipartMixedY I s t h) ^ 2) ^ (qExp s / 2) ≤
      lambdaD D γ B_D * l1Norm h := by
  -- Step A: For each 1 ≤ s ≤ D, bound the inner term by E_y[levelSumQ s (h(·, y))]
  have hper_s : ∀ s ∈ Finset.Icc 1 D,
      (∑ t ∈ Finset.range (D - s + 1), (tauVal s) ^ (2 * t) * (bipartMixedY I s t h) ^ 2) ^ (qExp s / 2) ≤
        expectation (fun y : Cube (Finset.univ \ I).card =>
          levelSumQ s (fun x : Cube I.card => h (mergeBipart I x y))) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsD : s ≤ D := (Finset.mem_Icc.mp hs).2
    have hqs_gt1 : 1 < qExp s := by
      unfold qExp
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      rw [one_lt_div (by linarith)]; linarith
    have hqs_le2 : qExp s ≤ 2 := by
      unfold qExp
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      rw [div_le_iff₀ (by linarith)]; linarith
    have hqs_pos : 0 < qExp s := lt_trans zero_lt_one hqs_gt1
    have htau_eq : Real.sqrt (qExp s - 1) = tauVal s := by
      unfold qExp tauVal
      congr 1
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      field_simp [(by linarith : (s : ℝ) + 1 ≠ 0)]; ring
    -- Apply hypercontractivity to G_A(y) := fourierCoeff (h(·, y)) A for each A ∈ powersetCard s
    have hper_A : ∀ A ∈ (Finset.univ : Finset (Fin I.card)).powersetCard s,
        (∑ t ∈ Finset.range (D - s + 1),
          (tauVal s) ^ (2 * t) *
            ∑ T ∈ (Finset.univ \ I).powersetCard t,
              (fourierCoeff h (liftSubset I A ∪ T)) ^ 2) ^ (qExp s / 2) ≤
        expectation (fun y : Cube (Finset.univ \ I).card =>
          |fourierCoeff (fun x : Cube I.card => h (mergeBipart I x y)) A| ^ qExp s) := by
      intro A hA
      set G : Cube (Finset.univ \ I).card → ℝ :=
        fun y => fourierCoeff (fun x : Cube I.card => h (mergeBipart I x y)) A
      have hhc := hhyp.contract_to_two G hqs_gt1 hqs_le2
      rw [htau_eq] at hhc
      have hpow := Real.rpow_le_rpow (l2Norm_nonneg _) hhc hqs_pos.le
      have hrhs_eq : (lpNorm (qExp s) G) ^ qExp s = expectation (fun y => |G y| ^ qExp s) := by
        unfold lpNorm
        rw [← Real.rpow_mul (expectation_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hqs_pos.ne', Real.rpow_one]
      have hlhs_ge :
          (∑ t ∈ Finset.range (D - s + 1),
            (tauVal s) ^ (2 * t) *
              ∑ T ∈ (Finset.univ \ I).powersetCard t,
                (fourierCoeff h (liftSubset I A ∪ T)) ^ 2) ≤
          (l2Norm (noiseOp (tauVal s) G)) ^ 2 := by
        unfold l2Norm
        rw [Real.sq_sqrt (expectation_nonneg fun _ => sq_nonneg _), parseval]
        -- Group B : Finset (Fin (univ \ I).card) by B.card = t
        have hgroup :
            ∑ t ∈ Finset.range (D - s + 1),
              (tauVal s) ^ (2 * t) *
                ∑ T ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (liftSubset I A ∪ T)) ^ 2 =
            ∑ t ∈ Finset.range (D - s + 1),
              ∑ B ∈ (Finset.univ : Finset (Fin (Finset.univ \ I).card)).powersetCard t,
                (fourierCoeff (noiseOp (tauVal s) G) B) ^ 2 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, ← liftSubset_bijective_powersetCard (Finset.univ \ I) t,
            Finset.sum_image]
          · refine Finset.sum_congr rfl fun B hB => ?_
            have hBcard : B.card = t := (Finset.mem_powersetCard.mp hB).2
            rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm B.card 2, hBcard,
              fourierCoeff_section_fourierCoeff]
          · intro B₁ _ B₂ _ heq
            have h1 : B₁.image (fun k => (((Finset.univ \ I).orderIsoOfFin rfl) k).1) =
                B₂.image (fun k => (((Finset.univ \ I).orderIsoOfFin rfl) k).1) := heq
            exact Finset.image_injective (fun t₁ t₂ h =>
              ((Finset.univ \ I).orderIsoOfFin rfl).injective (Subtype.ext h)) h1
        rw [hgroup, ← Finset.sum_biUnion]
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        · intro t₁ _ t₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro B hB1 hB2
          exact hne ((Finset.mem_powersetCard.mp hB1).2.symm.trans (Finset.mem_powersetCard.mp hB2).2)
      have hlhs_pow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (tauVal_nonneg s) _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        hlhs_ge (div_nonneg hqs_pos.le two_pos.le)
      have hl2_pow : ((l2Norm (noiseOp (tauVal s) G)) ^ 2) ^ (qExp s / 2) =
          (l2Norm (noiseOp (tauVal s) G)) ^ qExp s := by
        rw [← Real.rpow_two, ← Real.rpow_mul (l2Norm_nonneg _)]
        congr 1; ring
      rw [hl2_pow] at hlhs_pow
      rw [← hrhs_eq]
      exact hlhs_pow.trans hpow
    -- Sum hper_A over A ∈ powersetCard s and commute via Minkowski
    have hsum_A := Finset.sum_le_sum hper_A
    rw [← expectation_sum] at hsum_A
    -- Re-index ∑ A to ∑ S ∈ I.powersetCard s on LHS
    have hlhs_eq :
        ∑ A ∈ (Finset.univ : Finset (Fin I.card)).powersetCard s,
          (∑ t ∈ Finset.range (D - s + 1),
            (tauVal s) ^ (2 * t) *
              ∑ T ∈ (Finset.univ \ I).powersetCard t,
                (fourierCoeff h (liftSubset I A ∪ T)) ^ 2) ^ (qExp s / 2) =
        ∑ S ∈ I.powersetCard s,
          (∑ t ∈ Finset.range (D - s + 1),
            (tauVal s) ^ (2 * t) *
              ∑ T ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (S ∪ T)) ^ 2) ^ (qExp s / 2) := by
      rw [← liftSubset_bijective_powersetCard I s, Finset.sum_image]
      intro A₁ _ A₂ _ heq
      exact Finset.image_injective (fun t₁ t₂ h =>
        (I.orderIsoOfFin rfl).injective (Subtype.ext h)) heq
    rw [hlhs_eq] at hsum_A
    -- Apply Minkowski (p = 2 / q_s ≥ 1) to commute ∑_t and ∑_S
    have hmink := finset_minkowski_rpow (I.powersetCard s) (Finset.range (D - s + 1))
      (fun S t => ((tauVal s) ^ (2 * t) *
        ∑ T ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (S ∪ T)) ^ 2) ^ (qExp s / 2))
      (fun _ _ _ _ => Real.rpow_nonneg (mul_nonneg (pow_nonneg (tauVal_nonneg s) _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)
      ((one_le_div hqs_pos).mpr hqs_le2)
    have h1p : 1 / (2 / qExp s) = qExp s / 2 := by field_simp [hqs_pos.ne']
    rw [h1p] at hmink
    -- Simplify both sides of hmink
    have hmink_lhs :
        (∑ t ∈ Finset.range (D - s + 1),
          (∑ S ∈ I.powersetCard s,
            ((tauVal s) ^ (2 * t) *
              ∑ T ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (S ∪ T)) ^ 2) ^ (qExp s / 2)) ^ (2 / qExp s)) ^ (qExp s / 2) =
        (∑ t ∈ Finset.range (D - s + 1), (tauVal s) ^ (2 * t) * (bipartMixedY I s t h) ^ 2) ^ (qExp s / 2) := by
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have hpull :
          ∑ S ∈ I.powersetCard s,
            ((tauVal s) ^ (2 * t) *
              ∑ T ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (S ∪ T)) ^ 2) ^ (qExp s / 2) =
          ((tauVal s) ^ (2 * t)) ^ (qExp s / 2) *
            ∑ S ∈ I.powersetCard s,
              (∑ T ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (S ∪ T)) ^ 2) ^ (qExp s / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Real.mul_rpow (pow_nonneg (tauVal_nonneg s) _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hpull, Real.mul_rpow (Real.rpow_nonneg (pow_nonneg (tauVal_nonneg s) _) _)
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
        ← Real.rpow_mul (pow_nonneg (tauVal_nonneg s) _),
        show qExp s / 2 * (2 / qExp s) = 1 by field_simp [hqs_pos.ne'], Real.rpow_one]
      congr 1
      unfold bipartMixedY
      rw [← Real.rpow_two, ← Real.rpow_mul
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
        show 1 / qExp s * 2 = 2 / qExp s by ring]
    have hmink_rhs :
        ∑ S ∈ I.powersetCard s,
          (∑ t ∈ Finset.range (D - s + 1),
            (((tauVal s) ^ (2 * t) *
              ∑ T ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (S ∪ T)) ^ 2) ^ (qExp s / 2)) ^ (2 / qExp s)) ^ (qExp s / 2) =
        ∑ S ∈ I.powersetCard s,
          (∑ t ∈ Finset.range (D - s + 1),
            (tauVal s) ^ (2 * t) *
              ∑ T ∈ (Finset.univ \ I).powersetCard t, (fourierCoeff h (S ∪ T)) ^ 2) ^ (qExp s / 2) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Real.rpow_mul (mul_nonneg (pow_nonneg (tauVal_nonneg s) _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
        show qExp s / 2 * (2 / qExp s) = 1 by field_simp [hqs_pos.ne'], Real.rpow_one]
    rw [hmink_lhs, hmink_rhs] at hmink
    exact hmink.trans hsum_A
  -- Step B: Divide by w(s)^{q_s}, sum over s ∈ [1, D], and apply Λ_D + Fubini
  calc ∑ s ∈ Finset.Icc 1 D,
        (1 / (levelWeight γ B_D s) ^ qExp s) *
          (∑ t ∈ Finset.range (D - s + 1), (tauVal s) ^ (2 * t) * (bipartMixedY I s t h) ^ 2) ^ (qExp s / 2)
      ≤ ∑ s ∈ Finset.Icc 1 D,
        (1 / (levelWeight γ B_D s) ^ qExp s) *
          expectation (fun y : Cube (Finset.univ \ I).card =>
            levelSumQ s (fun x : Cube I.card => h (mergeBipart I x y))) := by
        refine Finset.sum_le_sum fun s hs =>
          mul_le_mul_of_nonneg_left (hper_s s hs)
            (div_nonneg zero_le_one (Real.rpow_nonneg (levelWeight_pos (by linarith [hbh.one_le])
              (Finset.mem_Icc.mp hs).1).le _))
    _ = expectation (fun y : Cube (Finset.univ \ I).card =>
          weightedSpec D γ B_D (fun x : Cube I.card => h (mergeBipart I x y))) := by
        unfold weightedSpec
        rw [expectation_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← expectation_smul]
        congr 1; funext y; ring
    _ ≤ expectation (fun y : Cube (Finset.univ \ I).card =>
          lambdaD D γ B_D * l1Norm (fun x : Cube I.card => h (mergeBipart I x y))) := by
        refine expectation_mono fun y => ?_
        exact weightedSpec_le_lambdaD hhyp hbh hD γ _
          (degLe_section I hdeg y) ((linfNorm_section_le I h y).trans hinf)
    _ = lambdaD D γ B_D * l1Norm h := by
        rw [expectation_smul]
        congr 1
        unfold l1Norm
        exact (expectation_bipart I (fun z => |h z|)).symm

/-! ### Section 6: Lines 3 & 4 (Blei–BH Interpolation, Exact `∑ β_j = 1`, and `B_D` Absorption) -/

/-- The balanced 3-multidegree window `C_r(3) = {d ∈ ℤ_{≥ 1}^3 : d₁+d₂+d₃ = r, r ≤ 6 d_j, 2 d_j ≤ r}`. -/
def isBalancedTriple (r d₁ d₂ d₃ : ℕ) : Prop :=
  1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ ∧ d₁ + d₂ + d₃ = r ∧
    r ≤ 6 * d₁ ∧ 2 * d₁ ≤ r ∧ r ≤ 6 * d₂ ∧ 2 * d₂ ≤ r ∧ r ≤ 6 * d₃ ∧ 2 * d₃ ≤ r

instance (r d₁ d₂ d₃ : ℕ) : Decidable (isBalancedTriple r d₁ d₂ d₃) := by
  unfold isBalancedTriple; infer_instance

/-- Line 4 helper (1/3): the `B_D` exponent `E(B_D)` is nonpositive on every balanced triple. -/
private lemma line4_BD_exp_nonpos {r d₁ d₂ d₃ : ℕ} (hr : 3 ≤ r) (hbal : isBalancedTriple r d₁ d₂ d₃) :
    let m₁ := r - d₁
    let m₂ := r - d₂
    let m₃ := r - d₃
    let θ₁ : ℝ := (2 * (m₁ : ℝ) + 1) / (4 * (r : ℝ) + 3)
    let θ₂ : ℝ := (2 * (m₂ : ℝ) + 1) / (4 * (r : ℝ) + 3)
    let θ₃ : ℝ := (2 * (m₃ : ℝ) + 1) / (4 * (r : ℝ) + 3)
    let lam : ℝ := (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3))
    qExp r * (lam + 1 / (r : ℝ) - (1 - lam) * (θ₁ / (m₁ : ℝ) + θ₂ / (m₂ : ℝ) + θ₃ / (m₃ : ℝ))) ≤ 0 := by
  intro m₁ m₂ m₃ θ₁ θ₂ θ₃ lam
  rcases hbal with ⟨_, _, _, hsum_d, _, h2d_1, _, h2d_2, _, h2d_3⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  have hm3_pos : (0 : ℝ) < (m₃ : ℝ) := by exact_mod_cast (by omega : 0 < m₃)
  have h4r3_pos : (0 : ℝ) < 4 * (r : ℝ) + 3 := by linarith
  have hsum_m : (m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ) = 2 * (r : ℝ) := by
    exact_mod_cast (by omega : m₁ + m₂ + m₃ = 2 * r)
  have hinv_sum : 9 / (2 * (r : ℝ)) ≤ 1 / (m₁ : ℝ) + 1 / (m₂ : ℝ) + 1 / (m₃ : ℝ) := by
    have hcs : (9 : ℝ) ≤ ((m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ)) * (1 / (m₁ : ℝ) + 1 / (m₂ : ℝ) + 1 / (m₃ : ℝ)) := by
      have h12 : 0 ≤ ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ)) := by positivity
      have h23 : 0 ≤ ((m₂ : ℝ) - (m₃ : ℝ)) ^ 2 / ((m₂ : ℝ) * (m₃ : ℝ)) := by positivity
      have h31 : 0 ≤ ((m₃ : ℝ) - (m₁ : ℝ)) ^ 2 / ((m₃ : ℝ) * (m₁ : ℝ)) := by positivity
      have hid : ((m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ)) * (1 / (m₁ : ℝ) + 1 / (m₂ : ℝ) + 1 / (m₃ : ℝ)) - 9 =
          ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ)) +
          ((m₂ : ℝ) - (m₃ : ℝ)) ^ 2 / ((m₂ : ℝ) * (m₃ : ℝ)) +
          ((m₃ : ℝ) - (m₁ : ℝ)) ^ 2 / ((m₃ : ℝ) * (m₁ : ℝ)) := by
        field_simp [hm1_pos.ne', hm2_pos.ne', hm3_pos.ne']; ring
      linarith
    rw [hsum_m] at hcs
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (r : ℝ))]; linarith
  have hθm : 3 / (2 * (r : ℝ)) ≤ θ₁ / (m₁ : ℝ) + θ₂ / (m₂ : ℝ) + θ₃ / (m₃ : ℝ) := by
    have hid : θ₁ / (m₁ : ℝ) + θ₂ / (m₂ : ℝ) + θ₃ / (m₃ : ℝ) =
        (6 + (1 / (m₁ : ℝ) + 1 / (m₂ : ℝ) + 1 / (m₃ : ℝ))) / (4 * (r : ℝ) + 3) := by
      dsimp only [θ₁, θ₂, θ₃]
      field_simp [h4r3_pos.ne', hm1_pos.ne', hm2_pos.ne', hm3_pos.ne']; ring
    rw [hid, div_le_div_iff₀ (by linarith) h4r3_pos]
    have hmul := mul_le_mul_of_nonneg_left hinv_sum (by linarith : (0 : ℝ) ≤ 2 * (r : ℝ))
    rw [mul_div_cancel₀ _ (by linarith : (2 : ℝ) * (r : ℝ) ≠ 0)] at hmul
    nlinarith
  have hlam_le : lam ≤ 1 / (4 * (r : ℝ)) := by
    dsimp only [lam]
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1mlam_ge : (11 / 12 : ℝ) ≤ 1 - lam := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : 1 / (4 * (r : ℝ)) ≤ 1 / 12 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hinner : lam + 1 / (r : ℝ) - (1 - lam) * (θ₁ / (m₁ : ℝ) + θ₂ / (m₂ : ℝ) + θ₃ / (m₃ : ℝ)) ≤ 0 := by
    have hprod : (11 / 12 : ℝ) * (3 / (2 * (r : ℝ))) ≤
        (1 - lam) * (θ₁ / (m₁ : ℝ) + θ₂ / (m₂ : ℝ) + θ₃ / (m₃ : ℝ)) :=
      mul_le_mul h1mlam_ge hθm (by positivity) (by linarith)
    have hnum : (1 / (4 * (r : ℝ))) + 1 / (r : ℝ) - (11 / 12 : ℝ) * (3 / (2 * (r : ℝ))) =
        -(1 / (8 * (r : ℝ))) := by field_simp [hr_pos.ne']; ring
    have : -(1 / (8 * (r : ℝ))) ≤ 0 := by
      have : 0 ≤ 1 / (8 * (r : ℝ)) := by positivity
      linarith
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (qExp_pos r).le hinner

/-- Line 4 helper (2/3): polynomial factor `K_poly(d)` bound on every balanced triple. -/
private lemma line4_Kpoly_bound {r d₁ d₂ d₃ : ℕ} (hr : 3 ≤ r) (hbal : isBalancedTriple r d₁ d₂ d₃)
    {γ K_bound : ℝ} (hγ : 0 ≤ γ)
    (hK : (25 / 36 : ℝ) ^ (γ * qExp r * (1 - (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3)))) *
            Real.exp (2 / 3) ≤ K_bound) :
    let m₁ := r - d₁
    let m₂ := r - d₂
    let m₃ := r - d₃
    let θ₁ : ℝ := (2 * (m₁ : ℝ) + 1) / (4 * (r : ℝ) + 3)
    let θ₂ : ℝ := (2 * (m₂ : ℝ) + 1) / (4 * (r : ℝ) + 3)
    let θ₃ : ℝ := (2 * (m₃ : ℝ) + 1) / (4 * (r : ℝ) + 3)
    let lam : ℝ := (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3))
    ((r : ℝ) ^ (-γ * qExp r * lam)) *
    ((((m₁ : ℝ) / (r : ℝ)) ^ θ₁ * ((m₂ : ℝ) / (r : ℝ)) ^ θ₂ * ((m₃ : ℝ) / (r : ℝ)) ^ θ₃) ^ (γ * qExp r * (1 - lam))) *
    ((((tauVal m₁) ^ (-(d₁ : ℝ))) ^ θ₁ * ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ θ₂ *
      ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ θ₃) ^ (qExp r * (1 - lam))) ≤ K_bound := by
  intro m₁ m₂ m₃ θ₁ θ₂ θ₃ lam
  rcases hbal with ⟨_, _, _, hsum_d, hr6_1, h2d_1, hr6_2, h2d_2, hr6_3, h2d_3⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  have hm3_pos : (0 : ℝ) < (m₃ : ℝ) := by exact_mod_cast (by omega : 0 < m₃)
  have h4r3_pos : (0 : ℝ) < 4 * (r : ℝ) + 3 := by linarith
  have hsum_m : (m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ) = 2 * (r : ℝ) := by
    exact_mod_cast (by omega : m₁ + m₂ + m₃ = 2 * r)
  have hdm1 : (d₁ : ℝ) + (m₁ : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : d₁ + m₁ = r)
  have hdm2 : (d₂ : ℝ) + (m₂ : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : d₂ + m₂ = r)
  have hdm3 : (d₃ : ℝ) + (m₃ : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : d₃ + m₃ = r)
  have hθsum : θ₁ + θ₂ + θ₃ = 1 := by
    dsimp only [θ₁, θ₂, θ₃]; field_simp [h4r3_pos.ne']; linarith [hsum_m]
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have h1mlam_pos : 0 < 1 - lam := by
    dsimp only [lam]
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hlt : 2 * (r : ℝ) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hqr_pos : 0 < qExp r := qExp_pos r
  have hqr_le2 : qExp r ≤ 2 := by unfold qExp; rw [div_le_iff₀ (by positivity)]; linarith
  have hf1 : (r : ℝ) ^ (-γ * qExp r * lam) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ r))
    have : 0 ≤ γ * qExp r * lam := mul_nonneg (mul_nonneg hγ hqr_pos.le) hlam_pos.le
    linarith
  have hf2_base : ((m₁ : ℝ) / (r : ℝ)) ^ θ₁ * ((m₂ : ℝ) / (r : ℝ)) ^ θ₂ * ((m₃ : ℝ) / (r : ℝ)) ^ θ₃ ≤ 25 / 36 := by
    have hamgm :
        ((m₁ : ℝ) / (r : ℝ)) ^ θ₁ * ((m₂ : ℝ) / (r : ℝ)) ^ θ₂ * ((m₃ : ℝ) / (r : ℝ)) ^ θ₃ ≤
        θ₁ * ((m₁ : ℝ) / (r : ℝ)) + θ₂ * ((m₂ : ℝ) / (r : ℝ)) + θ₃ * ((m₃ : ℝ) / (r : ℝ)) := by
      have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin 3))
        (![θ₁, θ₂, θ₃]) (![(m₁ : ℝ) / (r : ℝ), (m₂ : ℝ) / (r : ℝ), (m₃ : ℝ) / (r : ℝ)])
        (fun j _ => by fin_cases j <;> dsimp [θ₁, θ₂, θ₃] <;> positivity)
        (by simp [Fin.sum_univ_three, hθsum])
        (fun j _ => by fin_cases j <;> exact div_nonneg (Nat.cast_nonneg _) hr_pos.le)
      simpa [Fin.prod_univ_three, Fin.sum_univ_three, mul_assoc] using h
    have hsq_sum : (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 + (m₃ : ℝ) ^ 2 ≤ (25 / 18 : ℝ) * (r : ℝ) ^ 2 := by
      have hm1_lo : (r : ℝ) / 2 ≤ (m₁ : ℝ) := by
        have h1 : 2 * (d₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2d_1
        linarith [hdm1]
      have hm1_hi : (m₁ : ℝ) ≤ 5 * (r : ℝ) / 6 := by
        have h1 : (r : ℝ) ≤ 6 * (d₁ : ℝ) := by exact_mod_cast hr6_1
        linarith [hdm1]
      have hm2_lo : (r : ℝ) / 2 ≤ (m₂ : ℝ) := by
        have h1 : 2 * (d₂ : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2d_2
        linarith [hdm2]
      have hm2_hi : (m₂ : ℝ) ≤ 5 * (r : ℝ) / 6 := by
        have h1 : (r : ℝ) ≤ 6 * (d₂ : ℝ) := by exact_mod_cast hr6_2
        linarith [hdm2]
      have hm3_lo : (r : ℝ) / 2 ≤ (m₃ : ℝ) := by
        have h1 : 2 * (d₃ : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2d_3
        linarith [hdm3]
      have hm3_hi : (m₃ : ℝ) ≤ 5 * (r : ℝ) / 6 := by
        have h1 : (r : ℝ) ≤ 6 * (d₃ : ℝ) := by exact_mod_cast hr6_3
        linarith [hdm3]
      set x₁ := (m₁ : ℝ) - 2 * (r : ℝ) / 3
      set x₂ := (m₂ : ℝ) - 2 * (r : ℝ) / 3
      set x₃ := (m₃ : ℝ) - 2 * (r : ℝ) / 3
      have hxsum : x₁ + x₂ + x₃ = 0 := by dsimp only [x₁, x₂, x₃]; linarith only [hsum_m]
      have hx1_bd : x₁ ^ 2 ≤ ((r : ℝ) / 6) ^ 2 := by
        have hlo : -((r : ℝ) / 6) ≤ x₁ := by dsimp only [x₁]; linarith only [hm1_lo]
        have hhi : x₁ ≤ (r : ℝ) / 6 := by dsimp only [x₁]; linarith only [hm1_hi]
        nlinarith only [hlo, hhi]
      have hx2_bd : x₂ ^ 2 ≤ ((r : ℝ) / 6) ^ 2 := by
        have hlo : -((r : ℝ) / 6) ≤ x₂ := by dsimp only [x₂]; linarith only [hm2_lo]
        have hhi : x₂ ≤ (r : ℝ) / 6 := by dsimp only [x₂]; linarith only [hm2_hi]
        nlinarith only [hlo, hhi]
      have hx3_bd : x₃ ^ 2 ≤ ((r : ℝ) / 6) ^ 2 := by
        have hlo : -((r : ℝ) / 6) ≤ x₃ := by dsimp only [x₃]; linarith only [hm3_lo]
        have hhi : x₃ ≤ (r : ℝ) / 6 := by dsimp only [x₃]; linarith only [hm3_hi]
        nlinarith only [hlo, hhi]
      have hxsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 ≤ (r : ℝ) ^ 2 / 18 := by
        have hpair : 0 ≤ x₁ * x₂ ∨ 0 ≤ x₂ * x₃ ∨ 0 ≤ x₃ * x₁ := by
          by_cases h1 : 0 ≤ x₁ <;> by_cases h2 : 0 ≤ x₂ <;> by_cases h3 : 0 ≤ x₃
          · left; exact mul_nonneg h1 h2
          · left; exact mul_nonneg h1 h2
          · right; right; exact mul_nonneg h3 h1
          · right; left; exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h2) (le_of_not_ge h3)
          · right; left; exact mul_nonneg h2 h3
          · right; right; exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h3) (le_of_not_ge h1)
          · left; exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h1) (le_of_not_ge h2)
          · left; exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h1) (le_of_not_ge h2)
        rcases hpair with h12 | h23 | h31
        · have hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 2 * x₃ ^ 2 - 2 * (x₁ * x₂) := by
            calc x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2
                = 2 * x₃ ^ 2 - 2 * (x₁ * x₂) + (x₁ + x₂ + x₃) * (x₁ + x₂ - x₃) := by ring
              _ = 2 * x₃ ^ 2 - 2 * (x₁ * x₂) := by rw [hxsum]; ring
          linarith only [hsq, hx3_bd, h12]
        · have hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 2 * x₁ ^ 2 - 2 * (x₂ * x₃) := by
            calc x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2
                = 2 * x₁ ^ 2 - 2 * (x₂ * x₃) + (x₁ + x₂ + x₃) * (x₂ + x₃ - x₁) := by ring
              _ = 2 * x₁ ^ 2 - 2 * (x₂ * x₃) := by rw [hxsum]; ring
          linarith only [hsq, hx1_bd, h23]
        · have hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 2 * x₂ ^ 2 - 2 * (x₃ * x₁) := by
            calc x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2
                = 2 * x₂ ^ 2 - 2 * (x₃ * x₁) + (x₁ + x₂ + x₃) * (x₃ + x₁ - x₂) := by ring
              _ = 2 * x₂ ^ 2 - 2 * (x₃ * x₁) := by rw [hxsum]; ring
          linarith only [hsq, hx2_bd, h31]
      have hident : (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 + (m₃ : ℝ) ^ 2 =
          4 / 3 * (r : ℝ) ^ 2 + (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by
        dsimp only [x₁, x₂, x₃]; nlinarith only [hsum_m]
      linarith only [hident, hxsq]
    have hlin : θ₁ * ((m₁ : ℝ) / (r : ℝ)) + θ₂ * ((m₂ : ℝ) / (r : ℝ)) + θ₃ * ((m₃ : ℝ) / (r : ℝ)) ≤ 25 / 36 := by
      have hid : θ₁ * ((m₁ : ℝ) / (r : ℝ)) + θ₂ * ((m₂ : ℝ) / (r : ℝ)) + θ₃ * ((m₃ : ℝ) / (r : ℝ)) =
          (2 * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 + (m₃ : ℝ) ^ 2) + 2 * (r : ℝ)) / ((r : ℝ) * (4 * (r : ℝ) + 3)) := by
        dsimp only [θ₁, θ₂, θ₃]
        field_simp [hr_pos.ne', h4r3_pos.ne']
        nlinarith only [hsum_m]
      rw [hid, div_le_iff₀ (mul_pos hr_pos h4r3_pos)]
      have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith only [hsq_sum, hr3]
    exact hamgm.trans hlin
  have hf2 :
      (((m₁ : ℝ) / (r : ℝ)) ^ θ₁ * ((m₂ : ℝ) / (r : ℝ)) ^ θ₂ * ((m₃ : ℝ) / (r : ℝ)) ^ θ₃) ^ (γ * qExp r * (1 - lam)) ≤
        (25 / 36 : ℝ) ^ (γ * qExp r * (1 - lam)) :=
    Real.rpow_le_rpow (by positivity) hf2_base (mul_nonneg (mul_nonneg hγ hqr_pos.le) h1mlam_pos.le)
  have hf3 :
      ((((tauVal m₁) ^ (-(d₁ : ℝ))) ^ θ₁ * ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ θ₂ *
        ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ θ₃) ^ (qExp r * (1 - lam))) ≤ Real.exp (2 / 3) := by
    have htau_exp : ∀ (m d : ℕ), 1 ≤ m →
        (tauVal m) ^ (-(d : ℝ)) ≤ Real.exp ((d : ℝ) / (2 * (m : ℝ))) := by
      intro m d hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h1m : (tauVal m) ^ (-2 : ℝ) = 1 + 1 / (m : ℝ) := by
        unfold tauVal
        rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by positivity)]
        field_simp [hm_pos.ne']
      have hrew : (tauVal m) ^ (-(d : ℝ)) = ((tauVal m) ^ (-2 : ℝ)) ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_mul (tauVal_nonneg m)]; congr 1; ring
      rw [hrew, h1m]
      have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      calc (1 + 1 / (m : ℝ)) ^ ((d : ℝ) / 2)
          ≤ (Real.exp (1 / (m : ℝ))) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = Real.exp ((d : ℝ) / (2 * (m : ℝ))) := by
            rw [← Real.exp_mul]; congr 1; ring
    have hθ1_nn : 0 ≤ θ₁ := by dsimp only [θ₁]; positivity
    have hθ2_nn : 0 ≤ θ₂ := by dsimp only [θ₂]; positivity
    have hθ3_nn : 0 ≤ θ₃ := by dsimp only [θ₃]; positivity
    have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg (tauVal_nonneg m₁) _)
      (htau_exp m₁ d₁ (by omega)) hθ1_nn
    have hp2 := Real.rpow_le_rpow (Real.rpow_nonneg (tauVal_nonneg m₂) _)
      (htau_exp m₂ d₂ (by omega)) hθ2_nn
    have hp3 := Real.rpow_le_rpow (Real.rpow_nonneg (tauVal_nonneg m₃) _)
      (htau_exp m₃ d₃ (by omega)) hθ3_nn
    rw [← Real.exp_mul] at hp1 hp2 hp3
    have hprod_le :
        ((tauVal m₁) ^ (-(d₁ : ℝ))) ^ θ₁ * ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ θ₂ *
          ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ θ₃ ≤
        Real.exp (θ₁ * ((d₁ : ℝ) / (2 * (m₁ : ℝ))) + θ₂ * ((d₂ : ℝ) / (2 * (m₂ : ℝ))) +
          θ₃ * ((d₃ : ℝ) / (2 * (m₃ : ℝ)))) := by
      have h12 := mul_le_mul hp1 hp2 (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₂) _) _)
        (Real.exp_pos _).le
      have h123 := mul_le_mul h12 hp3 (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₃) _) _)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      rw [← Real.exp_add, ← Real.exp_add] at h123
      simpa only [mul_comm _ θ₁, mul_comm _ θ₂, mul_comm _ θ₃] using h123
    have hexp_le : θ₁ * ((d₁ : ℝ) / (2 * (m₁ : ℝ))) + θ₂ * ((d₂ : ℝ) / (2 * (m₂ : ℝ))) +
        θ₃ * ((d₃ : ℝ) / (2 * (m₃ : ℝ))) ≤ 1 / 3 := by
      have hinv_up : 1 / (m₁ : ℝ) + 1 / (m₂ : ℝ) + 1 / (m₃ : ℝ) ≤ 6 / (r : ℝ) := by
        have h1 : (r : ℝ) / 2 ≤ (m₁ : ℝ) := by
          have ha : 2 * (d₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2d_1
          linarith [hdm1]
        have h2 : (r : ℝ) / 2 ≤ (m₂ : ℝ) := by
          have ha : 2 * (d₂ : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2d_2
          linarith [hdm2]
        have h3 : (r : ℝ) / 2 ≤ (m₃ : ℝ) := by
          have ha : 2 * (d₃ : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2d_3
          linarith [hdm3]
        have hi1 : 1 / (m₁ : ℝ) ≤ 2 / (r : ℝ) := by rw [div_le_div_iff₀ hm1_pos hr_pos]; linarith
        have hi2 : 1 / (m₂ : ℝ) ≤ 2 / (r : ℝ) := by rw [div_le_div_iff₀ hm2_pos hr_pos]; linarith
        have hi3 : 1 / (m₃ : ℝ) ≤ 2 / (r : ℝ) := by rw [div_le_div_iff₀ hm3_pos hr_pos]; linarith
        have h6r : 2 / (r : ℝ) + 2 / (r : ℝ) + 2 / (r : ℝ) = 6 / (r : ℝ) := by ring
        linarith only [hi1, hi2, hi3, h6r]
      have hid : θ₁ * ((d₁ : ℝ) / (2 * (m₁ : ℝ))) + θ₂ * ((d₂ : ℝ) / (2 * (m₂ : ℝ))) +
          θ₃ * ((d₃ : ℝ) / (2 * (m₃ : ℝ))) =
          ((r : ℝ) * (6 + (1 / (m₁ : ℝ) + 1 / (m₂ : ℝ) + 1 / (m₃ : ℝ))) / (4 * (r : ℝ) + 3) - 1) / 2 := by
        dsimp only [θ₁, θ₂, θ₃]
        have hd1_eq : (d₁ : ℝ) = (r : ℝ) - (m₁ : ℝ) := by linarith only [hdm1]
        have hd2_eq : (d₂ : ℝ) = (r : ℝ) - (m₂ : ℝ) := by linarith only [hdm2]
        have hd3_eq : (d₃ : ℝ) = (r : ℝ) - (m₃ : ℝ) := by linarith only [hdm3]
        have hm3_eq : (m₃ : ℝ) = 2 * (r : ℝ) - (m₁ : ℝ) - (m₂ : ℝ) := by linarith only [hsum_m]
        rw [hd1_eq, hd2_eq, hd3_eq]
        field_simp [h4r3_pos.ne', hm1_pos.ne', hm2_pos.ne', hm3_pos.ne']
        rw [hm3_eq]; ring
      rw [hid]
      have hstep : (r : ℝ) * (6 + (1 / (m₁ : ℝ) + 1 / (m₂ : ℝ) + 1 / (m₃ : ℝ))) ≤ 6 * (r : ℝ) + 6 := by
        have := mul_le_mul_of_nonneg_left hinv_up hr_pos.le
        rw [mul_div_cancel₀ _ hr_pos.ne'] at this
        linarith only [this]
      have hdiv_le : (r : ℝ) * (6 + (1 / (m₁ : ℝ) + 1 / (m₂ : ℝ) + 1 / (m₃ : ℝ))) / (4 * (r : ℝ) + 3) ≤
          (6 * (r : ℝ) + 6) / (4 * (r : ℝ) + 3) :=
        div_le_div_of_nonneg_right hstep h4r3_pos.le
      have hfin : (6 * (r : ℝ) + 6) / (4 * (r : ℝ) + 3) - 1 ≤ 2 / 3 := by
        rw [sub_le_iff_le_add, div_le_iff₀ h4r3_pos]
        have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith only [hr3]
      linarith only [hdiv_le, hfin]
    have hq1m_le2 : qExp r * (1 - lam) ≤ 2 := by nlinarith only [hqr_le2, hqr_pos, hlam_pos]
    have hbase_nn : 0 ≤ ((tauVal m₁) ^ (-(d₁ : ℝ))) ^ θ₁ * ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ θ₂ *
        ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ θ₃ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₁) _) _)
        (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₂) _) _))
        (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₃) _) _)
    calc ((((tauVal m₁) ^ (-(d₁ : ℝ))) ^ θ₁ * ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ θ₂ *
            ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ θ₃) ^ (qExp r * (1 - lam)))
        ≤ (Real.exp (1 / 3)) ^ (qExp r * (1 - lam)) :=
          Real.rpow_le_rpow hbase_nn (hprod_le.trans (Real.exp_le_exp.mpr hexp_le))
            (mul_nonneg hqr_pos.le h1mlam_pos.le)
      _ = Real.exp ((1 / 3) * (qExp r * (1 - lam))) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (2 / 3) := Real.exp_le_exp.mpr (by linarith)
  have hf3_nn : 0 ≤ ((((tauVal m₁) ^ (-(d₁ : ℝ))) ^ θ₁ * ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ θ₂ *
      ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ θ₃) ^ (qExp r * (1 - lam))) :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₁) _) _)
      (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₂) _) _))
      (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₃) _) _)) _
  calc _ ≤ 1 * (25 / 36 : ℝ) ^ (γ * qExp r * (1 - lam)) * Real.exp (2 / 3) := by
        apply mul_le_mul (mul_le_mul hf1 hf2 (Real.rpow_nonneg (by positivity) _) zero_le_one) hf3 hf3_nn
          (mul_nonneg zero_le_one (Real.rpow_nonneg (by norm_num) _))
    _ = (25 / 36 : ℝ) ^ (γ * qExp r * (1 - lam)) * Real.exp (2 / 3) := by rw [one_mul]
    _ ≤ K_bound := hK

/-- Line 4 helper (3/3): uniform upper bound `β_j ≤ 10/21` for all `r ≥ 3` and balanced `m ∈ [r/2, 5r/6]`. -/
private lemma line4_beta_le {r m : ℕ} (hr : 3 ≤ r) (hm2 : 2 ≤ m) (h2m : r ≤ 2 * m) (h6m : 6 * m ≤ 5 * r) :
    let lam : ℝ := (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3))
    qExp r * (1 - lam) * ((2 * (m : ℝ) + 1) / (4 * (r : ℝ) + 3)) / qExp m ≤ 10 / 21 := by
  intro lam
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h4r3_pos : (0 : ℝ) < 4 * (r : ℝ) + 3 := by linarith
  have h2r1_pos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by linarith
  have h2r3_pos : (0 : ℝ) < 2 * (r : ℝ) + 3 := by linarith
  have h1mlam_eq : 1 - lam = ((r : ℝ) + 1) * (4 * (r : ℝ) + 3) / ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 3)) := by
    dsimp only [lam]
    have h4r2 : 4 * (r : ℝ) + 2 ≠ 0 := by linarith
    field_simp [h4r2, h2r1_pos.ne', h2r3_pos.ne']; ring
  by_cases hr3 : r = 3
  · subst hr3
    have hm_eq : m = 2 := by omega
    subst hm_eq
    unfold qExp; rw [h1mlam_eq]; norm_num
  · by_cases hr4 : r = 4
    · subst hr4
      have hm_cases : m = 2 ∨ m = 3 := by omega
      rcases hm_cases with rfl | rfl <;> (unfold qExp; rw [h1mlam_eq]; norm_num)
    · have hm3 : 3 ≤ m := by omega
      have hqm_ge : (7 / 4 : ℝ) ≤ qExp m := by
        unfold qExp; rw [le_div_iff₀ (by positivity)]
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        linarith
      have hθ_le : (2 * (m : ℝ) + 1) / (4 * (r : ℝ) + 3) ≤ 5 / 12 := by
        rw [div_le_iff₀ h4r3_pos]
        have : 6 * (m : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast h6m
        linarith
      have hqr_le2 : qExp r ≤ 2 := by unfold qExp; rw [div_le_iff₀ (by positivity)]; linarith
      have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
      have hnum_le : qExp r * (1 - lam) * ((2 * (m : ℝ) + 1) / (4 * (r : ℝ) + 3)) ≤ 2 * (5 / 12) := by
        have hprod1 : qExp r * (1 - lam) ≤ 2 := by nlinarith [hqr_le2, hlam_pos, qExp_pos r]
        exact mul_le_mul hprod1 hθ_le (by positivity) (by norm_num)
      calc qExp r * (1 - lam) * ((2 * (m : ℝ) + 1) / (4 * (r : ℝ) + 3)) / qExp m
          ≤ (2 * (5 / 12)) / (7 / 4) := div_le_div₀ (by norm_num) hnum_le (by norm_num) hqm_ge
        _ = 10 / 21 := by norm_num

/-- Line 4 helper (4/4): algebraic identity separating `B_D^{E_BD}`, `K_poly`, and `∏ Z_j^{β_j}`. -/
private lemma line4_algebraic_factor {r d₁ d₂ d₃ : ℕ} (hr : 3 ≤ r) (hbal : isBalancedTriple r d₁ d₂ d₃)
    {γ B_D X₁ X₂ X₃ : ℝ} (hB_pos : 0 < B_D) (hX1_nn : 0 ≤ X₁) (hX2_nn : 0 ≤ X₂) (hX3_nn : 0 ≤ X₃) :
    let m₁ := r - d₁
    let m₂ := r - d₂
    let m₃ := r - d₃
    let θ₁ : ℝ := (2 * (m₁ : ℝ) + 1) / (4 * (r : ℝ) + 3)
    let θ₂ : ℝ := (2 * (m₂ : ℝ) + 1) / (4 * (r : ℝ) + 3)
    let θ₃ : ℝ := (2 * (m₃ : ℝ) + 1) / (4 * (r : ℝ) + 3)
    let lam : ℝ := (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3))
    let β₁ : ℝ := qExp r * (1 - lam) * θ₁ / qExp m₁
    let β₂ : ℝ := qExp r * (1 - lam) * θ₂ / qExp m₂
    let β₃ : ℝ := qExp r * (1 - lam) * θ₃ / qExp m₃
    let Z₁ : ℝ := (tauVal m₁) ^ ((d₁ : ℝ) * qExp m₁) * X₁ ^ qExp m₁ / (levelWeight γ B_D m₁) ^ qExp m₁
    let Z₂ : ℝ := (tauVal m₂) ^ ((d₂ : ℝ) * qExp m₂) * X₂ ^ qExp m₂ / (levelWeight γ B_D m₂) ^ qExp m₂
    let Z₃ : ℝ := (tauVal m₃) ^ ((d₃ : ℝ) * qExp m₃) * X₃ ^ qExp m₃ / (levelWeight γ B_D m₃) ^ qExp m₃
    let E_BD : ℝ := qExp r * (lam + 1 / (r : ℝ) - (1 - lam) * (θ₁ / (m₁ : ℝ) + θ₂ / (m₂ : ℝ) + θ₃ / (m₃ : ℝ)))
    let K_poly : ℝ :=
      ((r : ℝ) ^ (-γ * qExp r * lam)) *
      ((((m₁ : ℝ) / (r : ℝ)) ^ θ₁ * ((m₂ : ℝ) / (r : ℝ)) ^ θ₂ * ((m₃ : ℝ) / (r : ℝ)) ^ θ₃) ^ (γ * qExp r * (1 - lam))) *
      ((((tauVal m₁) ^ (-(d₁ : ℝ))) ^ θ₁ * ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ θ₂ *
        ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ θ₃) ^ (qExp r * (1 - lam)))
    ((X₁ ^ qExp m₁) ^ β₁ * (X₂ ^ qExp m₂) ^ β₂ * (X₃ ^ qExp m₃) ^ β₃ * B_D ^ (qExp r * lam)) /
      (levelWeight γ B_D r) ^ qExp r =
    B_D ^ E_BD * K_poly * (Z₁ ^ β₁ * Z₂ ^ β₂ * Z₃ ^ β₃) := by
  intro m₁ m₂ m₃ θ₁ θ₂ θ₃ lam β₁ β₂ β₃ Z₁ Z₂ Z₃ E_BD K_poly
  have ⟨_, _, _, hsum_d, _, h2d_1, _, h2d_2, _, h2d_3⟩ := hbal
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  have hm3_pos : (0 : ℝ) < (m₃ : ℝ) := by exact_mod_cast (by omega : 0 < m₃)
  have h4r3_pos : (0 : ℝ) < 4 * (r : ℝ) + 3 := by linarith
  have hsum_m : (m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ) = 2 * (r : ℝ) := by
    exact_mod_cast (by omega : m₁ + m₂ + m₃ = 2 * r)
  have hθsum : θ₁ + θ₂ + θ₃ = 1 := by
    dsimp only [θ₁, θ₂, θ₃]; field_simp [h4r3_pos.ne']; linarith [hsum_m]
  have htau_pos : ∀ m : ℕ, 1 ≤ m → 0 < tauVal m := fun m hm => by
    unfold tauVal
    exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (by omega : 0 < m)) (by positivity))
  have hZ_factor : ∀ (X Z : ℝ) (m d : ℕ) (β : ℝ),
      1 ≤ m → 0 ≤ X →
      Z = (tauVal m) ^ ((d : ℝ) * qExp m) * X ^ qExp m / (levelWeight γ B_D m) ^ qExp m →
      (X ^ qExp m) ^ β =
        Z ^ β * ((levelWeight γ B_D m) ^ (qExp m * β) *
          ((tauVal m) ^ (-(d : ℝ))) ^ (qExp m * β)) := by
    intro X Z m d β hm hX hZ
    have hw_p : 0 < (levelWeight γ B_D m) ^ qExp m :=
      Real.rpow_pos_of_pos (levelWeight_pos hB_pos hm) _
    have ht_p : 0 < tauVal m := htau_pos m hm
    have htp_p : 0 < (tauVal m) ^ ((d : ℝ) * qExp m) := Real.rpow_pos_of_pos ht_p _
    have hXeq : X ^ qExp m =
        Z * ((levelWeight γ B_D m) ^ qExp m * (tauVal m) ^ (-((d : ℝ) * qExp m))) := by
      rw [hZ, Real.rpow_neg ht_p.le]
      field_simp [hw_p.ne', htp_p.ne']
    have hZ_nn : 0 ≤ Z := by rw [hZ]; exact div_nonneg (mul_nonneg htp_p.le (Real.rpow_nonneg hX _)) hw_p.le
    rw [hXeq, Real.mul_rpow hZ_nn (mul_nonneg hw_p.le (Real.rpow_nonneg ht_p.le _)),
      Real.mul_rpow hw_p.le (Real.rpow_nonneg ht_p.le _),
      ← Real.rpow_mul (levelWeight_pos hB_pos hm).le,
      ← Real.rpow_mul ht_p.le, ← Real.rpow_mul ht_p.le]
    congr 2; congr 1; ring
  rw [hZ_factor X₁ Z₁ m₁ d₁ β₁ (by omega) hX1_nn rfl,
    hZ_factor X₂ Z₂ m₂ d₂ β₂ (by omega) hX2_nn rfl,
    hZ_factor X₃ Z₃ m₃ d₃ β₃ (by omega) hX3_nn rfl]
  have hqβ1 : qExp m₁ * β₁ = qExp r * (1 - lam) * θ₁ := by dsimp only [β₁]; field_simp [(qExp_pos m₁).ne']
  have hqβ2 : qExp m₂ * β₂ = qExp r * (1 - lam) * θ₂ := by dsimp only [β₂]; field_simp [(qExp_pos m₂).ne']
  have hqβ3 : qExp m₃ * β₃ = qExp r * (1 - lam) * θ₃ := by dsimp only [β₃]; field_simp [(qExp_pos m₃).ne']
  rw [hqβ1, hqβ2, hqβ3]
  have hw_exp : ∀ (m : ℕ) (e : ℝ), 1 ≤ m →
      (levelWeight γ B_D m) ^ e = (m : ℝ) ^ (γ * e) * B_D ^ (-(e / (m : ℝ))) := by
    intro m e hm
    have hm_p : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    unfold levelWeight
    rw [Real.mul_rpow (Real.rpow_nonneg hm_p.le γ) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_mul hm_p.le, ← Real.rpow_mul hB_pos.le]
    congr 2; ring
  rw [hw_exp m₁ _ (by omega), hw_exp m₂ _ (by omega), hw_exp m₃ _ (by omega), hw_exp r _ (by omega)]
  have hBD_comb :
      B_D ^ (-(qExp r * (1 - lam) * θ₁ / (m₁ : ℝ))) *
      B_D ^ (-(qExp r * (1 - lam) * θ₂ / (m₂ : ℝ))) *
      B_D ^ (-(qExp r * (1 - lam) * θ₃ / (m₃ : ℝ))) *
      B_D ^ (qExp r * lam) / B_D ^ (-(qExp r / (r : ℝ))) = B_D ^ E_BD := by
    rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos, ← Real.rpow_sub hB_pos]
    congr 1; dsimp only [E_BD]; ring
  have hr_comb :
      (m₁ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₁)) *
      (m₂ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₂)) *
      (m₃ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₃)) / (r : ℝ) ^ (γ * qExp r) =
      (r : ℝ) ^ (-γ * qExp r * lam) *
      ((((m₁ : ℝ) / (r : ℝ)) ^ θ₁ * ((m₂ : ℝ) / (r : ℝ)) ^ θ₂ * ((m₃ : ℝ) / (r : ℝ)) ^ θ₃) ^
        (γ * qExp r * (1 - lam))) := by
    have ha1 := Real.rpow_nonneg (div_nonneg hm1_pos.le hr_pos.le) θ₁
    have ha2 := Real.rpow_nonneg (div_nonneg hm2_pos.le hr_pos.le) θ₂
    have ha3 := Real.rpow_nonneg (div_nonneg hm3_pos.le hr_pos.le) θ₃
    rw [Real.mul_rpow (mul_nonneg ha1 ha2) ha3, Real.mul_rpow ha1 ha2,
      ← Real.rpow_mul (div_nonneg hm1_pos.le hr_pos.le),
      ← Real.rpow_mul (div_nonneg hm2_pos.le hr_pos.le),
      ← Real.rpow_mul (div_nonneg hm3_pos.le hr_pos.le),
      Real.div_rpow hm1_pos.le hr_pos.le, Real.div_rpow hm2_pos.le hr_pos.le,
      Real.div_rpow hm3_pos.le hr_pos.le,
      show θ₁ * (γ * qExp r * (1 - lam)) = γ * (qExp r * (1 - lam) * θ₁) by ring,
      show θ₂ * (γ * qExp r * (1 - lam)) = γ * (qExp r * (1 - lam) * θ₂) by ring,
      show θ₃ * (γ * qExp r * (1 - lam)) = γ * (qExp r * (1 - lam) * θ₃) by ring]
    have hr_den :
        (r : ℝ) ^ (-γ * qExp r * lam) /
          ((r : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₁)) *
           (r : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₂)) *
           (r : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₃))) =
        1 / (r : ℝ) ^ (γ * qExp r) := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos, ← Real.rpow_sub hr_pos,
        one_div, ← Real.rpow_neg hr_pos.le]
      congr 1
      have hsum_θ : γ * (qExp r * (1 - lam) * θ₁) + γ * (qExp r * (1 - lam) * θ₂) +
          γ * (qExp r * (1 - lam) * θ₃) = γ * qExp r * (1 - lam) := by
        calc _ = γ * qExp r * (1 - lam) * (θ₁ + θ₂ + θ₃) := by ring
          _ = γ * qExp r * (1 - lam) := by rw [hθsum, mul_one]
      linarith only [hsum_θ]
    have hm1p : (r : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₁)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    have hm2p : (r : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₂)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    have hm3p : (r : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₃)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    calc (m₁ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₁)) *
          (m₂ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₂)) *
          (m₃ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₃)) / (r : ℝ) ^ (γ * qExp r)
        = ((m₁ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₁)) *
          (m₂ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₂)) *
          (m₃ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₃))) * (1 / (r : ℝ) ^ (γ * qExp r)) := by ring
      _ = ((m₁ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₁)) *
          (m₂ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₂)) *
          (m₃ : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₃))) *
          ((r : ℝ) ^ (-γ * qExp r * lam) /
            ((r : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₁)) *
             (r : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₂)) *
             (r : ℝ) ^ (γ * (qExp r * (1 - lam) * θ₃)))) := by rw [hr_den]
      _ = _ := by field_simp [hm1p, hm2p, hm3p]
  have htau_comb :
      ((tauVal m₁) ^ (-(d₁ : ℝ))) ^ (qExp r * (1 - lam) * θ₁) *
      ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ (qExp r * (1 - lam) * θ₂) *
      ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ (qExp r * (1 - lam) * θ₃) =
      ((((tauVal m₁) ^ (-(d₁ : ℝ))) ^ θ₁ * ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ θ₂ *
        ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ θ₃) ^ (qExp r * (1 - lam))) := by
    have ht1 := Real.rpow_nonneg (tauVal_nonneg m₁) (-(d₁ : ℝ))
    have ht2 := Real.rpow_nonneg (tauVal_nonneg m₂) (-(d₂ : ℝ))
    have ht3 := Real.rpow_nonneg (tauVal_nonneg m₃) (-(d₃ : ℝ))
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg ht1 _) (Real.rpow_nonneg ht2 _)) (Real.rpow_nonneg ht3 _),
      Real.mul_rpow (Real.rpow_nonneg ht1 _) (Real.rpow_nonneg ht2 _),
      ← Real.rpow_mul ht1, ← Real.rpow_mul ht2, ← Real.rpow_mul ht3,
      show θ₁ * (qExp r * (1 - lam)) = qExp r * (1 - lam) * θ₁ by ring,
      show θ₂ * (qExp r * (1 - lam)) = qExp r * (1 - lam) * θ₂ by ring,
      show θ₃ * (qExp r * (1 - lam)) = qExp r * (1 - lam) * θ₃ by ring]
  dsimp only [K_poly]
  rw [← hBD_comb, ← hr_comb, ← htau_comb]
  have hden1 : (r : ℝ) ^ (γ * qExp r) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
  have hden2 : B_D ^ (-(qExp r / (r : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
  field_simp [hden1, hden2]

/-- Exact algebraic cancellation & `B_D`-absorption inequality for any 3-tensor `a` on
`(d₁, d₂, d₃) ∈ C_r(3)` (`r ≥ 3`, `s_j = r - d_j`).
Combines **Line 3** (Blei + Hölder + `∑ β_j = 1`) and **Line 4** (`E(B_D) < 0` + weighted AM–GM). -/
lemma lines3_and_4_block_bound {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
    (a : ι₁ → ι₂ → ι₃ → ℝ)
    {r d₁ d₂ d₃ : ℕ} (hr : 3 ≤ r) (hbal : isBalancedTriple r d₁ d₂ d₃)
    {γ B_D : ℝ} (hγ : 0 ≤ γ) (hB : 1 ≤ B_D)
    (hBH_a : (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ pExp r) ^ (1 / pExp r) ≤ B_D)
    {K_bound : ℝ}
    (hK : (25 / 36 : ℝ) ^ (γ * qExp r * (1 - (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3)))) *
            Real.exp (2 / 3) ≤ K_bound) :
    let m₁ := r - d₁
    let m₂ := r - d₂
    let m₃ := r - d₃
    let X₁ := (∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, (∑ i₁ ∈ s₁, |a i₁ i₂ i₃| ^ 2) ^ (qExp m₁ / 2)) ^ (1 / qExp m₁)
    let X₂ := (∑ i₁ ∈ s₁, ∑ i₃ ∈ s₃, (∑ i₂ ∈ s₂, |a i₁ i₂ i₃| ^ 2) ^ (qExp m₂ / 2)) ^ (1 / qExp m₂)
    let X₃ := (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, (∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ 2) ^ (qExp m₃ / 2)) ^ (1 / qExp m₃)
    (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ qExp r) / (levelWeight γ B_D r) ^ qExp r ≤
      K_bound * (10 / 21 : ℝ) *
        ((tauVal m₁) ^ (d₁ * qExp m₁) * X₁ ^ qExp m₁ / (levelWeight γ B_D m₁) ^ qExp m₁ +
         (tauVal m₂) ^ (d₂ * qExp m₂) * X₂ ^ qExp m₂ / (levelWeight γ B_D m₂) ^ qExp m₂ +
         (tauVal m₃) ^ (d₃ * qExp m₃) * X₃ ^ qExp m₃ / (levelWeight γ B_D m₃) ^ qExp m₃) := by
  intro m₁ m₂ m₃ X₁ X₂ X₃
  have ⟨hd1_1, hd2_1, hd3_1, hsum_d, hr6_1, h2d_1, hr6_2, h2d_2, hr6_3, h2d_3⟩ := hbal
  have hm1_ge2 : 2 ≤ m₁ := by omega
  have hm2_ge2 : 2 ≤ m₂ := by omega
  have hm3_ge2 : 2 ≤ m₃ := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  have hm3_pos : (0 : ℝ) < (m₃ : ℝ) := by exact_mod_cast (by omega : 0 < m₃)
  have hB_pos : 0 < B_D := lt_of_lt_of_le zero_lt_one hB
  have hsum_m : (m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ) = 2 * (r : ℝ) := by
    have : m₁ + m₂ + m₃ = 2 * r := by omega
    exact_mod_cast this
  have hdm1 : (d₁ : ℝ) + (m₁ : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : d₁ + m₁ = r)
  have hdm2 : (d₂ : ℝ) + (m₂ : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : d₂ + m₂ = r)
  have hdm3 : (d₃ : ℝ) + (m₃ : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : d₃ + m₃ = r)
  -- Define θ_j, q*, λ, β_j
  set θ₁ : ℝ := (2 * (m₁ : ℝ) + 1) / (4 * (r : ℝ) + 3)
  set θ₂ : ℝ := (2 * (m₂ : ℝ) + 1) / (4 * (r : ℝ) + 3)
  set θ₃ : ℝ := (2 * (m₃ : ℝ) + 1) / (4 * (r : ℝ) + 3)
  set qstar : ℝ := (2 * (4 * (r : ℝ) + 3)) / (4 * (r : ℝ) + 5)
  set lam : ℝ := (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3))
  have h4r3_pos : (0 : ℝ) < 4 * (r : ℝ) + 3 := by linarith
  have h4r5_pos : (0 : ℝ) < 4 * (r : ℝ) + 5 := by linarith
  have h2r1_pos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by linarith
  have h2r3_pos : (0 : ℝ) < 2 * (r : ℝ) + 3 := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hθsum : θ₁ + θ₂ + θ₃ = 1 := by
    dsimp only [θ₁, θ₂, θ₃]
    field_simp [h4r3_pos.ne']; linarith [hsum_m]
  have hqstar_pos : 0 < qstar := by dsimp only [qstar]; positivity
  have h1qstar : 1 / qstar = 1 / 2 + 1 / (4 * (r : ℝ) + 3) := by
    dsimp only [qstar]; field_simp [h4r3_pos.ne', h4r5_pos.ne']; ring
  have h1qm : ∀ m : ℕ, 1 / qExp m = 1 / 2 + 1 / (2 * (2 * (m : ℝ) + 1)) := by
    intro m; unfold qExp
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have hblei_eq1 : θ₁ / 2 + θ₂ / qExp m₂ + θ₃ / qExp m₃ = 1 / qstar := by
    rw [div_eq_mul_one_div θ₂, div_eq_mul_one_div θ₃, h1qm m₂, h1qm m₃, h1qstar]
    dsimp only [θ₁, θ₂, θ₃]
    have h2m2 : 2 * (m₂ : ℝ) + 1 ≠ 0 := by positivity
    have h2m3 : 2 * (m₃ : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h4r3_pos.ne', h2m2, h2m3]; linarith [hsum_m]
  have hblei_eq2 : θ₁ / qExp m₁ + θ₂ / 2 + θ₃ / qExp m₃ = 1 / qstar := by
    rw [div_eq_mul_one_div θ₁, div_eq_mul_one_div θ₃, h1qm m₁, h1qm m₃, h1qstar]
    dsimp only [θ₁, θ₂, θ₃]
    have h2m1 : 2 * (m₁ : ℝ) + 1 ≠ 0 := by positivity
    have h2m3 : 2 * (m₃ : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h4r3_pos.ne', h2m1, h2m3]; linarith [hsum_m]
  have hblei_eq3 : θ₁ / qExp m₁ + θ₂ / qExp m₂ + θ₃ / 2 = 1 / qstar := by
    rw [div_eq_mul_one_div θ₁, div_eq_mul_one_div θ₂, h1qm m₁, h1qm m₂, h1qstar]
    dsimp only [θ₁, θ₂, θ₃]
    have h2m1 : 2 * (m₁ : ℝ) + 1 ≠ 0 := by positivity
    have h2m2 : 2 * (m₂ : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h4r3_pos.ne', h2m1, h2m2]; linarith [hsum_m]
  have hqm_pos : ∀ m : ℕ, 0 < qExp m := fun m => by unfold qExp; positivity
  have hqm_le2 : ∀ m : ℕ, qExp m ≤ 2 := fun m => by
    unfold qExp; rw [div_le_iff₀ (by positivity)]; linarith
  -- Apply Blei's 3-block inequality
  have hblei := blei_three_block s₁ s₂ s₃ a
    (hqm_pos m₁) (hqm_le2 m₁) (hqm_pos m₂) (hqm_le2 m₂) (hqm_pos m₃) (hqm_le2 m₃)
    (by dsimp only [θ₁]; positivity) (by dsimp only [θ₂]; positivity) (by dsimp only [θ₃]; positivity)
    hθsum hqstar_pos hblei_eq1 hblei_eq2 hblei_eq3
  -- Interpolate 1/q_r = (1 - lam) / q* + lam / p_r
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have h1mlam_eq : 1 - lam = ((r : ℝ) + 1) * (4 * (r : ℝ) + 3) / ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 3)) := by
    dsimp only [lam]
    have h4r2 : 4 * (r : ℝ) + 2 ≠ 0 := by linarith
    field_simp [h4r2, h2r1_pos.ne', h2r3_pos.ne']; ring
  have h1mlam_pos : 0 < 1 - lam := by rw [h1mlam_eq]; positivity
  have hinterp : 1 / qExp r = (1 - lam) / qstar + lam / pExp r := by
    rw [div_eq_mul_one_div (1 - lam), h1qstar, h1mlam_eq]
    unfold qExp pExp
    have h4r2 : 4 * (r : ℝ) + 2 ≠ 0 := by linarith
    dsimp only [lam]
    field_simp [hr_pos.ne', hr1_pos.ne', h2r1_pos.ne', h2r3_pos.ne', h4r3_pos.ne', h4r2]
    ring
  -- Hölder interpolation: ‖a‖_{q_r}^{q_r} ≤ ‖a‖_{q*}^{q_r(1 - lam)} * ‖a‖_{p_r}^{q_r lam}
  have hqr_pos : 0 < qExp r := hqm_pos r
  have hpr_pos : 0 < pExp r := by unfold pExp; positivity
  set α_h : ℝ := qExp r * (1 - lam) / qstar
  set β_h : ℝ := qExp r * lam / pExp r
  have hab_h : α_h + β_h = 1 := by
    dsimp only [α_h, β_h]
    calc qExp r * (1 - lam) / qstar + qExp r * lam / pExp r
        = qExp r * ((1 - lam) / qstar + lam / pExp r) := by ring
      _ = qExp r * (1 / qExp r) := by rw [← hinterp]
      _ = 1 := mul_one_div_cancel hqr_pos.ne'
  have hnorm_interp :
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ qExp r ≤
        ((∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ qstar) ^ (1 / qstar)) ^ (qExp r * (1 - lam)) *
        ((∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ pExp r) ^ (1 / pExp r)) ^ (qExp r * lam) := by
    -- Rewrite triple sum as sum over (s₁ ×ˢ s₂) ×ˢ s₃ and apply finset_holder2
    have htrip : ∀ f : ι₁ → ι₂ → ι₃ → ℝ,
        ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, f i₁ i₂ i₃ =
        ∑ p ∈ (s₁ ×ˢ s₂) ×ˢ s₃, f p.1.1 p.1.2 p.2 := by
      intro f
      rw [Finset.sum_product, Finset.sum_product]
    rw [htrip, htrip, htrip]
    have hsplit : ∀ p ∈ (s₁ ×ˢ s₂) ×ˢ s₃,
        |a p.1.1 p.1.2 p.2| ^ qExp r =
          (|a p.1.1 p.1.2 p.2| ^ qstar) ^ α_h * (|a p.1.1 p.1.2 p.2| ^ pExp r) ^ β_h := by
      intro p _
      have habs := abs_nonneg (a p.1.1 p.1.2 p.2)
      rw [← Real.rpow_mul habs, ← Real.rpow_mul habs, ← Real.rpow_add' habs]
      · congr 1
        dsimp only [α_h, β_h]
        field_simp [hqstar_pos.ne', hpr_pos.ne']
        have : qExp r * (1 - lam) + qExp r * lam = qExp r := by ring
        linarith
      · dsimp only [α_h, β_h]; positivity
    rw [Finset.sum_congr rfl hsplit]
    have hh := finset_holder2 ((s₁ ×ˢ s₂) ×ˢ s₃)
      (fun p => |a p.1.1 p.1.2 p.2| ^ qstar) (fun p => |a p.1.1 p.1.2 p.2| ^ pExp r)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by dsimp only [α_h]; positivity) (by dsimp only [β_h]; positivity) hab_h
    have h1 : (∑ p ∈ (s₁ ×ˢ s₂) ×ˢ s₃, |a p.1.1 p.1.2 p.2| ^ qstar) ^ α_h =
        ((∑ p ∈ (s₁ ×ˢ s₂) ×ˢ s₃, |a p.1.1 p.1.2 p.2| ^ qstar) ^ (1 / qstar)) ^ (qExp r * (1 - lam)) := by
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; dsimp only [α_h]; ring
    have h2 : (∑ p ∈ (s₁ ×ˢ s₂) ×ˢ s₃, |a p.1.1 p.1.2 p.2| ^ pExp r) ^ β_h =
        ((∑ p ∈ (s₁ ×ˢ s₂) ×ˢ s₃, |a p.1.1 p.1.2 p.2| ^ pExp r) ^ (1 / pExp r)) ^ (qExp r * lam) := by
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; dsimp only [β_h]; ring
    rw [h1, h2] at hh
    exact hh
  -- Exact sum-to-1 identity for β_j := q_r (1 - lam) θ_j / q_{m_j}
  set β₁ : ℝ := qExp r * (1 - lam) * θ₁ / qExp m₁
  set β₂ : ℝ := qExp r * (1 - lam) * θ₂ / qExp m₂
  set β₃ : ℝ := qExp r * (1 - lam) * θ₃ / qExp m₃
  have hθ1_pos : 0 < θ₁ := by dsimp only [θ₁]; positivity
  have hθ2_pos : 0 < θ₂ := by dsimp only [θ₂]; positivity
  have hθ3_pos : 0 < θ₃ := by dsimp only [θ₃]; positivity
  have hβ1_pos : 0 < β₁ := div_pos (mul_pos (mul_pos hqr_pos h1mlam_pos) hθ1_pos) (hqm_pos m₁)
  have hβ2_pos : 0 < β₂ := div_pos (mul_pos (mul_pos hqr_pos h1mlam_pos) hθ2_pos) (hqm_pos m₂)
  have hβ3_pos : 0 < β₃ := div_pos (mul_pos (mul_pos hqr_pos h1mlam_pos) hθ3_pos) (hqm_pos m₃)
  have hβ_sum : β₁ + β₂ + β₃ = 1 := by
    have hα_sum : θ₁ / qExp m₁ + θ₂ / qExp m₂ + θ₃ / qExp m₃ = (2 * (r : ℝ) + 3) / (4 * (r : ℝ) + 3) := by
      rw [div_eq_mul_one_div θ₁, div_eq_mul_one_div θ₂, div_eq_mul_one_div θ₃,
        h1qm m₁, h1qm m₂, h1qm m₃]
      dsimp only [θ₁, θ₂, θ₃]
      have h2m1 : 2 * (m₁ : ℝ) + 1 ≠ 0 := by positivity
      have h2m2 : 2 * (m₂ : ℝ) + 1 ≠ 0 := by positivity
      have h2m3 : 2 * (m₃ : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h4r3_pos.ne', h2m1, h2m2, h2m3]
      linarith [hsum_m]
    have hfact : β₁ + β₂ + β₃ = qExp r * (1 - lam) * (θ₁ / qExp m₁ + θ₂ / qExp m₂ + θ₃ / qExp m₃) := by
      dsimp only [β₁, β₂, β₃]; ring
    rw [hfact, hα_sum, h1mlam_eq]
    unfold qExp
    field_simp [hr1_pos.ne', h2r1_pos.ne', h2r3_pos.ne', h4r3_pos.ne']
  -- Combine hnorm_interp, hblei, and hBH_a
  have hX1_nn : 0 ≤ X₁ := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) _
  have hX2_nn : 0 ≤ X₂ := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) _
  have hX3_nn : 0 ≤ X₃ := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) _
  have hline3 :
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ qExp r ≤
        (X₁ ^ qExp m₁) ^ β₁ * (X₂ ^ qExp m₂) ^ β₂ * (X₃ ^ qExp m₃) ^ β₃ * B_D ^ (qExp r * lam) := by
    have hb1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (abs_nonneg _) _) _)
      hblei (mul_nonneg hqr_pos.le h1mlam_pos.le)
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hX1_nn _) (Real.rpow_nonneg hX2_nn _))
        (Real.rpow_nonneg hX3_nn _),
      Real.mul_rpow (Real.rpow_nonneg hX1_nn _) (Real.rpow_nonneg hX2_nn _),
      ← Real.rpow_mul hX1_nn, ← Real.rpow_mul hX2_nn, ← Real.rpow_mul hX3_nn] at hb1
    have hb2 := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (abs_nonneg _) _) _)
      hBH_a (mul_nonneg hqr_pos.le hlam_pos.le)
    have hXpow : ∀ (X qm θ β : ℝ), 0 ≤ X → 0 < qm → β = qExp r * (1 - lam) * θ / qm →
        X ^ (θ * (qExp r * (1 - lam))) = (X ^ qm) ^ β := by
      intro X qm θ β hX hqm hβ
      rw [← Real.rpow_mul hX, hβ]
      congr 1; field_simp [hqm.ne']
    rw [hXpow X₁ (qExp m₁) θ₁ β₁ hX1_nn (hqm_pos m₁) rfl,
      hXpow X₂ (qExp m₂) θ₂ β₂ hX2_nn (hqm_pos m₂) rfl,
      hXpow X₃ (qExp m₃) θ₃ β₃ hX3_nn (hqm_pos m₃) rfl] at hb1
    exact hnorm_interp.trans (mul_le_mul hb1 hb2
      (Real.rpow_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _) _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hX1_nn _) _)
        (Real.rpow_nonneg (Real.rpow_nonneg hX2_nn _) _))
        (Real.rpow_nonneg (Real.rpow_nonneg hX3_nn _) _)))
  -- Line 4: Divide by w(r)^{q_r} and factor out B_D^{E(B_D)} and K_poly(d)
  set Z₁ : ℝ := (tauVal m₁) ^ (d₁ * qExp m₁) * X₁ ^ qExp m₁ / (levelWeight γ B_D m₁) ^ qExp m₁
  set Z₂ : ℝ := (tauVal m₂) ^ (d₂ * qExp m₂) * X₂ ^ qExp m₂ / (levelWeight γ B_D m₂) ^ qExp m₂
  set Z₃ : ℝ := (tauVal m₃) ^ (d₃ * qExp m₃) * X₃ ^ qExp m₃ / (levelWeight γ B_D m₃) ^ qExp m₃
  have htau_pos : ∀ m : ℕ, 1 ≤ m → 0 < tauVal m := fun m hm => by
    unfold tauVal
    exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (by omega : 0 < m)) (by positivity))
  have hwr_pos : 0 < (levelWeight γ B_D r) ^ qExp r :=
    Real.rpow_pos_of_pos (levelWeight_pos hB_pos (by omega)) _
  have hwm1_pos : 0 < (levelWeight γ B_D m₁) ^ qExp m₁ :=
    Real.rpow_pos_of_pos (levelWeight_pos hB_pos (by omega)) _
  have hwm2_pos : 0 < (levelWeight γ B_D m₂) ^ qExp m₂ :=
    Real.rpow_pos_of_pos (levelWeight_pos hB_pos (by omega)) _
  have hwm3_pos : 0 < (levelWeight γ B_D m₃) ^ qExp m₃ :=
    Real.rpow_pos_of_pos (levelWeight_pos hB_pos (by omega)) _
  have hZ1_nn : 0 ≤ Z₁ := div_nonneg (mul_nonneg (Real.rpow_nonneg (htau_pos m₁ (by omega)).le _) (Real.rpow_nonneg hX1_nn _)) hwm1_pos.le
  have hZ2_nn : 0 ≤ Z₂ := div_nonneg (mul_nonneg (Real.rpow_nonneg (htau_pos m₂ (by omega)).le _) (Real.rpow_nonneg hX2_nn _)) hwm2_pos.le
  have hZ3_nn : 0 ≤ Z₃ := div_nonneg (mul_nonneg (Real.rpow_nonneg (htau_pos m₃ (by omega)).le _) (Real.rpow_nonneg hX3_nn _)) hwm3_pos.le
  -- Bound B_D exponent E(B_D) ≤ 0 and K_poly(d) ≤ K_bound
  set E_BD : ℝ := qExp r * (lam + 1 / (r : ℝ) - (1 - lam) * (θ₁ / (m₁ : ℝ) + θ₂ / (m₂ : ℝ) + θ₃ / (m₃ : ℝ)))
  have hE_neg : E_BD ≤ 0 := line4_BD_exp_nonpos hr hbal
  have hBD_le1 : B_D ^ E_BD ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB hE_neg
  set K_poly : ℝ :=
    ((r : ℝ) ^ (-γ * qExp r * lam)) *
    ((((m₁ : ℝ) / (r : ℝ)) ^ θ₁ * ((m₂ : ℝ) / (r : ℝ)) ^ θ₂ * ((m₃ : ℝ) / (r : ℝ)) ^ θ₃) ^ (γ * qExp r * (1 - lam))) *
    ((((tauVal m₁) ^ (-(d₁ : ℝ))) ^ θ₁ * ((tauVal m₂) ^ (-(d₂ : ℝ))) ^ θ₂ *
      ((tauVal m₃) ^ (-(d₃ : ℝ))) ^ θ₃) ^ (qExp r * (1 - lam)))
  have hK_poly_le : K_poly ≤ K_bound := line4_Kpoly_bound hr hbal hγ hK
  -- Algebraic identity via line4_algebraic_factor
  have hfactor_all :
      ((X₁ ^ qExp m₁) ^ β₁ * (X₂ ^ qExp m₂) ^ β₂ * (X₃ ^ qExp m₃) ^ β₃ * B_D ^ (qExp r * lam)) /
        (levelWeight γ B_D r) ^ qExp r =
      B_D ^ E_BD * K_poly * (Z₁ ^ β₁ * Z₂ ^ β₂ * Z₃ ^ β₃) :=
    line4_algebraic_factor hr hbal hB_pos hX1_nn hX2_nn hX3_nn
  -- Weighted AM–GM: Z₁^β₁ Z₂^β₂ Z₃^β₃ ≤ β₁ Z₁ + β₂ Z₂ + β₃ Z₃ ≤ (10/21) (Z₁ + Z₂ + Z₃)
  have hamgm_Z : Z₁ ^ β₁ * Z₂ ^ β₂ * Z₃ ^ β₃ ≤ β₁ * Z₁ + β₂ * Z₂ + β₃ * Z₃ := by
    have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin 3))
      (![β₁, β₂, β₃]) (![Z₁, Z₂, Z₃])
      (fun j _ => by fin_cases j <;> simp [hβ1_pos.le, hβ2_pos.le, hβ3_pos.le])
      (by simp [Fin.sum_univ_three, hβ_sum])
      (fun j _ => by fin_cases j <;> simp [hZ1_nn, hZ2_nn, hZ3_nn])
    simpa [Fin.prod_univ_three, Fin.sum_univ_three, mul_assoc] using h
  have hβ1_le : β₁ ≤ 10 / 21 := line4_beta_le hr hm1_ge2 (by omega) (by omega)
  have hβ2_le : β₂ ≤ 10 / 21 := line4_beta_le hr hm2_ge2 (by omega) (by omega)
  have hβ3_le : β₃ ≤ 10 / 21 := line4_beta_le hr hm3_ge2 (by omega) (by omega)
  have hZ_lin : β₁ * Z₁ + β₂ * Z₂ + β₃ * Z₃ ≤ (10 / 21 : ℝ) * (Z₁ + Z₂ + Z₃) := by
    nlinarith only [hβ1_le, hβ2_le, hβ3_le, hZ1_nn, hZ2_nn, hZ3_nn]
  have hK_nn : 0 ≤ K_poly := by
    dsimp only [K_poly]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₁) _) _)
        (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₂) _) _))
        (Real.rpow_nonneg (Real.rpow_nonneg (tauVal_nonneg m₃) _) _)) _)
  have hKbound_nn : 0 ≤ K_bound := hK_nn.trans hK_poly_le
  -- Final assembly
  calc (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, |a i₁ i₂ i₃| ^ qExp r) / (levelWeight γ B_D r) ^ qExp r
      ≤ ((X₁ ^ qExp m₁) ^ β₁ * (X₂ ^ qExp m₂) ^ β₂ * (X₃ ^ qExp m₃) ^ β₃ * B_D ^ (qExp r * lam)) /
          (levelWeight γ B_D r) ^ qExp r :=
        div_le_div_of_nonneg_right hline3 hwr_pos.le
    _ = B_D ^ E_BD * K_poly * (Z₁ ^ β₁ * Z₂ ^ β₂ * Z₃ ^ β₃) := hfactor_all
    _ ≤ 1 * K_bound * ((10 / 21 : ℝ) * (Z₁ + Z₂ + Z₃)) := by
        apply mul_le_mul (mul_le_mul hBD_le1 hK_poly_le hK_nn zero_le_one)
          (hamgm_Z.trans hZ_lin)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hZ1_nn _) (Real.rpow_nonneg hZ2_nn _))
            (Real.rpow_nonneg hZ3_nn _))
          (mul_nonneg zero_le_one hKbound_nn)
    _ = K_bound * (10 / 21 : ℝ) * (Z₁ + Z₂ + Z₃) := by ring

/-! ### Section 7: Line 5 (Balanced-Window Contraction & Multinomial Probability Lower Bound) -/

/-- Fast exact binomial coefficient `Nat.descFactorial n k / Nat.factorial k` for kernel `decide`. -/
def fastChoose (n k : ℕ) : ℕ := Nat.descFactorial n k / Nat.factorial k

lemma fastChoose_eq_choose (n k : ℕ) : fastChoose n k = Nat.choose n k := by
  unfold fastChoose
  exact (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Number of balanced 3-colorings `c : Fin r → Fin 3` landing in `C_r(3)`. -/
def fastBalancedCount (r : ℕ) : ℕ :=
  (Finset.range (r + 1)).sum fun d1 =>
    (Finset.range (r + 1 - d1)).sum fun d2 =>
      let d3 := r - d1 - d2
      if 1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ d3 ∧ r ≤ 6 * d1 ∧ 2 * d1 ≤ r ∧
         r ≤ 6 * d2 ∧ 2 * d2 ≤ r ∧ r ≤ 6 * d3 ∧ 2 * d3 ≤ r then
        fastChoose r d1 * fastChoose (r - d1) d2
      else 0

private lemma balancedCount_small_r3 : ∀ r ∈ Finset.Icc 3 33, 2 * 3 ^ r ≤ 9 * fastBalancedCount r := by
  decide

private lemma balancedCount_small_r4 : ∀ r ∈ Finset.Icc 4 33, 2 * 3 ^ r ≤ 7 * fastBalancedCount r := by
  decide

/-- Number of maps `c : S → Fin 3` (`|S| = r`) with fiber counts `(d₁, d₂, d₃)` equals
`C(r, d₁) * C(r - d₁, d₂)` whenever `d₁ + d₂ + d₃ = r`. -/
private lemma card_colorings_with_counts {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {d₁ d₂ d₃ : ℕ} (hsum : d₁ + d₂ + d₃ = S.card) :
    (Finset.univ.filter (fun c : {x // x ∈ S} → Fin 3 =>
      (Finset.univ.filter (fun x => c x = 0)).card = d₁ ∧
      (Finset.univ.filter (fun x => c x = 1)).card = d₂ ∧
      (Finset.univ.filter (fun x => c x = 2)).card = d₃)).card =
      Nat.choose S.card d₁ * Nat.choose (S.card - d₁) d₂ := by
  -- Biject with pairs (A₁ ∈ univ.powersetCard d₁, A₂ ∈ (univ \ A₁).powersetCard d₂)
  set U := (Finset.univ : Finset {x // x ∈ S})
  have hUcard : U.card = S.card := Fintype.card_coe S
  have hsigma :
      (Finset.univ.filter (fun c : {x // x ∈ S} → Fin 3 =>
        (Finset.univ.filter (fun x => c x = 0)).card = d₁ ∧
        (Finset.univ.filter (fun x => c x = 1)).card = d₂ ∧
        (Finset.univ.filter (fun x => c x = 2)).card = d₃)).card =
      ((U.powersetCard d₁).sigma fun A₁ => (U \ A₁).powersetCard d₂).card := by
    refine Finset.card_bij
      (fun c _ => ⟨U.filter (fun x => c x = 0), U.filter (fun x => c x = 1)⟩) ?_ ?_ ?_
    · intro c hc
      rcases (mem_filter.mp hc).2 with ⟨h0, h1, _⟩
      rw [mem_sigma, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨filter_subset _ _, h0⟩, ⟨?_, h1⟩⟩
      intro x hx
      rw [mem_sdiff]
      refine ⟨mem_univ x, fun h => ?_⟩
      have h0x := (mem_filter.mp h).2
      have h1x := (mem_filter.mp hx).2
      rw [h0x] at h1x; exact absurd h1x (by decide)
    · intro c₁ _ c₂ _ heq
      have h0 : U.filter (fun x => c₁ x = 0) = U.filter (fun x => c₂ x = 0) := congrArg Sigma.fst heq
      have h1 : U.filter (fun x => c₁ x = 1) = U.filter (fun x => c₂ x = 1) := by
        simpa using congrArg Sigma.snd heq
      funext x
      have hiff0 : c₁ x = 0 ↔ c₂ x = 0 := by
        simpa [U] using congrArg (fun A => x ∈ A) h0
      have hiff1 : c₁ x = 1 ↔ c₂ x = 1 := by
        simpa [U] using congrArg (fun A => x ∈ A) h1
      have hfin : ∀ a b : Fin 3, (a = 0 ↔ b = 0) → (a = 1 ↔ b = 1) → a = b := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      exact hfin (c₁ x) (c₂ x) hiff0 hiff1
    · intro p hp
      rw [mem_sigma, mem_powersetCard, mem_powersetCard] at hp
      rcases hp with ⟨⟨_, hA1c⟩, ⟨hA2sub, hA2c⟩⟩
      refine ⟨fun x => if x ∈ p.1 then 0 else if x ∈ p.2 then 1 else 2, ?_, ?_⟩
      · have hdisj : Disjoint p.1 p.2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (mem_sdiff.mp (hA2sub hx2)).2 hx1
        have hf0 : U.filter (fun x => (if x ∈ p.1 then (0 : Fin 3) else if x ∈ p.2 then 1 else 2) = 0) = p.1 := by
          ext x; simp only [U, mem_filter, mem_univ, true_and]
          by_cases hx1 : x ∈ p.1
          · simp [hx1]
          · by_cases hx2 : x ∈ p.2 <;> simp [hx1, hx2]
        have hf1 : U.filter (fun x => (if x ∈ p.1 then (0 : Fin 3) else if x ∈ p.2 then 1 else 2) = 1) = p.2 := by
          ext x; simp only [U, mem_filter, mem_univ, true_and]
          by_cases hx1 : x ∈ p.1
          · have hx2 : x ∉ p.2 := Finset.disjoint_left.mp hdisj hx1
            simp [hx1, hx2]
          · by_cases hx2 : x ∈ p.2 <;> simp [hx1, hx2]
        have hf2 : U.filter (fun x => (if x ∈ p.1 then (0 : Fin 3) else if x ∈ p.2 then 1 else 2) = 2) = U \ (p.1 ∪ p.2) := by
          ext x; simp only [U, mem_filter, mem_univ, true_and, mem_sdiff, mem_union]
          by_cases hx1 : x ∈ p.1
          · simp [hx1]
          · by_cases hx2 : x ∈ p.2 <;> simp [hx1, hx2]
        rw [mem_filter]
        refine ⟨mem_univ _, by rw [hf0, hA1c], by rw [hf1, hA2c], ?_⟩
        rw [hf2, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hdisj, hUcard, hA1c, hA2c]
        omega
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · ext x; simp only [U, mem_filter, mem_univ, true_and]
          by_cases hx1 : x ∈ p.1
          · simp [hx1]
          · by_cases hx2 : x ∈ p.2 <;> simp [hx1, hx2]
        · have hdisj : Disjoint p.1 p.2 := by
            rw [Finset.disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (hA2sub hx2)).2 hx1
          ext x; simp only [U, mem_filter, mem_univ, true_and]
          by_cases hx1 : x ∈ p.1
          · have hx2 : x ∉ p.2 := Finset.disjoint_left.mp hdisj hx1
            simp [hx1, hx2]
          · by_cases hx2 : x ∈ p.2 <;> simp [hx1, hx2]
  rw [hsigma, Finset.card_sigma]
  have hinner : ∀ A₁ ∈ U.powersetCard d₁, ((U \ A₁).powersetCard d₂).card = Nat.choose (S.card - d₁) d₂ := by
    intro A₁ hA₁
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (mem_powersetCard.mp hA₁).1,
      hUcard, (mem_powersetCard.mp hA₁).2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, hUcard, smul_eq_mul]

/-- Exact second central moment of `Bin(r, 1/3)` over all `3^r` colorings `c : Fin r → Fin 3`. -/
private lemma binom_third_variance (r : ℕ) (j : Fin 3) :
    ∑ c : Fin r → Fin 3,
      (((Finset.univ.filter (fun x : Fin r => c x = j)).card : ℝ) - (r : ℝ) / 3) ^ 2 =
      (2 * (r : ℝ) / 9) * (3 : ℝ) ^ r := by
  let ind : (Fin r → Fin 3) → Fin r → ℝ := fun c x => (if c x = j then (1 : ℝ) else 0) - 1 / 3
  have hrew : ∀ c : Fin r → Fin 3,
      (((Finset.univ.filter (fun x : Fin r => c x = j)).card : ℝ) - (r : ℝ) / 3) ^ 2 =
      ∑ x : Fin r, ∑ y : Fin r, ind c x * ind c y := by
    intro c
    have hsum : ((Finset.univ.filter (fun x : Fin r => c x = j)).card : ℝ) - (r : ℝ) / 3 =
        ∑ x : Fin r, ind c x := by
      dsimp only [ind]
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hsum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  simp_rw [hrew]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  have hper_xy : ∀ x y : Fin r,
      ∑ c : Fin r → Fin 3, ind c x * ind c y = if x = y then (2 / 9 : ℝ) * (3 : ℝ) ^ r else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      -- Split c into c x and c|_{univ \ {x}}
      let eqv : (Fin r → Fin 3) ≃ Fin 3 × ({z : Fin r // z ≠ x} → Fin 3) :=
        { toFun := fun c => (c x, fun z => c z.1)
          invFun := fun p z => if hz : z = x then p.1 else p.2 ⟨z, hz⟩
          left_inv := fun c => by
            funext z; dsimp only
            split_ifs with hz
            · subst hz; rfl
            · rfl
          right_inv := fun ⟨a, g⟩ => by
            refine Prod.ext (by simp) (funext fun z => by simp [z.2]) }
      rw [Fintype.sum_equiv eqv _ (fun p => ((if p.1 = j then (1 : ℝ) else 0) - 1 / 3) ^ 2) (fun c => by
        change ((if c x = j then (1 : ℝ) else 0) - 1 / 3) * ((if c x = j then (1 : ℝ) else 0) - 1 / 3) =
          ((if c x = j then (1 : ℝ) else 0) - 1 / 3) ^ 2
        ring)]
      rw [Fintype.sum_prod_type]
      dsimp only
      have hcard_rest : Fintype.card ({z : Fin r // z ≠ x} → Fin 3) = 3 ^ (r - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique]
      have h3pow : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := by
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ x))
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        ring
      have hsum_a : ∑ a : Fin 3, ((if a = j then (1 : ℝ) else 0) - 1 / 3) ^ 2 = 2 / 3 := by
        fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
      have hinner :
          ∑ a : Fin 3, ∑ _g : ({z : Fin r // z ≠ x} → Fin 3),
              ((if a = j then (1 : ℝ) else 0) - 1 / 3) ^ 2 =
          ∑ a : Fin 3, ((3 ^ (r - 1) : ℕ) : ℝ) * (((if a = j then (1 : ℝ) else 0) - 1 / 3) ^ 2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_const, Finset.card_univ, hcard_rest, nsmul_eq_mul]
      rw [hinner, ← Finset.mul_sum, hsum_a, h3pow]
      push_cast; ring
    · rw [if_neg hxy]
      -- Split c into (c x, c y, rest)
      let eqv : (Fin r → Fin 3) ≃ Fin 3 × Fin 3 × ({z : Fin r // z ≠ x ∧ z ≠ y} → Fin 3) :=
        { toFun := fun c => (c x, c y, fun z => c z.1)
          invFun := fun p z =>
            if hx : z = x then p.1 else if hy : z = y then p.2.1 else p.2.2 ⟨z, hx, hy⟩
          left_inv := fun c => by
            funext z; dsimp only
            by_cases hx : z = x
            · subst hx; simp
            · by_cases hy : z = y
              · subst hy; simp [hx]
              · simp [hx, hy]
          right_inv := fun ⟨a, b, g⟩ => by
            refine Prod.ext (by simp) (Prod.ext (by simp [Ne.symm hxy]) (funext fun z => by simp [z.2.1, z.2.2])) }
      rw [Fintype.sum_equiv eqv _ (fun p =>
          ((if p.1 = j then (1 : ℝ) else 0) - 1 / 3) * ((if p.2.1 = j then (1 : ℝ) else 0) - 1 / 3))
        (fun c => by dsimp only [eqv, ind]; rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hsum0 : ∑ a : Fin 3, ((if a = j then (1 : ℝ) else 0) - 1 / 3) = 0 := by
        fin_cases j <;> simp
      have hpull :
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ _g : {z : Fin r // z ≠ x ∧ z ≠ y} → Fin 3,
            ((if a = j then (1 : ℝ) else 0) - 1 / 3) * ((if b = j then (1 : ℝ) else 0) - 1 / 3) =
          (∑ a : Fin 3, ((if a = j then (1 : ℝ) else 0) - 1 / 3)) *
            ∑ b : Fin 3, ∑ _g : {z : Fin r // z ≠ x ∧ z ≠ y} → Fin 3,
              ((if b = j then (1 : ℝ) else 0) - 1 / 3) := by
        symm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
      rw [hpull, hsum0, zero_mul]
  have hdiag : ∀ x : Fin r, ∑ y : Fin r, ∑ c : Fin r → Fin 3, ind c x * ind c y =
      (2 / 9 : ℝ) * (3 : ℝ) ^ r := by
    intro x
    simp_rw [hper_xy x]
    simp
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Multinomial probability lower bound on balanced 3-partitions of any `S : Finset (Fin n)` of size `r`:
- `r ≥ 3 ⟹ #{π : Fin n → Fin 3 | counts(π, S) ∈ C_r(3)} ≥ (2/9) * 3^n`
- `r ≥ 4 ⟹ #{π : Fin n → Fin 3 | counts(π, S) ∈ C_r(3)} ≥ (2/7) * 3^n`. -/
lemma balanced_partition_count_lower {n r : ℕ} (S : Finset (Fin n)) (hS : S.card = r)
    {pmin : ℝ} (hp : (3 ≤ r ∧ pmin = 2 / 9) ∨ (4 ≤ r ∧ pmin = 2 / 7)) :
    pmin * (3 : ℝ) ^ n ≤
      ((Finset.univ.filter (fun π : Fin n → Fin 3 =>
        isBalancedTriple r
          (S.filter (fun i => π i = 0)).card
          (S.filter (fun i => π i = 1)).card
          (S.filter (fun i => π i = 2)).card)).card : ℝ) := by
  have hr3 : 3 ≤ r := by rcases hp with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  -- Factor out π|_{Sᶜ} (3^{n - r} choices) so count = (# balanced colorings on S) * 3^{n - r}
  let eqv : (Fin n → Fin 3) ≃ ({i // i ∈ S} → Fin 3) × ({i // i ∉ S} → Fin 3) :=
    { toFun := fun π => (fun i => π i.1, fun i => π i.1)
      invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun π => by funext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨c, g⟩ => by ext i <;> simp [i.2] }
  have hcnt_eq : ∀ (π : Fin n → Fin 3) (j : Fin 3),
      (S.filter (fun i => π i = j)).card =
      (Finset.univ.filter (fun i : {i // i ∈ S} => π i.1 = j)).card := by
    intro π j
    refine Finset.card_bij (fun i hi => ⟨i, (mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi; rw [mem_filter]; exact ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro ⟨i, hiS⟩ hi; exact ⟨i, mem_filter.mpr ⟨hiS, (mem_filter.mp hi).2⟩, rfl⟩
  have hprod_card :
      (Finset.univ.filter (fun π : Fin n → Fin 3 =>
        isBalancedTriple r
          (S.filter (fun i => π i = 0)).card
          (S.filter (fun i => π i = 1)).card
          (S.filter (fun i => π i = 2)).card)).card =
      (Finset.univ.filter (fun c : {i // i ∈ S} → Fin 3 =>
        isBalancedTriple r
          (Finset.univ.filter (fun i => c i = 0)).card
          (Finset.univ.filter (fun i => c i = 1)).card
          (Finset.univ.filter (fun i => c i = 2)).card)).card * 3 ^ (n - r) := by
    have hbij :
        (Finset.univ.filter (fun π : Fin n → Fin 3 =>
          isBalancedTriple r
            (S.filter (fun i => π i = 0)).card
            (S.filter (fun i => π i = 1)).card
            (S.filter (fun i => π i = 2)).card)).card =
        ((Finset.univ.filter (fun c : {i // i ∈ S} → Fin 3 =>
          isBalancedTriple r
            (Finset.univ.filter (fun i => c i = 0)).card
            (Finset.univ.filter (fun i => c i = 1)).card
            (Finset.univ.filter (fun i => c i = 2)).card)) ×ˢ
          (Finset.univ : Finset ({i // i ∉ S} → Fin 3))).card := by
      refine Finset.card_bij (fun π _ => eqv π) ?_ ?_ ?_
      · intro π hπ
        rw [mem_product, mem_filter]
        refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
        have h := (mem_filter.mp hπ).2
        rwa [hcnt_eq π 0, hcnt_eq π 1, hcnt_eq π 2] at h
      · intro π₁ _ π₂ _ h; exact eqv.injective h
      · intro p hp
        rw [mem_product, mem_filter] at hp
        refine ⟨eqv.symm p, ?_, eqv.apply_symm_apply p⟩
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [hcnt_eq (eqv.symm p) 0, hcnt_eq (eqv.symm p) 1, hcnt_eq (eqv.symm p) 2]
        simpa [eqv] using hp.1.2
    rw [hbij, card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  rw [hprod_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hrle : r ≤ n := by rw [← hS]; simpa using Finset.card_le_univ S
  have h3split : (3 : ℝ) ^ n = (3 : ℝ) ^ r * (3 : ℝ) ^ (n - r) := by
    rw [← pow_add]; congr 1; omega
  rw [h3split, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  -- Now prove pmin * 3^r ≤ #(balanced colorings on S)
  -- Transfer {i // i ∈ S} ≃ Fin r via orderIsoOfFin
  let iso : Fin r ≃ {i // i ∈ S} := (S.orderIsoOfFin hS).toEquiv
  have hcard_fin :
      (Finset.univ.filter (fun c : {i // i ∈ S} → Fin 3 =>
        isBalancedTriple r
          (Finset.univ.filter (fun i => c i = 0)).card
          (Finset.univ.filter (fun i => c i = 1)).card
          (Finset.univ.filter (fun i => c i = 2)).card)).card =
      (Finset.univ.filter (fun c : Fin r → Fin 3 =>
        isBalancedTriple r
          (Finset.univ.filter (fun i => c i = 0)).card
          (Finset.univ.filter (fun i => c i = 1)).card
          (Finset.univ.filter (fun i => c i = 2)).card)).card := by
    have hcnt_iso : ∀ (c : {i // i ∈ S} → Fin 3) (j : Fin 3),
        (Finset.univ.filter (fun i : {i // i ∈ S} => c i = j)).card =
        (Finset.univ.filter (fun t : Fin r => c (iso t) = j)).card := fun c j =>
      (Finset.card_bij (fun t _ => iso t)
        (fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)
        (fun _ _ _ _ h => iso.injective h)
        (fun i hi => ⟨iso.symm i, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hi).2⟩,
          iso.apply_symm_apply i⟩)).symm
    refine Finset.card_bij (fun c _ => fun t => c (iso t)) ?_ ?_ ?_
    · intro c hc
      rw [mem_filter] at hc ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hcnt_iso c 0, hcnt_iso c 1, hcnt_iso c 2] at hc
      exact hc.2
    · intro c₁ _ c₂ _ h
      funext i
      have := congrFun h (iso.symm i)
      simpa using this
    · intro c' hc'
      refine ⟨fun i => c' (iso.symm i), ?_, by funext t; simp⟩
      rw [mem_filter] at hc' ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hcnt_iso _ 0, hcnt_iso _ 1, hcnt_iso _ 2]
      simpa using hc'.2
  by_cases hsmall : r ≤ 33
  · -- Exact evaluation via fastBalancedCount and kernel decide
    have hexact :
        (Finset.univ.filter (fun c : {i // i ∈ S} → Fin 3 =>
          isBalancedTriple r
            (Finset.univ.filter (fun i => c i = 0)).card
            (Finset.univ.filter (fun i => c i = 1)).card
            (Finset.univ.filter (fun i => c i = 2)).card)).card =
        fastBalancedCount r := by
      -- Partition balanced colorings by (d₁, d₂)
      unfold fastBalancedCount
      have hpart :
          (Finset.univ.filter (fun c : {i // i ∈ S} → Fin 3 =>
            isBalancedTriple r
              (Finset.univ.filter (fun i => c i = 0)).card
              (Finset.univ.filter (fun i => c i = 1)).card
              (Finset.univ.filter (fun i => c i = 2)).card)).card =
          ∑ d₁ ∈ Finset.range (r + 1), ∑ d₂ ∈ Finset.range (r + 1 - d₁),
            if 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ r - d₁ - d₂ ∧ r ≤ 6 * d₁ ∧ 2 * d₁ ≤ r ∧
               r ≤ 6 * d₂ ∧ 2 * d₂ ≤ r ∧ r ≤ 6 * (r - d₁ - d₂) ∧ 2 * (r - d₁ - d₂) ≤ r then
              (Finset.univ.filter (fun c : {i // i ∈ S} → Fin 3 =>
                (Finset.univ.filter (fun x => c x = 0)).card = d₁ ∧
                (Finset.univ.filter (fun x => c x = 1)).card = d₂ ∧
                (Finset.univ.filter (fun x => c x = 2)).card = r - d₁ - d₂)).card
            else 0 := by
        -- Standard disjoint fiber count over (d₁, d₂)
        set B := Finset.univ.filter (fun c : {i // i ∈ S} → Fin 3 =>
          isBalancedTriple r
            (Finset.univ.filter (fun i => c i = 0)).card
            (Finset.univ.filter (fun i => c i = 1)).card
            (Finset.univ.filter (fun i => c i = 2)).card)
        set idx := (Finset.range (r + 1)).sigma fun d₁ => Finset.range (r + 1 - d₁)
        have hfib : B = idx.biUnion fun p =>
            if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 1 ≤ r - p.1 - p.2 ∧ r ≤ 6 * p.1 ∧ 2 * p.1 ≤ r ∧
               r ≤ 6 * p.2 ∧ 2 * p.2 ≤ r ∧ r ≤ 6 * (r - p.1 - p.2) ∧ 2 * (r - p.1 - p.2) ≤ r then
              Finset.univ.filter (fun c : {i // i ∈ S} → Fin 3 =>
                (Finset.univ.filter (fun x => c x = 0)).card = p.1 ∧
                (Finset.univ.filter (fun x => c x = 1)).card = p.2 ∧
                (Finset.univ.filter (fun x => c x = 2)).card = r - p.1 - p.2)
            else ∅ := by
          ext c
          simp only [B, idx, mem_filter, mem_univ, true_and, mem_biUnion, mem_sigma, mem_range]
          constructor
          · intro hbal
            set d₁ := (Finset.univ.filter (fun i => c i = 0)).card
            set d₂ := (Finset.univ.filter (fun i => c i = 1)).card
            set d₃ := (Finset.univ.filter (fun i => c i = 2)).card
            rcases hbal with ⟨h1, h2, h3, hsum, h61, h21, h62, h22, h63, h23⟩
            have hd3 : r - d₁ - d₂ = d₃ := by omega
            refine ⟨⟨d₁, d₂⟩, ?_, ?_⟩
            · dsimp only; exact ⟨by omega, by omega⟩
            · dsimp only
              rw [if_pos ⟨h1, h2, by omega, h61, h21, h62, h22, by omega, by omega⟩]
              exact mem_filter.mpr ⟨mem_univ c, rfl, rfl, hd3.symm⟩
          · rintro ⟨⟨d₁, d₂⟩, ⟨hd1, hd2⟩, hc⟩
            split_ifs at hc with hcond
            · rcases (mem_filter.mp hc).2 with ⟨hc0, hc1, hc2⟩
              rw [hc0, hc1, hc2]
              rcases hcond with ⟨h1, h2, h3, h61, h21, h62, h22, h63, h23⟩
              exact ⟨h1, h2, h3, by omega, h61, h21, h62, h22, h63, h23⟩
            · simp at hc
        rw [hfib, Finset.card_biUnion]
        · rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          split_ifs <;> simp
        · intro p₁ _ p₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro c hc1 hc2
          split_ifs at hc1 hc2
          · rcases (mem_filter.mp hc1).2 with ⟨a1, b1, _⟩
            rcases (mem_filter.mp hc2).2 with ⟨a2, b2, _⟩
            exact hne (Sigma.ext (a1.symm.trans a2) (heq_of_eq (b1.symm.trans b2)))
          · simp at hc2
          · simp at hc1
          · simp at hc1
      rw [hpart]
      refine Finset.sum_congr rfl fun d₁ hd1 => Finset.sum_congr rfl fun d₂ hd2 => ?_
      dsimp only
      split_ifs with hcond
      · have hsum : d₁ + d₂ + (r - d₁ - d₂) = S.card := by
          rw [hS]; rw [mem_range] at hd1 hd2; omega
        rw [card_colorings_with_counts S hsum, hS, fastChoose_eq_choose, fastChoose_eq_choose]
      · rfl
    rw [hexact]
    rcases hp with ⟨hr3', rfl⟩ | ⟨hr4', rfl⟩
    · have hnat := balancedCount_small_r3 r (Finset.mem_Icc.mpr ⟨hr3', hsmall⟩)
      have hreal : (2 : ℝ) * (3 : ℝ) ^ r ≤ 9 * (fastBalancedCount r : ℝ) := by exact_mod_cast hnat
      linarith
    · have hnat := balancedCount_small_r4 r (Finset.mem_Icc.mpr ⟨hr4', hsmall⟩)
      have hreal : (2 : ℝ) * (3 : ℝ) ^ r ≤ 7 * (fastBalancedCount r : ℝ) := by exact_mod_cast hnat
      linarith
  · -- Large r ≥ 34: Chebyshev inequality on binom_third_variance
    push Not at hsmall
    have hr34 : 34 ≤ r := by omega
    rw [hcard_fin]
    -- Every c : Fin r → Fin 3 failing isBalancedTriple has some j with |N_j(c) - r/3| > r/6
    set Good := Finset.univ.filter (fun c : Fin r → Fin 3 =>
      isBalancedTriple r
        (Finset.univ.filter (fun i => c i = 0)).card
        (Finset.univ.filter (fun i => c i = 1)).card
        (Finset.univ.filter (fun i => c i = 2)).card)
    set Bad : Fin 3 → Finset (Fin r → Fin 3) := fun j =>
      Finset.univ.filter (fun c : Fin r → Fin 3 =>
        ((r : ℝ) / 6) ^ 2 < (((Finset.univ.filter (fun i : Fin r => c i = j)).card : ℝ) - (r : ℝ) / 3) ^ 2)
    have hcover : Finset.univ \ Good ⊆ Bad 0 ∪ Bad 1 ∪ Bad 2 := by
      intro c hc
      rw [mem_sdiff, mem_filter] at hc
      have hnotbal : ¬ isBalancedTriple r
          (Finset.univ.filter (fun i => c i = 0)).card
          (Finset.univ.filter (fun i => c i = 1)).card
          (Finset.univ.filter (fun i => c i = 2)).card := fun h => hc.2 ⟨mem_univ c, h⟩
      set d₀ := (Finset.univ.filter (fun i : Fin r => c i = 0)).card
      set d₁ := (Finset.univ.filter (fun i : Fin r => c i = 1)).card
      set d₂ := (Finset.univ.filter (fun i : Fin r => c i = 2)).card
      have hdsum : d₀ + d₁ + d₂ = r := by
        have hpart : (Finset.univ : Finset (Fin r)) =
            Finset.univ.filter (fun i => c i = 0) ∪
            Finset.univ.filter (fun i => c i = 1) ∪
            Finset.univ.filter (fun i => c i = 2) := by
          ext i; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
          have h3 : ∀ v : Fin 3, (v = 0 ∨ v = 1) ∨ v = 2 := by intro v; fin_cases v <;> decide
          exact h3 (c i)
        have hdisj01 : Disjoint (Finset.univ.filter (fun i : Fin r => c i = 0))
            (Finset.univ.filter (fun i : Fin r => c i = 1)) := by
          rw [Finset.disjoint_left]; intro i h0 h1
          have a0 := (mem_filter.mp h0).2; have a1 := (mem_filter.mp h1).2
          rw [a0] at a1; exact absurd a1 (by decide)
        have hdisj012 : Disjoint (Finset.univ.filter (fun i : Fin r => c i = 0) ∪
            Finset.univ.filter (fun i : Fin r => c i = 1))
            (Finset.univ.filter (fun i : Fin r => c i = 2)) := by
          rw [Finset.disjoint_left]; intro i h01 h2
          have a2 := (mem_filter.mp h2).2
          rcases mem_union.mp h01 with h0 | h1
          · have a0 := (mem_filter.mp h0).2; rw [a0] at a2; exact absurd a2 (by decide)
          · have a1 := (mem_filter.mp h1).2; rw [a1] at a2; exact absurd a2 (by decide)
        have hc_eq := congrArg Finset.card hpart
        rw [Finset.card_fin, Finset.card_union_of_disjoint hdisj012,
          Finset.card_union_of_disjoint hdisj01] at hc_eq
        exact hc_eq.symm
      -- Since r ≥ 34, failing isBalancedTriple implies some d_j < r/6 or 2 d_j > r
      have hex_bad : (6 * d₀ < r ∨ r < 2 * d₀) ∨ (6 * d₁ < r ∨ r < 2 * d₁) ∨ (6 * d₂ < r ∨ r < 2 * d₂) := by
        by_contra h
        push Not at h
        rcases h with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
        exact hnotbal ⟨by omega, by omega, by omega, hdsum, a0, b0, a1, b1, a2, b2⟩
      have hbad_mem : ∀ (j : Fin 3),
          (6 * (Finset.univ.filter (fun i : Fin r => c i = j)).card < r ∨
           r < 2 * (Finset.univ.filter (fun i : Fin r => c i = j)).card) → c ∈ Bad j := by
        intro j hdj
        rw [mem_filter]
        refine ⟨mem_univ c, ?_⟩
        rcases hdj with hlo | hhi
        · have h1 : 6 * ((Finset.univ.filter (fun i : Fin r => c i = j)).card : ℝ) < (r : ℝ) := by
            exact_mod_cast hlo
          nlinarith
        · have h1 : (r : ℝ) < 2 * ((Finset.univ.filter (fun i : Fin r => c i = j)).card : ℝ) := by
            exact_mod_cast hhi
          nlinarith
      simp only [mem_union]
      rcases hex_bad with h0 | h1 | h2
      · left; left; exact hbad_mem 0 h0
      · left; right; exact hbad_mem 1 h1
      · right; exact hbad_mem 2 h2
    -- Chebyshev bound on each Bad j: (Bad j).card ≤ (8 / r) * 3^r
    have hbad_le : ∀ j : Fin 3, ((Bad j).card : ℝ) ≤ (8 / (r : ℝ)) * (3 : ℝ) ^ r := by
      intro j
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hmarkov : ((r : ℝ) / 6) ^ 2 * ((Bad j).card : ℝ) ≤ (2 * (r : ℝ) / 9) * (3 : ℝ) ^ r := by
        rw [← binom_third_variance r j]
        calc ((r : ℝ) / 6) ^ 2 * ((Bad j).card : ℝ)
            = ∑ _c ∈ Bad j, ((r : ℝ) / 6) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ c ∈ Bad j, (((Finset.univ.filter (fun i : Fin r => c i = j)).card : ℝ) - (r : ℝ) / 3) ^ 2 :=
              Finset.sum_le_sum fun c hc => (mem_filter.mp hc).2.le
          _ ≤ ∑ c : Fin r → Fin 3,
                (((Finset.univ.filter (fun i : Fin r => c i = j)).card : ℝ) - (r : ℝ) / 3) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      have hr2_pos : 0 < ((r : ℝ) / 6) ^ 2 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
      nlinarith [hmarkov]
    have hcompl_card : (Finset.univ \ Good).card ≤ (Bad 0).card + (Bad 1).card + (Bad 2).card := by
      calc (Finset.univ \ Good).card
          ≤ (Bad 0 ∪ Bad 1 ∪ Bad 2).card := Finset.card_le_card hcover
        _ ≤ (Bad 0 ∪ Bad 1).card + (Bad 2).card := Finset.card_union_le _ _
        _ ≤ (Bad 0).card + (Bad 1).card + (Bad 2).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have htot_card : Good.card + (Finset.univ \ Good).card = 3 ^ r := by
      have h1 := Finset.card_sdiff_add_card_eq_card (subset_univ Good)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    have htot_real : (Good.card : ℝ) + ((Finset.univ \ Good).card : ℝ) = (3 : ℝ) ^ r := by
      exact_mod_cast htot_card
    have hcompl_real : ((Finset.univ \ Good).card : ℝ) ≤ (24 / (r : ℝ)) * (3 : ℝ) ^ r := by
      have hcast : ((Finset.univ \ Good).card : ℝ) ≤
          ((Bad 0).card : ℝ) + ((Bad 1).card : ℝ) + ((Bad 2).card : ℝ) := by exact_mod_cast hcompl_card
      have h24 : (8 / (r : ℝ)) * (3 : ℝ) ^ r + (8 / (r : ℝ)) * (3 : ℝ) ^ r + (8 / (r : ℝ)) * (3 : ℝ) ^ r =
          (24 / (r : ℝ)) * (3 : ℝ) ^ r := by ring
      linarith [hcast, hbad_le 0, hbad_le 1, hbad_le 2, h24]
    have h24_le : 24 / (r : ℝ) ≤ 5 / 7 := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < r)) (by norm_num)]
      have : (34 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr34
      linarith
    have hpmin_le : pmin ≤ 2 / 7 := by rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
    nlinarith [htot_real, hcompl_real, h24_le, hpmin_le, h3pos]

/-- Helper bound: for all `s ≥ 2`, `(s : ℝ) ^ (1 / (2 * (s + 1))) ≤ 123 / 100`. -/
private lemma rpow_one_div_two_succ_le {s : ℕ} (hs : 2 ≤ s) :
    (s : ℝ) ^ (1 / (2 * ((s : ℝ) + 1))) ≤ 123 / 100 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- log s ≤ s / e (from log(s / e) ≤ s / e - 1)
  have hlog_le : Real.log (s : ℝ) ≤ (s : ℝ) / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hs_pos he_pos)
    rw [Real.log_div hs_pos.ne' he_pos.ne', Real.log_exp] at h
    linarith
  have he_gt : (5 / 2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hexp_le : Real.log (s : ℝ) * (1 / (2 * ((s : ℝ) + 1))) ≤ 1 / 5 := by
    have h1 : Real.log (s : ℝ) / (2 * ((s : ℝ) + 1)) ≤ ((s : ℝ) / Real.exp 1) / (2 * ((s : ℝ) + 1)) :=
      div_le_div_of_nonneg_right hlog_le (by positivity)
    have h2 : ((s : ℝ) / Real.exp 1) / (2 * ((s : ℝ) + 1)) ≤ 1 / (2 * Real.exp 1) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [he_pos]
    have h3 : 1 / (2 * Real.exp 1) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hrew : Real.log (s : ℝ) * (1 / (2 * ((s : ℝ) + 1))) = Real.log (s : ℝ) / (2 * ((s : ℝ) + 1)) := by ring
    linarith
  have he_lt : Real.exp 1 ≤ (123 / 100 : ℝ) ^ (5 : ℕ) := by
    have := Real.exp_one_lt_d9
    linarith [show (2.7182818286 : ℝ) ≤ (123 / 100 : ℝ) ^ (5 : ℕ) by norm_num]
  have hexp15 : Real.exp (1 / 5) ≤ 123 / 100 := by
    have h5 : (Real.exp (1 / 5)) ^ (5 : ℕ) ≤ (123 / 100 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h51 : (5 : ℕ) * (1 / 5 : ℝ) = 1 := by norm_num
      rw [h51]
      exact he_lt
    by_contra hlt
    push Not at hlt
    have : (123 / 100 : ℝ) ^ (5 : ℕ) < (Real.exp (1 / 5)) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  rw [Real.rpow_def_of_pos hs_pos]
  exact (Real.exp_le_exp.mpr hexp_le).trans hexp15

/-- Helper: exact disjoint-union decomposition of `(J₁ ∪ J₂).powersetCard s`. -/
private lemma bipart_disj_union_sum {n : ℕ} (J₁ J₂ : Finset (Fin n)) (hJ : Disjoint J₁ J₂)
    (s : ℕ) (F : Finset (Fin n) → ℝ) :
    ∑ d₁ ∈ Finset.range (s + 1), ∑ A ∈ J₁.powersetCard d₁, ∑ B ∈ J₂.powersetCard (s - d₁), F (A ∪ B) =
      ∑ S ∈ (J₁ ∪ J₂).powersetCard s, F S := by
  have hflat :
      ∑ d₁ ∈ Finset.range (s + 1), ∑ A ∈ J₁.powersetCard d₁, ∑ B ∈ J₂.powersetCard (s - d₁), F (A ∪ B) =
      ∑ x ∈ (Finset.range (s + 1)).sigma (fun d₁ => (J₁.powersetCard d₁) ×ˢ (J₂.powersetCard (s - d₁))),
        F (x.2.1 ∪ x.2.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    exact (Finset.sum_product (J₁.powersetCard d₁) (J₂.powersetCard (s - d₁)) (fun p => F (p.1 ∪ p.2))).symm
  rw [hflat]
  refine Finset.sum_nbij'
    (fun x => x.2.1 ∪ x.2.2)
    (fun S => ⟨(S ∩ J₁).card, (S ∩ J₁, S ∩ J₂)⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_sigma, mem_range, mem_product, mem_powersetCard, mem_powersetCard] at hx
    rcases hx with ⟨hd1, ⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩
    rw [mem_powersetCard]
    refine ⟨Finset.union_subset_union hAsub hBsub, ?_⟩
    rw [Finset.card_union_of_disjoint (Disjoint.mono hAsub hBsub hJ), hAcard, hBcard]
    omega
  · intro S hS
    rw [mem_powersetCard] at hS
    have hSsplit : S = (S ∩ J₁) ∪ (S ∩ J₂) := by
      ext i; simp only [mem_union, mem_inter]
      constructor
      · intro hi
        rcases mem_union.mp (hS.1 hi) with h1 | h2
        · left; exact ⟨hi, h1⟩
        · right; exact ⟨hi, h2⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hScard_split : (S ∩ J₁).card + (S ∩ J₂).card = s := by
      have := congrArg Finset.card hSsplit
      rw [Finset.card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hJ), hS.2] at this
      exact this.symm
    rw [mem_sigma, mem_range, mem_product, mem_powersetCard, mem_powersetCard]
    dsimp only
    refine ⟨by omega, ⟨inter_subset_right, rfl⟩, ⟨inter_subset_right, by omega⟩⟩
  · intro x hx
    rw [mem_sigma, mem_range, mem_product, mem_powersetCard, mem_powersetCard] at hx
    rcases hx with ⟨_, ⟨hAsub, hAcard⟩, ⟨hBsub, _⟩⟩
    have h1 : (x.2.1 ∪ x.2.2) ∩ J₁ = x.2.1 := by
      ext i; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hi | hi, hi1⟩
        · exact hi
        · exact absurd hi1 (Finset.disjoint_right.mp hJ (hBsub hi))
      · intro hi; exact ⟨Or.inl hi, hAsub hi⟩
    have h2 : (x.2.1 ∪ x.2.2) ∩ J₂ = x.2.2 := by
      ext i; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hi | hi, hi2⟩
        · exact absurd hi2 (Finset.disjoint_left.mp hJ (hAsub hi))
        · exact hi
      · intro hi; exact ⟨Or.inr hi, hBsub hi⟩
    rcases x with ⟨d₁, ⟨A, B⟩⟩
    dsimp only at h1 h2 hAcard ⊢
    rw [h1, h2, hAcard]
  · intro S hS
    rw [mem_powersetCard] at hS
    ext i; simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases mem_union.mp (hS.1 hi) with h1 | h2
      · left; exact ⟨hi, h1⟩
      · right; exact ⟨hi, h2⟩
  · intro _ _; rfl

/-- Helper: Line-2 bipartition block sum for any `J ⊆ Fin n`. -/
private lemma bipart_block_sum_le (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D) (γ : ℝ)
    {n : ℕ} (J : Finset (Fin n)) (h : Cube n → ℝ) (hdeg : degLe D h) (hinf : linfNorm h ≤ 1) :
    ∑ s ∈ Finset.Icc 2 (D - 1),
      (1 / (levelWeight γ B_D s) ^ qExp s) *
        ∑ t ∈ Finset.Icc 1 (min s (D - s)),
          (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY J s t h) ^ qExp s ≤
      (123 / 100 : ℝ) * lambdaD D γ B_D * l1Norm h := by
  have hB_pos : 0 < B_D := lt_of_lt_of_le zero_lt_one hbh.one_le
  have hper_s : ∀ s ∈ Finset.Icc 2 (D - 1),
      ∑ t ∈ Finset.Icc 1 (min s (D - s)),
        (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY J s t h) ^ qExp s ≤
      (123 / 100 : ℝ) *
        (∑ t ∈ Finset.range (D - s + 1), (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2) := by
    intro s hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hqs_pos : 0 < qExp s := qExp_pos s
    have hα_pos : 0 < qExp s / 2 := div_pos hqs_pos two_pos
    have hβ_eq : 1 - qExp s / 2 = 1 / (2 * ((s : ℝ) + 1)) := by
      unfold qExp; field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)]; ring
    have hβ_pos : 0 < 1 - qExp s / 2 := by rw [hβ_eq]; positivity
    have hterm_rew : ∀ t ∈ Finset.Icc 1 (min s (D - s)),
        (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY J s t h) ^ qExp s =
        ((tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2) * (1 : ℝ) ^ (1 - qExp s / 2) := by
      intro t _
      have hY_nn : 0 ≤ bipartMixedY J s t h :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) _
      have htau_nn : 0 ≤ tauVal s := tauVal_nonneg s
      rw [Real.one_rpow, mul_one, Real.mul_rpow (pow_nonneg htau_nn _) (sq_nonneg _),
        ← Real.rpow_natCast (tauVal s) (2 * t), ← Real.rpow_mul htau_nn,
        ← Real.rpow_two, ← Real.rpow_mul hY_nn]
      congr 2
      · push_cast; ring
      · ring
    rw [Finset.sum_congr rfl hterm_rew]
    have hhold := finset_holder2 (Finset.Icc 1 (min s (D - s)))
      (fun t => (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2)
      (fun _ => (1 : ℝ))
      (fun _ _ => mul_nonneg (pow_nonneg (tauVal_nonneg s) _) (sq_nonneg _))
      (fun _ _ => zero_le_one) hα_pos hβ_pos (by ring)
    have hcard_le : ((Finset.Icc 1 (min s (D - s))).card : ℝ) ≤ (s : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : min s (D - s) + 1 - 1 ≤ s)
    have h1sum : (∑ _t ∈ Finset.Icc 1 (min s (D - s)), (1 : ℝ)) ^ (1 - qExp s / 2) ≤ 123 / 100 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hβ_eq]
      calc ((Finset.Icc 1 (min s (D - s))).card : ℝ) ^ (1 / (2 * ((s : ℝ) + 1)))
          ≤ (s : ℝ) ^ (1 / (2 * ((s : ℝ) + 1))) :=
            Real.rpow_le_rpow (by positivity) hcard_le (by positivity)
        _ ≤ 123 / 100 := rpow_one_div_two_succ_le hs2
    have hsub : Finset.Icc 1 (min s (D - s)) ⊆ Finset.range (D - s + 1) := by
      intro t ht; rw [mem_Icc] at ht; rw [mem_range]; omega
    have hsum_mono :
        (∑ t ∈ Finset.Icc 1 (min s (D - s)), (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2) ≤
        (∑ t ∈ Finset.range (D - s + 1), (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2) :=
      Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (tauVal_nonneg s) _) (sq_nonneg _))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (pow_nonneg (tauVal_nonneg s) _) (sq_nonneg _))
        hα_pos.le
    calc _ ≤ (∑ t ∈ Finset.Icc 1 (min s (D - s)),
            (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2) *
            (∑ _t ∈ Finset.Icc 1 (min s (D - s)), (1 : ℝ)) ^ (1 - qExp s / 2) := hhold
      _ ≤ (∑ t ∈ Finset.range (D - s + 1),
            (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2) * (123 / 100 : ℝ) :=
          mul_le_mul hsum_mono h1sum (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => zero_le_one) _)
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (tauVal_nonneg s) _) (sq_nonneg _)) _)
      _ = (123 / 100 : ℝ) *
            (∑ t ∈ Finset.range (D - s + 1),
              (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2) := by ring
  have hline2 := linear_L1_section_estimate hhyp hbh hD γ J h hdeg hinf
  have hsub_s : Finset.Icc 2 (D - 1) ⊆ Finset.Icc 1 D := by
    intro s hs; rw [mem_Icc] at hs ⊢; omega
  calc ∑ s ∈ Finset.Icc 2 (D - 1),
        (1 / (levelWeight γ B_D s) ^ qExp s) *
          ∑ t ∈ Finset.Icc 1 (min s (D - s)),
            (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY J s t h) ^ qExp s
      ≤ ∑ s ∈ Finset.Icc 2 (D - 1),
          (1 / (levelWeight γ B_D s) ^ qExp s) *
            ((123 / 100 : ℝ) *
              (∑ t ∈ Finset.range (D - s + 1),
                (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2)) := by
        refine Finset.sum_le_sum fun s hs =>
          mul_le_mul_of_nonneg_left (hper_s s hs)
            (div_nonneg zero_le_one (Real.rpow_nonneg
              (levelWeight_pos hB_pos (by have := (mem_Icc.mp hs).1; omega)).le _))
    _ = (123 / 100 : ℝ) * ∑ s ∈ Finset.Icc 2 (D - 1),
          (1 / (levelWeight γ B_D s) ^ qExp s) *
            (∑ t ∈ Finset.range (D - s + 1),
              (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (123 / 100 : ℝ) * ∑ s ∈ Finset.Icc 1 D,
          (1 / (levelWeight γ B_D s) ^ qExp s) *
            (∑ t ∈ Finset.range (D - s + 1),
              (tauVal s) ^ (2 * t) * (bipartMixedY J s t h) ^ 2) ^ (qExp s / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun s hs _ =>
          mul_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg
            (levelWeight_pos hB_pos (mem_Icc.mp hs).1).le _))
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (tauVal_nonneg s) _) (sq_nonneg _)) _)
    _ ≤ (123 / 100 : ℝ) * (lambdaD D γ B_D * l1Norm h) :=
        mul_le_mul_of_nonneg_left hline2 (by norm_num)
    _ = (123 / 100 : ℝ) * lambdaD D γ B_D * l1Norm h := by ring

/-- Fixed 3-partition `π : Fin n → Fin 3` bound for Line 5. -/
private lemma balanced_window_fixed_partition (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D)
    {γ K_bound : ℝ} {r0 : ℕ} (hγ : 0 ≤ γ) (hK_nn : 0 ≤ K_bound) (hr0_ge3 : 3 ≤ r0)
    (hK_unif : ∀ r : ℕ, r0 ≤ r →
      (25 / 36 : ℝ) ^ (γ * qExp r * (1 - (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3)))) *
        Real.exp (2 / 3) ≤ K_bound)
    {n : ℕ} (h : Cube n → ℝ) (hdeg : degLe D h) (hinf : linfNorm h ≤ 1)
    (π : Fin n → Fin 3) :
    let I0 := Finset.univ.filter (fun i : Fin n => π i = 0)
    let I1 := Finset.univ.filter (fun i : Fin n => π i = 1)
    let I2 := Finset.univ.filter (fun i : Fin n => π i = 2)
    ∑ r ∈ Finset.Icc r0 D,
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        if isBalancedTriple r (S ∩ I0).card (S ∩ I1).card (S ∩ I2).card
        then |fourierCoeff h S| ^ qExp r else 0) / (levelWeight γ B_D r) ^ qExp r ≤
      (3 * (10 / 21 : ℝ) * K_bound * (123 / 100 : ℝ)) * lambdaD D γ B_D * l1Norm h := by
  intro I0 I1 I2
  have hB_pos : 0 < B_D := lt_of_lt_of_le zero_lt_one hbh.one_le
  have hdisj01 : Disjoint I0 I1 := by
    rw [Finset.disjoint_left]; intro i h0 h1
    have a0 := (mem_filter.mp h0).2; have a1 := (mem_filter.mp h1).2
    rw [a0] at a1; exact absurd a1 (by decide)
  have hdisj02 : Disjoint I0 I2 := by
    rw [Finset.disjoint_left]; intro i h0 h2
    have a0 := (mem_filter.mp h0).2; have a2 := (mem_filter.mp h2).2
    rw [a0] at a2; exact absurd a2 (by decide)
  have hdisj12 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2
    rw [a1] at a2; exact absurd a2 (by decide)
  have hunion012 : I0 ∪ I1 ∪ I2 = Finset.univ := by
    ext i; simp only [I0, I1, I2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have h3 : ∀ v : Fin 3, (v = 0 ∨ v = 1) ∨ v = 2 := by intro v; fin_cases v <;> decide
    exact h3 (π i)
  have hcompl0 : Finset.univ \ (I1 ∪ I2) = I0 := by
    ext i; simp only [I0, I1, I2, mem_sdiff, mem_univ, mem_union, mem_filter, true_and]
    have h3 : ∀ v : Fin 3, ¬(v = 1 ∨ v = 2) ↔ v = 0 := by intro v; fin_cases v <;> decide
    exact h3 (π i)
  have hcompl1 : Finset.univ \ (I0 ∪ I2) = I1 := by
    ext i; simp only [I0, I1, I2, mem_sdiff, mem_univ, mem_union, mem_filter, true_and]
    have h3 : ∀ v : Fin 3, ¬(v = 0 ∨ v = 2) ↔ v = 1 := by intro v; fin_cases v <;> decide
    exact h3 (π i)
  have hcompl2 : Finset.univ \ (I0 ∪ I1) = I2 := by
    ext i; simp only [I0, I1, I2, mem_sdiff, mem_univ, mem_union, mem_filter, true_and]
    have h3 : ∀ v : Fin 3, ¬(v = 0 ∨ v = 1) ↔ v = 2 := by intro v; fin_cases v <;> decide
    exact h3 (π i)
  let balTriples : ℕ → Finset (ℕ × ℕ) := fun r =>
    ((Finset.range (r + 1)) ×ˢ (Finset.range (r + 1))).filter
      (fun p => isBalancedTriple r p.1 p.2 (r - p.1 - p.2))
  have hsplit_r : ∀ r ∈ Finset.Icc r0 D,
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        if isBalancedTriple r (S ∩ I0).card (S ∩ I1).card (S ∩ I2).card
        then |fourierCoeff h S| ^ qExp r else 0) =
      ∑ p ∈ balTriples r,
        ∑ A ∈ I0.powersetCard p.1, ∑ B ∈ I1.powersetCard p.2,
          ∑ C ∈ I2.powersetCard (r - p.1 - p.2), |fourierCoeff h (A ∪ B ∪ C)| ^ qExp r := by
    intro r _
    rw [← Finset.sum_filter]
    have hflat :
        ∑ p ∈ balTriples r,
          ∑ A ∈ I0.powersetCard p.1, ∑ B ∈ I1.powersetCard p.2,
            ∑ C ∈ I2.powersetCard (r - p.1 - p.2), |fourierCoeff h (A ∪ B ∪ C)| ^ qExp r =
        ∑ x ∈ (balTriples r).sigma (fun p =>
            (I0.powersetCard p.1) ×ˢ (I1.powersetCard p.2) ×ˢ (I2.powersetCard (r - p.1 - p.2))),
          |fourierCoeff h (x.2.1 ∪ x.2.2.1 ∪ x.2.2.2)| ^ qExp r := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun A _ => ?_
      exact (Finset.sum_product (I1.powersetCard p.2) (I2.powersetCard (r - p.1 - p.2))
        (fun q => |fourierCoeff h (A ∪ q.1 ∪ q.2)| ^ qExp r)).symm
    rw [hflat]
    refine Finset.sum_nbij'
      (fun S => ⟨((S ∩ I0).card, (S ∩ I1).card), (S ∩ I0, S ∩ I1, S ∩ I2)⟩)
      (fun x => x.2.1 ∪ x.2.2.1 ∪ x.2.2.2) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_filter, mem_powersetCard] at hS
      rcases hS with ⟨⟨_, hScard⟩, hbal⟩
      have hd3 : r - (S ∩ I0).card - (S ∩ I1).card = (S ∩ I2).card := by
        have := hbal.2.2.2.1; omega
      rw [mem_sigma, mem_filter, mem_product, mem_range, mem_range, mem_product, mem_product,
        mem_powersetCard, mem_powersetCard, mem_powersetCard]
      dsimp only
      refine ⟨⟨⟨by have := hbal.2.2.2.1; omega, by have := hbal.2.2.2.1; omega⟩, ?_⟩,
        ⟨inter_subset_right, rfl⟩, ⟨inter_subset_right, rfl⟩, ⟨inter_subset_right, hd3.symm⟩⟩
      rw [hd3]; exact hbal
    · intro x hx
      rw [mem_sigma, mem_filter, mem_product, mem_product, mem_product, mem_powersetCard, mem_powersetCard,
        mem_powersetCard] at hx
      rcases hx with ⟨⟨_, hbal⟩, ⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩, ⟨hCsub, hCcard⟩⟩
      have hAB : Disjoint x.2.1 x.2.2.1 := Disjoint.mono hAsub hBsub hdisj01
      have hAC : Disjoint x.2.1 x.2.2.2 := Disjoint.mono hAsub hCsub hdisj02
      have hBC : Disjoint x.2.2.1 x.2.2.2 := Disjoint.mono hBsub hCsub hdisj12
      have h0 : (x.2.1 ∪ x.2.2.1 ∪ x.2.2.2) ∩ I0 = x.2.1 := by
        ext i; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(hi | hi) | hi, hi0⟩
          · exact hi
          · exact absurd hi0 (Finset.disjoint_right.mp hdisj01 (hBsub hi))
          · exact absurd hi0 (Finset.disjoint_right.mp hdisj02 (hCsub hi))
        · intro hi; exact ⟨Or.inl (Or.inl hi), hAsub hi⟩
      have h1 : (x.2.1 ∪ x.2.2.1 ∪ x.2.2.2) ∩ I1 = x.2.2.1 := by
        ext i; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(hi | hi) | hi, hi1⟩
          · exact absurd hi1 (Finset.disjoint_left.mp hdisj01 (hAsub hi))
          · exact hi
          · exact absurd hi1 (Finset.disjoint_right.mp hdisj12 (hCsub hi))
        · intro hi; exact ⟨Or.inl (Or.inr hi), hBsub hi⟩
      have h2 : (x.2.1 ∪ x.2.2.1 ∪ x.2.2.2) ∩ I2 = x.2.2.2 := by
        ext i; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(hi | hi) | hi, hi2⟩
          · exact absurd hi2 (Finset.disjoint_left.mp hdisj02 (hAsub hi))
          · exact absurd hi2 (Finset.disjoint_left.mp hdisj12 (hBsub hi))
          · exact hi
        · intro hi; exact ⟨Or.inr hi, hCsub hi⟩
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
          card_union_of_disjoint hAB, hAcard, hBcard, hCcard]
        exact hbal.2.2.2.1
      · rw [h0, h1, h2, hAcard, hBcard, hCcard]; exact hbal
    · intro S _
      ext i
      simp only [mem_union, mem_inter]
      have hi : i ∈ I0 ∨ i ∈ I1 ∨ i ∈ I2 := by
        have := mem_univ i; rw [← hunion012] at this; simp only [mem_union] at this; tauto
      tauto
    · intro x hx
      rw [mem_sigma, mem_filter, mem_product, mem_product, mem_product, mem_powersetCard, mem_powersetCard,
        mem_powersetCard] at hx
      rcases hx with ⟨_, ⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩, ⟨hCsub, _⟩⟩
      have h0 : (x.2.1 ∪ x.2.2.1 ∪ x.2.2.2) ∩ I0 = x.2.1 := by
        ext i; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(hi | hi) | hi, hi0⟩
          · exact hi
          · exact absurd hi0 (Finset.disjoint_right.mp hdisj01 (hBsub hi))
          · exact absurd hi0 (Finset.disjoint_right.mp hdisj02 (hCsub hi))
        · intro hi; exact ⟨Or.inl (Or.inl hi), hAsub hi⟩
      have h1 : (x.2.1 ∪ x.2.2.1 ∪ x.2.2.2) ∩ I1 = x.2.2.1 := by
        ext i; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(hi | hi) | hi, hi1⟩
          · exact absurd hi1 (Finset.disjoint_left.mp hdisj01 (hAsub hi))
          · exact hi
          · exact absurd hi1 (Finset.disjoint_right.mp hdisj12 (hCsub hi))
        · intro hi; exact ⟨Or.inl (Or.inr hi), hBsub hi⟩
      have h2 : (x.2.1 ∪ x.2.2.1 ∪ x.2.2.2) ∩ I2 = x.2.2.2 := by
        ext i; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(hi | hi) | hi, hi2⟩
          · exact absurd hi2 (Finset.disjoint_left.mp hdisj02 (hAsub hi))
          · exact absurd hi2 (Finset.disjoint_left.mp hdisj12 (hBsub hi))
          · exact hi
        · intro hi; exact ⟨Or.inr hi, hCsub hi⟩
      rcases x with ⟨⟨d₁, d₂⟩, ⟨A, B, C⟩⟩
      dsimp only at h0 h1 h2 hAcard hBcard ⊢
      rw [h0, h1, h2, hAcard, hBcard]
    · intro S _
      have hSeq : S = S ∩ I0 ∪ S ∩ I1 ∪ S ∩ I2 := by
        ext i
        simp only [mem_union, mem_inter]
        have hi : i ∈ I0 ∨ i ∈ I1 ∨ i ∈ I2 := by
          have := mem_univ i; rw [← hunion012] at this; simp only [mem_union] at this; tauto
        tauto
      dsimp only; rw [← hSeq]
  -- BH bound on each balanced triple
  have hBH_triple : ∀ r ∈ Finset.Icc r0 D, ∀ p ∈ balTriples r,
      (∑ A ∈ I0.powersetCard p.1, ∑ B ∈ I1.powersetCard p.2,
        ∑ C ∈ I2.powersetCard (r - p.1 - p.2), |fourierCoeff h (A ∪ B ∪ C)| ^ pExp r) ^ (1 / pExp r) ≤ B_D := by
    intro r hr p hp
    have hr1 : 1 ≤ r := by have := (mem_Icc.mp hr).1; omega
    have hrD : r ≤ D := (mem_Icc.mp hr).2
    have hbal := (mem_filter.mp hp).2
    have hpr_pos : 0 < pExp r := by unfold pExp; positivity
    have hsub_sum :
        ∑ A ∈ I0.powersetCard p.1, ∑ B ∈ I1.powersetCard p.2,
          ∑ C ∈ I2.powersetCard (r - p.1 - p.2), |fourierCoeff h (A ∪ B ∪ C)| ^ pExp r ≤
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, |fourierCoeff h S| ^ pExp r := by
      set dom := (I0.powersetCard p.1) ×ˢ (I1.powersetCard p.2) ×ˢ (I2.powersetCard (r - p.1 - p.2))
      have hflat :
          ∑ A ∈ I0.powersetCard p.1, ∑ B ∈ I1.powersetCard p.2,
            ∑ C ∈ I2.powersetCard (r - p.1 - p.2), |fourierCoeff h (A ∪ B ∪ C)| ^ pExp r =
          ∑ q ∈ dom, |fourierCoeff h (q.1 ∪ q.2.1 ∪ q.2.2)| ^ pExp r := by
        symm
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun A _ =>
          Finset.sum_product (I1.powersetCard p.2) (I2.powersetCard (r - p.1 - p.2))
            (fun q => |fourierCoeff h (A ∪ q.1 ∪ q.2)| ^ pExp r)
      rw [hflat]
      let f_inj : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Finset (Fin n) :=
        fun q => q.1 ∪ q.2.1 ∪ q.2.2
      have hinj : Set.InjOn f_inj (dom : Set _) := by
        intro q₁ hq₁ q₂ hq₂ heq
        rw [Finset.mem_coe, mem_product, mem_product, mem_powersetCard, mem_powersetCard, mem_powersetCard] at hq₁ hq₂
        have recover : ∀ q : Finset (Fin n) × Finset (Fin n) × Finset (Fin n),
            q.1 ⊆ I0 → q.2.1 ⊆ I1 → q.2.2 ⊆ I2 →
            f_inj q ∩ I0 = q.1 ∧ f_inj q ∩ I1 = q.2.1 ∧ f_inj q ∩ I2 = q.2.2 := by
          intro q hA hB hC
          refine ⟨?_, ?_, ?_⟩
          · ext i; simp only [f_inj, mem_inter, mem_union]
            constructor
            · rintro ⟨(hi | hi) | hi, hi0⟩
              · exact hi
              · exact absurd hi0 (Finset.disjoint_right.mp hdisj01 (hB hi))
              · exact absurd hi0 (Finset.disjoint_right.mp hdisj02 (hC hi))
            · intro hi; exact ⟨Or.inl (Or.inl hi), hA hi⟩
          · ext i; simp only [f_inj, mem_inter, mem_union]
            constructor
            · rintro ⟨(hi | hi) | hi, hi1⟩
              · exact absurd hi1 (Finset.disjoint_left.mp hdisj01 (hA hi))
              · exact hi
              · exact absurd hi1 (Finset.disjoint_right.mp hdisj12 (hC hi))
            · intro hi; exact ⟨Or.inl (Or.inr hi), hB hi⟩
          · ext i; simp only [f_inj, mem_inter, mem_union]
            constructor
            · rintro ⟨(hi | hi) | hi, hi2⟩
              · exact absurd hi2 (Finset.disjoint_left.mp hdisj02 (hA hi))
              · exact absurd hi2 (Finset.disjoint_left.mp hdisj12 (hB hi))
              · exact hi
            · intro hi; exact ⟨Or.inr hi, hC hi⟩
        have r1 := recover q₁ hq₁.1.1 hq₁.2.1.1 hq₁.2.2.1
        have r2 := recover q₂ hq₂.1.1 hq₂.2.1.1 hq₂.2.2.1
        rcases q₁ with ⟨A₁, B₁, C₁⟩; rcases q₂ with ⟨A₂, B₂, C₂⟩
        dsimp only at r1 r2 heq ⊢
        have eA : A₁ = A₂ := by rw [← r1.1, heq, r2.1]
        have eB : B₁ = B₂ := by rw [← r1.2.1, heq, r2.2.1]
        have eC : C₁ = C₂ := by rw [← r1.2.2, heq, r2.2.2]
        rw [eA, eB, eC]
      have himg_sub : dom.image f_inj ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨q, hq, rfl⟩
        rw [mem_product, mem_product, mem_powersetCard, mem_powersetCard, mem_powersetCard] at hq
        rw [mem_powersetCard]
        refine ⟨subset_univ _, ?_⟩
        have hAB : Disjoint q.1 q.2.1 := Disjoint.mono hq.1.1 hq.2.1.1 hdisj01
        have hAC : Disjoint q.1 q.2.2 := Disjoint.mono hq.1.1 hq.2.2.1 hdisj02
        have hBC : Disjoint q.2.1 q.2.2 := Disjoint.mono hq.2.1.1 hq.2.2.1 hdisj12
        dsimp only [f_inj]
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
          card_union_of_disjoint hAB, hq.1.2, hq.2.1.2, hq.2.2.2]
        exact hbal.2.2.2.1
      change ∑ q ∈ dom, |fourierCoeff h (f_inj q)| ^ pExp r ≤ _
      rw [← Finset.sum_image (f := fun S => |fourierCoeff h S| ^ pExp r) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _
    calc _ ≤ levelNormP r h :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hsub_sum (one_div_pos.mpr hpr_pos).le
      _ ≤ B_D * linfNorm h := hbh.bound h hdeg r hr1 hrD
      _ ≤ B_D * 1 := mul_le_mul_of_nonneg_left hinf hB_pos.le
      _ = B_D := mul_one _
  let T0 : ℕ → ℕ → ℕ → ℝ := fun r d₁ d₂ =>
    let m₁ := r - d₁
    (tauVal m₁) ^ ((d₁ : ℝ) * qExp m₁) *
      (∑ B ∈ I1.powersetCard d₂, ∑ C ∈ I2.powersetCard (r - d₁ - d₂),
        (∑ A ∈ I0.powersetCard d₁, |fourierCoeff h (A ∪ B ∪ C)| ^ 2) ^ (qExp m₁ / 2)) /
      (levelWeight γ B_D m₁) ^ qExp m₁
  let T1 : ℕ → ℕ → ℕ → ℝ := fun r d₁ d₂ =>
    let m₂ := r - d₂
    (tauVal m₂) ^ ((d₂ : ℝ) * qExp m₂) *
      (∑ A ∈ I0.powersetCard d₁, ∑ C ∈ I2.powersetCard (r - d₁ - d₂),
        (∑ B ∈ I1.powersetCard d₂, |fourierCoeff h (A ∪ B ∪ C)| ^ 2) ^ (qExp m₂ / 2)) /
      (levelWeight γ B_D m₂) ^ qExp m₂
  let T2 : ℕ → ℕ → ℕ → ℝ := fun r d₁ d₂ =>
    let d₃ := r - d₁ - d₂
    let m₃ := r - d₃
    (tauVal m₃) ^ ((d₃ : ℝ) * qExp m₃) *
      (∑ A ∈ I0.powersetCard d₁, ∑ B ∈ I1.powersetCard d₂,
        (∑ C ∈ I2.powersetCard d₃, |fourierCoeff h (A ∪ B ∪ C)| ^ 2) ^ (qExp m₃ / 2)) /
      (levelWeight γ B_D m₃) ^ qExp m₃
  have hstep_34 :
      ∑ r ∈ Finset.Icc r0 D,
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          if isBalancedTriple r (S ∩ I0).card (S ∩ I1).card (S ∩ I2).card
          then |fourierCoeff h S| ^ qExp r else 0) / (levelWeight γ B_D r) ^ qExp r ≤
      K_bound * (10 / 21 : ℝ) *
        (∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T0 r p.1 p.2 +
         ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T1 r p.1 p.2 +
         ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T2 r p.1 p.2) := by
    have hrew_sum :
        K_bound * (10 / 21 : ℝ) *
          (∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T0 r p.1 p.2 +
           ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T1 r p.1 p.2 +
           ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T2 r p.1 p.2) =
        ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r,
          K_bound * (10 / 21 : ℝ) * (T0 r p.1 p.2 + T1 r p.1 p.2 + T2 r p.1 p.2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hrew_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [hsplit_r r hr, Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    have hbal := (mem_filter.mp hp).2
    have h34 := lines3_and_4_block_bound (I0.powersetCard p.1) (I1.powersetCard p.2)
      (I2.powersetCard (r - p.1 - p.2)) (fun A B C => fourierCoeff h (A ∪ B ∪ C))
      (by have := (mem_Icc.mp hr).1; omega) hbal hγ hbh.one_le (hBH_triple r hr p hp)
      (hK_unif r (mem_Icc.mp hr).1)
    have hX_simp : ∀ (q : ℝ) (S : ℝ), 0 < q → 0 ≤ S → (S ^ (1 / q)) ^ q = S := fun q S hq hS => by
      rw [← Real.rpow_mul hS, one_div_mul_cancel hq.ne', Real.rpow_one]
    dsimp only at h34
    rw [hX_simp (qExp (r - p.1)) _ (qExp_pos _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
      hX_simp (qExp (r - p.2)) _ (qExp_pos _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
      hX_simp (qExp (r - (r - p.1 - p.2))) _ (qExp_pos _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)] at h34
    exact h34
  -- Re-index each of T0, T1, T2 into bipart_block_sum_le
  have hT0_le :
      ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T0 r p.1 p.2 ≤
        ∑ s ∈ Finset.Icc 2 (D - 1),
          (1 / (levelWeight γ B_D s) ^ qExp s) *
            ∑ t ∈ Finset.Icc 1 (min s (D - s)),
              (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY (I1 ∪ I2) s t h) ^ qExp s := by
    have hinner_eq : ∀ s ∈ Finset.Icc 2 (D - 1), ∀ t ∈ Finset.Icc 1 (min s (D - s)),
        (bipartMixedY (I1 ∪ I2) s t h) ^ qExp s =
        ∑ d₂ ∈ Finset.range (s + 1),
          ∑ B ∈ I1.powersetCard d₂, ∑ C ∈ I2.powersetCard (s - d₂),
            (∑ A ∈ I0.powersetCard t, |fourierCoeff h (A ∪ B ∪ C)| ^ 2) ^ (qExp s / 2) := by
      intro s _ t _
      unfold bipartMixedY
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
        one_div_mul_cancel (qExp_pos s).ne', Real.rpow_one, hcompl0]
      rw [← bipart_disj_union_sum I1 I2 hdisj12 s (fun S =>
        (∑ A ∈ I0.powersetCard t, (fourierCoeff h (S ∪ A)) ^ 2) ^ (qExp s / 2))]
      refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun C _ => ?_
      congr 1; refine Finset.sum_congr rfl fun A _ => ?_
      rw [sq_abs, Finset.union_comm (B ∪ C) A, Finset.union_assoc]
    have hrhs_rew :
        ∑ s ∈ Finset.Icc 2 (D - 1),
          (1 / (levelWeight γ B_D s) ^ qExp s) *
            ∑ t ∈ Finset.Icc 1 (min s (D - s)),
              (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY (I1 ∪ I2) s t h) ^ qExp s =
        ∑ x ∈ ((Finset.Icc 2 (D - 1)).sigma fun s =>
            (Finset.Icc 1 (min s (D - s))).sigma fun t => Finset.range (s + 1)),
          T0 (x.1 + x.2.1) x.2.1 x.2.2 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hinner_eq s hs t ht, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      dsimp only [T0]
      have hsub1 : s + t - t = s := by omega
      rw [hsub1]; ring
    rw [hrhs_rew]
    set domL := (Finset.Icc r0 D).sigma balTriples
    have hL_sig : ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T0 r p.1 p.2 =
        ∑ x ∈ domL, T0 x.1 x.2.1 x.2.2 :=
      (Finset.sum_sigma (Finset.Icc r0 D) balTriples (fun x => T0 x.1 x.2.1 x.2.2)).symm
    rw [hL_sig]
    set domR := (Finset.Icc 2 (D - 1)).sigma fun s =>
      (Finset.Icc 1 (min s (D - s))).sigma fun t => Finset.range (s + 1)
    let φ : (r : ℕ) × (ℕ × ℕ) → (s : ℕ) × ((t : ℕ) × ℕ) :=
      fun x => ⟨x.1 - x.2.1, ⟨x.2.1, x.2.2⟩⟩
    have hmaps : ∀ x ∈ domL, φ x ∈ domR := by
      rintro ⟨r, ⟨a, b⟩⟩ hx
      rw [mem_sigma, mem_Icc, mem_filter] at hx
      dsimp only at hx
      rcases hx with ⟨⟨hr0, hrD⟩, _, hbal⟩
      rcases hbal with ⟨hd1, hd2, hd3, hsum, _, h2d1, _, _, _, _⟩
      dsimp only [φ]
      rw [mem_sigma, mem_Icc, mem_sigma, mem_Icc, mem_range]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    have hinj : Set.InjOn φ (domL : Set _) := by
      rintro ⟨r₁, ⟨a₁, b₁⟩⟩ hx₁ ⟨r₂, ⟨a₂, b₂⟩⟩ hx₂ heq
      rw [Finset.mem_coe, mem_sigma, mem_filter] at hx₁ hx₂
      dsimp only at hx₁ hx₂
      rcases hx₁.2.2 with ⟨_, _, hd3_1, hsum1, _⟩
      rcases hx₂.2.2 with ⟨_, _, hd3_2, hsum2, _⟩
      dsimp only [φ] at heq
      have es : r₁ - a₁ = r₂ - a₂ := congrArg Sigma.fst heq
      have ea : a₁ = a₂ := by simpa using congrArg (fun z => z.2.1) heq
      have eb : b₁ = b₂ := by simpa using congrArg (fun z => z.2.2) heq
      have er : r₁ = r₂ := by omega
      subst er; subst ea; subst eb; rfl
    have hterm : ∀ x ∈ domL, T0 x.1 x.2.1 x.2.2 = T0 ((φ x).1 + (φ x).2.1) (φ x).2.1 (φ x).2.2 := by
      rintro ⟨r, ⟨a, b⟩⟩ hx; rw [mem_sigma, mem_filter] at hx; dsimp only at hx
      rcases hx.2.2 with ⟨_, _, hd3, hsum, _⟩
      dsimp only [φ]; rw [show r - a + a = r by omega]
    calc ∑ x ∈ domL, T0 x.1 x.2.1 x.2.2
        = ∑ x ∈ domL, T0 ((φ x).1 + (φ x).2.1) (φ x).2.1 (φ x).2.2 := Finset.sum_congr rfl hterm
      _ = ∑ y ∈ domL.image φ, T0 (y.1 + y.2.1) y.2.1 y.2.2 :=
          (Finset.sum_image (f := fun y : (s : ℕ) × ((t : ℕ) × ℕ) => T0 (y.1 + y.2.1) y.2.1 y.2.2) hinj).symm
      _ ≤ ∑ y ∈ domR, T0 (y.1 + y.2.1) y.2.1 y.2.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun y hy _ => ?_
          dsimp only [T0]
          have hs1 : 1 ≤ y.1 := by rw [mem_sigma, mem_Icc] at hy; omega
          rw [show y.1 + y.2.1 - y.2.1 = y.1 by omega]
          exact div_nonneg (mul_nonneg (Real.rpow_nonneg (tauVal_nonneg _) _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))
            (Real.rpow_nonneg (levelWeight_pos hB_pos hs1).le _)
  have hT1_le :
      ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T1 r p.1 p.2 ≤
        ∑ s ∈ Finset.Icc 2 (D - 1),
          (1 / (levelWeight γ B_D s) ^ qExp s) *
            ∑ t ∈ Finset.Icc 1 (min s (D - s)),
              (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY (I0 ∪ I2) s t h) ^ qExp s := by
    have hinner_eq : ∀ s ∈ Finset.Icc 2 (D - 1), ∀ t ∈ Finset.Icc 1 (min s (D - s)),
        (bipartMixedY (I0 ∪ I2) s t h) ^ qExp s =
        ∑ d₁ ∈ Finset.range (s + 1),
          ∑ A ∈ I0.powersetCard d₁, ∑ C ∈ I2.powersetCard (s - d₁),
            (∑ B ∈ I1.powersetCard t, |fourierCoeff h (A ∪ B ∪ C)| ^ 2) ^ (qExp s / 2) := by
      intro s _ t _
      unfold bipartMixedY
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
        one_div_mul_cancel (qExp_pos s).ne', Real.rpow_one, hcompl1]
      rw [← bipart_disj_union_sum I0 I2 hdisj02 s (fun S =>
        (∑ B ∈ I1.powersetCard t, (fourierCoeff h (S ∪ B)) ^ 2) ^ (qExp s / 2))]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun A _ =>
        Finset.sum_congr rfl fun C _ => ?_
      congr 1; refine Finset.sum_congr rfl fun B _ => ?_
      rw [sq_abs, Finset.union_assoc, Finset.union_comm C B, ← Finset.union_assoc]
    have hrhs_rew :
        ∑ s ∈ Finset.Icc 2 (D - 1),
          (1 / (levelWeight γ B_D s) ^ qExp s) *
            ∑ t ∈ Finset.Icc 1 (min s (D - s)),
              (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY (I0 ∪ I2) s t h) ^ qExp s =
        ∑ x ∈ ((Finset.Icc 2 (D - 1)).sigma fun s =>
            (Finset.Icc 1 (min s (D - s))).sigma fun t => Finset.range (s + 1)),
          T1 (x.1 + x.2.1) x.2.2 x.2.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hinner_eq s hs t ht, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      dsimp only [T1]
      have hsub1 : s + t - t = s := by omega
      have hsub2 : s + t - d₁ - t = s - d₁ := by omega
      rw [hsub1, hsub2]; ring
    rw [hrhs_rew]
    set domL := (Finset.Icc r0 D).sigma balTriples
    have hL_sig : ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T1 r p.1 p.2 =
        ∑ x ∈ domL, T1 x.1 x.2.1 x.2.2 :=
      (Finset.sum_sigma (Finset.Icc r0 D) balTriples (fun x => T1 x.1 x.2.1 x.2.2)).symm
    rw [hL_sig]
    set domR := (Finset.Icc 2 (D - 1)).sigma fun s =>
      (Finset.Icc 1 (min s (D - s))).sigma fun t => Finset.range (s + 1)
    let φ : (r : ℕ) × (ℕ × ℕ) → (s : ℕ) × ((t : ℕ) × ℕ) :=
      fun x => ⟨x.1 - x.2.2, ⟨x.2.2, x.2.1⟩⟩
    have hmaps : ∀ x ∈ domL, φ x ∈ domR := by
      rintro ⟨r, ⟨a, b⟩⟩ hx
      rw [mem_sigma, mem_Icc, mem_filter] at hx
      dsimp only at hx
      rcases hx with ⟨⟨hr0, hrD⟩, _, hbal⟩
      rcases hbal with ⟨hd1, hd2, hd3, hsum, _, _, _, h2d2, _, _⟩
      dsimp only [φ]
      rw [mem_sigma, mem_Icc, mem_sigma, mem_Icc, mem_range]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    have hinj : Set.InjOn φ (domL : Set _) := by
      rintro ⟨r₁, ⟨a₁, b₁⟩⟩ hx₁ ⟨r₂, ⟨a₂, b₂⟩⟩ hx₂ heq
      rw [Finset.mem_coe, mem_sigma, mem_filter] at hx₁ hx₂
      dsimp only at hx₁ hx₂
      rcases hx₁.2.2 with ⟨_, _, hd3_1, hsum1, _⟩
      rcases hx₂.2.2 with ⟨_, _, hd3_2, hsum2, _⟩
      dsimp only [φ] at heq
      have es : r₁ - b₁ = r₂ - b₂ := congrArg Sigma.fst heq
      have eb : b₁ = b₂ := by simpa using congrArg (fun z => z.2.1) heq
      have ea : a₁ = a₂ := by simpa using congrArg (fun z => z.2.2) heq
      have er : r₁ = r₂ := by omega
      subst er; subst ea; subst eb; rfl
    have hterm : ∀ x ∈ domL, T1 x.1 x.2.1 x.2.2 = T1 ((φ x).1 + (φ x).2.1) (φ x).2.2 (φ x).2.1 := by
      rintro ⟨r, ⟨a, b⟩⟩ hx; rw [mem_sigma, mem_filter] at hx; dsimp only at hx
      rcases hx.2.2 with ⟨_, _, hd3, hsum, _⟩
      dsimp only [φ]; rw [show r - b + b = r by omega]
    calc ∑ x ∈ domL, T1 x.1 x.2.1 x.2.2
        = ∑ x ∈ domL, T1 ((φ x).1 + (φ x).2.1) (φ x).2.2 (φ x).2.1 := Finset.sum_congr rfl hterm
      _ = ∑ y ∈ domL.image φ, T1 (y.1 + y.2.1) y.2.2 y.2.1 :=
          (Finset.sum_image (f := fun y : (s : ℕ) × ((t : ℕ) × ℕ) => T1 (y.1 + y.2.1) y.2.2 y.2.1) hinj).symm
      _ ≤ ∑ y ∈ domR, T1 (y.1 + y.2.1) y.2.2 y.2.1 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun y hy _ => ?_
          dsimp only [T1]
          have hs1 : 1 ≤ y.1 := by rw [mem_sigma, mem_Icc] at hy; omega
          rw [show y.1 + y.2.1 - y.2.1 = y.1 by omega]
          exact div_nonneg (mul_nonneg (Real.rpow_nonneg (tauVal_nonneg _) _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))
            (Real.rpow_nonneg (levelWeight_pos hB_pos hs1).le _)
  have hT2_le :
      ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T2 r p.1 p.2 ≤
        ∑ s ∈ Finset.Icc 2 (D - 1),
          (1 / (levelWeight γ B_D s) ^ qExp s) *
            ∑ t ∈ Finset.Icc 1 (min s (D - s)),
              (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY (I0 ∪ I1) s t h) ^ qExp s := by
    have hinner_eq : ∀ s ∈ Finset.Icc 2 (D - 1), ∀ t ∈ Finset.Icc 1 (min s (D - s)),
        (bipartMixedY (I0 ∪ I1) s t h) ^ qExp s =
        ∑ d₁ ∈ Finset.range (s + 1),
          ∑ A ∈ I0.powersetCard d₁, ∑ B ∈ I1.powersetCard (s - d₁),
            (∑ C ∈ I2.powersetCard t, |fourierCoeff h (A ∪ B ∪ C)| ^ 2) ^ (qExp s / 2) := by
      intro s _ t _
      unfold bipartMixedY
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
        one_div_mul_cancel (qExp_pos s).ne', Real.rpow_one, hcompl2]
      rw [← bipart_disj_union_sum I0 I1 hdisj01 s (fun S =>
        (∑ C ∈ I2.powersetCard t, (fourierCoeff h (S ∪ C)) ^ 2) ^ (qExp s / 2))]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun A _ =>
        Finset.sum_congr rfl fun B _ => ?_
      congr 1; refine Finset.sum_congr rfl fun C _ => by rw [sq_abs]
    have hrhs_rew :
        ∑ s ∈ Finset.Icc 2 (D - 1),
          (1 / (levelWeight γ B_D s) ^ qExp s) *
            ∑ t ∈ Finset.Icc 1 (min s (D - s)),
              (tauVal s) ^ ((t : ℝ) * qExp s) * (bipartMixedY (I0 ∪ I1) s t h) ^ qExp s =
        ∑ x ∈ ((Finset.Icc 2 (D - 1)).sigma fun s =>
            (Finset.Icc 1 (min s (D - s))).sigma fun t => Finset.range (s + 1)),
          T2 (x.1 + x.2.1) x.2.2 (x.1 - x.2.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hinner_eq s hs t ht, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ hd1 => ?_
      rw [mem_range] at hd1
      dsimp only [T2]
      have hsub1 : s + t - d₁ - (s - d₁) = t := by omega
      have hsub2 : s + t - t = s := by omega
      rw [hsub1, hsub2]; ring
    rw [hrhs_rew]
    set domL := (Finset.Icc r0 D).sigma balTriples
    have hL_sig : ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T2 r p.1 p.2 =
        ∑ x ∈ domL, T2 x.1 x.2.1 x.2.2 :=
      (Finset.sum_sigma (Finset.Icc r0 D) balTriples (fun x => T2 x.1 x.2.1 x.2.2)).symm
    rw [hL_sig]
    set domR := (Finset.Icc 2 (D - 1)).sigma fun s =>
      (Finset.Icc 1 (min s (D - s))).sigma fun t => Finset.range (s + 1)
    let φ : (r : ℕ) × (ℕ × ℕ) → (s : ℕ) × ((t : ℕ) × ℕ) :=
      fun x => ⟨x.2.1 + x.2.2, ⟨x.1 - x.2.1 - x.2.2, x.2.1⟩⟩
    have hmaps : ∀ x ∈ domL, φ x ∈ domR := by
      rintro ⟨r, ⟨a, b⟩⟩ hx
      rw [mem_sigma, mem_Icc, mem_filter] at hx
      dsimp only at hx
      rcases hx with ⟨⟨hr0, hrD⟩, _, hbal⟩
      rcases hbal with ⟨hd1, hd2, hd3, hsum, _, _, _, _, _, h2d3⟩
      dsimp only [φ]
      rw [mem_sigma, mem_Icc, mem_sigma, mem_Icc, mem_range]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    have hinj : Set.InjOn φ (domL : Set _) := by
      rintro ⟨r₁, ⟨a₁, b₁⟩⟩ hx₁ ⟨r₂, ⟨a₂, b₂⟩⟩ hx₂ heq
      rw [Finset.mem_coe, mem_sigma, mem_filter] at hx₁ hx₂
      dsimp only at hx₁ hx₂
      rcases hx₁.2.2 with ⟨_, _, hd3_1, hsum1, _⟩
      rcases hx₂.2.2 with ⟨_, _, hd3_2, hsum2, _⟩
      dsimp only [φ] at heq
      have es : a₁ + b₁ = a₂ + b₂ := congrArg Sigma.fst heq
      have et : r₁ - a₁ - b₁ = r₂ - a₂ - b₂ := by simpa using congrArg (fun z => z.2.1) heq
      have ea : a₁ = a₂ := by simpa using congrArg (fun z => z.2.2) heq
      have eb : b₁ = b₂ := by omega
      have er : r₁ = r₂ := by omega
      subst er; subst ea; subst eb; rfl
    have hterm : ∀ x ∈ domL, T2 x.1 x.2.1 x.2.2 =
        T2 ((φ x).1 + (φ x).2.1) (φ x).2.2 ((φ x).1 - (φ x).2.2) := by
      rintro ⟨r, ⟨a, b⟩⟩ hx; rw [mem_sigma, mem_filter] at hx; dsimp only at hx
      rcases hx.2.2 with ⟨_, _, hd3, hsum, _⟩
      dsimp only [φ]
      rw [show a + b + (r - a - b) = r by omega,
        show a + b - a = b by omega]
    calc ∑ x ∈ domL, T2 x.1 x.2.1 x.2.2
        = ∑ x ∈ domL, T2 ((φ x).1 + (φ x).2.1) (φ x).2.2 ((φ x).1 - (φ x).2.2) := Finset.sum_congr rfl hterm
      _ = ∑ y ∈ domL.image φ, T2 (y.1 + y.2.1) y.2.2 (y.1 - y.2.2) :=
          (Finset.sum_image (f := fun y : (s : ℕ) × ((t : ℕ) × ℕ) => T2 (y.1 + y.2.1) y.2.2 (y.1 - y.2.2)) hinj).symm
      _ ≤ ∑ y ∈ domR, T2 (y.1 + y.2.1) y.2.2 (y.1 - y.2.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun y hy _ => ?_
          rw [mem_sigma, mem_Icc, mem_sigma, mem_Icc, mem_range] at hy
          dsimp only [T2]
          have hsub1 : y.1 + y.2.1 - y.2.2 - (y.1 - y.2.2) = y.2.1 := by omega
          have hsub2 : y.1 + y.2.1 - y.2.1 = y.1 := by omega
          rw [hsub1, hsub2]
          exact div_nonneg (mul_nonneg (Real.rpow_nonneg (tauVal_nonneg _) _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))
            (Real.rpow_nonneg (levelWeight_pos hB_pos (by omega)).le _)
  have hb0 := hT0_le.trans (bipart_block_sum_le hhyp hbh hD γ (I1 ∪ I2) h hdeg hinf)
  have hb1 := hT1_le.trans (bipart_block_sum_le hhyp hbh hD γ (I0 ∪ I2) h hdeg hinf)
  have hb2 := hT2_le.trans (bipart_block_sum_le hhyp hbh hD γ (I0 ∪ I1) h hdeg hinf)
  calc _ ≤ K_bound * (10 / 21 : ℝ) *
          (∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T0 r p.1 p.2 +
           ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T1 r p.1 p.2 +
           ∑ r ∈ Finset.Icc r0 D, ∑ p ∈ balTriples r, T2 r p.1 p.2) := hstep_34
    _ ≤ K_bound * (10 / 21 : ℝ) *
          ((123 / 100 : ℝ) * lambdaD D γ B_D * l1Norm h +
           (123 / 100 : ℝ) * lambdaD D γ B_D * l1Norm h +
           (123 / 100 : ℝ) * lambdaD D γ B_D * l1Norm h) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (3 * (10 / 21 : ℝ) * K_bound * (123 / 100 : ℝ)) * lambdaD D γ B_D * l1Norm h := by ring

/-- **Line 5 (Balanced-Window Contraction):**
For any `r0 ∈ {3, 4}`, `γ ≥ 0`, `K_bound ≥ 0`, `pmin` (`2/9` for `r0 = 3`, `2/7` for `r0 = 4`)
such that `K_bound` dominates `(25/36)^{γ q_r (1 - λ)} * exp(2/3)` for all `r ≥ r0`,
the tail sum `∑_{r = r0}^D B_r(h)^{q_r} / w(r)^{q_r}` is bounded by
`((3 * (10/21) * K_bound * (123/100)) / pmin) * Λ_D(γ) * ‖h‖_1`. -/
lemma balanced_window_contraction (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D)
    {γ K_bound pmin : ℝ} {r0 : ℕ}
    (hγ : 0 ≤ γ) (hK_nn : 0 ≤ K_bound)
    (hpmin : (r0 = 3 ∧ pmin = 2 / 9) ∨ (r0 = 4 ∧ pmin = 2 / 7))
    (hK_unif : ∀ r : ℕ, r0 ≤ r →
      (25 / 36 : ℝ) ^ (γ * qExp r * (1 - (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3)))) *
        Real.exp (2 / 3) ≤ K_bound)
    {n : ℕ} (h : Cube n → ℝ) (hdeg : degLe D h) (hinf : linfNorm h ≤ 1) :
    ∑ r ∈ Finset.Icc r0 D, levelSumQ r h / (levelWeight γ B_D r) ^ qExp r ≤
      ((3 * (10 / 21 : ℝ) * K_bound * (123 / 100 : ℝ)) / pmin) * lambdaD D γ B_D * l1Norm h := by
  have hpmin_pos : 0 < pmin := by rcases hpmin with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hr0_ge3 : 3 ≤ r0 := by rcases hpmin with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hB_pos : 0 < B_D := lt_of_lt_of_le zero_lt_one hbh.one_le
  have hper_pi := fun π : Fin n → Fin 3 =>
    balanced_window_fixed_partition hhyp hbh hD hγ hK_nn hr0_ge3 hK_unif h hdeg hinf π
  -- Average over all 3^n partitions π : Fin n → Fin 3 using balanced_partition_count_lower
  have havg :
      pmin * (3 : ℝ) ^ n * ∑ r ∈ Finset.Icc r0 D, levelSumQ r h / (levelWeight γ B_D r) ^ qExp r ≤
      ∑ π : Fin n → Fin 3,
        ∑ r ∈ Finset.Icc r0 D,
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            if isBalancedTriple r
                (S ∩ Finset.univ.filter (fun i => π i = 0)).card
                (S ∩ Finset.univ.filter (fun i => π i = 1)).card
                (S ∩ Finset.univ.filter (fun i => π i = 2)).card
            then |fourierCoeff h S| ^ qExp r else 0) / (levelWeight γ B_D r) ^ qExp r := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [← Finset.sum_div]
    have hw_pos : 0 < (levelWeight γ B_D r) ^ qExp r :=
      Real.rpow_pos_of_pos (levelWeight_pos hB_pos (by have := (mem_Icc.mp hr).1; omega)) _
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hw_pos.le
    rw [Finset.sum_comm]
    unfold levelSumQ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hScard : S.card = r := (mem_powersetCard.mp hS).2
    have hcnt_inter : ∀ (π : Fin n → Fin 3) (j : Fin 3),
        S ∩ Finset.univ.filter (fun i => π i = j) = S.filter (fun i => π i = j) := by
      intro π j; ext i; simp
    simp_rw [hcnt_inter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcond : (3 ≤ r ∧ pmin = 2 / 9) ∨ (4 ≤ r ∧ pmin = 2 / 7) := by
      rcases hpmin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨(mem_Icc.mp hr).1, rfl⟩
      · right; exact ⟨(mem_Icc.mp hr).1, rfl⟩
    have hlow := balanced_partition_count_lower S hScard hcond
    exact mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg (abs_nonneg _) _)
  have hsum_pi :
      ∑ π : Fin n → Fin 3,
        ∑ r ∈ Finset.Icc r0 D,
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            if isBalancedTriple r
                (S ∩ Finset.univ.filter (fun i => π i = 0)).card
                (S ∩ Finset.univ.filter (fun i => π i = 1)).card
                (S ∩ Finset.univ.filter (fun i => π i = 2)).card
            then |fourierCoeff h S| ^ qExp r else 0) / (levelWeight γ B_D r) ^ qExp r ≤
      (3 : ℝ) ^ n * ((3 * (10 / 21 : ℝ) * K_bound * (123 / 100 : ℝ)) * lambdaD D γ B_D * l1Norm h) := by
    calc _ ≤ ∑ _π : Fin n → Fin 3,
              ((3 * (10 / 21 : ℝ) * K_bound * (123 / 100 : ℝ)) * lambdaD D γ B_D * l1Norm h) :=
            Finset.sum_le_sum fun π _ => hper_pi π
      _ = (3 : ℝ) ^ n * ((3 * (10 / 21 : ℝ) * K_bound * (123 / 100 : ℝ)) * lambdaD D γ B_D * l1Norm h) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; ring
  have hcomb := havg.trans hsum_pi
  have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hdiv : pmin * ∑ r ∈ Finset.Icc r0 D, levelSumQ r h / (levelWeight γ B_D r) ^ qExp r ≤
      (3 * (10 / 21 : ℝ) * K_bound * (123 / 100 : ℝ)) * lambdaD D γ B_D * l1Norm h := by
    nlinarith [hcomb, h3n_pos]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpmin_pos]
  linarith

/-! ### Section 8: Line 6 (Closing the Bootstrap) & Flagship Theorems A and B -/

/-- Helper numerical bound: `Real.exp (2 / 3) ≤ 196 / 100`. -/
private lemma exp_two_thirds_le : Real.exp (2 / 3) ≤ 196 / 100 := by
  have he_lt : Real.exp 1 < 272 / 100 := by
    have := Real.exp_one_lt_d9; linarith
  have hcube : (Real.exp (2 / 3)) ^ (3 : ℕ) ≤ (196 / 100 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have h2 : (3 : ℕ) * (2 / 3 : ℝ) = (2 : ℕ) * (1 : ℝ) := by norm_num
    rw [h2, Real.exp_nat_mul]
    have hsq : (Real.exp 1) ^ (2 : ℕ) ≤ (272 / 100 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le 2
    norm_num at hsq ⊢
    linarith
  by_contra hlt
  push Not at hlt
  have : (196 / 100 : ℝ) ^ (3 : ℕ) < (Real.exp (2 / 3)) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  linarith

/-- Generic Line-6 bootstrap closure for `Λ_D(γ)`:
given `r0 ∈ {3, 4}` and contraction factor `ρ < 1`, bounds `Λ_D(γ)` in terms of base levels `1 ≤ r < r0`. -/
lemma lambdaD_bootstrap_bound (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D)
    {γ K_bound pmin : ℝ} {r0 : ℕ}
    (hγ : 0 ≤ γ) (hK_nn : 0 ≤ K_bound)
    (hpmin : (r0 = 3 ∧ pmin = 2 / 9) ∨ (r0 = 4 ∧ pmin = 2 / 7))
    (hK_unif : ∀ r : ℕ, r0 ≤ r →
      (25 / 36 : ℝ) ^ (γ * qExp r * (1 - (2 * (r : ℝ)) / ((4 * (r : ℝ) + 2) * (2 * (r : ℝ) + 3)))) *
        Real.exp (2 / 3) ≤ K_bound)
    {ρ : ℝ} (hρ_eq : (3 * (10 / 21 : ℝ) * K_bound * (123 / 100 : ℝ)) / pmin ≤ ρ) (hρ_lt1 : ρ < 1) :
    lambdaD D γ B_D ≤
      (1 / (1 - ρ)) *
        ∑ r ∈ Finset.Icc 1 (min D (r0 - 1)),
          9 * B_D ^ (pExp r / 2 + qExp r / (r : ℝ)) * (D : ℝ) ^ ((r : ℝ) / 2) / (r : ℝ) ^ (γ * qExp r) := by
  have hB_pos : 0 < B_D := lt_of_lt_of_le zero_lt_one hbh.one_le
  set base := ∑ r ∈ Finset.Icc 1 (min D (r0 - 1)),
    9 * B_D ^ (pExp r / 2 + qExp r / (r : ℝ)) * (D : ℝ) ^ ((r : ℝ) / 2) / (r : ℝ) ^ (γ * qExp r)
  have hbase_nn : 0 ≤ base := Finset.sum_nonneg fun r hr => by
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    positivity
  -- Show every element of the lambdaD supremum set is ≤ base + ρ * lambdaD
  have hall_le : lambdaD D γ B_D ≤ base + ρ * lambdaD D γ B_D := by
    apply csSup_le
    · -- Set is nonempty (already seen in lambdaD_nonneg)
      refine ⟨0, 0, fun _ => 1, ?_, ?_, ?_, ?_⟩
      · intro S hS
        have : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
        omega
      · unfold linfNorm; simp
      · unfold l1Norm; rw [show (fun _ : Cube 0 => |(1 : ℝ)|) = fun _ => 1 by funext _; norm_num,
          expectation_const]; norm_num
      · unfold weightedSpec levelSumQ
        have h0 : ∑ r ∈ Finset.Icc 1 D,
            (∑ S ∈ (Finset.univ : Finset (Fin 0)).powersetCard r, |fourierCoeff (fun _ => (1 : ℝ)) S| ^ qExp r) /
            (levelWeight γ B_D r) ^ qExp r = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hemp : (Finset.univ : Finset (Fin 0)).powersetCard r = ∅ := by
            ext S; simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
            intro ⟨_, hcard⟩
            have : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
            omega
          rw [hemp, Finset.sum_empty, zero_div]
        rw [h0, zero_div]
    · rintro v ⟨n, h, hdeg, hinf, hl1, rfl⟩
      rw [div_le_iff₀ hl1]
      -- Split weightedSpec into r ∈ [1, min D (r0 - 1)] and r ∈ [r0, D]
      have hsplit : weightedSpec D γ B_D h =
          (∑ r ∈ Finset.Icc 1 (min D (r0 - 1)), levelSumQ r h / (levelWeight γ B_D r) ^ qExp r) +
          (∑ r ∈ Finset.Icc r0 D, levelSumQ r h / (levelWeight γ B_D r) ^ qExp r) := by
        unfold weightedSpec
        have hdisj : Disjoint (Finset.Icc 1 (min D (r0 - 1))) (Finset.Icc r0 D) := by
          rw [Finset.disjoint_left]; intro r h1 h2; rw [mem_Icc] at h1 h2; omega
        have hunion : Finset.Icc 1 (min D (r0 - 1)) ∪ Finset.Icc r0 D = Finset.Icc 1 D := by
          ext r; simp only [mem_union, mem_Icc]
          have hr0_ge3 : 3 ≤ r0 := by rcases hpmin with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          omega
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsplit]
      have hbase_part :
          ∑ r ∈ Finset.Icc 1 (min D (r0 - 1)), levelSumQ r h / (levelWeight γ B_D r) ^ qExp r ≤
            base * l1Norm h := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
        have hrD : r ≤ D := le_trans (mem_Icc.mp hr).2 (min_le_left _ _)
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hbase_r := levelSumQ_le_base hhyp hbh hD hr1 hrD h hdeg hinf
        have hw_eq : (levelWeight γ B_D r) ^ qExp r = (r : ℝ) ^ (γ * qExp r) * B_D ^ (-(qExp r / (r : ℝ))) := by
          unfold levelWeight
          rw [Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hB_pos.le _),
            ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hB_pos.le]
          congr 2; ring
        have hw_pos : 0 < (levelWeight γ B_D r) ^ qExp r :=
          Real.rpow_pos_of_pos (levelWeight_pos hB_pos hr1) _
        calc levelSumQ r h / (levelWeight γ B_D r) ^ qExp r
            ≤ (9 * B_D ^ (pExp r / 2) * (D : ℝ) ^ ((r : ℝ) / 2) * l1Norm h) /
                (levelWeight γ B_D r) ^ qExp r :=
              div_le_div_of_nonneg_right hbase_r hw_pos.le
          _ = 9 * B_D ^ (pExp r / 2 + qExp r / (r : ℝ)) * (D : ℝ) ^ ((r : ℝ) / 2) /
                (r : ℝ) ^ (γ * qExp r) * l1Norm h := by
              rw [hw_eq, Real.rpow_add hB_pos, Real.rpow_neg hB_pos.le]
              have h1 : (r : ℝ) ^ (γ * qExp r) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
              have h2 : B_D ^ (qExp r / (r : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
              field_simp [h1, h2]
      have htail_part := balanced_window_contraction hhyp hbh hD hγ hK_nn hpmin hK_unif h hdeg hinf
      have hlam_nn := lambdaD_nonneg hhyp hbh hD γ
      have htail_le :
          ((3 * (10 / 21 : ℝ) * K_bound * (123 / 100 : ℝ)) / pmin) * lambdaD D γ B_D * l1Norm h ≤
            ρ * lambdaD D γ B_D * l1Norm h := by
        apply mul_le_mul_of_nonneg_right _ hl1.le
        exact mul_le_mul_of_nonneg_right hρ_eq hlam_nn
      linarith
  have h1mρ : 0 < 1 - ρ := by linarith
  have hmul : (1 - ρ) * lambdaD D γ B_D ≤ base := by linarith
  calc lambdaD D γ B_D
      = (1 / (1 - ρ)) * ((1 - ρ) * lambdaD D γ B_D) := by field_simp [h1mρ.ne']
    _ ≤ (1 / (1 - ρ)) * base := mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Homogeneity scaling: for any `h` (not restricted to `‖h‖_∞ ≤ 1`),
`∑_{r=1}^D B_r(h)^{q_r} / w(r)^{q_r} ≤ Λ_D(γ) · ‖h‖_1 · ‖h‖_∞`?
Wait: for fixed level `r`, `B_r(h)^{q_r} / w(r)^{q_r}` scales homogeneously of degree `q_r = 1 + r/(r+1)`:
so `B_r(h)^{q_r} ≤ w(r)^{q_r} · Λ_D(γ) · ‖h‖_1 · ‖h‖_∞^{r/(r+1)}`. -/
lemma levelSumQ_le_of_lambdaD (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D) {γ : ℝ} (hγ : 0 ≤ γ)
    {n r : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ D)
    (h : Cube n → ℝ) (hdeg : degLe D h) :
    levelSumQ r h ≤
      (r : ℝ) ^ (2 * γ) * lambdaD D γ B_D * l1Norm h * (linfNorm h) ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hB_pos : 0 < B_D := lt_of_lt_of_le zero_lt_one hbh.one_le
  have hqr_pos : 0 < qExp r := by unfold qExp; positivity
  have hqr_sub : qExp r - 1 = (r : ℝ) / ((r : ℝ) + 1) := by
    unfold qExp; field_simp [(by positivity : (r : ℝ) + 1 ≠ 0)]; ring
  rcases eq_or_lt_of_le (linfNorm_nonneg h) with hinf0 | hinf_pos
  · -- h ≡ 0
    have hall0 : ∀ x : Cube n, h x = 0 := fun x =>
      abs_eq_zero.mp (le_antisymm ((abs_le_linfNorm h x).trans hinf0.symm.le) (abs_nonneg _))
    have hcoeff0 : ∀ S, fourierCoeff h S = 0 := fun S => by unfold fourierCoeff expectation; simp [hall0]
    have hls0 : levelSumQ r h = 0 := by
      unfold levelSumQ; simp [hcoeff0, Real.zero_rpow hqr_pos.ne']
    rw [hls0]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _)
      (lambdaD_nonneg hhyp hbh hD γ)) (l1Norm_nonneg h)) (Real.rpow_nonneg (linfNorm_nonneg h) _)
  · -- Normalize h' = h / ‖h‖_∞
    set M := linfNorm h
    let h' : Cube n → ℝ := fun x => M⁻¹ * h x
    have hdeg' : degLe D h' := by
      intro S hS
      unfold fourierCoeff
      have hrew : (fun x => h' x * chi S x) = fun x => M⁻¹ * (h x * chi S x) := by
        funext x; dsimp only [h']; ring
      rw [hrew, expectation_smul]
      change M⁻¹ * fourierCoeff h S = 0
      rw [hdeg S hS, mul_zero]
    have hinf' : linfNorm h' ≤ 1 := by
      unfold linfNorm
      rw [Finset.sup'_le_iff]
      intro x _
      dsimp only [h']
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hinf_pos.le), inv_mul_le_iff₀ hinf_pos, mul_one]
      exact abs_le_linfNorm h x
    have hl1' : l1Norm h' = M⁻¹ * l1Norm h := by
      unfold l1Norm
      have hrew : (fun x => |h' x|) = fun x => M⁻¹ * |h x| := by
        funext x; dsimp only [h']; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hinf_pos.le)]
      rw [hrew, expectation_smul]
    have hls' : levelSumQ r h' = M ^ (-qExp r) * levelSumQ r h := by
      unfold levelSumQ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hc : fourierCoeff h' S = M⁻¹ * fourierCoeff h S := by
        unfold fourierCoeff
        have : (fun x => h' x * chi S x) = fun x => M⁻¹ * (h x * chi S x) := by
          funext x; dsimp only [h']; ring
        rw [this, expectation_smul]
      rw [hc, abs_mul, abs_of_nonneg (inv_nonneg.mpr hinf_pos.le),
        Real.mul_rpow (inv_nonneg.mpr hinf_pos.le) (abs_nonneg _), Real.rpow_neg hinf_pos.le,
        Real.inv_rpow hinf_pos.le]
    have hws := weightedSpec_le_lambdaD hhyp hbh hD γ h' hdeg' hinf'
    have hsingle : levelSumQ r h' / (levelWeight γ B_D r) ^ qExp r ≤ weightedSpec D γ B_D h' := by
      unfold weightedSpec
      exact Finset.single_le_sum (f := fun k => levelSumQ k h' / (levelWeight γ B_D k) ^ qExp k)
        (fun k hk => div_nonneg (levelSumQ_nonneg k h')
          (Real.rpow_nonneg (levelWeight_pos hB_pos (mem_Icc.mp hk).1).le _))
        (mem_Icc.mpr ⟨hr1, hrD⟩)
    have hbound' : levelSumQ r h' ≤ (levelWeight γ B_D r) ^ qExp r * lambdaD D γ B_D * l1Norm h' := by
      have hw_pos : 0 < (levelWeight γ B_D r) ^ qExp r :=
        Real.rpow_pos_of_pos (levelWeight_pos hB_pos hr1) _
      have := (div_le_iff₀ hw_pos).mp (hsingle.trans hws)
      linarith
    have hw_le : (levelWeight γ B_D r) ^ qExp r ≤ (r : ℝ) ^ (2 * γ) := by
      unfold levelWeight
      rw [Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hB_pos.le _),
        ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hB_pos.le]
      have hB_le1 : B_D ^ (-(1 : ℝ) / (r : ℝ) * qExp r) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hbh.one_le
        have hpos : 0 ≤ (1 : ℝ) / (r : ℝ) * qExp r := mul_nonneg (by positivity) (qExp_pos r).le
        have hneg : -(1 : ℝ) / (r : ℝ) * qExp r = -((1 : ℝ) / (r : ℝ) * qExp r) := by ring
        linarith
      have hr_le : (r : ℝ) ^ (γ * qExp r) ≤ (r : ℝ) ^ (2 * γ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1)
        have hq2 : qExp r ≤ 2 := by unfold qExp; rw [div_le_iff₀ (by positivity)]; linarith
        nlinarith
      calc (r : ℝ) ^ (γ * qExp r) * B_D ^ (-(1 : ℝ) / (r : ℝ) * qExp r)
          ≤ (r : ℝ) ^ (2 * γ) * 1 := mul_le_mul hr_le hB_le1 (by positivity) (by positivity)
        _ = (r : ℝ) ^ (2 * γ) := mul_one _
    rw [hls', hl1'] at hbound'
    have hmul := mul_le_mul_of_nonneg_left hbound' (Real.rpow_nonneg hinf_pos.le (qExp r))
    have hleft : M ^ qExp r * (M ^ (-qExp r) * levelSumQ r h) = levelSumQ r h := by
      rw [← mul_assoc, ← Real.rpow_add hinf_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hright : M ^ qExp r * ((levelWeight γ B_D r) ^ qExp r * lambdaD D γ B_D * (M⁻¹ * l1Norm h)) =
        (levelWeight γ B_D r) ^ qExp r * lambdaD D γ B_D * l1Norm h * M ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
      have hMp : M ^ qExp r * M⁻¹ = M ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hinf_pos, show qExp r + -1 = qExp r - 1 by ring, hqr_sub]
      calc M ^ qExp r * ((levelWeight γ B_D r) ^ qExp r * lambdaD D γ B_D * (M⁻¹ * l1Norm h))
          = (levelWeight γ B_D r) ^ qExp r * lambdaD D γ B_D * l1Norm h * (M ^ qExp r * M⁻¹) := by ring
        _ = _ := by rw [hMp]
    rw [hleft, hright] at hmul
    calc levelSumQ r h
        ≤ (levelWeight γ B_D r) ^ qExp r * lambdaD D γ B_D * l1Norm h * M ^ ((r : ℝ) / ((r : ℝ) + 1)) := hmul
      _ ≤ (r : ℝ) ^ (2 * γ) * lambdaD D γ B_D * l1Norm h * M ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
          have hnn : 0 ≤ lambdaD D γ B_D * l1Norm h * M ^ ((r : ℝ) / ((r : ℝ) + 1)) :=
            mul_nonneg (mul_nonneg (lambdaD_nonneg hhyp hbh hD γ) (l1Norm_nonneg h))
              (Real.rpow_nonneg hinf_pos.le _)
          nlinarith [hw_le, hnn]

/-- **Main Theorem (Polynomial-in-`D` Non-Homogeneous L¹–L∞ Bohnenblust–Hille Inequality):**
For every `D ≥ 1`, every `B_D` satisfying the fixed-level Boolean Bohnenblust–Hille bound
(`BooleanBohnenblustHilleHyp D B_D`, Barbosa–Núñez-Alarcón–Pellegrino–Raposo Jr.
`arXiv:2610.15363v1` Section 3.2 eq. (3.30)), every `n`, every degree-`≤ D` polynomial
`h : Cube n → ℝ`, and every `1 ≤ r ≤ D`:
```
∑_{|S| = r} |ĥ(S)|^{2 - 1/(r+1)} ≤ 15 * r^{14} * (B_D^2 * D^{1/2} + B_D^{3/2} * D) * ‖h‖_1 * ‖h‖_∞^{r/(r+1)}.
```
In particular, when `B_D ≤ C_BH * D^{5/2} * (1 + log D)^3` (`C_BH ≥ 1`), this yields
```
∑_{|S| = r} |ĥ(S)|^{2 - 1/(r+1)} ≤ 30 * C_BH^2 * r^{14} * D^{11/2} * (1 + log D)^6 * ‖h‖_1 * ‖h‖_∞^{r/(r+1)}.
``` -/
theorem polyD_nonhomog_BH (hhyp : HypercontractivityHyp) {D : ℕ} {B_D : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D)
    {n r : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ D)
    (h : Cube n → ℝ) (hdeg : degLe D h) :
    levelSumQ r h ≤
      15 * (r : ℝ) ^ (14 : ℕ) * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) + B_D ^ (3 / 2 : ℝ) * (D : ℝ)) *
        l1Norm h * (linfNorm h) ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
  have hB_pos : 0 < B_D := lt_of_lt_of_le zero_lt_one hbh.one_le
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  -- Instantiate bootstrap at γ = 7, r0 = 3, pmin = 2/9, K_bound = (1/50) * (196/100) = 49/1250, ρ = 1/3
  have hK7 : ∀ k : ℕ, 3 ≤ k →
      (25 / 36 : ℝ) ^ ((7 : ℝ) * qExp k * (1 - (2 * (k : ℝ)) / ((4 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)))) *
        Real.exp (2 / 3) ≤ 49 / 1250 := by
    intro k hk
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hq_ge : (7 / 4 : ℝ) ≤ qExp k := by
      unfold qExp; rw [le_div_iff₀ (by linarith)]; linarith
    have hlam_le : (2 * (k : ℝ)) / ((4 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)) ≤ 1 / 12 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hexp_ge : (11 : ℝ) ≤ (7 : ℝ) * qExp k * (1 - (2 * (k : ℝ)) / ((4 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3))) := by
      nlinarith
    have hpow_le : (25 / 36 : ℝ) ^ ((7 : ℝ) * qExp k * (1 - (2 * (k : ℝ)) / ((4 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)))) ≤
        (1 / 50 : ℝ) := by
      calc (25 / 36 : ℝ) ^ ((7 : ℝ) * qExp k * (1 - (2 * (k : ℝ)) / ((4 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3))))
          ≤ (25 / 36 : ℝ) ^ (11 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
        _ = (25 / 36 : ℝ) ^ (11 : ℕ) := Real.rpow_natCast _ 11
        _ ≤ 1 / 50 := by norm_num
    have hexp := exp_two_thirds_le
    calc _ ≤ (1 / 50 : ℝ) * (196 / 100 : ℝ) :=
          mul_le_mul hpow_le hexp (Real.exp_pos _).le (by norm_num)
      _ = 49 / 1250 := by norm_num
  have hlam7 := lambdaD_bootstrap_bound hhyp hbh hD (γ := 7) (K_bound := 49 / 1250) (pmin := 2 / 9) (r0 := 3)
    (by norm_num) (by norm_num) (Or.inl ⟨rfl, rfl⟩) hK7 (ρ := 1 / 3) (by norm_num) (by norm_num)
  -- Bound the base sum over r ∈ Icc 1 (min D 2)
  have hbase_le :
      ∑ k ∈ Finset.Icc 1 (min D 2),
        9 * B_D ^ (pExp k / 2 + qExp k / (k : ℝ)) * (D : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ) ^ ((7 : ℝ) * qExp k) ≤
        10 * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) + B_D ^ (3 / 2 : ℝ) * (D : ℝ)) := by
    have hsub : Finset.Icc 1 (min D 2) ⊆ ({1, 2} : Finset ℕ) := by
      intro k hk; rw [mem_Icc] at hk; simp; omega
    calc ∑ k ∈ Finset.Icc 1 (min D 2),
          9 * B_D ^ (pExp k / 2 + qExp k / (k : ℝ)) * (D : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ) ^ ((7 : ℝ) * qExp k)
        ≤ ∑ k ∈ ({1, 2} : Finset ℕ),
          9 * B_D ^ (pExp k / 2 + qExp k / (k : ℝ)) * (D : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ) ^ ((7 : ℝ) * qExp k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by
              rcases mem_insert.mp hk with rfl | h2
              · norm_num
              · rw [mem_singleton.mp h2]; norm_num
            positivity
      _ = 9 * B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) +
            9 * B_D ^ (3 / 2 : ℝ) * (D : ℝ) / (2 : ℝ) ^ ((35 / 3 : ℝ)) := by
          rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
          unfold pExp qExp
          norm_num
      _ ≤ 10 * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) + B_D ^ (3 / 2 : ℝ) * (D : ℝ)) := by
          have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (35 / 3 : ℝ) :=
            Real.one_le_rpow (by norm_num) (by norm_num)
          have hterm2 : 9 * B_D ^ (3 / 2 : ℝ) * (D : ℝ) / (2 : ℝ) ^ (35 / 3 : ℝ) ≤
              9 * B_D ^ (3 / 2 : ℝ) * (D : ℝ) :=
            div_le_self (by positivity) h2pow
          have h1_nn : 0 ≤ B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) := by positivity
          have h2_nn : 0 ≤ B_D ^ (3 / 2 : ℝ) * (D : ℝ) := by positivity
          linarith
  have hlam7_final :
      lambdaD D 7 B_D ≤ 15 * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) + B_D ^ (3 / 2 : ℝ) * (D : ℝ)) := by
    have hstep : (1 / (1 - (1 / 3 : ℝ))) *
        (10 * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) + B_D ^ (3 / 2 : ℝ) * (D : ℝ))) =
        15 * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) + B_D ^ (3 / 2 : ℝ) * (D : ℝ)) := by ring
    calc lambdaD D 7 B_D
        ≤ (1 / (1 - (1 / 3 : ℝ))) *
            ∑ k ∈ Finset.Icc 1 (min D 2),
              9 * B_D ^ (pExp k / 2 + qExp k / (k : ℝ)) * (D : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ) ^ ((7 : ℝ) * qExp k) := hlam7
      _ ≤ (1 / (1 - (1 / 3 : ℝ))) *
            (10 * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) + B_D ^ (3 / 2 : ℝ) * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hbase_le (by norm_num)
      _ = _ := hstep
  have hmain := levelSumQ_le_of_lambdaD hhyp hbh hD (γ := 7) (by norm_num) hr1 hrD h hdeg
  have hr14 : (r : ℝ) ^ (2 * (7 : ℝ)) = (r : ℝ) ^ (14 : ℕ) := by
    rw [show (2 * (7 : ℝ)) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr14] at hmain
  have hnn : 0 ≤ (r : ℝ) ^ (14 : ℕ) * l1Norm h * (linfNorm h) ^ ((r : ℝ) / ((r : ℝ) + 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (l1Norm_nonneg h)) (Real.rpow_nonneg (linfNorm_nonneg h) _)
  calc levelSumQ r h
      ≤ (r : ℝ) ^ (14 : ℕ) * lambdaD D 7 B_D * l1Norm h * (linfNorm h) ^ ((r : ℝ) / ((r : ℝ) + 1)) := hmain
    _ ≤ (r : ℝ) ^ (14 : ℕ) *
          (15 * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) + B_D ^ (3 / 2 : ℝ) * (D : ℝ))) *
          l1Norm h * (linfNorm h) ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
        nlinarith [hlam7_final, hnn]
    _ = 15 * (r : ℝ) ^ (14 : ℕ) * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) + B_D ^ (3 / 2 : ℝ) * (D : ℝ)) *
          l1Norm h * (linfNorm h) ^ ((r : ℝ) / ((r : ℝ) + 1)) := by ring

/-- Explicit `D^{11/2} (1 + log D)^6` form of `polyD_nonhomog_BH` when
`B_D ≤ C_BH * D^{5/2} * (1 + log D)^3` (`C_BH ≥ 1`). -/
theorem polyD_nonhomog_BH_explicit (hhyp : HypercontractivityHyp) {D : ℕ} {B_D C_BH : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D)
    (hC : 1 ≤ C_BH) (hBD_le : B_D ≤ C_BH * (D : ℝ) ^ (5 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ))
    {n r : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ D)
    (h : Cube n → ℝ) (hdeg : degLe D h) :
    levelSumQ r h ≤
      30 * C_BH ^ 2 * (r : ℝ) ^ (14 : ℕ) * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) *
        l1Norm h * (linfNorm h) ^ ((r : ℝ) / ((r : ℝ) + 1)) := by
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD_ge1
  have h1log_ge1 : 1 ≤ 1 + Real.log (D : ℝ) := by linarith
  have hB_pos : 0 < B_D := lt_of_lt_of_le zero_lt_one hbh.one_le
  have hterm1 : B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) ≤
      C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by
    have hsq := Real.rpow_le_rpow hB_pos.le hBD_le (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hD_pos.le, ← Real.rpow_natCast (1 + Real.log (D : ℝ)) 3,
      ← Real.rpow_mul (by positivity), Real.rpow_two C_BH] at hsq
    calc B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ)
        ≤ (C_BH ^ 2 * (D : ℝ) ^ ((5 / 2 : ℝ) * 2) * (1 + Real.log (D : ℝ)) ^ ((3 : ℝ) * 2)) * (D : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = C_BH ^ 2 * ((D : ℝ) ^ (5 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ)) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by
          rw [show (3 : ℝ) * 2 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num; ring
      _ = C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by
          rw [← Real.rpow_add hD_pos]; norm_num
  have hterm2 : B_D ^ (3 / 2 : ℝ) * (D : ℝ) ≤
      C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by
    have h32 := Real.rpow_le_rpow hB_pos.le hBD_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hD_pos.le, ← Real.rpow_natCast (1 + Real.log (D : ℝ)) 3,
      ← Real.rpow_mul (by positivity)] at h32
    have hC_le : C_BH ^ (3 / 2 : ℝ) ≤ C_BH ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hC (by norm_num)
    have hL_le : (1 + Real.log (D : ℝ)) ^ ((3 : ℝ) * (3 / 2)) ≤ (1 + Real.log (D : ℝ)) ^ (6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1log_ge1 (by norm_num)
    have hD_le : (D : ℝ) ^ ((5 / 2 : ℝ) * (3 / 2)) * (D : ℝ) ≤ (D : ℝ) ^ (11 / 2 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (D : ℝ)]
      rw [← Real.rpow_add hD_pos]
      exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
    calc B_D ^ (3 / 2 : ℝ) * (D : ℝ)
        ≤ (C_BH ^ (3 / 2 : ℝ) * (D : ℝ) ^ ((5 / 2 : ℝ) * (3 / 2)) *
            (1 + Real.log (D : ℝ)) ^ ((3 : ℝ) * (3 / 2))) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right h32 hD_pos.le
      _ = C_BH ^ (3 / 2 : ℝ) * ((D : ℝ) ^ ((5 / 2 : ℝ) * (3 / 2)) * (D : ℝ)) *
            (1 + Real.log (D : ℝ)) ^ ((3 : ℝ) * (3 / 2)) := by ring
      _ ≤ C_BH ^ (2 : ℝ) * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℝ) := by
          apply mul_le_mul (mul_le_mul hC_le hD_le (by positivity) (by positivity)) hL_le (by positivity) (by positivity)
      _ = C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by
          rw [Real.rpow_two, ← Real.rpow_natCast (1 + Real.log (D : ℝ)) 6]; norm_num
  have hmain := polyD_nonhomog_BH hhyp hbh hD hr1 hrD h hdeg
  have hnn : 0 ≤ (r : ℝ) ^ (14 : ℕ) * l1Norm h * (linfNorm h) ^ ((r : ℝ) / ((r : ℝ) + 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (l1Norm_nonneg h)) (Real.rpow_nonneg (linfNorm_nonneg h) _)
  nlinarith [hmain, hterm1, hterm2, hnn]

/-- **Theorem A (Global Summed `ℓ^{2 - 1/s}` Spectral Bound for Boolean Functions, `γ = 4`):**
For every `D ≥ 1`, every `B_D ≤ C_BH * D^{5/2} * (1 + log D)^3` (`C_BH ≥ 1`) satisfying
`BooleanBohnenblustHilleHyp D B_D`, and every Boolean function `f : Cube n → ℝ` of degree `≤ D`:
```
∑_{s=1}^D s · ∑_{|S| = s} |f̂(S)|^{2 - 1/s} ≤ 1000 · C_BH^2 · D^{27/2} · (1 + log D)^6 · I(f).
``` -/
theorem boolean_level_spectral_bound (hhyp : HypercontractivityHyp) {D : ℕ} {B_D C_BH : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 1 ≤ D)
    (hC : 1 ≤ C_BH) (hBD_le : B_D ≤ C_BH * (D : ℝ) ^ (5 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ))
    {n : ℕ} (f : Cube n → ℝ) (hbool : isBoolean f) (hdeg : degLe D f) :
    ∑ s ∈ Finset.Icc 1 D, (s : ℝ) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, |fourierCoeff f S| ^ (2 - 1 / (s : ℝ)) ≤
      1000 * C_BH ^ 2 * (D : ℝ) ^ (27 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) * totalInfluenceF f := by
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hB_pos : 0 < B_D := lt_of_lt_of_le zero_lt_one hbh.one_le
  have h1log_ge1 : 1 ≤ 1 + Real.log (D : ℝ) := by linarith [Real.log_nonneg hD_ge1]
  -- Instantiate bootstrap at γ = 4, r0 = 4, pmin = 2/7, K_bound = (81/1000) * (196/100), ρ = 49/50
  have hK4 : ∀ k : ℕ, 4 ≤ k →
      (25 / 36 : ℝ) ^ ((4 : ℝ) * qExp k * (1 - (2 * (k : ℝ)) / ((4 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)))) *
        Real.exp (2 / 3) ≤ (81 / 1000 : ℝ) * (196 / 100 : ℝ) := by
    intro k hk
    have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hq_ge : (9 / 5 : ℝ) ≤ qExp k := by
      unfold qExp; rw [le_div_iff₀ (by linarith)]; linarith
    have hlam_le : (2 * (k : ℝ)) / ((4 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)) ≤ 4 / 99 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hexp_ge : (69 / 10 : ℝ) ≤
        (4 : ℝ) * qExp k * (1 - (2 * (k : ℝ)) / ((4 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3))) := by
      nlinarith
    have hpow_le : (25 / 36 : ℝ) ^ ((4 : ℝ) * qExp k * (1 - (2 * (k : ℝ)) / ((4 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)))) ≤
        (81 / 1000 : ℝ) := by
      have h69 : ((25 / 36 : ℝ) ^ (69 / 10 : ℝ)) ^ (10 : ℕ) ≤ (81 / 1000 : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (69 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((69 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have h69_le : (25 / 36 : ℝ) ^ (69 / 10 : ℝ) ≤ 81 / 1000 := by
        by_contra hlt
        push Not at hlt
        have : (81 / 1000 : ℝ) ^ (10 : ℕ) < ((25 / 36 : ℝ) ^ (69 / 10 : ℝ)) ^ (10 : ℕ) :=
          pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
        linarith
      exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge).trans h69_le
    exact mul_le_mul hpow_le exp_two_thirds_le (Real.exp_pos _).le (by norm_num)
  have hlam4 := lambdaD_bootstrap_bound hhyp hbh hD (γ := 4)
    (K_bound := (81 / 1000 : ℝ) * (196 / 100 : ℝ)) (pmin := 2 / 7) (r0 := 4)
    (by norm_num) (by norm_num) (Or.inr ⟨rfl, rfl⟩) hK4 (ρ := 49 / 50) (by norm_num) (by norm_num)
  -- Bound the base sum over k ∈ {1, 2, 3}: ≤ 15 * C_BH^2 * D^{11/2} * (1 + log D)^6
  have hB_pow_bound : ∀ (a b : ℝ), 0 ≤ a → a ≤ 2 → 0 ≤ b → (5 / 2 : ℝ) * a + b ≤ 11 / 2 →
      B_D ^ a * (D : ℝ) ^ b ≤ C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by
    intro a b ha0 ha2 hb0 hab
    have hpow := Real.rpow_le_rpow hB_pos.le hBD_le ha0
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hD_pos.le, ← Real.rpow_natCast (1 + Real.log (D : ℝ)) 3,
      ← Real.rpow_mul (by positivity)] at hpow
    have hC_le : C_BH ^ a ≤ C_BH ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC ha2
    have hL_le : (1 + Real.log (D : ℝ)) ^ ((3 : ℝ) * a) ≤ (1 + Real.log (D : ℝ)) ^ (6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1log_ge1 (by linarith)
    have hD_le : (D : ℝ) ^ ((5 / 2 : ℝ) * a) * (D : ℝ) ^ b ≤ (D : ℝ) ^ (11 / 2 : ℝ) := by
      rw [← Real.rpow_add hD_pos]
      exact Real.rpow_le_rpow_of_exponent_le hD_ge1 hab
    calc B_D ^ a * (D : ℝ) ^ b
        ≤ (C_BH ^ a * (D : ℝ) ^ ((5 / 2 : ℝ) * a) * (1 + Real.log (D : ℝ)) ^ ((3 : ℝ) * a)) * (D : ℝ) ^ b :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = C_BH ^ a * ((D : ℝ) ^ ((5 / 2 : ℝ) * a) * (D : ℝ) ^ b) * (1 + Real.log (D : ℝ)) ^ ((3 : ℝ) * a) := by ring
      _ ≤ C_BH ^ (2 : ℝ) * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℝ) :=
          mul_le_mul (mul_le_mul hC_le hD_le (by positivity) (by positivity)) hL_le (by positivity) (by positivity)
      _ = C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by
          rw [Real.rpow_two, ← Real.rpow_natCast (1 + Real.log (D : ℝ)) 6]; norm_num
  have hlam4_950 :
      lambdaD D 4 B_D ≤ 950 * C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by
    set M := C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ)
    have hsub : Finset.Icc 1 (min D 3) ⊆ ({1, 2, 3} : Finset ℕ) := by
      intro k hk; rw [mem_Icc] at hk; simp; omega
    have hbase3 :
        ∑ k ∈ Finset.Icc 1 (min D 3),
          9 * B_D ^ (pExp k / 2 + qExp k / (k : ℝ)) * (D : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ) ^ ((4 : ℝ) * qExp k) ≤
        19 * M := by
      calc _ ≤ ∑ k ∈ ({1, 2, 3} : Finset ℕ),
            9 * B_D ^ (pExp k / 2 + qExp k / (k : ℝ)) * (D : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ) ^ ((4 : ℝ) * qExp k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by
              simp only [mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl | rfl <;> norm_num
            positivity
        _ = 9 * (B_D ^ (2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ)) +
            9 * (B_D ^ (3 / 2 : ℝ) * (D : ℝ) ^ (1 : ℝ)) / (2 : ℝ) ^ (20 / 3 : ℝ) +
            9 * (B_D ^ (4 / 3 : ℝ) * (D : ℝ) ^ (3 / 2 : ℝ)) / (3 : ℝ) ^ (7 : ℝ) := by
            rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
              Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
            unfold pExp qExp; norm_num; ring
        _ ≤ 9 * M + 9 * M + 1 * M := by
            have h1 := hB_pow_bound 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have h2 := hB_pow_bound (3 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have h3 := hB_pow_bound (4 / 3) (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            have hd2 : (1 : ℝ) ≤ (2 : ℝ) ^ (20 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
            have hd3 : (9 : ℝ) ≤ (3 : ℝ) ^ (7 : ℝ) := by
              rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            have hterm2 : 9 * (B_D ^ (3 / 2 : ℝ) * (D : ℝ) ^ (1 : ℝ)) / (2 : ℝ) ^ (20 / 3 : ℝ) ≤ 9 * M := by
              calc _ ≤ 9 * (B_D ^ (3 / 2 : ℝ) * (D : ℝ) ^ (1 : ℝ)) := div_le_self (by positivity) hd2
                _ ≤ 9 * M := by linarith
            have hterm3 : 9 * (B_D ^ (4 / 3 : ℝ) * (D : ℝ) ^ (3 / 2 : ℝ)) / (3 : ℝ) ^ (7 : ℝ) ≤ 1 * M := by
              rw [div_le_iff₀ (by positivity)]
              have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
              nlinarith [h3, hd3, hM_nn]
            linarith
        _ = 19 * M := by ring
    calc lambdaD D 4 B_D
        ≤ (1 / (1 - (49 / 50 : ℝ))) * (19 * M) :=
          hlam4.trans (mul_le_mul_of_nonneg_left hbase3 (by norm_num))
      _ = 950 * M := by ring
      _ = 950 * C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by dsimp only [M]; ring
  -- Apply weightedSpec_le_lambdaD to each discrete derivative g_i = D_i f (note s = 1 handled directly!)
  -- First, relate ∑_{s=1}^D s * ∑_{|S|=s} |f̂(S)|^{2 - 1/s} to ∑_i ∑_{r=0}^{D-1} levelSumQ r (D_i f)
  have hdouble_count :
      ∑ s ∈ Finset.Icc 1 D, (s : ℝ) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, |fourierCoeff f S| ^ (2 - 1 / (s : ℝ)) =
      ∑ i : Fin n,
        (|fourierCoeff f {i}| +
          ∑ r ∈ Finset.Icc 1 (D - 1), levelSumQ r (discreteDeriv i f)) := by
    -- Split s = 1 and s ∈ [2, D]
    have hsplit_s :
        ∑ s ∈ Finset.Icc 1 D, (s : ℝ) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, |fourierCoeff f S| ^ (2 - 1 / (s : ℝ)) =
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 1, |fourierCoeff f S|) +
        ∑ s ∈ Finset.Icc 2 D, (s : ℝ) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, |fourierCoeff f S| ^ (2 - 1 / (s : ℝ)) := by
      have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 D) := by
        rw [Finset.disjoint_left]; intro s h1 h2; rw [mem_singleton] at h1; rw [mem_Icc] at h2; omega
      have hunion : ({1} : Finset ℕ) ∪ Finset.Icc 2 D = Finset.Icc 1 D := by
        ext s; simp only [mem_union, mem_singleton, mem_Icc]; omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      simp only [Nat.cast_one, one_mul, div_one]
      norm_num
    rw [hsplit_s, Finset.sum_add_distrib]
    congr 1
    · -- s = 1: ∑_{|S|=1} |f̂(S)| = ∑ i, |f̂({i})|
      have himg : (Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))) =
          (Finset.univ : Finset (Fin n)).powersetCard 1 := by
        ext S; simp only [mem_image, mem_univ, true_and, mem_powersetCard, subset_univ]
        constructor
        · rintro ⟨i, rfl⟩; exact card_singleton i
        · intro hc; rcases Finset.card_eq_one.mp hc with ⟨i, rfl⟩; exact ⟨i, rfl⟩
      rw [← himg, Finset.sum_image]
      intro i _ j _ h; exact Finset.singleton_injective h
    · -- s ≥ 2: re-index s = r + 1 and double-count i ∈ S
      rw [Finset.sum_comm]
      have hshift :
          ∑ s ∈ Finset.Icc 2 D, (s : ℝ) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, |fourierCoeff f S| ^ (2 - 1 / (s : ℝ)) =
          ∑ r ∈ Finset.Icc 1 (D - 1), ((r + 1 : ℕ) : ℝ) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1), |fourierCoeff f S| ^ qExp r := by
        refine Finset.sum_nbij' (fun s => s - 1) (fun r => r + 1) ?_ ?_ ?_ ?_ ?_
        · intro s hs; rw [mem_Icc] at hs ⊢; omega
        · intro r hr; rw [mem_Icc] at hr ⊢; omega
        · intro s hs; rw [mem_Icc] at hs; omega
        · intro r hr; rw [mem_Icc] at hr; omega
        · intro s hs
          rw [mem_Icc] at hs
          have hs1 : s - 1 + 1 = s := by omega
          rw [hs1]
          congr 1
          refine Finset.sum_congr rfl fun S _ => ?_
          congr 1
          unfold qExp
          have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
          rw [hcast]
          field_simp [hs_pos.ne']; linarith [hcast]
      rw [hshift]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hqpos : 0 < qExp r := by unfold qExp; positivity
      -- Double-count: (r + 1) * ∑_{|S| = r + 1} |f̂(S)|^{q_r} = ∑ i, ∑_{|T| = r, i ∉ T} |f̂(insert i T)|^{q_r}
      have hper_i : ∀ i : Fin n,
          levelSumQ r (discreteDeriv i f) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
            if i ∈ S then |fourierCoeff f S| ^ qExp r else 0 := by
        intro i
        unfold levelSumQ
        rw [← Finset.sum_filter]
        have hfilt :
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard r, |fourierCoeff (discreteDeriv i f) T| ^ qExp r =
            ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun T => i ∉ T),
              |fourierCoeff f (insert i T)| ^ qExp r := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [fourierCoeff_discreteDeriv]
          split_ifs with hiT
          · simp [Real.zero_rpow hqpos.ne']
          · rfl
        rw [hfilt]
        refine Finset.sum_nbij' (fun T => insert i T) (fun S => S.erase i) ?_ ?_ ?_ ?_ ?_
        · intro T hT
          rw [mem_filter, mem_powersetCard] at hT
          rw [mem_filter, mem_powersetCard]
          exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem hT.2, hT.1.2]⟩, mem_insert_self i T⟩
        · intro S hS
          rw [mem_filter, mem_powersetCard] at hS
          rw [mem_filter, mem_powersetCard]
          exact ⟨⟨subset_univ _, by rw [card_erase_of_mem hS.2, hS.1.2]; omega⟩, notMem_erase i S⟩
        · intro T hT; exact erase_insert (mem_filter.mp hT).2
        · intro S hS; exact insert_erase (mem_filter.mp hS).2
        · intro _ _; rfl
      simp_rw [hper_i]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, (mem_powersetCard.mp hS).2, nsmul_eq_mul]
  rw [hdouble_count, ← sum_coordInfluenceF f, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  -- For each i: |f̂({i})| ≤ I_i(f), and ∑_{r=1}^{D-1} levelSumQ r (D_i f) ≤ D^8 * Λ_D(4) * I_i(f)
  have hdeg_i : degLe D (discreteDeriv i f) := fun T hT =>
    degLe_discreteDeriv i hdeg T (by omega)
  have hinf_i : linfNorm (discreteDeriv i f) ≤ 1 := linfNorm_discreteDeriv_le_one i hbool
  have hl1_i : l1Norm (discreteDeriv i f) = coordInfluenceF f i := l1Norm_discreteDeriv_eq_influence i hbool
  have hIi_nn : 0 ≤ coordInfluenceF f i := by rw [← hl1_i]; exact l1Norm_nonneg _
  have hdeg1_le : |fourierCoeff f {i}| ≤ coordInfluenceF f i := by
    have hcoeff_empty : fourierCoeff (discreteDeriv i f) ∅ = fourierCoeff f {i} := by
      rw [fourierCoeff_discreteDeriv]; simp
    rw [← hcoeff_empty, ← hl1_i]
    unfold fourierCoeff l1Norm expectation
    have h1 : (fun x : Cube n => discreteDeriv i f x * chi ∅ x) = discreteDeriv i f := by
      funext x; simp [chi]
    rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hhigher_le :
      ∑ r ∈ Finset.Icc 1 (D - 1), levelSumQ r (discreteDeriv i f) ≤
        (D : ℝ) ^ (8 : ℕ) * lambdaD D 4 B_D * coordInfluenceF f i := by
    have hws := weightedSpec_le_lambdaD hhyp hbh hD 4 (discreteDeriv i f) hdeg_i hinf_i
    rw [hl1_i] at hws
    have hsub : Finset.Icc 1 (D - 1) ⊆ Finset.Icc 1 D := fun r hr => by rw [mem_Icc] at hr ⊢; omega
    calc ∑ r ∈ Finset.Icc 1 (D - 1), levelSumQ r (discreteDeriv i f)
        ≤ ∑ r ∈ Finset.Icc 1 D, levelSumQ r (discreteDeriv i f) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
      _ ≤ ∑ r ∈ Finset.Icc 1 D,
            (D : ℝ) ^ (8 : ℕ) * (levelSumQ r (discreteDeriv i f) / (levelWeight 4 B_D r) ^ qExp r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
          have hrD : r ≤ D := (mem_Icc.mp hr).2
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have hw_pos : 0 < (levelWeight 4 B_D r) ^ qExp r :=
            Real.rpow_pos_of_pos (levelWeight_pos hB_pos hr1) _
          have hw_le : (levelWeight 4 B_D r) ^ qExp r ≤ (D : ℝ) ^ (8 : ℕ) := by
            unfold levelWeight
            rw [Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hB_pos.le _),
              ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hB_pos.le]
            have hB_le1 : B_D ^ (-(1 : ℝ) / (r : ℝ) * qExp r) ≤ 1 := by
              apply Real.rpow_le_one_of_one_le_of_nonpos hbh.one_le
              have hpos : 0 ≤ (1 : ℝ) / (r : ℝ) * qExp r := mul_nonneg (by positivity) (qExp_pos r).le
              have hneg : -(1 : ℝ) / (r : ℝ) * qExp r = -((1 : ℝ) / (r : ℝ) * qExp r) := by ring
              linarith
            have hr_le : (r : ℝ) ^ ((4 : ℝ) * qExp r) ≤ (D : ℝ) ^ (8 : ℕ) := by
              have hq2 : qExp r ≤ 2 := by unfold qExp; rw [div_le_iff₀ (by positivity)]; linarith
              calc (r : ℝ) ^ ((4 : ℝ) * qExp r)
                  ≤ (r : ℝ) ^ (8 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) (by linarith)
                _ = (r : ℝ) ^ (8 : ℕ) := Real.rpow_natCast _ 8
                _ ≤ (D : ℝ) ^ (8 : ℕ) := pow_le_pow_left₀ hr_pos.le (by exact_mod_cast hrD) 8
            calc _ ≤ (D : ℝ) ^ (8 : ℕ) * 1 := mul_le_mul hr_le hB_le1 (by positivity) (by positivity)
              _ = (D : ℝ) ^ (8 : ℕ) := mul_one _
          calc levelSumQ r (discreteDeriv i f)
              = (levelWeight 4 B_D r) ^ qExp r * (levelSumQ r (discreteDeriv i f) / (levelWeight 4 B_D r) ^ qExp r) :=
                (mul_div_cancel₀ _ hw_pos.ne').symm
            _ ≤ (D : ℝ) ^ (8 : ℕ) * (levelSumQ r (discreteDeriv i f) / (levelWeight 4 B_D r) ^ qExp r) :=
                mul_le_mul_of_nonneg_right hw_le (div_nonneg (levelSumQ_nonneg _ _) hw_pos.le)
      _ = (D : ℝ) ^ (8 : ℕ) * weightedSpec D 4 B_D (discreteDeriv i f) := by
          unfold weightedSpec; rw [← Finset.mul_sum]
      _ ≤ (D : ℝ) ^ (8 : ℕ) * (lambdaD D 4 B_D * coordInfluenceF f i) :=
          mul_le_mul_of_nonneg_left hws (by positivity)
      _ = (D : ℝ) ^ (8 : ℕ) * lambdaD D 4 B_D * coordInfluenceF f i := by ring
  -- Combine |f̂({i})| ≤ I_i and higher ≤ D^8 * 950 M * I_i (note 1 + 950 ≤ 1000 since M ≥ 1 and D^8 ≥ 1)
  have hM_ge1 : (1 : ℝ) ≤ C_BH ^ 2 * (D : ℝ) ^ (27 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := by
    have h1 : (1 : ℝ) ≤ C_BH ^ 2 := by nlinarith [hC]
    have h2 : (1 : ℝ) ≤ (D : ℝ) ^ (27 / 2 : ℝ) := Real.one_le_rpow hD_ge1 (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + Real.log (D : ℝ)) ^ (6 : ℕ) := one_le_pow₀ h1log_ge1
    nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]
  have hD8_mul : (D : ℝ) ^ (8 : ℕ) * (D : ℝ) ^ (11 / 2 : ℝ) = (D : ℝ) ^ (27 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hD_pos]; norm_num
  calc |fourierCoeff f {i}| + ∑ r ∈ Finset.Icc 1 (D - 1), levelSumQ r (discreteDeriv i f)
      ≤ coordInfluenceF f i + (D : ℝ) ^ (8 : ℕ) * lambdaD D 4 B_D * coordInfluenceF f i := by linarith
    _ ≤ (1 + (D : ℝ) ^ (8 : ℕ) * (950 * C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ))) *
          coordInfluenceF f i := by
        have := mul_le_mul_of_nonneg_left hlam4_950 (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ (8 : ℕ))
        nlinarith [hIi_nn]
    _ = (1 + 950 * (C_BH ^ 2 * (D : ℝ) ^ (27 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ))) * coordInfluenceF f i := by
        have : (D : ℝ) ^ (8 : ℕ) * (950 * C_BH ^ 2 * (D : ℝ) ^ (11 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ)) =
            950 * (C_BH ^ 2 * ((D : ℝ) ^ (8 : ℕ) * (D : ℝ) ^ (11 / 2 : ℝ)) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ)) := by ring
        rw [this, hD8_mul]
    _ ≤ (1000 * (C_BH ^ 2 * (D : ℝ) ^ (27 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ))) * coordInfluenceF f i := by
        nlinarith [hM_ge1, hIi_nn]
    _ = 1000 * C_BH ^ 2 * (D : ℝ) ^ (27 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) * coordInfluenceF f i := by ring

/-- Elementary finite Jensen inequality for `Real.log` (self-contained from `log x ≤ x - 1`). -/
private lemma finset_jensen_log {ι : Type*} (s : Finset ι) (w g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hsum : ∑ i ∈ s, w i = 1) (hg : ∀ i ∈ s, 0 < g i) :
    ∑ i ∈ s, w i * Real.log (g i) ≤ Real.log (∑ i ∈ s, w i * g i) := by
  have hne : s.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; rw [he, Finset.sum_empty] at hsum; norm_num at hsum
  set S := ∑ i ∈ s, w i * g i
  have hS_pos : 0 < S := Finset.sum_pos (fun i hi => mul_pos (hw i hi) (hg i hi)) hne
  have hpt : ∀ i ∈ s, w i * Real.log (g i) ≤ w i * Real.log S + w i * (g i / S - 1) := by
    intro i hi
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hg i hi) hS_pos)
    rw [Real.log_div (hg i hi).ne' hS_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hw i hi).le
    linarith
  have htot := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at htot
  have hzero : ∑ i ∈ s, w i * (g i / S - 1) = 0 := by
    have hrew : ∀ i ∈ s, w i * (g i / S - 1) = (w i * g i) / S - w i := fun i _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.sum_div,
      div_self hS_pos.ne', hsum, sub_self]
  linarith

/-- Inner Jensen bound at fixed level `s ≥ 1`: `H_s(f) ≤ 2 s W_s log(Z_s / W_s)`. -/
private lemma level_jensen_entropy {n : ℕ} (f : Cube n → ℝ) {s : ℕ} (hs1 : 1 ≤ s)
    (hWs_pos : 0 < ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (fourierCoeff f S) ^ 2) :
    let W := ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (fourierCoeff f S) ^ 2
    let Z := ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, |fourierCoeff f S| ^ (2 - 1 / (s : ℝ))
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) ≤
    2 * (s : ℝ) * W * Real.log (Z / W) := by
  intro W Z
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  set supp := ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S => fourierCoeff f S ≠ 0)
  have hsupp_W : ∑ S ∈ supp, (fourierCoeff f S) ^ 2 / W = 1 := by
    rw [← Finset.sum_div]
    have heq : ∑ S ∈ supp, (fourierCoeff f S) ^ 2 = W := by
      refine Finset.sum_subset (filter_subset _ _) fun S hS hnot => ?_
      have h0 : fourierCoeff f S = 0 := by by_contra hne; exact hnot (mem_filter.mpr ⟨hS, hne⟩)
      rw [h0]; ring
    rw [heq, div_self hWs_pos.ne']
  have hsupp_Z : ∑ S ∈ supp, ((fourierCoeff f S) ^ 2 / W) * |fourierCoeff f S| ^ (-(1 / (s : ℝ))) = Z / W := by
    have hterm : ∀ S ∈ supp,
        ((fourierCoeff f S) ^ 2 / W) * |fourierCoeff f S| ^ (-(1 / (s : ℝ))) =
          |fourierCoeff f S| ^ (2 - 1 / (s : ℝ)) / W := by
      intro S hS
      have hne : fourierCoeff f S ≠ 0 := (mem_filter.mp hS).2
      have habs_pos : 0 < |fourierCoeff f S| := abs_pos.mpr hne
      rw [← sq_abs (fourierCoeff f S), ← Real.rpow_two, div_mul_eq_mul_div, ← Real.rpow_add habs_pos,
        ← sub_eq_add_neg]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    congr 1
    refine Finset.sum_subset (filter_subset _ _) fun S hS hnot => ?_
    have h0 : fourierCoeff f S = 0 := by by_contra hne; exact hnot (mem_filter.mpr ⟨hS, hne⟩)
    have hexp_pos : 0 < 2 - 1 / (s : ℝ) := by
      have h1 : 1 / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr (by exact_mod_cast hs1)
      linarith
    rw [h0, abs_zero, Real.zero_rpow hexp_pos.ne']
  have hW_ne : W ≠ 0 := hWs_pos.ne'
  have hH_rew2 :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) =
      2 * (s : ℝ) * W *
        ∑ S ∈ supp, ((fourierCoeff f S) ^ 2 / W) * Real.log (|fourierCoeff f S| ^ (-(1 / (s : ℝ)))) := by
    have h1 :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) =
        ∑ S ∈ supp, (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) := by
      symm; refine Finset.sum_subset (filter_subset _ _) fun S hS hnot => ?_
      have h0 : fourierCoeff f S = 0 := by by_contra hne; exact hnot (mem_filter.mpr ⟨hS, hne⟩)
      rw [h0]; simp
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hne : fourierCoeff f S ≠ 0 := (mem_filter.mp hS).2
    have habs_pos : 0 < |fourierCoeff f S| := abs_pos.mpr hne
    rw [Real.log_rpow habs_pos, ← sq_abs (fourierCoeff f S), one_div, Real.log_inv, Real.log_pow]
    push_cast
    field_simp [hW_ne, hs_pos.ne']
  rw [hH_rew2]
  have hj := finset_jensen_log supp (fun S => (fourierCoeff f S) ^ 2 / W)
    (fun S => |fourierCoeff f S| ^ (-(1 / (s : ℝ))))
    (fun S hS => div_pos (sq_pos_of_ne_zero (mem_filter.mp hS).2) hWs_pos)
    hsupp_W
    (fun S hS => Real.rpow_pos_of_pos (abs_pos.mpr (mem_filter.mp hS).2) _)
  rw [hsupp_Z] at hj
  exact mul_le_mul_of_nonneg_left hj (by positivity)

/-- **Theorem B (Unconditional Degree-Logarithmic FEI, 4-Line Double Jensen):**
For every `D ≥ 2`, every `B_D ≤ C_BH * D^{5/2} * (1 + log D)^3` (`C_BH ≥ 1`) satisfying
`BooleanBohnenblustHilleHyp D B_D`, and every Boolean function `f : Cube n → ℝ` of degree `≤ D`:
```
H(f) ≤ (27 · log D + 12 · log (1 + log D) + 4 · log C_BH + 15) · I(f).
```
(This is the explicit finite-`D` form of `H(f) ≤ (27 + o_D(1)) (log D) I(f)`.) -/
theorem boolean_degree_log_FEI (hhyp : HypercontractivityHyp) {D : ℕ} {B_D C_BH : ℝ}
    (hbh : BooleanBohnenblustHilleHyp D B_D) (hD : 2 ≤ D)
    (hC : 1 ≤ C_BH) (hBD_le : B_D ≤ C_BH * (D : ℝ) ^ (5 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ))
    {n : ℕ} (f : Cube n → ℝ) (hbool : isBoolean f) (hdeg : degLe D f) :
    fourierEntropy f ≤
      (27 * Real.log (D : ℝ) + 12 * Real.log (1 + Real.log (D : ℝ)) + 4 * Real.log C_BH + 15) *
        totalInfluenceF f := by
  have hD1 : 1 ≤ D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hC_pos : 0 < C_BH := by linarith
  have h1log_pos : 0 < 1 + Real.log (D : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hD1 : (1 : ℝ) ≤ D)]
  -- Parseval for Boolean f: ∑ S, f̂(S)^2 = 1
  have hpars : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
    rw [← parseval]
    have hsq1 : (fun x : Cube n => (f x) ^ 2) = fun _ => 1 := by
      funext x; rcases hbool x with h1 | h1 <;> rw [h1] <;> norm_num
    rw [hsq1, expectation_const]
  -- Non-negativity of totalInfluenceF f
  have hI_nn : 0 ≤ totalInfluenceF f :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  -- Case I(f) = 0: f is constant, H(f) = 0
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hzero_nonempty : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff f S = 0 := by
      intro S hSne
      have hterm0 : (S.card : ℝ) * (fourierCoeff f S) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun T _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).mp
          hI0.symm S (mem_univ S)
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hsq0 : (fourierCoeff f S) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq0
    have hempty_sq : (fourierCoeff f ∅) ^ 2 = 1 := by
      rw [← hpars]
      symm
      rw [Finset.sum_eq_single ∅]
      · intro S _ hSne; rw [hzero_nonempty S hSne]; ring
      · intro h; exact absurd (mem_univ ∅) h
    have hH0 : fourierEntropy f = 0 := by
      unfold fourierEntropy
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : S = ∅
      · subst hS; rw [hempty_sq]; simp
      · rw [hzero_nonempty S hS]; simp
    rw [hH0, ← hI0, mul_zero]
  -- Case I(f) > 0: split H(f) = H_∅ + H_+
  have hH_split : fourierEntropy f =
      (fourierCoeff f ∅) ^ 2 * Real.log (1 / (fourierCoeff f ∅) ^ 2) +
      ∑ s ∈ Finset.Icc 1 D, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) := by
    unfold fourierEntropy
    have hzero_hi : ∀ S : Finset (Fin n), D < S.card →
        (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) = 0 := by
      intro S hS; rw [hdeg S hS]; simp
    have hcover : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ D) =
        {∅} ∪ (Finset.Icc 1 D).biUnion (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_biUnion, mem_Icc,
        mem_powersetCard, subset_univ]
      constructor
      · intro hle
        by_cases h0 : S = ∅
        · left; exact h0
        · right; refine ⟨S.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0), hle⟩, rfl⟩
      · rintro (rfl | ⟨s, ⟨_, hsD⟩, rfl⟩)
        · simp
        · exact hsD
    have hdisj_0 : Disjoint ({∅} : Finset (Finset (Fin n)))
        ((Finset.Icc 1 D).biUnion (fun s => (Finset.univ : Finset (Fin n)).powersetCard s)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rw [mem_singleton] at h1; subst h1
      rw [mem_biUnion] at h2
      rcases h2 with ⟨s, hs, hS⟩
      rw [mem_Icc] at hs; rw [mem_powersetCard] at hS; simp at hS; omega
    have hpw_disj : Set.PairwiseDisjoint (Finset.Icc 1 D : Set ℕ)
        (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    calc ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2)
        = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ D),
            (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) := by
          symm; refine Finset.sum_subset (filter_subset _ _) fun S _ hnot => ?_
          have hgt : D < S.card := by
            by_contra hle; exact hnot (mem_filter.mpr ⟨mem_univ S, by omega⟩)
          exact hzero_hi S hgt
      _ = _ := by rw [hcover, Finset.sum_union hdisj_0, Finset.sum_singleton, Finset.sum_biUnion hpw_disj]
  -- Bound S = ∅ term: u log(1/u) ≤ 1 - u = Var(f) ≤ I(f)
  have hH0_le : (fourierCoeff f ∅) ^ 2 * Real.log (1 / (fourierCoeff f ∅) ^ 2) ≤ totalInfluenceF f := by
    set u := (fourierCoeff f ∅) ^ 2
    have hu_nn : 0 ≤ u := sq_nonneg _
    have hu_le1 : u ≤ 1 := by
      rw [← hpars]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ ∅)
    have hvar_le_I : 1 - u ≤ totalInfluenceF f := by
      rw [← hpars]
      have hsub : (∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2) - u =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2 := by
        rw [Finset.sum_erase_eq_sub (mem_univ ∅)]
      rw [hsub]
      unfold totalInfluenceF
      calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2
          ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hne : S ≠ ∅ := (mem_erase.mp hS).1
            have hge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
            nlinarith [sq_nonneg (fourierCoeff f S)]
        _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rcases eq_or_lt_of_le hu_nn with h0 | hu_pos
    · rw [← h0, zero_mul]; exact hI_pos.le
    · have hlog : Real.log (1 / u) ≤ 1 / u - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hu_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
      rw [mul_sub, mul_one_div_cancel hu_pos.ne', mul_one] at hmul
      exact hmul.trans hvar_le_I
  -- Step 1 (Inner Jensen per level s ∈ [1, D] via level_jensen_entropy):
  set W : ℕ → ℝ := fun s => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (fourierCoeff f S) ^ 2
  set Z : ℕ → ℝ := fun s => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
    |fourierCoeff f S| ^ (2 - 1 / (s : ℝ))
  have hW_nn : ∀ s, 0 ≤ W s := fun s => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ_nn : ∀ s, 0 ≤ Z s := fun s => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hinner : ∀ s ∈ Finset.Icc 1 D, 0 < W s →
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) ≤
      2 * (s : ℝ) * W s * Real.log (Z s / W s) := fun s hs hWs =>
    level_jensen_entropy f (mem_Icc.mp hs).1 hWs
  -- Step 2 (Outer Jensen over s ∈ Icc 1 D with W s > 0):
  set act := (Finset.Icc 1 D).filter (fun s => 0 < W s)
  have hI_eq_sum : ∑ s ∈ act, (s : ℝ) * W s = totalInfluenceF f := by
    have hI_Icc : ∑ s ∈ Finset.Icc 1 D, (s : ℝ) * W s = totalInfluenceF f := by
      unfold totalInfluenceF
      have hcover : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ D) =
          (Finset.Icc 1 D).biUnion (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
        ext S; simp [mem_filter, mem_biUnion, mem_Icc, mem_powersetCard]
      have hpw_disj : Set.PairwiseDisjoint (Finset.Icc 1 D : Set ℕ)
          (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
        intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro S h1 h2; exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
      have hrew : ∑ s ∈ Finset.Icc 1 D, (s : ℝ) * W s =
          ∑ S ∈ (Finset.Icc 1 D).biUnion (fun s => (Finset.univ : Finset (Fin n)).powersetCard s),
            (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
        rw [Finset.sum_biUnion hpw_disj]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [W]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
      rw [hrew, ← hcover]
      refine Finset.sum_subset (filter_subset _ _) fun S _ hnot => ?_
      simp only [mem_filter, mem_univ, true_and] at hnot
      by_cases h0 : S.card = 0
      · rw [h0]; simp
      · have hgt : D < S.card := by omega
        rw [hdeg S hgt]; simp
    rw [← hI_Icc]
    refine Finset.sum_subset (filter_subset _ _) fun s hs hnot => ?_
    have h0 : W s = 0 := le_antisymm (not_lt.mp fun h => hnot (mem_filter.mpr ⟨hs, h⟩)) (hW_nn s)
    rw [h0, mul_zero]
  have hHplus_le :
      ∑ s ∈ Finset.Icc 1 D, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) ≤
      2 * totalInfluenceF f *
        Real.log ((∑ s ∈ Finset.Icc 1 D, (s : ℝ) * Z s) / totalInfluenceF f) := by
    have hrestrict :
        ∑ s ∈ Finset.Icc 1 D, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) =
        ∑ s ∈ act, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) := by
      symm; refine Finset.sum_subset (filter_subset _ _) fun s hs hnot => ?_
      have h0 : W s = 0 := le_antisymm (not_lt.mp fun h => hnot (mem_filter.mpr ⟨hs, h⟩)) (hW_nn s)
      refine Finset.sum_eq_zero fun S hS => ?_
      have hsq0 : (fourierCoeff f S) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 S hS
      rw [hsq0, zero_mul]
    rw [hrestrict]
    have hstep1 :
        ∑ s ∈ act, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          (fourierCoeff f S) ^ 2 * Real.log (1 / (fourierCoeff f S) ^ 2) ≤
        2 * totalInfluenceF f *
          ∑ s ∈ act, (((s : ℝ) * W s) / totalInfluenceF f) * Real.log (Z s / W s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have h1 := hinner s (mem_filter.mp hs).1 (mem_filter.mp hs).2
      have hrew : 2 * totalInfluenceF f * (((s : ℝ) * W s / totalInfluenceF f) * Real.log (Z s / W s)) =
          2 * (s : ℝ) * W s * Real.log (Z s / W s) := by
        field_simp [hI_pos.ne']
      linarith [h1, hrew]
    have hZ_pos_act : ∀ s ∈ act, 0 < Z s := by
      intro s hs
      have hWs := (mem_filter.mp hs).2
      have hex : ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, fourierCoeff f S ≠ 0 := by
        by_contra hall; push Not at hall
        have : W s = 0 := Finset.sum_eq_zero fun S hS => by rw [hall S hS]; ring
        linarith
      rcases hex with ⟨S₀, hS₀, hne⟩
      calc 0 < |fourierCoeff f S₀| ^ (2 - 1 / (s : ℝ)) := Real.rpow_pos_of_pos (abs_pos.mpr hne) _
        _ ≤ Z s := Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hS₀
    have hj2 := finset_jensen_log act (fun s => ((s : ℝ) * W s) / totalInfluenceF f) (fun s => Z s / W s)
      (fun s hs => div_pos (mul_pos (by exact_mod_cast (by have := (mem_Icc.mp (mem_filter.mp hs).1).1; omega : 0 < s))
        (mem_filter.mp hs).2) hI_pos)
      (by rw [← Finset.sum_div, hI_eq_sum, div_self hI_pos.ne'])
      (fun s hs => div_pos (hZ_pos_act s hs) (mem_filter.mp hs).2)
    have hsum_act_le :
        ∑ s ∈ act, (((s : ℝ) * W s) / totalInfluenceF f) * (Z s / W s) ≤
          (∑ s ∈ Finset.Icc 1 D, (s : ℝ) * Z s) / totalInfluenceF f := by
      have hrew : ∀ s ∈ act, (((s : ℝ) * W s) / totalInfluenceF f) * (Z s / W s) =
          ((s : ℝ) * Z s) / totalInfluenceF f := fun s hs => by
        have hWne : W s ≠ 0 := (mem_filter.mp hs).2.ne'
        field_simp [hWne, hI_pos.ne']
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (hZ_nn s)) hI_pos.le
    have hsum_act_pos : 0 < ∑ s ∈ act, (((s : ℝ) * W s) / totalInfluenceF f) * (Z s / W s) := by
      have hne : act.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he, Finset.sum_empty] at hI_eq_sum; linarith
      exact Finset.sum_pos (fun s hs => mul_pos
        (div_pos (mul_pos (by exact_mod_cast (by have := (mem_Icc.mp (mem_filter.mp hs).1).1; omega : 0 < s))
          (mem_filter.mp hs).2) hI_pos)
        (div_pos (hZ_pos_act s hs) (mem_filter.mp hs).2)) hne
    calc _ ≤ 2 * totalInfluenceF f *
            ∑ s ∈ act, (((s : ℝ) * W s) / totalInfluenceF f) * Real.log (Z s / W s) := hstep1
      _ ≤ 2 * totalInfluenceF f *
            Real.log (∑ s ∈ act, (((s : ℝ) * W s) / totalInfluenceF f) * (Z s / W s)) :=
          mul_le_mul_of_nonneg_left hj2 (by positivity)
      _ ≤ 2 * totalInfluenceF f *
            Real.log ((∑ s ∈ Finset.Icc 1 D, (s : ℝ) * Z s) / totalInfluenceF f) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hsum_act_pos hsum_act_le) (by positivity)
  -- Substitute Theorem A into hHplus_le
  have hThmA := boolean_level_spectral_bound hhyp hbh hD1 hC hBD_le f hbool hdeg
  have hdiv_A : (∑ s ∈ Finset.Icc 1 D, (s : ℝ) * Z s) / totalInfluenceF f ≤
      1000 * C_BH ^ 2 * (D : ℝ) ^ (27 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ) :=
    (div_le_iff₀ hI_pos).mpr hThmA
  have hsum_Z_pos : 0 < (∑ s ∈ Finset.Icc 1 D, (s : ℝ) * Z s) / totalInfluenceF f := by
    have hne : act.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [he, Finset.sum_empty] at hI_eq_sum; linarith
    rcases hne with ⟨s₀, hs₀⟩
    have hWs := (mem_filter.mp hs₀).2
    have hex : ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s₀, fourierCoeff f S ≠ 0 := by
      by_contra hall; push Not at hall
      have : W s₀ = 0 := Finset.sum_eq_zero fun S hS => by rw [hall S hS]; ring
      linarith
    rcases hex with ⟨S₀, hS₀, hne0⟩
    have hZs0 : 0 < Z s₀ :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hne0) _)
        (Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hS₀)
    have hterm : 0 < (s₀ : ℝ) * Z s₀ :=
      mul_pos (by exact_mod_cast (by have := (mem_Icc.mp (mem_filter.mp hs₀).1).1; omega : 0 < s₀)) hZs0
    exact div_pos (lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun s _ => mul_nonneg (Nat.cast_nonneg s) (hZ_nn s)) (mem_filter.mp hs₀).1)) hI_pos
  have hlog_A :
      Real.log ((∑ s ∈ Finset.Icc 1 D, (s : ℝ) * Z s) / totalInfluenceF f) ≤
        Real.log 1000 + 2 * Real.log C_BH + (27 / 2 : ℝ) * Real.log (D : ℝ) +
          6 * Real.log (1 + Real.log (D : ℝ)) := by
    calc Real.log ((∑ s ∈ Finset.Icc 1 D, (s : ℝ) * Z s) / totalInfluenceF f)
        ≤ Real.log (1000 * C_BH ^ 2 * (D : ℝ) ^ (27 / 2 : ℝ) * (1 + Real.log (D : ℝ)) ^ (6 : ℕ)) :=
          Real.log_le_log hsum_Z_pos hdiv_A
      _ = Real.log 1000 + Real.log (C_BH ^ 2) + Real.log ((D : ℝ) ^ (27 / 2 : ℝ)) +
            Real.log ((1 + Real.log (D : ℝ)) ^ (6 : ℕ)) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity)]
      _ = Real.log 1000 + 2 * Real.log C_BH + (27 / 2 : ℝ) * Real.log (D : ℝ) +
            6 * Real.log (1 + Real.log (D : ℝ)) := by
          rw [Real.log_pow, Real.log_rpow hD_pos, Real.log_pow]
          push_cast; ring
  have hlog1000 : Real.log 1000 ≤ 7 := by
    -- 1000 < e^7 since (2.71)^7 > 1070 > 1000
    have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h1000 : (1000 : ℝ) < Real.exp 7 := by
      have h7 : (271 / 100 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h7
      norm_num at h7 ⊢
      linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1000.le
  rw [hH_split]
  have hlog_bd :
      Real.log ((∑ s ∈ Finset.Icc 1 D, (s : ℝ) * Z s) / totalInfluenceF f) ≤
        7 + 2 * Real.log C_BH + (27 / 2 : ℝ) * Real.log (D : ℝ) +
          6 * Real.log (1 + Real.log (D : ℝ)) := by
    linarith [hlog_A, hlog1000]
  have hmul_log := mul_le_mul_of_nonneg_left hlog_bd (by positivity : 0 ≤ 2 * totalInfluenceF f)
  linarith [hH0_le, hHplus_le, hmul_log]

#print axioms blei_three_block
#print axioms polyD_nonhomog_BH
#print axioms polyD_nonhomog_BH_explicit
#print axioms boolean_level_spectral_bound
#print axioms boolean_degree_log_FEI

end Standalone.PolyDBohnenblustHille
