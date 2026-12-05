module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongda Hu, Arthur Charpentier, Mario
   Ghossoub, Alexander Schied, "Multiarmed Bandits Problem Under the Mean-Variance Setting",
   arXiv:2212.09192, https://arxiv.org/abs/2212.09192. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09192.Setup
public import Mathlib.Data.Matrix.Basic

import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Probability.Concentration.SubGamma

/-!
# Multi-Armed Bandits Under the Mean-Variance Setting: Exploration Function and Concentration

This module formalizes the exploration function `phi`, its exact piecewise inverse `phiInv`, its
concave majorant `phiConcaveBound`, the non-asymptotic and uniform concentration inequalities for
sample mean, sample variance, and sample mean-variance of i.i.d. sub-Gaussian arms, and the closure
of sub-Gaussian bandit models under convex combinations of multiple arms.

## Main declarations

- Exploration function and inverse: `phi`, `phi_def`, `phi_eq_of_lt_half`, `phi_eq_of_half_le`,
  `strictMonoOn_phi`, `phi_mono_left`, `phi_mono_theta`, `phiInv`, `phiInv_def`, `phi_phiInv`,
  `phiInv_phi`, `strictMonoOn_phiInv`, `phiInv_mono`, `phiInv_antitone_theta`,
  `phiConcaveBound`, `phi_le_phiConcaveBound`, `sum_mul_phiConcaveBound_div_le`.
- Concentration inequalities: `lem7_sampleMean_concentration`, `lem7_sampleMean_concentration_lt`,
  `lem8_sampleVar_concentration`, `lem8_sampleVar_concentration_lt`,
  `lem11_sampleMeanVar_concentration`, `lem11_sampleMeanVar_concentration_lt`,
  `lem11_2_uniform_sampleMeanVar_concentration`, `goodEvent`, `measureReal_compl_goodEvent_le`,
  `goodEvent_measure_ge`.
- Multiple-arm convex combinations: `prop_convexComb_subGaussian`,
  `convexCombFin_isSubGaussianWith`, `transformedBanditRewards`,
  `isIIDBanditRewards_transformedBanditRewards`, `isSubGaussianWith_transformedBanditRewards`,
  `examplePairMatrix`, `isSubGaussianWith_examplePairMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09192

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

section ExplorationFunction

/-- Exploration function `φ(x)` controlling the mean-variance lower confidence bound. -/
noncomputable def phi (ρ θ x : ℝ) : ℝ :=
  32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x / 2)) x + (1 - ρ) * θ ^ 2 * x +
    ρ * θ * Real.sqrt x

/-- Unfolding lemma for `phi`. -/
theorem phi_def (ρ θ x : ℝ) :
    phi ρ θ x =
      32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x / 2)) x + (1 - ρ) * θ ^ 2 * x +
        ρ * θ * Real.sqrt x := rfl

/-- At `x = 0`, `phi` vanishes. -/
@[simp] theorem phi_zero (ρ θ : ℝ) : phi ρ θ 0 = 0 := by simp [phi]

/-- At risk-neutral tolerance `ρ = 1`, `phi` reduces to `θ * √x`. -/
@[simp] theorem phi_one (θ x : ℝ) : phi 1 θ x = θ * Real.sqrt x := by simp [phi]

/-- At variance-minimization tolerance `ρ = 0`, `phi` reduces to the variance exploration term. -/
@[simp] theorem phi_zero_rho (θ x : ℝ) :
    phi 0 θ x = 32 * θ ^ 2 * max (Real.sqrt (x / 2)) x + θ ^ 2 * x := by simp [phi]

/-- Nonnegativity of `phi ρ θ x` for `ρ ∈ [0, 1]`, `0 ≤ θ`, and `0 ≤ x`. -/
theorem phi_nonneg {ρ θ x : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    0 ≤ phi ρ θ x := by
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have h2 : 0 ≤ max (Real.sqrt (x / 2)) x := le_max_of_le_right hx
  rw [phi_def]
  positivity [hρ.1]

/-- Strict positivity of `phi ρ θ x` for `ρ ∈ [0, 1]`, `0 < θ`, and `0 < x`. -/
theorem phi_pos {ρ θ x : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ) (hx : 0 < x) :
    0 < phi ρ θ x := by
  rcases hρ.2.eq_or_lt with rfl | hρ_lt
  · rw [phi_one]; exact mul_pos hθ (Real.sqrt_pos.mpr hx)
  · have h1 : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    have h2 : 0 ≤ max (Real.sqrt (x / 2)) x := le_max_of_le_right hx.le
    rw [phi_def]
    have ht1 : 0 ≤ 32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x / 2)) x := by positivity
    have ht2 : 0 < (1 - ρ) * θ ^ 2 * x := by positivity
    have ht3 : 0 ≤ ρ * θ * Real.sqrt x := by have := hρ.1; positivity
    linarith

/-- Piecewise formula for `phi` on `[0, 1 / 2]`. -/
theorem phi_eq_of_le_half {ρ θ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    phi ρ θ x =
      32 * (1 - ρ) * θ ^ 2 * Real.sqrt (x / 2) + ρ * θ * Real.sqrt x +
        (1 - ρ) * θ ^ 2 * x := by
  have hle : x ≤ Real.sqrt (x / 2) := (Real.le_sqrt hx0 (by linarith)).mpr (by nlinarith)
  rw [phi_def, max_eq_left hle]; ring

/-- Piecewise formula for `phi` on `[0, 1 / 2)`. -/
theorem phi_eq_of_lt_half {ρ θ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    phi ρ θ x =
      32 * (1 - ρ) * θ ^ 2 * Real.sqrt (x / 2) + ρ * θ * Real.sqrt x +
        (1 - ρ) * θ ^ 2 * x :=
  phi_eq_of_le_half hx0 hx1.le

/-- Piecewise formula for `phi` on `[1 / 2, ∞)` (including the `(1 - ρ) * θ ^ 2 * x` term). -/
theorem phi_eq_of_half_le {ρ θ x : ℝ} (hx : 1 / 2 ≤ x) :
    phi ρ θ x = 33 * (1 - ρ) * θ ^ 2 * x + ρ * θ * Real.sqrt x := by
  have hle : Real.sqrt (x / 2) ≤ x := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [phi_def, max_eq_right hle]; ring

/-- Strict monotonicity of `phi ρ θ` on `[0, ∞)` when `ρ ∈ [0, 1]` and `0 < θ`. -/
theorem strictMonoOn_phi {ρ θ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ) :
    StrictMonoOn (phi ρ θ) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx1 : (0 : ℝ) ≤ x₁ := hx₁
  have hx2 : (0 : ℝ) ≤ x₂ := hx₂
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hmax : max (Real.sqrt (x₁ / 2)) x₁ ≤ max (Real.sqrt (x₂ / 2)) x₂ :=
    max_le_max (Real.sqrt_le_sqrt (by linarith)) hlt.le
  have hsq : Real.sqrt x₁ < Real.sqrt x₂ := Real.sqrt_lt_sqrt hx1 hlt
  have ht1 : 32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x₁ / 2)) x₁ ≤
      32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x₂ / 2)) x₂ :=
    mul_le_mul_of_nonneg_left hmax (by positivity)
  rw [phi_def, phi_def]
  rcases hρ.2.eq_or_lt with rfl | hρ_lt
  · simp only [sub_self, mul_zero, zero_mul, zero_add]
    exact mul_lt_mul_of_pos_left hsq (by linarith)
  · have ht2 : (1 - ρ) * θ ^ 2 * x₁ < (1 - ρ) * θ ^ 2 * x₂ :=
      mul_lt_mul_of_pos_left hlt (mul_pos (sub_pos.mpr hρ_lt) (sq_pos_of_pos hθ))
    have ht3 : ρ * θ * Real.sqrt x₁ ≤ ρ * θ * Real.sqrt x₂ :=
      mul_le_mul_of_nonneg_left hsq.le (mul_nonneg hρ.1 hθ.le)
    linarith

/-- Monotonicity of `phi ρ θ` in `x` for `ρ ∈ [0, 1]` and `0 ≤ θ`. -/
theorem phi_mono_left {ρ θ x₁ x₂ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 ≤ θ)
    (hx : x₁ ≤ x₂) : phi ρ θ x₁ ≤ phi ρ θ x₂ := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hmax : max (Real.sqrt (x₁ / 2)) x₁ ≤ max (Real.sqrt (x₂ / 2)) x₂ :=
    max_le_max (Real.sqrt_le_sqrt (by linarith)) hx
  have hsq : Real.sqrt x₁ ≤ Real.sqrt x₂ := Real.sqrt_le_sqrt hx
  rw [phi_def, phi_def]
  have ht1 : 32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x₁ / 2)) x₁ ≤
      32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x₂ / 2)) x₂ :=
    mul_le_mul_of_nonneg_left hmax (by positivity)
  have ht2 : (1 - ρ) * θ ^ 2 * x₁ ≤ (1 - ρ) * θ ^ 2 * x₂ :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  have ht3 : ρ * θ * Real.sqrt x₁ ≤ ρ * θ * Real.sqrt x₂ :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hρ.1 hθ)
  linarith

/-- `MonotoneOn` packaging of `phi_mono_left` on `[0, ∞)`. -/
theorem monotoneOn_phi {ρ θ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 ≤ θ) :
    MonotoneOn (phi ρ θ) (Set.Ici 0) :=
  fun _ _hx₁ _ _hx₂ hx ↦ phi_mono_left hρ hθ hx

/-- Monotonicity of `phi` in the sub-Gaussian parameter `θ ≥ 0`. -/
theorem phi_mono_theta {ρ θ₁ θ₂ x : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂)
    (hx : 0 ≤ x) : phi ρ θ₁ x ≤ phi ρ θ₂ x := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hsq : θ₁ ^ 2 ≤ θ₂ ^ 2 := by nlinarith
  have hmax : 0 ≤ max (Real.sqrt (x / 2)) x := le_max_of_le_right hx
  rw [phi_def, phi_def]
  gcongr
  exact hρ.1

/-- Inverse `φ⁻¹(y)` of the exploration function `phi ρ θ` on `[0, ∞)`, handling both the `ρ = 1`
case and the exact piecewise threshold `(33 / 2) * (1 - ρ) * θ ^ 2 + (√2 / 2) * ρ * θ`. -/
noncomputable def phiInv (ρ θ y : ℝ) : ℝ :=
  if ρ = 1 then (y / θ) ^ 2
  else if y < (33 / 2) * (1 - ρ) * θ ^ 2 + (Real.sqrt 2 / 2) * ρ * θ then
    let A := (1 - ρ) * θ ^ 2
    let B₁ := 16 * Real.sqrt 2 * A + ρ * θ
    ((-B₁ + Real.sqrt (B₁ ^ 2 + 4 * A * y)) / (2 * A)) ^ 2
  else
    let A := (1 - ρ) * θ ^ 2
    let B := ρ * θ
    ((-B + Real.sqrt (B ^ 2 + 132 * A * y)) / (66 * A)) ^ 2

/-- Unfolding lemma for `phiInv`. -/
theorem phiInv_def (ρ θ y : ℝ) :
    phiInv ρ θ y =
      if ρ = 1 then (y / θ) ^ 2
      else if y < (33 / 2) * (1 - ρ) * θ ^ 2 + (Real.sqrt 2 / 2) * ρ * θ then
        let A := (1 - ρ) * θ ^ 2
        let B₁ := 16 * Real.sqrt 2 * A + ρ * θ
        ((-B₁ + Real.sqrt (B₁ ^ 2 + 4 * A * y)) / (2 * A)) ^ 2
      else
        let A := (1 - ρ) * θ ^ 2
        let B := ρ * θ
        ((-B + Real.sqrt (B ^ 2 + 132 * A * y)) / (66 * A)) ^ 2 := rfl

/-- At `ρ = 1`, `phiInv` simplifies to `(y / θ) ^ 2`. -/
@[simp] theorem phiInv_one (θ y : ℝ) : phiInv 1 θ y = (y / θ) ^ 2 := by simp [phiInv]

/-- Nonnegativity of `phiInv` everywhere. -/
theorem phiInv_nonneg (ρ θ y : ℝ) : 0 ≤ phiInv ρ θ y := by
  rw [phiInv_def]; split_ifs <;> exact sq_nonneg _

/-- At `y = 0`, `phiInv ρ θ 0 = 0` for `ρ ∈ [0, 1]` and `0 < θ`. -/
@[simp] theorem phiInv_zero {ρ θ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ) :
    phiInv ρ θ 0 = 0 := by
  rw [phiInv_def]
  split_ifs with hρ1 hlt
  · simp
  · dsimp only
    have hB1 : 0 ≤ 16 * Real.sqrt 2 * ((1 - ρ) * θ ^ 2) + ρ * θ := by
      have := hρ.1; have := sub_nonneg.mpr hρ.2; positivity
    rw [mul_zero, add_zero, Real.sqrt_sq hB1, neg_add_cancel, zero_div, sq, zero_mul]
  · exfalso
    have hlt_rho : ρ < 1 := lt_of_le_of_ne hρ.2 hρ1
    have hpos : 0 < (33 / 2) * (1 - ρ) * θ ^ 2 + (Real.sqrt 2 / 2) * ρ * θ := by
      have h1 : 0 < (33 / 2) * (1 - ρ) * θ ^ 2 := by
        have := sub_pos.mpr hlt_rho; positivity
      have h2 : 0 ≤ (Real.sqrt 2 / 2) * ρ * θ := by have := hρ.1; positivity
      linarith
    exact hlt hpos

/-- Strict positivity of `phiInv ρ θ y` for `ρ ∈ [0, 1]`, `0 < θ`, and `0 < y`. -/
theorem phiInv_pos {ρ θ y : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ) (hy : 0 < y) :
    0 < phiInv ρ θ y := by
  rw [phiInv_def]
  split_ifs with hρ1 hlt
  · exact sq_pos_of_pos (div_pos hy hθ)
  · dsimp only
    have hlt_rho : ρ < 1 := lt_of_le_of_ne hρ.2 hρ1
    set A := (1 - ρ) * θ ^ 2
    set B₁ := 16 * Real.sqrt 2 * A + ρ * θ
    have hA : 0 < A := mul_pos (sub_pos.mpr hlt_rho) (sq_pos_of_pos hθ)
    have hB₁ : 0 ≤ B₁ := by have := hρ.1; positivity
    have hsq : B₁ < Real.sqrt (B₁ ^ 2 + 4 * A * y) :=
      (Real.lt_sqrt hB₁).mpr (by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hA) hy])
    exact sq_pos_of_pos (div_pos (by linarith) (by positivity))
  · dsimp only
    have hlt_rho : ρ < 1 := lt_of_le_of_ne hρ.2 hρ1
    set A := (1 - ρ) * θ ^ 2
    set B := ρ * θ
    have hA : 0 < A := mul_pos (sub_pos.mpr hlt_rho) (sq_pos_of_pos hθ)
    have hB : 0 ≤ B := mul_nonneg hρ.1 hθ.le
    have hsq : B < Real.sqrt (B ^ 2 + 132 * A * y) :=
      (Real.lt_sqrt hB).mpr (by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 132) hA) hy])
    exact sq_pos_of_pos (div_pos (by linarith) (by positivity))

/-- Right inversion identity `phi ρ θ (phiInv ρ θ y) = y` for `ρ ∈ [0, 1]`, `0 < θ`, `0 ≤ y`. -/
theorem phi_phiInv {ρ θ y : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ) (hy : 0 ≤ y) :
    phi ρ θ (phiInv ρ θ y) = y := by
  rw [phiInv_def]
  split_ifs with hρ1 hlt
  · subst hρ1
    rw [phi_one, Real.sqrt_sq (div_nonneg hy hθ.le), mul_div_cancel₀ y hθ.ne']
  · dsimp only
    have hlt_rho : ρ < 1 := lt_of_le_of_ne hρ.2 hρ1
    set A := (1 - ρ) * θ ^ 2
    set B₁ := 16 * Real.sqrt 2 * A + ρ * θ
    have hA : 0 < A := mul_pos (sub_pos.mpr hlt_rho) (sq_pos_of_pos hθ)
    have hB₁ : 0 < B₁ := by have := hρ.1; positivity
    set r := Real.sqrt (B₁ ^ 2 + 4 * A * y)
    set t := (-B₁ + r) / (2 * A)
    have hr_sq : r ^ 2 = B₁ ^ 2 + 4 * A * y := Real.sq_sqrt (by positivity)
    have ht_nonneg : 0 ≤ t := by
      have hle : B₁ ≤ r :=
        (Real.le_sqrt hB₁.le (by positivity)).mpr (by linarith [mul_nonneg hA.le hy])
      exact div_nonneg (by linarith) (by positivity)
    have hquad : A * t ^ 2 + B₁ * t = y := by
      have hdiff : A * t ^ 2 + B₁ * t - y = (r ^ 2 - (B₁ ^ 2 + 4 * A * y)) / (4 * A) := by
        dsimp [t]; field_simp; ring
      rw [hr_sq, sub_self, zero_div] at hdiff
      linarith
    have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hy0_eq : A * (Real.sqrt 2 / 2) ^ 2 + B₁ * (Real.sqrt 2 / 2) =
        (33 / 2) * A + (Real.sqrt 2 / 2) * ρ * θ := by
      rw [h2]; dsimp [B₁]
      linear_combination 8 * A * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have ht_half : t ^ 2 < 1 / 2 := by
      by_contra hge
      rw [not_lt] at hge
      have ht_ge : Real.sqrt 2 / 2 ≤ t := le_of_sq_le_sq (by linarith) ht_nonneg
      have hy_ge : (33 / 2) * A + (Real.sqrt 2 / 2) * ρ * θ ≤ y := by
        rw [← hy0_eq, ← hquad]
        nlinarith [mul_le_mul_of_nonneg_left hge hA.le, mul_le_mul_of_nonneg_left ht_ge hB₁.le]
      exact (not_le_of_gt hlt) (by dsimp [A] at hy_ge; linarith)
    rw [phi_eq_of_lt_half (sq_nonneg t) ht_half]
    have hsqrt_t2 : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht_nonneg
    have hsqrt_t2_div : Real.sqrt (t ^ 2 / 2) = t * (Real.sqrt 2 / 2) := by
      have heq : t ^ 2 / 2 = (t * (Real.sqrt 2 / 2)) ^ 2 := by
        rw [mul_pow, h2]; ring
      rw [heq, Real.sqrt_sq (by positivity)]
    rw [hsqrt_t2, hsqrt_t2_div]
    calc 32 * (1 - ρ) * θ ^ 2 * (t * (Real.sqrt 2 / 2)) + ρ * θ * t + (1 - ρ) * θ ^ 2 * t ^ 2
        = A * t ^ 2 + B₁ * t := by dsimp [A, B₁]; ring
      _ = y := hquad
  · dsimp only
    have hlt_rho : ρ < 1 := lt_of_le_of_ne hρ.2 hρ1
    set A := (1 - ρ) * θ ^ 2
    set B := ρ * θ
    have hA : 0 < A := mul_pos (sub_pos.mpr hlt_rho) (sq_pos_of_pos hθ)
    have hB : 0 ≤ B := mul_nonneg hρ.1 hθ.le
    set r := Real.sqrt (B ^ 2 + 132 * A * y)
    set t := (-B + r) / (66 * A)
    have hr_sq : r ^ 2 = B ^ 2 + 132 * A * y := Real.sq_sqrt (by positivity)
    have ht_nonneg : 0 ≤ t := by
      have hle : B ≤ r := (Real.le_sqrt hB (by positivity)).mpr (by linarith [mul_nonneg hA.le hy])
      exact div_nonneg (by linarith) (by positivity)
    have hquad : 33 * A * t ^ 2 + B * t = y := by
      have hdiff : 33 * A * t ^ 2 + B * t - y = (r ^ 2 - (B ^ 2 + 132 * A * y)) / (132 * A) := by
        dsimp [t]; field_simp; ring
      rw [hr_sq, sub_self, zero_div] at hdiff
      linarith
    have ht_half : 1 / 2 ≤ t ^ 2 := by
      by_contra hlt_sq
      rw [not_le] at hlt_sq
      have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have ht_lt : t < Real.sqrt 2 / 2 := by
        by_contra hge
        rw [not_lt] at hge
        have hsq_le : 1 / 2 ≤ t ^ 2 := by
          rw [← h2]; nlinarith [show (0 : ℝ) ≤ Real.sqrt 2 / 2 by positivity]
        exact (not_le_of_gt hlt_sq) hsq_le
      have hy_lt : y < (33 / 2) * A + (Real.sqrt 2 / 2) * B := by
        rw [← hquad]
        nlinarith [mul_lt_mul_of_pos_left hlt_sq (by positivity : (0 : ℝ) < 33 * A),
          mul_le_mul_of_nonneg_left ht_lt.le hB]
      exact hlt (by dsimp [A, B] at hy_lt; linarith)
    rw [phi_eq_of_half_le ht_half, Real.sqrt_sq ht_nonneg]
    calc 33 * (1 - ρ) * θ ^ 2 * t ^ 2 + ρ * θ * t = 33 * A * t ^ 2 + B * t := by dsimp [A, B]; ring
      _ = y := hquad

/-- Left inversion identity `phiInv ρ θ (phi ρ θ x) = x` for `ρ ∈ [0, 1]`, `0 < θ`, `0 ≤ x`. -/
theorem phiInv_phi {ρ θ x : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ) (hx : 0 ≤ x) :
    phiInv ρ θ (phi ρ θ x) = x := by
  have hy : 0 ≤ phi ρ θ x := phi_nonneg hρ hθ.le hx
  exact (strictMonoOn_phi hρ hθ).injOn (phiInv_nonneg ρ θ (phi ρ θ x)) hx
    (phi_phiInv hρ hθ hy)

/-- Strict monotonicity of `phiInv ρ θ` on `[0, ∞)` when `ρ ∈ [0, 1]` and `0 < θ`. -/
theorem strictMonoOn_phiInv {ρ θ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ) :
    StrictMonoOn (phiInv ρ θ) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  rw [not_lt] at hge
  have hle := (monotoneOn_phi hρ hθ.le) (phiInv_nonneg ρ θ y₂) (phiInv_nonneg ρ θ y₁) hge
  rw [phi_phiInv hρ hθ hy₂, phi_phiInv hρ hθ hy₁] at hle
  exact (not_le_of_gt hlt) hle

/-- `MonotoneOn` packaging of `phiInv` on `[0, ∞)`. -/
theorem monotoneOn_phiInv {ρ θ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ) :
    MonotoneOn (phiInv ρ θ) (Set.Ici 0) :=
  (strictMonoOn_phiInv hρ hθ).monotoneOn

/-- Monotonicity of `phiInv ρ θ` on `[0, ∞)`. -/
theorem phiInv_mono {ρ θ y₁ y₂ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ) (hy₁ : 0 ≤ y₁)
    (hy : y₁ ≤ y₂) : phiInv ρ θ y₁ ≤ phiInv ρ θ y₂ :=
  (strictMonoOn_phiInv hρ hθ).monotoneOn hy₁ (hy₁.trans hy) hy

/-- Antitonicity of `phiInv` in `θ`: a smaller sub-Gaussian bound `θ₁ ≤ θ₂` yields a larger
inverse value `phiInv ρ θ₂ y ≤ phiInv ρ θ₁ y`. -/
theorem phiInv_antitone_theta {ρ θ₁ θ₂ y : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ₁ : 0 < θ₁)
    (hθ : θ₁ ≤ θ₂) (hy : 0 ≤ y) : phiInv ρ θ₂ y ≤ phiInv ρ θ₁ y := by
  by_contra hlt
  rw [not_le] at hlt
  have hθ₂ : 0 < θ₂ := hθ₁.trans_le hθ
  have h1 := phi_mono_theta hρ hθ₁.le hθ (phiInv_nonneg ρ θ₁ y)
  have h2 := (strictMonoOn_phi hρ hθ₂) (phiInv_nonneg ρ θ₁ y) (phiInv_nonneg ρ θ₂ y) hlt
  rw [phi_phiInv hρ hθ₁ hy] at h1
  rw [phi_phiInv hρ hθ₂ hy] at h2
  linarith

/-- Concave majorant of `phi` obtained by replacing `max (√(x/2)) x` with `√(x/2) + x`. -/
noncomputable def phiConcaveBound (ρ θ x : ℝ) : ℝ :=
  32 * (1 - ρ) * θ ^ 2 * (Real.sqrt (x / 2) + x) + (1 - ρ) * θ ^ 2 * x + ρ * θ * Real.sqrt x

/-- Unfolding lemma for `phiConcaveBound`. -/
theorem phiConcaveBound_def (ρ θ x : ℝ) :
    phiConcaveBound ρ θ x =
      32 * (1 - ρ) * θ ^ 2 * (Real.sqrt (x / 2) + x) + (1 - ρ) * θ ^ 2 * x +
        ρ * θ * Real.sqrt x := rfl

/-- Nonnegativity of `phiConcaveBound` for `ρ ∈ [0, 1]`, `0 ≤ θ`, and `0 ≤ x`. -/
theorem phiConcaveBound_nonneg {ρ θ x : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    0 ≤ phiConcaveBound ρ θ x := by
  have := hρ.1; have := sub_nonneg.mpr hρ.2; rw [phiConcaveBound_def]; positivity

/-- `phi` is pointwise bounded above by `phiConcaveBound` for `ρ ≤ 1` and `0 ≤ x`. -/
theorem phi_le_phiConcaveBound {ρ θ x : ℝ} (hρ : ρ ≤ 1) (hx : 0 ≤ x) :
    phi ρ θ x ≤ phiConcaveBound ρ θ x := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  have hmax : max (Real.sqrt (x / 2)) x ≤ Real.sqrt (x / 2) + x :=
    max_le (le_add_of_nonneg_right hx) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  rw [phi_def, phiConcaveBound_def]
  have hmul : 32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x / 2)) x ≤
      32 * (1 - ρ) * θ ^ 2 * (Real.sqrt (x / 2) + x) :=
    mul_le_mul_of_nonneg_left hmax (by positivity)
  linarith

/-- Weighted Jensen bound for `phiConcaveBound` applied to inverse pull-count ratios `c / w i`
over `i : Fin K` with `∑ i, w i = t` (`0 < t`), handling zero weights cleanly. -/
theorem sum_mul_phiConcaveBound_div_le {K : ℕ} {ρ θ c t : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hθ : 0 ≤ θ) (hc : 0 ≤ c) (ht : 0 < t) {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin K, w i = t) :
    (∑ i : Fin K, w i * phiConcaveBound ρ θ (c / w i)) / t ≤
      phiConcaveBound ρ θ ((K : ℝ) * c / t) := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hcs (a : ℝ) (ha : 0 ≤ a) :
      ∑ i : Fin K, w i * Real.sqrt (a / w i) ≤ t * Real.sqrt ((K : ℝ) * a / t) := by
    have hterm : ∀ i : Fin K, w i * Real.sqrt (a / w i) = Real.sqrt (w i) * Real.sqrt a := by
      intro i
      by_cases hi : w i = 0
      · simp [hi]
      · have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
        have hsqpos : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr hwi
        calc w i * Real.sqrt (a / w i)
            = (Real.sqrt (w i)) ^ 2 * (Real.sqrt a / Real.sqrt (w i)) := by
              rw [Real.sq_sqrt (hw i), Real.sqrt_div ha]
          _ = Real.sqrt (w i) * Real.sqrt a := by field_simp
    simp_rw [hterm, ← Finset.sum_mul]
    have h_cauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (w i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Real.sq_sqrt (hw _), hsum] at h_cauchy
    have hsum_sqrt : ∑ i : Fin K, Real.sqrt (w i) ≤ Real.sqrt ((K : ℝ) * t) :=
      (Real.le_sqrt (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)).mpr h_cauchy
    have hrhs : Real.sqrt ((K : ℝ) * t) * Real.sqrt a = t * Real.sqrt ((K : ℝ) * a / t) := by
      rw [← Real.sqrt_mul (by positivity),
        show t * Real.sqrt ((K : ℝ) * a / t) =
          Real.sqrt (t ^ 2) * Real.sqrt ((K : ℝ) * a / t) by rw [Real.sqrt_sq ht.le],
        ← Real.sqrt_mul (sq_nonneg t)]
      congr 1; field_simp
    calc (∑ i : Fin K, Real.sqrt (w i)) * Real.sqrt a
        ≤ Real.sqrt ((K : ℝ) * t) * Real.sqrt a :=
          mul_le_mul_of_nonneg_right hsum_sqrt (Real.sqrt_nonneg a)
      _ = t * Real.sqrt ((K : ℝ) * a / t) := hrhs
  have hlin : ∑ i : Fin K, w i * (c / w i) ≤ t * ((K : ℝ) * c / t) := by
    have hterm : ∀ i : Fin K, w i * (c / w i) ≤ c := fun i ↦ by
      by_cases hi : w i = 0
      · simp [hi, hc]
      · rw [mul_div_cancel₀ _ hi]
    calc ∑ i : Fin K, w i * (c / w i)
        ≤ ∑ _i : Fin K, c := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (K : ℝ) * c := by simp
      _ = t * ((K : ℝ) * c / t) := by field_simp
  have hexp : ∀ i : Fin K, w i * phiConcaveBound ρ θ (c / w i) =
      32 * (1 - ρ) * θ ^ 2 * (w i * Real.sqrt ((c / 2) / w i)) +
        33 * (1 - ρ) * θ ^ 2 * (w i * (c / w i)) +
        ρ * θ * (w i * Real.sqrt (c / w i)) := fun i ↦ by
    rw [phiConcaveBound_def, show c / w i / 2 = (c / 2) / w i by ring]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (hcs (c / 2) (by positivity))
    (by positivity : 0 ≤ 32 * (1 - ρ) * θ ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 33 * (1 - ρ) * θ ^ 2)
  have h3 := mul_le_mul_of_nonneg_left (hcs c hc) (mul_nonneg hρ.1 hθ)
  have hrhs_eq : 32 * (1 - ρ) * θ ^ 2 * (t * Real.sqrt ((K : ℝ) * (c / 2) / t)) +
      33 * (1 - ρ) * θ ^ 2 * (t * ((K : ℝ) * c / t)) +
      ρ * θ * (t * Real.sqrt ((K : ℝ) * c / t)) = t * phiConcaveBound ρ θ ((K : ℝ) * c / t) := by
    rw [phiConcaveBound_def, show (K : ℝ) * (c / 2) / t = (K : ℝ) * c / t / 2 by ring]; ring
  exact (div_le_iff₀ ht).mpr (by linarith)

end ExplorationFunction

section ConcentrationInequalities

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma aestronglyMeasurable_sum_fn {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) P) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | insert i s his ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : AEStronglyMeasurable (fun ω ↦ f i ω + ∑ j ∈ s, f j ω) P :=
      (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa only [Finset.sum_insert his] using hadd

private lemma aestronglyMeasurable_sampleMean_of_ident {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ : ℝ}
    {n : ℕ} (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) :
    AEStronglyMeasurable (sampleMean Y n) P := by
  have hmeas_Y : ∀ s ∈ Finset.range n, AEStronglyMeasurable (Y s) P := fun s hs ↦
    (h_sg.identDistrib (h_ident s (Finset.mem_range.mp hs)).symm).aestronglyMeasurable
  have hmeas_sum := aestronglyMeasurable_sum_fn (Finset.range n) hmeas_Y
  have heq : sampleMean Y n = fun ω ↦ (∑ s ∈ Finset.range n, Y s ω) * (n : ℝ)⁻¹ := by
    ext ω; rw [sampleMean_def, div_eq_mul_inv]
  rw [heq]
  exact hmeas_sum.mul_const _

private lemma aestronglyMeasurable_sampleVar_of_ident {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ : ℝ}
    {n : ℕ} (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) :
    AEStronglyMeasurable (sampleVar Y n) P := by
  have hmeas_Y : ∀ s ∈ Finset.range n, AEStronglyMeasurable (Y s) P := fun s hs ↦
    (h_sg.identDistrib (h_ident s (Finset.mem_range.mp hs)).symm).aestronglyMeasurable
  have hmeas_mean := aestronglyMeasurable_sampleMean_of_ident h_ident h_sg
  have hmeas_sq : ∀ s ∈ Finset.range n,
      AEStronglyMeasurable (fun ω ↦ (Y s ω - sampleMean Y n ω) ^ 2) P := fun s hs ↦
    ((hmeas_Y s hs).sub hmeas_mean).pow 2
  have hmeas_sum_sq := aestronglyMeasurable_sum_fn (Finset.range n) hmeas_sq
  have heq : sampleVar Y n =
      fun ω ↦ (∑ s ∈ Finset.range n, (Y s ω - sampleMean Y n ω) ^ 2) * (n : ℝ)⁻¹ := by
    ext ω; rw [sampleVar_def, div_eq_mul_inv]
  rw [heq]
  exact hmeas_sum_sq.mul_const _

private lemma probReal_le_of_compl_gt_le {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {b δ : ℝ} (hf : AEStronglyMeasurable f P)
    (hbad : P.real {ω | b < f ω} ≤ δ) :
    1 - δ ≤ P.real {ω | f ω ≤ b} := by
  have hnull : NullMeasurableSet {ω | f ω ≤ b} P :=
    hf.aemeasurable.nullMeasurable measurableSet_Iic
  have hcompl : ({ω | f ω ≤ b} : Set Ω)ᶜ = {ω | b < f ω} := by
    ext ω; simp [not_le]
  have hadd := measureReal_add_measureReal_compl₀ hnull
  rw [probReal_univ, hcompl] at hadd
  linarith

private lemma ae_all_finset {ι : Type*} {P : Measure Ω} {p : ι → Ω → Prop} (s : Finset ι)
    (hp : ∀ i ∈ s, ∀ᵐ ω ∂P, p i ω) : ∀ᵐ ω ∂P, ∀ i ∈ s, p i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | insert i s his ih =>
    have hi := hp i (Finset.mem_insert_self i s)
    have hs := ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)
    filter_upwards [hi, hs] with ω hωi hωs j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact hωi
    · exact hωs j hjs

private lemma ae_zero_sampleMean_sub_of_zero {P : Measure Ω} {Y : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 0 < n) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) 0 P) :
    (fun ω ↦ sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P) =ᵐ[P] fun _ ↦ 0 := by
  have hs : ∀ s ∈ Finset.range n, (fun ω ↦ Y s ω - ∫ ω', Y 0 ω' ∂P) =ᵐ[P] fun _ ↦ 0 := by
    intro s hs
    have hs_sg := h_sg.identDistrib (h_ident s (Finset.mem_range.mp hs)).symm
    have hs_int : ∫ ω', Y s ω' ∂P = ∫ ω', Y 0 ω' ∂P :=
      (h_ident s (Finset.mem_range.mp hs)).integral_eq
    have h0 : (⟨(0 : ℝ) ^ 2, sq_nonneg (0 : ℝ)⟩ : ℝ≥0) = 0 := by
      apply NNReal.coe_injective; change (0 : ℝ) ^ 2 = 0; ring
    have hs_mgf : HasSubgaussianMGF (fun ω ↦ Y s ω - ∫ ω', Y 0 ω' ∂P) 0 P := by
      have hm := hs_sg.hasSubgaussianMGF
      rw [h0] at hm
      rwa [← hs_int]
    exact hs_mgf.ae_eq_zero_of_hasSubgaussianMGF_zero
  have hsum : (fun ω ↦ ∑ s ∈ Finset.range n, (Y s ω - ∫ ω', Y 0 ω' ∂P)) =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [ae_all_finset (Finset.range n) hs] with ω hω
    exact Finset.sum_eq_zero fun s hs ↦ hω s hs
  filter_upwards [hsum] with ω hω
  have hdecomp : sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P =
      (∑ s ∈ Finset.range n, (Y s ω - ∫ ω', Y 0 ω' ∂P)) / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [sampleMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
  rw [hdecomp, hω, zero_div]

private lemma hasSubgaussianMGF_sum_sub_mean {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ : ℝ}
    {n : ℕ} (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) {K : ℝ≥0} (hK : K = ⟨θ ^ 2, sq_nonneg θ⟩) :
    HasSubgaussianMGF (fun ω ↦ ∑ s ∈ Finset.range n, (Y s ω - ∫ ω', Y 0 ω' ∂P)) (n • K) P := by
  have := h_indep.isProbabilityMeasure
  have h_indep_sub : iIndepFun (fun s ω ↦ Y s ω - ∫ ω', Y 0 ω' ∂P) P :=
    h_indep.comp (fun _ x ↦ x - ∫ ω', Y 0 ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const)
  have h_sub : ∀ s ∈ Finset.range n,
      HasSubgaussianMGF (fun ω ↦ Y s ω - ∫ ω', Y 0 ω' ∂P) K P := by
    intro s hs
    have hs_sg := h_sg.identDistrib (h_ident s (Finset.mem_range.mp hs)).symm
    have hs_int : ∫ ω', Y s ω' ∂P = ∫ ω', Y 0 ω' ∂P :=
      (h_ident s (Finset.mem_range.mp hs)).integral_eq
    rw [hK, ← hs_int]
    exact hs_sg.hasSubgaussianMGF
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun h_indep_sub h_sub
  simp only [Finset.sum_const, Finset.card_range] at hsum
  exact hsum

/-- Concentration bound for the empirical sample mean (`≤` bad event, requiring `0 < θ`). -/
theorem lem7_sampleMean_concentration {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ δ : ℝ} {n : ℕ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hθ : 0 < θ) (hn : 0 < n)
    (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | θ * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
        |sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P|} ≤ δ := by
  have := h_indep.isProbabilityMeasure
  set μ := ∫ ω', Y 0 ω' ∂P
  set ε := θ * Real.sqrt (2 * Real.log (2 / δ) / n)
  let K : ℝ≥0 := ⟨θ ^ 2, sq_nonneg θ⟩
  have hsum := hasSubgaussianMGF_sum_sub_mean h_indep h_ident h_sg (K := K) rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
  have hε_nonneg : 0 ≤ (n : ℝ) * ε := by
    have : 0 ≤ ε := mul_nonneg hθ.le (Real.sqrt_nonneg _)
    positivity
  have hdecomp : ∀ ω, sampleMean Y n ω - μ =
      (∑ s ∈ Finset.range n, (Y s ω - μ)) / (n : ℝ) := fun ω ↦ by
    rw [sampleMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hsub : {ω | ε ≤ |sampleMean Y n ω - μ|} ⊆
      {ω | (n : ℝ) * ε ≤ ∑ s ∈ Finset.range n, (Y s ω - μ)} ∪
        {ω | (n : ℝ) * ε ≤ -(∑ s ∈ Finset.range n, (Y s ω - μ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [hdecomp ω, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos, mul_comm _ (n : ℝ)] at hω
    exact le_abs.mp hω
  have hK_coe : ((n • K : ℝ≥0) : ℝ) = (n : ℝ) * θ ^ 2 := by
    rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]; rfl
  have hexp : Real.exp (-((n : ℝ) * ε) ^ 2 / (2 * ((n • K : ℝ≥0) : ℝ))) = δ / 2 := by
    have hsq : ε ^ 2 = θ ^ 2 * (2 * Real.log (2 / δ) / (n : ℝ)) := by
      dsimp [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have harg : -((n : ℝ) * ε) ^ 2 / (2 * ((n • K : ℝ≥0) : ℝ)) = -Real.log (2 / δ) := by
      rw [hK_coe, mul_pow, hsq]; field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos two_pos hδ.1), inv_div]
  calc P.real {ω | ε ≤ |sampleMean Y n ω - μ|}
      ≤ P.real ({ω | (n : ℝ) * ε ≤ ∑ s ∈ Finset.range n, (Y s ω - μ)} ∪
          {ω | (n : ℝ) * ε ≤ -(∑ s ∈ Finset.range n, (Y s ω - μ))}) := measureReal_mono hsub
    _ ≤ P.real {ω | (n : ℝ) * ε ≤ ∑ s ∈ Finset.range n, (Y s ω - μ)} +
          P.real {ω | (n : ℝ) * ε ≤ -(∑ s ∈ Finset.range n, (Y s ω - μ))} :=
        measureReal_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add ((hsum.measure_ge_le hε_nonneg).trans_eq hexp)
        ((hsum.neg.measure_ge_le hε_nonneg).trans_eq hexp)
    _ = δ := add_halves δ

/-- Concentration bound for the empirical sample mean (strict `<` bad event, valid for all `θ ≥ 0`
including `θ = 0`). -/
theorem lem7_sampleMean_concentration_lt {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ δ : ℝ} {n : ℕ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hn : 0 < n) (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | θ * Real.sqrt (2 * Real.log (2 / δ) / n) <
        |sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P|} ≤ δ := by
  have := h_indep.isProbabilityMeasure
  rcases h_sg.nonneg.eq_or_lt with hθ0 | hθ_pos
  · have hae := ae_zero_sampleMean_sub_of_zero hn h_ident (hθ0 ▸ h_sg)
    have hnull : P {ω | θ * Real.sqrt (2 * Real.log (2 / δ) / n) <
        |sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P|} = 0 := by
      rw [← hθ0, zero_mul]
      exact measure_mono_null (fun ω (hω : 0 < |sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P|) ↦
        abs_pos.mp hω) (ae_iff.mp hae)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact hδ.1.le
  · have hsub : {ω | θ * Real.sqrt (2 * Real.log (2 / δ) / n) <
        |sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P|} ⊆
        {ω | θ * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
          |sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P|} := fun _ (hω : _ < _) ↦ hω.le
    exact (measureReal_mono hsub).trans
      (lem7_sampleMean_concentration h_indep h_ident h_sg hθ_pos hn hδ)

/-- Good-event lower probability bound for the empirical sample mean. -/
theorem lem7_sampleMean_concentration_good {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ δ : ℝ} {n : ℕ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hn : 0 < n) (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤
      P.real {ω | |sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P| ≤
        θ * Real.sqrt (2 * Real.log (2 / δ) / n)} := by
  have := h_indep.isProbabilityMeasure
  have hmeas_mean := aestronglyMeasurable_sampleMean_of_ident h_ident h_sg
  have hmeas_abs : AEStronglyMeasurable (fun ω ↦ |sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P|) P :=
    (hmeas_mean.sub aestronglyMeasurable_const).norm
  exact probReal_le_of_compl_gt_le hmeas_abs
    (lem7_sampleMean_concentration_lt h_indep h_ident h_sg hn hδ)

private lemma hasTwoSidedSubGammaMGF_sum_sq_sub {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ : ℝ}
    {n : ℕ} (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hn : 0 < n) {K : ℝ≥0}
    (hK : K = ⟨θ ^ 2, sq_nonneg θ⟩) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ ∑ s ∈ Finset.range n,
        ((Y s ω - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P))
      (n • (256 * K ^ 2)) (4 * K) P := by
  have := h_indep.isProbabilityMeasure
  have h_indep_sq :
      iIndepFun (fun s ω ↦ (Y s ω - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P) P :=
    h_indep.comp (fun _ x ↦ (x - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P)
      (fun _ ↦ ((measurable_id.sub measurable_const).pow_const 2).sub measurable_const)
  have h_sub : ∀ s ∈ Finset.range n,
      HasTwoSidedSubGammaMGF
        (fun ω ↦ (Y s ω - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P)
        (256 * K ^ 2) (4 * K) P := by
    intro s hs
    have hs_lt := Finset.mem_range.mp hs
    have hs_sg := h_sg.identDistrib (h_ident s hs_lt).symm
    have hs_int : ∫ ω', Y s ω' ∂P = ∫ ω', Y 0 ω' ∂P := (h_ident s hs_lt).integral_eq
    have hs_sg' : HasSubgaussianMGF (fun ω ↦ Y s ω - ∫ ω', Y 0 ω' ∂P) K P := by
      rw [hK, ← hs_int]
      exact hs_sg.hasSubgaussianMGF
    have hs_var :
        ∫ ω', (Y s ω' - ∫ ω'', Y 0 ω'' ∂P) ^ 2 ∂P = ProbabilityTheory.variance (Y 0) P := by
      rw [← hs_int, ← ProbabilityTheory.variance_eq_integral hs_sg.aemeasurable,
        (h_ident s hs_lt).variance_eq]
    have h2 := hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF hs_sg'
    rwa [hs_var] at h2
  have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun h_indep_sq h_sub
  simp only [Finset.sum_const, Finset.card_range,
    Finset.sup_const (Finset.nonempty_range_iff.mpr hn.ne')] at hsum
  exact hsum

/-- Concentration bound for the empirical sample variance (`≤` bad event, requiring `0 < θ`). -/
theorem lem8_sampleVar_concentration {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ δ : ℝ} {n : ℕ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hθ : 0 < θ) (hn : 0 < n)
    (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | 32 * θ ^ 2 * max (Real.sqrt (Real.log (2 / δ) / n)) (2 * Real.log (2 / δ) / n) ≤
        |sampleVar Y n ω - ProbabilityTheory.variance (Y 0) P +
          (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P) ^ 2|} ≤ δ := by
  have := h_indep.isProbabilityMeasure
  set μ := ∫ ω', Y 0 ω' ∂P
  set σsq := ProbabilityTheory.variance (Y 0) P
  let K : ℝ≥0 := ⟨θ ^ 2, sq_nonneg θ⟩
  have hsum := hasTwoSidedSubGammaMGF_sum_sq_sub h_indep h_ident h_sg hn (K := K) rfl
  have hK_pos : 0 < K := NNReal.coe_pos.mp (sq_pos_of_pos hθ)
  have hvc : 0 < n • (256 * K ^ 2) ∨ 0 < 4 * K := Or.inr (mul_pos (by positivity) hK_pos)
  set s := Real.log (2 / δ)
  have hs_nonneg : 0 ≤ s := (Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))).le
  have hq : P.real {ω | Real.sqrt (2 * ((n • (256 * K ^ 2) : ℝ≥0) : ℝ) * s) +
        ((4 * K : ℝ≥0) : ℝ) * s ≤ |∑ r ∈ Finset.range n, ((Y r ω - μ) ^ 2 - σsq)|} ≤ δ := by
    exact (hsum.measureReal_abs_ge_quantile_le hvc hs_nonneg).trans_eq (by
      rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ.1), inv_div,
        mul_div_cancel₀ _ two_ne_zero])
  set u := Real.sqrt (s / n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = s / n := Real.sq_sqrt (by positivity)
  have hK_coe : (K : ℝ) = θ ^ 2 := rfl
  have hK1 : ((n • (256 * K ^ 2) : ℝ≥0) : ℝ) = (n : ℝ) * (256 * θ ^ 4) := by
    rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_ofNat, hK_coe]; ring
  have hK2 : ((4 * K : ℝ≥0) : ℝ) = 4 * θ ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_ofNat, hK_coe]
  have hsqrt_eq : Real.sqrt (2 * ((n • (256 * K ^ 2) : ℝ≥0) : ℝ) * s) =
      (n : ℝ) * (16 * Real.sqrt 2 * θ ^ 2 * u) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) * (16 * Real.sqrt 2 * θ ^ 2 * u))]
    congr 1
    rw [hK1, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hu_sq]
    field_simp; ring
  have hconst_eq : ((4 * K : ℝ≥0) : ℝ) * s = (n : ℝ) * (4 * θ ^ 2 * u ^ 2) := by
    rw [hK2, hu_sq]; field_simp
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hbound_u : 16 * Real.sqrt 2 * u + 4 * u ^ 2 ≤ 32 * max u (2 * u ^ 2) := by
    have hmax1 : u ≤ max u (2 * u ^ 2) := le_max_left _ _
    have hmax2 : 2 * u ^ 2 ≤ max u (2 * u ^ 2) := le_max_right _ _
    have h1 : 16 * Real.sqrt 2 * u ≤ 24 * u := by
      have : 16 * Real.sqrt 2 ≤ 24 := by linarith
      exact mul_le_mul_of_nonneg_right this hu_nonneg
    linarith
  have hthresh : Real.sqrt (2 * ((n • (256 * K ^ 2) : ℝ≥0) : ℝ) * s) + ((4 * K : ℝ≥0) : ℝ) * s ≤
      (n : ℝ) * (32 * θ ^ 2 * max u (2 * u ^ 2)) := by
    rw [hsqrt_eq, hconst_eq, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
    calc 16 * Real.sqrt 2 * θ ^ 2 * u + 4 * θ ^ 2 * u ^ 2
        = θ ^ 2 * (16 * Real.sqrt 2 * u + 4 * u ^ 2) := by ring
      _ ≤ θ ^ 2 * (32 * max u (2 * u ^ 2)) := mul_le_mul_of_nonneg_left hbound_u (sq_nonneg θ)
      _ = 32 * θ ^ 2 * max u (2 * u ^ 2) := by ring
  have hdecomp : ∀ ω, sampleVar Y n ω - σsq + (sampleMean Y n ω - μ) ^ 2 =
      (∑ r ∈ Finset.range n, ((Y r ω - μ) ^ 2 - σsq)) / (n : ℝ) := fun ω ↦ by
    have h := sampleVar_sub_add_sq Y hn ω μ (Real.sqrt σsq)
    rwa [Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _)] at h
  have hsub : {ω | 32 * θ ^ 2 * max u (2 * u ^ 2) ≤
      |sampleVar Y n ω - σsq + (sampleMean Y n ω - μ) ^ 2|} ⊆
      {ω | Real.sqrt (2 * ((n • (256 * K ^ 2) : ℝ≥0) : ℝ) * s) + ((4 * K : ℝ≥0) : ℝ) * s ≤
        |∑ r ∈ Finset.range n, ((Y r ω - μ) ^ 2 - σsq)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hdecomp ω, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos, mul_comm _ (n : ℝ)] at hω
    exact hthresh.trans hω
  have hle := (measureReal_mono hsub).trans hq
  rwa [show 2 * u ^ 2 = 2 * s / (n : ℝ) by rw [hu_sq]; ring] at hle

/-- Concentration bound for the empirical sample variance (strict `<` bad event, valid for all
`θ ≥ 0` including `θ = 0`). -/
theorem lem8_sampleVar_concentration_lt {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ δ : ℝ} {n : ℕ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hn : 0 < n) (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | 32 * θ ^ 2 * max (Real.sqrt (Real.log (2 / δ) / n)) (2 * Real.log (2 / δ) / n) <
        |sampleVar Y n ω - ProbabilityTheory.variance (Y 0) P +
          (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P) ^ 2|} ≤ δ := by
  have := h_indep.isProbabilityMeasure
  rcases h_sg.nonneg.eq_or_lt with hθ0 | hθ_pos
  · have hzero_k : (⟨(0 : ℝ) ^ 2, sq_nonneg (0 : ℝ)⟩ : ℝ≥0) = 0 := by
      apply NNReal.coe_injective; change (0 : ℝ) ^ 2 = 0; ring
    have hsum := hasTwoSidedSubGammaMGF_sum_sq_sub h_indep h_ident (hθ0 ▸ h_sg) hn (K := 0)
      hzero_k.symm
    have hsum0 : HasTwoSidedSubGammaMGF
        (fun ω ↦ ∑ s ∈ Finset.range n,
          ((Y s ω - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P)) 0 0 P := by
      simpa using hsum
    obtain ⟨hpos0, hneg0⟩ := hasTwoSidedSubGammaMGF_iff.mp hsum0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdecomp : ∀ ω, sampleVar Y n ω - ProbabilityTheory.variance (Y 0) P +
        (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P) ^ 2 =
        (∑ r ∈ Finset.range n,
          ((Y r ω - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P)) / (n : ℝ) :=
      fun ω ↦ by
        have h := sampleVar_sub_add_sq Y hn ω (∫ ω', Y 0 ω' ∂P)
          (Real.sqrt (ProbabilityTheory.variance (Y 0) P))
        rwa [Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _)] at h
    have hsub : {ω | 32 * θ ^ 2 * max (Real.sqrt (Real.log (2 / δ) / n))
        (2 * Real.log (2 / δ) / n) <
        |sampleVar Y n ω - ProbabilityTheory.variance (Y 0) P +
          (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P) ^ 2|} ⊆
        {ω | 0 < ∑ r ∈ Finset.range n,
          ((Y r ω - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P)} ∪
        {ω | 0 < -(∑ r ∈ Finset.range n,
          ((Y r ω - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rw [← hθ0, zero_pow two_ne_zero, mul_zero, zero_mul, hdecomp ω, abs_div,
        abs_of_pos hn_pos, div_pos_iff_of_pos_right hn_pos] at hω
      exact lt_abs.mp hω
    have hnull : P ({ω | 0 < ∑ r ∈ Finset.range n,
          ((Y r ω - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P)} ∪
        {ω | 0 < -(∑ r ∈ Finset.range n,
          ((Y r ω - ∫ ω', Y 0 ω' ∂P) ^ 2 - ProbabilityTheory.variance (Y 0) P))}) = 0 :=
      measure_union_null hpos0.measure_gt_zero_eq_zero hneg0.measure_gt_zero_eq_zero
    rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
    exact hδ.1.le
  · have hsub : {ω | 32 * θ ^ 2 * max (Real.sqrt (Real.log (2 / δ) / n))
        (2 * Real.log (2 / δ) / n) <
        |sampleVar Y n ω - ProbabilityTheory.variance (Y 0) P +
          (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P) ^ 2|} ⊆
        {ω | 32 * θ ^ 2 * max (Real.sqrt (Real.log (2 / δ) / n))
          (2 * Real.log (2 / δ) / n) ≤
          |sampleVar Y n ω - ProbabilityTheory.variance (Y 0) P +
            (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P) ^ 2|} := fun _ (hω : _ < _) ↦ hω.le
    exact (measureReal_mono hsub).trans
      (lem8_sampleVar_concentration h_indep h_ident h_sg hθ_pos hn hδ)

/-- Good-event lower probability bound for the empirical sample variance. -/
theorem lem8_sampleVar_concentration_good {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ δ : ℝ} {n : ℕ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hn : 0 < n) (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤
      P.real {ω | |sampleVar Y n ω - ProbabilityTheory.variance (Y 0) P +
          (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P) ^ 2| ≤
        32 * θ ^ 2 * max (Real.sqrt (Real.log (2 / δ) / n)) (2 * Real.log (2 / δ) / n)} := by
  have := h_indep.isProbabilityMeasure
  have hmeas_mean := aestronglyMeasurable_sampleMean_of_ident h_ident h_sg
  have hmeas_var := aestronglyMeasurable_sampleVar_of_ident h_ident h_sg
  have hmeas_expr : AEStronglyMeasurable
      (fun ω ↦ |sampleVar Y n ω - ProbabilityTheory.variance (Y 0) P +
        (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P) ^ 2|) P :=
    ((hmeas_var.sub aestronglyMeasurable_const).add
      ((hmeas_mean.sub aestronglyMeasurable_const).pow 2)).norm
  exact probReal_le_of_compl_gt_le hmeas_expr
    (lem8_sampleVar_concentration_lt h_indep h_ident h_sg hn hδ)

omit [MeasurableSpace Ω] in
private lemma abs_sampleMeanVar_sub_le_tri (Y : ℕ → Ω → ℝ) {ρ μ v : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (n : ℕ) (ω : Ω) :
    |sampleMeanVar Y ρ n ω - meanVar ρ μ v| ≤
      (1 - ρ) * |sampleVar Y n ω - v + (sampleMean Y n ω - μ) ^ 2| +
        (1 - ρ) * (sampleMean Y n ω - μ) ^ 2 + ρ * |sampleMean Y n ω - μ| := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hvar_tri : |sampleVar Y n ω - v| ≤
      |sampleVar Y n ω - v + (sampleMean Y n ω - μ) ^ 2| + (sampleMean Y n ω - μ) ^ 2 := by
    have hle := abs_sub (sampleVar Y n ω - v + (sampleMean Y n ω - μ) ^ 2)
      ((sampleMean Y n ω - μ) ^ 2)
    rw [add_sub_cancel_right, abs_of_nonneg (sq_nonneg (sampleMean Y n ω - μ))] at hle
    exact hle
  rw [sampleMeanVar_sub_eq]
  calc |(1 - ρ) * (sampleVar Y n ω - v) - ρ * (sampleMean Y n ω - μ)|
      ≤ |(1 - ρ) * (sampleVar Y n ω - v)| + |ρ * (sampleMean Y n ω - μ)| := abs_sub _ _
    _ = (1 - ρ) * |sampleVar Y n ω - v| + ρ * |sampleMean Y n ω - μ| := by
        rw [abs_mul, abs_of_nonneg h1ρ, abs_mul, abs_of_nonneg hρ.1]
    _ ≤ (1 - ρ) * (|sampleVar Y n ω - v + (sampleMean Y n ω - μ) ^ 2| +
          (sampleMean Y n ω - μ) ^ 2) + ρ * |sampleMean Y n ω - μ| := by
        gcongr
    _ = (1 - ρ) * |sampleVar Y n ω - v + (sampleMean Y n ω - μ) ^ 2| +
          (1 - ρ) * (sampleMean Y n ω - μ) ^ 2 + ρ * |sampleMean Y n ω - μ| := by ring

omit [MeasurableSpace Ω] in
/-- Deterministic triangle-inequality bound connecting sample mean and variance deviations to `phi`.
-/
theorem abs_sampleMeanVar_sub_le_phi {Y : ℕ → Ω → ℝ} {ρ θ μ v x : ℝ} {n : ℕ} {ω : Ω}
    (hρ : ρ ∈ Set.Icc 0 1) (hx : 0 ≤ x)
    (hmean : |sampleMean Y n ω - μ| ≤ θ * Real.sqrt x)
    (hvar : |sampleVar Y n ω - v + (sampleMean Y n ω - μ) ^ 2| ≤
      32 * θ ^ 2 * max (Real.sqrt (x / 2)) x) :
    |sampleMeanVar Y ρ n ω - meanVar ρ μ v| ≤ phi ρ θ x := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hsq : (sampleMean Y n ω - μ) ^ 2 ≤ θ ^ 2 * x := by
    have habs_sq : (sampleMean Y n ω - μ) ^ 2 ≤ (θ * Real.sqrt x) ^ 2 := by
      rw [← sq_abs (sampleMean Y n ω - μ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmean 2
    rwa [mul_pow, Real.sq_sqrt hx] at habs_sq
  refine (abs_sampleMeanVar_sub_le_tri Y hρ n ω).trans ?_
  rw [phi_def]
  have ht1 : (1 - ρ) * |sampleVar Y n ω - v + (sampleMean Y n ω - μ) ^ 2| ≤
      32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x / 2)) x := by
    nlinarith [mul_le_mul_of_nonneg_left hvar h1ρ]
  have ht2 : (1 - ρ) * (sampleMean Y n ω - μ) ^ 2 ≤ (1 - ρ) * θ ^ 2 * x := by
    nlinarith [mul_le_mul_of_nonneg_left hsq h1ρ]
  have ht3 : ρ * |sampleMean Y n ω - μ| ≤ ρ * θ * Real.sqrt x := by
    nlinarith [mul_le_mul_of_nonneg_left hmean hρ.1]
  linarith

omit [MeasurableSpace Ω] in
/-- Strict triangle-inequality bound connecting strict mean and variance bounds to `phi`. -/
theorem abs_sampleMeanVar_sub_lt_phi {Y : ℕ → Ω → ℝ} {ρ θ μ v x : ℝ} {n : ℕ} {ω : Ω}
    (hρ : ρ ∈ Set.Icc 0 1) (hx : 0 ≤ x)
    (hmean : |sampleMean Y n ω - μ| < θ * Real.sqrt x)
    (hvar : |sampleVar Y n ω - v + (sampleMean Y n ω - μ) ^ 2| <
      32 * θ ^ 2 * max (Real.sqrt (x / 2)) x) :
    |sampleMeanVar Y ρ n ω - meanVar ρ μ v| < phi ρ θ x := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hsq : (sampleMean Y n ω - μ) ^ 2 ≤ θ ^ 2 * x := by
    have habs_sq : (sampleMean Y n ω - μ) ^ 2 ≤ (θ * Real.sqrt x) ^ 2 := by
      rw [← sq_abs (sampleMean Y n ω - μ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmean.le 2
    rwa [mul_pow, Real.sq_sqrt hx] at habs_sq
  refine (abs_sampleMeanVar_sub_le_tri Y hρ n ω).trans_lt ?_
  rw [phi_def]
  rcases hρ.2.eq_or_lt with rfl | hρ_lt
  · simp only [sub_self, mul_zero, zero_mul, zero_add, one_mul]
    exact hmean
  · have ht1 : (1 - ρ) * |sampleVar Y n ω - v + (sampleMean Y n ω - μ) ^ 2| <
        32 * (1 - ρ) * θ ^ 2 * max (Real.sqrt (x / 2)) x := by
      have := mul_lt_mul_of_pos_left hvar (sub_pos.mpr hρ_lt)
      linarith
    have ht2 : (1 - ρ) * (sampleMean Y n ω - μ) ^ 2 ≤ (1 - ρ) * θ ^ 2 * x := by
      nlinarith [mul_le_mul_of_nonneg_left hsq h1ρ]
    have ht3 : ρ * |sampleMean Y n ω - μ| ≤ ρ * θ * Real.sqrt x := by
      nlinarith [mul_le_mul_of_nonneg_left hmean.le hρ.1]
    linarith

/-- Concentration bound for the empirical mean-variance (`≤` bad event, requiring `0 < θ`;
repaired `2 * δ` tail bound). -/
theorem lem11_sampleMeanVar_concentration {P : Measure Ω} {Y : ℕ → Ω → ℝ} {ρ θ δ : ℝ} {n : ℕ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hθ : 0 < θ) (hρ : ρ ∈ Set.Icc 0 1) (hn : 0 < n)
    (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | phi ρ θ (2 * Real.log (2 / δ) / n) ≤
        |sampleMeanVar Y ρ n ω - meanVar ρ (∫ ω', Y 0 ω' ∂P)
          (ProbabilityTheory.variance (Y 0) P)|} ≤ 2 * δ := by
  have := h_indep.isProbabilityMeasure
  set μ := ∫ ω', Y 0 ω' ∂P
  set σsq := ProbabilityTheory.variance (Y 0) P
  set x := 2 * Real.log (2 / δ) / n
  have hx : 0 ≤ x := by
    have hlog : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
    positivity
  have hx2 : x / 2 = Real.log (2 / δ) / n := by dsimp [x]; ring
  have hsub : {ω | phi ρ θ x ≤ |sampleMeanVar Y ρ n ω - meanVar ρ μ σsq|} ⊆
      {ω | θ * Real.sqrt x ≤ |sampleMean Y n ω - μ|} ∪
        {ω | 32 * θ ^ 2 * max (Real.sqrt (x / 2)) x ≤
          |sampleVar Y n ω - σsq + (sampleMean Y n ω - μ) ^ 2|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    exact (not_le_of_gt (abs_sampleMeanVar_sub_lt_phi hρ hx hnot.1 hnot.2)) hω
  have h1 := lem7_sampleMean_concentration h_indep h_ident h_sg hθ hn hδ
  have h2 := lem8_sampleVar_concentration h_indep h_ident h_sg hθ hn hδ
  rw [← hx2] at h2
  calc P.real {ω | phi ρ θ x ≤ |sampleMeanVar Y ρ n ω - meanVar ρ μ σsq|}
      ≤ P.real ({ω | θ * Real.sqrt x ≤ |sampleMean Y n ω - μ|} ∪
          {ω | 32 * θ ^ 2 * max (Real.sqrt (x / 2)) x ≤
            |sampleVar Y n ω - σsq + (sampleMean Y n ω - μ) ^ 2|}) := measureReal_mono hsub
    _ ≤ P.real {ω | θ * Real.sqrt x ≤ |sampleMean Y n ω - μ|} +
          P.real {ω | 32 * θ ^ 2 * max (Real.sqrt (x / 2)) x ≤
            |sampleVar Y n ω - σsq + (sampleMean Y n ω - μ) ^ 2|} := measureReal_union_le _ _
    _ ≤ δ + δ := add_le_add h1 h2
    _ = 2 * δ := by ring

/-- Concentration bound for the empirical mean-variance (strict `<` bad event, valid for all
`θ ≥ 0` including `θ = 0`; repaired `2 * δ` tail bound). -/
theorem lem11_sampleMeanVar_concentration_lt {P : Measure Ω} {Y : ℕ → Ω → ℝ} {ρ θ δ : ℝ} {n : ℕ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hρ : ρ ∈ Set.Icc 0 1) (hn : 0 < n)
    (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | phi ρ θ (2 * Real.log (2 / δ) / n) <
        |sampleMeanVar Y ρ n ω - meanVar ρ (∫ ω', Y 0 ω' ∂P)
          (ProbabilityTheory.variance (Y 0) P)|} ≤ 2 * δ := by
  have := h_indep.isProbabilityMeasure
  set μ := ∫ ω', Y 0 ω' ∂P
  set σsq := ProbabilityTheory.variance (Y 0) P
  set x := 2 * Real.log (2 / δ) / n
  have hx : 0 ≤ x := by
    have hlog : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
    positivity
  have hx2 : x / 2 = Real.log (2 / δ) / n := by dsimp [x]; ring
  have hsub : {ω | phi ρ θ x < |sampleMeanVar Y ρ n ω - meanVar ρ μ σsq|} ⊆
      {ω | θ * Real.sqrt x < |sampleMean Y n ω - μ|} ∪
        {ω | 32 * θ ^ 2 * max (Real.sqrt (x / 2)) x <
          |sampleVar Y n ω - σsq + (sampleMean Y n ω - μ) ^ 2|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    exact (not_lt_of_ge (abs_sampleMeanVar_sub_le_phi hρ hx hnot.1 hnot.2)) hω
  have h1 := lem7_sampleMean_concentration_lt h_indep h_ident h_sg hn hδ
  have h2 := lem8_sampleVar_concentration_lt h_indep h_ident h_sg hn hδ
  rw [← hx2] at h2
  calc P.real {ω | phi ρ θ x < |sampleMeanVar Y ρ n ω - meanVar ρ μ σsq|}
      ≤ P.real ({ω | θ * Real.sqrt x < |sampleMean Y n ω - μ|} ∪
          {ω | 32 * θ ^ 2 * max (Real.sqrt (x / 2)) x <
            |sampleVar Y n ω - σsq + (sampleMean Y n ω - μ) ^ 2|}) := measureReal_mono hsub
    _ ≤ P.real {ω | θ * Real.sqrt x < |sampleMean Y n ω - μ|} +
          P.real {ω | 32 * θ ^ 2 * max (Real.sqrt (x / 2)) x <
            |sampleVar Y n ω - σsq + (sampleMean Y n ω - μ) ^ 2|} := measureReal_union_le _ _
    _ ≤ δ + δ := add_le_add h1 h2
    _ = 2 * δ := by ring

/-- Good-event lower probability bound for the empirical mean-variance (repaired `1 - 2 * δ`
confidence). -/
theorem lem11_sampleMeanVar_concentration_good {P : Measure Ω} {Y : ℕ → Ω → ℝ} {ρ θ δ : ℝ}
    {n : ℕ} (h_indep : iIndepFun Y P) (h_ident : ∀ s < n, IdentDistrib (Y s) (Y 0) P P)
    (h_sg : IsSubGaussianWith (Y 0) θ P) (hρ : ρ ∈ Set.Icc 0 1) (hn : 0 < n)
    (hδ : δ ∈ Set.Ioo 0 1) :
    1 - 2 * δ ≤
      P.real {ω | |sampleMeanVar Y ρ n ω - meanVar ρ (∫ ω', Y 0 ω' ∂P)
          (ProbabilityTheory.variance (Y 0) P)| ≤ phi ρ θ (2 * Real.log (2 / δ) / n)} := by
  have := h_indep.isProbabilityMeasure
  have hmeas_mean := aestronglyMeasurable_sampleMean_of_ident h_ident h_sg
  have hmeas_var := aestronglyMeasurable_sampleVar_of_ident h_ident h_sg
  have hmeas_mv : AEStronglyMeasurable (sampleMeanVar Y ρ n) P :=
    (hmeas_var.const_mul (1 - ρ)).sub (hmeas_mean.const_mul ρ)
  have hmeas_abs : AEStronglyMeasurable
      (fun ω ↦ |sampleMeanVar Y ρ n ω - meanVar ρ (∫ ω', Y 0 ω' ∂P)
        (ProbabilityTheory.variance (Y 0) P)|) P :=
    (hmeas_mv.sub aestronglyMeasurable_const).norm
  exact probReal_le_of_compl_gt_le hmeas_abs
    (lem11_sampleMeanVar_concentration_lt h_indep h_ident h_sg hρ hn hδ)

/-- Uniform high-probability concentration bound for empirical mean-variance across all `K` arms
and sample counts `1 ≤ s ≤ t`. -/
theorem lem11_2_uniform_sampleMeanVar_concentration {K : ℕ} {P : Measure Ω}
    {X : ℕ → Fin K → Ω → ℝ} {ρ θ δ : ℝ} {t : ℕ}
    (hIID : IsIIDBanditRewards X P) (hsg : ∀ i, IsSubGaussianWith (X 0 i) θ P)
    (hθ : 0 < θ) (hρ : ρ ∈ Set.Icc 0 1) (ht : 0 < t) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / (2 * (t : ℝ) * (K : ℝ))) :
    P.real {ω | ∃ i : Fin K, ∃ s ∈ Finset.Icc 1 t,
        phi ρ θ (2 * Real.log (2 / δ) / s) ≤
          |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|} ≤
      2 * (t : ℝ) * (K : ℝ) * δ := by
  have := hIID.isProbabilityMeasure
  by_cases hK : K = 0
  · subst hK; simp at hδ₁; linarith
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  have ht_ge : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
  have hdenom : (2 : ℝ) ≤ 2 * (t : ℝ) * (K : ℝ) := by nlinarith
  have hδ_Ioo : δ ∈ Set.Ioo 0 1 :=
    ⟨hδ₀, hδ₁.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))⟩
  have h_eq : {ω | ∃ i : Fin K, ∃ s ∈ Finset.Icc 1 t,
      phi ρ θ (2 * Real.log (2 / δ) / s) ≤
        |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|} =
      ⋃ i : Fin K, ⋃ s ∈ Finset.Icc 1 t,
        {ω | phi ρ θ (2 * Real.log (2 / δ) / s) ≤
          |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h_eq]
  have hcard : (Finset.Icc 1 t).card = t := by rw [Nat.card_Icc]; omega
  calc P.real (⋃ i : Fin K, ⋃ s ∈ Finset.Icc 1 t,
        {ω | phi ρ θ (2 * Real.log (2 / δ) / s) ≤
          |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|})
      ≤ ∑ i : Fin K, P.real (⋃ s ∈ Finset.Icc 1 t,
        {ω | phi ρ θ (2 * Real.log (2 / δ) / s) ≤
          |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin K, ∑ s ∈ Finset.Icc 1 t, P.real
          {ω | phi ρ θ (2 * Real.log (2 / δ) / s) ≤
            |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|} :=
        Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin K, ∑ _s ∈ Finset.Icc 1 t, (2 * δ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
        have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
        exact lem11_sampleMeanVar_concentration (hIID.iIndepFun_arm i)
          (fun r _ ↦ hIID.identDistrib_arm r i) (hsg i) hθ hρ hs_pos hδ_Ioo
    _ = 2 * (t : ℝ) * (K : ℝ) * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
        ring

/-- Uniform concentration bound with strict `<` on the bad event, valid for all `θ ≥ 0`. -/
theorem lem11_2_uniform_sampleMeanVar_concentration_lt {K : ℕ} {P : Measure Ω}
    {X : ℕ → Fin K → Ω → ℝ} {ρ θ δ : ℝ} {t : ℕ}
    (hIID : IsIIDBanditRewards X P) (hsg : ∀ i, IsSubGaussianWith (X 0 i) θ P)
    (hρ : ρ ∈ Set.Icc 0 1) (ht : 0 < t) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / (2 * (t : ℝ) * (K : ℝ))) :
    P.real {ω | ∃ i : Fin K, ∃ s ∈ Finset.Icc 1 t,
        phi ρ θ (2 * Real.log (2 / δ) / s) <
          |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|} ≤
      2 * (t : ℝ) * (K : ℝ) * δ := by
  have := hIID.isProbabilityMeasure
  by_cases hK : K = 0
  · subst hK; simp at hδ₁; linarith
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  have ht_ge : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
  have hdenom : (2 : ℝ) ≤ 2 * (t : ℝ) * (K : ℝ) := by nlinarith
  have hδ_Ioo : δ ∈ Set.Ioo 0 1 :=
    ⟨hδ₀, hδ₁.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))⟩
  have h_eq : {ω | ∃ i : Fin K, ∃ s ∈ Finset.Icc 1 t,
      phi ρ θ (2 * Real.log (2 / δ) / s) <
        |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|} =
      ⋃ i : Fin K, ⋃ s ∈ Finset.Icc 1 t,
        {ω | phi ρ θ (2 * Real.log (2 / δ) / s) <
          |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h_eq]
  have hcard : (Finset.Icc 1 t).card = t := by rw [Nat.card_Icc]; omega
  calc P.real (⋃ i : Fin K, ⋃ s ∈ Finset.Icc 1 t,
        {ω | phi ρ θ (2 * Real.log (2 / δ) / s) <
          |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|})
      ≤ ∑ i : Fin K, P.real (⋃ s ∈ Finset.Icc 1 t,
        {ω | phi ρ θ (2 * Real.log (2 / δ) / s) <
          |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin K, ∑ s ∈ Finset.Icc 1 t, P.real
          {ω | phi ρ θ (2 * Real.log (2 / δ) / s) <
            |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i|} :=
        Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin K, ∑ _s ∈ Finset.Icc 1 t, (2 * δ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
        have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
        exact lem11_sampleMeanVar_concentration_lt (hIID.iIndepFun_arm i)
          (fun r _ ↦ hIID.identDistrib_arm r i) (hsg i) hρ hs_pos hδ_Ioo
    _ = 2 * (t : ℝ) * (K : ℝ) * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
        ring

/-- Simultaneous good concentration event `E_n` where sample means and sample variances of all `K`
arms and all pull counts `1 ≤ s ≤ n` stay within the `δ = 2 / n^4` confidence bounds. -/
def goodEvent {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (θ : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i : Fin K, ∀ s ∈ Finset.Icc 1 n,
    |sampleMean (fun r ↦ X r i) s ω - armMean X P i| ≤ θ * Real.sqrt (8 * Real.log n / s) ∧
    |sampleVar (fun r ↦ X r i) s ω - armVar X P i +
      (sampleMean (fun r ↦ X r i) s ω - armMean X P i) ^ 2| ≤
      32 * θ ^ 2 * max (Real.sqrt (4 * Real.log n / s)) (8 * Real.log n / s)}

/-- Unfolding lemma for `goodEvent`. -/
theorem goodEvent_def {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (θ : ℝ) (n : ℕ) :
    goodEvent X P θ n =
      {ω | ∀ i : Fin K, ∀ s ∈ Finset.Icc 1 n,
        |sampleMean (fun r ↦ X r i) s ω - armMean X P i| ≤ θ * Real.sqrt (8 * Real.log n / s) ∧
        |sampleVar (fun r ↦ X r i) s ω - armVar X P i +
          (sampleMean (fun r ↦ X r i) s ω - armMean X P i) ^ 2| ≤
          32 * θ ^ 2 * max (Real.sqrt (4 * Real.log n / s)) (8 * Real.log n / s)} := rfl

/-- Membership characterization for `goodEvent`. -/
@[simp, grind =] theorem mem_goodEvent_iff {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    {θ : ℝ} {n : ℕ} {ω : Ω} :
    ω ∈ goodEvent X P θ n ↔
      ∀ i : Fin K, ∀ s ∈ Finset.Icc 1 n,
        |sampleMean (fun r ↦ X r i) s ω - armMean X P i| ≤ θ * Real.sqrt (8 * Real.log n / s) ∧
        |sampleVar (fun r ↦ X r i) s ω - armVar X P i +
          (sampleMean (fun r ↦ X r i) s ω - armMean X P i) ^ 2| ≤
          32 * θ ^ 2 * max (Real.sqrt (4 * Real.log n / s)) (8 * Real.log n / s) :=
  Iff.rfl

/-- Sample mean error bound on `goodEvent`. -/
theorem goodEvent_abs_sampleMean_sub_le {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    {θ : ℝ} {n : ℕ} {ω : Ω} (hω : ω ∈ goodEvent X P θ n) (i : Fin K)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 n) :
    |sampleMean (fun r ↦ X r i) s ω - armMean X P i| ≤ θ * Real.sqrt (8 * Real.log n / s) :=
  (hω i s hs).1

/-- Sample variance error bound on `goodEvent`. -/
theorem goodEvent_abs_sampleVar_sub_le {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    {θ : ℝ} {n : ℕ} {ω : Ω} (hω : ω ∈ goodEvent X P θ n) (i : Fin K)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 n) :
    |sampleVar (fun r ↦ X r i) s ω - armVar X P i +
      (sampleMean (fun r ↦ X r i) s ω - armMean X P i) ^ 2| ≤
      32 * θ ^ 2 * max (Real.sqrt (4 * Real.log n / s)) (8 * Real.log n / s) :=
  (hω i s hs).2

/-- Sample mean-variance error bound on `goodEvent`. -/
theorem goodEvent_abs_sampleMeanVar_sub_le {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    {ρ θ : ℝ} {n : ℕ} {ω : Ω} (hω : ω ∈ goodEvent X P θ n) (hρ : ρ ∈ Set.Icc 0 1)
    (hn : 1 ≤ n) (i : Fin K) {s : ℕ} (hs : s ∈ Finset.Icc 1 n) :
    |sampleMeanVar (fun r ↦ X r i) ρ s ω - armMeanVar X P ρ i| ≤
      phi ρ θ (8 * Real.log n / s) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ 8 * Real.log n / s :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hn1)) (Nat.cast_nonneg s)
  have hvar := goodEvent_abs_sampleVar_sub_le hω i hs
  rw [show 4 * Real.log n / s = (8 * Real.log n / s) / 2 by ring] at hvar
  exact abs_sampleMeanVar_sub_le_phi hρ hx (goodEvent_abs_sampleMean_sub_le hω i hs) hvar

/-- Measurability of `goodEvent` when rewards are measurable. -/
theorem measurableSet_goodEvent {K : ℕ} {X : ℕ → Fin K → Ω → ℝ}
    (hX : ∀ t i, Measurable (X t i)) (P : Measure Ω) (θ : ℝ) (n : ℕ) :
    MeasurableSet (goodEvent X P θ n) := by
  have heq : goodEvent X P θ n =
      ⋂ i : Fin K, ⋂ s ∈ Finset.Icc 1 n,
        ({ω | |sampleMean (fun r ↦ X r i) s ω - armMean X P i| ≤
            θ * Real.sqrt (8 * Real.log n / s)} ∩
         {ω | |sampleVar (fun r ↦ X r i) s ω - armVar X P i +
            (sampleMean (fun r ↦ X r i) s ω - armMean X P i) ^ 2| ≤
            32 * θ ^ 2 * max (Real.sqrt (4 * Real.log n / s)) (8 * Real.log n / s)}) := by
    ext ω; simp only [goodEvent, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.biInter (Finset.Icc 1 n).countable_toSet
    fun s _ ↦ ?_
  have hXm := measurable_sampleMean (fun r ↦ hX r i) s
  have hXv := measurable_sampleVar (fun r ↦ hX r i) s
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_le (continuous_abs.measurable.comp (hXm.sub measurable_const))
      measurable_const
  · exact measurableSet_le (continuous_abs.measurable.comp
      ((hXv.sub measurable_const).add ((hXm.sub measurable_const).pow_const 2))) measurable_const

private lemma goodEvent_compl_eq {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω)
    (θ δ : ℝ) (n : ℕ) (hlog1 : Real.log (2 / δ) = 4 * Real.log n) :
    (goodEvent X P θ n)ᶜ =
      ⋃ i : Fin K, ⋃ s ∈ Finset.Icc 1 n,
        ({ω | θ * Real.sqrt (2 * Real.log (2 / δ) / s) <
            |sampleMean (fun r ↦ X r i) s ω - armMean X P i|} ∪
         {ω | 32 * θ ^ 2 * max (Real.sqrt (Real.log (2 / δ) / s)) (2 * Real.log (2 / δ) / s) <
            |sampleVar (fun r ↦ X r i) s ω - armVar X P i +
              (sampleMean (fun r ↦ X r i) s ω - armMean X P i) ^ 2|}) := by
  have hlog2 : 2 * Real.log (2 / δ) = 8 * Real.log n := by linarith
  have h_a : ∀ s : ℕ, 2 * Real.log (2 / δ) / (s : ℝ) = 8 * Real.log n / (s : ℝ) := fun s ↦ by
    rw [hlog2]
  have h_b : ∀ s : ℕ, Real.log (2 / δ) / (s : ℝ) = 4 * Real.log n / (s : ℝ) := fun s ↦ by
    rw [hlog1]
  ext ω
  simp only [Set.mem_compl_iff, mem_goodEvent_iff, Set.mem_iUnion, Set.mem_union,
    Set.mem_ofPred_eq, not_forall, not_and, not_le, exists_prop]
  constructor
  · rintro ⟨i, s, hs, hbad⟩
    refine ⟨i, s, hs, ?_⟩
    rw [h_a s, h_b s]
    by_cases h1 : |sampleMean (fun r ↦ X r i) s ω - armMean X P i| ≤
        θ * Real.sqrt (8 * Real.log n / s)
    · exact Or.inr (hbad h1)
    · exact Or.inl (lt_of_not_ge h1)
  · rintro ⟨i, s, hs, hbad⟩
    rw [h_a s, h_b s] at hbad
    rcases hbad with h1 | h2
    · exact ⟨i, s, hs, fun hle ↦ absurd h1 (not_lt_of_ge hle)⟩
    · exact ⟨i, s, hs, fun _ ↦ h2⟩

private lemma measureReal_iUnion_biUnion_union_le {K n : ℕ} {P : Measure Ω}
    (A B : Fin K → ℕ → Set Ω) {δ : ℝ}
    (hA : ∀ i : Fin K, ∀ s ∈ Finset.Icc 1 n, P.real (A i s) ≤ δ)
    (hB : ∀ i : Fin K, ∀ s ∈ Finset.Icc 1 n, P.real (B i s) ≤ δ) :
    P.real (⋃ i : Fin K, ⋃ s ∈ Finset.Icc 1 n, (A i s ∪ B i s)) ≤
      (K : ℝ) * ((Finset.Icc 1 n).card : ℝ) * (2 * δ) := by
  calc P.real (⋃ i : Fin K, ⋃ s ∈ Finset.Icc 1 n, (A i s ∪ B i s))
      ≤ ∑ i : Fin K, P.real (⋃ s ∈ Finset.Icc 1 n, (A i s ∪ B i s)) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin K, ∑ s ∈ Finset.Icc 1 n, P.real (A i s ∪ B i s) :=
        Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin K, ∑ _s ∈ Finset.Icc 1 n, (2 * δ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
        have hu := (measureReal_union_le (A i s) (B i s)).trans
          (add_le_add (hA i s hs) (hB i s hs))
        linarith
    _ = (K : ℝ) * ((Finset.Icc 1 n).card : ℝ) * (2 * δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Upper bound `P.real (goodEvent X P θ n)ᶜ ≤ 4 * K / n ^ 3` for `2 ≤ n` (repairing the paper's
omitted factor of `4`). -/
theorem measureReal_compl_goodEvent_le {K : ℕ} {P : Measure Ω} {X : ℕ → Fin K → Ω → ℝ}
    {θ : ℝ} {n : ℕ} (hIID : IsIIDBanditRewards X P) (hsg : ∀ i, IsSubGaussianWith (X 0 i) θ P)
    (hn : 2 ≤ n) :
    P.real (goodEvent X P θ n)ᶜ ≤ 4 * (K : ℝ) / (n : ℝ) ^ 3 := by
  have := hIID.isProbabilityMeasure
  let δ : ℝ := 2 / (n : ℝ) ^ 4
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpow_ge : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ ((n : ℝ) ^ 2) ^ 2 := by nlinarith
      _ = (n : ℝ) ^ 4 := by ring
  have hδ : δ ∈ Set.Ioo 0 1 := ⟨by dsimp [δ]; positivity, by
    dsimp [δ]; rw [div_lt_one (by positivity)]; linarith⟩
  have hlog1 : Real.log (2 / δ) = 4 * Real.log n := by
    have hn_pos : (0 : ℝ) < n := by linarith
    have h2div : 2 / δ = (n : ℝ) ^ 4 := by dsimp [δ]; field_simp
    rw [h2div, Real.log_pow]; norm_num
  rw [goodEvent_compl_eq X P θ δ n hlog1]
  refine (measureReal_iUnion_biUnion_union_le (δ := δ)
    (fun i s ↦ {ω | θ * Real.sqrt (2 * Real.log (2 / δ) / s) <
      |sampleMean (fun r ↦ X r i) s ω - armMean X P i|})
    (fun i s ↦ {ω | 32 * θ ^ 2 * max (Real.sqrt (Real.log (2 / δ) / s)) (2 * Real.log (2 / δ) / s) <
      |sampleVar (fun r ↦ X r i) s ω - armVar X P i +
        (sampleMean (fun r ↦ X r i) s ω - armMean X P i) ^ 2|}) ?_ ?_).trans_eq ?_
  · intro i s hs
    have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
    rw [armMean_def]
    exact lem7_sampleMean_concentration_lt (hIID.iIndepFun_arm i)
      (fun r _ ↦ hIID.identDistrib_arm r i) (hsg i) hs_pos hδ
  · intro i s hs
    have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
    rw [armMean_def, armVar_def]
    exact lem8_sampleVar_concentration_lt (hIID.iIndepFun_arm i)
      (fun r _ ↦ hIID.identDistrib_arm r i) (hsg i) hs_pos hδ
  · have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
    rw [hcard]; dsimp [δ]; field_simp; ring

/-- High-probability lower bound `1 - 4 * K / n ^ 3 ≤ P.real (goodEvent X P θ n)` for `2 ≤ n`. -/
theorem goodEvent_measure_ge {K : ℕ} {P : Measure Ω} {X : ℕ → Fin K → Ω → ℝ}
    {θ : ℝ} {n : ℕ} (hIID : IsIIDBanditRewards X P) (hsg : ∀ i, IsSubGaussianWith (X 0 i) θ P)
    (hn : 2 ≤ n) :
    1 - 4 * (K : ℝ) / (n : ℝ) ^ 3 ≤ P.real (goodEvent X P θ n) := by
  have := hIID.isProbabilityMeasure
  have hmeas := measurableSet_goodEvent hIID.measurable P θ n
  have hadd := measureReal_add_measureReal_compl (μ := P) hmeas
  rw [probReal_univ] at hadd
  have hbad := measureReal_compl_goodEvent_le hIID hsg hn
  linarith

end ConcentrationInequalities

section MultipleArms

variable {Ω : Type*}

/-- Convex combinations of (possibly dependent) sub-Gaussian random variables are sub-Gaussian
with the corresponding convex combination of parameters. -/
theorem prop_convexComb_subGaussian [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {θX θY w : ℝ} (hX : IsSubGaussianWith X θX P) (hY : IsSubGaussianWith Y θY P)
    (hw : w ∈ Set.Icc 0 1) :
    IsSubGaussianWith (fun ω ↦ w * X ω + (1 - w) * Y ω) (w * θX + (1 - w) * θY) P := by
  have hw1 : |w| = w := abs_of_nonneg hw.1
  have hw2 : |1 - w| = 1 - w := abs_of_nonneg (sub_nonneg.mpr hw.2)
  simpa only [hw1, hw2] using (hX.const_mul w).add (hY.const_mul (1 - w))

/-- Nonnegative finite linear combinations of (possibly dependent) sub-Gaussian random variables are
sub-Gaussian with parameter `∑ i ∈ s, w i * θ i`. -/
theorem finsetSum_mul_isSubGaussianWith {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {θ w : ι → ℝ} (s : Finset ι)
    (hX : ∀ i ∈ s, IsSubGaussianWith (X i) (θ i) P) (hw : ∀ i ∈ s, 0 ≤ w i) :
    IsSubGaussianWith (fun ω ↦ ∑ i ∈ s, w i * X i ω) (∑ i ∈ s, w i * θ i) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨le_rfl, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp
    · simp only [integral_zero, sub_self, mgf_const', probReal_univ, mul_zero, Real.exp_zero,
        mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.one_le_exp_iff]
      change 0 ≤ (0 : ℝ) * _ ^ 2 / 2; norm_num
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    have hXi := hX i (Finset.mem_insert_self i s)
    have hwi := hw i (Finset.mem_insert_self i s)
    have h1 : IsSubGaussianWith (fun ω ↦ w i * X i ω) (w i * θ i) P := by
      simpa only [abs_of_nonneg hwi] using hXi.const_mul (w i)
    have h2 := ih (fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))
    exact h1.add h2

/-- Finite nonnegative linear combinations of sub-Gaussian random variables indexed by `Fin K` are
sub-Gaussian with parameter `∑ i, w i * θ i`. -/
theorem convexCombFin_isSubGaussianWith {K : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin K → Ω → ℝ} {θ w : Fin K → ℝ}
    (hX : ∀ i, IsSubGaussianWith (X i) (θ i) P) (hw₀ : ∀ i, 0 ≤ w i) :
    IsSubGaussianWith (fun ω ↦ ∑ i : Fin K, w i * X i ω) (∑ i : Fin K, w i * θ i) P :=
  finsetSum_mul_isSubGaussianWith Finset.univ (fun i _ ↦ hX i) (fun i _ ↦ hw₀ i)

/-- Finite convex combinations of sub-Gaussian random variables sharing a common parameter `θ₀`
remain sub-Gaussian with the same parameter `θ₀`. -/
theorem convexCombFin_isSubGaussianWith_const {K : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin K → Ω → ℝ} {θ₀ : ℝ} {w : Fin K → ℝ}
    (hX : ∀ i, IsSubGaussianWith (X i) θ₀ P) (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i : Fin K, w i = 1) :
    IsSubGaussianWith (fun ω ↦ ∑ i : Fin K, w i * X i ω) θ₀ P := by
  have h := convexCombFin_isSubGaussianWith hX hw₀
  rwa [← Finset.sum_mul, hw₁, one_mul] at h

/-- Transformed bandit rewards `Y^j_t = ∑ i, W j i * X^i_t` obtained by mixing `K` base arms
according to a weight matrix `W : Matrix (Fin M) (Fin K) ℝ`. -/
def transformedBanditRewards {K M : ℕ} (W : Matrix (Fin M) (Fin K) ℝ)
    (X : ℕ → Fin K → Ω → ℝ) : ℕ → Fin M → Ω → ℝ :=
  fun t j ω ↦ ∑ i : Fin K, W j i * X t i ω

/-- Unfolding lemma for `transformedBanditRewards`. -/
theorem transformedBanditRewards_def {K M : ℕ} (W : Matrix (Fin M) (Fin K) ℝ)
    (X : ℕ → Fin K → Ω → ℝ) :
    transformedBanditRewards W X = fun t j ω ↦ ∑ i : Fin K, W j i * X t i ω := rfl

/-- Pointwise evaluation lemma for `transformedBanditRewards`. -/
@[simp, grind =] theorem transformedBanditRewards_apply {K M : ℕ} (W : Matrix (Fin M) (Fin K) ℝ)
    (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) (j : Fin M) (ω : Ω) :
    transformedBanditRewards W X t j ω = ∑ i : Fin K, W j i * X t i ω := rfl

/-- Any fixed linear transformation `W` preserves the i.i.d. bandit reward structure across
rounds. -/
theorem isIIDBanditRewards_transformedBanditRewards {K M : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Matrix (Fin M) (Fin K) ℝ) {X : ℕ → Fin K → Ω → ℝ}
    (hIID : IsIIDBanditRewards X P) :
    IsIIDBanditRewards (transformedBanditRewards W X) P := by
  let g : (Fin K → ℝ) → (Fin M → ℝ) := fun v j ↦ ∑ i : Fin K, W j i * v i
  have hg : Measurable g := measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  refine ⟨fun t j ↦ Finset.measurable_sum _ fun i _ ↦ (hIID.measurable t i).const_mul (W j i),
    ?_, fun t ↦ (hIID.2.2 t).comp hg⟩
  have hcomp : (fun t ω j ↦ transformedBanditRewards W X t j ω) =
      fun t ω ↦ g (fun i ↦ X t i ω) := rfl
  rw [hcomp]
  exact hIID.2.1.comp (fun _ ↦ g) (fun _ ↦ hg)

/-- Sub-Gaussianity of transformed bandit rewards with row-wise weighted parameters. -/
theorem isSubGaussianWith_transformedBanditRewards {K M : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Matrix (Fin M) (Fin K) ℝ) {X : ℕ → Fin K → Ω → ℝ} {θ : Fin K → ℝ}
    (hIID : IsIIDBanditRewards X P) (hsg : ∀ i, IsSubGaussianWith (X 0 i) (θ i) P)
    (hW : ∀ j i, 0 ≤ W j i) (t : ℕ) (j : Fin M) :
    IsSubGaussianWith (transformedBanditRewards W X t j) (∑ i : Fin K, W j i * θ i) P := by
  have := hIID.isProbabilityMeasure
  have h0 : IsSubGaussianWith (transformedBanditRewards W X 0 j) (∑ i : Fin K, W j i * θ i) P :=
    finsetSum_mul_isSubGaussianWith Finset.univ (fun i _ ↦ hsg i) (fun i _ ↦ hW j i)
  exact (isIIDBanditRewards_transformedBanditRewards W hIID).isSubGaussianWith_arm h0 t

/-- For a row-stochastic matrix `W` and common arm parameter `θ₀`, every transformed arm remains
sub-Gaussian with the same parameter `θ₀`. -/
theorem isSubGaussianWith_transformedBanditRewards_const {K M : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} (W : Matrix (Fin M) (Fin K) ℝ) {X : ℕ → Fin K → Ω → ℝ} {θ₀ : ℝ}
    (hIID : IsIIDBanditRewards X P) (hsg : ∀ i, IsSubGaussianWith (X 0 i) θ₀ P)
    (hW₀ : ∀ j i, 0 ≤ W j i) (hW₁ : ∀ j, ∑ i : Fin K, W j i = 1) (t : ℕ) (j : Fin M) :
    IsSubGaussianWith (transformedBanditRewards W X t j) θ₀ P := by
  have h := isSubGaussianWith_transformedBanditRewards W hIID hsg hW₀ t j
  rwa [← Finset.sum_mul, hW₁ j, one_mul] at h

/-- Pairwise equal-weight mixing matrix for drawing two out of three arms simultaneously. -/
noncomputable def examplePairMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j i ↦
    match j, i with
    | 0, 2 => 0
    | 1, 1 => 0
    | 2, 0 => 0
    | _, _ => 1 / 2

/-- Unfolding lemma for `examplePairMatrix`. -/
theorem examplePairMatrix_def :
    examplePairMatrix =
      Matrix.of fun j i ↦
        match j, i with
        | 0, 2 => 0
        | 1, 1 => 0
        | 2, 0 => 0
        | _, _ => 1 / 2 := rfl

/-- Every entry of `examplePairMatrix` is nonnegative. -/
theorem examplePairMatrix_nonneg (j i : Fin 3) : 0 ≤ examplePairMatrix j i := by
  fin_cases j <;> fin_cases i <;> simp [examplePairMatrix]

/-- Each row of `examplePairMatrix` sums to `1`. -/
theorem examplePairMatrix_row_sum (j : Fin 3) : ∑ i : Fin 3, examplePairMatrix j i = 1 := by
  fin_cases j <;> simp [examplePairMatrix, Fin.sum_univ_three] <;> norm_num

/-- Applying `examplePairMatrix` to an i.i.d. `3`-armed bandit preserves the i.i.d. structure. -/
theorem isIIDBanditRewards_examplePairMatrix [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Fin 3 → Ω → ℝ} (hIID : IsIIDBanditRewards X P) :
    IsIIDBanditRewards (transformedBanditRewards examplePairMatrix X) P :=
  isIIDBanditRewards_transformedBanditRewards examplePairMatrix hIID

/-- Applying `examplePairMatrix` to `3` sub-Gaussian arms with common parameter `θ₀` preserves
sub-Gaussianity with parameter `θ₀`. -/
theorem isSubGaussianWith_examplePairMatrix [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Fin 3 → Ω → ℝ} {θ₀ : ℝ} (hIID : IsIIDBanditRewards X P)
    (hsg : ∀ i, IsSubGaussianWith (X 0 i) θ₀ P) (t : ℕ) (j : Fin 3) :
    IsSubGaussianWith (transformedBanditRewards examplePairMatrix X t j) θ₀ P :=
  isSubGaussianWith_transformedBanditRewards_const examplePairMatrix hIID hsg
    examplePairMatrix_nonneg examplePairMatrix_row_sum t j

end MultipleArms

end Papers.arxiv_2212_09192
