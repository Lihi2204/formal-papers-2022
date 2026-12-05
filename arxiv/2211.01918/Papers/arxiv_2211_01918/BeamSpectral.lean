module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01918.BeamSpectralCore

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Spectral–Characteristic Equivalence for the Flexible Beam

This module proves the exact equivalence between positive roots of the characteristic determinant
`beamCharDet` and existence of nonzero eigenfunctions of the fourth-order boundary/interface
spectral problem `IsBeamEigenfunction`, via piecewise smooth mode synthesis and fourth-order ODE
uniqueness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_01918.beamEigenfunction_representation`: piecewise representation of any
  `IsBeamEigenfunction p ω W` in terms of `leftBeamBasis` and `rightBeamBasis`.
* `Papers.arxiv_2211_01918.beamCharDet_eq_zero_iff_exists_eigenfunction`: exact equivalence
  `beamCharDet p ω = 0 ↔ ∃ W, IsBeamEigenfunction p ω W ∧ ∃ x ∈ Icc 0 p.l, W x ≠ 0` for `ω > 0`.

## Source correspondence

* `root.tex`, Section VI (`\label{sec_beam}`, lines 440–465):
  spectral problem `\label{spectral}` and characteristic equation `\label{chareq}`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2211_01918

private lemma exists_nonzero_eigenfunction_of_beamCharDet_eq_zero (p : BeamParams)
    {ω : ℝ} (hω : 0 < ω) (hdet : beamCharDet p ω = 0) :
    ∃ W : ℝ → ℝ, IsBeamEigenfunction p ω W ∧ ∃ x ∈ Icc 0 p.l, W x ≠ 0 := by
  let μ := beamMu p ω
  have hμ_pos : 0 < μ := beamMu_pos p hω
  have hμ4 : μ ^ 4 = ω ^ 2 * (p.rho / (p.E * p.I)) := beamMu_pow_four p hω
  by_cases hsin_both : Real.sin (μ * p.l0) = 0 ∧ Real.sin (μ * (p.l - p.l0)) = 0
  · let W : ℝ → ℝ := leftBeamBasis μ 1 0
    have hsin_l : Real.sin (μ * p.l) = 0 := by
      rw [show μ * p.l = μ * p.l0 + μ * (p.l - p.l0) by ring, Real.sin_add,
        hsin_both.1, hsin_both.2]
      ring
    have hW_c : ContDiff ℝ ⊤ W := contDiff_leftBeamBasis μ 1 0
    have hU : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
    have hW_eig : IsBeamEigenfunction p ω W := by
      refine ⟨(hW_c.of_le le_top).contDiffOn, ?_, ?_, ?_, ?_, ?_,
        iteratedDeriv 3 W p.l0, iteratedDeriv 3 W p.l0, ?_, ?_, ?_⟩
      · simp [W, leftBeamBasis_apply]
      · simp [W, leftBeamBasis_apply, hsin_l]
      · rw [iteratedDerivWithin_eq_iteratedDeriv hU (hW_c.of_le le_top).contDiffAt
          ⟨le_rfl, p.l_nonneg⟩, iteratedDeriv_two_leftBeamBasis]
        simp
      · rw [iteratedDerivWithin_eq_iteratedDeriv hU (hW_c.of_le le_top).contDiffAt
          ⟨p.l_nonneg, le_rfl⟩, iteratedDeriv_two_leftBeamBasis, hsin_l]
        simp
      · intro x _ _
        refine ⟨(hW_c.of_le le_top).contDiffAt, ?_⟩
        rw [iteratedDeriv_four_leftBeamBasis, hμ4]
      · exact ((hW_c.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      · exact ((hW_c.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      · simp [W, leftBeamBasis_apply, hsin_both.1]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_both.1
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by
      have hkp : (0 : ℝ) < (k : ℝ) := by nlinarith [mul_pos hμ_pos p.l0_pos, Real.pi_pos]
      have hk_int : (0 : ℤ) < k := by exact_mod_cast hkp
      exact_mod_cast hk_int
    let x₀ : ℝ := Real.pi / (2 * μ)
    have hx₀_mem : x₀ ∈ Icc 0 p.l := by
      refine ⟨by positivity, ?_⟩
      have hpi_le : Real.pi ≤ μ * p.l0 := by nlinarith [Real.pi_pos]
      have hx₀_lt_l0 : x₀ < p.l0 := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      exact hx₀_lt_l0.le.trans p.l0_lt_l.le
    have hWx₀ : W x₀ = 1 := by
      simp only [W, leftBeamBasis_apply, x₀]
      rw [show μ * (Real.pi / (2 * μ)) = Real.pi / 2 by field_simp [hμ_pos.ne']]
      simp
    exact ⟨W, hW_eig, x₀, hx₀_mem, by rw [hWx₀]; exact one_ne_zero⟩
  · let a := μ * p.l0
    let b := μ * (p.l - p.l0)
    let A₁ := -Real.sinh (μ * p.l) * Real.sin b
    let B₁ := Real.sin (μ * p.l) * Real.sinh b
    let A₂ := -Real.sinh (μ * p.l) * Real.sin a
    let B₂ := Real.sin (μ * p.l) * Real.sinh a
    let W : ℝ → ℝ := fun x ↦
      if x ≤ p.l0 then leftBeamBasis μ A₁ B₁ x else rightBeamBasis μ p.l A₂ B₂ x
    have hab_add : a + b = μ * p.l := by simp only [a, b]; ring
    have hcos_add_sin : Real.sin (μ * p.l) = Real.sin a * Real.cos b + Real.cos a * Real.sin b := by
      rw [← hab_add, Real.sin_add]
    have hsinh_add :
        Real.sinh (μ * p.l) = Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b := by
      rw [← hab_add, Real.sinh_add]
    have hm0 : leftBeamBasis μ A₁ B₁ p.l0 = rightBeamBasis μ p.l A₂ B₂ p.l0 := by
      simp only [leftBeamBasis_apply, rightBeamBasis_apply, A₁, B₁, A₂, B₂, a, b]; ring
    have hm1 : deriv (leftBeamBasis μ A₁ B₁) p.l0 = deriv (rightBeamBasis μ p.l A₂ B₂) p.l0 := by
      rw [deriv_leftBeamBasis, deriv_rightBeamBasis]
      simp only [A₁, B₁, A₂, B₂]
      change μ * (-Real.sinh (μ * p.l) * Real.sin b * Real.cos a +
          Real.sin (μ * p.l) * Real.sinh b * Real.cosh a) =
        -μ * (-Real.sinh (μ * p.l) * Real.sin a * Real.cos b +
          Real.sin (μ * p.l) * Real.sinh a * Real.cosh b)
      linear_combination μ * Real.sinh (μ * p.l) * hcos_add_sin -
        μ * Real.sin (μ * p.l) * hsinh_add
    have hm2 : iteratedDeriv 2 (leftBeamBasis μ A₁ B₁) p.l0 =
        iteratedDeriv 2 (rightBeamBasis μ p.l A₂ B₂) p.l0 := by
      rw [iteratedDeriv_two_leftBeamBasis, iteratedDeriv_two_rightBeamBasis]
      simp only [A₁, B₁, A₂, B₂]
      change μ ^ 2 * (-(-Real.sinh (μ * p.l) * Real.sin b) * Real.sin a +
          Real.sin (μ * p.l) * Real.sinh b * Real.sinh a) =
        μ ^ 2 * (-(-Real.sinh (μ * p.l) * Real.sin a) * Real.sin b +
          Real.sin (μ * p.l) * Real.sinh a * Real.sinh b)
      ring
    have hjump : iteratedDeriv 3 (leftBeamBasis μ A₁ B₁) p.l0 -
        iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂) p.l0 =
        ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * leftBeamBasis μ A₁ B₁ p.l0 := by
      have hmul := beamCharDet_mul_eq p hω
      dsimp only at hmul
      rw [hdet, mul_zero] at hmul
      rw [iteratedDeriv_three_leftBeamBasis, iteratedDeriv_three_rightBeamBasis]
      simp only [leftBeamBasis_apply]
      change μ ^ 3 * (-A₁ * Real.cos a + B₁ * Real.cosh a) -
          μ ^ 3 * (A₂ * Real.cos b - B₂ * Real.cosh b) =
        ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * (A₁ * Real.sin a + B₁ * Real.sinh a)
      have hlhs : μ ^ 3 * (-A₁ * Real.cos a + B₁ * Real.cosh a) -
          μ ^ 3 * (A₂ * Real.cos b - B₂ * Real.cosh b) =
          2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) := by
        simp only [A₁, B₁, A₂, B₂]
        linear_combination -(μ ^ 3 * Real.sinh (μ * p.l) * hcos_add_sin) -
          μ ^ 3 * Real.sin (μ * p.l) * hsinh_add
      have hrhs : A₁ * Real.sin a + B₁ * Real.sinh a =
          -(Real.sin a * Real.sin b * Real.sinh (μ * p.l) -
            Real.sinh a * Real.sinh b * Real.sin (μ * p.l)) := by
        simp only [A₁, B₁]; ring
      rw [hlhs, hrhs]
      change 2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) =
        ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) *
          -(Real.sin (μ * p.l0) * Real.sin (μ * (p.l - p.l0)) * Real.sinh (μ * p.l) -
            Real.sinh (μ * p.l0) * Real.sinh (μ * (p.l - p.l0)) *
              Real.sin (μ * p.l))
      linarith [hmul]
    have hW_eig : IsBeamEigenfunction p ω W :=
      piecewise_beamBasis_isBeamEigenfunction p hω A₁ B₁ A₂ B₂ hm0 hm1 hm2 hjump
    have hnon : A₁ ≠ 0 ∨ B₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₂ ≠ 0 := by
      have hsh_pos : 0 < Real.sinh (μ * p.l) := Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l_pos)
      rw [not_and_or] at hsin_both
      rcases hsin_both with ha_ne | hb_ne
      · right; right; left; exact mul_ne_zero (neg_ne_zero.mpr hsh_pos.ne') ha_ne
      · left; exact mul_ne_zero (neg_ne_zero.mpr hsh_pos.ne') hb_ne
    have hW_nontriv : ∃ x ∈ Icc 0 p.l, W x ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hL_zero : ∀ x ∈ Icc 0 p.l0, leftBeamBasis μ A₁ B₁ x = 0 := fun x hx ↦ by
        simpa [W, hx.2] using hzero x ⟨hx.1, hx.2.trans p.l0_lt_l.le⟩
      have hd1L : deriv (leftBeamBasis μ A₁ B₁) 0 = 0 := by
        have hdw : derivWithin (leftBeamBasis μ A₁ B₁) (Icc 0 p.l0) 0 = 0 := by
          rw [derivWithin_congr (fun y hy ↦ hL_zero y hy) (hL_zero 0 ⟨le_rfl, p.l0_pos.le⟩)]; simp
        have hda := ((contDiff_leftBeamBasis μ A₁ B₁).differentiable (by norm_num) 0).hasDerivAt
        rw [(hda.hasDerivWithinAt (s := Icc 0 p.l0)).derivWithin
          ((uniqueDiffOn_Icc p.l0_pos) 0 ⟨le_rfl, p.l0_pos.le⟩)] at hdw
        exact hdw
      have hd3L : iteratedDeriv 3 (leftBeamBasis μ A₁ B₁) 0 = 0 := by
        have hcL : ContDiff ℝ ⊤ (leftBeamBasis μ A₁ B₁) := contDiff_leftBeamBasis μ A₁ B₁
        have hd_eq : ∀ n : ℕ, ∀ x ∈ Ioo 0 p.l0,
            iteratedDeriv n (leftBeamBasis μ A₁ B₁) x = 0 := by
          intro n
          induction n with
          | zero => intro x hx; simpa using hL_zero x (Ioo_subset_Icc_self hx)
          | succ n ih =>
            intro x hx
            have hev : iteratedDeriv n (leftBeamBasis μ A₁ B₁) =ᶠ[𝓝 x] 0 :=
              Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) ih
            rw [iteratedDeriv_succ, hev.deriv_eq]
            simp
        have htend : Tendsto (iteratedDeriv 3 (leftBeamBasis μ A₁ B₁)) (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsGT p.l0_pos] with x hx
            exact (hd_eq 3 x hx).symm)
        have hcont3 : Tendsto (iteratedDeriv 3 (leftBeamBasis μ A₁ B₁)) (𝓝[>] 0)
            (𝓝 (iteratedDeriv 3 (leftBeamBasis μ A₁ B₁) 0)) :=
          (hcL.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        exact tendsto_nhds_unique hcont3 htend
      have hA1B1 : A₁ = 0 ∧ B₁ = 0 := by
        rw [deriv_leftBeamBasis, mul_zero, Real.cos_zero, Real.cosh_zero, mul_one, mul_one] at hd1L
        rw [iteratedDeriv_three_leftBeamBasis, mul_zero, Real.cos_zero, Real.cosh_zero, mul_one,
          mul_one] at hd3L
        have h1 : A₁ + B₁ = 0 := (mul_eq_zero.mp hd1L).resolve_left hμ_pos.ne'
        have h3 : -A₁ + B₁ = 0 := (mul_eq_zero.mp hd3L).resolve_left (pow_ne_zero 3 hμ_pos.ne')
        exact ⟨by linarith, by linarith⟩
      have hR_zero : ∀ x ∈ Icc p.l0 p.l, rightBeamBasis μ p.l A₂ B₂ x = 0 := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · rw [← hm0, hL_zero p.l0 ⟨p.l0_pos.le, le_rfl⟩]
        · simpa [W, not_le.mpr hgt] using hzero x ⟨p.l0_pos.le.trans hgt.le, hx.2⟩
      have hd1R : deriv (rightBeamBasis μ p.l A₂ B₂) p.l = 0 := by
        have hdw : derivWithin (rightBeamBasis μ p.l A₂ B₂) (Icc p.l0 p.l) p.l = 0 := by
          rw [derivWithin_congr (fun y hy ↦ hR_zero y hy)
            (hR_zero p.l ⟨p.l0_lt_l.le, le_rfl⟩)]
          simp
        have hda := ((contDiff_rightBeamBasis μ p.l A₂ B₂).differentiable
          (by norm_num) p.l).hasDerivAt
        rw [(hda.hasDerivWithinAt (s := Icc p.l0 p.l)).derivWithin
          ((uniqueDiffOn_Icc p.l0_lt_l) p.l ⟨p.l0_lt_l.le, le_rfl⟩)] at hdw
        exact hdw
      have hd3R : iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂) p.l = 0 := by
        have hcR : ContDiff ℝ ⊤ (rightBeamBasis μ p.l A₂ B₂) :=
          contDiff_rightBeamBasis μ p.l A₂ B₂
        have hd_eq : ∀ n : ℕ, ∀ x ∈ Ioo p.l0 p.l,
            iteratedDeriv n (rightBeamBasis μ p.l A₂ B₂) x = 0 := by
          intro n
          induction n with
          | zero => intro x hx; simpa using hR_zero x (Ioo_subset_Icc_self hx)
          | succ n ih =>
            intro x hx
            have hev : iteratedDeriv n (rightBeamBasis μ p.l A₂ B₂) =ᶠ[𝓝 x] 0 :=
              Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) ih
            rw [iteratedDeriv_succ, hev.deriv_eq]
            simp
        have htend : Tendsto (iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂)) (𝓝[<] p.l) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsLT p.l0_lt_l] with x hx
            exact (hd_eq 3 x hx).symm)
        have hcont3 : Tendsto (iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂)) (𝓝[<] p.l)
            (𝓝 (iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂) p.l)) :=
          (hcR.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        exact tendsto_nhds_unique hcont3 htend
      have hA2B2 : A₂ = 0 ∧ B₂ = 0 := by
        rw [deriv_rightBeamBasis, sub_self, mul_zero, Real.cos_zero, Real.cosh_zero, mul_one,
          mul_one] at hd1R
        rw [iteratedDeriv_three_rightBeamBasis, sub_self, mul_zero, Real.cos_zero, Real.cosh_zero,
          mul_one, mul_one] at hd3R
        have h1 : A₂ + B₂ = 0 := (mul_eq_zero.mp hd1R).resolve_left (neg_ne_zero.mpr hμ_pos.ne')
        have h3 : A₂ - B₂ = 0 := (mul_eq_zero.mp hd3R).resolve_left (pow_ne_zero 3 hμ_pos.ne')
        exact ⟨by linarith, by linarith⟩
      rcases hnon with h | h | h | h
      · exact h hA1B1.1
      · exact h hA1B1.2
      · exact h hA2B2.1
      · exact h hA2B2.2
    exact ⟨W, hW_eig, hW_nontriv⟩

/-! #### Reverse Direction: 4th-Order ODE Uniqueness and Representation -/

private lemma contDiffOn_Ioo_hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {a b : ℝ} {n m : ℕ}
    (h : ∀ x ∈ Ioo a b, ContDiffAt ℝ n f x) (hm : m < n) :
    ∀ x ∈ Ioo a b, HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  have hC : ContDiffOn ℝ n f (Ioo a b) := fun x hx ↦ (h x hx).contDiffWithinAt
  have hdiffW : DifferentiableOn ℝ (iteratedDerivWithin m f (Ioo a b)) (Ioo a b) :=
    hC.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hm) isOpen_Ioo.uniqueDiffOn
  have heq : EqOn (iteratedDerivWithin m f (Ioo a b)) (iteratedDeriv m f) (Ioo a b) :=
    iteratedDerivWithin_of_isOpen isOpen_Ioo
  have hdiff : DifferentiableOn ℝ (iteratedDeriv m f) (Ioo a b) := hdiffW.congr heq.symm
  intro x hx
  rw [iteratedDeriv_succ]
  exact (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

private lemma ode_second_order_trig_on_Icc {u : ℝ → ℝ} {a b μ : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hcont : ContinuousOn u (Icc a b))
    (hdiff : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 u x ∧ iteratedDeriv 2 u x = -μ ^ 2 * u x) :
    ∃ c₁ c₂ : ℝ, ∀ x ∈ Icc a b, u x = c₁ * Real.cos (μ * x) + c₂ * Real.sin (μ * x) := by
  have hd0 : ∀ x ∈ Ioo a b, HasDerivAt u (deriv u x) x := fun x hx ↦ by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      contDiffOn_Ioo_hasDerivAt_iteratedDeriv (fun y hy ↦ (hdiff y hy).1) (m := 0) (by norm_num)
        x hx
  have hd1 : ∀ x ∈ Ioo a b, HasDerivAt (deriv u) (-μ ^ 2 * u x) x := fun x hx ↦ by
    have h1 := contDiffOn_Ioo_hasDerivAt_iteratedDeriv (fun y hy ↦ (hdiff y hy).1) (m := 1)
      (by norm_num) x hx
    rw [iteratedDeriv_one, show iteratedDeriv 2 u x = -μ ^ 2 * u x from (hdiff x hx).2] at h1
    exact h1
  let F₁ : ℝ → ℝ := fun x ↦ μ * u x * Real.cos (μ * x) - deriv u x * Real.sin (μ * x)
  let F₂ : ℝ → ℝ := fun x ↦ μ * u x * Real.sin (μ * x) + deriv u x * Real.cos (μ * x)
  have hF₁ : ∀ x ∈ Ioo a b, HasDerivAt F₁ 0 x := fun x hx ↦ by
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (μ * y)) (-μ * Real.sin (μ * x)) x :=
      ((Real.hasDerivAt_cos (μ * x)).comp x
        ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (μ * y)) (μ * Real.cos (μ * x)) x :=
      ((Real.hasDerivAt_sin (μ * x)).comp x
        ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
    exact ((((hd0 x hx).const_mul μ).mul hcos).sub ((hd1 x hx).mul hsin)).congr_deriv (by ring)
  have hF₂ : ∀ x ∈ Ioo a b, HasDerivAt F₂ 0 x := fun x hx ↦ by
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (μ * y)) (-μ * Real.sin (μ * x)) x :=
      ((Real.hasDerivAt_cos (μ * x)).comp x
        ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (μ * y)) (μ * Real.cos (μ * x)) x :=
      ((Real.hasDerivAt_sin (μ * x)).comp x
        ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
    exact ((((hd0 x hx).const_mul μ).mul hsin).add ((hd1 x hx).mul hcos)).congr_deriv (by ring)
  let x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hF₁_const : ∀ x ∈ Ioo a b, F₁ x = F₁ x₀ := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hF₁ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hF₁ y hy).deriv) hx hx₀
  have hF₂_const : ∀ x ∈ Ioo a b, F₂ x = F₂ x₀ := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hF₂ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hF₂ y hy).deriv) hx hx₀
  refine ⟨F₁ x₀ / μ, F₂ x₀ / μ, fun x hx ↦ ?_⟩
  have hIoo_eq : EqOn u (fun y ↦ (F₁ x₀ / μ) * Real.cos (μ * y) + (F₂ x₀ / μ) * Real.sin (μ * y))
      (Ioo a b) := by
    intro y hy
    have h1 := hF₁_const y hy
    have h2 := hF₂_const y hy
    have hsc : Real.cos (μ * y) ^ 2 + Real.sin (μ * y) ^ 2 = 1 := Real.cos_sq_add_sin_sq (μ * y)
    have hμu : μ * u y = F₁ x₀ * Real.cos (μ * y) + F₂ x₀ * Real.sin (μ * y) := by
      dsimp only [F₁, F₂] at h1 h2
      have hsub := congr_arg₂ (· + ·) (congr_arg (· * Real.cos (μ * y)) h1)
        (congr_arg (· * Real.sin (μ * y)) h2)
      have hid : (μ * u y * Real.cos (μ * y) - deriv u y * Real.sin (μ * y)) * Real.cos (μ * y) +
          (μ * u y * Real.sin (μ * y) + deriv u y * Real.cos (μ * y)) * Real.sin (μ * y) =
          μ * u y * (Real.cos (μ * y) ^ 2 + Real.sin (μ * y) ^ 2) := by ring
      rw [hid, hsc, mul_one] at hsub
      linarith
    field_simp [hμ.ne']
    linarith
  have hcont_rhs : ContinuousOn
      (fun y ↦ (F₁ x₀ / μ) * Real.cos (μ * y) + (F₂ x₀ / μ) * Real.sin (μ * y)) (Icc a b) :=
    Continuous.continuousOn (by fun_prop)
  have hcl : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
  exact EqOn.of_subset_closure hIoo_eq hcont hcont_rhs Ioo_subset_Icc_self hcl hx

private lemma ode_second_order_hyp_on_Icc {v : ℝ → ℝ} {a b μ : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hcont : ContinuousOn v (Icc a b))
    (hdiff : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 v x ∧ iteratedDeriv 2 v x = μ ^ 2 * v x) :
    ∃ d₁ d₂ : ℝ, ∀ x ∈ Icc a b, v x = d₁ * Real.cosh (μ * x) + d₂ * Real.sinh (μ * x) := by
  have hd0 : ∀ x ∈ Ioo a b, HasDerivAt v (deriv v x) x := fun x hx ↦ by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      contDiffOn_Ioo_hasDerivAt_iteratedDeriv (fun y hy ↦ (hdiff y hy).1) (m := 0) (by norm_num)
        x hx
  have hd1 : ∀ x ∈ Ioo a b, HasDerivAt (deriv v) (μ ^ 2 * v x) x := fun x hx ↦ by
    have h1 := contDiffOn_Ioo_hasDerivAt_iteratedDeriv (fun y hy ↦ (hdiff y hy).1) (m := 1)
      (by norm_num) x hx
    rw [iteratedDeriv_one, show iteratedDeriv 2 v x = μ ^ 2 * v x from (hdiff x hx).2] at h1
    exact h1
  let G₁ : ℝ → ℝ := fun x ↦ Real.exp (-μ * x) * (deriv v x + μ * v x)
  let G₂ : ℝ → ℝ := fun x ↦ Real.exp (μ * x) * (deriv v x - μ * v x)
  have hG₁ : ∀ x ∈ Ioo a b, HasDerivAt G₁ 0 x := fun x hx ↦ by
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-μ * y)) (-μ * Real.exp (-μ * x)) x := by
      have h1 := (Real.hasDerivAt_exp (-μ * x)).comp x
        ((hasDerivAt_id x).const_mul (-μ) |>.congr_deriv (mul_one _))
      exact h1.congr_deriv (by ring)
    have hmul := hexp.mul ((hd1 x hx).add ((hd0 x hx).const_mul μ))
    refine hmul.congr_deriv ?_
    change -μ * Real.exp (-μ * x) * (deriv v x + μ * v x) +
      Real.exp (-μ * x) * (μ ^ 2 * v x + μ * deriv v x) = 0
    ring
  have hG₂ : ∀ x ∈ Ioo a b, HasDerivAt G₂ 0 x := fun x hx ↦ by
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (μ * y)) (μ * Real.exp (μ * x)) x := by
      have h1 := (Real.hasDerivAt_exp (μ * x)).comp x
        ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))
      exact h1.congr_deriv (by ring)
    have hmul := hexp.mul ((hd1 x hx).sub ((hd0 x hx).const_mul μ))
    refine hmul.congr_deriv ?_
    change μ * Real.exp (μ * x) * (deriv v x - μ * v x) +
      Real.exp (μ * x) * (μ ^ 2 * v x - μ * deriv v x) = 0
    ring
  let x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hG₁_const : ∀ x ∈ Ioo a b, G₁ x = G₁ x₀ := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hG₁ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hG₁ y hy).deriv) hx hx₀
  have hG₂_const : ∀ x ∈ Ioo a b, G₂ x = G₂ x₀ := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hG₂ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hG₂ y hy).deriv) hx hx₀
  let d₁ := (G₁ x₀ - G₂ x₀) / (2 * μ)
  let d₂ := (G₁ x₀ + G₂ x₀) / (2 * μ)
  refine ⟨d₁, d₂, fun x hx ↦ ?_⟩
  have hIoo_eq : EqOn v (fun y ↦ d₁ * Real.cosh (μ * y) + d₂ * Real.sinh (μ * y)) (Ioo a b) := by
    intro y hy
    have h1 : Real.exp (-μ * y) * (deriv v y + μ * v y) = G₁ x₀ := hG₁_const y hy
    have h2 : Real.exp (μ * y) * (deriv v y - μ * v y) = G₂ x₀ := hG₂_const y hy
    have hp1 : deriv v y + μ * v y = G₁ x₀ * Real.exp (μ * y) := by
      have hexp : Real.exp (μ * y) * Real.exp (-μ * y) = 1 := by
        rw [← Real.exp_add, show μ * y + -μ * y = 0 by ring, Real.exp_zero]
      calc deriv v y + μ * v y =
            (Real.exp (μ * y) * Real.exp (-μ * y)) * (deriv v y + μ * v y) := by
            rw [hexp, one_mul]
        _ = G₁ x₀ * Real.exp (μ * y) := by rw [mul_assoc, h1]; ring
    have hp2 : deriv v y - μ * v y = G₂ x₀ * Real.exp (-μ * y) := by
      have hexp : Real.exp (-μ * y) * Real.exp (μ * y) = 1 := by
        rw [← Real.exp_add, show -μ * y + μ * y = 0 by ring, Real.exp_zero]
      calc deriv v y - μ * v y =
            (Real.exp (-μ * y) * Real.exp (μ * y)) * (deriv v y - μ * v y) := by
            rw [hexp, one_mul]
        _ = G₂ x₀ * Real.exp (-μ * y) := by rw [mul_assoc, h2]; ring
    dsimp only
    rw [Real.cosh_eq, Real.sinh_eq]
    have h2μv : 2 * μ * v y = G₁ x₀ * Real.exp (μ * y) - G₂ x₀ * Real.exp (-μ * y) := by linarith
    have hneg_exp : Real.exp (-(μ * y)) = Real.exp (-μ * y) := by ring_nf
    rw [hneg_exp]
    dsimp only [d₁, d₂]
    field_simp [hμ.ne']
    calc v y * 2 ^ 2 * μ = 2 * (2 * μ * v y) := by ring
      _ = 2 * (G₁ x₀ * Real.exp (μ * y) - G₂ x₀ * Real.exp (-μ * y)) := by rw [h2μv]
      _ = (G₁ x₀ - G₂ x₀) * (Real.exp (μ * y) + Real.exp (-μ * y)) +
          (G₁ x₀ + G₂ x₀) * (Real.exp (μ * y) - Real.exp (-μ * y)) := by ring
      _ = (G₁ x₀ - G₂ x₀) * (Real.exp (μ * y) + Real.exp (-(μ * y))) +
          (G₁ x₀ + G₂ x₀) * (Real.exp (μ * y) - Real.exp (-(μ * y))) := by rw [hneg_exp]
  have hcont_rhs : ContinuousOn (fun y ↦ d₁ * Real.cosh (μ * y) + d₂ * Real.sinh (μ * y))
      (Icc a b) := Continuous.continuousOn (by fun_prop)
  have hcl : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
  exact EqOn.of_subset_closure hIoo_eq hcont hcont_rhs Ioo_subset_Icc_self hcl hx

private lemma ode_fourth_order_on_Icc {W : ℝ → ℝ} {a b μ : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hc2 : ContDiffOn ℝ 2 W (Icc a b))
    (hode : ∀ x ∈ Ioo a b, ContDiffAt ℝ 4 W x ∧ iteratedDeriv 4 W x = μ ^ 4 * W x) :
    ∃ A B C D : ℝ, ∀ x ∈ Icc a b,
      W x = A * Real.sin (μ * x) + B * Real.sinh (μ * x) +
        C * Real.cos (μ * x) + D * Real.cosh (μ * x) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  let u : ℝ → ℝ := fun x ↦ iteratedDerivWithin 2 W (Icc a b) x - μ ^ 2 * W x
  let v : ℝ → ℝ := fun x ↦ iteratedDerivWithin 2 W (Icc a b) x + μ ^ 2 * W x
  have hc_d2 : ContinuousOn (iteratedDerivWithin 2 W (Icc a b)) (Icc a b) :=
    hc2.continuousOn_iteratedDerivWithin le_rfl hU
  have hcont_u : ContinuousOn u (Icc a b) := hc_d2.sub (continuousOn_const.mul hc2.continuousOn)
  have hcont_v : ContinuousOn v (Icc a b) := hc_d2.add (continuousOn_const.mul hc2.continuousOn)
  have heq_Ioo : EqOn (iteratedDerivWithin 2 W (Icc a b)) (iteratedDeriv 2 W) (Ioo a b) :=
    fun x hx ↦ iteratedDerivWithin_eq_iteratedDeriv hU ((hode x hx).1.of_le (by norm_num))
      (Ioo_subset_Icc_self hx)
  have hc2_d2_Ioo : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 (iteratedDeriv 2 W) x := by
    intro x hx
    have h4 : ContDiffAt ℝ 4 W x := (hode x hx).1
    have h3 : ContDiffAt ℝ 3 (deriv W) x := h4.derivWithin (by norm_num)
    have h2 : ContDiffAt ℝ 2 (deriv (deriv W)) x := h3.derivWithin (by norm_num)
    rwa [show deriv (deriv W) = iteratedDeriv 2 W from by
      ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]] at h2
  have hd2_d2 : ∀ x, iteratedDeriv 2 (iteratedDeriv 2 W) x = iteratedDeriv 4 W x := fun x ↦ by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have hdiff_u : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 u x ∧ iteratedDeriv 2 u x = -μ ^ 2 * u x := by
    intro x hx
    have h4x := (hode x hx).1
    have hev : u =ᶠ[𝓝 x] (fun y ↦ iteratedDeriv 2 W y - μ ^ 2 * W y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; simp only [u, heq_Ioo hy]
    have hcu : ContDiffAt ℝ 2 u x :=
      ((hc2_d2_Ioo x hx).sub
        (contDiffAt_const.mul (h4x.of_le (by norm_num)))).congr_of_eventuallyEq hev
    have hd2_u : iteratedDeriv 2 u x = -μ ^ 2 * u x := by
      rw [hev.iteratedDeriv_eq 2]
      change iteratedDeriv 2 (iteratedDeriv 2 W - fun y ↦ μ ^ 2 * W y) x = -μ ^ 2 * u x
      have hmul_cd : ContDiffAt ℝ 2 (fun y ↦ μ ^ 2 * W y) x :=
        contDiffAt_const.mul (h4x.of_le (by norm_num))
      rw [iteratedDeriv_sub (hc2_d2_Ioo x hx) hmul_cd,
        show iteratedDeriv 2 (fun y ↦ μ ^ 2 * W y) x = μ ^ 2 * iteratedDeriv 2 W x from
          iteratedDeriv_const_mul (h4x.of_le (by norm_num)) (c := μ ^ 2),
        hd2_d2 x, (hode x hx).2]
      simp only [u, heq_Ioo hx]; ring
    exact ⟨hcu, hd2_u⟩
  have hdiff_v : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 v x ∧ iteratedDeriv 2 v x = μ ^ 2 * v x := by
    intro x hx
    have h4x := (hode x hx).1
    have hev : v =ᶠ[𝓝 x] (fun y ↦ iteratedDeriv 2 W y + μ ^ 2 * W y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; simp only [v, heq_Ioo hy]
    have hcv : ContDiffAt ℝ 2 v x :=
      ((hc2_d2_Ioo x hx).add
        (contDiffAt_const.mul (h4x.of_le (by norm_num)))).congr_of_eventuallyEq hev
    have hd2_v : iteratedDeriv 2 v x = μ ^ 2 * v x := by
      rw [hev.iteratedDeriv_eq 2]
      change iteratedDeriv 2 (iteratedDeriv 2 W + fun y ↦ μ ^ 2 * W y) x = μ ^ 2 * v x
      have hmul_cd : ContDiffAt ℝ 2 (fun y ↦ μ ^ 2 * W y) x :=
        contDiffAt_const.mul (h4x.of_le (by norm_num))
      rw [iteratedDeriv_add (hc2_d2_Ioo x hx) hmul_cd,
        show iteratedDeriv 2 (fun y ↦ μ ^ 2 * W y) x = μ ^ 2 * iteratedDeriv 2 W x from
          iteratedDeriv_const_mul (h4x.of_le (by norm_num)) (c := μ ^ 2),
        hd2_d2 x, (hode x hx).2]
      simp only [v, heq_Ioo hx]; ring
    exact ⟨hcv, hd2_v⟩
  obtain ⟨c₁, c₂, hu⟩ := ode_second_order_trig_on_Icc hab hμ hcont_u hdiff_u
  obtain ⟨d₁, d₂, hv⟩ := ode_second_order_hyp_on_Icc hab hμ hcont_v hdiff_v
  refine ⟨-c₂ / (2 * μ ^ 2), d₂ / (2 * μ ^ 2), -c₁ / (2 * μ ^ 2), d₁ / (2 * μ ^ 2), fun x hx ↦ ?_⟩
  have hsum : 2 * μ ^ 2 * W x = v x - u x := by simp only [u, v]; ring
  rw [hu x hx, hv x hx] at hsum
  field_simp [hμ.ne']
  linarith

private lemma iteratedDerivWithin_subset_Icc {f : ℝ → ℝ} {a b c d : ℝ} {x : ℝ}
    (hab : a < b) (hac : c ≤ a) (hbd : b ≤ d) (hc2 : ContDiffOn ℝ 2 f (Icc c d))
    (hx : x ∈ Icc a b) :
    iteratedDerivWithin 2 f (Icc a b) x = iteratedDerivWithin 2 f (Icc c d) x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Icc_subset_Icc hac hbd) (uniqueDiffOn_Icc hab)
      (uniqueDiffOn_Icc (lt_of_le_of_lt hac (lt_of_lt_of_le hab hbd))) hc2 hx]

lemma beamEigenfunction_representation (p : BeamParams) {ω : ℝ} (hω : 0 < ω)
    {W : ℝ → ℝ} (hW : IsBeamEigenfunction p ω W) :
    ∃ A₁ B₁ A₂ B₂ : ℝ,
      EqOn W (leftBeamBasis (beamMu p ω) A₁ B₁) (Icc 0 p.l0) ∧
      EqOn W (rightBeamBasis (beamMu p ω) p.l A₂ B₂) (Icc p.l0 p.l) ∧
      leftBeamBasis (beamMu p ω) A₁ B₁ p.l0 = rightBeamBasis (beamMu p ω) p.l A₂ B₂ p.l0 ∧
      deriv (leftBeamBasis (beamMu p ω) A₁ B₁) p.l0 =
        deriv (rightBeamBasis (beamMu p ω) p.l A₂ B₂) p.l0 ∧
      iteratedDeriv 2 (leftBeamBasis (beamMu p ω) A₁ B₁) p.l0 =
        iteratedDeriv 2 (rightBeamBasis (beamMu p ω) p.l A₂ B₂) p.l0 ∧
      iteratedDeriv 3 (leftBeamBasis (beamMu p ω) A₁ B₁) p.l0 -
        iteratedDeriv 3 (rightBeamBasis (beamMu p ω) p.l A₂ B₂) p.l0 =
        ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0 := by
  let μ := beamMu p ω
  have hμ_pos : 0 < μ := beamMu_pos p hω
  have hμ4 : μ ^ 4 = ω ^ 2 * (p.rho / (p.E * p.I)) := beamMu_pow_four p hω
  rcases hW with ⟨hc2, h0, hl, hd20, hd2l, hode, dL, dR, hdL, hdR, hjump⟩
  have hU_full : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
  have hU_L : UniqueDiffOn ℝ (Icc 0 p.l0) := uniqueDiffOn_Icc p.l0_pos
  have hsubL : Icc 0 p.l0 ⊆ Icc 0 p.l := Icc_subset_Icc_right p.l0_lt_l.le
  obtain ⟨A₁, B₁, C₁, D₁, hL⟩ := ode_fourth_order_on_Icc p.l0_pos hμ_pos (hc2.mono hsubL)
    (fun x hx ↦ by
      have hx' := hode x ⟨hx.1, hx.2.trans p.l0_lt_l⟩ hx.2.ne
      exact ⟨hx'.1, by rw [hx'.2, hμ4]⟩)
  let V : ℝ → ℝ := fun x ↦ W (p.l - x)
  have hc2V : ContDiffOn ℝ 2 V (Icc 0 (p.l - p.l0)) :=
    hc2.comp (contDiff_const.sub contDiff_id).contDiffOn fun x hx ↦
      ⟨by linarith [hx.2, p.l0_pos], by linarith [hx.1]⟩
  have hodeV : ∀ x ∈ Ioo 0 (p.l - p.l0),
      ContDiffAt ℝ 4 V x ∧ iteratedDeriv 4 V x = μ ^ 4 * V x := by
    intro x hx
    have hx1 : 0 < x := hx.1
    have hx2 : x < p.l - p.l0 := hx.2
    have hy : p.l - x ∈ Ioo 0 p.l := ⟨by linarith [p.l0_pos], by linarith⟩
    have hne : p.l - x ≠ p.l0 := by linarith
    obtain ⟨hc4y, h4y⟩ := hode (p.l - x) hy hne
    refine ⟨hc4y.comp x (contDiff_const.sub contDiff_id).contDiffAt, ?_⟩
    have hev_V : ∀ m : ℕ, m ≤ 4 → ∀ z ∈ Ioo 0 (p.l - p.l0),
        iteratedDeriv m V z = (-1 : ℝ) ^ m * iteratedDeriv m W (p.l - z) := by
      intro m hm
      induction m with
      | zero => simp [V]
      | succ m ih =>
        intro z hz
        have hz1 : 0 < z := hz.1
        have hz2 : z < p.l - p.l0 := hz.2
        have hev : iteratedDeriv m V =ᶠ[𝓝 z]
            fun t ↦ (-1 : ℝ) ^ m * iteratedDeriv m W (p.l - t) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) (ih (Nat.le_of_succ_le hm))
        rw [iteratedDeriv_succ, hev.deriv_eq]
        have hzm : p.l - z ∈ Ioo 0 p.l := ⟨by linarith [p.l0_pos], by linarith⟩
        have hc4z : ContDiffAt ℝ 4 W (p.l - z) := (hode (p.l - z) hzm (by linarith)).1
        have hdiff_W : DifferentiableAt ℝ (iteratedDeriv m W) (p.l - z) := by
          obtain ⟨u, hu_nhds, hu_cd⟩ := hc4z.contDiffOn le_rfl (by simp)
          have hm4 : m < 4 := Nat.lt_of_succ_le hm
          have hm_lt : (m : WithTop ℕ∞) < 4 := Nat.cast_lt.mpr hm4
          obtain ⟨t, ht_sub, ht_open, htz⟩ := mem_nhds_iff.mp hu_nhds
          have hd_on : DifferentiableOn ℝ (iteratedDerivWithin m W t) t :=
            (hu_cd.mono ht_sub).differentiableOn_iteratedDerivWithin hm_lt ht_open.uniqueDiffOn
          exact (hd_on.congr (iteratedDerivWithin_of_isOpen ht_open).symm).differentiableAt
            (ht_open.mem_nhds htz)
        have hd_W : HasDerivAt (iteratedDeriv m W)
            (iteratedDeriv (m + 1) W (p.l - z)) (p.l - z) := by
          rw [iteratedDeriv_succ]; exact hdiff_W.hasDerivAt
        have hcomp := (hd_W.comp z ((hasDerivAt_id z).const_sub p.l)).const_mul ((-1 : ℝ) ^ m)
        have hd_neg : deriv (fun t ↦ (-1 : ℝ) ^ m * iteratedDeriv m W (p.l - t)) z =
            (-1 : ℝ) ^ m * (iteratedDeriv (m + 1) W (p.l - z) * -1) := hcomp.deriv
        rw [hd_neg, pow_succ]; ring
    rw [hev_V 4 le_rfl x hx]; simp only [V]; rw [h4y, hμ4]; ring
  obtain ⟨A₂, B₂, C₂, D₂, hR⟩ := ode_fourth_order_on_Icc p.l_sub_l0_pos hμ_pos hc2V hodeV
  have hbasis_d2_0 : ∀ A B C D : ℝ,
      iteratedDeriv 2 (fun x ↦ A * Real.sin (μ * x) + B * Real.sinh (μ * x) +
        C * Real.cos (μ * x) + D * Real.cosh (μ * x)) 0 = μ ^ 2 * (-C + D) := by
    intro A B C D
    have hL_eq : (fun x ↦ A * Real.sin (μ * x) + B * Real.sinh (μ * x) +
        C * Real.cos (μ * x) + D * Real.cosh (μ * x)) =
        fun x ↦ leftBeamBasis μ A B x + (C * Real.cos (μ * x) + D * Real.cosh (μ * x)) := by
      ext x; simp only [leftBeamBasis_apply]; ring
    have hc_trig : ContDiff ℝ ⊤ (fun x : ℝ ↦ C * Real.cos (μ * x) + D * Real.cosh (μ * x)) := by
      fun_prop
    rw [hL_eq]
    change iteratedDeriv 2 (leftBeamBasis μ A B +
        fun x ↦ C * Real.cos (μ * x) + D * Real.cosh (μ * x)) 0 = μ ^ 2 * (-C + D)
    rw [iteratedDeriv_add ((contDiff_leftBeamBasis μ A B).of_le le_top).contDiffAt
      (hc_trig.of_le le_top).contDiffAt, iteratedDeriv_two_leftBeamBasis, mul_zero,
      Real.sin_zero, Real.sinh_zero]
    have hd1 : deriv (fun x : ℝ ↦ C * Real.cos (μ * x) + D * Real.cosh (μ * x)) =
        fun x ↦ μ * (-C * Real.sin (μ * x) + D * Real.sinh (μ * x)) := by
      ext x
      have hcos := ((Real.hasDerivAt_cos (μ * x)).comp x
        ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).const_mul C
      have hcosh := ((Real.hasDerivAt_cosh (μ * x)).comp x
        ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).const_mul D
      exact (hcos.add hcosh).deriv.trans (by ring)
    have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ C * Real.cos (μ * x) + D * Real.cosh (μ * x)) 0 =
        μ ^ 2 * (-C + D) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      have hsin := ((Real.hasDerivAt_sin (μ * 0)).comp 0
        ((hasDerivAt_id 0).const_mul μ |>.congr_deriv (mul_one _))).const_mul (-C)
      have hsinh := ((Real.hasDerivAt_sinh (μ * 0)).comp 0
        ((hasDerivAt_id 0).const_mul μ |>.congr_deriv (mul_one _))).const_mul D
      exact (((hsin.add hsinh).const_mul μ).congr_deriv (by simp; ring)).deriv
    rw [hd2]; ring
  have hC1D1 : C₁ = 0 ∧ D₁ = 0 := by
    have h0L := hL 0 ⟨le_rfl, p.l0_pos.le⟩
    rw [h0, mul_zero, Real.sin_zero, Real.sinh_zero, Real.cos_zero, Real.cosh_zero,
      mul_zero, mul_zero, zero_add, zero_add, mul_one, mul_one] at h0L
    have hc_fL : ContDiff ℝ ⊤ (fun x ↦ A₁ * Real.sin (μ * x) + B₁ * Real.sinh (μ * x) +
        C₁ * Real.cos (μ * x) + D₁ * Real.cosh (μ * x)) := by fun_prop
    have hd2_eq : iteratedDerivWithin 2 W (Icc 0 p.l) 0 = μ ^ 2 * (-C₁ + D₁) := by
      rw [← iteratedDerivWithin_subset_Icc p.l0_pos le_rfl p.l0_lt_l.le hc2 ⟨le_rfl, p.l0_pos.le⟩,
        iteratedDerivWithin_congr hL ⟨le_rfl, p.l0_pos.le⟩,
        iteratedDerivWithin_eq_iteratedDeriv hU_L (hc_fL.of_le le_top).contDiffAt
          ⟨le_rfl, p.l0_pos.le⟩, hbasis_d2_0]
    rw [hd20] at hd2_eq
    have hdiff : -C₁ + D₁ = 0 :=
      (mul_eq_zero.mp hd2_eq.symm).resolve_left (pow_ne_zero 2 hμ_pos.ne')
    exact ⟨by linarith, by linarith⟩
  have hC2D2 : C₂ = 0 ∧ D₂ = 0 := by
    have h0R := hR 0 ⟨le_rfl, p.l_sub_l0_pos.le⟩
    simp only [V, sub_zero, hl, mul_zero, Real.sin_zero, Real.sinh_zero, Real.cos_zero,
      Real.cosh_zero, mul_zero, zero_add, mul_one] at h0R
    have hU_V : UniqueDiffOn ℝ (Icc 0 (p.l - p.l0)) := uniqueDiffOn_Icc p.l_sub_l0_pos
    have hd2_V_at0 : iteratedDerivWithin 2 V (Icc 0 (p.l - p.l0)) 0 =
        iteratedDerivWithin 2 W (Icc 0 p.l) p.l := by
      have hIoo_V : EqOn (iteratedDerivWithin 2 V (Icc 0 (p.l - p.l0)))
          (fun x ↦ iteratedDerivWithin 2 W (Icc 0 p.l) (p.l - x)) (Ioo 0 (p.l - p.l0)) := by
        intro x hx
        have hx1 : 0 < x := hx.1
        have hx2 : x < p.l - p.l0 := hx.2
        have hy : p.l - x ∈ Ioo 0 p.l := ⟨by linarith [p.l0_pos], by linarith⟩
        have h4y := (hode (p.l - x) hy (by linarith)).1
        have hV4 := (hodeV x hx).1
        dsimp only
        rw [iteratedDerivWithin_eq_iteratedDeriv hU_V (hV4.of_le (by norm_num))
          (Ioo_subset_Icc_self hx),
          iteratedDerivWithin_eq_iteratedDeriv hU_full (h4y.of_le (by norm_num))
          (Ioo_subset_Icc_self hy)]
        have hev1 : deriv V =ᶠ[𝓝 x] fun t ↦ -deriv W (p.l - t) := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
          have ht1 : 0 < t := ht.1
          have ht2 : t < p.l - p.l0 := ht.2
          have htm : p.l - t ∈ Ioo 0 p.l := ⟨by linarith [p.l0_pos], by linarith⟩
          have hdw := ((hode (p.l - t) htm (by linarith)).1.differentiableAt
            (by norm_num)).hasDerivAt
          exact (hdw.comp t ((hasDerivAt_id t).const_sub p.l)).deriv.trans (by ring)
        rw [iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq]
        have hdW1 : DifferentiableAt ℝ (deriv W) (p.l - x) := by
          obtain ⟨u, hu_n, hu_cd⟩ := h4y.contDiffOn le_rfl (by simp)
          obtain ⟨t, ht_sub, ht_o, htx⟩ := mem_nhds_iff.mp hu_n
          have hd_on : DifferentiableOn ℝ (iteratedDerivWithin 1 W t) t :=
            (hu_cd.mono ht_sub).differentiableOn_iteratedDerivWithin (by norm_num) ht_o.uniqueDiffOn
          have heq1 : EqOn (iteratedDerivWithin 1 W t) (deriv W) t := fun y hy ↦ by
            rw [iteratedDerivWithin_one, derivWithin_of_isOpen ht_o hy]
          exact (hd_on.congr heq1.symm).differentiableAt (ht_o.mem_nhds htx)
        have hneg_comp : HasDerivAt (fun t ↦ -deriv W (p.l - t))
            (iteratedDeriv 2 W (p.l - x)) x := by
          have hc := (hdW1.hasDerivAt.comp x ((hasDerivAt_id x).const_sub p.l)).neg
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact hc.congr_deriv (by ring)
        exact hneg_comp.deriv
      have hV_eq := EqOn.of_subset_closure hIoo_V
        (hc2V.continuousOn_iteratedDerivWithin le_rfl hU_V)
        ((hc2.continuousOn_iteratedDerivWithin le_rfl hU_full).comp
          (continuous_const.sub continuous_id).continuousOn fun x hx ↦
            ⟨by linarith [hx.2, p.l0_pos], by linarith [hx.1]⟩)
        Ioo_subset_Icc_self (by rw [closure_Ioo p.l_sub_l0_pos.ne])
      simpa using hV_eq ⟨le_rfl, p.l_sub_l0_pos.le⟩
    have hc_fR : ContDiff ℝ ⊤ (fun x ↦ A₂ * Real.sin (μ * x) + B₂ * Real.sinh (μ * x) +
        C₂ * Real.cos (μ * x) + D₂ * Real.cosh (μ * x)) := by fun_prop
    have hd2_V_rhs : iteratedDerivWithin 2 V (Icc 0 (p.l - p.l0)) 0 = μ ^ 2 * (-C₂ + D₂) := by
      rw [iteratedDerivWithin_congr hR ⟨le_rfl, p.l_sub_l0_pos.le⟩,
        iteratedDerivWithin_eq_iteratedDeriv hU_V (hc_fR.of_le le_top).contDiffAt
          ⟨le_rfl, p.l_sub_l0_pos.le⟩, hbasis_d2_0]
    rw [hd2_V_at0, hd2l] at hd2_V_rhs
    have hdiff : -C₂ + D₂ = 0 := (mul_eq_zero.mp hd2_V_rhs.symm).resolve_left
      (pow_ne_zero 2 hμ_pos.ne')
    exact ⟨by linarith, by linarith⟩
  have heqL : EqOn W (leftBeamBasis μ A₁ B₁) (Icc 0 p.l0) := fun x hx ↦ by
    rw [hL x hx, hC1D1.1, hC1D1.2]; simp [leftBeamBasis_apply]
  have heqR : EqOn W (rightBeamBasis μ p.l A₂ B₂) (Icc p.l0 p.l) := fun x hx ↦ by
    have hR_val := hR (p.l - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [V, sub_sub_cancel] at hR_val
    rw [hR_val, hC2D2.1, hC2D2.2]; simp [rightBeamBasis_apply]
  have hm0 : leftBeamBasis μ A₁ B₁ p.l0 = rightBeamBasis μ p.l A₂ B₂ p.l0 := by
    rw [← heqL ⟨p.l0_pos.le, le_rfl⟩, ← heqR ⟨le_rfl, p.l0_lt_l.le⟩]
  have hU_R : UniqueDiffOn ℝ (Icc p.l0 p.l) := uniqueDiffOn_Icc p.l0_lt_l
  have hm1 : deriv (leftBeamBasis μ A₁ B₁) p.l0 = deriv (rightBeamBasis μ p.l A₂ B₂) p.l0 := by
    have hdaW := ((hc2 p.l0 p.l0_mem_Icc).differentiableWithinAt (by norm_num)).hasDerivWithinAt
    have hL_w : HasDerivWithinAt W (deriv (leftBeamBasis μ A₁ B₁) p.l0) (Icc 0 p.l0) p.l0 :=
      ((contDiff_leftBeamBasis μ A₁ B₁).differentiable (by norm_num)
        p.l0).hasDerivAt.hasDerivWithinAt.congr (fun _ hy ↦ heqL hy) (heqL ⟨p.l0_pos.le, le_rfl⟩)
    have hR_w : HasDerivWithinAt W (deriv (rightBeamBasis μ p.l A₂ B₂) p.l0) (Icc p.l0 p.l) p.l0 :=
      ((contDiff_rightBeamBasis μ p.l A₂ B₂).differentiable (by norm_num)
        p.l0).hasDerivAt.hasDerivWithinAt.congr (fun _ hy ↦ heqR hy) (heqR ⟨le_rfl, p.l0_lt_l.le⟩)
    have hL_eq : deriv (leftBeamBasis μ A₁ B₁) p.l0 = derivWithin W (Icc 0 p.l) p.l0 :=
      (hL_w.derivWithin (hU_L p.l0 ⟨p.l0_pos.le, le_rfl⟩)).symm.trans
        ((hdaW.mono hsubL).derivWithin (hU_L p.l0 ⟨p.l0_pos.le, le_rfl⟩))
    have hR_eq : deriv (rightBeamBasis μ p.l A₂ B₂) p.l0 = derivWithin W (Icc 0 p.l) p.l0 :=
      (hR_w.derivWithin (hU_R p.l0 ⟨le_rfl, p.l0_lt_l.le⟩)).symm.trans
        ((hdaW.mono (Icc_subset_Icc_left p.l0_pos.le)).derivWithin
          (hU_R p.l0 ⟨le_rfl, p.l0_lt_l.le⟩))
    exact hL_eq.trans hR_eq.symm
  have hm2 : iteratedDeriv 2 (leftBeamBasis μ A₁ B₁) p.l0 =
      iteratedDeriv 2 (rightBeamBasis μ p.l A₂ B₂) p.l0 := by
    have h1 := (iteratedDerivWithin_subset_Icc p.l0_pos le_rfl p.l0_lt_l.le hc2
      ⟨p.l0_pos.le, le_rfl⟩).symm
    have h2 := (iteratedDerivWithin_subset_Icc p.l0_lt_l p.l0_pos.le le_rfl hc2
      ⟨le_rfl, p.l0_lt_l.le⟩).symm
    have hL2 : iteratedDerivWithin 2 W (Icc 0 p.l0) p.l0 =
        iteratedDeriv 2 (leftBeamBasis μ A₁ B₁) p.l0 := by
      rw [iteratedDerivWithin_congr heqL ⟨p.l0_pos.le, le_rfl⟩,
        iteratedDerivWithin_eq_iteratedDeriv hU_L
          ((contDiff_leftBeamBasis μ A₁ B₁).of_le le_top).contDiffAt
          ⟨p.l0_pos.le, le_rfl⟩]
    have hR2 : iteratedDerivWithin 2 W (Icc p.l0 p.l) p.l0 =
        iteratedDeriv 2 (rightBeamBasis μ p.l A₂ B₂) p.l0 := by
      rw [iteratedDerivWithin_congr heqR ⟨le_rfl, p.l0_lt_l.le⟩,
        iteratedDerivWithin_eq_iteratedDeriv hU_R
          ((contDiff_rightBeamBasis μ p.l A₂ B₂).of_le le_top).contDiffAt
          ⟨le_rfl, p.l0_lt_l.le⟩]
    exact hL2.symm.trans (h1.symm.trans (h2.trans hR2))
  have hd3L_eq : dL = iteratedDeriv 3 (leftBeamBasis μ A₁ B₁) p.l0 := by
    have hev : iteratedDeriv 3 W =ᶠ[𝓝[<] p.l0] iteratedDeriv 3 (leftBeamBasis μ A₁ B₁) := by
      filter_upwards [Ioo_mem_nhdsLT p.l0_pos] with x hx
      exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
        heqL (Ioo_subset_Icc_self hy)).iteratedDeriv_eq 3
    have hcont3 :=
      (contDiff_leftBeamBasis μ A₁ B₁).continuous_iteratedDeriv 3 le_top
    exact tendsto_nhds_unique (hdL.congr' hev)
      (hcont3.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hd3R_eq : dR = iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂) p.l0 := by
    have hev : iteratedDeriv 3 W =ᶠ[𝓝[>] p.l0] iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂) := by
      filter_upwards [Ioo_mem_nhdsGT p.l0_lt_l] with x hx
      exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
        heqR (Ioo_subset_Icc_self hy)).iteratedDeriv_eq 3
    have hcont3 :=
      (contDiff_rightBeamBasis μ p.l A₂ B₂).continuous_iteratedDeriv 3 le_top
    exact tendsto_nhds_unique (hdR.congr' hev)
      (hcont3.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨A₁, B₁, A₂, B₂, heqL, heqR, hm0, hm1, hm2, ?_⟩
  rw [← hd3L_eq, ← hd3R_eq, hjump]

private lemma beamCharDet_eq_zero_of_exists_nonzero_eigenfunction (p : BeamParams)
    {ω : ℝ} (hω : 0 < ω) {W : ℝ → ℝ} (hW : IsBeamEigenfunction p ω W)
    (hW_ne : ∃ x ∈ Icc 0 p.l, W x ≠ 0) :
    beamCharDet p ω = 0 := by
  let μ := beamMu p ω
  have hμ_pos : 0 < μ := beamMu_pos p hω
  obtain ⟨A₁, B₁, A₂, B₂, heqL, heqR, hm0, hm1, hm2, hjump⟩ :=
    beamEigenfunction_representation p hω hW
  let a := μ * p.l0; let b := μ * (p.l - p.l0)
  let S₁ := Real.sin a; let C₁ := Real.cos a
  let SH₁ := Real.sinh a; let CH₁ := Real.cosh a
  let S₂ := Real.sin b; let C₂ := Real.cos b
  let SH₂ := Real.sinh b; let CH₂ := Real.cosh b
  have hSH₁_pos : 0 < SH₁ := Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l0_pos)
  have hSH₂_pos : 0 < SH₂ := Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l_sub_l0_pos)
  have hm0' : A₁ * S₁ + B₁ * SH₁ = A₂ * S₂ + B₂ * SH₂ := by
    simpa only [leftBeamBasis_apply, rightBeamBasis_apply, a, b, S₁, SH₁, S₂, SH₂] using hm0
  have hm2' : -A₁ * S₁ + B₁ * SH₁ = -A₂ * S₂ + B₂ * SH₂ := by
    rw [iteratedDeriv_two_leftBeamBasis, iteratedDeriv_two_rightBeamBasis] at hm2
    exact mul_left_cancel₀ (pow_ne_zero 2 hμ_pos.ne') hm2
  have hAS : A₁ * S₁ = A₂ * S₂ := by linarith
  have hBSH : B₁ * SH₁ = B₂ * SH₂ := by linarith
  have hm1' : A₁ * C₁ + A₂ * C₂ + B₁ * CH₁ + B₂ * CH₂ = 0 := by
    rw [deriv_leftBeamBasis, deriv_rightBeamBasis] at hm1
    refine mul_left_cancel₀ hμ_pos.ne' ?_
    change μ * (A₁ * Real.cos a + A₂ * Real.cos b + B₁ * Real.cosh a + B₂ * Real.cosh b) = μ * 0
    have hm1_val : μ * (A₁ * Real.cos a + B₁ * Real.cosh a) =
        -μ * (A₂ * Real.cos b + B₂ * Real.cosh b) := hm1
    linarith [hm1_val]
  have hWl0 : W p.l0 = A₁ * S₁ + B₁ * SH₁ := by
    rw [heqL ⟨p.l0_pos.le, le_rfl⟩]; rfl
  let α := (p.kappa - ω ^ 2 * p.m) / (p.E * p.I)
  have hjump' : 2 * μ ^ 3 * (B₁ * CH₁ + B₂ * CH₂) = α * (A₁ * S₁ + B₁ * SH₁) := by
    rw [iteratedDeriv_three_leftBeamBasis, iteratedDeriv_three_rightBeamBasis, hWl0] at hjump
    have hm1_mul : μ ^ 3 * (A₁ * C₁ + A₂ * C₂ + B₁ * CH₁ + B₂ * CH₂) = 0 := by
      rw [hm1', mul_zero]
    calc 2 * μ ^ 3 * (B₁ * CH₁ + B₂ * CH₂)
        = (μ ^ 3 * (-A₁ * C₁ + B₁ * CH₁) - μ ^ 3 * (A₂ * C₂ - B₂ * CH₂)) +
            μ ^ 3 * (A₁ * C₁ + A₂ * C₂ + B₁ * CH₁ + B₂ * CH₂) := by ring
      _ = α * (A₁ * S₁ + B₁ * SH₁) + 0 := by rw [← hjump, hm1_mul]
      _ = α * (A₁ * S₁ + B₁ * SH₁) := add_zero _
  let kB : ℝ := B₁ / SH₂
  have hB₁_eq : B₁ = kB * SH₂ := by dsimp only [kB]; field_simp [hSH₂_pos.ne']
  have hB₂_eq : B₂ = kB * SH₁ := by
    dsimp only [kB]; field_simp [hSH₁_pos.ne', hSH₂_pos.ne']; linarith [hBSH]
  have hab_add : a + b = μ * p.l := by simp only [a, b]; ring
  have hsin_l : Real.sin (μ * p.l) = S₁ * C₂ + C₁ * S₂ := by rw [← hab_add, Real.sin_add]
  have hsinh_l : Real.sinh (μ * p.l) = SH₁ * CH₂ + CH₁ * SH₂ := by rw [← hab_add, Real.sinh_add]
  have hB_sum_CH : B₁ * CH₁ + B₂ * CH₂ = kB * Real.sinh (μ * p.l) := by
    rw [hB₁_eq, hB₂_eq, hsinh_l]; ring
  have hA₁_sin : A₁ * Real.sin (μ * p.l) = -kB * Real.sinh (μ * p.l) * S₂ := by
    rw [hsin_l]
    have hcalc : A₁ * (S₁ * C₂ + C₁ * S₂) = -(B₁ * CH₁ + B₂ * CH₂) * S₂ := by
      calc A₁ * (S₁ * C₂ + C₁ * S₂) = (A₁ * S₁) * C₂ + (A₁ * C₁) * S₂ := by ring
        _ = (A₂ * S₂) * C₂ + (-A₂ * C₂ - (B₁ * CH₁ + B₂ * CH₂)) * S₂ := by
            rw [hAS, show A₁ * C₁ = -A₂ * C₂ - (B₁ * CH₁ + B₂ * CH₂) by linarith [hm1']]
        _ = -(B₁ * CH₁ + B₂ * CH₂) * S₂ := by ring
    rw [hcalc, hB_sum_CH]; ring
  have hA₂_sin : A₂ * Real.sin (μ * p.l) = -kB * Real.sinh (μ * p.l) * S₁ := by
    rw [hsin_l]
    have hcalc : A₂ * (S₁ * C₂ + C₁ * S₂) = -(B₁ * CH₁ + B₂ * CH₂) * S₁ := by
      calc A₂ * (S₁ * C₂ + C₁ * S₂) = (A₂ * S₂) * C₁ + (A₂ * C₂) * S₁ := by ring
        _ = (A₁ * S₁) * C₁ + (-A₁ * C₁ - (B₁ * CH₁ + B₂ * CH₂)) * S₁ := by
            rw [← hAS, show A₂ * C₂ = -A₁ * C₁ - (B₁ * CH₁ + B₂ * CH₂) by linarith [hm1']]
        _ = -(B₁ * CH₁ + B₂ * CH₂) * S₁ := by ring
    rw [hcalc, hB_sum_CH]; ring
  have hkB_det : kB * ((-2 * μ ^ 5) * beamCharDet p ω) = 0 := by
    rw [beamCharDet_mul_eq p hω]
    have hmul : (2 * μ ^ 3 * (kB * Real.sinh (μ * p.l))) * Real.sin (μ * p.l) =
        α * ((A₁ * Real.sin (μ * p.l)) * S₁ + (kB * SH₁ * SH₂) * Real.sin (μ * p.l)) := by
      rw [← hB_sum_CH]
      have h1 := congr_arg (· * Real.sin (μ * p.l)) hjump'
      have hB1_SH1 : B₁ * SH₁ = kB * SH₁ * SH₂ := by rw [hB₁_eq]; ring
      rw [hB1_SH1] at h1
      linarith [h1]
    rw [hA₁_sin] at hmul
    change kB * (2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) +
      α * (S₁ * S₂ * Real.sinh (μ * p.l) - SH₁ * SH₂ * Real.sin (μ * p.l))) = 0
    linarith [hmul]
  have hcoeff_ne : A₁ ≠ 0 ∨ B₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₂ ≠ 0 := by
    by_contra h0
    push Not at h0
    rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨x, hx, hWx⟩ := hW_ne
    rcases le_or_gt x p.l0 with hle | hgt
    · have h1 := heqL ⟨hx.1, hle⟩
      simp only [leftBeamBasis_apply, zero_mul, add_zero] at h1
      exact hWx h1
    · have h1 := heqR ⟨hgt.le, hx.2⟩
      simp only [rightBeamBasis_apply, zero_mul, add_zero] at h1
      exact hWx h1
  by_cases hkB0 : kB = 0
  · have hB0 : B₁ = 0 ∧ B₂ = 0 := by rw [hB₁_eq, hB₂_eq, hkB0, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩
    have hA_ne : A₁ ≠ 0 ∨ A₂ ≠ 0 := by
      rcases hcoeff_ne with h | h | h | h
      · exact Or.inl h
      · exact False.elim (h hB0.1)
      · exact Or.inr h
      · exact False.elim (h hB0.2)
    have hsin_l0 : Real.sin (μ * p.l) = 0 := by
      rw [hkB0] at hA₁_sin hA₂_sin
      simp only [neg_zero, zero_mul] at hA₁_sin hA₂_sin
      rcases hA_ne with h1 | h2
      · exact (mul_eq_zero.mp hA₁_sin).resolve_left h1
      · exact (mul_eq_zero.mp hA₂_sin).resolve_left h2
    have hα_or : α = 0 ∨ A₁ * S₁ = 0 := by
      rw [hB0.1, hB0.2] at hjump'
      simp only [zero_mul, add_zero, mul_zero] at hjump'
      exact mul_eq_zero.mp hjump'.symm
    have hzero_mul : (-2 * μ ^ 5) * beamCharDet p ω = 0 := by
      rw [beamCharDet_mul_eq p hω]
      change 2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) +
        α * (S₁ * S₂ * Real.sinh (μ * p.l) - SH₁ * SH₂ * Real.sin (μ * p.l)) = 0
      rcases hα_or with hα0 | hAS0
      · rw [hsin_l0, hα0]; ring
      · have hS_both : S₁ = 0 ∧ S₂ = 0 := by
          have hAS2 : A₂ * S₂ = 0 := by linarith
          have hAC : A₁ * C₁ + A₂ * C₂ = 0 := by rw [hB0.1, hB0.2] at hm1'; linarith
          by_cases hS₁ : S₁ = 0
          · refine ⟨hS₁, ?_⟩
            by_contra hS₂
            have hA₂0 : A₂ = 0 := (mul_eq_zero.mp hAS2).resolve_right hS₂
            rw [hA₂0, zero_mul, add_zero] at hAC
            have hC₁_sq : C₁ ^ 2 = 1 := by
              have hsc := Real.sin_sq_add_cos_sq a; change S₁ ^ 2 + C₁ ^ 2 = 1 at hsc
              rw [hS₁] at hsc; linarith
            have hA₁0 : A₁ = 0 := by
              have hmul := congr_arg (· * C₁) hAC
              rw [mul_assoc, ← sq, hC₁_sq, mul_one, zero_mul] at hmul; exact hmul
            rcases hA_ne with h | h <;> contradiction
          · have hA₁0 : A₁ = 0 := (mul_eq_zero.mp hAS0).resolve_right hS₁
            rw [hA₁0, zero_mul, zero_add] at hAC
            by_cases hS₂ : S₂ = 0
            · have hC₂_sq : C₂ ^ 2 = 1 := by
                have hsc := Real.sin_sq_add_cos_sq b; change S₂ ^ 2 + C₂ ^ 2 = 1 at hsc
                rw [hS₂] at hsc; linarith
              have hA₂0 : A₂ = 0 := by
                have hmul := congr_arg (· * C₂) hAC
                rw [mul_assoc, ← sq, hC₂_sq, mul_one, zero_mul] at hmul; exact hmul
              exact False.elim (by rcases hA_ne with h | h <;> contradiction)
            · have hA₂0 : A₂ = 0 := (mul_eq_zero.mp hAS2).resolve_right hS₂
              exact False.elim (by rcases hA_ne with h | h <;> contradiction)
        rw [hsin_l0, hS_both.1, hS_both.2]; ring
    exact (mul_eq_zero.mp hzero_mul).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 5 hμ_pos.ne'))
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp hkB_det).resolve_left hkB0)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 5 hμ_pos.ne'))

/-- Exact equivalence between positive roots of `beamCharDet p` and existence of a nonzero
eigenfunction of the fourth-order boundary/interface spectral problem `IsBeamEigenfunction`. -/
theorem beamCharDet_eq_zero_iff_exists_eigenfunction (p : BeamParams) {ω : ℝ} (hω : 0 < ω) :
    beamCharDet p ω = 0 ↔
      ∃ W : ℝ → ℝ, IsBeamEigenfunction p ω W ∧ ∃ x ∈ Icc 0 p.l, W x ≠ 0 :=
  ⟨exists_nonzero_eigenfunction_of_beamCharDet_eq_zero p hω,
    fun ⟨_, hW, hW_ne⟩ ↦ beamCharDet_eq_zero_of_exists_nonzero_eigenfunction p hω hW hW_ne⟩

end Papers.arxiv_2211_01918
