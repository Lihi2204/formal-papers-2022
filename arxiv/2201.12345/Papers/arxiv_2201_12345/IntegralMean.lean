/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemal Rogava, Mikheil Tsiklauri, Zurab
   Vashakidze, "On stability and convergence of a three-layer semi-discrete scheme for an
   abstract analogue of the Ball integro-differential equation", arXiv:2201.12345 (v1),
   https://arxiv.org/abs/2201.12345, DOI: https://doi.org/10.1016/j.jmaa.2022.126664. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Integral Means, Finite-Difference Taylor Remainders, and Lacunary Aliasing

Analytical foundation for Rogava, Tsiklauri, and Vashakidze (`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`):
parametric integral means `integralMean`, completeness-free normed-space Taylor remainder
bounds on $[0, \bar{t}]$, and the lacunary $C^2$ aliasing witness `lacunaryPsi2` (Erratum 4).

## Main declarations

* `integralMean`, `integralMean_def`, `integralMean_self`, `integralMean_const`,
  `integralMean_comm`, `integralMean_eq_div_integral`, `integralMean_mul_sub_eq`,
  `integralMean_nonneg`, `abs_integralMean_le_of_bdd`,
  `sub_eq_integralMean_derivWithin_mul_sub`, `exists_abs_integralMean_sub_le`,
  `abs_div_two_mul_sub_le`, `abs_div_two_mul_sub_sub_le`,
  `exists_abs_integralMean_sub_midpoint_le`,
  `exists_abs_centralDiff_comp_sub_derivWithin_le`.
* `norm_secondDiff_le_of_contDiffOn_two`,
  `norm_centralDiff_sub_derivWithin_le_of_lipschitz_second_deriv`,
  `norm_centralDiff_sub_derivWithin_le_of_contDiffOn_three`,
  `norm_secondDiff_sub_iteratedDerivWithin_two_le`, `norm_taylorStepOne_sub_le`.
* `lacunaryPsi2`, `lacunaryPsi2_def`, `contDiff_lacunaryPsi2`,
  `contDiffOn_lacunaryPsi2`, `lacunaryPsi2_pos`, `lacunaryPsi2_nonneg`,
  `strictMono_lacunaryPsi2`, `monotoneOn_lacunaryPsi2`,
  `lacunaryPsi2_centralDiff_sub_deriv_le`.

## Source correspondence

* Sections 1–2 (`E1.5`): `integralMean`, `integralMean_eq_div_integral`,
  `integralMean_mul_sub_eq`, `integralMean_nonneg`.
* Section 5 (`lemma5.2`, `dk1.1`–`dk5`, `a1_k`–`a1_k1`, `a_k`, `dk_1.1`):
  `abs_integralMean_le_of_bdd`, `sub_eq_integralMean_derivWithin_mul_sub`,
  `exists_abs_integralMean_sub_le`, `abs_div_two_mul_sub_le`,
  `abs_div_two_mul_sub_sub_le`.
* Section 6 (`theorem6.1`, `rtau_B1`, `eq_R`, `eq26`):
  `exists_abs_integralMean_sub_midpoint_le`,
  `exists_abs_centralDiff_comp_sub_derivWithin_le`,
  `norm_secondDiff_le_of_contDiffOn_two`,
  `norm_centralDiff_sub_derivWithin_le_of_lipschitz_second_deriv`,
  `norm_centralDiff_sub_derivWithin_le_of_contDiffOn_three`,
  `norm_secondDiff_sub_iteratedDerivWithin_two_le`, `norm_taylorStepOne_sub_le`.

## Formalization Notes

* Erratum 4 (`README.md#formalization-notes`): `lacunaryPsi2` is $C^2$, nonnegative, and
  strictly increasing on $[0, \infty)$ with $\Omega(\tau^{3/2})$ centered-difference aliasing on
  $\tau = 400^{-M}$, while `exists_abs_centralDiff_comp_sub_derivWithin_le` establishes the
  sharp $O(\tau^2)$ bound under locally Lipschitz $\psi_2''$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace Papers.arxiv_2201_12345

/-! ### 1. Integral Mean and Scalar Difference Estimates -/

section IntegralMean

/-- Parametric integral mean $\widetilde{\psi}(a, b) = \int_0^1 \psi(a + (b - a)\xi)\,d\xi$. -/
noncomputable def integralMean (ψ : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..1, ψ (a + (b - a) * ξ)

/-- Explicit integral unfolding of `integralMean`. -/
theorem integralMean_def (ψ : ℝ → ℝ) (a b : ℝ) :
    integralMean ψ a b = ∫ ξ in (0 : ℝ)..1, ψ (a + (b - a) * ξ) := by rfl

@[simp, grind =]
theorem integralMean_self (ψ : ℝ → ℝ) (a : ℝ) : integralMean ψ a a = ψ a := by simp [integralMean]
@[simp]
theorem integralMean_const (c a b : ℝ) : integralMean (fun _ ↦ c) a b = c := by simp [integralMean]

/-- Symmetry of the integral mean: $\widetilde{\psi}(b, a) = \widetilde{\psi}(a, b)$. -/
theorem integralMean_comm (ψ : ℝ → ℝ) (a b : ℝ) : integralMean ψ b a = integralMean ψ a b := by
  rw [integralMean_def, integralMean_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := 1) (fun ξ ↦ ψ (a + (b - a) * ξ)) 1
  simp only [sub_self, sub_zero] at hsub; rw [← hsub]; congr 1 with ξ; ring_nf

/-- When $a \neq b$, `integralMean` equals $(b - a)^{-1} \int_a^b \psi(s)\,ds$. -/
theorem integralMean_eq_div_integral {ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b) :
    integralMean ψ a b = (b - a)⁻¹ * ∫ s in a..b, ψ s := by
  rw [integralMean_def, intervalIntegral.integral_comp_add_mul ψ (sub_ne_zero.mpr hab.symm) a]
  simp [smul_eq_mul]

private lemma affine_mem_Ici_zero {a b ξ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) : a + (b - a) * ξ ∈ Ici (0 : ℝ) := by
  rw [mem_Ici]; nlinarith [hξ.1, hξ.2]
private lemma affine_mem_Icc {R a b ξ : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) : a + (b - a) * ξ ∈ Icc 0 R :=
  ⟨by nlinarith [ha.1, hb.1, hξ.1, hξ.2], by nlinarith [ha.2, hb.2, hξ.1, hξ.2]⟩
private lemma intervalIntegrable_affine_Ici {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun ξ ↦ ψ (a + (b - a) * ξ)) volume 0 1 :=
  (hψ.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (fun _ hξ ↦ affine_mem_Ici_zero ha hb hξ)).intervalIntegrable_of_Icc zero_le_one
private lemma intervalIntegrable_affine_Icc {ψ : ℝ → ℝ} {R : ℝ} (hψ : ContinuousOn ψ (Icc 0 R))
    {a b : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) :
    IntervalIntegrable (fun ξ ↦ ψ (a + (b - a) * ξ)) volume 0 1 :=
  (hψ.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (fun _ hξ ↦ affine_mem_Icc ha hb hξ)).intervalIntegrable_of_Icc zero_le_one

/-- Telescoping Fundamental Theorem of Calculus identity: for continuous $\psi$ on $[0, \infty)$
and $a, b \ge 0$, $\widetilde{\psi}(a, b) (b - a) = \int_0^b \psi(s)\,ds - \int_0^a \psi(s)\,ds$. -/
theorem integralMean_mul_sub_eq {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    integralMean ψ a b * (b - a) = (∫ s in (0 : ℝ)..b, ψ s) - ∫ s in (0 : ℝ)..a, ψ s := by
  have h_0a : IntervalIntegrable ψ volume 0 a :=
    (hψ.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Ici_self)).intervalIntegrable
  have h_ab : IntervalIntegrable ψ volume a b := (hψ.mono (fun s hs ↦ by
    rw [mem_Ici]; rcases mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)).intervalIntegrable
  have hscale := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) ψ (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hscale
  rw [integralMean_def, mul_comm, hscale,
    ← intervalIntegral.integral_add_adjacent_intervals h_0a h_ab, add_sub_cancel_left]

/-- Nonnegativity of `integralMean` for continuous nonnegative $\psi$ on $[0, \infty)$. -/
theorem integralMean_nonneg {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Ici 0))
    (hψ_nn : ∀ s ≥ 0, 0 ≤ ψ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ integralMean ψ a b := by
  simpa [integralMean_def] using intervalIntegral.integral_mono_on zero_le_one
    intervalIntegrable_const (intervalIntegrable_affine_Ici hψ_cont ha hb)
    (fun _ hξ ↦ hψ_nn _ (affine_mem_Ici_zero ha hb hξ))

/-- Uniform bound $|\widetilde{\psi}(a, b)| \le M$ on $[0, R]$. -/
theorem abs_integralMean_le_of_bdd {ψ : ℝ → ℝ} {R M : ℝ} (hψ_cont : ContinuousOn ψ (Icc 0 R))
    (hbd : ∀ s ∈ Icc 0 R, |ψ s| ≤ M) {a b : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) :
    |integralMean ψ a b| ≤ M := by
  rw [integralMean_def]
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_affine_Icc hψ_cont ha hb).abs intervalIntegrable_const
      (fun _ hξ ↦ hbd _ (affine_mem_Icc ha hb hξ))).trans_eq (by simp))

private lemma integral_zero_derivWithin_Ici {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : ∫ s in (0 : ℝ)..x, derivWithin ψ (Ici 0) s = ψ x - ψ 0 := by
  rcases hx.eq_or_lt with rfl | _
  · simp
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (hψ.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ by
        simpa [iteratedDerivWithin_one] using
          hψ.hasDerivAt_iteratedDerivWithin (k := 0) (by norm_num) (Ici_mem_nhds hs.1))
      (((hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc hx)

/-- Increment identity $\psi(b) - \psi(a) = \widetilde{\psi'}(a, b)(b - a)$ on $[0, \infty)$. -/
theorem sub_eq_integralMean_derivWithin_mul_sub {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ψ b - ψ a = integralMean (derivWithin ψ (Ici 0)) a b * (b - a) := by
  rw [integralMean_mul_sub_eq (hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl) ha hb,
    integral_zero_derivWithin_Ici hψ hb, integral_zero_derivWithin_Ici hψ ha]; ring

private lemma exists_max_norm_derivWithin_Ici {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    {R : ℝ} (hR : 0 ≤ R) : ∃ M ≥ 0, (∀ s ∈ Icc 0 R, |derivWithin ψ (Ici 0) s| ≤ M) ∧
      ∀ {x y : ℝ}, x ∈ Icc 0 R → y ∈ Icc 0 R → |ψ x - ψ y| ≤ M * |x - y| := by
  have hcont_d := hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    ((continuous_abs.comp_continuousOn hcont_d).mono Icc_subset_Ici_self)
  refine ⟨|derivWithin ψ (Ici 0) s₀|, abs_nonneg _, fun s hs ↦ hmax hs, fun hx hy ↦ ?_⟩
  rw [sub_eq_integralMean_derivWithin_mul_sub hψ hy.1 hx.1, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_integralMean_le_of_bdd (hcont_d.mono Icc_subset_Ici_self) (fun s hs ↦ hmax hs) hy hx)
    (abs_nonneg _)

/-- $C^1$ perturbation bound $|\widetilde{\psi}(a_1, b_1) - \widetilde{\psi}(a_2, b_2)| \le
C(|a_1 - a_2| + |b_1 - b_2|)$ on $[0, R]$. -/
theorem exists_abs_integralMean_sub_le {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    {R : ℝ} (hR : 0 ≤ R) : ∃ C ≥ 0, ∀ {a₁ b₁ a₂ b₂ : ℝ},
      a₁ ∈ Icc 0 R → b₁ ∈ Icc 0 R → a₂ ∈ Icc 0 R → b₂ ∈ Icc 0 R →
      |integralMean ψ a₁ b₁ - integralMean ψ a₂ b₂| ≤ C * (|a₁ - a₂| + |b₁ - b₂|) := by
  obtain ⟨C, hC_nn, _, hlip⟩ := exists_max_norm_derivWithin_Ici hψ hR
  refine ⟨C, hC_nn, fun {a₁ b₁ a₂ b₂} ha₁ hb₁ ha₂ hb₂ ↦ ?_⟩
  have h₁ := intervalIntegrable_affine_Ici hψ.continuousOn ha₁.1 hb₁.1
  have h₂ := intervalIntegrable_affine_Ici hψ.continuousOn ha₂.1 hb₂.1
  rw [integralMean_def, integralMean_def, ← intervalIntegral.integral_sub h₁ h₂]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one (h₁.sub h₂).abs
      (intervalIntegrable_const (c := C * (|a₁ - a₂| + |b₁ - b₂|)))
      (fun ξ hξ ↦ ?_)).trans_eq (by simp))
  refine (hlip (affine_mem_Icc ha₁ hb₁ hξ) (affine_mem_Icc ha₂ hb₂ hξ)).trans
    (mul_le_mul_of_nonneg_left ?_ hC_nn)
  rw [show (a₁ + (b₁ - a₁) * ξ) - (a₂ + (b₂ - a₂) * ξ) = (1 - ξ) * (a₁ - a₂) + ξ * (b₁ - b₂) by
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hξ.2), abs_of_nonneg hξ.1]
  nlinarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂), hξ.1, hξ.2]

private lemma contDiffOn_one_derivWithin_Ici {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Ici 0)) :
    ContDiffOn ℝ 1 (derivWithin ψ (Ici 0)) (Ici 0) := by
  simpa [show (2 : ℕ∞ω) = 1 + 1 from rfl] using hψ.derivWithin (uniqueDiffOn_Ici 0) (m := 1) le_rfl

/-- Divided-difference bound $|(\psi(b) - \psi(a)) / (2\tau)| \le C |(b - a) / (2\tau)|$ on
$[0, R]$. -/
theorem abs_div_two_mul_sub_le {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Ici 0)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {τ a b : ℝ}, 0 < τ → a ∈ Icc 0 R → b ∈ Icc 0 R →
      |(ψ b - ψ a) / (2 * τ)| ≤ C * |(b - a) / (2 * τ)| := by
  have hψ' := contDiffOn_one_derivWithin_Ici hψ
  obtain ⟨C, hC_nn, hbd, _⟩ := exists_max_norm_derivWithin_Ici (hψ.of_le one_le_two) hR
  refine ⟨C, hC_nn, fun {τ a b} hτ ha hb ↦ ?_⟩
  have h2τ : 0 < 2 * τ := mul_pos two_pos hτ
  rw [sub_eq_integralMean_derivWithin_mul_sub (hψ.of_le one_le_two) ha.1 hb.1,
    mul_div_assoc, abs_mul, abs_div, abs_of_pos h2τ]
  exact mul_le_mul_of_nonneg_right
    (abs_integralMean_le_of_bdd (hψ'.continuousOn.mono Icc_subset_Ici_self) hbd ha hb)
    (div_nonneg (abs_nonneg _) h2τ.le)

/-- Divided-difference perturbation bound on $[0, R]$ for $\psi \in C^2([0, \infty))$. -/
theorem abs_div_two_mul_sub_sub_le {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Ici 0))
    {R : ℝ} (hR : 0 ≤ R) : ∃ C ≥ 0, ∀ {τ a₁ b₁ a₂ b₂ : ℝ}, 0 < τ →
      a₁ ∈ Icc 0 R → b₁ ∈ Icc 0 R → a₂ ∈ Icc 0 R → b₂ ∈ Icc 0 R →
      |(ψ b₁ - ψ a₁) / (2 * τ) - (ψ b₂ - ψ a₂) / (2 * τ)| ≤
        C * (|(b₁ - a₁) / (2 * τ) - (b₂ - a₂) / (2 * τ)| +
          |(b₂ - a₂) / (2 * τ)| * (|a₁ - a₂| + |b₁ - b₂|)) := by
  have hψ' := contDiffOn_one_derivWithin_Ici hψ
  obtain ⟨C₁, hC₁_nn, hbd₁, _⟩ := exists_max_norm_derivWithin_Ici (hψ.of_le one_le_two) hR
  obtain ⟨C₂, _, hlip₂⟩ := exists_abs_integralMean_sub_le hψ' hR
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁_nn, fun {τ a₁ b₁ a₂ b₂} hτ ha₁ hb₁ ha₂ hb₂ ↦ ?_⟩
  have h_ne : 2 * τ ≠ 0 := (mul_pos two_pos hτ).ne'
  let I₁ := integralMean (derivWithin ψ (Ici 0)) a₁ b₁
  let I₂ := integralMean (derivWithin ψ (Ici 0)) a₂ b₂
  let δ₁ := (b₁ - a₁) / (2 * τ); let δ₂ := (b₂ - a₂) / (2 * τ)
  rw [show (ψ b₁ - ψ a₁) / (2 * τ) - (ψ b₂ - ψ a₂) / (2 * τ) = I₁ * (δ₁ - δ₂) + δ₂ * (I₁ - I₂) by
    rw [sub_eq_integralMean_derivWithin_mul_sub (hψ.of_le one_le_two) ha₁.1 hb₁.1,
      sub_eq_integralMean_derivWithin_mul_sub (hψ.of_le one_le_two) ha₂.1 hb₂.1]
    dsimp [I₁, I₂, δ₁, δ₂]; field_simp [h_ne]; ring]
  have hI₁ := (abs_integralMean_le_of_bdd (hψ'.continuousOn.mono Icc_subset_Ici_self) hbd₁ ha₁
    hb₁).trans (le_max_left _ C₂)
  have hI₁₂ := (hlip₂ ha₁ hb₁ ha₂ hb₂).trans
    (mul_le_mul_of_nonneg_right (le_max_right C₁ _) (by positivity))
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right hI₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hI₁₂ (abs_nonneg _))).trans_eq (by ring)

/-- Second-order midpoint quadrature and midpoint-shift bound on $[0, R]$ for
$\psi \in C^2([0, \infty))$. -/
theorem exists_abs_integralMean_sub_midpoint_le {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Ici 0))
    {R : ℝ} (hR : 0 ≤ R) : ∃ C ≥ 0, ∀ {a b m : ℝ}, a ∈ Icc 0 R → b ∈ Icc 0 R → m ∈ Icc 0 R →
      |integralMean ψ a b - ψ m| ≤ C * ((b - a) ^ 2 + |(a + b) / 2 - m|) := by
  have hψ' := contDiffOn_one_derivWithin_Ici hψ
  obtain ⟨C₁, _, _, hlip₁⟩ := exists_max_norm_derivWithin_Ici (hψ.of_le one_le_two) hR
  obtain ⟨C₂, hC₂_nn, hlip₂⟩ := exists_abs_integralMean_sub_le hψ' hR
  refine ⟨max C₂ C₁, le_max_of_le_left hC₂_nn, fun {a b m} ha hb hm ↦ ?_⟩
  let c := (a + b) / 2
  have hc : c ∈ Icc 0 R :=
    ⟨by dsimp [c]; linarith [ha.1, hb.1], by dsimp [c]; linarith [ha.2, hb.2]⟩
  have h_ab := intervalIntegrable_affine_Ici hψ.continuousOn ha.1 hb.1
  have h_ba := intervalIntegrable_affine_Ici hψ.continuousOn hb.1 ha.1
  have hquad_le : |integralMean ψ a b - ψ c| ≤ C₂ * (b - a) ^ 2 := by
    have h_avg : integralMean ψ a b = (integralMean ψ a b + integralMean ψ b a) / 2 := by
      rw [integralMean_comm ψ b a]; ring
    rw [h_avg, integralMean_def, integralMean_def, ← intervalIntegral.integral_add h_ab h_ba,
      ← intervalIntegral.integral_div, show (∫ x in (0 : ℝ)..1,
        (ψ (a + (b - a) * x) + ψ (b + (a - b) * x)) / 2) - ψ c = ∫ ξ in (0 : ℝ)..1,
        ((ψ (a + (b - a) * ξ) + ψ (b + (a - b) * ξ)) / 2 - ψ c) by
      rw [intervalIntegral.integral_sub ((h_ab.add h_ba).div_const 2) intervalIntegrable_const]
      simp]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one
        (((h_ab.add h_ba).div_const 2).sub intervalIntegrable_const).abs
        (intervalIntegrable_const (c := C₂ * (b - a) ^ 2)) (fun ξ hξ ↦ ?_)).trans_eq (by simp))
    let x₁ := a + (b - a) * ξ; let x₂ := b + (a - b) * ξ
    have hx₁ : x₁ ∈ Icc 0 R := affine_mem_Icc ha hb hξ
    have hx₂ : x₂ ∈ Icc 0 R := affine_mem_Icc hb ha hξ
    rw [show (ψ x₁ + ψ x₂) / 2 - ψ c = ((ψ x₁ - ψ c) + (ψ x₂ - ψ c)) / 2 by ring,
      sub_eq_integralMean_derivWithin_mul_sub (hψ.of_le one_le_two) hc.1 hx₁.1,
      sub_eq_integralMean_derivWithin_mul_sub (hψ.of_le one_le_two) hc.1 hx₂.1,
      show x₂ - c = -(x₁ - c) by dsimp [x₁, x₂, c]; ring,
      show (integralMean (derivWithin ψ (Ici 0)) c x₁ * (x₁ - c) +
          integralMean (derivWithin ψ (Ici 0)) c x₂ * -(x₁ - c)) / 2 =
        (integralMean (derivWithin ψ (Ici 0)) c x₁ -
          integralMean (derivWithin ψ (Ici 0)) c x₂) * ((x₁ - c) / 2) by ring, abs_mul, abs_div,
      show |(2 : ℝ)| = 2 by norm_num]
    have h_im := hlip₂ hc hx₁ hc hx₂
    rw [sub_self, abs_zero, zero_add, show x₁ - x₂ = 2 * (x₁ - c) by dsimp [x₁, x₂, c]; ring,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h_im
    have hxc_bd : |x₁ - c| ≤ |b - a| := by
      rw [show x₁ - c = (b - a) * (ξ - 1 / 2) by dsimp [x₁, c]; ring, abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
        (abs_nonneg _)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_right h_im (div_nonneg (abs_nonneg _) zero_le_two)).trans
      ((le_of_eq (by ring : C₂ * (2 * |x₁ - c|) * (|x₁ - c| / 2) =
        (C₂ * |x₁ - c|) * |x₁ - c|)).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hxc_bd hC₂_nn) hxc_bd (abs_nonneg _)
          (mul_nonneg hC₂_nn (abs_nonneg _))).trans_eq (by rw [mul_assoc, ← sq, sq_abs])))
  calc
    |integralMean ψ a b - ψ m| ≤ |integralMean ψ a b - ψ c| + |ψ c - ψ m| := by
      simpa using abs_add_le (integralMean ψ a b - ψ c) (ψ c - ψ m)
    _ ≤ max C₂ C₁ * (b - a) ^ 2 + max C₂ C₁ * |c - m| := add_le_add
      (hquad_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
      ((hlip₁ hc hm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
    _ = max C₂ C₁ * ((b - a) ^ 2 + |c - m|) := by ring

end IntegralMean

/-! ### 2. Normed-Space Finite-Difference and Taylor Remainder Bounds on `[0, t_bar]` -/

section NormedSpaceTaylor

private lemma abs_sub_unit_le_of_hasDerivAt {F F' : ℝ → ℝ} {B : ℝ}
    (hcF : ContinuousOn F (Icc 0 1)) (hd : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' θ) θ)
    (hcF' : ContinuousOn F' (Icc 0 1)) (hB : ∀ θ ∈ Icc (0 : ℝ) 1, |F' θ| ≤ B) :
    |F 1 - F 0| ≤ B := by
  have h_int : IntervalIntegrable F' volume 0 1 := hcF'.intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcF hd h_int]
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one h_int.abs
      (intervalIntegrable_const (c := B)) hB).trans_eq (by simp))
private lemma shift_mem_Icc {t_bar t τ θ : ℝ}
    (hm : t - τ ∈ Icc 0 t_bar) (hp : t + τ ∈ Icc 0 t_bar) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    t + τ * θ ∈ Icc 0 t_bar ∧ t - τ * θ ∈ Icc 0 t_bar :=
  ⟨⟨by nlinarith [hm.1, hp.1, hθ.1, hθ.2], by nlinarith [hm.2, hp.2, hθ.1, hθ.2]⟩,
   ⟨by nlinarith [hm.1, hp.1, hθ.1, hθ.2], by nlinarith [hm.2, hp.2, hθ.1, hθ.2]⟩⟩
private lemma hasDerivAt_shift_iterated {t_bar : ℝ} {n j : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Icc 0 t_bar)) (hj : j < n) {t τ θ : ℝ} (hτ : 0 < τ)
    (hm : t - τ ∈ Icc 0 t_bar) (hp : t + τ ∈ Icc 0 t_bar) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ iteratedDerivWithin j g (Icc 0 t_bar) (t + τ * s))
      (iteratedDerivWithin (j + 1) g (Icc 0 t_bar) (t + τ * θ) * τ) θ ∧
    HasDerivAt (fun s ↦ iteratedDerivWithin j g (Icc 0 t_bar) (t - τ * s))
      (iteratedDerivWithin (j + 1) g (Icc 0 t_bar) (t - τ * θ) * (-τ)) θ := by
  have hd_p := hg.hasDerivAt_iteratedDerivWithin (k := j) (by exact_mod_cast hj)
    (Icc_mem_nhds (show 0 < t + τ * θ by nlinarith [hm.1, hθ.1]) (by nlinarith [hp.2, hθ.2]))
  have hd_m := hg.hasDerivAt_iteratedDerivWithin (k := j) (by exact_mod_cast hj)
    (Icc_mem_nhds (show 0 < t - τ * θ by nlinarith [hm.1, hθ.2]) (by nlinarith [hp.2, hθ.1]))
  have hlin_p : HasDerivAt (fun s ↦ t + τ * s) τ θ :=
    (((hasDerivAt_id' θ).const_mul τ).const_add t).congr_deriv (by ring)
  have hlin_m : HasDerivAt (fun s ↦ t - τ * s) (-τ) θ :=
    (((hasDerivAt_id' θ).const_mul τ).const_sub t).congr_deriv (by ring)
  exact ⟨by exact hd_p.comp θ hlin_p, by exact hd_m.comp θ hlin_m⟩
private lemma continuousOn_shift_iterated {t_bar : ℝ} (ht_bar : 0 < t_bar) {n j : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Icc 0 t_bar)) (hj : j ≤ n) {t τ : ℝ}
    (hm : t - τ ∈ Icc 0 t_bar) (hp : t + τ ∈ Icc 0 t_bar) :
    ContinuousOn (fun s ↦ iteratedDerivWithin j g (Icc 0 t_bar) (t + τ * s)) (Icc 0 1) ∧
    ContinuousOn (fun s ↦ iteratedDerivWithin j g (Icc 0 t_bar) (t - τ * s)) (Icc 0 1) := by
  have hc := hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc ht_bar)
  exact ⟨hc.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun _ hs ↦ (shift_mem_Icc hm hp hs).1),
    hc.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun _ hs ↦ (shift_mem_Icc hm hp hs).2)⟩
private lemma abs_signed_secondOrder_ibp_le {t_bar : ℝ} (ht_bar : 0 < t_bar) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 t_bar)) (sgn : ℝ) {B t τ : ℝ} (hτ : 0 < τ)
    (hm : t - τ ∈ Icc 0 t_bar) (hp : t + τ ∈ Icc 0 t_bar)
    (hB : ∀ θ ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 g (Icc 0 t_bar) (t + τ * θ) +
      sgn * iteratedDerivWithin 2 g (Icc 0 t_bar) (t - τ * θ)| ≤ B) :
    |g (t + τ) + sgn * g (t - τ) - ((1 + sgn) * g t + (1 - sgn) * τ *
      derivWithin g (Icc 0 t_bar) t)| ≤ B * τ ^ 2 := by
  let d := fun j ↦ iteratedDerivWithin j g (Icc 0 t_bar)
  let Φ := fun θ ↦ d 0 (t + τ * θ) + sgn * d 0 (t - τ * θ) +
    τ * (1 - θ) * (d 1 (t + τ * θ) - sgn * d 1 (t - τ * θ))
  let Φ' := fun θ ↦ τ ^ 2 * (1 - θ) * (d 2 (t + τ * θ) + sgn * d 2 (t - τ * θ))
  obtain ⟨hc0p, hc0m⟩ := continuousOn_shift_iterated ht_bar hg (j := 0) (by norm_num) hm hp
  obtain ⟨hc1p, hc1m⟩ := continuousOn_shift_iterated ht_bar hg (j := 1) (by norm_num) hm hp
  obtain ⟨hc2p, hc2m⟩ := continuousOn_shift_iterated ht_bar hg (j := 2) (by norm_num) hm hp
  have hdΦ : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' θ) θ := fun θ hθ ↦ by
    obtain ⟨hd0p, hd0m⟩ := hasDerivAt_shift_iterated hg (j := 0) (by norm_num) hτ hm hp hθ
    obtain ⟨hd1p, hd1m⟩ := hasDerivAt_shift_iterated hg (j := 1) (by norm_num) hτ hm hp hθ
    have h1θ : HasDerivAt (fun s ↦ τ * (1 - s)) (-τ) θ := by
      simpa using ((hasDerivAt_id' θ).const_sub (1 : ℝ)).const_mul τ
    exact ((hd0p.add (hd0m.const_mul sgn)).add
      (h1θ.mul (hd1p.sub (hd1m.const_mul sgn)))).congr_deriv (by dsimp [Φ']; ring)
  rw [show g (t + τ) + sgn * g (t - τ) - ((1 + sgn) * g t + (1 - sgn) * τ *
      derivWithin g (Icc 0 t_bar) t) = Φ 1 - Φ 0 by
    simp only [Φ, d, iteratedDerivWithin_zero, iteratedDerivWithin_one, mul_one, mul_zero,
      add_zero, sub_zero, sub_self]; ring]
  refine abs_sub_unit_le_of_hasDerivAt ((hc0p.add (continuousOn_const.mul hc0m)).add
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
      (hc1p.sub (continuousOn_const.mul hc1m)))) hdΦ
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
      (hc2p.add (continuousOn_const.mul hc2m))) (fun θ hθ ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ), abs_of_nonneg (sub_nonneg.mpr hθ.2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (show 1 - θ ≤ 1 by linarith [hθ.1]) (sq_nonneg τ))
    (hB θ hθ) (abs_nonneg _) (by positivity)).trans_eq (by ring)

section DualBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma iteratedDerivWithin_comp_clm {t_bar : ℝ} (ht_bar : 0 < t_bar) {n : ℕ} {w : ℝ → E}
    (hw : ContDiffOn ℝ n w (Icc 0 t_bar)) (ℓ : StrongDual ℝ E) {k : ℕ} (hk : k ≤ n) :
    EqOn (iteratedDerivWithin k (ℓ ∘ w) (Icc 0 t_bar))
      (ℓ ∘ iteratedDerivWithin k w (Icc 0 t_bar)) (Icc 0 t_bar) := by
  have hu := uniqueDiffOn_Icc ht_bar
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    have heq := ih (Nat.le_of_succ_le hk)
    intro s hs; rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hs)]
    have hdiff := (hw.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast hk : (k : ℕ∞ω) < n) hu s hs).hasDerivWithinAt
    rw [(ℓ.hasFDerivAt.comp_hasDerivWithinAt s hdiff).derivWithin (hu s hs),
      ← iteratedDerivWithin_succ]; rfl
private lemma lipschitz_iteratedDerivWithin_comp_clm {t_bar : ℝ} (ht_bar : 0 < t_bar) {n : ℕ}
    {w : ℝ → E} (hw : ContDiffOn ℝ n w (Icc 0 t_bar)) {L : ℝ≥0}
    (hL : LipschitzOnWith L (iteratedDerivWithin n w (Icc 0 t_bar)) (Icc 0 t_bar))
    (ℓ : StrongDual ℝ E) : ∀ s₁ ∈ Icc 0 t_bar, ∀ s₂ ∈ Icc 0 t_bar,
      |iteratedDerivWithin n (ℓ ∘ w) (Icc 0 t_bar) s₁ -
        iteratedDerivWithin n (ℓ ∘ w) (Icc 0 t_bar) s₂| ≤ (‖ℓ‖ * (L : ℝ)) * |s₁ - s₂| := by
  have heq := iteratedDerivWithin_comp_clm ht_bar hw ℓ le_rfl
  intro s₁ hs₁ s₂ hs₂
  rw [heq hs₁, heq hs₂, Function.comp_apply, Function.comp_apply, ← map_sub, ← Real.norm_eq_abs]
  have hd : ‖iteratedDerivWithin n w (Icc 0 t_bar) s₁ -
      iteratedDerivWithin n w (Icc 0 t_bar) s₂‖ ≤ (L : ℝ) * |s₁ - s₂| := by
    simpa [dist_eq_norm, Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp hL s₁ hs₁ s₂ hs₂
  exact (ℓ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hd (norm_nonneg ℓ)).trans_eq (by ring))

/-- Second-order bound $\|w(t + \tau) - 2 w(t) + w(t - \tau)\| \le C \tau^2$ on $[0, \bar{t}]$. -/
theorem norm_secondDiff_le_of_contDiffOn_two {t_bar : ℝ} (ht_bar : 0 < t_bar) {w : ℝ → E}
    (hw : ContDiffOn ℝ 2 w (Icc 0 t_bar)) : ∃ C ≥ 0, ∀ {t τ : ℝ},
      0 < τ → t - τ ∈ Icc 0 t_bar → t + τ ∈ Icc 0 t_bar →
      ‖w (t + τ) - 2 • w t + w (t - τ)‖ ≤ C * τ ^ 2 := by
  let I := Icc (0 : ℝ) t_bar
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_bar.le)
    (hw.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc ht_bar)).norm
  let M := ‖iteratedDerivWithin 2 w I s₀‖; have hM_nn : 0 ≤ M := norm_nonneg _
  refine ⟨2 * M, by positivity, fun {t τ} hτ hm hp ↦
    NormedSpace.norm_le_dual_bound ℝ _ (by positivity) (fun ℓ ↦ ?_)⟩
  have heq2 := iteratedDerivWithin_comp_clm ht_bar hw ℓ (k := 2) le_rfl
  have hbd : ∀ s ∈ I, |iteratedDerivWithin 2 (ℓ ∘ w) I s| ≤ ‖ℓ‖ * M := fun s hs ↦ by
    rw [heq2 hs, Function.comp_apply, ← Real.norm_eq_abs]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hmax hs) (norm_nonneg ℓ))
  have hibp := abs_signed_secondOrder_ibp_le ht_bar (ℓ.contDiff.comp_contDiffOn hw) 1
    (B := 2 * (‖ℓ‖ * M)) hτ hm hp (fun θ hθ ↦ by
      obtain ⟨hp_m, hm_m⟩ := shift_mem_Icc hm hp hθ
      rw [one_mul]; exact (abs_add_le _ _).trans (by linarith [hbd _ hp_m, hbd _ hm_m]))
  rw [Real.norm_eq_abs, show ℓ (w (t + τ) - 2 • w t + w (t - τ)) =
      (ℓ ∘ w) (t + τ) + 1 * (ℓ ∘ w) (t - τ) - ((1 + 1) * (ℓ ∘ w) t +
        (1 - 1) * τ * derivWithin (ℓ ∘ w) I t) by
    simp only [Function.comp_apply, map_add, map_sub, map_nsmul, nsmul_eq_mul]; ring]
  exact hibp.trans_eq (by ring)

/-- Second-order symmetric central-difference remainder bound on $[0, \bar{t}]$ when
$w \in C^2([0, \bar{t}], E)$ has Lipschitz second derivative. -/
theorem norm_centralDiff_sub_derivWithin_le_of_lipschitz_second_deriv {t_bar : ℝ}
    (ht_bar : 0 < t_bar) {w : ℝ → E} (hw : ContDiffOn ℝ 2 w (Icc 0 t_bar)) {L : ℝ≥0}
    (hL : LipschitzOnWith L (iteratedDerivWithin 2 w (Icc 0 t_bar)) (Icc 0 t_bar)) :
    ∃ C ≥ 0, ∀ {t τ : ℝ}, 0 < τ → t - τ ∈ Icc 0 t_bar → t + τ ∈ Icc 0 t_bar →
      ‖(2 * τ)⁻¹ • (w (t + τ) - w (t - τ)) - derivWithin w (Icc 0 t_bar) t‖ ≤ C * τ ^ 2 := by
  let I := Icc (0 : ℝ) t_bar
  refine ⟨(L : ℝ), NNReal.coe_nonneg L, fun {t τ} hτ hm hp ↦
    NormedSpace.norm_le_dual_bound ℝ _ (by positivity) (fun ℓ ↦ ?_)⟩
  have ht : t ∈ I := ⟨by linarith [hm.1, hp.1], by linarith [hm.2, hp.2]⟩
  have heq1 := iteratedDerivWithin_comp_clm ht_bar hw ℓ (k := 1) (by norm_num)
  have hK := lipschitz_iteratedDerivWithin_comp_clm ht_bar hw hL ℓ
  have hibp := abs_signed_secondOrder_ibp_le ht_bar (ℓ.contDiff.comp_contDiffOn hw) (-1)
    (B := 2 * (‖ℓ‖ * (L : ℝ)) * τ) hτ hm hp (fun θ hθ ↦ by
      obtain ⟨hp_m, hm_m⟩ := shift_mem_Icc hm hp hθ; have hθ0 : 0 ≤ θ := hθ.1
      have hdist : |(t + τ * θ) - (t - τ * θ)| ≤ 2 * τ := by
        rw [show (t + τ * θ) - (t - τ * θ) = 2 * τ * θ by ring, abs_of_nonneg (by positivity)]
        nlinarith [hθ.2]
      rw [neg_one_mul, ← sub_eq_add_neg]
      exact (hK _ hp_m _ hm_m).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        |>.trans_eq (by ring))
  have h2τ : 0 < 2 * τ := mul_pos two_pos hτ
  have hd1 : derivWithin (ℓ ∘ w) I t = ℓ (derivWithin w I t) := by
    simpa [iteratedDerivWithin_one] using heq1 ht
  rw [Real.norm_eq_abs, show ℓ ((2 * τ)⁻¹ • (w (t + τ) - w (t - τ)) - derivWithin w I t) =
      ((ℓ ∘ w) (t + τ) + (-1) * (ℓ ∘ w) (t - τ) - ((1 + (-1)) * (ℓ ∘ w) t +
        (1 - (-1)) * τ * derivWithin (ℓ ∘ w) I t)) / (2 * τ) by
    simp only [Function.comp_apply, map_sub, map_smul, smul_eq_mul, hd1]
    field_simp [h2τ.ne']; ring, abs_div, abs_of_pos h2τ]
  exact (div_le_div_of_nonneg_right hibp h2τ.le).trans_eq (by field_simp [hτ.ne'])

/-- Second-order symmetric central-difference remainder bound for $u \in C^3([0, \bar{t}], E)$. -/
theorem norm_centralDiff_sub_derivWithin_le_of_contDiffOn_three {t_bar : ℝ}
    (ht_bar : 0 < t_bar) {u : ℝ → E} (hu : ContDiffOn ℝ 3 u (Icc 0 t_bar)) :
    ∃ C ≥ 0, ∀ {t τ : ℝ}, 0 < τ → t - τ ∈ Icc 0 t_bar → t + τ ∈ Icc 0 t_bar →
      ‖(2 * τ)⁻¹ • (u (t + τ) - u (t - τ)) - derivWithin u (Icc 0 t_bar) t‖ ≤ C * τ ^ 2 := by
  let I := Icc (0 : ℝ) t_bar; have hu_ud := uniqueDiffOn_Icc ht_bar
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_bar.le)
    (hu.continuousOn_iteratedDerivWithin (m := 3) le_rfl hu_ud).norm
  have hlip : LipschitzOnWith ⟨‖iteratedDerivWithin 3 u I s₀‖, norm_nonneg _⟩
      (iteratedDerivWithin 2 u I) I :=
    (convex_Icc 0 t_bar).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := iteratedDerivWithin 3 u I) (fun s hs ↦ by
        have hd := (hu.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
          hu_ud s hs).hasDerivWithinAt
        rwa [← iteratedDerivWithin_succ] at hd) (fun s hs ↦ by exact_mod_cast hmax hs)
  exact norm_centralDiff_sub_derivWithin_le_of_lipschitz_second_deriv ht_bar
    (hu.of_le (by norm_num)) hlip

/-- Second-order Schwarz second-difference remainder bound on $[0, \bar{t}]$ when
$u \in C^3([0, \bar{t}], E)$ has Lipschitz third derivative. -/
theorem norm_secondDiff_sub_iteratedDerivWithin_two_le {t_bar : ℝ} (ht_bar : 0 < t_bar)
    {u : ℝ → E} (hu : ContDiffOn ℝ 3 u (Icc 0 t_bar)) {L : ℝ≥0}
    (hL : LipschitzOnWith L (iteratedDerivWithin 3 u (Icc 0 t_bar)) (Icc 0 t_bar)) :
    ∃ C ≥ 0, ∀ {t τ : ℝ}, 0 < τ → t - τ ∈ Icc 0 t_bar → t + τ ∈ Icc 0 t_bar →
      ‖(τ ^ 2)⁻¹ • (u (t + τ) - 2 • u t + u (t - τ)) -
          iteratedDerivWithin 2 u (Icc 0 t_bar) t‖ ≤ C * τ ^ 2 := by
  let I := Icc (0 : ℝ) t_bar
  refine ⟨(L : ℝ), NNReal.coe_nonneg L, fun {t τ} hτ hm hp ↦
    NormedSpace.norm_le_dual_bound ℝ _ (by positivity) (fun ℓ ↦ ?_)⟩
  have ht : t ∈ I := ⟨by linarith [hm.1, hp.1], by linarith [hm.2, hp.2]⟩
  let g := ℓ ∘ u; have hg : ContDiffOn ℝ 3 g I := ℓ.contDiff.comp_contDiffOn hu
  have heq2 := iteratedDerivWithin_comp_clm ht_bar hu ℓ (k := 2) (by norm_num)
  have hK := lipschitz_iteratedDerivWithin_comp_clm ht_bar hu hL ℓ
  let d := fun j ↦ iteratedDerivWithin j g I
  let Ω := fun θ ↦ d 0 (t + τ * θ) + d 0 (t - τ * θ) +
    τ * (1 - θ) * (d 1 (t + τ * θ) - d 1 (t - τ * θ)) +
    (τ ^ 2 * (1 - θ) ^ 2 / 2) * (d 2 (t + τ * θ) + d 2 (t - τ * θ))
  let Ω' := fun θ ↦ (τ ^ 3 * (1 - θ) ^ 2 / 2) * (d 3 (t + τ * θ) - d 3 (t - τ * θ))
  obtain ⟨hc0p, hc0m⟩ := continuousOn_shift_iterated ht_bar hg (j := 0) (by norm_num) hm hp
  obtain ⟨hc1p, hc1m⟩ := continuousOn_shift_iterated ht_bar hg (j := 1) (by norm_num) hm hp
  obtain ⟨hc2p, hc2m⟩ := continuousOn_shift_iterated ht_bar hg (j := 2) (by norm_num) hm hp
  obtain ⟨hc3p, hc3m⟩ := continuousOn_shift_iterated ht_bar hg (j := 3) (by norm_num) hm hp
  have hc_sq : ContinuousOn (fun θ : ℝ ↦ (1 - θ) ^ 2) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).pow 2
  have hdΩ : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt Ω (Ω' θ) θ := fun θ hθ ↦ by
    obtain ⟨hd0p, hd0m⟩ := hasDerivAt_shift_iterated hg (j := 0) (by norm_num) hτ hm hp hθ
    obtain ⟨hd1p, hd1m⟩ := hasDerivAt_shift_iterated hg (j := 1) (by norm_num) hτ hm hp hθ
    obtain ⟨hd2p, hd2m⟩ := hasDerivAt_shift_iterated hg (j := 2) (by norm_num) hτ hm hp hθ
    have h1θ : HasDerivAt (fun s ↦ τ * (1 - s)) (-τ) θ := by
      simpa using ((hasDerivAt_id' θ).const_sub (1 : ℝ)).const_mul τ
    have h2θ : HasDerivAt (fun s ↦ τ ^ 2 * (1 - s) ^ 2 / 2) (-τ ^ 2 * (1 - θ)) θ :=
      ((((hasDerivAt_id' θ).const_sub (1 : ℝ)).pow 2).const_mul (τ ^ 2) |>.div_const 2).congr_deriv
        (by ring)
    exact (((hd0p.add hd0m).add (h1θ.mul (hd1p.sub hd1m))).add
      (h2θ.mul (hd2p.add hd2m))).congr_deriv (by dsimp [Ω']; ring)
  have hnum : |Ω 1 - Ω 0| ≤ (‖ℓ‖ * (L : ℝ)) * τ ^ 4 :=
    abs_sub_unit_le_of_hasDerivAt (((hc0p.add hc0m).add
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul (hc1p.sub hc1m))).add
      (((continuousOn_const.mul hc_sq).div_const 2).mul (hc2p.add hc2m))) hdΩ
      (((continuousOn_const.mul hc_sq).div_const 2).mul (hc3p.sub hc3m)) (fun θ hθ ↦ by
      obtain ⟨hp_m, hm_m⟩ := shift_mem_Icc hm hp hθ
      have hθ0 : 0 ≤ θ := hθ.1; have h1_sq_le : (1 - θ) ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
      have hdist : |(t + τ * θ) - (t - τ * θ)| ≤ 2 * τ := by
        rw [show (t + τ * θ) - (t - τ * θ) = 2 * τ * θ by ring, abs_of_nonneg (by positivity)]
        nlinarith [hθ.2]
      have hbd := (hK _ hp_m _ hm_m).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul (show τ ^ 3 * (1 - θ) ^ 2 / 2 ≤ τ ^ 3 * 1 / 2 by gcongr) hbd (abs_nonneg _)
        (by positivity)).trans_eq (by ring))
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ; have hd2 : d 2 t = ℓ (iteratedDerivWithin 2 u I t) :=
    heq2 ht
  rw [Real.norm_eq_abs, show ℓ ((τ ^ 2)⁻¹ • (u (t + τ) - 2 • u t + u (t - τ)) -
      iteratedDerivWithin 2 u I t) = (Ω 1 - Ω 0) / τ ^ 2 by
    simp only [Ω, d, g, Function.comp_apply, map_sub, map_add, map_smul, map_nsmul, smul_eq_mul,
      nsmul_eq_mul, iteratedDerivWithin_zero, mul_one, mul_zero, add_zero, sub_zero, sub_self, hd2]
    field_simp [hτ2.ne']; ring, abs_div, abs_of_pos hτ2]
  exact (div_le_div_of_nonneg_right hnum hτ2.le).trans_eq (by field_simp [hτ.ne'])

/-- Starting-step Taylor remainder bound
$\|w(\tau) - (w(0) + \tau w'(0) + \frac{\tau^2}{2} w''(0))\| \le L \tau^3$ on $[0, \bar{t}]$. -/
theorem norm_taylorStepOne_sub_le {t_bar : ℝ} (ht_bar : 0 < t_bar) {w : ℝ → E}
    (hw : ContDiffOn ℝ 2 w (Icc 0 t_bar)) {L : ℝ≥0}
    (hL : LipschitzOnWith L (iteratedDerivWithin 2 w (Icc 0 t_bar)) (Icc 0 t_bar))
    {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ t_bar) :
    ‖w τ - (w 0 + τ • derivWithin w (Icc 0 t_bar) 0 +
        (τ ^ 2 / 2) • iteratedDerivWithin 2 w (Icc 0 t_bar) 0)‖ ≤ (L : ℝ) * τ ^ 3 := by
  let I := Icc (0 : ℝ) t_bar; have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, ht_bar.le⟩
  refine NormedSpace.norm_le_dual_bound ℝ _ (by positivity) (fun ℓ ↦ ?_)
  let g := ℓ ∘ w; have hg : ContDiffOn ℝ 2 g I := ℓ.contDiff.comp_contDiffOn hw
  have heq1 := iteratedDerivWithin_comp_clm ht_bar hw ℓ (k := 1) (by norm_num)
  have heq2 := iteratedDerivWithin_comp_clm ht_bar hw ℓ (k := 2) le_rfl
  have hK := lipschitz_iteratedDerivWithin_comp_clm ht_bar hw hL ℓ
  let d := fun j ↦ iteratedDerivWithin j g I
  have hc_d : ∀ j ≤ 2, ContinuousOn (fun θ : ℝ ↦ d j (τ * θ)) (Icc 0 1) := fun j hj ↦
    (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc ht_bar)).comp
      (continuousOn_const.mul continuousOn_id)
      (fun _ hθ ↦ ⟨mul_nonneg hτ.le hθ.1, by nlinarith [hθ.2]⟩)
  let Φ₀ := fun θ ↦ d 0 (τ * θ) + τ * (1 - θ) * d 1 (τ * θ) + (τ ^ 2 * (1 - θ) ^ 2 / 2) * d 2 0
  let Φ₀' := fun θ ↦ τ ^ 2 * (1 - θ) * (d 2 (τ * θ) - d 2 0)
  have hd_d : ∀ j < 2, ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ d j (τ * s))
      (d (j + 1) (τ * θ) * τ) θ := fun j hj θ hθ ↦
    (hg.hasDerivAt_iteratedDerivWithin (k := j) (by exact_mod_cast hj)
      (Icc_mem_nhds (mul_pos hτ hθ.1) (by nlinarith [hθ.2]))).comp θ
      (((hasDerivAt_id' θ).const_mul τ).congr_deriv (by ring))
  have hdΦ₀ : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ₀ (Φ₀' θ) θ := fun θ hθ ↦ by
    have h1θ : HasDerivAt (fun s ↦ τ * (1 - s)) (-τ) θ := by
      simpa using ((hasDerivAt_id' θ).const_sub (1 : ℝ)).const_mul τ
    exact (((hd_d 0 (by norm_num) θ hθ).add (h1θ.mul (hd_d 1 (by norm_num) θ hθ))).add
      (((((hasDerivAt_id' θ).const_sub (1 : ℝ)).pow 2).const_mul (τ ^ 2) |>.div_const 2).mul_const
        (d 2 0))).congr_deriv (by dsimp [Φ₀']; ring)
  have hd1 : derivWithin g I 0 = ℓ (derivWithin w I 0) := by
    simpa [g, iteratedDerivWithin_one] using heq1 h0
  have hd2 : d 2 0 = ℓ (iteratedDerivWithin 2 w I 0) := heq2 h0
  rw [Real.norm_eq_abs, show ℓ (w τ - (w 0 + τ • derivWithin w I 0 +
      (τ ^ 2 / 2) • iteratedDerivWithin 2 w I 0)) = Φ₀ 1 - Φ₀ 0 by
    simp only [Φ₀, d, g, Function.comp_apply, map_sub, map_add, map_smul, smul_eq_mul,
      iteratedDerivWithin_zero, iteratedDerivWithin_one, mul_zero, mul_one, sub_self, sub_zero,
      ← hd1, ← hd2]; ring]
  refine (abs_sub_unit_le_of_hasDerivAt (B := (‖ℓ‖ * (L : ℝ)) * τ ^ 3)
    (((hc_d 0 (by norm_num)).add ((continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id)).mul (hc_d 1 (by norm_num)))).add
      (((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).div_const 2).mul
        continuousOn_const)) hdΦ₀
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
      ((hc_d 2 (by norm_num)).sub continuousOn_const)) (fun θ hθ ↦ ?_)).trans_eq (by ring)
  have hdist : |τ * θ - 0| ≤ τ := by
    rw [sub_zero, abs_of_nonneg (mul_nonneg hτ.le hθ.1)]; nlinarith [hθ.2]
  have hbd := (hK _ ⟨mul_nonneg hτ.le hθ.1, by nlinarith [hθ.2]⟩ 0 h0).trans
    (mul_le_mul_of_nonneg_left hdist (by positivity))
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ), abs_of_nonneg (sub_nonneg.mpr hθ.2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (show 1 - θ ≤ 1 by linarith [hθ.1]) (sq_nonneg τ))
    hbd (abs_nonneg _) (by positivity)).trans_eq (by ring)

end DualBounds

private def HasBddLip (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∃ M ≥ 0, ∀ x ∈ s, |f x| ≤ M) ∧ ∃ L ≥ 0, ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * |x - y|
private lemma hasBddLip_of_contDiffOn_Icc {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 R)) : HasBddLip (Icc 0 R) f := by
  have hne := nonempty_Icc.mpr hR
  obtain ⟨s₀, _, hmax₀⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_abs.comp_continuousOn hf.continuousOn)
  refine ⟨⟨|f s₀|, abs_nonneg _, fun s hs ↦ hmax₀ hs⟩, ?_⟩
  rcases hR.eq_or_lt with rfl | hR_pos
  · refine ⟨0, le_rfl, fun x hx y hy ↦ ?_⟩
    rw [show x - y = 0 by linarith [hx.1, hx.2, hy.1, hy.2], show x = y by
      linarith [hx.1, hx.2, hy.1, hy.2], sub_self, abs_zero, zero_mul]
  · obtain ⟨s₁, _, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne (continuous_abs.comp_continuousOn
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hR_pos) le_rfl))
    refine ⟨|derivWithin f (Icc 0 R) s₁|, abs_nonneg _, fun x hx y hy ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf.differentiableOn one_ne_zero s hs).hasDerivWithinAt)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hmax₁ hs) hy hx
private lemma HasBddLip.add {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HasBddLip s f) (hg : HasBddLip s g) : HasBddLip s (fun x ↦ f x + g x) := by
  obtain ⟨⟨Mf, hMf, hbf⟩, ⟨Lf, hLf, hlf⟩⟩ := hf; obtain ⟨⟨Mg, hMg, hbg⟩, ⟨Lg, hLg, hlg⟩⟩ := hg
  refine ⟨⟨Mf + Mg, by positivity, fun x hx ↦
      (abs_add_le _ _).trans (add_le_add (hbf x hx) (hbg x hx))⟩,
    ⟨Lf + Lg, by positivity, fun x hx y hy ↦ ?_⟩⟩
  rw [show (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hlf x hx y hy) (hlg x hx y hy)).trans_eq (by ring))
private lemma HasBddLip.mul {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : HasBddLip s f) (hg : HasBddLip s g) : HasBddLip s (fun x ↦ f x * g x) := by
  obtain ⟨⟨Mf, hMf, hbf⟩, ⟨Lf, hLf, hlf⟩⟩ := hf; obtain ⟨⟨Mg, hMg, hbg⟩, ⟨Lg, hLg, hlg⟩⟩ := hg
  refine ⟨⟨Mf * Mg, by positivity, fun x hx ↦ by
      rw [abs_mul]; exact mul_le_mul (hbf x hx) (hbg x hx) (abs_nonneg _) hMf⟩,
    ⟨Lf * Mg + Mf * Lg, by positivity, fun x hx y hy ↦ ?_⟩⟩
  rw [show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact (add_le_add
    (mul_le_mul (hlf x hx y hy) (hbg x hx) (abs_nonneg _) (mul_nonneg hLf (abs_nonneg _)))
    (mul_le_mul (hbf y hy) (hlg x hx y hy) (abs_nonneg _) hMf)).trans_eq (by ring)
private lemma HasBddLip.comp {s t : Set ℝ} {g f : ℝ → ℝ}
    (hg : HasBddLip t g) (hf : HasBddLip s f) (hmaps : MapsTo f s t) : HasBddLip s (g ∘ f) := by
  obtain ⟨⟨Mg, hMg, hbg⟩, ⟨Lg, hLg, hlg⟩⟩ := hg; obtain ⟨_, ⟨Lf, hLf, hlf⟩⟩ := hf
  refine ⟨⟨Mg, hMg, fun x hx ↦ hbg (f x) (hmaps hx)⟩,
    ⟨Lg * Lf, by positivity, fun x hx y hy ↦ (hlg (f x) (hmaps hx) (f y) (hmaps hy)).trans
      ((mul_le_mul_of_nonneg_left (hlf x hx y hy) hLg).trans_eq (by ring))⟩⟩

/-- Second-order centered-difference bound for $\psi \circ \zeta$ when
$\psi \in C^2([0, \infty))$ has locally Lipschitz second derivative and
$\zeta \in C^3([0, \bar{t}])$ is nonnegative. -/
theorem exists_abs_centralDiff_comp_sub_derivWithin_le {t_bar : ℝ} (ht_bar : 0 < t_bar)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Ici 0))
    (hψ_lip : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K (iteratedDerivWithin 2 ψ (Ici 0)) (Icc 0 R))
    {ζ : ℝ → ℝ} (hζ : ContDiffOn ℝ 3 ζ (Icc 0 t_bar)) (hζ_nn : ∀ t ∈ Icc 0 t_bar, 0 ≤ ζ t) :
    ∃ C ≥ 0, ∀ {t τ : ℝ}, 0 < τ → t - τ ∈ Icc 0 t_bar → t + τ ∈ Icc 0 t_bar →
      |(ψ (ζ (t + τ)) - ψ (ζ (t - τ))) / (2 * τ) -
          derivWithin (ψ ∘ ζ) (Icc 0 t_bar) t| ≤ C * τ ^ 2 := by
  let I := Icc (0 : ℝ) t_bar; have hu := uniqueDiffOn_Icc ht_bar
  obtain ⟨t_max, ht_max, hζ_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_bar.le)
    hζ.continuousOn
  let R := ζ t_max; have hR : 0 ≤ R := hζ_nn t_max ht_max
  have hmaps_R : MapsTo ζ I (Icc 0 R) := fun t ht ↦ ⟨hζ_nn t ht, hζ_max ht⟩
  have hmaps_Ici : MapsTo ζ I (Ici 0) := fun t ht ↦ hζ_nn t ht
  have hw : ContDiffOn ℝ 2 (ψ ∘ ζ) I := hψ.comp (hζ.of_le (by norm_num)) hmaps_Ici
  let ψ1 := derivWithin ψ (Ici 0); let ψ2 := iteratedDerivWithin 2 ψ (Ici 0)
  let ζ1 := derivWithin ζ I; let ζ2 := iteratedDerivWithin 2 ζ I
  have hd_ψ : ∀ y ∈ Ici (0 : ℝ), HasDerivWithinAt ψ (ψ1 y) (Ici 0) y := fun y hy ↦
    ((hψ.of_le one_le_two).differentiableOn one_ne_zero y hy).hasDerivWithinAt
  have hd_ψ1 : ∀ y ∈ Ici (0 : ℝ), HasDerivWithinAt ψ1 (ψ2 y) (Ici 0) y := fun y hy ↦ by
    simpa [ψ1, ψ2, iteratedDerivWithin_one, iteratedDerivWithin_succ] using
      (hψ.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Ici 0) y hy).hasDerivWithinAt
  have hd_ζ : ∀ s ∈ I, HasDerivWithinAt ζ (ζ1 s) I s := fun s hs ↦
    ((hζ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hd_ζ1 : ∀ s ∈ I, HasDerivWithinAt ζ1 (ζ2 s) I s := fun s hs ↦ by
    simpa [ζ1, ζ2, iteratedDerivWithin_one, iteratedDerivWithin_succ] using
      (hζ.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hu s hs).hasDerivWithinAt
  have heq_w1 : EqOn (derivWithin (ψ ∘ ζ) I) (fun s ↦ ψ1 (ζ s) * ζ1 s) I := fun s hs ↦
    ((hd_ψ (ζ s) (hζ_nn s hs)).comp s (hd_ζ s hs) hmaps_Ici).derivWithin (hu s hs)
  have heq_w2 : EqOn (iteratedDerivWithin 2 (ψ ∘ ζ) I)
      (fun s ↦ (ψ2 (ζ s) * ζ1 s) * ζ1 s + ψ1 (ζ s) * ζ2 s) I := fun s hs ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr heq_w1 (heq_w1 hs)]
    exact (((hd_ψ1 (ζ s) (hζ_nn s hs)).comp s (hd_ζ s hs) hmaps_Ici).mul
      (hd_ζ1 s hs)).derivWithin (hu s hs)
  have hζ1_c2 : ContDiffOn ℝ 2 ζ1 I := by
    simpa [ζ1, show (3 : ℕ∞ω) = 2 + 1 from rfl] using hζ.derivWithin hu (m := 2) le_rfl
  have hζ2_c1 : ContDiffOn ℝ 1 ζ2 I := (by
    simpa [show (2 : ℕ∞ω) = 1 + 1 from rfl] using hζ1_c2.derivWithin hu (m := 1) le_rfl :
      ContDiffOn ℝ 1 (derivWithin ζ1 I) I).congr (fun _ _ ↦ by
      dsimp only [ζ2]; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
        iteratedDerivWithin_one])
  obtain ⟨s_ψ2, _, hmax_ψ2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    ((continuous_abs.comp_continuousOn (hψ.continuousOn_iteratedDerivWithin (m := 2) le_rfl
      (uniqueDiffOn_Ici 0))).mono Icc_subset_Ici_self)
  obtain ⟨Kψ2, hKψ2⟩ := hψ_lip R hR
  have hb_ψ2 : HasBddLip (Icc 0 R) ψ2 := ⟨⟨|ψ2 s_ψ2|, abs_nonneg _, fun s hs ↦ hmax_ψ2 hs⟩,
    ⟨Kψ2, NNReal.coe_nonneg Kψ2, fun x hx y hy ↦ by
      simpa [Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp hKψ2 x hx y hy⟩⟩
  have hb_ζ := hasBddLip_of_contDiffOn_Icc ht_bar.le (hζ.of_le (by norm_num))
  have hb_ζ1 := hasBddLip_of_contDiffOn_Icc ht_bar.le (hζ1_c2.of_le one_le_two)
  obtain ⟨_, ⟨L, hL_nn, hL⟩⟩ := (((hb_ψ2.comp hb_ζ hmaps_R).mul hb_ζ1).mul hb_ζ1).add
    (((hasBddLip_of_contDiffOn_Icc hR ((contDiffOn_one_derivWithin_Ici hψ).mono
      Icc_subset_Ici_self)).comp hb_ζ hmaps_R).mul (hasBddLip_of_contDiffOn_Icc ht_bar.le hζ2_c1))
  obtain ⟨C, hC_nn, hC⟩ := norm_centralDiff_sub_derivWithin_le_of_lipschitz_second_deriv ht_bar hw
    (lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx y hy ↦ by
      rw [Real.coe_toNNReal L hL_nn, Real.dist_eq, Real.dist_eq, heq_w2 hx, heq_w2 hy]
      exact hL x hx y hy))
  exact ⟨C, hC_nn, fun {t τ} hτ hm hp ↦ by
    simpa only [Real.norm_eq_abs, Function.comp_apply, smul_eq_mul, div_eq_inv_mul] using
      hC hτ hm hp⟩

end NormedSpaceTaylor

/-! ### 3. Lacunary `C^2` Aliasing Function for Erratum 4 -/

section LacunaryPsi2

private noncomputable def lacMode (m : ℕ) (s : ℝ) : ℝ :=
  ((3200000 : ℝ) ^ (m + 1))⁻¹ * Real.sin (((400 : ℝ) ^ (m + 1)) * (2 * Real.pi) * (s - 1))
private noncomputable def lacModeDeriv (m : ℕ) (s : ℝ) : ℝ :=
  (2 * Real.pi) * ((8000 : ℝ) ^ (m + 1))⁻¹ *
    Real.cos (((400 : ℝ) ^ (m + 1)) * (2 * Real.pi) * (s - 1))

/-- Explicit rational-power geometric Weierstrass function
$\psi_2(s) = 2 + 2s + \sum_{m=0}^\infty 3200000^{-(m+1)} \sin(400^{m+1} \cdot 2\pi (s - 1))$. -/
noncomputable def lacunaryPsi2 (s : ℝ) : ℝ := 2 + 2 * s + ∑' m : ℕ,
  ((3200000 : ℝ) ^ (m + 1))⁻¹ * Real.sin (((400 : ℝ) ^ (m + 1)) * (2 * Real.pi) * (s - 1))

/-- Explicit series formula for `lacunaryPsi2`. -/
theorem lacunaryPsi2_def (s : ℝ) : lacunaryPsi2 s = 2 + 2 * s + ∑' m : ℕ,
    ((3200000 : ℝ) ^ (m + 1))⁻¹ * Real.sin (((400 : ℝ) ^ (m + 1)) * (2 * Real.pi) * (s - 1)) :=
  by rfl

private lemma summable_inv_pow_succ {r : ℝ} (hr : 1 < r) :
    Summable (fun m : ℕ ↦ (r ^ (m + 1))⁻¹) :=
  ((summable_geometric_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hr.le))
    (inv_lt_one_of_one_lt₀ hr)).mul_left r⁻¹).congr (fun m ↦ by rw [pow_succ', mul_inv, inv_pow])
private lemma abs_tsum_le_of_inv_pow_succ {g : ℕ → ℝ} {c r : ℝ} (hr : 1 < r)
    (hg : ∀ m, ‖g m‖ ≤ c * (r ^ (m + 1))⁻¹) : |∑' m, g m| ≤ c * (r - 1)⁻¹ := by
  have hsum_b := (summable_inv_pow_succ hr).mul_left c
  have hsum_n : Summable (fun m ↦ ‖g m‖) := .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg hsum_b
  have htsum : (∑' m : ℕ, (r ^ (m + 1))⁻¹) = (r - 1)⁻¹ := by
    rw [show (fun m : ℕ ↦ (r ^ (m + 1))⁻¹) = fun m : ℕ ↦ r⁻¹ * (r⁻¹) ^ m by
      ext m; rw [pow_succ', mul_inv, inv_pow], tsum_mul_left,
      tsum_geometric_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hr.le))
        (inv_lt_one_of_one_lt₀ hr)]
    field_simp [(zero_lt_one.trans hr).ne', (sub_ne_zero.mpr hr.ne')]
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsum_n).trans
    ((Summable.tsum_le_tsum hg hsum_n hsum_b).trans_eq (by rw [tsum_mul_left, htsum]))
private lemma hasDerivAt_lacMode (m : ℕ) (s : ℝ) :
    HasDerivAt (lacMode m) (lacModeDeriv m s) s := by
  let freq : ℝ := ((400 : ℝ) ^ (m + 1)) * (2 * Real.pi)
  refine (((Real.hasDerivAt_sin (freq * (s - 1))).comp s
    (by simpa using ((hasDerivAt_id' s).sub_const (1 : ℝ)).const_mul freq)).const_mul
    (((3200000 : ℝ) ^ (m + 1))⁻¹)).congr_deriv ?_
  dsimp only [lacModeDeriv, freq]
  have h400_ne : (400 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show (3200000 : ℝ) ^ (m + 1) = (400 : ℝ) ^ (m + 1) * (8000 : ℝ) ^ (m + 1) by
    rw [← mul_pow]; norm_num, mul_inv]; field_simp [h400_ne]
private lemma hasDerivAt_lacModeDeriv (m : ℕ) (s : ℝ) :
    HasDerivAt (lacModeDeriv m) (-(2 * Real.pi) ^ 2 * ((20 : ℝ) ^ (m + 1))⁻¹ *
      Real.sin (((400 : ℝ) ^ (m + 1)) * (2 * Real.pi) * (s - 1))) s := by
  let freq : ℝ := ((400 : ℝ) ^ (m + 1)) * (2 * Real.pi)
  refine (((Real.hasDerivAt_cos (freq * (s - 1))).comp s
    (by simpa using ((hasDerivAt_id' s).sub_const (1 : ℝ)).const_mul freq)).const_mul
    ((2 * Real.pi) * ((8000 : ℝ) ^ (m + 1))⁻¹)).congr_deriv ?_
  dsimp only [freq]; have h400_ne : (400 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show (8000 : ℝ) ^ (m + 1) = (400 : ℝ) ^ (m + 1) * (20 : ℝ) ^ (m + 1) by
    rw [← mul_pow]; norm_num, mul_inv]; field_simp [h400_ne]
private lemma norm_lacMode_le (m : ℕ) (s : ℝ) :
    ‖lacMode m s‖ ≤ ((3200000 : ℝ) ^ (m + 1))⁻¹ := by
  rw [Real.norm_eq_abs, lacMode, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
private lemma norm_lacModeDeriv_le (m : ℕ) (s : ℝ) :
    ‖lacModeDeriv m s‖ ≤ (2 * Real.pi) * ((8000 : ℝ) ^ (m + 1))⁻¹ := by
  rw [Real.norm_eq_abs, lacModeDeriv, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)

/-- Global $C^2(\mathbb{R})$ regularity of `lacunaryPsi2`. -/
theorem contDiff_lacunaryPsi2 : ContDiff ℝ 2 lacunaryPsi2 := by
  change ContDiff ℝ 2 (fun s ↦ (2 + 2 * s) + ∑' m : ℕ, lacMode m s)
  let v : ℕ → ℕ → ℝ
    | 0, m => ((3200000 : ℝ) ^ (m + 1))⁻¹
    | 1, m => (2 * Real.pi) * ((8000 : ℝ) ^ (m + 1))⁻¹
    | _, m => (2 * Real.pi) ^ 2 * ((20 : ℝ) ^ (m + 1))⁻¹
  have hv : ∀ k : ℕ, (k : ℕ∞) ≤ 2 → Summable (v k)
    | 0, _ => summable_inv_pow_succ (by norm_num)
    | 1, _ => (summable_inv_pow_succ (by norm_num)).mul_left _
    | _ + 2, _ => (summable_inv_pow_succ (by norm_num)).mul_left _
  have hf_smooth : ∀ m : ℕ, ContDiff ℝ 2 (lacMode m) := fun _ ↦ contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  refine (contDiff_const.add (contDiff_const.mul contDiff_id)).add (contDiff_tsum hf_smooth hv ?_)
  intro k m s hk; rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hk_nat : k ≤ 2 := by exact_mod_cast hk
  interval_cases k
  · rw [iteratedDeriv_zero]; exact norm_lacMode_le m s
  · rw [iteratedDeriv_one, (hasDerivAt_lacMode m s).deriv]; exact norm_lacModeDeriv_le m s
  · have hd1 : deriv (lacMode m) = lacModeDeriv m :=
      funext (fun x ↦ (hasDerivAt_lacMode m x).deriv)
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hd1,
      (hasDerivAt_lacModeDeriv m s).deriv, Real.norm_eq_abs, neg_mul, neg_mul, abs_neg,
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (by simp [v])

/-- $C^2([0, \infty))$ regularity of `lacunaryPsi2`. -/
theorem contDiffOn_lacunaryPsi2 : ContDiffOn ℝ 2 lacunaryPsi2 (Ici 0) :=
  contDiff_lacunaryPsi2.contDiffOn
/-- Strict positivity of `lacunaryPsi2` on $[0, \infty)$. -/
theorem lacunaryPsi2_pos {s : ℝ} (hs : 0 ≤ s) : 0 < lacunaryPsi2 s := by
  have hbd := abs_tsum_le_of_inv_pow_succ (c := 1) (r := 3200000) (by norm_num)
    (fun m ↦ by simpa using norm_lacMode_le m s)
  change 0 < 2 + 2 * s + ∑' m : ℕ, lacMode m s; linarith [(abs_le.mp hbd).1]
/-- Nonnegativity of `lacunaryPsi2` on $[0, \infty)$. -/
theorem lacunaryPsi2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ lacunaryPsi2 s := (lacunaryPsi2_pos hs).le

private lemma hasDerivAt_lacunaryPsi2 (s : ℝ) :
    HasDerivAt lacunaryPsi2 (2 + ∑' m : ℕ, lacModeDeriv m s) s := by
  have h_lin : HasDerivAt (fun x : ℝ ↦ 2 + 2 * x) 2 s := by
    simpa using ((hasDerivAt_id' s).const_mul (2 : ℝ)).const_add (2 : ℝ)
  have h_sum0 := Summable.of_norm_bounded (summable_inv_pow_succ (by norm_num))
    (fun m ↦ norm_lacMode_le m 0)
  exact h_lin.add (hasDerivAt_tsum ((summable_inv_pow_succ (by norm_num)).mul_left _)
    hasDerivAt_lacMode norm_lacModeDeriv_le h_sum0 s)

/-- Global strict monotonicity of `lacunaryPsi2` on $\mathbb{R}$. -/
theorem strictMono_lacunaryPsi2 : StrictMono lacunaryPsi2 := by
  refine strictMono_of_deriv_pos (fun s ↦ ?_); rw [(hasDerivAt_lacunaryPsi2 s).deriv]
  have hbd := abs_tsum_le_of_inv_pow_succ (c := 2 * Real.pi) (r := 8000) (by norm_num)
    (fun m ↦ norm_lacModeDeriv_le m s)
  linarith [(abs_le.mp hbd).1, Real.pi_lt_four]
/-- Monotonicity of `lacunaryPsi2` on $[0, \infty)$. -/
theorem monotoneOn_lacunaryPsi2 : MonotoneOn lacunaryPsi2 (Ici 0) :=
  strictMono_lacunaryPsi2.monotone.monotoneOn _

private lemma nonneg_of_hasDerivAt_Ici {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hd_diff : Differentiable ℝ f := fun t ↦ (hd t).differentiableAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hd_diff.continuous.continuousOn
    hd_diff.differentiableOn (fun t ht ↦ by rw [(hd t).deriv]; exact hnn t (interior_subset ht))
  simpa [hf0] using hmono self_mem_Ici hx hx
private lemma abs_sin_sub_id_le_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin x - x| ≤ x ^ 3 / 6 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht ↦
    nonneg_of_hasDerivAt_Ici (by simp) (fun u ↦ (hasDerivAt_id' u).sub (Real.hasDerivAt_sin u))
      (fun u _ ↦ by linarith [Real.cos_le_one u]) ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 2 / 2 - (1 - Real.cos t) := fun t ht ↦
    nonneg_of_hasDerivAt_Ici (by simp) (fun u ↦ ((((hasDerivAt_id' u).pow 2).div_const 2).sub
      ((Real.hasDerivAt_cos u).const_sub 1)).congr_deriv (by ring)) h1 ht
  have h3 : 0 ≤ x ^ 3 / 6 - (x - Real.sin x) :=
    nonneg_of_hasDerivAt_Ici (by simp) (fun u ↦ ((((hasDerivAt_id' u).pow 3).div_const 6).sub
      ((hasDerivAt_id' u).sub (Real.hasDerivAt_sin u))).congr_deriv (by ring)) h2 hx
  rw [abs_sub_comm, abs_of_nonneg (h1 x hx)]; linarith
private lemma sum_twenty_pow_succ_le (K : ℕ) :
    19 * (∑ m ∈ Finset.range K, (20 : ℝ) ^ (m + 1)) ≤ (20 : ℝ) ^ (K + 1) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [show (20 : ℝ) ^ (K + 1) + 19 * (20 : ℝ) ^ (K + 1) = (20 : ℝ) ^ (K + 2) by ring]
private lemma high_freq_lacMode_diff {M m : ℕ} (hm : M - 1 ≤ m) (hM : 1 ≤ M) (k : ℕ) :
    let τ : ℝ := ((400 ^ M : ℕ) : ℝ)⁻¹
    (lacMode m (1 + ((k + 1 : ℕ) : ℝ) * τ) - lacMode m (1 + ((k - 1 : ℕ) : ℝ) * τ)) /
      (2 * τ) - lacModeDeriv m (1 + (k : ℝ) * τ) = -(2 * Real.pi) * ((8000 : ℝ) ^ (m + 1))⁻¹ := by
  intro τ; have hsplit : m + 1 = (m + 1 - M) + M := by omega
  let N : ℕ := 400 ^ (m + 1 - M)
  have hratio : ((400 : ℝ) ^ (m + 1)) * τ = (N : ℝ) := by
    dsimp only [τ, N]; rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    conv_lhs => rw [hsplit]
    rw [pow_add, mul_inv_cancel_right₀ (pow_ne_zero M (by norm_num))]
  have hphase : ∀ j : ℕ, ((400 : ℝ) ^ (m + 1)) * (2 * Real.pi) * ((1 + (j : ℝ) * τ) - 1) =
      ((N * j : ℕ) : ℝ) * (2 * Real.pi) := fun j ↦ by
    rw [show ((400 : ℝ) ^ (m + 1)) * (2 * Real.pi) * ((1 + (j : ℝ) * τ) - 1) =
      (((400 : ℝ) ^ (m + 1)) * τ) * (j : ℝ) * (2 * Real.pi) by ring, hratio]; push_cast; rfl
  have hsin_nat : ∀ r : ℕ, Real.sin ((r : ℝ) * (2 * Real.pi)) = 0 := fun r ↦ by
    simpa using Real.sin_add_nat_mul_two_pi 0 r
  rw [lacMode, hphase (k + 1), hsin_nat, mul_zero, lacMode, hphase (k - 1), hsin_nat,
    mul_zero, lacModeDeriv, hphase k, Real.cos_nat_mul_two_pi, mul_one, sub_zero, zero_div,
    zero_sub, neg_mul]
private lemma low_freq_lacMode_diff_le {M : ℕ} (m k : ℕ) (hk : 1 ≤ k) :
    let τ : ℝ := ((400 ^ M : ℕ) : ℝ)⁻¹
    |(lacMode m (1 + ((k + 1 : ℕ) : ℝ) * τ) - lacMode m (1 + ((k - 1 : ℕ) : ℝ) * τ)) /
      (2 * τ) - lacModeDeriv m (1 + (k : ℝ) * τ)| ≤
      (4 * Real.pi ^ 3 / 3) * (20 : ℝ) ^ (m + 1) * (((400 : ℝ) ^ M)⁻¹) ^ 2 := by
  intro τ; have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hτ_eq : τ = ((400 : ℝ) ^ M)⁻¹ := by dsimp [τ]; norm_cast
  let freq : ℝ := ((400 : ℝ) ^ (m + 1)) * (2 * Real.pi)
  let α : ℝ := freq * ((k : ℝ) * τ); let β : ℝ := freq * τ
  have hβ_pos : 0 < β := by dsimp [β, freq]; positivity
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
  have hpow_A : ((3200000 : ℝ) ^ (m + 1))⁻¹ * freq = (2 * Real.pi) * ((8000 : ℝ) ^ (m + 1))⁻¹ := by
    dsimp [freq]; have h400_ne : (400 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show (3200000 : ℝ) ^ (m + 1) = (400 : ℝ) ^ (m + 1) * (8000 : ℝ) ^ (m + 1) by
      rw [← mul_pow]; norm_num, mul_inv]; field_simp [h400_ne]
  have hid : (lacMode m (1 + ((k + 1 : ℕ) : ℝ) * τ) -
      lacMode m (1 + ((k - 1 : ℕ) : ℝ) * τ)) / (2 * τ) - lacModeDeriv m (1 + (k : ℝ) * τ) =
      (2 * Real.pi) * ((8000 : ℝ) ^ (m + 1))⁻¹ * Real.cos α * ((Real.sin β - β) / β) := by
    dsimp only [lacMode, lacModeDeriv]
    rw [show freq * ((1 + ((k + 1 : ℕ) : ℝ) * τ) - 1) = α + β by push_cast; dsimp [α, β]; ring,
      show freq * ((1 + ((k - 1 : ℕ) : ℝ) * τ) - 1) = α - β by rw [hk_sub]; dsimp [α, β]; ring,
      show freq * ((1 + (k : ℝ) * τ) - 1) = α by dsimp [α]; ring, ← mul_sub,
      show Real.sin (α + β) - Real.sin (α - β) = 2 * Real.cos α * Real.sin β by
        rw [Real.sin_add, Real.sin_sub]; ring, ← hpow_A]
    have h2τ_ne : 2 * τ ≠ 0 := (mul_pos two_pos hτ_pos).ne'; have hβ_ne : β ≠ 0 := hβ_pos.ne'
    have hβ_def : β = freq * τ := rfl; field_simp [h2τ_ne, hβ_ne]; rw [hβ_def]; ring
  rw [hid, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), abs_div, abs_of_pos hβ_pos]
  have hsin_bd : |Real.sin β - β| / β ≤ β ^ 2 / 6 :=
    (div_le_div_of_nonneg_right (abs_sin_sub_id_le_cube_div_six hβ_pos.le) hβ_pos.le).trans_eq
      (by field_simp [hβ_pos.ne'])
  have h20 : ((8000 : ℝ) ^ (m + 1))⁻¹ * (((400 : ℝ) ^ (m + 1)) ^ 2) = (20 : ℝ) ^ (m + 1) := by
    rw [show ((400 : ℝ) ^ (m + 1)) ^ 2 = (8000 : ℝ) ^ (m + 1) * (20 : ℝ) ^ (m + 1) by
      rw [← pow_mul, mul_comm, pow_mul, ← mul_pow]; norm_num,
      inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one α) (by positivity)) hsin_bd
    (by positivity) (by positivity)).trans_eq (by rw [← h20, ← hτ_eq]; dsimp [β, freq]; ring)

/-- Uniform grid aliasing bound for `lacunaryPsi2` at grid nodes $t_k = k\tau$. -/
theorem lacunaryPsi2_centralDiff_sub_deriv_le {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    let n : ℕ := 400 ^ M; let τ : ℝ := (n : ℝ)⁻¹
    (lacunaryPsi2 (1 + ((k + 1 : ℕ) : ℝ) * τ) - lacunaryPsi2 (1 + ((k - 1 : ℕ) : ℝ) * τ)) /
      (2 * τ) - deriv lacunaryPsi2 (1 + (k : ℝ) * τ) ≤ -4 * ((8000 : ℝ) ^ M)⁻¹ := by
  intro n τ; have hτ_pos : 0 < τ := by dsimp [τ, n]; positivity
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
  let s_p := 1 + ((k + 1 : ℕ) : ℝ) * τ; let s_m := 1 + ((k - 1 : ℕ) : ℝ) * τ
  let s_0 := 1 + (k : ℝ) * τ
  let δ : ℕ → ℝ := fun m ↦ (lacMode m s_p - lacMode m s_m) / (2 * τ) - lacModeDeriv m s_0
  have hsum_p := Summable.of_norm_bounded (summable_inv_pow_succ (by norm_num))
    (fun m ↦ norm_lacMode_le m s_p)
  have hsum_m := Summable.of_norm_bounded (summable_inv_pow_succ (by norm_num))
    (fun m ↦ norm_lacMode_le m s_m)
  have hsum_d := Summable.of_norm_bounded ((summable_inv_pow_succ (by norm_num)).mul_left _)
    (fun m ↦ norm_lacModeDeriv_le m s_0)
  have hsum_δ : Summable δ := ((hsum_p.sub hsum_m).div_const (2 * τ)).sub hsum_d
  have hlin_cancel : ((2 + 2 * s_p) - (2 + 2 * s_m)) / (2 * τ) = 2 := by
    dsimp [s_p, s_m]; push_cast; rw [hk_sub]; field_simp [hτ_pos.ne']; ring
  have h_total : (lacunaryPsi2 s_p - lacunaryPsi2 s_m) / (2 * τ) - deriv lacunaryPsi2 s_0 =
      ∑' m : ℕ, δ m := by
    rw [lacunaryPsi2_def, lacunaryPsi2_def, (hasDerivAt_lacunaryPsi2 s_0).deriv]
    change ((2 + 2 * s_p + ∑' m, lacMode m s_p) - (2 + 2 * s_m + ∑' m, lacMode m s_m)) /
      (2 * τ) - (2 + ∑' m, lacModeDeriv m s_0) = ∑' m, δ m
    rw [show ((2 + 2 * s_p + ∑' m, lacMode m s_p) - (2 + 2 * s_m + ∑' m, lacMode m s_m)) /
        (2 * τ) - (2 + ∑' m, lacModeDeriv m s_0) = (((2 + 2 * s_p) - (2 + 2 * s_m)) / (2 * τ) -
        2) + (((∑' m, lacMode m s_p) - (∑' m, lacMode m s_m)) / (2 * τ) -
        ∑' m, lacModeDeriv m s_0) by ring, hlin_cancel, sub_self, zero_add,
      ← hsum_p.tsum_sub hsum_m, ← tsum_div_const,
      ← ((hsum_p.sub hsum_m).div_const (2 * τ)).tsum_sub hsum_d]
  rw [h_total, ← hsum_δ.sum_add_tsum_nat_add M]
  have htail_nonpos : (∑' r : ℕ, δ (r + M)) ≤ 0 := tsum_nonpos (fun r ↦ by
    have hval := high_freq_lacMode_diff (M := M) (m := r + M) (by omega) hM k
    dsimp only [δ, s_p, s_m, s_0, τ, n] at hval ⊢
    rw [hval]; linarith [show 0 ≤ (2 * Real.pi) * ((8000 : ℝ) ^ (r + M + 1))⁻¹ by positivity])
  have hrange_split :
      (∑ m ∈ Finset.range M, δ m) = (∑ m ∈ Finset.range (M - 1), δ m) + δ (M - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hM).symm]; exact Finset.sum_range_succ δ (M - 1)
  have hres : δ (M - 1) = -(2 * Real.pi) * ((8000 : ℝ) ^ M)⁻¹ := by
    have hval := high_freq_lacMode_diff (le_refl (M - 1)) hM k
    dsimp only [δ, s_p, s_m, s_0, τ, n] at hval ⊢; rwa [Nat.sub_add_cancel hM] at hval
  have hlow_sum :
      ∑ m ∈ Finset.range (M - 1), δ m ≤ (4 * Real.pi ^ 3 / 57) * ((8000 : ℝ) ^ M)⁻¹ := by
    have hgeom := sum_twenty_pow_succ_le (M - 1); rw [Nat.sub_add_cancel hM] at hgeom
    have h400_sq : (((400 : ℝ) ^ M)⁻¹) ^ 2 * (20 : ℝ) ^ M = ((8000 : ℝ) ^ M)⁻¹ := by
      rw [inv_pow, show ((400 : ℝ) ^ M) ^ 2 = (20 : ℝ) ^ M * (8000 : ℝ) ^ M by
        rw [← pow_mul, mul_comm M 2, pow_mul, ← mul_pow]; norm_num,
        mul_inv, mul_comm ((20 : ℝ) ^ M)⁻¹, inv_mul_cancel_right₀ (pow_ne_zero M (by norm_num))]
    refine (Finset.sum_le_sum (fun m _ ↦
      (le_abs_self _).trans (low_freq_lacMode_diff_le m k hk))).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show
      ∑ m ∈ Finset.range (M - 1), (20 : ℝ) ^ (m + 1) ≤ (20 : ℝ) ^ M / 19 by linarith)
      (by positivity)) (by positivity)).trans_eq ?_
    rw [show (4 * Real.pi ^ 3 / 3) * ((20 : ℝ) ^ M / 19) * (((400 : ℝ) ^ M)⁻¹) ^ 2 =
      (4 * Real.pi ^ 3 / 57) * ((((400 : ℝ) ^ M)⁻¹) ^ 2 * (20 : ℝ) ^ M) by ring, h400_sq]
  have hpi3 : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 := by
    have hpi_pos := Real.pi_pos; have hpi_lt := Real.pi_lt_d2; gcongr
  have hcoeff : 4 * Real.pi ^ 3 / 57 - 2 * Real.pi ≤ -4 := by linarith [Real.pi_gt_d2]
  rw [hrange_split, hres]
  exact (add_le_add (add_le_add hlow_sum le_rfl) htail_nonpos).trans
    ((le_of_eq (by ring : (4 * Real.pi ^ 3 / 57) * ((8000 : ℝ) ^ M)⁻¹ +
      -(2 * Real.pi) * ((8000 : ℝ) ^ M)⁻¹ + 0 =
      (4 * Real.pi ^ 3 / 57 - 2 * Real.pi) * ((8000 : ℝ) ^ M)⁻¹)).trans
      (mul_le_mul_of_nonneg_right hcoeff (by positivity)))

end LacunaryPsi2

end Papers.arxiv_2201_12345
