/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10245.GlobalCenter
public import Papers.arxiv_2210_10245.OpialMonotonicity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sharp Global-Center Parameter Threshold and v2 Additions (`arXiv:2210.10245v2`)

Sharp global-center parameter characterization for the planar potential system
$$x'(t) = -y(t), \qquad y'(t) = g_\lambda(x(t)) = x(t) + \lambda \sin(x(t)),$$
together with uniqueness of the equilibrium zero $x = 0$ of $g_\lambda$ on $[-1, \lambda_m)$,
certified numerical bounds on the critical point $x_0 \approx 4.4934094579$ satisfying
$\tan x_0 = x_0$ in $(\pi, 3\pi / 2)$ and the critical parameter threshold
$\lambda_m = -x_0 / \sin x_0 \approx 4.6033388488$, non-degeneracy of the global center for
$\lambda \in (-1, \lambda_m)$, nilpotency of the Jacobian at $\lambda = -1$, and the odd-force
formulation of Opial's monotonicity theorem.

## Main declarations

* **Critical root and threshold**:
  `Papers.arxiv_2210_10245.existsUnique_tan_eq_self_Ioo_pi_two_pi`,
  `Papers.arxiv_2210_10245.criticalGlobalPoint`,
  `Papers.arxiv_2210_10245.criticalGlobalParam`,
  `Papers.arxiv_2210_10245.criticalGlobalParam_le_neg_div_sin`.
* **Sharp global-center locus & unique equilibrium**:
  `Papers.arxiv_2210_10245.isGlobalPotentialParam_iff_mem_Ico`,
  `Papers.arxiv_2210_10245.isPlanarCenter_potentialSystem_iff_mem_Ico`,
  `Papers.arxiv_2210_10245.potentialSystemForce_eq_zero_iff_of_mem_Ico`,
  `Papers.arxiv_2210_10245.existsUnique_zero_potentialSystemForce_of_mem_Ico`,
  `Papers.arxiv_2210_10245.existsUnique_zero_potentialSystemForce_of_mem_Icc`.
* **Certified Taylor bounds**:
  `Papers.arxiv_2210_10245.criticalGlobalPoint_bounds`,
  `Papers.arxiv_2210_10245.criticalGlobalParam_bounds`,
  `Papers.arxiv_2210_10245.not_isGlobalPotentialParam_literal_overshoot`.
* **Simple-center & nilpotent linearizations, and odd-force Opial lemma**:
  `Papers.arxiv_2210_10245.isNonDegenerateGlobalCenter_potentialSystem_of_mem_Ioo`,
  `Papers.arxiv_2210_10245.nilpotentLinearPart_potentialSystem_neg_one`,
  `Papers.arxiv_2210_10245.opial_monotone_of_odd_globalCenter`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - Lines 115–130 (`\eqref{SP}`): `isGlobalPotentialParam_iff_mem_Ico`,
    `isPlanarCenter_potentialSystem_iff_mem_Ico`,
    `isNonDegenerateGlobalCenter_potentialSystem_of_mem_Ioo`,
    `nilpotentLinearPart_potentialSystem_neg_one`.
  - Lines 164–187 (`Lemma \ref{PHDPH}`): `existsUnique_tan_eq_self_Ioo_pi_two_pi`,
    `criticalGlobalPoint`, `criticalGlobalParam`, `criticalGlobalPoint_bounds`,
    `criticalGlobalParam_bounds`, `not_isGlobalPotentialParam_literal_overshoot`,
    `potentialSystemForce_eq_zero_iff_of_mem_Ico`,
    `existsUnique_zero_potentialSystemForce_of_mem_Ico`,
    `existsUnique_zero_potentialSystemForce_of_mem_Icc`,
    `isNonDegenerateGlobalCenter_potentialSystem_of_mem_Ioo`.
  - Lines 210–214 (`Lemma \ref{OLEMA}`): `opial_monotone_of_odd_globalCenter`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Part 1: Unique root of `tan x = x` in `(π, 2π)` and minimal threshold `λ_m` -/

private noncomputable def tanRootAux (x : ℝ) : ℝ :=
  x * Real.cos x - Real.sin x

private lemma continuous_tanRootAux : Continuous tanRootAux :=
  (continuous_id.mul Real.continuous_cos).sub Real.continuous_sin

private lemma hasDerivAt_tanRootAux (x : ℝ) :
    HasDerivAt tanRootAux (-x * Real.sin x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.cos t)
      (1 * Real.cos x + x * (-Real.sin x)) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
  exact (h1.sub (Real.hasDerivAt_sin x)).congr_deriv (by ring)

private lemma sin_neg_of_mem_Ioo_pi_two_pi {x : ℝ}
    (hx : x ∈ Set.Ioo Real.pi (2 * Real.pi)) : Real.sin x < 0 := by
  have hpos : 0 < Real.sin (x - Real.pi) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Real.sin_sub_pi] at hpos
  linarith

private lemma cos_neg_of_mem_Ioo_pi_three_halves_pi {x : ℝ}
    (hx : x ∈ Set.Ioo Real.pi (3 * Real.pi / 2)) : Real.cos x < 0 := by
  have hpos : 0 < Real.cos (x - Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  rw [Real.cos_sub_pi] at hpos
  linarith

private lemma strictMonoOn_tanRootAux :
    StrictMonoOn tanRootAux (Set.Icc Real.pi (2 * Real.pi)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc Real.pi (2 * Real.pi))
    continuous_tanRootAux.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_tanRootAux x).deriv]
  have hsin := sin_neg_of_mem_Ioo_pi_two_pi hx
  have hxpos : 0 < x := lt_trans Real.pi_pos hx.1
  nlinarith

private lemma tanRootAux_pi : tanRootAux Real.pi = -Real.pi := by
  simp [tanRootAux, Real.cos_pi, Real.sin_pi]

private lemma tanRootAux_three_halves_pi : tanRootAux (3 * Real.pi / 2) = 1 := by
  have harg : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  simp [tanRootAux, harg, Real.cos_add_pi, Real.sin_add_pi]

private lemma tanRootAux_eq_zero_of_tan_eq {x : ℝ}
    (hx : x ∈ Set.Ioo Real.pi (2 * Real.pi)) (htan : Real.tan x = x) :
    tanRootAux x = 0 := by
  have hcos_ne : Real.cos x ≠ 0 := by
    intro hcos
    rw [Real.tan_eq_sin_div_cos, hcos, div_zero] at htan
    linarith [hx.1, Real.pi_pos]
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos_ne] at htan
  rw [tanRootAux, htan, sub_self]

/-- Existence and uniqueness of the root `x₀ ∈ (π, 2π)` of `tan x = x` (which in fact lies in
`(π, 3π / 2)`). -/
theorem existsUnique_tan_eq_self_Ioo_pi_two_pi :
    ∃! x₀ ∈ Set.Ioo Real.pi (2 * Real.pi), Real.tan x₀ = x₀ := by
  have hle : Real.pi ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (tanRootAux Real.pi) (tanRootAux (3 * Real.pi / 2)) := by
    rw [tanRootAux_pi, tanRootAux_three_halves_pi]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, zero_lt_one⟩
  obtain ⟨x₀, hx₀_Ioo, hx₀_eq⟩ :=
    intermediate_value_Ioo hle continuous_tanRootAux.continuousOn hmem0
  have hx₀_Ioo2 : x₀ ∈ Set.Ioo Real.pi (2 * Real.pi) :=
    ⟨hx₀_Ioo.1, hx₀_Ioo.2.trans (by linarith [Real.pi_pos])⟩
  have hcos_ne : Real.cos x₀ ≠ 0 :=
    (cos_neg_of_mem_Ioo_pi_three_halves_pi hx₀_Ioo).ne
  have htan₀ : Real.tan x₀ = x₀ := by
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos_ne]
    exact (sub_eq_zero.mp hx₀_eq).symm
  refine ⟨x₀, ⟨hx₀_Ioo2, htan₀⟩, fun y ⟨hy_Ioo, hytan⟩ ↦ ?_⟩
  have hy_eq : tanRootAux y = 0 := tanRootAux_eq_zero_of_tan_eq hy_Ioo hytan
  exact strictMonoOn_tanRootAux.injOn (Ioo_subset_Icc_self hy_Ioo)
    (Ioo_subset_Icc_self hx₀_Ioo2) (hy_eq.trans hx₀_eq.symm)

/-- Unique root `x₀ ∈ (π, 2π)` of `tan x = x`. -/
noncomputable def criticalGlobalPoint : ℝ :=
  Classical.choose existsUnique_tan_eq_self_Ioo_pi_two_pi.exists

theorem criticalGlobalPoint_def :
    criticalGlobalPoint =
      Classical.choose existsUnique_tan_eq_self_Ioo_pi_two_pi.exists := by rfl

/-- Critical global-center threshold `λ_m = -x₀ / sin x₀ ≈ 4.603338849`. -/
noncomputable def criticalGlobalParam : ℝ :=
  -criticalGlobalPoint / Real.sin criticalGlobalPoint

theorem criticalGlobalParam_def :
    criticalGlobalParam = -criticalGlobalPoint / Real.sin criticalGlobalPoint := by rfl

theorem criticalGlobalPoint_mem_Ioo :
    criticalGlobalPoint ∈ Set.Ioo Real.pi (2 * Real.pi) :=
  (Classical.choose_spec existsUnique_tan_eq_self_Ioo_pi_two_pi.exists).1

theorem tan_criticalGlobalPoint : Real.tan criticalGlobalPoint = criticalGlobalPoint :=
  (Classical.choose_spec existsUnique_tan_eq_self_Ioo_pi_two_pi.exists).2

private lemma tanRootAux_criticalGlobalPoint : tanRootAux criticalGlobalPoint = 0 :=
  tanRootAux_eq_zero_of_tan_eq criticalGlobalPoint_mem_Ioo tan_criticalGlobalPoint

theorem criticalGlobalPoint_mem_Ioo_three_halves_pi :
    criticalGlobalPoint ∈ Set.Ioo Real.pi (3 * Real.pi / 2) := by
  refine ⟨criticalGlobalPoint_mem_Ioo.1, ?_⟩
  have hx₀_Icc : criticalGlobalPoint ∈ Set.Icc Real.pi (2 * Real.pi) :=
    Ioo_subset_Icc_self criticalGlobalPoint_mem_Ioo
  have h3_Icc : 3 * Real.pi / 2 ∈ Set.Icc Real.pi (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  by_contra hge
  push Not at hge
  have hmono := strictMonoOn_tanRootAux.monotoneOn h3_Icc hx₀_Icc hge
  rw [tanRootAux_three_halves_pi, tanRootAux_criticalGlobalPoint] at hmono
  linarith

theorem sin_criticalGlobalPoint_neg : Real.sin criticalGlobalPoint < 0 :=
  sin_neg_of_mem_Ioo_pi_two_pi criticalGlobalPoint_mem_Ioo

theorem cos_criticalGlobalPoint_neg : Real.cos criticalGlobalPoint < 0 :=
  cos_neg_of_mem_Ioo_pi_three_halves_pi criticalGlobalPoint_mem_Ioo_three_halves_pi

theorem one_lt_criticalGlobalParam : 1 < criticalGlobalParam := by
  rw [criticalGlobalParam_def]
  have hsin_neg := sin_criticalGlobalPoint_neg
  have hpos_den : 0 < -Real.sin criticalGlobalPoint := neg_pos.mpr hsin_neg
  have hle_one : -Real.sin criticalGlobalPoint ≤ 1 := by
    linarith [Real.neg_one_le_sin criticalGlobalPoint]
  have hlt_x : -Real.sin criticalGlobalPoint < criticalGlobalPoint := by
    linarith [criticalGlobalPoint_mem_Ioo.1, Real.two_le_pi]
  rw [show -criticalGlobalPoint / Real.sin criticalGlobalPoint =
      criticalGlobalPoint / (-Real.sin criticalGlobalPoint) by ring,
    lt_div_iff₀ hpos_den]
  linarith

theorem potentialSystemForce_criticalGlobalParam_criticalGlobalPoint :
    potentialSystemForce criticalGlobalParam criticalGlobalPoint = 0 := by
  rw [potentialSystemForce_apply, criticalGlobalParam_def]
  have hne : Real.sin criticalGlobalPoint ≠ 0 := sin_criticalGlobalPoint_neg.ne
  field_simp [hne]
  ring

theorem deriv_potentialSystemForce_criticalGlobalParam_criticalGlobalPoint :
    1 + criticalGlobalParam * Real.cos criticalGlobalPoint = 0 := by
  rw [criticalGlobalParam_def]
  have hne : Real.sin criticalGlobalPoint ≠ 0 := sin_criticalGlobalPoint_neg.ne
  have haux : criticalGlobalPoint * Real.cos criticalGlobalPoint =
      Real.sin criticalGlobalPoint := sub_eq_zero.mp tanRootAux_criticalGlobalPoint
  field_simp [hne]
  linarith

/-- Minimality of `λ_m`: for every `x ∈ (π, 2π)`, `λ_m ≤ -x / sin x`. -/
theorem criticalGlobalParam_le_neg_div_sin :
    ∀ x ∈ Set.Ioo Real.pi (2 * Real.pi), criticalGlobalParam ≤ -x / Real.sin x := by
  let f : ℝ → ℝ := fun t ↦ -t / Real.sin t
  have hf_cont : ContinuousOn f (Set.Ioo Real.pi (2 * Real.pi)) :=
    continuousOn_id.neg.div Real.continuous_sin.continuousOn
      fun t ht ↦ (sin_neg_of_mem_Ioo_pi_two_pi ht).ne
  have hf_deriv : ∀ t ∈ Set.Ioo Real.pi (2 * Real.pi),
      HasDerivAt f (tanRootAux t / Real.sin t ^ 2) t := fun t ht ↦ by
    have hsin_ne : Real.sin t ≠ 0 := (sin_neg_of_mem_Ioo_pi_two_pi ht).ne
    have hd := (hasDerivAt_neg t).fun_div (Real.hasDerivAt_sin t) hsin_ne
    refine hd.congr_deriv ?_
    simp only [tanRootAux]
    ring
  have hx₀ := criticalGlobalPoint_mem_Ioo
  have hanti : StrictAntiOn f (Set.Ioc Real.pi criticalGlobalPoint) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc Real.pi criticalGlobalPoint)
      (hf_cont.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt hx₀.2⟩) fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    have ht_Ioo : t ∈ Set.Ioo Real.pi (2 * Real.pi) := ⟨ht.1, ht.2.trans hx₀.2⟩
    rw [(hf_deriv t ht_Ioo).deriv]
    have hnum : tanRootAux t < 0 := by
      rw [← tanRootAux_criticalGlobalPoint]
      exact strictMonoOn_tanRootAux (Ioo_subset_Icc_self ht_Ioo)
        (Ioo_subset_Icc_self hx₀) ht.2
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero (sin_neg_of_mem_Ioo_pi_two_pi ht_Ioo).ne)
  have hmono : StrictMonoOn f (Set.Ico criticalGlobalPoint (2 * Real.pi)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico criticalGlobalPoint (2 * Real.pi))
      (hf_cont.mono fun t ht ↦ ⟨hx₀.1.trans_le ht.1, ht.2⟩) fun t ht ↦ ?_
    rw [interior_Ico] at ht
    have ht_Ioo : t ∈ Set.Ioo Real.pi (2 * Real.pi) := ⟨hx₀.1.trans ht.1, ht.2⟩
    rw [(hf_deriv t ht_Ioo).deriv]
    have hnum : 0 < tanRootAux t := by
      rw [← tanRootAux_criticalGlobalPoint]
      exact strictMonoOn_tanRootAux (Ioo_subset_Icc_self hx₀)
        (Ioo_subset_Icc_self ht_Ioo) ht.1
    exact div_pos hnum (sq_pos_of_ne_zero (sin_neg_of_mem_Ioo_pi_two_pi ht_Ioo).ne)
  intro x hx
  rw [criticalGlobalParam_def]
  change f criticalGlobalPoint ≤ f x
  rcases le_or_gt x criticalGlobalPoint with hle | hgt
  · exact hanti.antitoneOn ⟨hx.1, hle⟩ ⟨hx₀.1, le_rfl⟩ hle
  · exact hmono.monotoneOn ⟨le_rfl, hx₀.2⟩ ⟨hgt.le, hx.2⟩ hgt.le

/-! ### Part 2: Sharp global-center locus `[-1, λ_m)` -/

/-- Exact global-center locus: `x + λ sin x > 0` for all `x > 0` if and only if
`λ ∈ [-1, λ_m)`. -/
theorem isGlobalPotentialParam_iff_mem_Ico (lam : ℝ) :
    IsGlobalPotentialParam lam ↔ lam ∈ Set.Ico (-1 : ℝ) criticalGlobalParam := by
  refine ⟨fun hlam ↦ ⟨hlam.neg_one_le, ?_⟩, fun hlam ↦ ?_⟩
  · have hpos := hlam criticalGlobalPoint (lt_trans Real.pi_pos criticalGlobalPoint_mem_Ioo.1)
    have h0 := potentialSystemForce_criticalGlobalParam_criticalGlobalPoint
    rw [potentialSystemForce_apply] at hpos h0
    have hprod : 0 < (lam - criticalGlobalParam) * Real.sin criticalGlobalPoint := by linarith
    nlinarith [sin_criticalGlobalPoint_neg]
  · rcases le_or_gt lam 1 with hle1 | hgt1
    · exact isGlobalPotentialParam_of_mem_Icc ⟨hlam.1, hle1⟩
    · intro x hx
      rw [potentialSystemForce_apply]
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      let k : ℤ := ⌊x / (2 * Real.pi)⌋
      let y : ℝ := x - (k : ℝ) * (2 * Real.pi)
      have hk_nn : (0 : ℤ) ≤ k := Int.floor_nonneg.mpr (div_nonneg hx.le h2pi_pos.le)
      have hk_real_nn : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg hk_nn
      have hy_nn : 0 ≤ y := by
        have hk_le := Int.floor_le (x / (2 * Real.pi))
        dsimp only [y, k]
        nlinarith [mul_div_cancel₀ x h2pi_pos.ne']
      have hy_lt : y < 2 * Real.pi := by
        have hlt := Int.lt_floor_add_one (x / (2 * Real.pi))
        dsimp only [y, k]
        nlinarith [mul_div_cancel₀ x h2pi_pos.ne']
      have hy_le_x : y ≤ x := by
        dsimp only [y]
        nlinarith
      have hsin_eq : Real.sin x = Real.sin y := by
        have hx_eq : x = y + (k : ℝ) * (2 * Real.pi) := by dsimp only [y]; ring
        rw [hx_eq, Real.sin_add_int_mul_two_pi]
      rw [hsin_eq]
      rcases le_or_gt y Real.pi with hypi | hypi
      · have hsin_nn : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy_nn hypi
        nlinarith
      · have hy_Ioo : y ∈ Set.Ioo Real.pi (2 * Real.pi) := ⟨hypi, hy_lt⟩
        have hsin_neg := sin_neg_of_mem_Ioo_pi_two_pi hy_Ioo
        have hmin := criticalGlobalParam_le_neg_div_sin y hy_Ioo
        have hlam_lt : lam < -y / Real.sin y := lt_of_lt_of_le hlam.2 hmin
        have hneg_sin_pos : 0 < -Real.sin y := neg_pos.mpr hsin_neg
        rw [show -y / Real.sin y = y / (-Real.sin y) by ring, lt_div_iff₀ hneg_sin_pos] at hlam_lt
        linarith

/-- Canonical `Dynamics` characterization: `(0, 0)` is a planar center of
`potentialPlanarVec (potentialSystemForce lam)` with maximal period annulus `Set.univ` if and
only if `λ ∈ [-1, λ_m)`. -/
theorem isPlanarCenter_potentialSystem_iff_mem_Ico (lam : ℝ) :
    (Dynamics.IsPlanarCenter (potentialPlanarVec (potentialSystemForce lam)) Set.univ (0, 0) ∧
      Dynamics.periodAnnulus (potentialPlanarVec (potentialSystemForce lam)) Set.univ (0, 0) =
        Set.univ) ↔
      lam ∈ Set.Ico (-1 : ℝ) criticalGlobalParam :=
  (isPlanarCenter_potentialSystem_iff lam).symm.trans (isGlobalPotentialParam_iff_mem_Ico lam)

/-- For every `λ ∈ [-1, λ_m)`, `x + λ sin x = 0` holds if and only if `x = 0`
(`main.tex` line 184). -/
theorem potentialSystemForce_eq_zero_iff_of_mem_Ico {lam x : ℝ}
    (hlam : lam ∈ Set.Ico (-1 : ℝ) criticalGlobalParam) :
    potentialSystemForce lam x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx, potentialSystemForce_apply]⟩
  have hgp : IsGlobalPotentialParam lam := (isGlobalPotentialParam_iff_mem_Ico lam).mpr hlam
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hpos := hgp (-x) (neg_pos.mpr hlt)
    rw [potentialSystemForce_apply, Real.sin_neg] at hpos
    rw [potentialSystemForce_apply] at hx
    linarith
  · rfl
  · linarith [hgp x hgt]

/-- Unique equilibrium zero of `g_λ(x) = x + λ sin x` at `x = 0` for `λ ∈ [-1, λ_m)`
(`main.tex` line 184). -/
theorem existsUnique_zero_potentialSystemForce_of_mem_Ico {lam : ℝ}
    (hlam : lam ∈ Set.Ico (-1 : ℝ) criticalGlobalParam) :
    ∃! x : ℝ, potentialSystemForce lam x = 0 :=
  ⟨0, by simp [potentialSystemForce_apply],
    fun _ hx ↦ (potentialSystemForce_eq_zero_iff_of_mem_Ico hlam).mp hx⟩

/-- Unique equilibrium zero of `g_λ(x) = x + λ sin x` at `x = 0` for `λ ∈ [-1, 1]`
(`main.tex` line 184). -/
theorem existsUnique_zero_potentialSystemForce_of_mem_Icc {lam : ℝ}
    (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) :
    ∃! x : ℝ, potentialSystemForce lam x = 0 :=
  existsUnique_zero_potentialSystemForce_of_mem_Ico
    ⟨hlam.1, hlam.2.trans_lt one_lt_criticalGlobalParam⟩

/-! ### Part 3: Alternating Taylor bounds and certified numerical enclosures -/

private noncomputable def cosTerm (u : ℝ) (n : ℕ) : ℝ :=
  u ^ (2 * n) / ((2 * n).factorial : ℝ)

private noncomputable def sinTerm (u : ℝ) (n : ℕ) : ℝ :=
  u ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)

private lemma antitone_cosTerm {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Antitone (cosTerm u) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  dsimp only [cosTerm]
  have hpow : u ^ (2 * (n + 1)) ≤ u ^ (2 * n) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hu0 _) (by nlinarith)
  have hfac : ((2 * n).factorial : ℝ) ≤ ((2 * (n + 1)).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hfac_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  gcongr

private lemma antitone_sinTerm {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Antitone (sinTerm u) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  dsimp only [sinTerm]
  have hpow : u ^ (2 * (n + 1) + 1) ≤ u ^ (2 * n + 1) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hu0 _) (by nlinarith)
  have hfac : ((2 * n + 1).factorial : ℝ) ≤ ((2 * (n + 1) + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hfac_pos : (0 : ℝ) < ((2 * n + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  gcongr

private lemma cos_ge_even_sum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * cosTerm u i) ≤ Real.cos u := by
  have hfl : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * cosTerm u i)
      atTop (𝓝 (Real.cos u)) := by
    simpa only [cosTerm, mul_div_assoc] using (Real.hasSum_cos u).tendsto_sum_nat
  exact (antitone_cosTerm hu0 hu1).alternating_series_le_tendsto hfl k

private lemma cos_le_odd_sum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    Real.cos u ≤ ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * cosTerm u i := by
  have hfl : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * cosTerm u i)
      atTop (𝓝 (Real.cos u)) := by
    simpa only [cosTerm, mul_div_assoc] using (Real.hasSum_cos u).tendsto_sum_nat
  exact (antitone_cosTerm hu0 hu1).tendsto_le_alternating_series hfl k

private lemma sin_ge_even_sum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * sinTerm u i) ≤ Real.sin u := by
  have hfl : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * sinTerm u i)
      atTop (𝓝 (Real.sin u)) := by
    simpa only [sinTerm, mul_div_assoc] using (Real.hasSum_sin u).tendsto_sum_nat
  exact (antitone_sinTerm hu0 hu1).alternating_series_le_tendsto hfl k

private lemma sin_le_odd_sum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    Real.sin u ≤ ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * sinTerm u i := by
  have hfl : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * sinTerm u i)
      atTop (𝓝 (Real.sin u)) := by
    simpa only [sinTerm, mul_div_assoc] using (Real.hasSum_sin u).tendsto_sum_nat
  exact (antitone_sinTerm hu0 hu1).tendsto_le_alternating_series hfl k

private noncomputable def cosLower6 (u : ℝ) : ℝ :=
  1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800

private noncomputable def cosUpper7 (u : ℝ) : ℝ :=
  cosLower6 u + u ^ 12 / 479001600

private noncomputable def sinLower6 (u : ℝ) : ℝ :=
  u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800

private noncomputable def sinUpper7 (u : ℝ) : ℝ :=
  sinLower6 u + u ^ 13 / 6227020800

private lemma cosLower6_le_cos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    cosLower6 u ≤ Real.cos u := by
  have h := cos_ge_even_sum hu0 hu1 3
  have hpoly : (∑ i ∈ Finset.range (2 * 3), (-1 : ℝ) ^ i * cosTerm u i) = cosLower6 u := by
    simp only [cosLower6, cosTerm, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
    ring
  linarith

private lemma cos_le_cosUpper7 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.cos u ≤ cosUpper7 u := by
  have h := cos_le_odd_sum hu0 hu1 3
  have hpoly : (∑ i ∈ Finset.range (2 * 3 + 1), (-1 : ℝ) ^ i * cosTerm u i) = cosUpper7 u := by
    simp only [cosUpper7, cosLower6, cosTerm, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num [Nat.factorial]
    ring
  linarith

private lemma sinLower6_le_sin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    sinLower6 u ≤ Real.sin u := by
  have h := sin_ge_even_sum hu0 hu1 3
  have hpoly : (∑ i ∈ Finset.range (2 * 3), (-1 : ℝ) ^ i * sinTerm u i) = sinLower6 u := by
    simp only [sinLower6, sinTerm, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
    ring
  linarith

private lemma sin_le_sinUpper7 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.sin u ≤ sinUpper7 u := by
  have h := sin_le_odd_sum hu0 hu1 3
  have hpoly : (∑ i ∈ Finset.range (2 * 3 + 1), (-1 : ℝ) ^ i * sinTerm u i) = sinUpper7 u := by
    simp only [sinUpper7, sinLower6, sinTerm, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num [Nat.factorial]
    ring
  linarith

private lemma sin_eq_neg_cos_three_halves_pi_sub (x : ℝ) :
    Real.sin x = -Real.cos (3 * Real.pi / 2 - x) := by
  rw [show 3 * Real.pi / 2 - x = (Real.pi - x) + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.sin_pi_sub, neg_neg]

private lemma tanRootAux_eq_cos_sub_mul_sin (x : ℝ) :
    tanRootAux x = Real.cos (3 * Real.pi / 2 - x) - x * Real.sin (3 * Real.pi / 2 - x) := by
  have hcos : Real.cos x = -Real.sin (3 * Real.pi / 2 - x) := by
    rw [show 3 * Real.pi / 2 - x = (Real.pi - x) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_pi_sub, neg_neg]
  rw [tanRootAux, hcos, sin_eq_neg_cos_three_halves_pi_sub x]
  ring

private lemma pi_gt_d12 : (3.141592653589 : ℝ) < Real.pi := by
  linarith [Real.pi_gt_d20]

private lemma pi_lt_d12 : Real.pi < (3.141592653590 : ℝ) := by
  linarith [Real.pi_lt_d20]

/-- Certified enclosure `4.4934094578 < x₀ < 4.4934094580` (so `x₀ ≈ 4.493409458`). -/
theorem criticalGlobalPoint_bounds :
    (4.4934094578 : ℝ) < criticalGlobalPoint ∧ criticalGlobalPoint < (4.4934094580 : ℝ) := by
  have hpiL := pi_gt_d12
  have hpiR := pi_lt_d12
  have hx₀_Icc : criticalGlobalPoint ∈ Set.Icc Real.pi (2 * Real.pi) :=
    Ioo_subset_Icc_self criticalGlobalPoint_mem_Ioo
  let x₁ : ℝ := 4.4934094578
  let x₂ : ℝ := 4.4934094580
  have hx₁_Icc : x₁ ∈ Set.Icc Real.pi (2 * Real.pi) :=
    ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
  have hx₂_Icc : x₂ ∈ Set.Icc Real.pi (2 * Real.pi) :=
    ⟨by dsimp only [x₂]; linarith, by dsimp only [x₂]; linarith⟩
  have hψ₁ : tanRootAux x₁ < 0 := by
    let uL : ℝ := 3 * 3.141592653589 / 2 - x₁
    have huL0 : 0 ≤ uL := by norm_num [uL, x₁]
    have huL1 : uL ≤ 1 := by norm_num [uL, x₁]
    have hu_le : uL ≤ 3 * Real.pi / 2 - x₁ := by dsimp only [uL]; linarith
    have hu_pi2 : 3 * Real.pi / 2 - x₁ ≤ Real.pi / 2 := by dsimp only [x₁]; linarith
    have hcos_le : Real.cos (3 * Real.pi / 2 - x₁) ≤ Real.cos uL :=
      Real.cos_le_cos_of_nonneg_of_le_pi huL0 (hu_pi2.trans (by linarith [Real.pi_pos])) hu_le
    have hsin_le : Real.sin uL ≤ Real.sin (3 * Real.pi / 2 - x₁) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu_pi2 hu_le
    have hcos_ub := hcos_le.trans (cos_le_cosUpper7 huL0 huL1)
    have hsin_lb := (sinLower6_le_sin huL0 huL1).trans hsin_le
    have hnum : cosUpper7 uL - x₁ * sinLower6 uL < 0 := by
      dsimp only [cosUpper7, cosLower6, sinLower6, uL, x₁]
      norm_num
    rw [tanRootAux_eq_cos_sub_mul_sin]
    have hx₁_nn : 0 ≤ x₁ := by norm_num [x₁]
    have hmul := mul_le_mul_of_nonneg_left hsin_lb hx₁_nn
    exact lt_of_le_of_lt (sub_le_sub hcos_ub hmul) hnum
  have hψ₂ : 0 < tanRootAux x₂ := by
    let uR : ℝ := 3 * 3.141592653590 / 2 - x₂
    have hu0 : 0 ≤ 3 * Real.pi / 2 - x₂ := by dsimp only [x₂]; linarith
    have huR0 : 0 ≤ uR := by norm_num [uR, x₂]
    have huR1 : uR ≤ 1 := by norm_num [uR, x₂]
    have hu_le : 3 * Real.pi / 2 - x₂ ≤ uR := by dsimp only [uR]; linarith
    have huR_pi2 : uR ≤ Real.pi / 2 := by dsimp only [uR, x₂]; linarith
    have hcos_le : Real.cos uR ≤ Real.cos (3 * Real.pi / 2 - x₂) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hu0 (huR_pi2.trans (by linarith [Real.pi_pos])) hu_le
    have hsin_le : Real.sin (3 * Real.pi / 2 - x₂) ≤ Real.sin uR :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) huR_pi2 hu_le
    have hcos_lb := (cosLower6_le_cos huR0 huR1).trans hcos_le
    have hsin_ub := hsin_le.trans (sin_le_sinUpper7 huR0 huR1)
    have hnum : 0 < cosLower6 uR - x₂ * sinUpper7 uR := by
      dsimp only [cosLower6, sinUpper7, sinLower6, uR, x₂]
      norm_num
    rw [tanRootAux_eq_cos_sub_mul_sin]
    have hx₂_nn : 0 ≤ x₂ := by norm_num [x₂]
    have hmul := mul_le_mul_of_nonneg_left hsin_ub hx₂_nn
    exact lt_of_lt_of_le hnum (sub_le_sub hcos_lb hmul)
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hmono := strictMonoOn_tanRootAux.monotoneOn hx₀_Icc hx₁_Icc hle
    rw [tanRootAux_criticalGlobalPoint] at hmono
    linarith
  · by_contra hle; push Not at hle
    have hmono := strictMonoOn_tanRootAux.monotoneOn hx₂_Icc hx₀_Icc hle
    rw [tanRootAux_criticalGlobalPoint] at hmono
    linarith

private lemma neg_force_overshoot_at_midpoint :
    potentialSystemForce (4.60333884885 : ℝ) (4.493409458 : ℝ) < 0 := by
  have hpiR := pi_lt_d12
  let xm : ℝ := 4.493409458
  let uR : ℝ := 3 * 3.141592653590 / 2 - xm
  have hu0 : 0 ≤ 3 * Real.pi / 2 - xm := by dsimp only [xm]; linarith [pi_gt_d12]
  have huR0 : 0 ≤ uR := by norm_num [uR, xm]
  have huR1 : uR ≤ 1 := by norm_num [uR, xm]
  have hu_le : 3 * Real.pi / 2 - xm ≤ uR := by dsimp only [uR]; linarith
  have huR_pi : uR ≤ Real.pi := by dsimp only [uR, xm]; linarith [pi_gt_d12]
  have hcos_lb : cosLower6 uR ≤ Real.cos (3 * Real.pi / 2 - xm) :=
    (cosLower6_le_cos huR0 huR1).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hu0 huR_pi hu_le)
  have hnum : xm - 4.60333884885 * cosLower6 uR < 0 := by
    dsimp only [cosLower6, uR, xm]
    norm_num
  rw [potentialSystemForce_apply, sin_eq_neg_cos_three_halves_pi_sub]
  dsimp only [xm] at hcos_lb hnum
  have hmul := mul_le_mul_of_nonneg_left hcos_lb (by norm_num : (0 : ℝ) ≤ 4.60333884885)
  linarith

/-- Certified enclosure `4.603338848 < λ_m < 4.6033388489` (so `λ_m < 4.603338849`). -/
theorem criticalGlobalParam_bounds :
    (4.603338848 : ℝ) < criticalGlobalParam ∧ criticalGlobalParam < (4.6033388489 : ℝ) := by
  have hpiL := pi_gt_d12
  have hpiR := pi_lt_d12
  obtain ⟨hx_lb, hx_ub⟩ := criticalGlobalPoint_bounds
  refine ⟨?_, ?_⟩
  · let uMin : ℝ := 3 * 3.141592653589 / 2 - 4.4934094580
    have huMin0 : 0 ≤ uMin := by norm_num [uMin]
    have huMin1 : uMin ≤ 1 := by norm_num [uMin]
    have hu_le : uMin ≤ 3 * Real.pi / 2 - criticalGlobalPoint := by
      dsimp only [uMin]; linarith
    have hu_pi : 3 * Real.pi / 2 - criticalGlobalPoint ≤ Real.pi := by
      linarith [criticalGlobalPoint_mem_Ioo.1]
    have hcos_ub : Real.cos (3 * Real.pi / 2 - criticalGlobalPoint) ≤ cosUpper7 uMin :=
      (Real.cos_le_cos_of_nonneg_of_le_pi huMin0 hu_pi hu_le).trans (cos_le_cosUpper7 huMin0 huMin1)
    have hneg_sin_ub : -Real.sin criticalGlobalPoint ≤ cosUpper7 uMin := by
      rw [sin_eq_neg_cos_three_halves_pi_sub, neg_neg]
      exact hcos_ub
    have hnum : (4.603338848 : ℝ) * cosUpper7 uMin < 4.4934094578 := by
      dsimp only [cosUpper7, cosLower6, uMin]
      norm_num
    have hpos_den : 0 < -Real.sin criticalGlobalPoint := neg_pos.mpr sin_criticalGlobalPoint_neg
    rw [criticalGlobalParam_def, show -criticalGlobalPoint / Real.sin criticalGlobalPoint =
        criticalGlobalPoint / (-Real.sin criticalGlobalPoint) by ring,
      lt_div_iff₀ hpos_den]
    have hmul := mul_le_mul_of_nonneg_left hneg_sin_ub (by norm_num : (0 : ℝ) ≤ 4.603338848)
    linarith
  · have hm_Ioo : (4.493409458 : ℝ) ∈ Set.Ioo Real.pi (2 * Real.pi) :=
      ⟨by linarith, by linarith⟩
    have hmin := criticalGlobalParam_le_neg_div_sin 4.493409458 hm_Ioo
    have hsin_neg := sin_neg_of_mem_Ioo_pi_two_pi hm_Ioo
    have hneg_sin_pos : 0 < -Real.sin (4.493409458 : ℝ) := neg_pos.mpr hsin_neg
    have hforce := neg_force_overshoot_at_midpoint
    rw [potentialSystemForce_apply] at hforce
    have hlt_mid : -4.493409458 / Real.sin 4.493409458 < (4.60333884885 : ℝ) := by
      rw [show -(4.493409458 : ℝ) / Real.sin 4.493409458 =
          4.493409458 / (-Real.sin 4.493409458) by ring,
        div_lt_iff₀ hneg_sin_pos]
      linarith
    linarith

/-- The upper endpoint `λ = 4.6033388489` printed in `arXiv:2210.10245v2` exceeds `λ_m` and fails
`IsGlobalPotentialParam`. -/
theorem not_isGlobalPotentialParam_literal_overshoot :
    ¬ IsGlobalPotentialParam (4.6033388489 : ℝ) := by
  intro hlam
  rw [isGlobalPotentialParam_iff_mem_Ico] at hlam
  linarith [hlam.2, criticalGlobalParam_bounds.2]

/-! ### Part 4: Simple-center and nilpotent linearizations, and odd-force Opial lemma -/

private lemma fderiv_potentialPlanarVec_zero (lam : ℝ) :
    fderiv ℝ (potentialPlanarVec (potentialSystemForce lam)) (0, 0) =
      (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((1 + lam) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg
  have hd2_scalar : HasDerivAt (potentialSystemForce lam) (1 + lam) 0 := by
    simpa [Real.cos_zero] using hasDerivAt_potentialSystemForce lam 0
  have hd2 : HasFDerivAt (fun p : ℝ × ℝ ↦ potentialSystemForce lam p.1)
      ((1 + lam) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using
      hd2_scalar.comp_hasFDerivAt (0, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hL : HasFDerivAt (potentialPlanarVec (potentialSystemForce lam))
      ((-ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((1 + lam) • ContinuousLinearMap.fst ℝ ℝ ℝ))
      (0, 0) := by
    simpa [potentialPlanarVec_def] using hd1.prodMk hd2
  exact hL.fderiv

/-- Simple / non-degenerate global center characterization for `λ ∈ (-1, λ_m)`
(`\eqref{SP}` and `Lemma \ref{PHDPH}`, `main.tex` lines 127–128, 168–174): `(0, 0)` is a
non-degenerate planar center with maximal period annulus `Set.univ`, Jacobian determinant `1 + λ`,
trace `0`, and linearized square `J ∘ J = -(1 + λ) · I`. -/
theorem isNonDegenerateGlobalCenter_potentialSystem_of_mem_Ioo {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (-1 : ℝ) criticalGlobalParam) :
    Dynamics.IsNonDegeneratePlanarCenter (potentialPlanarVec (potentialSystemForce lam))
        Set.univ (0, 0) ∧
      Dynamics.periodAnnulus (potentialPlanarVec (potentialSystemForce lam)) Set.univ (0, 0) =
        Set.univ ∧
      Dynamics.planarJacobianDet (potentialPlanarVec (potentialSystemForce lam)) (0, 0) = 1 + lam ∧
      Dynamics.planarTrace (potentialPlanarVec (potentialSystemForce lam)) (0, 0) = 0 ∧
      (let J := fderiv ℝ (potentialPlanarVec (potentialSystemForce lam)) (0, 0)
      J.comp J = -(1 + lam) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  have hgp : IsGlobalPotentialParam lam :=
    (isGlobalPotentialParam_iff_mem_Ico lam).mpr ⟨hlam.1.le, hlam.2⟩
  refine ⟨isNonDegeneratePlanarCenter_potentialSystem hlam.1,
    periodAnnulus_potentialSystem_eq_univ hgp, ?_, ?_, ?_⟩
  · rw [Dynamics.planarJacobianDet_eq_fderiv, fderiv_potentialPlanarVec_zero]
    simp
  · rw [Dynamics.planarTrace_eq_fderiv, fderiv_potentialPlanarVec_zero]
    simp
  · dsimp only
    rw [fderiv_potentialPlanarVec_zero]
    ext <;> simp

/-- At `λ = -1`, the Jacobian matrix of `potentialPlanarVec (potentialSystemForce (-1))` at
`(0, 0)` is nonzero and nilpotent of index `2`. -/
theorem nilpotentLinearPart_potentialSystem_neg_one :
    let J := fderiv ℝ (potentialPlanarVec (potentialSystemForce (-1))) (0, 0)
    J ≠ 0 ∧ J.comp J = 0 := by
  dsimp only
  rw [fderiv_potentialPlanarVec_zero]
  refine ⟨?_, ?_⟩
  · intro h0
    have hval := congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ (T (0, 1)).1) h0
    simp at hval
  · ext <;> simp

/-- Odd-force formulation of Opial's monotonicity theorem (`\label{OLEMA}`, `main.tex`
lines 210–214): if `g` is continuous, odd, positive on `(0, ∞)`, `G' = g` with `G(0) = 0`,
every nonzero vertical initial point `(0, y₀)` lies on a periodic orbit of `\eqref{SN}`, and the
period function `T(h)` is monotone on `(0, ∞)`, then `x ↦ G(x) / x^2` is monotone on `(0, ∞)`. -/
theorem opial_monotone_of_odd_globalCenter {g G : ℝ → ℝ}
    (hg_odd : ∀ x : ℝ, g (-x) = -g x) (hg_cont : Continuous g) (hG0 : G 0 = 0)
    (hG : ∀ x : ℝ, HasDerivAt G (g x) x) (hg_pos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hgc : ∀ y₀ : ℝ, y₀ ≠ 0 →
      ∃ x y : ℝ → ℝ, ∃ T > 0, IsPlanarPotentialSol g x y ∧
        x 0 = 0 ∧ y 0 = y₀ ∧ Function.Periodic x T ∧ Function.Periodic y T)
    (hmono : MonotoneOn (evenCenterPeriod G) (Ioi 0) ∨
      AntitoneOn (evenCenterPeriod G) (Ioi 0)) :
    MonotoneOn (fun x : ℝ ↦ G x / x ^ 2) (Ioi 0) ∨
      AntitoneOn (fun x : ℝ ↦ G x / x ^ 2) (Ioi 0) := by
  have heven : ∀ x : ℝ, G (-x) = G x := by
    let F : ℝ → ℝ := fun x ↦ G (-x) - G x
    have hF_deriv : ∀ x : ℝ, HasDerivAt F 0 x := fun x ↦ by
      have h1 : HasDerivAt (fun u ↦ G (-u)) (-g (-x)) x :=
        ((hG (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      exact (h1.sub (hG x)).congr_deriv (by rw [hg_odd x]; ring)
    have hF_const : ∀ x : ℝ, F x = F 0 := fun x ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
        (fun t ↦ (hF_deriv t).deriv) x 0
    intro x
    have hx := hF_const x
    dsimp only [F] at hx
    simp only [neg_zero, sub_self] at hx
    linarith
  exact opial_monotone_potential_div_sq
    (isGlobalEvenCenter_of_globalCenter heven hG0 hG hg_pos hgc) hg_cont hmono

end Papers.arxiv_2210_10245
