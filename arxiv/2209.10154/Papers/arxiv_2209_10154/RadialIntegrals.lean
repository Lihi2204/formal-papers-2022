module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruy Coimbra Charão and Ryo Ikehata, "Asymptotic profile of L^2-norm of solutions for wave
equations with critical log-damping", arXiv:2209.10154 (v1), https://arxiv.org/abs/2209.10154.
Original paper copyright (c) 2022 Ruy Coimbra Charão and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Elementary Calculus Bounds, Radial Integration, and Asymptotic Integrals

This module develops the real-analytic inequalities, polar-coordinate integration identities on
`EuclideanSpace ℝ (Fin n)`, and asymptotic low- and high-frequency radial integral estimates used
in the asymptotic analysis of wave equations with critical logarithmic damping.

## Main declarations

### Elementary real inequalities
* `Papers.arxiv_2209_10154.log_one_add_le_self`,
  `Papers.arxiv_2209_10154.log_one_add_lt_self`:
  `Real.log (1 + r) ≤ r` for `0 ≤ r` and strict inequality for `0 < r`.
* `Papers.arxiv_2209_10154.sub_sq_div_two_le_log_one_add`: `r - r ^ 2 / 2 ≤ Real.log (1 + r)` for
  `0 ≤ r`.
* `Papers.arxiv_2209_10154.linear_le_log_one_add`:
  `(Real.log (1 + δ) / δ) * r ≤ Real.log (1 + r)` on `[0, δ]` for `0 < δ`.
* `Papers.arxiv_2209_10154.one_sub_log_one_add_div_sq_nonneg`,
  `Papers.arxiv_2209_10154.one_sub_log_one_add_div_sq_le`:
  `0 ≤ 1 - (Real.log (1 + r) / r) ^ 2 ≤ r` for `0 < r`.
* `Papers.arxiv_2209_10154.abs_sin_div_le_one`: `|Real.sin x / x| ≤ 1` for all `x : ℝ`.
* `Papers.arxiv_2209_10154.half_le_sin_div_of_Ioc`:
  `1 / 2 ≤ Real.sin x / x` for `x ∈ Set.Ioc 0 1`.
* `Papers.arxiv_2209_10154.one_sub_exp_neg_pos`,
  `Papers.arxiv_2209_10154.one_sub_exp_neg_le_self`,
  `Papers.arxiv_2209_10154.exists_pos_mul_le_one_sub_exp_neg`,
  `Papers.arxiv_2209_10154.one_sub_exp_neg_div_bounds`: upper and lower linear bounds for
  `1 - Real.exp (-x)`.

### Radial integration on `EuclideanSpace ℝ (Fin n)`
* `Papers.arxiv_2209_10154.surfaceArea`, `Papers.arxiv_2209_10154.surfaceArea_def`,
  `Papers.arxiv_2209_10154.surfaceArea_pos`,
  `Papers.arxiv_2209_10154.surfaceArea_eq_mul_volume_ball`: the
  `(n - 1)`-dimensional surface area of the unit sphere in `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2209_10154.sphere_volume_zero`: Euclidean spheres have measure zero for `1 ≤ n`.
* `Papers.arxiv_2209_10154.integrableOn_radial_Ioi_iff`,
  `Papers.arxiv_2209_10154.integrableOn_radial_closedBall_iff`,
  `Papers.arxiv_2209_10154.integrableOn_radial_exterior_iff`,
  `Papers.arxiv_2209_10154.integrableOn_radial_annulus_iff`: radial integrability equivalences on
  `ℝⁿ`, closed balls, exterior regions, and annuli.
* `Papers.arxiv_2209_10154.integral_radial_eq_surfaceArea_mul_Ioi`,
  `Papers.arxiv_2209_10154.integral_radial_closedBall_eq`,
  `Papers.arxiv_2209_10154.integral_radial_exterior_eq`,
  `Papers.arxiv_2209_10154.integral_radial_annulus_eq`,
  `Papers.arxiv_2209_10154.lintegral_radial_eq_surfaceArea_mul_Ioi`:
  polar-coordinate integral formulas.

### Asymptotic radial integrals
* `Papers.arxiv_2209_10154.integral_Ioc_exp_neg_mul_rpow_le`: `O(t ^ (-(p + 1)))` bound for
  `∫ r in Set.Ioc 0 δ, Real.exp (-c * t * r) * r ^ p`.
* `Papers.arxiv_2209_10154.lemma1_lowFreq_integral_upper`,
  `Papers.arxiv_2209_10154.lemma1_lowFreq_integral`: sharp `t ^ (-(p + 1))` upper and two-sided
  asymptotic bounds for `∫ r in Set.Ioc 0 δ, (1 + r) ^ (-μ * t) * r ^ p`.
* `Papers.arxiv_2209_10154.lemma2_highFreq_integral_upper`,
  `Papers.arxiv_2209_10154.lemma2_highFreq_integral_sharp`,
  `Papers.arxiv_2209_10154.lemma2_twoSided_exp_counterexample`: exponential upper bound, sharp
  `t⁻¹ * (1 + δ) ^ (-μ * t)` two-sided asymptotic order, and counterexample to a pure
  two-sided exponential rate for `∫ r in Set.Ici δ, (1 + r) ^ (-μ * t) * r ^ p`.

## Source correspondence

From arXiv:2209.10154v1 (R. C. Charão and R. Ikehata):
* `Papers.arxiv_2209_10154.lemma1_lowFreq_integral` formalizes `\label{lemma1}` (Lemma 2.1).
* `Papers.arxiv_2209_10154.lemma2_highFreq_integral_upper`,
  `Papers.arxiv_2209_10154.lemma2_highFreq_integral_sharp`, and
  `Papers.arxiv_2209_10154.lemma2_twoSided_exp_counterexample` formalize and repair
  `\label{lemma2}` (Lemma 2.2).
* `Papers.arxiv_2209_10154.abs_sin_div_le_one` and
  `Papers.arxiv_2209_10154.half_le_sin_div_of_Ioc` formalize `\eqref{ike-100}`,
  `\eqref{ike-101}`, and the bound `|\sin θ| ≤ |θ|`.
* `Papers.arxiv_2209_10154.one_sub_exp_neg_div_bounds` formalizes `\eqref{CR-3}` and
  `\eqref{CR-7}`.

## Formalization Notes

In `arXiv:2209.10154v1`, Lemma 2.2 states the two-sided equivalence
`∫_δ^∞ (1 + r) ^ (-μ * t) * r ^ p dr ~ exp (-α * t)` as `t → ∞` for some `α > 0`. In fact, the
exact large-`t` order is `t⁻¹ * (1 + δ) ^ (-μ * t) = t⁻¹ * exp (-μ * log (1 + δ) * t)`
(`Papers.arxiv_2209_10154.lemma2_highFreq_integral_sharp`), so no pure exponential `exp (-α * t)`
can give both upper and lower bounds
(`Papers.arxiv_2209_10154.lemma2_twoSided_exp_counterexample`). The paper only uses Lemma 2.2 for
upper bounds (`≤ C * exp (-α * t)`), which hold as stated in
`Papers.arxiv_2209_10154.lemma2_highFreq_integral_upper`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10154

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

/-! ### Elementary real calculus, trigonometric, exponential, and logarithmic bounds -/

/-- For `0 ≤ r`, `Real.log (1 + r) ≤ r`. -/
theorem log_one_add_le_self {r : ℝ} (hr : 0 ≤ r) : Real.log (1 + r) ≤ r := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + r)]

/-- For `0 < r`, `Real.log (1 + r) < r`. -/
theorem log_one_add_lt_self {r : ℝ} (hr : 0 < r) : Real.log (1 + r) < r := by
  linarith [Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + r) (by linarith : 1 + r ≠ 1)]

/-- Second-order Taylor lower bound `r - r ^ 2 / 2 ≤ Real.log (1 + r)` for all `0 ≤ r`. -/
theorem sub_sq_div_two_le_log_one_add {r : ℝ} (hr : 0 ≤ r) : r - r ^ 2 / 2 ≤ Real.log (1 + r) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [mem_Ici.mp hx]
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hpoly : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * x ^ (2 - 1) : ℝ) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      exact ((hasDerivAt_id x).sub hsq).congr_deriv (by ring)
    exact (hlog.sub hpoly).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ by
        have hx0 : 0 ≤ x := (interior_subset hx : x ∈ Set.Ici 0)
        positivity
  have h0 : g 0 ≤ g r := hmono (mem_Ici.mpr le_rfl) hr hr
  dsimp only [g] at h0
  norm_num at h0
  linarith

/-- Concavity lower bound `(Real.log (1 + δ) / δ) * r ≤ Real.log (1 + r)` for `0 ≤ r ≤ δ` and
`0 < δ`. -/
theorem linear_le_log_one_add {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 ≤ r) (hrδ : r ≤ δ) :
    (Real.log (1 + δ) / δ) * r ≤ Real.log (1 + r) := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr (by positivity : (0 : ℝ) < 1))
    (mem_Ioi.mpr (by linarith : 0 < 1 + δ))
    (show 0 ≤ 1 - r / δ by rw [sub_nonneg, div_le_one hδ]; exact hrδ)
    (div_nonneg hr0 hδ.le)
    (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have harg : (1 - r / δ) * 1 + r / δ * (1 + δ) = 1 + r := by
    field_simp
    ring
  rw [harg] at hconc
  calc
    (Real.log (1 + δ) / δ) * r = r / δ * Real.log (1 + δ) := by ring
    _ ≤ Real.log (1 + r) := hconc

/-- For `0 < r`, the ratio `Real.log (1 + r) / r` has square at most `1`, so
`0 ≤ 1 - (Real.log (1 + r) / r) ^ 2`. -/
theorem one_sub_log_one_add_div_sq_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ 1 - (Real.log (1 + r) / r) ^ 2 := by
  have hlog0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hdiv0 : 0 ≤ Real.log (1 + r) / r := div_nonneg hlog0 hr.le
  have hdiv1 : Real.log (1 + r) / r ≤ 1 :=
    (div_le_one hr).mpr (log_one_add_le_self hr.le)
  have hsq : (Real.log (1 + r) / r) ^ 2 ≤ 1 := by nlinarith
  linarith

/-- For `0 < r`, `1 - (Real.log (1 + r) / r) ^ 2 ≤ r`. -/
theorem one_sub_log_one_add_div_sq_le {r : ℝ} (hr : 0 < r) :
    1 - (Real.log (1 + r) / r) ^ 2 ≤ r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have hlower : 1 - r / 2 ≤ Real.log (1 + r) / r := by
      rw [le_div_iff₀ hr]
      linarith [sub_sq_div_two_le_log_one_add hr.le]
    have hnn : 0 ≤ 1 - r / 2 := by linarith
    have hsq : (1 - r / 2) ^ 2 ≤ (Real.log (1 + r) / r) ^ 2 :=
      pow_le_pow_left₀ hnn hlower 2
    nlinarith [sq_nonneg r]
  · linarith [sq_nonneg (Real.log (1 + r) / r)]

/-- Global bound `|Real.sin x / x| ≤ 1` for every `x : ℝ` (including `x = 0` by totalization). -/
theorem abs_sin_div_le_one (x : ℝ) : |Real.sin x / x| ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simpa [Real.sinc_of_ne_zero hx] using Real.abs_sinc_le_one x

/-- Lower bound `1 / 2 ≤ Real.sin x / x` for `x ∈ Set.Ioc 0 1`. -/
theorem half_le_sin_div_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.sin x / x := by
  rw [le_div_iff₀ hx0]
  have hcube := Real.sin_ge_sub_cube hx0.le
  have hsq : x ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg x]

/-- For `0 < x`, `0 < 1 - Real.exp (-x)`. -/
theorem one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)]

/-- For all `x : ℝ`, `1 - Real.exp (-x) ≤ x`. -/
theorem one_sub_exp_neg_le_self (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

/-- On any bounded positive interval `Set.Ioc 0 δ₂`, `1 - Real.exp (-x)` admits a positive linear
lower bound `γ₀ * x ≤ 1 - Real.exp (-x)`. -/
theorem exists_pos_mul_le_one_sub_exp_neg {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ γ₀ > 0, ∀ x ∈ Set.Ioc 0 δ₂, γ₀ * x ≤ 1 - Real.exp (-x) := by
  refine ⟨(1 - Real.exp (-δ₂)) / δ₂, div_pos (one_sub_exp_neg_pos hδ₂) hδ₂, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := hx.1.le
  have hxδ : x ≤ δ₂ := hx.2
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-δ₂))
    (show 0 ≤ 1 - x / δ₂ by rw [sub_nonneg, div_le_one hδ₂]; exact hxδ)
    (div_nonneg hx0 hδ₂.le) (by ring)
  simp only [smul_eq_mul, Real.exp_zero, mul_one, mul_zero, zero_add] at hconv
  have harg : x / δ₂ * -δ₂ = -x := by
    field_simp
  rw [harg] at hconv
  have hlin : (1 - Real.exp (-δ₂)) / δ₂ * x = x / δ₂ * (1 - Real.exp (-δ₂)) := by ring
  linarith

/-- Combined upper and lower bounds for `1 - Real.exp (-x)`: positivity and linear upper bound
for all `x > 0`, together with a uniform linear lower bound on `Set.Ioc 0 δ₂` for every
`δ₂ > 0`. -/
theorem one_sub_exp_neg_div_bounds :
    (∀ {x : ℝ}, 0 < x → 0 < 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x) ∧
      (∀ {δ₂ : ℝ}, 0 < δ₂ → ∃ γ₀ > 0, ∀ x ∈ Set.Ioc 0 δ₂, γ₀ * x ≤ 1 - Real.exp (-x)) :=
  ⟨fun hx ↦ ⟨one_sub_exp_neg_pos hx, one_sub_exp_neg_le_self _⟩,
    fun hδ₂ ↦ exists_pos_mul_le_one_sub_exp_neg hδ₂⟩

/-! ### Radial and polar-coordinate integration on `EuclideanSpace ℝ (Fin n)` -/

private lemma euclideanSpace_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)

/-- The `(n - 1)`-dimensional surface area of the unit sphere in `EuclideanSpace ℝ (Fin n)`,
defined as the total mass of Mathlib's polar surface measure `volume.toSphere`. -/
def surfaceArea (n : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ

/-- Defining formula for `surfaceArea`. -/
theorem surfaceArea_def (n : ℕ) :
    surfaceArea n = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by
  rw [surfaceArea]

/-- In dimension `1 ≤ n`, the unit sphere surface area `surfaceArea n` is strictly positive. -/
theorem surfaceArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < surfaceArea n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := euclideanSpace_nontrivial hn
  rw [surfaceArea_def, Measure.real]
  exact ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume))
    (measure_ne_top _ _)

/-- The unit sphere surface area `surfaceArea n` equals `n` times the volume of the unit ball in
`EuclideanSpace ℝ (Fin n)`. -/
theorem surfaceArea_eq_mul_volume_ball (n : ℕ) :
    surfaceArea n =
      (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) := by
  rw [surfaceArea_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]

/-- In dimension `1 ≤ n`, every sphere `Metric.sphere 0 R` in `EuclideanSpace ℝ (Fin n)` has
Lebesgue measure zero. -/
theorem sphere_volume_zero {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.sphere 0 R) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := euclideanSpace_nontrivial hn
  exact Measure.addHaar_sphere volume 0 R

private lemma ball_ae_eq_closedBall_zero {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R =ᵐ[volume] Metric.closedBall 0 R := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 R ⊆
      Metric.sphere 0 R := by
    intro x hx
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hx
    exact mem_sphere_zero_iff_norm.mpr (le_antisymm hx.1 hx.2)
  have hnull : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 R) = 0 :=
    measure_mono_null hsub (sphere_volume_zero hn R)
  exact MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (sdiff_subset_sdiff_left Metric.ball_subset_closedBall) (by simp), hnull⟩

private lemma Ioi_inter_ae_eq_of_subset_Ici {s : Set ℝ} (hs : s ⊆ Set.Ici 0) :
    Set.Ioi (0 : ℝ) ∩ s =ᵐ[volume] s := by
  have hsub : s \ (Set.Ioi (0 : ℝ) ∩ s) ⊆ ({0} : Set ℝ) := by
    intro x hx
    rw [Set.mem_sdiff, mem_inter_iff, mem_Ioi] at hx
    have hx0 : ¬ 0 < x := fun h ↦ hx.2 ⟨h, hx.1⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp hx0) (hs hx.1))
  exact MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_right, measure_empty],
      measure_mono_null hsub (measure_singleton 0)⟩

/-- A radial function `ξ ↦ g ‖ξ‖` on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) is integrable if and
only if `r ↦ r ^ (n - 1) * g r` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_radial_Ioi_iff {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Ioi 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := euclideanSpace_nontrivial hn
  simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
    MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) (f := g)

/-- A radial function `ξ ↦ g ‖ξ‖` on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) is integrable on
`Metric.closedBall 0 R` if and only if `r ↦ r ^ (n - 1) * g r` is integrable on `Set.Ioc 0 R`. -/
theorem integrableOn_radial_closedBall_iff {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) (R : ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) (Metric.closedBall 0 R) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Ioc 0 R) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := euclideanSpace_nontrivial hn
  rw [integrableOn_congr_set_ae (ball_ae_eq_closedBall_zero hn R).symm]
  simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
    (MeasureTheory.integrableOn_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f := g) (r := R)).trans (integrableOn_congr_set_ae Ioo_ae_eq_Ioc)

private lemma integrableOn_radial_set_iff {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (hs_sub : s ⊆ Set.Ici 0) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | ‖ξ‖ ∈ s} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) s := by
  have hmeas : MeasurableSet ({ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ s}) :=
    hs.preimage continuous_norm.measurable
  have hind : ({ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ s}).indicator (fun ξ ↦ g ‖ξ‖) =
      fun ξ ↦ s.indicator g ‖ξ‖ := by
    ext ξ
    simp [Set.indicator]
  rw [← integrable_indicator_iff hmeas, hind, integrableOn_radial_Ioi_iff hn]
  have hindr : (fun r : ℝ ↦ r ^ (n - 1) * s.indicator g r) =
      s.indicator (fun r : ℝ ↦ r ^ (n - 1) * g r) := by
    ext r
    by_cases hr : r ∈ s <;> simp [hr]
  rw [hindr, ← integrable_indicator_iff measurableSet_Ioi, indicator_indicator,
    integrable_indicator_iff (measurableSet_Ioi.inter hs)]
  exact integrableOn_congr_set_ae (Ioi_inter_ae_eq_of_subset_Ici hs_sub)

/-- For `0 ≤ R` and `1 ≤ n`, a radial function `ξ ↦ g ‖ξ‖` on `EuclideanSpace ℝ (Fin n)` is
integrable on `{ξ | R ≤ ‖ξ‖}` if and only if `r ↦ r ^ (n - 1) * g r` is integrable on
`Set.Ici R`. -/
theorem integrableOn_radial_exterior_iff {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | R ≤ ‖ξ‖} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Ici R) :=
  integrableOn_radial_set_iff hn g measurableSet_Ici (Set.Ici_subset_Ici.mpr hR)

/-- For `0 ≤ a` and `1 ≤ n`, a radial function `ξ ↦ g ‖ξ‖` on `EuclideanSpace ℝ (Fin n)` is
integrable on the annulus `{ξ | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b}` if and only if `r ↦ r ^ (n - 1) * g r` is
integrable on `Set.Icc a b`. -/
theorem integrableOn_radial_annulus_iff {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Icc a b) :=
  integrableOn_radial_set_iff hn g measurableSet_Icc fun _ hx ↦ ha.trans hx.1

private lemma rpow_smul_sphere_integral_radial {n : ℕ} (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ (n - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g ‖r • (u : EuclideanSpace ℝ (Fin n))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      surfaceArea n * (r ^ (n - 1) * g r) := by
  have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := fun u ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
  simp_rw [hnorm, integral_const, smul_eq_mul, ← surfaceArea_def]
  ring

/-- Polar-coordinate integral formula on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) for radial
functions `ξ ↦ g ‖ξ‖`. -/
theorem integral_radial_eq_surfaceArea_mul_Ioi {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), g ‖ξ‖ =
      surfaceArea n * ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := euclideanSpace_nontrivial hn
  by_cases hg : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖)
  · rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg, finrank_euclideanSpace_fin]
    rw [setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦
      rpow_smul_sphere_integral_radial g hr, integral_const_mul]
  · have hg' : ¬ IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Ioi 0) := by
      rwa [← integrableOn_radial_Ioi_iff hn g]
    rw [integral_undef hg, integral_undef hg', mul_zero]

/-- Polar-coordinate integral formula over a closed ball `Metric.closedBall 0 R` (`0 ≤ R`) in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem integral_radial_closedBall_eq {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, g ‖ξ‖ =
      surfaceArea n * ∫ r in Set.Ioc 0 R, r ^ (n - 1) * g r := by
  rcases hR.eq_or_lt with rfl | _
  · have hcb : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.closedBall 0 0) = 0 := by
      simpa [Metric.closedBall_zero] using sphere_volume_zero hn 0
    rw [Measure.restrict_eq_zero.mpr hcb]
    simp
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := euclideanSpace_nontrivial hn
    rw [setIntegral_congr_set (ball_ae_eq_closedBall_zero hn R).symm]
    by_cases hg : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) (Metric.ball 0 R)
    · rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hg, finrank_euclideanSpace_fin]
      rw [setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
        rpow_smul_sphere_integral_radial g hr.1, integral_const_mul,
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    · have hg' : ¬ IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Ioc 0 R) := by
        rw [← integrableOn_radial_closedBall_iff hn g R,
          integrableOn_congr_set_ae (ball_ae_eq_closedBall_zero hn R).symm]
        exact hg
      rw [integral_undef hg, integral_undef hg', mul_zero]

private lemma integral_radial_set_eq {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (hs_sub : s ⊆ Set.Ici 0) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ s}, g ‖ξ‖ =
      surfaceArea n * ∫ r in s, r ^ (n - 1) * g r := by
  have hmeas : MeasurableSet ({ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ s}) :=
    hs.preimage continuous_norm.measurable
  have hind : ({ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ s}).indicator (fun ξ ↦ g ‖ξ‖) =
      fun ξ ↦ s.indicator g ‖ξ‖ := by
    ext ξ
    simp [Set.indicator]
  rw [← integral_indicator hmeas, hind, integral_radial_eq_surfaceArea_mul_Ioi hn]
  have hindr : (fun r : ℝ ↦ r ^ (n - 1) * s.indicator g r) =
      s.indicator (fun r : ℝ ↦ r ^ (n - 1) * g r) := by
    ext r
    by_cases hr : r ∈ s <;> simp [hr]
  rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrFun hindr r,
    setIntegral_indicator hs, setIntegral_congr_set (Ioi_inter_ae_eq_of_subset_Ici hs_sub)]

/-- Polar-coordinate integral formula over an exterior region `{ξ | R ≤ ‖ξ‖}` (`0 ≤ R`) in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem integral_radial_exterior_eq {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | R ≤ ‖ξ‖}, g ‖ξ‖ =
      surfaceArea n * ∫ r in Set.Ici R, r ^ (n - 1) * g r :=
  integral_radial_set_eq hn g measurableSet_Ici (Set.Ici_subset_Ici.mpr hR)

/-- Polar-coordinate integral formula over an annulus `{ξ | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b}` (`0 ≤ a ≤ b`)
in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem integral_radial_annulus_eq {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b}, g ‖ξ‖ =
      surfaceArea n * ∫ r in Set.Icc a b, r ^ (n - 1) * g r := by
  rcases hab.eq_or_lt with rfl | _
  · have hset : {ξ : EuclideanSpace ℝ (Fin n) | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ a} = Metric.sphere 0 a := by
      ext ξ
      simp [le_antisymm_iff, and_comm]
    rw [hset, Measure.restrict_eq_zero.mpr (sphere_volume_zero hn a), Set.Icc_self,
      Measure.restrict_eq_zero.mpr (measure_singleton a)]
    simp
  · exact integral_radial_set_eq hn g measurableSet_Icc fun _ hx ↦ ha.trans hx.1

/-- Lower Lebesgue polar-coordinate formula on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) for a
measurable radial integrand `ξ ↦ g ‖ξ‖`. -/
theorem lintegral_radial_eq_surfaceArea_mul_Ioi {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin n), g ‖ξ‖ =
      ENNReal.ofReal (surfaceArea n) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := euclideanSpace_nontrivial hn
  have hm : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖ :=
    hg.comp continuous_norm.measurable
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hm,
    finrank_euclideanSpace_fin]
  have hray : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * g ‖r • (u : EuclideanSpace ℝ (Fin n))‖) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * g r := by
    intro u
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
  simp_rw [hray]
  rw [lintegral_const, surfaceArea_def, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

/-! ### Asymptotic radial integrals -/

/-- Upper bound `∫ r in Set.Ioc 0 δ, Real.exp (-c * t * r) * r ^ p ≤ C * t ^ (-(p + 1))` for
`p > -1`, `c > 0`, `δ > 0`, and all `t > 0`. -/
theorem integral_Ioc_exp_neg_mul_rpow_le {p c δ : ℝ} (hp : -1 < p) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ C > 0, ∀ t > 0,
      IntegrableOn (fun r ↦ Real.exp (-c * t * r) * r ^ p) (Set.Ioc 0 δ) ∧
        ∫ r in Set.Ioc 0 δ, Real.exp (-c * t * r) * r ^ p ≤ C * t ^ (-(p + 1)) := by
  have hp1 : 0 < p + 1 := by linarith
  refine ⟨c ^ (-(p + 1)) * Real.Gamma (p + 1),
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.Gamma_pos_of_pos hp1), fun t ht ↦ ?_⟩
  have hct : 0 < c * t := mul_pos hc ht
  have hint_Ioi : IntegrableOn (fun r ↦ Real.exp (-c * t * r) * r ^ p) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p) hp one_pos hct
    refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    simp only [Real.rpow_one]
    ring_nf
  have hint_Ioc : IntegrableOn (fun r ↦ Real.exp (-c * t * r) * r ^ p) (Set.Ioc 0 δ) :=
    hint_Ioi.mono_set Ioc_subset_Ioi_self
  refine ⟨hint_Ioc, ?_⟩
  have hsplit : ∫ r in Set.Ioi 0, Real.exp (-c * t * r) * r ^ p =
      (∫ r in Set.Ioc 0 δ, Real.exp (-c * t * r) * r ^ p) +
        ∫ r in Set.Ioi δ, Real.exp (-c * t * r) * r ^ p := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc
      (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hδ.le)), Set.Ioc_union_Ioi_eq_Ioi hδ.le]
  have htail_nn : 0 ≤ ∫ r in Set.Ioi δ, Real.exp (-c * t * r) * r ^ p :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hδ.trans hr).le _)
  have hmono : ∫ r in Set.Ioc 0 δ, Real.exp (-c * t * r) * r ^ p ≤
      ∫ r in Set.Ioi 0, Real.exp (-c * t * r) * r ^ p := by
    linarith [hsplit, htail_nn]
  have heval : ∫ r in Set.Ioi 0, Real.exp (-c * t * r) * r ^ p =
      c ^ (-(p + 1)) * Real.Gamma (p + 1) * t ^ (-(p + 1)) := by
    have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi hp1 hct
    have hcongr : ∫ r in Set.Ioi 0, Real.exp (-c * t * r) * r ^ p =
        ∫ r in Set.Ioi (0 : ℝ), r ^ (p + 1 - 1) * Real.exp (-(c * t * r)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [add_sub_cancel_right]
      ring_nf
    rw [hcongr, hgamma, one_div, Real.inv_rpow hct.le, ← Real.rpow_neg hct.le,
      Real.mul_rpow hc.le ht.le]
    ring
  exact hmono.trans_eq heval

/-- Low-frequency radial integral upper bound: for `p > -1`, `δ > 0`, and `μ > 0`, there is
`C₂ > 0` such that `(1 + r) ^ (-μ * t) * r ^ p` is integrable on `Set.Ioc 0 δ` and its integral is
at most `C₂ * t ^ (-(p + 1))` for all `t > 0`. -/
theorem lemma1_lowFreq_integral_upper {p δ μ : ℝ} (hp : -1 < p) (hδ : 0 < δ) (hμ : 0 < μ) :
    ∃ C₂ > 0, ∀ t > 0,
      IntegrableOn (fun r ↦ (1 + r) ^ (-μ * t) * r ^ p) (Set.Ioc 0 δ) ∧
        ∫ r in Set.Ioc 0 δ, (1 + r) ^ (-μ * t) * r ^ p ≤ C₂ * t ^ (-(p + 1)) := by
  let c := μ * (Real.log (1 + δ) / δ)
  have hc : 0 < c := mul_pos hμ (div_pos (Real.log_pos (by linarith)) hδ)
  obtain ⟨C₂, hC₂, hbound⟩ := integral_Ioc_exp_neg_mul_rpow_le hp hc hδ
  refine ⟨C₂, hC₂, fun t ht ↦ ?_⟩
  obtain ⟨hint_exp, hle_exp⟩ := hbound t ht
  have hpt : ∀ r ∈ Set.Ioc 0 δ, (1 + r) ^ (-μ * t) * r ^ p ≤ Real.exp (-c * t * r) * r ^ p := by
    intro r hr
    have hlog := linear_le_log_one_add hδ hr.1.le hr.2
    have hμt : 0 ≤ μ * t := (mul_pos hμ ht).le
    have hexp : (1 + r) ^ (-μ * t) ≤ Real.exp (-c * t * r) := by
      rw [Real.rpow_def_of_pos (by linarith [hr.1]), Real.exp_le_exp]
      calc
        Real.log (1 + r) * (-μ * t) = -(μ * t * Real.log (1 + r)) := by ring
        _ ≤ -(μ * t * (Real.log (1 + δ) / δ * r)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hlog hμt)
        _ = -c * t * r := by dsimp only [c]; ring
    exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hr.1.le _)
  have hcont : ContinuousOn (fun r ↦ (1 + r) ^ (-μ * t) * r ^ p) (Set.Ioc 0 δ) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).rpow_const fun r hr ↦ by
        dsimp
        exact Or.inl (by linarith [hr.1])
    · exact continuousOn_id.rpow_const fun r hr ↦ Or.inl hr.1.ne'
  have hint : IntegrableOn (fun r ↦ (1 + r) ^ (-μ * t) * r ^ p) (Set.Ioc 0 δ) := by
    refine hint_exp.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hnn : 0 ≤ (1 + r) ^ (-μ * t) * r ^ p :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hr.1]) _) (Real.rpow_nonneg hr.1.le _)
    rw [Real.norm_of_nonneg hnn]
    exact hpt r hr
  refine ⟨hint, ?_⟩
  exact (setIntegral_mono_on hint hint_exp measurableSet_Ioc hpt).trans hle_exp

/-- Two-sided asymptotic bounds for the low-frequency radial integral on `Set.Ioc 0 δ`: for
`p > -1`, `δ > 0`, and `μ > 0`, `∫ r in Set.Ioc 0 δ, (1 + r) ^ (-μ * t) * r ^ p` is bounded above
and below by positive multiples of `t ^ (-(p + 1))` for sufficiently large `t`. -/
theorem lemma1_lowFreq_integral {p δ μ : ℝ} (hp : -1 < p) (hδ : 0 < δ) (hμ : 0 < μ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      IntegrableOn (fun r ↦ (1 + r) ^ (-μ * t) * r ^ p) (Set.Ioc 0 δ) ∧
        C₁ * t ^ (-(p + 1)) ≤ ∫ r in Set.Ioc 0 δ, (1 + r) ^ (-μ * t) * r ^ p ∧
          ∫ r in Set.Ioc 0 δ, (1 + r) ^ (-μ * t) * r ^ p ≤ C₂ * t ^ (-(p + 1)) := by
  obtain ⟨C₂, hC₂, hupper⟩ := lemma1_lowFreq_integral_upper hp hδ hμ
  have hp1 : 0 < p + 1 := by linarith
  refine ⟨Real.exp (-μ) / (p + 1), div_pos (Real.exp_pos _) hp1, C₂, hC₂, 1 / δ,
    one_div_pos.mpr hδ, fun t ht₀ ↦ ?_⟩
  have ht : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hδ) ht₀
  obtain ⟨hint, hle⟩ := hupper t ht
  have hinv_le : 1 / t ≤ δ := by
    rw [div_le_iff₀ ht]
    have h1 : 1 ≤ δ * t := by
      have := mul_le_mul_of_nonneg_left ht₀ hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at this
    exact h1
  have hsub : Set.Ioc 0 (1 / t) ⊆ Set.Ioc 0 δ := Set.Ioc_subset_Ioc_right hinv_le
  have hint_sub : IntegrableOn (fun r ↦ Real.exp (-μ) * r ^ p) (Set.Ioc 0 (1 / t)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (one_div_pos.mpr ht).le]
    exact (intervalIntegral.intervalIntegrable_rpow' hp).const_mul _
  have hpt : ∀ r ∈ Set.Ioc 0 (1 / t),
      Real.exp (-μ) * r ^ p ≤ (1 + r) ^ (-μ * t) * r ^ p := by
    intro r hr
    have hlog := log_one_add_le_self hr.1.le
    have htr : t * r ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hr.2 ht.le
      rwa [mul_one_div_cancel ht.ne'] at this
    have hμt : 0 ≤ μ * t := (mul_pos hμ ht).le
    have hexp : Real.exp (-μ) ≤ (1 + r) ^ (-μ * t) := by
      rw [Real.rpow_def_of_pos (by linarith [hr.1]), Real.exp_le_exp]
      calc
        -μ ≤ -(μ * (t * r)) := neg_le_neg (by nlinarith)
        _ = -(μ * t * r) := by ring
        _ ≤ -(μ * t * Real.log (1 + r)) := neg_le_neg (mul_le_mul_of_nonneg_left hlog hμt)
        _ = Real.log (1 + r) * (-μ * t) := by ring
    exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hr.1.le _)
  have hmono1 : ∫ r in Set.Ioc 0 (1 / t), Real.exp (-μ) * r ^ p ≤
      ∫ r in Set.Ioc 0 (1 / t), (1 + r) ^ (-μ * t) * r ^ p :=
    setIntegral_mono_on hint_sub (hint.mono_set hsub) measurableSet_Ioc hpt
  have hmono2 : ∫ r in Set.Ioc 0 (1 / t), (1 + r) ^ (-μ * t) * r ^ p ≤
      ∫ r in Set.Ioc 0 δ, (1 + r) ^ (-μ * t) * r ^ p := by
    refine setIntegral_mono_set hint ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hr.1]) _) (Real.rpow_nonneg hr.1.le _)
  have heval : ∫ r in Set.Ioc 0 (1 / t), Real.exp (-μ) * r ^ p =
      Real.exp (-μ) / (p + 1) * t ^ (-(p + 1)) := by
    rw [← intervalIntegral.integral_of_le (one_div_pos.mpr ht).le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl hp),
      Real.zero_rpow hp1.ne', sub_zero, one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    ring
  exact ⟨hint, heval ▸ hmono1.trans hmono2, hle⟩

private lemma integral_Ioi_one_add_rpow {a δ : ℝ} (ha : a < -1) (hδ : 0 ≤ δ) :
    ∫ r in Set.Ioi δ, (1 + r) ^ a = -(1 + δ) ^ (a + 1) / (a + 1) := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd : ∀ x ∈ Set.Ici δ,
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (a + 1) / (a + 1)) ((1 + x) ^ a) x := by
    intro x hx
    have hxpos : 0 < 1 + x := by linarith [mem_Ici.mp hx]
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (a + 1))
        (1 * (a + 1) * (1 + x) ^ (a + 1 - 1)) x :=
      ((hasDerivAt_id x).const_add 1).rpow_const (p := a + 1) (Or.inl hxpos.ne')
    refine (hpow.div_const (a + 1)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    field_simp
  have ht : Tendsto (fun t : ℝ ↦ (1 + t) ^ (a + 1) / (a + 1)) atTop (𝓝 (0 / (a + 1))) := by
    refine Tendsto.div_const ?_ _
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(a + 1))).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simpa only [Function.comp_def, id_eq, neg_neg] using h1
  have hint : IntegrableOn (fun r : ℝ ↦ (1 + r) ^ a) (Set.Ioi δ) := by
    simpa [add_comm] using integrableOn_add_rpow_Ioi_of_lt ha (m := 1) (by linarith)
  exact (integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht).trans (by ring)

private lemma rpow_le_max_mul_one_add_rpow {p δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) :
    r ^ p ≤ max (1 : ℝ) (δ ^ p) * (1 + r) ^ (max p 0) := by
  have hr0 : 0 < r := hδ.trans_le hr
  have h1r : 1 ≤ 1 + r := by linarith
  have hK : 0 < max (1 : ℝ) (δ ^ p) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rcases le_or_gt 0 p with hp0 | hp0
  · have h1 : r ^ p ≤ (1 + r) ^ p := Real.rpow_le_rpow hr0.le (by linarith) hp0
    have h2 : (1 + r) ^ p ≤ (1 + r) ^ max p 0 :=
      Real.rpow_le_rpow_of_exponent_le h1r (le_max_left p 0)
    calc
      r ^ p ≤ (1 + r) ^ max p 0 := h1.trans h2
      _ = 1 * (1 + r) ^ max p 0 := (one_mul _).symm
      _ ≤ max (1 : ℝ) (δ ^ p) * (1 + r) ^ max p 0 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  · have h1 : r ^ p ≤ δ ^ p := Real.rpow_le_rpow_of_nonpos hδ hr hp0.le
    have h2 : δ ^ p ≤ max (1 : ℝ) (δ ^ p) := le_max_right _ _
    have h3 : 1 ≤ (1 + r) ^ max p 0 := Real.one_le_rpow h1r (le_max_right p 0)
    calc
      r ^ p ≤ max (1 : ℝ) (δ ^ p) := h1.trans h2
      _ = max (1 : ℝ) (δ ^ p) * 1 := (mul_one _).symm
      _ ≤ max (1 : ℝ) (δ ^ p) * (1 + r) ^ max p 0 := mul_le_mul_of_nonneg_left h3 hK.le

private lemma integrableOn_highFreq_Ioi {p δ μ t : ℝ} (hδ : 0 < δ)
    (hμt : max p 0 + 1 < μ * t) :
    IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-μ * t) * r ^ p) (Set.Ioi δ) := by
  let q := max p 0
  let K := max (1 : ℝ) (δ ^ p)
  have hdom : IntegrableOn (fun r : ℝ ↦ K * (1 + r) ^ (-μ * t + q)) (Set.Ioi δ) := by
    have h := (integrableOn_add_rpow_Ioi_of_lt (by linarith : -μ * t + q < -1)
      (c := δ) (m := 1) (by linarith)).const_mul K
    exact IntegrableOn.congr_fun h (fun r _ ↦ by simp [add_comm]) measurableSet_Ioi
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 + r) ^ (-μ * t) * r ^ p) (Set.Ioi δ) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).rpow_const fun r hr ↦ by
        dsimp
        exact Or.inl (by linarith [mem_Ioi.mp hr])
    · exact continuousOn_id.rpow_const fun r hr ↦ Or.inl (hδ.trans hr).ne'
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : δ < r)
  have hnn : 0 ≤ (1 + r) ^ (-μ * t) * r ^ p :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (hδ.trans hr).le _)
  rw [Real.norm_of_nonneg hnn]
  calc
    (1 + r) ^ (-μ * t) * r ^ p ≤ (1 + r) ^ (-μ * t) * (K * (1 + r) ^ q) :=
      mul_le_mul_of_nonneg_left (rpow_le_max_mul_one_add_rpow hδ hr.le)
        (Real.rpow_nonneg (by linarith) _)
    _ = K * ((1 + r) ^ (-μ * t) * (1 + r) ^ q) := by ring
    _ = K * (1 + r) ^ (-μ * t + q) := by rw [← Real.rpow_add (by linarith)]

/-- Sharp two-sided asymptotic rate `t⁻¹ * (1 + δ) ^ (-μ * t)` for the high-frequency radial
integral `∫ r in Set.Ici δ, (1 + r) ^ (-μ * t) * r ^ p` when `δ > 0`, `μ > 0`, and `p : ℝ`. -/
theorem lemma2_highFreq_integral_sharp {p δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      C₁ * t⁻¹ * (1 + δ) ^ (-μ * t) ≤ ∫ r in Set.Ici δ, (1 + r) ^ (-μ * t) * r ^ p ∧
        ∫ r in Set.Ici δ, (1 + r) ^ (-μ * t) * r ^ p ≤ C₂ * t⁻¹ * (1 + δ) ^ (-μ * t) := by
  let q := max p 0
  let K := max (1 : ℝ) (δ ^ p)
  let k := min (δ ^ p) ((2 * δ) ^ p)
  have hq0 : 0 ≤ q := le_max_right p 0
  have hk : 0 < k := lt_min (Real.rpow_pos_of_pos hδ p) (Real.rpow_pos_of_pos (by linarith) p)
  let t₀ := 2 * (q + 1) / μ
  have ht₀ : 0 < t₀ := div_pos (by linarith) hμ
  let C₁ := k * δ * (1 + δ) / (μ * (1 + 2 * δ))
  let C₂ := 2 * K * (1 + δ) ^ (q + 1) / μ
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₁, hC₁, C₂, hC₂, t₀, ht₀, fun t ht ↦ ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hμt_ge : 2 * (q + 1) ≤ μ * t := by
    have := mul_le_mul_of_nonneg_left ht hμ.le
    dsimp only [t₀] at this
    rwa [mul_div_cancel₀ _ hμ.ne'] at this
  have hμt_gt1 : 1 < μ * t := by linarith
  have hexp_lt : -μ * t + q < -1 := by linarith
  have hdenom : μ * t / 2 ≤ μ * t - q - 1 := by linarith
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-μ * t) * r ^ p) (Set.Ioi δ) :=
    integrableOn_highFreq_Ioi hδ (by linarith)
  rw [integral_Ici_eq_integral_Ioi]
  constructor
  · have hsub : Set.Ioc δ (2 * δ) ⊆ Set.Ioi δ := Set.Ioc_subset_Ioi_self
    have hmono_set : ∫ r in Set.Ioc δ (2 * δ), (1 + r) ^ (-μ * t) * r ^ p ≤
        ∫ r in Set.Ioi δ, (1 + r) ^ (-μ * t) * r ^ p := by
      refine setIntegral_mono_set hint_Ioi ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : δ < r)
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (hδ.trans hr).le _)
    have hint_sub : IntegrableOn (fun r : ℝ ↦ k * (1 + r) ^ (-μ * t)) (Set.Ioc δ (2 * δ)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.mul continuousOn_const ?_
      exact ((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).rpow_const fun r hr ↦ by
        rw [uIcc_of_le (by linarith)] at hr
        dsimp
        exact Or.inl (by linarith [hr.1])
    have hpt_low : ∀ r ∈ Set.Ioc δ (2 * δ),
        k * (1 + r) ^ (-μ * t) ≤ (1 + r) ^ (-μ * t) * r ^ p := by
      intro r hr
      have hr0 : 0 < r := hδ.trans hr.1
      have hrpow : k ≤ r ^ p := by
        rcases le_or_gt 0 p with hp0 | hp0
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hδ.le hr.1.le hp0)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hr0 hr.2 hp0.le)
      calc
        k * (1 + r) ^ (-μ * t) ≤ r ^ p * (1 + r) ^ (-μ * t) :=
          mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (by linarith [hr.1]) _)
        _ = (1 + r) ^ (-μ * t) * r ^ p := mul_comm _ _
    have hmono_pt : ∫ r in Set.Ioc δ (2 * δ), k * (1 + r) ^ (-μ * t) ≤
        ∫ r in Set.Ioc δ (2 * δ), (1 + r) ^ (-μ * t) * r ^ p :=
      setIntegral_mono_on hint_sub (hint_Ioi.mono_set hsub) measurableSet_Ioc hpt_low
    have heval_low : ∫ r in Set.Ioc δ (2 * δ), k * (1 + r) ^ (-μ * t) =
        k * (((1 + δ) ^ (1 - μ * t) - (1 + 2 * δ) ^ (1 - μ * t)) / (μ * t - 1)) := by
      rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
      have hshift : ∫ r in δ..(2 * δ), (1 + r) ^ (-μ * t) =
          ∫ u in (1 + δ)..(1 + 2 * δ), u ^ (-μ * t) := by
        have h := intervalIntegral.integral_comp_add_right (a := δ) (b := 2 * δ)
          (fun u : ℝ ↦ u ^ (-μ * t)) 1
        simpa only [add_comm] using h
      have h0 : (0 : ℝ) ∉ Set.uIcc (1 + δ) (1 + 2 * δ) := by
        rw [uIcc_of_le (by linarith)]
        intro hmem
        linarith [hmem.1]
      rw [hshift, integral_rpow (Or.inr ⟨by linarith, h0⟩)]
      have hne1 : 1 - μ * t ≠ 0 := by linarith
      have hne2 : μ * t - 1 ≠ 0 := by linarith
      have hrew : -μ * t + 1 = -(μ * t - 1) := by ring
      have hrew2 : 1 - μ * t = -(μ * t - 1) := by ring
      rw [hrew, div_neg, hrew2]
      field_simp
      ring
    have hgap : (δ / (1 + 2 * δ)) * (1 + δ) * (1 + δ) ^ (-μ * t) ≤
        (1 + δ) ^ (1 - μ * t) - (1 + 2 * δ) ^ (1 - μ * t) := by
      have h1δ : 0 < 1 + δ := by linarith
      have h2δ : 0 < 1 + 2 * δ := by linarith
      have hratio_lt1 : (1 + δ) / (1 + 2 * δ) ≤ 1 := by
        rw [div_le_one h2δ]; linarith
      have hratio_pow : ((1 + δ) / (1 + 2 * δ)) ^ (μ * t - 1) ≤ (1 + δ) / (1 + 2 * δ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (div_pos h1δ h2δ) hratio_lt1
          (by linarith : 1 ≤ μ * t - 1)
        simpa only [Real.rpow_one] using h
      have hrew : (1 + 2 * δ) ^ (1 - μ * t) =
          (1 + δ) ^ (1 - μ * t) * ((1 + δ) / (1 + 2 * δ)) ^ (μ * t - 1) := by
        rw [Real.div_rpow h1δ.le h2δ.le, div_eq_mul_inv, ← Real.rpow_neg h2δ.le, neg_sub]
        have hcancel : (1 + δ) ^ (1 - μ * t) * (1 + δ) ^ (μ * t - 1) = 1 := by
          rw [← Real.rpow_add h1δ, show (1 - μ * t) + (μ * t - 1) = 0 by ring, Real.rpow_zero]
        calc
          (1 + 2 * δ) ^ (1 - μ * t) = 1 * (1 + 2 * δ) ^ (1 - μ * t) := (one_mul _).symm
          _ = (1 + δ) ^ (1 - μ * t) * (1 + δ) ^ (μ * t - 1) * (1 + 2 * δ) ^ (1 - μ * t) := by
              rw [hcancel]
          _ = (1 + δ) ^ (1 - μ * t) * ((1 + δ) ^ (μ * t - 1) * (1 + 2 * δ) ^ (1 - μ * t)) := by
              ring
      have hpow1 : (1 + δ) ^ (1 - μ * t) = (1 + δ) * (1 + δ) ^ (-μ * t) := by
        rw [show 1 - μ * t = 1 + (-μ * t) by ring, Real.rpow_add h1δ, Real.rpow_one]
      have hpos_pow : 0 ≤ (1 + δ) ^ (1 - μ * t) := Real.rpow_nonneg h1δ.le _
      calc
        (δ / (1 + 2 * δ)) * (1 + δ) * (1 + δ) ^ (-μ * t) =
            (1 + δ) ^ (1 - μ * t) * (1 - (1 + δ) / (1 + 2 * δ)) := by
          rw [hpow1]; field_simp; ring
        _ ≤ (1 + δ) ^ (1 - μ * t) * (1 - ((1 + δ) / (1 + 2 * δ)) ^ (μ * t - 1)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hratio_pow 1) hpos_pow
        _ = (1 + δ) ^ (1 - μ * t) - (1 + 2 * δ) ^ (1 - μ * t) := by
          rw [hrew]; ring
    have hinv_le : (μ * t)⁻¹ ≤ (μ * t - 1)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have hk0 : 0 ≤ k := hk.le
    have hnonneg_gap : 0 ≤ (1 + δ) ^ (1 - μ * t) - (1 + 2 * δ) ^ (1 - μ * t) :=
      le_trans (by positivity) hgap
    calc
      C₁ * t⁻¹ * (1 + δ) ^ (-μ * t) =
          k * (((δ / (1 + 2 * δ)) * (1 + δ) * (1 + δ) ^ (-μ * t)) * (μ * t)⁻¹) := by
        dsimp only [C₁]
        field_simp
      _ ≤ k * (((1 + δ) ^ (1 - μ * t) - (1 + 2 * δ) ^ (1 - μ * t)) * (μ * t - 1)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hgap hinv_le (by positivity) hnonneg_gap) hk0
      _ = ∫ r in Set.Ioc δ (2 * δ), k * (1 + r) ^ (-μ * t) := by
        rw [heval_low, div_eq_mul_inv]
      _ ≤ ∫ r in Set.Ioi δ, (1 + r) ^ (-μ * t) * r ^ p := hmono_pt.trans hmono_set
  · have hdom : IntegrableOn (fun r : ℝ ↦ K * (1 + r) ^ (-μ * t + q)) (Set.Ioi δ) := by
      have h := (integrableOn_add_rpow_Ioi_of_lt hexp_lt (c := δ) (m := 1)
        (by linarith)).const_mul K
      exact IntegrableOn.congr_fun h (fun r _ ↦ by simp [add_comm]) measurableSet_Ioi
    have hdom_pt : ∀ r ∈ Set.Ioi δ, (1 + r) ^ (-μ * t) * r ^ p ≤ K * (1 + r) ^ (-μ * t + q) := by
      intro r (hr : δ < r)
      calc
        (1 + r) ^ (-μ * t) * r ^ p ≤ (1 + r) ^ (-μ * t) * (K * (1 + r) ^ q) :=
          mul_le_mul_of_nonneg_left (rpow_le_max_mul_one_add_rpow hδ hr.le)
            (Real.rpow_nonneg (by linarith) _)
        _ = K * ((1 + r) ^ (-μ * t) * (1 + r) ^ q) := by ring
        _ = K * (1 + r) ^ (-μ * t + q) := by rw [← Real.rpow_add (by linarith)]
    have hmono : ∫ r in Set.Ioi δ, (1 + r) ^ (-μ * t) * r ^ p ≤
        ∫ r in Set.Ioi δ, K * (1 + r) ^ (-μ * t + q) :=
      setIntegral_mono_on hint_Ioi hdom measurableSet_Ioi hdom_pt
    have heval : ∫ r in Set.Ioi δ, K * (1 + r) ^ (-μ * t + q) =
        K * ((1 + δ) ^ (q + 1) / (μ * t - q - 1)) * (1 + δ) ^ (-μ * t) := by
      rw [integral_const_mul, integral_Ioi_one_add_rpow hexp_lt hδ.le]
      have h1δ : 0 < 1 + δ := by linarith
      have hpow : (1 + δ) ^ (-μ * t + q + 1) = (1 + δ) ^ (q + 1) * (1 + δ) ^ (-μ * t) := by
        rw [← Real.rpow_add h1δ]
        ring_nf
      rw [hpow]
      have hrew : -μ * t + q + 1 = -(μ * t - q - 1) := by ring
      have hne : μ * t - q - 1 ≠ 0 := by linarith
      rw [hrew, div_neg]
      field_simp
    have hle : K * ((1 + δ) ^ (q + 1) / (μ * t - q - 1)) * (1 + δ) ^ (-μ * t) ≤
        C₂ * t⁻¹ * (1 + δ) ^ (-μ * t) := by
      have hdiv : (1 + δ) ^ (q + 1) / (μ * t - q - 1) ≤ (1 + δ) ^ (q + 1) / (μ * t / 2) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) (by positivity) hdenom
      calc
        K * ((1 + δ) ^ (q + 1) / (μ * t - q - 1)) * (1 + δ) ^ (-μ * t) ≤
            K * ((1 + δ) ^ (q + 1) / (μ * t / 2)) * (1 + δ) ^ (-μ * t) := by gcongr
        _ = C₂ * t⁻¹ * (1 + δ) ^ (-μ * t) := by
            dsimp only [C₂]
            field_simp
    exact hmono.trans (heval ▸ hle)

/-- Exponential upper bound for the high-frequency radial integral on `Set.Ici δ`: for every
`p : ℝ`, `δ > 0`, and `μ > 0`, there exist `C > 0`, `α > 0`, and `t₀ > 0` such that
`(1 + r) ^ (-μ * t) * r ^ p` is integrable on `Set.Ici δ` and has integral at most
`C * Real.exp (-α * t)` for all `t ≥ t₀`. -/
theorem lemma2_highFreq_integral_upper {p δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) :
    ∃ C > 0, ∃ α > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      IntegrableOn (fun r ↦ (1 + r) ^ (-μ * t) * r ^ p) (Set.Ici δ) ∧
        ∫ r in Set.Ici δ, (1 + r) ^ (-μ * t) * r ^ p ≤ C * Real.exp (-α * t) := by
  let q := max p 0
  let K := max (1 : ℝ) (δ ^ p)
  have hq0 : 0 ≤ q := le_max_right p 0
  let t₀ := (q + 2) / μ
  have ht₀ : 0 < t₀ := div_pos (by linarith) hμ
  let α := μ * Real.log (1 + δ)
  have hα : 0 < α := mul_pos hμ (Real.log_pos (by linarith))
  let C := K * (1 + δ) ^ (q + 2) * (1 + δ)⁻¹
  have hC : 0 < C := by positivity
  refine ⟨C, hC, α, hα, t₀, ht₀, fun t ht ↦ ?_⟩
  have hμt : q + 2 ≤ μ * t := by
    have := mul_le_mul_of_nonneg_left ht hμ.le
    dsimp only [t₀] at this
    rwa [mul_div_cancel₀ _ hμ.ne'] at this
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-μ * t) * r ^ p) (Set.Ioi δ) :=
    integrableOn_highFreq_Ioi hδ (by linarith)
  have hdom_int : IntegrableOn (fun r : ℝ ↦ K * (1 + δ) ^ (q + 2 - μ * t) * (1 + r) ^ (-2 : ℝ))
      (Set.Ioi δ) := by
    have h := (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := δ) (m := 1)
      (by norm_num) (by linarith)).const_mul (K * (1 + δ) ^ (q + 2 - μ * t))
    exact IntegrableOn.congr_fun h (fun r _ ↦ by simp [add_comm]) measurableSet_Ioi
  have hdom_pt : ∀ r ∈ Set.Ioi δ,
      (1 + r) ^ (-μ * t) * r ^ p ≤ K * (1 + δ) ^ (q + 2 - μ * t) * (1 + r) ^ (-2 : ℝ) := by
    intro r (hr : δ < r)
    have h1δ : 0 < 1 + δ := by linarith
    have h1r : 0 < 1 + r := by linarith
    have hdecay : (1 + r) ^ (q + 2 - μ * t) ≤ (1 + δ) ^ (q + 2 - μ * t) :=
      Real.rpow_le_rpow_of_nonpos h1δ (by linarith) (by linarith)
    have hsplit : (1 + r) ^ (-μ * t) * (1 + r) ^ q =
        (1 + r) ^ (q + 2 - μ * t) * (1 + r) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add h1r, ← Real.rpow_add h1r]
      congr 1
      ring
    calc
      (1 + r) ^ (-μ * t) * r ^ p ≤ (1 + r) ^ (-μ * t) * (K * (1 + r) ^ q) :=
        mul_le_mul_of_nonneg_left (rpow_le_max_mul_one_add_rpow hδ hr.le)
          (Real.rpow_nonneg h1r.le _)
      _ = K * ((1 + r) ^ (-μ * t) * (1 + r) ^ q) := by ring
      _ = K * (1 + r) ^ (q + 2 - μ * t) * (1 + r) ^ (-2 : ℝ) := by rw [hsplit]; ring
      _ ≤ K * (1 + δ) ^ (q + 2 - μ * t) * (1 + r) ^ (-2 : ℝ) := by gcongr
  refine ⟨Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hint_Ioi, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  have hmono : ∫ r in Set.Ioi δ, (1 + r) ^ (-μ * t) * r ^ p ≤
      ∫ r in Set.Ioi δ, K * (1 + δ) ^ (q + 2 - μ * t) * (1 + r) ^ (-2 : ℝ) :=
    setIntegral_mono_on hint_Ioi hdom_int measurableSet_Ioi hdom_pt
  have heval : ∫ r in Set.Ioi δ, K * (1 + δ) ^ (q + 2 - μ * t) * (1 + r) ^ (-2 : ℝ) =
      C * Real.exp (-α * t) := by
    rw [integral_const_mul, integral_Ioi_one_add_rpow (a := (-2 : ℝ)) (by norm_num) hδ.le]
    have h1δ : 0 < 1 + δ := by linarith
    have hpow : (1 + δ) ^ (q + 2 - μ * t) = (1 + δ) ^ (q + 2) * Real.exp (-α * t) := by
      rw [show q + 2 - μ * t = (q + 2) + (-(μ * t)) by ring, Real.rpow_add h1δ,
        Real.rpow_def_of_pos h1δ (-(μ * t))]
      congr 2
      dsimp only [α]
      ring
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, hpow]
    dsimp only [C]
    ring
  exact hmono.trans_eq heval

/-- Counterexample showing that the high-frequency integral `∫ r in Set.Ici 1, (1 + r) ^ (-t)`
does not satisfy a two-sided asymptotic equivalence `C₁ * exp (-α * t) ≤ ... ≤ C₂ * exp (-α * t)`
for any `α > 0`. -/
theorem lemma2_twoSided_exp_counterexample :
    ¬ ∃ α > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ : ℝ, ∀ t ≥ t₀,
      C₁ * Real.exp (-α * t) ≤ ∫ r in Set.Ici (1 : ℝ), (1 + r) ^ (-t) ∧
        ∫ r in Set.Ici (1 : ℝ), (1 + r) ^ (-t) ≤ C₂ * Real.exp (-α * t) := by
  rintro ⟨α, hα, C₁, hC₁, C₂, hC₂, t₀, hbound⟩
  have heval : ∀ t : ℝ, 1 < t →
      ∫ r in Set.Ici (1 : ℝ), (1 + r) ^ (-t) = 2 * Real.exp (-Real.log 2 * t) / (t - 1) := by
    intro t ht
    rw [integral_Ici_eq_integral_Ioi, integral_Ioi_one_add_rpow (by linarith) zero_le_one]
    norm_num
    rw [show (-t + 1 : ℝ) = 1 + (-t) by ring, Real.rpow_add two_pos, Real.rpow_one,
      Real.rpow_def_of_pos two_pos]
    have hrew : (1 : ℝ) + -t = -(t - 1) := by ring
    have hrew2 : Real.log 2 * -t = -(Real.log 2 * t) := by ring
    have hne : t - 1 ≠ 0 := by linarith
    rw [hrew, hrew2, div_neg]
    field_simp
  rcases le_or_gt α (Real.log 2) with hα_le | hα_gt
  · let t := max (max t₀ 2) (2 / C₁ + 2)
    have ht0 : t₀ ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    have ht1 : 1 < t := by
      have ht2 : 2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have hlow := (hbound t ht0).1
    rw [heval t ht1] at hlow
    have hexp : Real.exp (-Real.log 2 * t) ≤ Real.exp (-α * t) := by
      rw [Real.exp_le_exp]
      nlinarith
    have hle : C₁ * Real.exp (-α * t) ≤ 2 * Real.exp (-α * t) / (t - 1) := by
      refine hlow.trans ?_
      rw [div_le_div_iff_of_pos_right (by linarith)]
      gcongr
    have hC1_le : C₁ ≤ 2 / (t - 1) := by
      have h := mul_le_mul_of_nonneg_right hle (Real.exp_pos (α * t)).le
      have hcancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
        rw [← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero]
      rw [mul_assoc, hcancel, mul_one, div_mul_eq_mul_div, mul_assoc, hcancel, mul_one] at h
      exact h
    have hlt : 2 / (t - 1) < C₁ := by
      rw [div_lt_iff₀ (by linarith)]
      have htC : 2 / C₁ + 2 ≤ t := le_max_right _ _
      have := mul_le_mul_of_nonneg_left (show 2 / C₁ ≤ t - 2 by linarith) hC₁.le
      rw [mul_div_cancel₀ _ hC₁.ne'] at this
      linarith
    exact hlt.not_ge hC1_le
  · let β := α - Real.log 2
    have hβ : 0 < β := sub_pos.mpr hα_gt
    let t := max (max t₀ 2) (2 * C₂ / β ^ 2 + 1)
    have ht0 : t₀ ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    have ht1 : 1 < t := by
      have ht2 : 2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have hup := (hbound t ht0).2
    rw [heval t ht1] at hup
    have hmul : 2 * Real.exp (β * t) ≤ C₂ * (t - 1) := by
      have h1 := mul_le_mul_of_nonneg_right hup (Real.exp_pos (α * t)).le
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ t - 1)
      have hcancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
        rw [← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero]
      have hβt : Real.exp (-Real.log 2 * t) * Real.exp (α * t) = Real.exp (β * t) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [β]
        ring
      calc
        2 * Real.exp (β * t) =
            2 * Real.exp (-Real.log 2 * t) / (t - 1) * Real.exp (α * t) * (t - 1) := by
          rw [div_mul_eq_mul_div, mul_assoc, hβt, div_mul_cancel₀ _ (by linarith : t - 1 ≠ 0)]
        _ ≤ C₂ * Real.exp (-α * t) * Real.exp (α * t) * (t - 1) := h2
        _ = C₂ * (t - 1) := by
          rw [show C₂ * Real.exp (-α * t) * Real.exp (α * t) * (t - 1) =
            C₂ * (Real.exp (-α * t) * Real.exp (α * t)) * (t - 1) by ring, hcancel, mul_one]
    have hquad : (β * t) ^ 2 / 2 ≤ Real.exp (β * t) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := β * t) (mul_nonneg hβ.le (by linarith [ht1])) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      nlinarith [mul_nonneg hβ.le (by linarith [ht1] : 0 ≤ t)]
    have hC2t : C₂ * (t - 1) ≤ C₂ * t := by nlinarith
    have hle : β ^ 2 * t ^ 2 ≤ C₂ * t := by
      have : β ^ 2 * t ^ 2 ≤ 2 * Real.exp (β * t) := by linarith
      exact this.trans (hmul.trans hC2t)
    have hlt : C₂ * t < β ^ 2 * t ^ 2 := by
      have htC : 2 * C₂ / β ^ 2 + 1 ≤ t := le_max_right _ _
      have h1 : 2 * C₂ < β ^ 2 * t := by
        have := mul_le_mul_of_nonneg_left (show 2 * C₂ / β ^ 2 + 1 ≤ t from htC) (sq_nonneg β)
        rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hβ.ne')] at this
        linarith [pow_pos hβ 2]
      nlinarith
    exact hlt.not_ge hle

end Papers.arxiv_2209_10154
