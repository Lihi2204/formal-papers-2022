module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2205_04084.Definition

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_2205_04084.HalfPlaneBranchCut
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Harnack Failure and Exterior Non-Vanishing for the Half-Laplacian

Formalization of Section 3, Surprise 4 (`\eqref{dirchlet_prob2}`–`\eqref{soln_1_proof}`,
lines 200–215) of Debajyoti Choudhuri, *A quick sneak-peek at the $s$-fractional Laplacian
operator* (`arXiv:2205.04084`).

## Main declarations

* `Papers.arxiv_2205_04084.invSqrtBall1D`, `Papers.arxiv_2205_04084.invSqrtBall1D_def`,
  `Papers.arxiv_2205_04084.invSqrtBall1D_of_abs_lt`,
  `Papers.arxiv_2205_04084.invSqrtBall1D_of_one_le_abs`,
  `Papers.arxiv_2205_04084.invSqrtBall1D_nonneg`,
  `Papers.arxiv_2205_04084.integrable_invSqrtBall1D`,
  `Papers.arxiv_2205_04084.memWeightedLs_invSqrtBall1D`: the Surprise 4 profile
  `(1 - x ^ 2) ^ (-1 / 2)` on `(-1, 1)` extended by `0` outside, and its `L^1`/`L_s` regularity.
* `Papers.arxiv_2205_04084.integrable_secondDiffKernel1D_invSqrtBall1D_of_abs_lt`,
  `Papers.arxiv_2205_04084.integrable_secondDiffKernel1D_invSqrtBall1D_of_one_lt_abs`,
  `Papers.arxiv_2205_04084.integrable_secondDiffKernel1D_invSqrtBall1D`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_invSqrtBall1D_eq_zero`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_invSqrtBall1D_eq_zero`,
  `Papers.arxiv_2205_04084.isFracLaplacianZeroOn_invSqrtBall1D`: exact vanishing of
  `(-Δ)^{1/2} invSqrtBall1D` pointwise, in principal value, and distributionally on `(-1, 1)`.
* `Papers.arxiv_2205_04084.halfLaplacian1D_invSqrtBall1D_of_one_lt_abs`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_invSqrtBall1D_of_one_lt_abs`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_invSqrtBall1D_neg_of_one_lt_abs`,
  `Papers.arxiv_2205_04084.not_isFracLaplacianZeroOn_invSqrtBall1D_univ`: exact exterior
  evaluation
  `(-Δ)^{1/2} invSqrtBall1D x = -|x| / (x ^ 2 - 1) ^ (3 / 2) < 0` on `1 < |x|` and refutation
  of the global distributional equation on `ℝ`.
* `Papers.arxiv_2205_04084.invSqrtComplexExtension`,
  `Papers.arxiv_2205_04084.analyticAt_invSqrtComplexExtension`,
  `Papers.arxiv_2205_04084.analyticAt_invSqrtComplexExtension_ofReal`,
  `Papers.arxiv_2205_04084.harmonicOnNhd_invSqrtComplexExtension_re`,
  `Papers.arxiv_2205_04084.tendsto_invSqrtComplexExtension_re_boundary`,
  `Papers.arxiv_2205_04084.tendsto_neg_deriv_invSqrtComplexExtension_re_of_abs_lt`,
  `Papers.arxiv_2205_04084.tendsto_neg_deriv_invSqrtComplexExtension_re_of_one_lt_abs`,
  `Papers.arxiv_2205_04084.harnack_failure_invSqrtBall1D`: upper half-plane harmonic extension,
  boundary trace on `|x| ≠ 1`, Dirichlet-to-Neumann normal limits, and failure of Harnack's
  inequality on `(-1, 1)`.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Section 3, Surprise 4 (`\label{dirchlet_prob2}`–`\label{soln_1_proof}`, lines 200–215):
    `Papers.arxiv_2205_04084.invSqrtBall1D`,
    `Papers.arxiv_2205_04084.fracLaplacian1D_invSqrtBall1D_eq_zero`,
    `Papers.arxiv_2205_04084.isFracLaplacianZeroOn_invSqrtBall1D`,
    `Papers.arxiv_2205_04084.fracLaplacian1D_invSqrtBall1D_of_one_lt_abs`,
    `Papers.arxiv_2205_04084.not_isFracLaplacianZeroOn_invSqrtBall1D_univ`,
    `Papers.arxiv_2205_04084.invSqrtComplexExtension`,
    `Papers.arxiv_2205_04084.harnack_failure_invSqrtBall1D`.

## Formalization Notes

* Display `\eqref{dirchlet_prob2}` (line 203) asserts `(-Δ)^{1/2} u = 0` in `ℝ` for `u` equal to
  `(1 - x ^ 2) ^ (-1 / 2)` on `(-1, 1)` and `0` outside. While `(-Δ)^{1/2} u(x) = 0` holds on
  `(-1, 1)`, for `1 < |x|` we have `(-Δ)^{1/2} u(x) = -|x| / (x ^ 2 - 1) ^ (3 / 2) < 0` and
  `¬ IsFracLaplacianZeroOn (1 / 2) invSqrtBall1D Set.univ`.
-/

@[expose] public section

noncomputable section


namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

section Surprise4

/-- Surprise 4 radial inverse-square-root profile `u(x) = (1 - x ^ 2) ^ (-1 / 2)` on `(-1, 1)`
extended by `0` outside `(-1, 1)` (`\eqref{soln_1}`). -/
def invSqrtBall1D (x : ℝ) : ℝ :=
  if |x| < 1 then (Real.sqrt (1 - x ^ 2))⁻¹ else 0

/-- Definitional formula for `invSqrtBall1D`. -/
theorem invSqrtBall1D_def (x : ℝ) :
    invSqrtBall1D x = if |x| < 1 then (Real.sqrt (1 - x ^ 2))⁻¹ else 0 :=
  rfl

@[simp]
theorem invSqrtBall1D_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    invSqrtBall1D x = (Real.sqrt (1 - x ^ 2))⁻¹ := by
  simp [invSqrtBall1D_def, hx]

@[simp]
theorem invSqrtBall1D_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    invSqrtBall1D x = 0 := by
  simp [invSqrtBall1D_def, not_lt.mpr hx]

/-- Nonnegativity of `invSqrtBall1D`. -/
theorem invSqrtBall1D_nonneg (x : ℝ) : 0 ≤ invSqrtBall1D x := by
  by_cases hx : |x| < 1 <;> simp [invSqrtBall1D_def, hx, Real.sqrt_nonneg]

@[simp]
theorem invSqrtBall1D_neg (x : ℝ) : invSqrtBall1D (-x) = invSqrtBall1D x := by
  simp [invSqrtBall1D_def]

/-- Value `invSqrtBall1D 0 = 1`. -/
theorem invSqrtBall1D_zero : invSqrtBall1D 0 = 1 := by simp

private lemma invSqrtBall1D_eq_one_div_sqrt (x : ℝ) :
    invSqrtBall1D x = 1 / Real.sqrt (1 - x ^ 2) := by
  by_cases hx : |x| < 1
  · simp [hx, one_div]
  · have hx1 : 1 ≤ |x| := not_lt.mp hx
    have hle : 1 - x ^ 2 ≤ 0 := by nlinarith [sq_abs x]
    rw [invSqrtBall1D_of_one_le_abs hx1, Real.sqrt_eq_zero_of_nonpos hle, div_zero]

private lemma measurable_invSqrtBall1D : Measurable invSqrtBall1D := by
  rw [show invSqrtBall1D = fun x : ℝ ↦ 1 / Real.sqrt (1 - x ^ 2) from
    funext invSqrtBall1D_eq_one_div_sqrt]
  exact measurable_const.div ((measurable_const.sub (measurable_id.pow_const 2)).sqrt)

/-- Global Lebesgue integrability of `invSqrtBall1D` on `ℝ`. -/
theorem integrable_invSqrtBall1D : Integrable invSqrtBall1D := by
  rw [show invSqrtBall1D = fun x : ℝ ↦ 1 / Real.sqrt (1 - x ^ 2) from
    funext invSqrtBall1D_eq_one_div_sqrt]
  exact TauCeti.integrable_one_div_sqrt_one_sub_sq

/-- Membership of `invSqrtBall1D` in the fractional weighted tail space `L_s(ℝ)`. -/
theorem memWeightedLs_invSqrtBall1D {s : ℝ} :
    TauCeti.RealFracSobolev.MemWeightedLs s invSqrtBall1D := by
  rw [TauCeti.RealFracSobolev.memWeightedLs_iff]
  refine ⟨integrable_invSqrtBall1D.aestronglyMeasurable, ?_⟩
  set α : ℝ := (Module.finrank ℝ ℝ : ℝ) + 2 * s
  have hm2 : Measurable (fun x : ℝ ↦ (1 + ‖x‖ ^ α)⁻¹) :=
    (measurable_const.add (measurable_norm.pow_const α)).inv
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ invSqrtBall1D x / (1 + ‖x‖ ^ α)) volume :=
    (integrable_invSqrtBall1D.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
      (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  refine integrable_invSqrtBall1D.norm.mono' hm (.of_forall fun x ↦ ?_)
  have hden : 1 ≤ 1 + ‖x‖ ^ α := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) α)
  have hden' : 1 ≤ 1 + |x| ^ α := by simpa [Real.norm_eq_abs] using hden
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden')]
  exact div_le_self (abs_nonneg _) hden'

private lemma hasDerivAt_invSqrt {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun y : ℝ ↦ (Real.sqrt (1 - y ^ 2))⁻¹)
      (z * (1 - z ^ 2) ^ (-(3 / 2 : ℝ))) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz]
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * z) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z) using 1; ring
  have hinv : HasDerivAt (fun y : ℝ ↦ (Real.sqrt (1 - y ^ 2))⁻¹)
      (-(-(2 * z) / (2 * Real.sqrt (1 - z ^ 2))) / (Real.sqrt (1 - z ^ 2)) ^ 2) z := by
    convert (hpoly.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne' using 1; ring
  refine hinv.congr_deriv ?_
  rw [Real.sq_sqrt hpos.le, Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']

private lemma hasDerivAt_invSqrt_deriv {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun y : ℝ ↦ y * (1 - y ^ 2) ^ (-(3 / 2 : ℝ)))
      ((1 + 2 * z ^ 2) * (1 - z ^ 2) ^ (-(5 / 2 : ℝ))) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz]
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * z) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z) using 1; ring
  have hrpow : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ)) * (1 - z ^ 2) ^ (-(3 / 2 : ℝ) - 1) * (-2 * z)) z :=
    (hpoly.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)
  refine ((hasDerivAt_id z).mul hrpow).congr_deriv ?_
  rw [show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by norm_num,
    show -(3 / 2 : ℝ) = -(5 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hpos, Real.rpow_one]
  simp only [id_eq]; ring

private lemma invSqrtBall1D_second_diff_bound {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x h : ℝ, x + |h| ∈ Icc (-R) R → x - |h| ∈ Icc (-R) R →
      |invSqrtBall1D (x + h) + invSqrtBall1D (x - h) - 2 * invSqrtBall1D x| ≤ 2 * M₂ * h ^ 2 := by
  set M₂ : ℝ := (1 + 2 * R ^ 2) * (1 - R ^ 2) ^ (-(5 / 2 : ℝ))
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  have hM₂ : 0 ≤ M₂ := by positivity
  refine ⟨M₂, hM₂, fun x h hpos hneg ↦ ?_⟩
  have hsub : ∀ z ∈ Icc (-R) R, |z| < 1 := fun z hz ↦ lt_of_le_of_lt (abs_le.mpr hz) hR1
  have hbound : ∀ z ∈ Icc (-R) R, |(1 + 2 * z ^ 2) * (1 - z ^ 2) ^ (-(5 / 2 : ℝ))| ≤ M₂ := by
    intro z hz
    have hzp : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp (hsub z hz)]
    rw [abs_of_nonneg (by positivity)]
    have hz_sq : z ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hz.1, hR0]) (by linarith [hz.2, hR0])
    have hpow : (1 - z ^ 2) ^ (-(5 / 2 : ℝ)) ≤ (1 - R ^ 2) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1R (by linarith) (by norm_num)
    exact mul_le_mul (by linarith) hpow (by positivity) (by positivity)
  have hmain := second_diff_le_of_bdd_deriv hM₂ (fun z hz ↦ hasDerivAt_invSqrt (hsub z hz))
    (fun z hz ↦ hasDerivAt_invSqrt_deriv (hsub z hz)) hbound hpos hneg
  have hx_m : x ∈ Icc (-R) R :=
    ⟨by linarith [hneg.1, abs_nonneg h], by linarith [hpos.2, abs_nonneg h]⟩
  have hxh_p : x + h ∈ Icc (-R) R :=
    ⟨by linarith [hneg.1, neg_le_abs h], by linarith [hpos.2, le_abs_self h]⟩
  have hxh_n : x - h ∈ Icc (-R) R :=
    ⟨by linarith [hneg.1, le_abs_self h], by linarith [hpos.2, neg_le_abs h]⟩
  simpa [invSqrtBall1D_of_abs_lt (hsub _ hxh_p), invSqrtBall1D_of_abs_lt (hsub _ hxh_n),
    invSqrtBall1D_of_abs_lt (hsub _ hx_m)] using hmain

/-- Integrability of `secondDiffKernel1D invSqrtBall1D x` for `|x| < 1`. -/
theorem integrable_secondDiffKernel1D_invSqrtBall1D_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    Integrable (secondDiffKernel1D invSqrtBall1D x) := by
  set R : ℝ := (1 + |x|) / 2
  set δ : ℝ := (1 - |x|) / 2
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨M₂, _, hquad⟩ := invSqrtBall1D_second_diff_bound hR0 hR1
  refine integrable_secondDiffKernel1D_of_integrable_of_bound integrable_invSqrtBall1D
    (C := 2 * M₂) hδ fun t ht ↦ ?_
  have hR_eq : R = |x| + δ := by dsimp only [R, δ]; ring
  have hpos : x + |t| ∈ Icc (-R) R := by
    rw [abs_of_pos ht.1]
    constructor <;> linarith [neg_abs_le x, le_abs_self x, ht.1, ht.2]
  have hneg : x - |t| ∈ Icc (-R) R := by
    rw [abs_of_pos ht.1]
    constructor <;> linarith [neg_abs_le x, le_abs_self x, ht.1, ht.2]
  exact hquad x t hpos hneg

/-- Integrability of `secondDiffKernel1D invSqrtBall1D x` for `1 < |x|`. -/
theorem integrable_secondDiffKernel1D_invSqrtBall1D_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    Integrable (secondDiffKernel1D invSqrtBall1D x) := by
  set δ : ℝ := (|x| - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  refine integrable_secondDiffKernel1D_of_integrable_of_bound integrable_invSqrtBall1D
    (C := 0) hδ fun t ht ↦ ?_
  have ht_le : t ≤ (|x| - 1) / 2 := ht.2
  have hxt_pos : 1 ≤ |x + t| := by
    have := abs_sub_abs_le_abs_add x t; rw [abs_of_pos ht.1] at this; linarith
  have hxt_neg : 1 ≤ |x - t| := by
    have := abs_sub_abs_le_abs_sub x t; rw [abs_of_pos ht.1] at this; linarith
  rw [invSqrtBall1D_of_one_le_abs hxt_pos, invSqrtBall1D_of_one_le_abs hxt_neg,
    invSqrtBall1D_of_one_le_abs hx.le]
  norm_num

/-- Integrability of `secondDiffKernel1D invSqrtBall1D x` for every `|x| ≠ 1`. -/
theorem integrable_secondDiffKernel1D_invSqrtBall1D {x : ℝ} (hx : |x| ≠ 1) :
    Integrable (secondDiffKernel1D invSqrtBall1D x) :=
  hx.lt_or_gt.elim integrable_secondDiffKernel1D_invSqrtBall1D_of_abs_lt
    integrable_secondDiffKernel1D_invSqrtBall1D_of_one_lt_abs

private lemma invSqrt_antideriv_hasDerivAt {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hxy : y ≠ x) :
    HasDerivAt (fun u : ℝ ↦
        (1 - x ^ 2)⁻¹ * (Real.sqrt (1 - u ^ 2) / (x - u)) -
          x / (1 - x ^ 2) ^ (3 / 2 : ℝ) *
            Real.log ((1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2)) / |x - u|))
      (1 / ((x - y) ^ 2 * Real.sqrt (1 - y ^ 2))) y := by
  have hxpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hypos : 0 < 1 - y ^ 2 := by nlinarith [abs_lt.mp hy]
  have hsx : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hxpos
  have hsy : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hypos
  have h32 : (1 - x ^ 2) ^ (3 / 2 : ℝ) = (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hxpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  convert ((hasDerivAt_quot_sqrt hy hxy).const_mul (1 - x ^ 2)⁻¹).sub
    ((hasDerivAt_log_chord hx hy hxy).const_mul (x / (1 - x ^ 2) ^ (3 / 2 : ℝ))) using 1
  rw [h32]; field_simp [hxpos.ne', hsx.ne', hsy.ne', sub_ne_zero.mpr hxy.symm]; ring

private lemma integral_invSqrt_right_tail {x t : ℝ} (hx : |x| < 1) (ht0 : 0 < t) (ht1 : t < 1 - x) :
    ∫ s in Ioi t, invSqrtBall1D (x + s) / s ^ 2 =
      (1 - x ^ 2)⁻¹ * (Real.sqrt (1 - (x + t) ^ 2) / t) +
        x / (1 - x ^ 2) ^ (3 / 2 : ℝ) *
          Real.log ((1 - x * (x + t) +
            Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) / t) := by
  have hx_abs := abs_lt.mp hx
  have hIoc : ∫ s in Ioi t, invSqrtBall1D (x + s) / s ^ 2 =
      ∫ s in Ioc t (1 - x), invSqrtBall1D (x + s) / s ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs1 : s ∈ Ioi t
    · by_cases hs2 : s ≤ 1 - x
      · rw [Set.indicator_of_mem hs1, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs1, hs2⟩)]
      · simp [hs1, hs2, invSqrtBall1D_of_one_le_abs (le_trans (by linarith) (le_abs_self (x + s)))]
    · have hs2 : s ∉ Ioc t (1 - x) := fun h ↦ hs1 h.1
      simp [hs1, hs2]
  have heq_y : ∫ s in Ioc t (1 - x), invSqrtBall1D (x + s) / s ^ 2 =
      ∫ y in (x + t)..1, 1 / ((x - y) ^ 2 * Real.sqrt (1 - y ^ 2)) := by
    rw [← intervalIntegral.integral_of_le ht1.le]
    have hcongr : ∫ s in t..(1 - x), invSqrtBall1D (x + s) / s ^ 2 =
        ∫ s in t..(1 - x), 1 / ((x - (s + x)) ^ 2 * Real.sqrt (1 - (s + x) ^ 2)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [invSqrtBall1D_eq_one_div_sqrt, show x - (s + x) = -s by ring, neg_sq, div_div,
        mul_comm (Real.sqrt _), add_comm s x]
    rw [hcongr, intervalIntegral.integral_comp_add_right
      (fun y : ℝ ↦ 1 / ((x - y) ^ 2 * Real.sqrt (1 - y ^ 2))) x,
      show t + x = x + t by ring, show 1 - x + x = 1 by ring]
  have hint_y : IntervalIntegrable (fun y : ℝ ↦ 1 / ((x - y) ^ 2 * Real.sqrt (1 - y ^ 2)))
      volume (x + t) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hm : Measurable (fun y : ℝ ↦ 1 / ((x - y) ^ 2 * Real.sqrt (1 - y ^ 2))) :=
      measurable_const.div (((measurable_const.sub measurable_id).pow_const 2).mul
        ((measurable_const.sub (measurable_id.pow_const 2)).sqrt))
    refine (TauCeti.integrable_one_div_sqrt_one_sub_sq.const_mul (t ^ 2)⁻¹).integrableOn.mono'
      hm.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun y hy ↦ ?_))
    have hsq : t ^ 2 ≤ (x - y) ^ 2 := by
      rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]
      exact sq_le_sq' (by linarith [hy.1]) (by linarith [hy.1])
    have hinv : ((x - y) ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos ht0) hsq
    rw [Real.norm_eq_abs, abs_div, abs_one, abs_mul, abs_sq,
      abs_of_nonneg (Real.sqrt_nonneg _),
      show 1 / ((x - y) ^ 2 * Real.sqrt (1 - y ^ 2)) =
        ((x - y) ^ 2)⁻¹ * (1 / Real.sqrt (1 - y ^ 2)) by rw [div_eq_mul_inv, mul_inv]; ring]
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  let G : ℝ → ℝ := fun u ↦
    (1 - x ^ 2)⁻¹ * (Real.sqrt (1 - u ^ 2) / (x - u)) -
      x / (1 - x ^ 2) ^ (3 / 2 : ℝ) *
        Real.log ((1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2)) / |x - u|)
  have hcont : ContinuousOn G (Icc (x + t) 1) := by
    have havoid : x ∉ Icc (x + t) 1 := fun h ↦ by linarith [h.1]
    have hq : ContinuousOn (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2) / (x - u)) (Icc (x + t) 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by linarith [hu.1]
    exact (continuousOn_const.mul hq).sub (continuousOn_const.mul
      (continuousOn_log_chord hx (Icc_subset_Icc (by linarith) le_rfl) havoid))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : x + t ≤ 1) hcont
    (fun y hy ↦ invSqrt_antideriv_hasDerivAt hx (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩)
      (by linarith [hy.1])) hint_y
  have hG1 : G 1 = 0 := by
    have hdiv : (1 - x * 1 + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - 1 ^ 2)) / |x - 1| = 1 := by
      rw [one_pow, sub_self, Real.sqrt_zero, mul_zero, add_zero, mul_one,
        abs_of_neg (by linarith), neg_sub, div_self (by linarith)]
    dsimp only [G]; rw [hdiv, Real.log_one, mul_zero, sub_zero, one_pow, sub_self,
      Real.sqrt_zero, zero_div, mul_zero]
  have hGt : G (x + t) = -((1 - x ^ 2)⁻¹ * (Real.sqrt (1 - (x + t) ^ 2) / t)) -
      x / (1 - x ^ 2) ^ (3 / 2 : ℝ) *
        Real.log ((1 - x * (x + t) +
          Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) / t) := by
    dsimp only [G]; rw [show x - (x + t) = -t by ring, abs_neg, abs_of_pos ht0, div_neg]; ring
  rw [hIoc, heq_y, hftc, hG1, hGt]; ring

private lemma integral_invSqrt_left_tail {x t : ℝ} (hx : |x| < 1) (ht0 : 0 < t) (ht1 : t < 1 + x) :
    ∫ s in Ioi t, invSqrtBall1D (x - s) / s ^ 2 =
      (1 - x ^ 2)⁻¹ * (Real.sqrt (1 - (x - t) ^ 2) / t) -
        x / (1 - x ^ 2) ^ (3 / 2 : ℝ) *
          Real.log ((1 - x * (x - t) +
            Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2)) / t) := by
  have h := integral_invSqrt_right_tail (x := -x) (by simpa) ht0 (by linarith)
  have heq : (fun s : ℝ ↦ invSqrtBall1D (x - s) / s ^ 2) =
      fun s : ℝ ↦ invSqrtBall1D (-x + s) / s ^ 2 := by
    ext s; rw [show x - s = -(-x + s) by ring, invSqrtBall1D_neg]
  rw [heq, h, neg_sq, show (-x + t) ^ 2 = (x - t) ^ 2 by ring,
    show (-x) * (-x + t) = x * (x - t) by ring]; ring

private lemma halfLaplacian1D_invSqrtBall1D_eq_zero {x : ℝ} (hx : |x| < 1) :
    halfLaplacian1D invSqrtBall1D x = 0 := by
  have htend_Ioi := tendsto_integral_Ioi_halfLaplacian1D
    (integrable_secondDiffKernel1D_invSqrtBall1D_of_abs_lt hx)
  have hxpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  set δ : ℝ := min (1 - x) (1 + x)
  have hδ : 0 < δ := lt_min (by linarith [(abs_lt.mp hx).2]) (by linarith [(abs_lt.mp hx).1])
  have hev : ∀ᶠ t in 𝓝[>] 0, ∫ s in Ioi t, secondDiffKernel1D invSqrtBall1D x s =
      (1 - x ^ 2)⁻¹ * ((Real.sqrt (1 - (x + t) ^ 2) + Real.sqrt (1 - (x - t) ^ 2) -
        2 * Real.sqrt (1 - x ^ 2)) / t) +
      x / (1 - x ^ 2) ^ (3 / 2 : ℝ) * Real.log (
        (1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) /
          (1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht0 htδ
    have ht0' : 0 < t := ht0
    have ht1 : t < 1 - x := lt_of_lt_of_le htδ (min_le_left _ _)
    have ht2 : t < 1 + x := lt_of_lt_of_le htδ (min_le_right _ _)
    have hsqrt_id : (1 - x ^ 2)⁻¹ * (2 * Real.sqrt (1 - x ^ 2) / t) =
        2 * invSqrtBall1D x / t := by
      rw [invSqrtBall1D_of_abs_lt hx]
      have hsq := Real.mul_self_sqrt hxpos.le
      field_simp [hxpos.ne', (Real.sqrt_pos.mpr hxpos).ne', ht0'.ne']; linarith [hsq]
    rw [integral_Ioi_secondDiffKernel1D_eq integrable_invSqrtBall1D x ht0',
      integral_invSqrt_right_tail hx ht0' ht1, integral_invSqrt_left_tail hx ht0' ht2,
      ← hsqrt_id, ← log_chord_sub_eq_ratio hx ht0' ht1 ht2]; ring
  have htend_rhs : Tendsto (fun t : ℝ ↦
      (1 - x ^ 2)⁻¹ * ((Real.sqrt (1 - (x + t) ^ 2) + Real.sqrt (1 - (x - t) ^ 2) -
        2 * Real.sqrt (1 - x ^ 2)) / t) +
      x / (1 - x ^ 2) ^ (3 / 2 : ℝ) * Real.log (
        (1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) /
          (1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_secondDiff_sqrt_div_zero hx).const_mul (1 - x ^ 2)⁻¹).add
      ((tendsto_log_chord_ratio_zero hx).const_mul (x / (1 - x ^ 2) ^ (3 / 2 : ℝ)))
  exact tendsto_nhds_unique htend_Ioi (htend_rhs.congr' (EventuallyEq.symm hev))

/-- Pointwise vanishing of `fracLaplacian1D (1 / 2) invSqrtBall1D` on `(-1, 1)`. -/
theorem fracLaplacian1D_invSqrtBall1D_eq_zero {x : ℝ} (hx : |x| < 1) :
    fracLaplacian1D (1 / 2) invSqrtBall1D x = 0 := by
  have hbridge := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D
    (integrable_secondDiffKernel1D_invSqrtBall1D_of_abs_lt hx)
  rw [halfLaplacian1D_invSqrtBall1D_eq_zero hx] at hbridge
  exact (mul_eq_zero.mp hbridge.symm).resolve_left (neg_ne_zero.mpr Real.pi_ne_zero)

/-- Principal-value vanishing of `fracLaplacianPV (1 / 2) invSqrtBall1D` on
`(-1, 1)`. -/
theorem fracLaplacianPV_invSqrtBall1D_eq_zero {x : ℝ} (hx : |x| < 1) :
    fracLaplacianPV (1 / 2) invSqrtBall1D x = 0 := by
  rw [fracLaplacianPV_eq_fracLaplacian1D_of_integrable integrable_invSqrtBall1D
      (integrable_secondDiffKernel1D_invSqrtBall1D_of_abs_lt hx),
    fracLaplacian1D_invSqrtBall1D_eq_zero hx]

private lemma contDiff_compactSupport_secondDiff_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ M₀ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₂ ∧ (∀ y : ℝ, |φ y| ≤ M₀) ∧
      ∀ x h : ℝ, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ 2 * M₂ * h ^ 2 := by
  obtain ⟨M₀, hM₀⟩ := hc.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hM₀_le : ∀ y : ℝ, |φ y| ≤ max M₀ 0 := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · exact (hM₀ y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact le_max_right _ _
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hcont2 : Continuous (deriv (deriv φ)) := by
    rw [show deriv (deriv φ) = iteratedDeriv 2 φ from funext fun z ↦ by
      rw [show (2 : ℕ) = Nat.succ 1 by rfl, iteratedDeriv_succ (n := 1), iteratedDeriv_one]]
    exact hφ2.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨M₂, hM₂⟩ := hc.deriv.deriv.isCompact.exists_bound_of_continuousOn hcont2.continuousOn
  have hM₂_le : ∀ z : ℝ, |deriv (deriv φ) z| ≤ max M₂ 0 := fun z ↦ by
    by_cases hz : z ∈ tsupport (deriv (deriv φ))
    · exact (hM₂ z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact le_max_right _ _
  refine ⟨max M₀ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, hM₀_le, fun x h ↦ ?_⟩
  exact second_diff_le_of_bdd_deriv (le_max_right _ _) (a := x - |h|) (b := x + |h|)
    (fun z _ ↦ (hφ2.differentiable (by norm_num) z).hasDerivAt)
    (fun z _ ↦ (((contDiff_succ_iff_deriv (n := 1)).mp hφ2).2.2.differentiable
      (by norm_num) z).hasDerivAt)
    (fun z _ ↦ hM₂_le z) ⟨by linarith [abs_nonneg h], le_rfl⟩
    ⟨le_rfl, by linarith [abs_nonneg h]⟩

private lemma prod_integrable_invSqrt_secondDiff_test {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (Function.uncurry fun x h : ℝ ↦
      invSqrtBall1D x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ (2 : ℝ)))
      ((volume : Measure ℝ).prod volume) := by
  obtain ⟨M₀, M₂, _, _, hM₀, hφ_quad⟩ := contDiff_compactSupport_secondDiff_bound hφ hc
  let W : ℝ → ℝ := fun h ↦ (if |h| ≤ 1 then 2 * M₂ else 0) +
    4 * M₀ * (if 1 < |h| then (h ^ 2)⁻¹ else 0)
  have hind1 : Integrable (fun h : ℝ ↦ if |h| ≤ 1 then 2 * M₂ else 0) := by
    have hsub : (fun h : ℝ ↦ if |h| ≤ 1 then 2 * M₂ else 0) =
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 2 * M₂) := by
      ext h; simp only [Set.indicator_apply, Set.mem_Icc, abs_le]
    rw [hsub]; exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hW_int : Integrable W :=
    hind1.add ((integrable_inv_sq_outside zero_lt_one).const_mul (4 * M₀))
  have hm1 : Continuous (fun p : ℝ × ℝ ↦ φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) := by fun_prop
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ (‖p.2‖ ^ (2 : ℝ))⁻¹) :=
    ((measurable_norm.comp measurable_snd).pow_const 2).inv
  have hmul : AEStronglyMeasurable (Function.uncurry fun x h : ℝ ↦
      invSqrtBall1D x * ((φ (x + h) + φ (x - h) - 2 * φ x) * (‖h‖ ^ (2 : ℝ))⁻¹))
      ((volume : Measure ℝ).prod volume) :=
    (integrable_invSqrtBall1D.aestronglyMeasurable.comp_fst).mul
      (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable)
  have hm : AEStronglyMeasurable (Function.uncurry fun x h : ℝ ↦
      invSqrtBall1D x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ (2 : ℝ)))
      ((volume : Measure ℝ).prod volume) :=
    hmul.congr (.of_forall fun p ↦ by dsimp only [Function.uncurry]; rw [div_eq_mul_inv])
  refine (integrable_invSqrtBall1D.norm.mul_prod hW_int).mono' hm (.of_forall fun p ↦ ?_)
  change ‖invSqrtBall1D p.1 * ((φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) /
    ‖p.2‖ ^ (2 : ℝ))‖ ≤ |invSqrtBall1D p.1| * W p.2
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  by_cases hp0 : p.2 = 0
  · have hW0 : 0 ≤ W 0 := add_nonneg (by split_ifs <;> positivity)
      (mul_nonneg (by positivity) (by split_ifs <;> positivity))
    rw [hp0, sq, mul_zero, div_zero]
    exact hW0
  · have hp_pos : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp0
    by_cases hp1 : |p.2| ≤ 1
    · simp only [W, hp1, ↓reduceIte, not_lt.mpr hp1, mul_zero, add_zero]
      rw [div_le_iff₀ hp_pos]; exact hφ_quad p.1 p.2
    · have hgt : 1 < |p.2| := lt_of_not_ge hp1
      simp only [W, hp1, ↓reduceIte, hgt, zero_add, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 := abs_sub (φ (p.1 + p.2) + φ (p.1 - p.2)) (2 * φ p.1)
      have h2 := abs_add_le (φ (p.1 + p.2)) (φ (p.1 - p.2))
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h1
      linarith [hM₀ (p.1 + p.2), hM₀ (p.1 - p.2), hM₀ p.1]

private lemma prod_integrable_abs_mul_invSqrt_shift {φ : ℝ → ℝ} (hc : HasCompactSupport φ)
    (hφ : Continuous φ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Integrable (Function.uncurry fun y h : ℝ ↦ |φ y| * |invSqrtBall1D (y + s * h)|)
      ((volume : Measure ℝ).prod volume) := by
  have hm : AEStronglyMeasurable
      (Function.uncurry fun y h : ℝ ↦ |φ y| * |invSqrtBall1D (y + s * h)|)
      ((volume : Measure ℝ).prod volume) :=
    ((hφ.abs.measurable.comp measurable_fst).mul
      ((continuous_abs.measurable.comp measurable_invSqrtBall1D).comp (measurable_fst.add
        (measurable_const.mul measurable_snd)))).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  have h1 : ∀ y : ℝ, Integrable (fun h : ℝ ↦ |φ y| * |invSqrtBall1D (y + s * h)|) volume ∧
      ∫ h : ℝ, ‖|φ y| * |invSqrtBall1D (y + s * h)|‖ = |φ y| * ∫ z : ℝ, |invSqrtBall1D z| := by
    intro y
    have hshift : Integrable (fun h : ℝ ↦ |invSqrtBall1D (y + s * h)|) := by
      rcases hs with rfl | rfl
      · simpa [one_mul] using integrable_invSqrtBall1D.norm.comp_add_left y
      · simpa [neg_one_mul, sub_eq_add_neg] using integrable_invSqrtBall1D.norm.comp_sub_left y
    refine ⟨hshift.const_mul _, ?_⟩
    have hn : (fun h : ℝ ↦ ‖|φ y| * |invSqrtBall1D (y + s * h)|‖) =
        fun h : ℝ ↦ |φ y| * |invSqrtBall1D (y + s * h)| := by
      ext h; exact Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [hn, integral_const_mul]
    congr 1
    rcases hs with rfl | rfl
    · simpa [one_mul] using integral_add_left_eq_self (fun z ↦ |invSqrtBall1D z|) y
    · simpa [neg_one_mul, sub_eq_add_neg] using
        integral_sub_left_eq_self (fun z ↦ |invSqrtBall1D z|) volume y
  refine ⟨.of_forall fun y ↦ (h1 y).1, ?_⟩
  refine ((hφ.integrable_of_hasCompactSupport hc).norm.mul_const
    (∫ z : ℝ, |invSqrtBall1D z|)).congr (.of_forall fun y ↦ ?_)
  dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, ← (h1 y).2]

private lemma prod_integrable_test_secondDiff_invSqrt {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ioo (-1) 1) :
    Integrable (Function.uncurry fun y h : ℝ ↦
      φ y * ((invSqrtBall1D (y + h) + invSqrtBall1D (y - h) - 2 * invSqrtBall1D y) /
        ‖h‖ ^ (2 : ℝ))) ((volume : Measure ℝ).prod volume) := by
  by_cases hne : (tsupport φ).Nonempty; swap
  · rw [not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ y : ℝ, φ y = 0 := fun y ↦ image_eq_zero_of_notMem_tsupport (by simp [hne])
    simp only [h0, zero_mul, Function.uncurry_def]; exact integrable_zero _ _ _
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hc.isCompact.exists_isMaxOn hne continuous_abs.continuousOn
  set r : ℝ := |x₀|
  have hr_lt : r < 1 := abs_lt.mpr (mem_Ioo.mp (hsupp hx₀_mem))
  set R : ℝ := (1 + r) / 2
  set δ : ℝ := (1 - r) / 2
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨K₂, _, hquad_u⟩ := invSqrtBall1D_second_diff_bound hR0 hR1
  let K₀ : ℝ := (Real.sqrt (1 - r ^ 2))⁻¹
  have hr1_pos : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr_lt, abs_nonneg x₀]
  have hK₀ : ∀ y ∈ tsupport φ, |invSqrtBall1D y| ≤ K₀ := fun y hy ↦ by
    have hyr : |y| ≤ r := hx₀_max hy
    rw [invSqrtBall1D_of_abs_lt (lt_of_le_of_lt hyr hr_lt), abs_of_nonneg (by positivity)]
    have hsq : y ^ 2 ≤ r ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.mp hyr).1, abs_nonneg x₀])
        (by linarith [(abs_le.mp hyr).2, abs_nonneg x₀])
    exact inv_anti₀ (Real.sqrt_pos.mpr hr1_pos) (Real.sqrt_le_sqrt (by linarith))
  have hm1 : Measurable (Function.uncurry fun y h : ℝ ↦
      φ y * (invSqrtBall1D (y + h) + invSqrtBall1D (y - h) - 2 * invSqrtBall1D y)) :=
    (hφ.continuous.measurable.comp measurable_fst).mul
      (((measurable_invSqrtBall1D.comp (measurable_fst.add measurable_snd)).add
        (measurable_invSqrtBall1D.comp (measurable_fst.sub measurable_snd))).sub
        ((measurable_invSqrtBall1D.comp measurable_fst).const_mul 2))
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ (‖p.2‖ ^ (2 : ℝ))⁻¹) :=
    ((measurable_norm.comp measurable_snd).pow_const 2).inv
  have hmul : AEStronglyMeasurable (Function.uncurry fun y h : ℝ ↦
      φ y * (invSqrtBall1D (y + h) + invSqrtBall1D (y - h) - 2 * invSqrtBall1D y) *
        (‖h‖ ^ (2 : ℝ))⁻¹) ((volume : Measure ℝ).prod volume) :=
    (hm1.mul hm2).aestronglyMeasurable
  have hm : AEStronglyMeasurable (Function.uncurry fun y h : ℝ ↦
      φ y * ((invSqrtBall1D (y + h) + invSqrtBall1D (y - h) - 2 * invSqrtBall1D y) /
        ‖h‖ ^ (2 : ℝ))) ((volume : Measure ℝ).prod volume) :=
    hmul.congr (.of_forall fun p ↦ by dsimp only [Function.uncurry]; rw [div_eq_mul_inv, mul_assoc])
  have hφ_int : Integrable (fun y : ℝ ↦ |φ y|) :=
    (hφ.continuous.integrable_of_hasCompactSupport hc).norm
  have hnear_int : Integrable (fun h : ℝ ↦ if |h| ≤ δ then 2 * K₂ else 0) := by
    have hsub : (fun h : ℝ ↦ if |h| ≤ δ then 2 * K₂ else 0) =
        (Icc (-δ) δ).indicator (fun _ ↦ 2 * K₂) := by
      ext h; simp only [Set.indicator_apply, Set.mem_Icc, abs_le]
    rw [hsub]; exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hD1 := hφ_int.mul_prod hnear_int
  have hD2 := (prod_integrable_abs_mul_invSqrt_shift hc hφ.continuous 1 (Or.inl rfl)).const_mul
    (δ⁻¹ ^ 2)
  have hD3 := (prod_integrable_abs_mul_invSqrt_shift hc hφ.continuous (-1) (Or.inr rfl)).const_mul
    (δ⁻¹ ^ 2)
  have hD4 := hφ_int.mul_prod ((integrable_inv_sq_outside hδ).const_mul (2 * K₀))
  refine (((hD1.add hD2).add hD3).add hD4).mono' hm (.of_forall fun p ↦ ?_)
  change ‖φ p.1 * ((invSqrtBall1D (p.1 + p.2) + invSqrtBall1D (p.1 - p.2) - 2 * invSqrtBall1D p.1) /
      ‖p.2‖ ^ (2 : ℝ))‖ ≤
    |φ p.1| * (if |p.2| ≤ δ then 2 * K₂ else 0) +
      δ⁻¹ ^ 2 * (|φ p.1| * |invSqrtBall1D (p.1 + 1 * p.2)|) +
      δ⁻¹ ^ 2 * (|φ p.1| * |invSqrtBall1D (p.1 + -1 * p.2)|) +
      |φ p.1| * (2 * K₀ * if δ < |p.2| then (p.2 ^ 2)⁻¹ else 0)
  by_cases hy : p.1 ∈ tsupport φ
  · have hyr : |p.1| ≤ r := hx₀_max hy
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
    by_cases hp0 : p.2 = 0
    · rw [hp0, sq, mul_zero, div_zero, mul_zero]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · exact mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
      · positivity
      · positivity
      · exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by split_ifs <;> positivity))
    · have hp_pos : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp0
      by_cases hpd : |p.2| ≤ δ
      · have hR_eq : R = r + δ := by dsimp only [R, δ]; ring
        have hq : |invSqrtBall1D (p.1 + p.2) + invSqrtBall1D (p.1 - p.2) - 2 * invSqrtBall1D p.1| /
            p.2 ^ 2 ≤ 2 * K₂ := (div_le_iff₀ hp_pos).mpr (hquad_u p.1 p.2
          ⟨by linarith [(abs_le.mp hyr).1, abs_nonneg p.2], by linarith [(abs_le.mp hyr).2]⟩
          ⟨by linarith [(abs_le.mp hyr).1], by linarith [(abs_le.mp hyr).2, abs_nonneg p.2]⟩)
        have h1 := mul_le_mul_of_nonneg_left hq (abs_nonneg (φ p.1))
        have hn1 : 0 ≤ δ⁻¹ ^ 2 * (|φ p.1| * |invSqrtBall1D (p.1 + 1 * p.2)|) := by positivity
        have hn2 : 0 ≤ δ⁻¹ ^ 2 * (|φ p.1| * |invSqrtBall1D (p.1 + -1 * p.2)|) := by positivity
        have hn3 : 0 ≤ |φ p.1| * (2 * K₀ * if δ < |p.2| then (p.2 ^ 2)⁻¹ else 0) := by
          simp [not_lt.mpr hpd]
        simp only [hpd, ↓reduceIte]; linarith
      · have hgt : δ < |p.2| := lt_of_not_ge hpd
        have hinv : (p.2 ^ 2)⁻¹ ≤ δ⁻¹ ^ 2 := by
          rw [inv_pow, ← sq_abs p.2]
          exact inv_anti₀ (sq_pos_of_pos hδ) (sq_le_sq' (by linarith) hgt.le)
        have hnum : |invSqrtBall1D (p.1 + p.2) + invSqrtBall1D (p.1 - p.2) -
            2 * invSqrtBall1D p.1| ≤
            |invSqrtBall1D (p.1 + p.2)| + |invSqrtBall1D (p.1 - p.2)| + 2 * K₀ := by
          have h1' := abs_sub (invSqrtBall1D (p.1 + p.2) + invSqrtBall1D (p.1 - p.2))
            (2 * invSqrtBall1D p.1)
          have h2' := abs_add_le (invSqrtBall1D (p.1 + p.2)) (invSqrtBall1D (p.1 - p.2))
          rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h1'
          linarith [hK₀ p.1 hy]
        have hn0 : 0 ≤ |φ p.1| * (if |p.2| ≤ δ then 2 * K₂ else 0) := by simp [hpd]
        simp only [hgt, ↓reduceIte, one_mul, neg_one_mul, ← sub_eq_add_neg, div_eq_mul_inv]
        have ha : |φ p.1| * |invSqrtBall1D (p.1 + p.2)| * (p.2 ^ 2)⁻¹ ≤
            δ⁻¹ ^ 2 * (|φ p.1| * |invSqrtBall1D (p.1 + p.2)|) := by
          rw [mul_comm (δ⁻¹ ^ 2)]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
        have hb : |φ p.1| * |invSqrtBall1D (p.1 - p.2)| * (p.2 ^ 2)⁻¹ ≤
            δ⁻¹ ^ 2 * (|φ p.1| * |invSqrtBall1D (p.1 - p.2)|) := by
          rw [mul_comm (δ⁻¹ ^ 2)]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
        have hc_le : |φ p.1| * (|invSqrtBall1D (p.1 + p.2) + invSqrtBall1D (p.1 - p.2) -
              2 * invSqrtBall1D p.1| * (p.2 ^ 2)⁻¹) ≤
            |φ p.1| * ((|invSqrtBall1D (p.1 + p.2)| + |invSqrtBall1D (p.1 - p.2)| + 2 * K₀) *
              (p.2 ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnum (by positivity)) (abs_nonneg _)
        linarith
  · have hφ0 : φ p.1 = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [hφ0]

/-- Distributional fractional Laplace equation `(-Δ)^{1/2} invSqrtBall1D = 0` in `𝒟'(-1, 1)`. -/
theorem isFracLaplacianZeroOn_invSqrtBall1D :
    TauCeti.RealFracSobolev.IsFracLaplacianZeroOn (1 / 2) invSqrtBall1D (Set.Ioo (-1) 1) := by
  rw [TauCeti.RealFracSobolev.isFracLaplacianZeroOn_iff]
  intro φ hφ hc hsupp
  rw [TauCeti.RealFracSobolev.fracLaplacianPairing_def]
  obtain ⟨M₀, _, _, _, hM₀, _⟩ := contDiff_compactSupport_secondDiff_bound hφ hc
  have h12_eq : ∀ s : ℝ, Integrable (fun x : ℝ ↦ invSqrtBall1D x * φ (x + s)) ∧
      Integrable (fun y : ℝ ↦ φ y * invSqrtBall1D (y - s)) ∧
      (∫ x : ℝ, invSqrtBall1D x * φ (x + s)) = ∫ y : ℝ, φ y * invSqrtBall1D (y - s) := fun s ↦ by
    have ha : Integrable (fun x : ℝ ↦ invSqrtBall1D x * φ (x + s)) :=
      (integrable_invSqrtBall1D.norm.const_mul M₀).mono'
        (integrable_invSqrtBall1D.aestronglyMeasurable.mul
          (hφ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M₀]
          exact mul_le_mul_of_nonneg_left (hM₀ (x + s)) (abs_nonneg _))
    have hb : Integrable (fun y : ℝ ↦ φ y * invSqrtBall1D (y - s)) :=
      ((integrable_invSqrtBall1D.comp_sub_right s).norm.const_mul M₀).mono'
        (hφ.continuous.aestronglyMeasurable.mul
          (measurable_invSqrtBall1D.comp (measurable_id.sub_const s)).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM₀ y) (abs_nonneg _))
    have heq : (∫ x : ℝ, invSqrtBall1D x * φ (x + s)) =
        ∫ y : ℝ, φ y * invSqrtBall1D (y - s) := by
      rw [← integral_sub_right_eq_self (fun x : ℝ ↦ invSqrtBall1D x * φ (x + s)) s]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp [sub_add_cancel, mul_comm])
    exact ⟨ha, hb, heq⟩
  have hinner_eq : ∀ h : ℝ,
      (∫ x : ℝ, invSqrtBall1D x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ (2 : ℝ))) =
        ∫ y : ℝ, φ y * ((invSqrtBall1D (y + h) + invSqrtBall1D (y - h) - 2 * invSqrtBall1D y) /
          ‖h‖ ^ (2 : ℝ)) := fun h ↦ by
    by_cases hh0 : h = 0
    · subst hh0; simp
    obtain ⟨hp1, hq1, heq1⟩ := h12_eq h
    obtain ⟨hp2, hq2, heq2⟩ := h12_eq (-h)
    have hp2' : Integrable (fun x : ℝ ↦ invSqrtBall1D x * φ (x - h)) := by
      simpa [sub_eq_add_neg] using hp2
    have hq2' : Integrable (fun y : ℝ ↦ φ y * invSqrtBall1D (y + h)) := by
      simpa [sub_neg_eq_add] using hq2
    have heq2' : (∫ x : ℝ, invSqrtBall1D x * φ (x - h)) =
        ∫ y : ℝ, φ y * invSqrtBall1D (y + h) := by simpa [sub_eq_add_neg] using heq2
    obtain ⟨hp0, hq0, heq0⟩ := h12_eq 0
    have hp3 : Integrable (fun x : ℝ ↦ invSqrtBall1D x * (2 * φ x)) :=
      (hp0.const_mul 2).congr (.of_forall fun x ↦ by dsimp only; simp; ring)
    have hq3 : Integrable (fun y : ℝ ↦ φ y * (2 * invSqrtBall1D y)) :=
      (hq0.const_mul 2).congr (.of_forall fun y ↦ by dsimp only; simp; ring)
    have heq3 : (∫ x : ℝ, invSqrtBall1D x * (2 * φ x)) =
        ∫ y : ℝ, φ y * (2 * invSqrtBall1D y) := by
      have hA : (∫ x : ℝ, invSqrtBall1D x * (2 * φ x)) =
          2 * ∫ x : ℝ, invSqrtBall1D x * φ (x + 0) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; simp; ring)
      have hB : (∫ y : ℝ, φ y * (2 * invSqrtBall1D y)) =
          2 * ∫ y : ℝ, φ y * invSqrtBall1D (y - 0) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp; ring)
      rw [hA, hB, heq0]
    have hlhs : (∫ x : ℝ, invSqrtBall1D x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ‖h‖ ^ (2 : ℝ))) =
        (∫ x : ℝ, ((invSqrtBall1D x * φ (x + h) + invSqrtBall1D x * φ (x - h)) -
          invSqrtBall1D x * (2 * φ x))) / ‖h‖ ^ (2 : ℝ) := by
      rw [← integral_div]; exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    have hrhs : (∫ y : ℝ, φ y * ((invSqrtBall1D (y + h) + invSqrtBall1D (y - h) -
        2 * invSqrtBall1D y) / ‖h‖ ^ (2 : ℝ))) =
        (∫ y : ℝ, ((φ y * invSqrtBall1D (y + h) + φ y * invSqrtBall1D (y - h)) -
          φ y * (2 * invSqrtBall1D y))) / ‖h‖ ^ (2 : ℝ) := by
      rw [← integral_div]; exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
    have hp12 : Integrable
        (fun x : ℝ ↦ invSqrtBall1D x * φ (x + h) + invSqrtBall1D x * φ (x - h)) :=
      hp1.add hp2'
    have hq12 : Integrable
        (fun y : ℝ ↦ φ y * invSqrtBall1D (y + h) + φ y * invSqrtBall1D (y - h)) :=
      hq2'.add hq1
    rw [hlhs, hrhs, integral_sub hp12 hp3, integral_add hp1 hp2',
      integral_sub hq12 hq3, integral_add hq2' hq1, heq1, heq2', heq3]; ring
  have hzero_rhs : ∀ y : ℝ,
      φ y * (∫ h : ℝ, (invSqrtBall1D (y + h) + invSqrtBall1D (y - h) - 2 * invSqrtBall1D y) /
        ‖h‖ ^ (2 : ℝ)) = 0 := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · have h1d := fracLaplacian1D_invSqrtBall1D_eq_zero (abs_lt.mpr (mem_Ioo.mp (hsupp hy)))
      rw [fracLaplacian1D_eq_fracLaplacianPointwise (by norm_num) (by norm_num),
        TauCeti.RealFracSobolev.fracLaplacianPointwise_def, Module.finrank_self ℝ, Nat.cast_one,
        show (1 : ℝ) + 2 * (1 / 2 : ℝ) = 2 by norm_num] at h1d
      have hc_pos := MeasureTheory.fractionalKernelConst_pos 1 (by norm_num : (0 : ℝ) < 2 * (1 / 2))
        (by norm_num)
      rw [(mul_eq_zero.mp h1d).resolve_left (neg_ne_zero.mpr (div_ne_zero hc_pos.ne' two_ne_zero)),
        mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have heq_main : (∫ x : ℝ, invSqrtBall1D x *
      TauCeti.RealFracSobolev.fracLaplacianPointwise (1 / 2) φ x) =
      -(MeasureTheory.fractionalKernelConst 1 (2 * (1 / 2 : ℝ)) / 2) *
        ∫ x : ℝ, ∫ h : ℝ, invSqrtBall1D x * ((φ (x + h) + φ (x - h) - 2 * φ x) /
          ‖h‖ ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [TauCeti.RealFracSobolev.fracLaplacianPointwise_def, Module.finrank_self ℝ, Nat.cast_one,
      show (1 : ℝ) + 2 * (1 / 2 : ℝ) = 2 by norm_num, mul_left_comm (invSqrtBall1D x),
      ← integral_const_mul]
  rw [heq_main, integral_integral_swap (prod_integrable_invSqrt_secondDiff_test hφ hc),
    integral_congr_ae (.of_forall hinner_eq),
    ← integral_integral_swap (prod_integrable_test_secondDiff_invSqrt hφ hc hsupp)]
  have hrhs_pull : (∫ y : ℝ, ∫ h : ℝ, φ y * ((invSqrtBall1D (y + h) + invSqrtBall1D (y - h) -
      2 * invSqrtBall1D y) / ‖h‖ ^ (2 : ℝ))) = 0 :=
    integral_eq_zero_of_ae
      (.of_forall fun y ↦ by dsimp only; rw [integral_const_mul]; exact hzero_rhs y)
  rw [hrhs_pull, mul_zero]

/-- For `1 < |x|`, `halfLaplacian1D invSqrtBall1D x = π * |x| / (x ^ 2 - 1) ^ (3 / 2 : ℝ)`. -/
theorem halfLaplacian1D_invSqrtBall1D_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    halfLaplacian1D invSqrtBall1D x = Real.pi * |x| / (x ^ 2 - 1) ^ (3 / 2 : ℝ) := by
  have hpos_case : ∀ z : ℝ, 1 < z →
      halfLaplacian1D invSqrtBall1D z = Real.pi * z / (z ^ 2 - 1) ^ (3 / 2 : ℝ) := by
    intro z hz
    have hz_pos : 0 < z ^ 2 - 1 := by nlinarith
    have hsq_z : 0 < Real.sqrt (z ^ 2 - 1) := Real.sqrt_pos.mpr hz_pos
    have hIoc : halfLaplacian1D invSqrtBall1D z =
        ∫ t in Ioc (z - 1) (z + 1), secondDiffKernel1D invSqrtBall1D z t := by
      rw [halfLaplacian1D_def, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext t
      by_cases ht1 : t ∈ Ioc (z - 1) (z + 1)
      · simp [ht1, (by linarith [ht1.1] : 0 < t)]
      · by_cases ht0 : 0 < t
        · have hzp : 1 ≤ |z + t| := le_trans (by linarith) (le_abs_self (z + t))
          have hzn : 1 ≤ |z - t| := by
            simp only [mem_Ioc, not_and, not_le] at ht1
            exact (le_or_gt t (z - 1)).elim
              (fun hle ↦ le_trans (by linarith) (le_abs_self (z - t)))
              (fun hlt ↦ le_trans (by linarith [ht1 hlt]) (neg_le_abs (z - t)))
          have hzz : 1 ≤ |z| := le_trans hz.le (le_abs_self z)
          simp [ht1, ht0, secondDiffKernel1D_def, invSqrtBall1D_of_one_le_abs hzz,
            invSqrtBall1D_of_one_le_abs hzp, invSqrtBall1D_of_one_le_abs hzn]
        · simp [ht1, ht0]
    have heq_y : ∫ t in Ioc (z - 1) (z + 1), secondDiffKernel1D invSqrtBall1D z t =
        ∫ y in (-1 : ℝ)..1, 1 / ((z - y) ^ 2 * Real.sqrt (1 - y ^ 2)) := by
      rw [← intervalIntegral.integral_of_le (by linarith : z - 1 ≤ z + 1)]
      have hcongr : ∫ t in (z - 1)..(z + 1), secondDiffKernel1D invSqrtBall1D z t =
          ∫ t in (z - 1)..(z + 1), 1 / ((z - (z - t)) ^ 2 * Real.sqrt (1 - (z - t) ^ 2)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith : z - 1 ≤ z + 1)] at ht
        have hzp : 1 ≤ |z + t| := le_trans (by linarith [ht.1]) (le_abs_self (z + t))
        rw [secondDiffKernel1D_def, invSqrtBall1D_of_one_le_abs (le_trans hz.le (le_abs_self z)),
          invSqrtBall1D_of_one_le_abs hzp, invSqrtBall1D_eq_one_div_sqrt (z - t),
          show z - (z - t) = t by ring, zero_add, mul_zero, sub_zero, div_div,
          mul_comm (Real.sqrt _)]
      rw [hcongr, intervalIntegral.integral_comp_sub_left
        (fun y ↦ 1 / ((z - y) ^ 2 * Real.sqrt (1 - y ^ 2))) z,
        show z - (z + 1) = -1 by ring, show z - (z - 1) = 1 by ring]
    have hint_y : IntervalIntegrable (fun y : ℝ ↦ 1 / ((z - y) ^ 2 * Real.sqrt (1 - y ^ 2)))
        volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hm : Measurable (fun y : ℝ ↦ 1 / ((z - y) ^ 2 * Real.sqrt (1 - y ^ 2))) :=
        measurable_const.div (((measurable_const.sub measurable_id).pow_const 2).mul
          ((measurable_const.sub (measurable_id.pow_const 2)).sqrt))
      refine (TauCeti.integrable_one_div_sqrt_one_sub_sq.const_mul
        ((z - 1) ^ 2)⁻¹).integrableOn.mono' hm.aestronglyMeasurable.restrict
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun y hy ↦ ?_))
      have hsq : (z - 1) ^ 2 ≤ (z - y) ^ 2 := sq_le_sq' (by linarith [hy.2]) (by linarith [hy.2])
      have hinv : ((z - y) ^ 2)⁻¹ ≤ ((z - 1) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos (by linarith)) hsq
      rw [Real.norm_eq_abs, abs_div, abs_one, abs_mul, abs_sq,
        abs_of_nonneg (Real.sqrt_nonneg _),
        show 1 / ((z - y) ^ 2 * Real.sqrt (1 - y ^ 2)) =
          ((z - y) ^ 2)⁻¹ * (1 / Real.sqrt (1 - y ^ 2)) by rw [div_eq_mul_inv, mul_inv]; ring]
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    let F : ℝ → ℝ := fun y ↦
      (z / (z ^ 2 - 1) ^ (3 / 2 : ℝ)) * Real.arcsin ((z * y - 1) / (z - y)) -
        (z ^ 2 - 1)⁻¹ * (Real.sqrt (1 - y ^ 2) / (z - y))
    have hcont : ContinuousOn F (Icc (-1) 1) :=
      (continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by linarith [hy.2]))).sub
        (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by
          linarith [hy.2]))
    have hderiv : ∀ y ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt F (1 / ((z - y) ^ 2 * Real.sqrt (1 - y ^ 2))) y := fun y hy ↦ by
      have hy_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hsy : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hy_pos
      have hzy : z - y ≠ 0 := by linarith [hy.2]
      have hq_deriv : HasDerivAt (fun u : ℝ ↦ (z * u - 1) / (z - u))
          ((z ^ 2 - 1) / (z - y) ^ 2) y := by
        refine ((((hasDerivAt_id y).const_mul z).sub_const 1).div
          ((hasDerivAt_id y).const_sub z) hzy).congr_deriv ?_
        field_simp [hzy]; simp only [id_eq]; ring
      have hne1 : (z * y - 1) / (z - y) ≠ 1 := by
        intro heq; rw [div_eq_one_iff_eq hzy] at heq; nlinarith [hy.2]
      have hne_neg1 : (z * y - 1) / (z - y) ≠ -1 := by
        intro heq; rw [div_eq_iff hzy] at heq; nlinarith [hy.1]
      have harc : HasDerivAt (fun u : ℝ ↦ Real.arcsin ((z * u - 1) / (z - u)))
          ((1 / Real.sqrt (1 - ((z * y - 1) / (z - y)) ^ 2)) * ((z ^ 2 - 1) / (z - y) ^ 2)) y :=
        HasDerivAt.comp (h₂ := Real.arcsin) y (Real.hasDerivAt_arcsin hne_neg1 hne1) hq_deriv
      have hsq_arc : Real.sqrt (1 - ((z * y - 1) / (z - y)) ^ 2) =
          Real.sqrt (z ^ 2 - 1) * Real.sqrt (1 - y ^ 2) / (z - y) := by
        have hid : 1 - ((z * y - 1) / (z - y)) ^ 2 =
            (z ^ 2 - 1) * (1 - y ^ 2) / (z - y) ^ 2 := by field_simp [hzy]; ring
        rw [hid, Real.sqrt_div (by positivity), Real.sqrt_mul hz_pos.le,
          Real.sqrt_sq (by linarith [hy.2] : 0 ≤ z - y)]
      have h32 : (z ^ 2 - 1) ^ (3 / 2 : ℝ) = (z ^ 2 - 1) * Real.sqrt (z ^ 2 - 1) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hz_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      convert (harc.const_mul (z / (z ^ 2 - 1) ^ (3 / 2 : ℝ))).sub
        ((hasDerivAt_quot_sqrt (abs_lt.mpr hy)
          (ne_of_lt (by linarith [hy.2] : y < z))).const_mul (z ^ 2 - 1)⁻¹) using 1
      rw [hsq_arc, h32]
      have hsq_z' : Real.sqrt (z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt hz_pos.le
      field_simp [hz_pos.ne', hsq_z.ne', hsy.ne', hzy]; rw [hsq_z']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      hcont hderiv hint_y
    have hF1 : F 1 = (z / (z ^ 2 - 1) ^ (3 / 2 : ℝ)) * (Real.pi / 2) := by
      have h1 : (z * 1 - 1) / (z - 1) = 1 := by field_simp [show z - 1 ≠ 0 by linarith]
      dsimp only [F]
      rw [h1, Real.arcsin_one, one_pow, sub_self, Real.sqrt_zero, zero_div, mul_zero, sub_zero]
    have hFm1 : F (-1) = (z / (z ^ 2 - 1) ^ (3 / 2 : ℝ)) * (-(Real.pi / 2)) := by
      have h1 : (z * (-1) - 1) / (z - (-1)) = -1 := by
        rw [div_eq_iff (by linarith : z - (-1) ≠ 0)]; ring
      dsimp only [F]
      rw [h1, Real.arcsin_neg, Real.arcsin_one, neg_sq, one_pow, sub_self, Real.sqrt_zero,
        zero_div, mul_zero, sub_zero]
    rw [hIoc, heq_y, hftc, hF1, hFm1]; ring
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢; exact hpos_case x hx
  · have href := halfLaplacian1D_reflect invSqrtBall1D (-x)
    rw [neg_neg, show (fun y : ℝ ↦ invSqrtBall1D (-y)) = invSqrtBall1D from
      funext invSqrtBall1D_neg] at href
    rw [abs_of_nonpos hx0] at hx ⊢; rw [← href, hpos_case (-x) hx, neg_sq]

/-- Erratum refutation of `\eqref{dirchlet_prob2}`: for `1 < |x|`,
`fracLaplacian1D (1 / 2) invSqrtBall1D x = -|x| / (x ^ 2 - 1) ^ (3 / 2 : ℝ)`. -/
theorem fracLaplacian1D_invSqrtBall1D_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    fracLaplacian1D (1 / 2) invSqrtBall1D x = -|x| / (x ^ 2 - 1) ^ (3 / 2 : ℝ) := by
  have hk := integrable_secondDiffKernel1D_invSqrtBall1D_of_one_lt_abs hx
  have hbridge := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hk
  rw [halfLaplacian1D_invSqrtBall1D_of_one_lt_abs hx] at hbridge
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hbridge ⊢; linarith

/-- Strict negativity of `fracLaplacian1D (1 / 2) invSqrtBall1D x` for `1 < |x|`. -/
theorem fracLaplacian1D_invSqrtBall1D_neg_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    fracLaplacian1D (1 / 2) invSqrtBall1D x < 0 := by
  rw [fracLaplacian1D_invSqrtBall1D_of_one_lt_abs hx]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (lt_trans zero_lt_one hx))
    (Real.rpow_pos_of_pos (by nlinarith [sq_abs x]) _)

/-- Distributional refutation of `\eqref{dirchlet_prob2}` on all of `ℝ`:
`invSqrtBall1D` does NOT solve `(-Δ)^{1/2} u = 0` in `𝒟'(ℝ)`. -/
theorem not_isFracLaplacianZeroOn_invSqrtBall1D_univ :
    ¬ TauCeti.RealFracSobolev.IsFracLaplacianZeroOn (1 / 2) invSqrtBall1D Set.univ := by
  intro hzero
  rw [TauCeti.RealFracSobolev.isFracLaplacianZeroOn_iff] at hzero
  have hzero_Ioi : TauCeti.RealFracSobolev.IsFracLaplacianZeroOn (1 / 2) invSqrtBall1D (Ioi 1) := by
    rw [TauCeti.RealFracSobolev.isFracLaplacianZeroOn_iff]
    exact fun φ hφ hc _ ↦ hzero φ hφ hc (subset_univ _)
  have hV_zero : ∀ᵐ x : ℝ ∂volume, x ∈ Ioi (1 : ℝ) → invSqrtBall1D x = 0 :=
    .of_forall fun x hx ↦ invSqrtBall1D_of_one_le_abs (le_trans (mem_Ioi.mp hx).le (le_abs_self x))
  have h2 := ((TauCeti.RealFracSobolev.isFracLaplacianZeroOn_iff_exterior_eq_zero
    (E := ℝ) (by norm_num) (by norm_num) isOpen_Ioi (memWeightedLs_invSqrtBall1D) hV_zero).mp
    hzero_Ioi) 2 (by norm_num : (2 : ℝ) ∈ Ioi 1)
  rw [Module.finrank_self ℝ, Nat.cast_one, show (1 : ℝ) + 2 * (1 / 2 : ℝ) = 2 by norm_num] at h2
  have hint_ext := TauCeti.RealFracSobolev.integrableOn_exterior_fracKernel
    (E := ℝ) (s := (1 / 2 : ℝ)) (by norm_num) isOpen_Ioi (memWeightedLs_invSqrtBall1D)
    (x := (2 : ℝ)) (by norm_num : (2 : ℝ) ∈ Ioi 1)
  rw [Module.finrank_self ℝ, Nat.cast_one,
    show (1 : ℝ) + 2 * (1 / 2 : ℝ) = 2 by norm_num] at hint_ext
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ (Ioi (1 : ℝ))ᶜ := fun z hz ↦ by
    simp only [mem_compl_iff, mem_Ioi, not_lt]; linarith [hz.2]
  have hnonneg : ∀ z ∈ (Ioi (1 : ℝ))ᶜ, 0 ≤ invSqrtBall1D z / ‖(2 : ℝ) - z‖ ^ (2 : ℝ) := fun z _ ↦
    div_nonneg (invSqrtBall1D_nonneg z) (Real.rpow_nonneg (norm_nonneg _) _)
  have hpos_on : ∀ z ∈ Icc (0 : ℝ) (1 / 2),
      (1 / 4 : ℝ) ≤ invSqrtBall1D z / ‖(2 : ℝ) - z‖ ^ (2 : ℝ) := fun z hz ↦ by
    have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [invSqrtBall1D_of_abs_lt hz_abs, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hinv_ge : 1 ≤ (Real.sqrt (1 - z ^ 2))⁻¹ :=
      (one_le_inv₀ (Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2]))).mpr
        (Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg z]⟩)
    calc (1 / 4 : ℝ) ≤ ((2 - z) ^ 2)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by nlinarith [hz.1, hz.2]) (by nlinarith [hz.1, hz.2])
      _ ≤ (Real.sqrt (1 - z ^ 2))⁻¹ / (2 - z) ^ 2 := by
          rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) hinv_ge
  have hmono1 : (1 / 8 : ℝ) ≤ ∫ z in Icc (0 : ℝ) (1 / 2),
      invSqrtBall1D z / ‖(2 : ℝ) - z‖ ^ (2 : ℝ) := by
    have hconst := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint_ext.mono_set hsub) measurableSet_Icc hpos_on
    simpa [MeasureTheory.integral_const, Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      using le_trans (by norm_num) hconst
  have hmono2 : ∫ z in Icc (0 : ℝ) (1 / 2), invSqrtBall1D z / ‖(2 : ℝ) - z‖ ^ (2 : ℝ) ≤
      ∫ z in (Ioi (1 : ℝ))ᶜ, invSqrtBall1D z / ‖(2 : ℝ) - z‖ ^ (2 : ℝ) :=
    setIntegral_mono_set hint_ext
      ((ae_restrict_iff' measurableSet_Ioi.compl).mpr (.of_forall hnonneg))
      (.of_forall fun z hz ↦ hsub hz)
  linarith

/-- Holomorphic upper-half-plane extension `(1 - z ^ 2) ^ (-1 / 2)` for Surprise 4
(`\eqref{soln_1_proof}`). -/
def invSqrtComplexExtension (z : ℂ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * (Complex.log (1 - z) + Complex.log (1 + z)))

/-- Definitional formula for `invSqrtComplexExtension`. -/
theorem invSqrtComplexExtension_def (z : ℂ) :
    invSqrtComplexExtension z =
      Complex.exp (-(1 / 2 : ℂ) * (Complex.log (1 - z) + Complex.log (1 + z))) :=
  rfl

/-- Complex analyticity of `invSqrtComplexExtension` on `{z : ℂ | 0 < z.im}`. -/
theorem analyticAt_invSqrtComplexExtension {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ invSqrtComplexExtension z :=
  AnalyticAt.cexp (analyticAt_const.mul
    ((AnalyticAt.clog (analyticAt_const.sub analyticAt_id) (Or.inr (by simp [hz.ne']))).add
     (AnalyticAt.clog (analyticAt_const.add analyticAt_id) (Or.inr (by simp [hz.ne'])))))

/-- Complex analyticity of `invSqrtComplexExtension` at real points `|x| < 1`. -/
theorem analyticAt_invSqrtComplexExtension_ofReal {x : ℝ} (hx : |x| < 1) :
    AnalyticAt ℂ invSqrtComplexExtension (x : ℂ) :=
  AnalyticAt.cexp (analyticAt_const.mul
    ((AnalyticAt.clog (analyticAt_const.sub analyticAt_id)
      (Or.inl (by simp [(abs_lt.mp hx).2]))).add
     (AnalyticAt.clog (analyticAt_const.add analyticAt_id)
      (Or.inl (by simp; linarith [(abs_lt.mp hx).1])))))

/-- Harmonicity of `z ↦ (invSqrtComplexExtension z).re` on `{z : ℂ | 0 < z.im}`. -/
theorem harmonicOnNhd_invSqrtComplexExtension_re :
    InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ (invSqrtComplexExtension w).re)
      {w : ℂ | 0 < w.im} :=
  fun _ hz ↦ (analyticAt_invSqrtComplexExtension hz).harmonicAt_re

private lemma tendsto_invSqrtComplexExtension_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun y : ℝ ↦ invSqrtComplexExtension ((x : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (invSqrtBall1D x : ℂ)) := by
  have hxpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hval : Complex.exp (-(1 / 2 : ℂ) * ((Real.log (1 - x ^ 2) : ℝ) : ℂ)) =
      (invSqrtBall1D x : ℂ) := by
    rw [invSqrtBall1D_of_abs_lt hx,
      show -(1 / 2 : ℂ) * ((Real.log (1 - x ^ 2) : ℝ) : ℂ) =
        ((Real.log (1 - x ^ 2) * (-(1 / 2 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hxpos,
      Real.rpow_neg hxpos.le, ← Real.sqrt_eq_rpow]
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp
    ((log_one_sub_add_one_add_tendsto_of_abs_lt hx).const_mul (-(1 / 2 : ℂ)))
  simpa only [invSqrtComplexExtension_def, Function.comp_def, hval] using hexp

private lemma tendsto_invSqrtComplexExtension_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    Tendsto (fun y : ℝ ↦ invSqrtComplexExtension ((x : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (if 1 < x then ((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I
        else -(((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I))) := by
  have hxpos : 0 < x ^ 2 - 1 := by nlinarith [sq_abs x]
  rcases lt_abs.mp hx with hx1 | hx1
  · have hpi : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
      simpa [mul_comm] using Complex.exp_pi_div_two_mul_I
    have hval : Complex.exp (-(1 / 2 : ℂ) * ((Real.log (x ^ 2 - 1) : ℂ) - Real.pi * Complex.I)) =
        if 1 < x then ((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I
        else -(((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I) := by
      simp only [hx1, ↓reduceIte]
      rw [show -(1 / 2 : ℂ) * ((Real.log (x ^ 2 - 1) : ℂ) - Real.pi * Complex.I) =
          ((Real.log (x ^ 2 - 1) * (-(1 / 2 : ℝ)) : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hxpos,
        Real.rpow_neg hxpos.le, ← Real.sqrt_eq_rpow, hpi]
    have hexp := Complex.continuous_exp.continuousAt.tendsto.comp
      ((log_one_sub_add_one_add_tendsto_of_one_lt hx1).const_mul (-(1 / 2 : ℂ)))
    simpa only [invSqrtComplexExtension_def, Function.comp_def, hval] using hexp
  · have hnot : ¬ 1 < x := by linarith
    have hxm1 : x < -1 := by linarith
    have hpi : Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I) = -Complex.I := by
      rw [← neg_div]; exact Complex.exp_neg_pi_div_two_mul_I
    have hval : Complex.exp (-(1 / 2 : ℂ) * ((Real.log (x ^ 2 - 1) : ℂ) + Real.pi * Complex.I)) =
        if 1 < x then ((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I
        else -(((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I) := by
      simp only [hnot, ↓reduceIte]
      rw [show -(1 / 2 : ℂ) * ((Real.log (x ^ 2 - 1) : ℂ) + Real.pi * Complex.I) =
          ((Real.log (x ^ 2 - 1) * (-(1 / 2 : ℝ)) : ℝ) : ℂ) + (-(Real.pi / 2 : ℂ)) * Complex.I by
          push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hxpos,
        Real.rpow_neg hxpos.le, ← Real.sqrt_eq_rpow, hpi, mul_neg]
    have hexp := Complex.continuous_exp.continuousAt.tendsto.comp
      ((log_one_sub_add_one_add_tendsto_of_lt_neg_one hxm1).const_mul (-(1 / 2 : ℂ)))
    simpa only [invSqrtComplexExtension_def, Function.comp_def, hval] using hexp

/-- Boundary trace of `(invSqrtComplexExtension (x + y * I)).re` as `y → 0⁺` for `|x| ≠ 1`. -/
theorem tendsto_invSqrtComplexExtension_re_boundary {x : ℝ} (hx : |x| ≠ 1) :
    Tendsto (fun y : ℝ ↦ (invSqrtComplexExtension ((x : ℂ) + y * Complex.I)).re) (𝓝[>] 0)
      (𝓝 (invSqrtBall1D x)) := by
  rcases hx.lt_or_gt with hlt | hgt
  · simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_invSqrtComplexExtension_of_abs_lt hlt)
  · have hval : (if 1 < x then ((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I
        else -(((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I)).re = invSqrtBall1D x := by
      rw [invSqrtBall1D_of_one_le_abs hgt.le]; split_ifs <;> simp
    have hre := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_invSqrtComplexExtension_of_one_lt_abs hgt)
    simpa only [Function.comp_def, hval] using hre

private lemma deriv_invSqrtComplexExtension_re_im_pos {x y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ ↦ (invSqrtComplexExtension ((x : ℂ) + t * Complex.I)).re) y =
      (invSqrtComplexExtension ((x : ℂ) + y * Complex.I) *
        (((x : ℂ) + y * Complex.I) / (1 - ((x : ℂ) + y * Complex.I) ^ 2)) * Complex.I).re := by
  set z : ℂ := (x : ℂ) + y * Complex.I
  have hz : 0 < z.im := by simp [z, hy]
  have h1z : 1 - z ∈ Complex.slitPlane := Or.inr (by simp [hz.ne'])
  have h2z : 1 + z ∈ Complex.slitPlane := Or.inr (by simp [hz.ne'])
  have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-1 / (1 - z)) z :=
    HasDerivAt.clog (by simpa using (hasDerivAt_id z).const_sub (1 : ℂ)) h1z
  have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) (1 / (1 + z)) z :=
    HasDerivAt.clog (by simpa using (hasDerivAt_id z).const_add (1 : ℂ)) h2z
  have hbase : HasDerivAt invSqrtComplexExtension
      (invSqrtComplexExtension z * (z / (1 - z ^ 2))) z := by
    refine (((hd1.add hd2).const_mul (-(1 / 2 : ℂ))).cexp).congr_deriv ?_
    rw [show Complex.exp (-(1 / 2 : ℂ) * ((fun w : ℂ ↦ Complex.log (1 - w)) +
        fun w : ℂ ↦ Complex.log (1 + w)) z) = invSqrtComplexExtension z from rfl,
      show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
    field_simp [Complex.slitPlane_ne_zero h1z, Complex.slitPlane_ne_zero h2z]; ring
  have hline : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    simpa using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
  have hcomp : HasDerivAt (fun t : ℝ ↦ invSqrtComplexExtension ((x : ℂ) + t * Complex.I))
      (Complex.I • (invSqrtComplexExtension z * (z / (1 - z ^ 2)))) y :=
    HasDerivAt.scomp (g₁ := invSqrtComplexExtension) y hbase hline
  have hre : HasDerivAt (fun t : ℝ ↦ (invSqrtComplexExtension ((x : ℂ) + t * Complex.I)).re)
      (Complex.reCLM (Complex.I • (invSqrtComplexExtension z * (z / (1 - z ^ 2))))) y :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp
  rw [show deriv (fun t : ℝ ↦ (invSqrtComplexExtension ((x : ℂ) + t * Complex.I)).re) y =
      Complex.reCLM (Complex.I • (invSqrtComplexExtension z * (z / (1 - z ^ 2)))) from hre.deriv]
  simp only [Complex.reCLM_apply, smul_eq_mul]; congr 1; simp only [z]; ring

/-- Boundary normal derivative `-∂_y w₄(x, 0⁺) = 0` for `|x| < 1` (`\eqref{soln_1_proof}`). -/
theorem tendsto_neg_deriv_invSqrtComplexExtension_re_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun y : ℝ ↦
        -(deriv (fun t : ℝ ↦ (invSqrtComplexExtension ((x : ℂ) + t * Complex.I)).re) y))
      (𝓝[>] 0) (𝓝 0) := by
  have hrat := tendsto_complex_div_one_sub_sq (by nlinarith [abs_lt.mp hx] : 1 - x ^ 2 ≠ 0)
  have hre := (Complex.continuous_re.continuousAt.tendsto.comp
    (((tendsto_invSqrtComplexExtension_of_abs_lt hx).mul hrat).mul
      (tendsto_const_nhds (x := Complex.I)))).neg
  have hval : -((invSqrtBall1D x : ℂ) * ((x : ℂ) / (1 - (x : ℂ) ^ 2)) * Complex.I).re = 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero, neg_zero]
  have hre' : Tendsto (fun y : ℝ ↦ -(invSqrtComplexExtension ((x : ℂ) + y * Complex.I) *
      (((x : ℂ) + y * Complex.I) / (1 - ((x : ℂ) + y * Complex.I) ^ 2)) * Complex.I).re)
      (𝓝[>] 0) (𝓝 0) := by simpa only [Function.comp_def, hval] using hre
  refine hre'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy; rw [deriv_invSqrtComplexExtension_re_im_pos hy]

/-- Boundary normal derivative `-∂_y w₄(x, 0⁺) = -|x| / (x ^ 2 - 1) ^ (3 / 2 : ℝ)` for
`1 < |x|`. -/
theorem tendsto_neg_deriv_invSqrtComplexExtension_re_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    Tendsto (fun y : ℝ ↦
        -(deriv (fun t : ℝ ↦ (invSqrtComplexExtension ((x : ℂ) + t * Complex.I)).re) y))
      (𝓝[>] 0) (𝓝 (-|x| / (x ^ 2 - 1) ^ (3 / 2 : ℝ))) := by
  have hxpos : 0 < x ^ 2 - 1 := by nlinarith [sq_abs x]
  have h1x_ne : 1 - x ^ 2 ≠ 0 := by linarith
  have hrat := tendsto_complex_div_one_sub_sq h1x_ne
  have hre := (Complex.continuous_re.continuousAt.tendsto.comp
    (((tendsto_invSqrtComplexExtension_of_one_lt_abs hx).mul hrat).mul
      (tendsto_const_nhds (x := Complex.I)))).neg
  have h32 : (x ^ 2 - 1) ^ (3 / 2 : ℝ) = Real.sqrt (x ^ 2 - 1) * (x ^ 2 - 1) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hxpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hval : -((if 1 < x then ((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I
        else -(((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I)) *
      ((x : ℂ) / (1 - (x : ℂ) ^ 2)) * Complex.I).re = -|x| / (x ^ 2 - 1) ^ (3 / 2 : ℝ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_div, h32]
    rcases lt_abs.mp hx with hx1 | hx1
    · have hid : ((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I *
          (((x / (1 - x ^ 2) : ℝ) : ℂ)) * Complex.I =
          -(((Real.sqrt (x ^ 2 - 1))⁻¹ * (x / (1 - x ^ 2)) : ℝ) : ℂ) := by
        push_cast; rw [mul_right_comm _ Complex.I, mul_assoc _ Complex.I, Complex.I_mul_I]; ring
      simp only [hx1, ↓reduceIte]
      rw [hid, Complex.neg_re, Complex.ofReal_re, neg_neg, abs_of_pos (by linarith : 0 < x)]
      field_simp [(Real.sqrt_pos.mpr hxpos).ne', h1x_ne]; ring
    · have hnot : ¬ 1 < x := by linarith
      have hid : -(((Real.sqrt (x ^ 2 - 1))⁻¹ : ℝ) * Complex.I) *
          (((x / (1 - x ^ 2) : ℝ) : ℂ)) * Complex.I =
          (((Real.sqrt (x ^ 2 - 1))⁻¹ * (x / (1 - x ^ 2)) : ℝ) : ℂ) := by
        push_cast; rw [neg_mul, neg_mul, mul_right_comm _ Complex.I,
          mul_assoc _ Complex.I, Complex.I_mul_I]; ring
      simp only [hnot, ↓reduceIte]
      rw [hid, Complex.ofReal_re, abs_of_neg (by linarith : x < 0)]
      field_simp [(Real.sqrt_pos.mpr hxpos).ne', h1x_ne]; ring
  have hre' : Tendsto (fun y : ℝ ↦ -(invSqrtComplexExtension ((x : ℂ) + y * Complex.I) *
      (((x : ℂ) + y * Complex.I) / (1 - ((x : ℂ) + y * Complex.I) ^ 2)) * Complex.I).re)
      (𝓝[>] 0) (𝓝 (-|x| / (x ^ 2 - 1) ^ (3 / 2 : ℝ))) := by
    simpa only [Function.comp_def, hval] using hre
  refine hre'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy; rw [deriv_invSqrtComplexExtension_re_im_pos hy]

/-- Failure of Harnack's inequality for `invSqrtBall1D` on `(-1, 1)` (line 215):
`invSqrtBall1D 0 = 1 > 0` while `invSqrtBall1D` is unbounded on `(-1, 1)`. -/
theorem harnack_failure_invSqrtBall1D :
    ∀ C : ℝ, ∃ x ∈ Set.Ioo (-1 : ℝ) 1, C * invSqrtBall1D 0 < invSqrtBall1D x := by
  intro C
  set M : ℝ := max C 1
  have hM : 1 ≤ M := le_max_right C 1
  set ε : ℝ := (2 * M ^ 2 + 2)⁻¹
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 2 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨1 - ε, ⟨by linarith, by linarith⟩, ?_⟩
  have hx_abs : |1 - ε| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [invSqrtBall1D_zero, mul_one, invSqrtBall1D_of_abs_lt hx_abs]
  have h1sq : 1 - (1 - ε) ^ 2 < M⁻¹ ^ 2 := by
    have h1 : 1 - (1 - ε) ^ 2 = ε * (2 - ε) := by ring
    have h2 : ε * (2 - ε) < 2 * ε := by nlinarith
    have h3 : 2 * ε < M⁻¹ ^ 2 := by
      have h2ε : 2 * ε = (M ^ 2 + 1)⁻¹ := by
        dsimp only [ε]
        rw [show 2 * M ^ 2 + 2 = 2 * (M ^ 2 + 1) by ring, mul_inv]
        ring
      rw [inv_pow, h2ε]
      exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)
    linarith
  have hsqrt_lt : Real.sqrt (1 - (1 - ε) ^ 2) < M⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ M⁻¹)]
    exact Real.sqrt_lt_sqrt (by nlinarith [abs_lt.mp hx_abs]) h1sq
  have hM_lt : M < (Real.sqrt (1 - (1 - ε) ^ 2))⁻¹ := by
    have hpos : 0 < Real.sqrt (1 - (1 - ε) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hx_abs])
    rwa [lt_inv_comm₀ (by positivity) hpos]
  exact lt_of_le_of_lt (le_max_left C 1) hM_lt

end Surprise4

end Papers.arxiv_2205_04084
