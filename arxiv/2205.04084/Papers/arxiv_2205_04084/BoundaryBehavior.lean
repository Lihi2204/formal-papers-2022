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

/-!
# Boundary Behavior and Torsion Half-Plane Extension for the Half-Laplacian

Formalization of Section 3, Surprise 5 (`\eqref{prob4}`–`\eqref{soln_2_proof}`, lines 216–232) of
Debajyoti Choudhuri, *A quick sneak-peek at the $s$-fractional Laplacian operator*
(`arXiv:2205.04084`).

## Main declarations

* `Papers.arxiv_2205_04084.sqrtBall1D`, `Papers.arxiv_2205_04084.sqrtBall1D_def`,
  `Papers.arxiv_2205_04084.sqrtBall1D_of_abs_lt`,
  `Papers.arxiv_2205_04084.sqrtBall1D_of_one_le_abs`,
  `Papers.arxiv_2205_04084.sqrtBall1D_nonneg`, `Papers.arxiv_2205_04084.sqrtBall1D_eq_sqrt`,
  `Papers.arxiv_2205_04084.sqrtBall1D_le_one`, `Papers.arxiv_2205_04084.continuous_sqrtBall1D`,
  `Papers.arxiv_2205_04084.integrable_sqrtBall1D`,
  `Papers.arxiv_2205_04084.memWeightedLs_sqrtBall1D`: the
  Surprise 5 semicircle profile `√(1 - x ^ 2)` on `(-1, 1)` extended by `0`, and its continuity,
  compact support, and weighted tail regularity.
* `Papers.arxiv_2205_04084.integrable_secondDiffKernel1D_sqrtBall1D`,
  `Papers.arxiv_2205_04084.halfLaplacian1D_sqrtBall1D_eq`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_sqrtBall1D_eq_one`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_sqrtBall1D_eq_one`: exact evaluation `(-Δ)^{1/2} u = 1`
  on
  `(-1, 1)` both in second-difference form and in principal-value form.
* `Papers.arxiv_2205_04084.sqrtComplexExtension`,
  `Papers.arxiv_2205_04084.analyticAt_sqrtComplexExtension`,
  `Papers.arxiv_2205_04084.harmonicOnNhd_sqrtComplexExtension_re`,
  `Papers.arxiv_2205_04084.tendsto_sqrtComplexExtension_re_atTop`,
  `Papers.arxiv_2205_04084.tendsto_sqrtComplexExtension_re_boundary`,
  `Papers.arxiv_2205_04084.tendsto_neg_deriv_sqrtComplexExtension_re_of_abs_lt`: corrected upper
  half-plane harmonic extension `Re[(1 - z ^ 2) ^ (1 / 2) + i z]` with infinity decay along the
  imaginary axis, global boundary trace `sqrtBall1D`, and unit normal derivative `-∂_y w₅ = 1`.
* `Papers.arxiv_2205_04084.sqrtComplexPaperExtension`,
  `Papers.arxiv_2205_04084.sqrtComplexPaperExtension_re_imag_axis`,
  `Papers.arxiv_2205_04084.tendsto_sqrtComplexPaperExtension_re_atTop`,
  `Papers.arxiv_2205_04084.tendsto_neg_deriv_sqrtComplexPaperExtension_re_of_abs_lt`:
  formalization
  and erratum disproof of the paper's `-i z` sign choice at line 228.
* `Papers.arxiv_2205_04084.tendsto_sqrtBall1D_div_sqrt_one_sub_nhdsLT_one`,
  `Papers.arxiv_2205_04084.tendsto_sqrtBall1D_div_one_sub_nhdsLT_one`,
  `Papers.arxiv_2205_04084.tendsto_sqrtBall1D_div_sqrt_one_add_nhdsGT_neg_one`,
  `Papers.arxiv_2205_04084.tendsto_sqrtBall1D_div_one_add_nhdsGT_neg_one`: exact `d^{1/2}`
  boundary
  growth and breakdown of linear boundary decay at `±1`.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Section 3, Surprise 5 (`\label{prob4}`–`\label{soln_2_proof}`, lines 216–232):
    `Papers.arxiv_2205_04084.sqrtBall1D`,
    `Papers.arxiv_2205_04084.fracLaplacian1D_sqrtBall1D_eq_one`,
    `Papers.arxiv_2205_04084.sqrtComplexExtension`,
    `Papers.arxiv_2205_04084.sqrtComplexPaperExtension`,
    `Papers.arxiv_2205_04084.tendsto_sqrtBall1D_div_one_sub_nhdsLT_one`,
    `Papers.arxiv_2205_04084.tendsto_sqrtBall1D_div_sqrt_one_sub_nhdsLT_one`.

## Formalization Notes

* Line 228 defines `w(z) = Re[(1 - z ^ 2) ^ (1 / 2) - i z]`; along `z = i y` (`y > 0`), its real
  part is `√(1 + y ^ 2) + y → +∞` as `y → +∞`, and its boundary normal derivative on `(-1, 1)` is
  `-∂_y w(x, 0⁺) = -1 ≠ 1`. Replacing `-i z` with `+i z` restores decay `√(1 + y ^ 2) - y → 0`
  and `-∂_y w(x, 0⁺) = 1`.
-/

@[expose] public section

noncomputable section


namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

section Surprise5

/-- Surprise 5 semicircle torsion profile `u(x) = √(1 - x ^ 2)` on `(-1, 1)` extended by `0`
outside `(-1, 1)` (`\eqref{soln_2}`). -/
def sqrtBall1D (x : ℝ) : ℝ :=
  if |x| < 1 then Real.sqrt (1 - x ^ 2) else 0

/-- Definitional formula for `sqrtBall1D`. -/
theorem sqrtBall1D_def (x : ℝ) :
    sqrtBall1D x = if |x| < 1 then Real.sqrt (1 - x ^ 2) else 0 :=
  rfl

@[simp]
theorem sqrtBall1D_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    sqrtBall1D x = Real.sqrt (1 - x ^ 2) := by
  simp [sqrtBall1D_def, hx]

@[simp]
theorem sqrtBall1D_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    sqrtBall1D x = 0 := by
  simp [sqrtBall1D_def, not_lt.mpr hx]

/-- Nonnegativity of `sqrtBall1D`. -/
theorem sqrtBall1D_nonneg (x : ℝ) : 0 ≤ sqrtBall1D x := by
  by_cases hx : |x| < 1 <;> simp [sqrtBall1D_def, hx, Real.sqrt_nonneg]

@[simp]
theorem sqrtBall1D_neg (x : ℝ) : sqrtBall1D (-x) = sqrtBall1D x := by
  simp [sqrtBall1D_def]

/-- Value `sqrtBall1D 0 = 1`. -/
theorem sqrtBall1D_zero : sqrtBall1D 0 = 1 := by simp

/-- Uniform representation `sqrtBall1D x = √(1 - x ^ 2)` on all of `ℝ` (using `√t = 0` for
`t ≤ 0`). -/
theorem sqrtBall1D_eq_sqrt (x : ℝ) : sqrtBall1D x = Real.sqrt (1 - x ^ 2) := by
  by_cases hx : |x| < 1
  · simp [hx]
  · have hx1 : 1 ≤ |x| := not_lt.mp hx
    have hle : 1 - x ^ 2 ≤ 0 := by nlinarith [sq_abs x]
    rw [sqrtBall1D_of_one_le_abs hx1, Real.sqrt_eq_zero_of_nonpos hle]

/-- Global continuity of `sqrtBall1D` on `ℝ`. -/
theorem continuous_sqrtBall1D : Continuous sqrtBall1D := by
  rw [show sqrtBall1D = fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) from funext sqrtBall1D_eq_sqrt]
  fun_prop

/-- Global upper bound `sqrtBall1D x ≤ 1`. -/
theorem sqrtBall1D_le_one (x : ℝ) : sqrtBall1D x ≤ 1 := by
  rw [sqrtBall1D_eq_sqrt]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg x]⟩

/-- Global integrability of `sqrtBall1D` on `ℝ`. -/
theorem integrable_sqrtBall1D : Integrable sqrtBall1D := by
  have hsupp : HasCompactSupport sqrtBall1D := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun x hx ↦ ?_
    by_contra hmem
    have h1 : 1 ≤ |x| := by
      simp only [mem_Icc, not_and, not_le] at hmem
      exact (lt_or_ge x (-1)).elim (fun h ↦ le_trans (by linarith) (neg_le_abs x))
        fun h ↦ le_trans (hmem h).le (le_abs_self x)
    exact hx (sqrtBall1D_of_one_le_abs h1)
  exact continuous_sqrtBall1D.integrable_of_hasCompactSupport hsupp

/-- Membership of `sqrtBall1D` in the fractional weighted tail space `L_s(ℝ)`. -/
theorem memWeightedLs_sqrtBall1D {s : ℝ} :
    TauCeti.RealFracSobolev.MemWeightedLs s sqrtBall1D := by
  rw [TauCeti.RealFracSobolev.memWeightedLs_iff]
  refine ⟨integrable_sqrtBall1D.aestronglyMeasurable, ?_⟩
  set α : ℝ := (Module.finrank ℝ ℝ : ℝ) + 2 * s
  have hm2 : Measurable (fun x : ℝ ↦ (1 + ‖x‖ ^ α)⁻¹) :=
    (measurable_const.add (measurable_norm.pow_const α)).inv
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ sqrtBall1D x / (1 + ‖x‖ ^ α)) volume :=
    (integrable_sqrtBall1D.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
      (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  refine integrable_sqrtBall1D.norm.mono' hm (.of_forall fun x ↦ ?_)
  have hden : 1 ≤ 1 + ‖x‖ ^ α := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) α)
  have hden' : 1 ≤ 1 + |x| ^ α := by simpa [Real.norm_eq_abs] using hden
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden')]
  exact div_le_self (abs_nonneg _) hden'

private lemma hasDerivAt_sqrtBall {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2)) (-z / Real.sqrt (1 - z ^ 2)) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz]
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * z) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z) using 1; ring
  exact (hpoly.sqrt hpos.ne').congr_deriv (by ring)

private lemma hasDerivAt_sqrtBall_deriv {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun y : ℝ ↦ -y / Real.sqrt (1 - y ^ 2))
      (-((1 - z ^ 2) ^ (-(3 / 2 : ℝ)))) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz]
  have hsz : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr hpos
  refine (((hasDerivAt_id z).neg).div (hasDerivAt_sqrtBall hz) hsz.ne').congr_deriv ?_
  rw [Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp [hpos.ne', hsz.ne']; rw [show (-id) z = -z from rfl]
  nlinarith [Real.sq_sqrt hpos.le]

private lemma sqrtBall1D_second_diff_bound {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x h : ℝ, x + |h| ∈ Icc (-R) R → x - |h| ∈ Icc (-R) R →
      |sqrtBall1D (x + h) + sqrtBall1D (x - h) - 2 * sqrtBall1D x| ≤ 2 * M₂ * h ^ 2 := by
  set M₂ : ℝ := (1 - R ^ 2) ^ (-(3 / 2 : ℝ))
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  have hM₂ : 0 ≤ M₂ := by positivity
  refine ⟨M₂, hM₂, fun x h hpos hneg ↦ ?_⟩
  have hsub : ∀ z ∈ Icc (-R) R, |z| < 1 := fun z hz ↦ lt_of_le_of_lt (abs_le.mpr hz) hR1
  have hbound : ∀ z ∈ Icc (-R) R, |-((1 - z ^ 2) ^ (-(3 / 2 : ℝ)))| ≤ M₂ := fun z hz ↦ by
    have hzp : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp (hsub z hz)]
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have hz_sq : z ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hz.1, hR0]) (by linarith [hz.2, hR0])
    exact Real.rpow_le_rpow_of_nonpos h1R (by linarith) (by norm_num)
  have hmain := second_diff_le_of_bdd_deriv hM₂
    (fun z hz ↦ hasDerivAt_sqrtBall (hsub z hz))
    (fun z hz ↦ hasDerivAt_sqrtBall_deriv (hsub z hz)) hbound hpos hneg
  simpa [sqrtBall1D_eq_sqrt] using hmain

/-- Integrability of `secondDiffKernel1D sqrtBall1D x` for `|x| < 1`. -/
theorem integrable_secondDiffKernel1D_sqrtBall1D {x : ℝ} (hx : |x| < 1) :
    Integrable (secondDiffKernel1D sqrtBall1D x) := by
  set R : ℝ := (1 + |x|) / 2
  set δ : ℝ := (1 - |x|) / 2
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨M₂, _, hquad⟩ := sqrtBall1D_second_diff_bound hR0 hR1
  refine integrable_secondDiffKernel1D_of_integrable_of_bound integrable_sqrtBall1D
    (C := 2 * M₂) hδ fun t ht ↦ ?_
  have hR_eq : R = |x| + δ := by dsimp only [R, δ]; ring
  have hpos : x + |t| ∈ Icc (-R) R := by
    rw [abs_of_pos ht.1]
    constructor <;> linarith [neg_abs_le x, le_abs_self x, ht.1, ht.2]
  have hneg : x - |t| ∈ Icc (-R) R := by
    rw [abs_of_pos ht.1]
    constructor <;> linarith [neg_abs_le x, le_abs_self x, ht.1, ht.2]
  exact hquad x t hpos hneg

private lemma sqrt_antideriv_hasDerivAt {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hxy : y ≠ x) :
    HasDerivAt (fun u : ℝ ↦
        Real.sqrt (1 - u ^ 2) / (x - u) +
          (x / Real.sqrt (1 - x ^ 2)) *
            Real.log ((1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2)) / |x - u|) -
          Real.arcsin u)
      (Real.sqrt (1 - y ^ 2) / (x - y) ^ 2) y := by
  have hxpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hypos : 0 < 1 - y ^ 2 := by nlinarith [abs_lt.mp hy]
  have hsx : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hxpos
  have hsy : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hypos
  convert ((hasDerivAt_quot_sqrt hy hxy).add
    ((hasDerivAt_log_chord hx hy hxy).const_mul (x / Real.sqrt (1 - x ^ 2)))).sub
    (Real.hasDerivAt_arcsin (abs_lt.mp hy).1.ne' (abs_lt.mp hy).2.ne) using 1
  field_simp [hsx.ne', hsy.ne', sub_ne_zero.mpr hxy.symm]
  nlinarith [Real.sq_sqrt hypos.le]

private lemma integral_sqrt_right_tail {x t : ℝ} (hx : |x| < 1) (ht0 : 0 < t) (ht1 : t < 1 - x) :
    ∫ s in Ioi t, sqrtBall1D (x + s) / s ^ 2 =
      -(Real.pi / 2) + Real.sqrt (1 - (x + t) ^ 2) / t -
        (x / Real.sqrt (1 - x ^ 2)) *
          Real.log ((1 - x * (x + t) +
            Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) / t) +
        Real.arcsin (x + t) := by
  have hx_abs := abs_lt.mp hx
  have hIoc : ∫ s in Ioi t, sqrtBall1D (x + s) / s ^ 2 =
      ∫ s in Ioc t (1 - x), sqrtBall1D (x + s) / s ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs1 : s ∈ Ioi t
    · by_cases hs2 : s ≤ 1 - x
      · rw [Set.indicator_of_mem hs1, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs1, hs2⟩)]
      · simp [hs1, hs2, sqrtBall1D_of_one_le_abs (le_trans (by linarith) (le_abs_self (x + s)))]
    · have hs2 : s ∉ Ioc t (1 - x) := fun h ↦ hs1 h.1
      simp [hs1, hs2]
  have heq_y : ∫ s in Ioc t (1 - x), sqrtBall1D (x + s) / s ^ 2 =
      ∫ y in (x + t)..1, Real.sqrt (1 - y ^ 2) / (x - y) ^ 2 := by
    rw [← intervalIntegral.integral_of_le ht1.le]
    have hcongr : ∫ s in t..(1 - x), sqrtBall1D (x + s) / s ^ 2 =
        ∫ s in t..(1 - x), Real.sqrt (1 - (s + x) ^ 2) / (x - (s + x)) ^ 2 := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [sqrtBall1D_eq_sqrt, show x - (s + x) = -s by ring, neg_sq, add_comm s x]
    rw [hcongr, intervalIntegral.integral_comp_add_right
      (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2) / (x - y) ^ 2) x,
      show t + x = x + t by ring, show 1 - x + x = 1 by ring]
  have hint_y : IntervalIntegrable (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2) / (x - y) ^ 2)
      volume (x + t) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦
      pow_ne_zero 2 (by linarith [hy.1] : x - y ≠ 0)
  let K : ℝ → ℝ := fun u ↦
    Real.sqrt (1 - u ^ 2) / (x - u) +
      (x / Real.sqrt (1 - x ^ 2)) *
        Real.log ((1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2)) / |x - u|) -
      Real.arcsin u
  have hcont : ContinuousOn K (Icc (x + t) 1) := by
    have havoid : x ∉ Icc (x + t) 1 := fun h ↦ by linarith [h.1]
    have hq : ContinuousOn (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2) / (x - u)) (Icc (x + t) 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by linarith [hu.1]
    exact (hq.add (continuousOn_const.mul
      (continuousOn_log_chord hx (Icc_subset_Icc (by linarith) le_rfl) havoid))).sub
      Real.continuous_arcsin.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : x + t ≤ 1) hcont
    (fun y hy ↦ sqrt_antideriv_hasDerivAt hx (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩)
      (by linarith [hy.1])) hint_y
  have hK1 : K 1 = -(Real.pi / 2) := by
    have hdiv : (1 - x * 1 + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - 1 ^ 2)) / |x - 1| = 1 := by
      rw [one_pow, sub_self, Real.sqrt_zero, mul_zero, add_zero, mul_one,
        abs_of_neg (by linarith), neg_sub, div_self (by linarith)]
    dsimp only [K]; rw [hdiv, Real.log_one, mul_zero, one_pow, sub_self, Real.sqrt_zero,
      zero_div, add_zero, Real.arcsin_one]; ring
  have hKt : K (x + t) = -(Real.sqrt (1 - (x + t) ^ 2) / t) +
      (x / Real.sqrt (1 - x ^ 2)) *
        Real.log ((1 - x * (x + t) +
          Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) / t) -
      Real.arcsin (x + t) := by
    dsimp only [K]; rw [show x - (x + t) = -t by ring, abs_neg, abs_of_pos ht0, div_neg]
  rw [hIoc, heq_y, hftc, hK1, hKt]; ring

private lemma integral_sqrt_left_tail {x t : ℝ} (hx : |x| < 1) (ht0 : 0 < t) (ht1 : t < 1 + x) :
    ∫ s in Ioi t, sqrtBall1D (x - s) / s ^ 2 =
      -(Real.pi / 2) + Real.sqrt (1 - (x - t) ^ 2) / t +
        (x / Real.sqrt (1 - x ^ 2)) *
          Real.log ((1 - x * (x - t) +
            Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2)) / t) -
        Real.arcsin (x - t) := by
  have h := integral_sqrt_right_tail (x := -x) (by simpa) ht0 (by linarith)
  have heq : (fun s : ℝ ↦ sqrtBall1D (x - s) / s ^ 2) =
      fun s : ℝ ↦ sqrtBall1D (-x + s) / s ^ 2 := by
    ext s; rw [show x - s = -(-x + s) by ring, sqrtBall1D_neg]
  rw [heq, h, neg_sq, show (-x + t) ^ 2 = (x - t) ^ 2 by ring,
    show (-x) * (-x + t) = x * (x - t) by ring,
    show -x + t = -(x - t) by ring, Real.arcsin_neg]; ring

/-- Exact singular-integral half-Laplacian evaluation on `sqrtBall1D`:
`halfLaplacian1D sqrtBall1D x = -π` for `|x| < 1`. -/
theorem halfLaplacian1D_sqrtBall1D_eq {x : ℝ} (hx : |x| < 1) :
    halfLaplacian1D sqrtBall1D x = -Real.pi := by
  have htend_Ioi := tendsto_integral_Ioi_halfLaplacian1D
    (integrable_secondDiffKernel1D_sqrtBall1D hx)
  set δ : ℝ := min (1 - x) (1 + x)
  have hδ : 0 < δ := lt_min (by linarith [(abs_lt.mp hx).2]) (by linarith [(abs_lt.mp hx).1])
  have hev : ∀ᶠ t in 𝓝[>] 0, ∫ s in Ioi t, secondDiffKernel1D sqrtBall1D x s =
      -Real.pi +
        (Real.sqrt (1 - (x + t) ^ 2) + Real.sqrt (1 - (x - t) ^ 2) -
          2 * Real.sqrt (1 - x ^ 2)) / t -
        (x / Real.sqrt (1 - x ^ 2)) * Real.log (
          (1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) /
            (1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2))) +
        (Real.arcsin (x + t) - Real.arcsin (x - t)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht0 htδ
    have ht0' : 0 < t := ht0
    have ht1 : t < 1 - x := lt_of_lt_of_le htδ (min_le_left _ _)
    have ht2 : t < 1 + x := lt_of_lt_of_le htδ (min_le_right _ _)
    rw [integral_Ioi_secondDiffKernel1D_eq integrable_sqrtBall1D x ht0',
      integral_sqrt_right_tail hx ht0' ht1, integral_sqrt_left_tail hx ht0' ht2,
      sqrtBall1D_of_abs_lt hx, ← log_chord_sub_eq_ratio hx ht0' ht1 ht2]; ring
  have harc : Tendsto (fun t : ℝ ↦ Real.arcsin (x + t) - Real.arcsin (x - t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.arcsin (x + t)) (𝓝[>] 0) (𝓝 (Real.arcsin x)) := by
      have hc : Continuous (fun t : ℝ ↦ Real.arcsin (x + t)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h2 : Tendsto (fun t : ℝ ↦ Real.arcsin (x - t)) (𝓝[>] 0) (𝓝 (Real.arcsin x)) := by
      have hc : Continuous (fun t : ℝ ↦ Real.arcsin (x - t)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [sub_self] using h1.sub h2
  have htend_rhs : Tendsto (fun t : ℝ ↦
      -Real.pi +
        (Real.sqrt (1 - (x + t) ^ 2) + Real.sqrt (1 - (x - t) ^ 2) -
          2 * Real.sqrt (1 - x ^ 2)) / t -
        (x / Real.sqrt (1 - x ^ 2)) * Real.log (
          (1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) /
            (1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2))) +
        (Real.arcsin (x + t) - Real.arcsin (x - t)))
      (𝓝[>] 0) (𝓝 (-Real.pi)) := by
    have h1 := (tendsto_const_nhds (x := -Real.pi)).add (tendsto_secondDiff_sqrt_div_zero hx)
    have h2 := h1.sub ((tendsto_log_chord_ratio_zero hx).const_mul (x / Real.sqrt (1 - x ^ 2)))
    simpa using h2.add harc
  exact tendsto_nhds_unique htend_Ioi (htend_rhs.congr' (EventuallyEq.symm hev))

/-- Exact evaluation `fracLaplacian1D (1 / 2) sqrtBall1D x = 1` on `(-1, 1)` (`\eqref{prob4}`,
`\eqref{soln_2}`). -/
theorem fracLaplacian1D_sqrtBall1D_eq_one {x : ℝ} (hx : |x| < 1) :
    fracLaplacian1D (1 / 2) sqrtBall1D x = 1 := by
  have hk := integrable_secondDiffKernel1D_sqrtBall1D hx
  have hbridge := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hk
  rw [halfLaplacian1D_sqrtBall1D_eq hx] at hbridge
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hbridge ⊢; linarith

/-- Principal-value evaluation `fracLaplacianPV (1 / 2) sqrtBall1D x = 1` on
`(-1, 1)`. -/
theorem fracLaplacianPV_sqrtBall1D_eq_one {x : ℝ} (hx : |x| < 1) :
    fracLaplacianPV (1 / 2) sqrtBall1D x = 1 := by
  rw [fracLaplacianPV_eq_fracLaplacian1D_of_integrable integrable_sqrtBall1D
      (integrable_secondDiffKernel1D_sqrtBall1D hx),
    fracLaplacian1D_sqrtBall1D_eq_one hx]

/-- Corrected holomorphic upper-half-plane extension `(1 - z ^ 2) ^ (1 / 2) + i z` for Surprise 5
(`\eqref{soln_2_proof}`). -/
def sqrtComplexExtension (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - z) + Complex.log (1 + z))) + Complex.I * z

/-- Definitional formula for `sqrtComplexExtension`. -/
theorem sqrtComplexExtension_def (z : ℂ) :
    sqrtComplexExtension z =
      Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - z) + Complex.log (1 + z))) + Complex.I * z :=
  rfl

/-- Paper's sign-inverted complex extension `(1 - z ^ 2) ^ (1 / 2) - i z` from line 228. -/
def sqrtComplexPaperExtension (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - z) + Complex.log (1 + z))) - Complex.I * z

/-- Definitional formula for `sqrtComplexPaperExtension`. -/
theorem sqrtComplexPaperExtension_def (z : ℂ) :
    sqrtComplexPaperExtension z =
      Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - z) + Complex.log (1 + z))) - Complex.I * z :=
  rfl

/-- Complex analyticity of `sqrtComplexExtension` on `{z : ℂ | 0 < z.im}`. -/
theorem analyticAt_sqrtComplexExtension {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ sqrtComplexExtension z :=
  (AnalyticAt.cexp (analyticAt_const.mul
    ((AnalyticAt.clog (analyticAt_const.sub analyticAt_id) (Or.inr (by simp [hz.ne']))).add
     (AnalyticAt.clog (analyticAt_const.add analyticAt_id) (Or.inr (by simp [hz.ne'])))))).add
    (analyticAt_const.mul analyticAt_id)

/-- Harmonicity of `z ↦ (sqrtComplexExtension z).re` on `{z : ℂ | 0 < z.im}`. -/
theorem harmonicOnNhd_sqrtComplexExtension_re :
    InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ (sqrtComplexExtension w).re)
      {w : ℂ | 0 < w.im} :=
  fun _ hz ↦ (analyticAt_sqrtComplexExtension hz).harmonicAt_re

private lemma exp_half_log_imag_axis {y : ℝ} :
    Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - (y : ℂ) * Complex.I) +
      Complex.log (1 + (y : ℂ) * Complex.I))) = (Real.sqrt (1 + y ^ 2) : ℂ) := by
  have hconj : 1 - (y : ℂ) * Complex.I = starRingEnd ℂ (1 + (y : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  have harg : (1 + (y : ℂ) * Complex.I).arg ≠ Real.pi :=
    ne_of_lt (Complex.arg_lt_pi_iff.mpr (Or.inl (by simp)))
  have hlog_conj : Complex.log (1 - (y : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.log (1 + (y : ℂ) * Complex.I)) := by
    rw [hconj, Complex.log_conj _ harg]
  have hsum : Complex.log (1 - (y : ℂ) * Complex.I) + Complex.log (1 + (y : ℂ) * Complex.I) =
      ((2 * Real.log ‖1 + (y : ℂ) * Complex.I‖ : ℝ) : ℂ) := by
    rw [hlog_conj]
    apply Complex.ext <;> simp [Complex.log_re]
    ring
  have hnorm_sq : ‖1 + (y : ℂ) * Complex.I‖ ^ 2 = 1 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hpos_norm : 0 < ‖1 + (y : ℂ) * Complex.I‖ := by
    rw [norm_pos_iff]
    intro h; have hre := congrArg Complex.re h; simp at hre
  rw [hsum, show (1 / 2 : ℂ) * ((2 * Real.log ‖1 + (y : ℂ) * Complex.I‖ : ℝ) : ℂ) =
      ((Real.log ‖1 + (y : ℂ) * Complex.I‖ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.exp_log hpos_norm, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq]

/-- Exact imaginary-axis profile `(sqrtComplexPaperExtension (y * I)).re = √(1 + y ^ 2) + y`
demonstrating growth rather than decay for the paper's `-i z` sign. -/
theorem sqrtComplexPaperExtension_re_imag_axis (y : ℝ) :
    (sqrtComplexPaperExtension ((y : ℂ) * Complex.I)).re = Real.sqrt (1 + y ^ 2) + y := by
  rw [sqrtComplexPaperExtension_def, Complex.sub_re, exp_half_log_imag_axis, Complex.ofReal_re]
  simp [sub_neg_eq_add]

/-- Infinity decay of the corrected extension `(sqrtComplexExtension (0 + y * I)).re → 0` as
`y → +∞`. -/
theorem tendsto_sqrtComplexExtension_re_atTop :
    Tendsto (fun y : ℝ ↦ (sqrtComplexExtension ((0 : ℝ) + y * Complex.I)).re) atTop (𝓝 0) := by
  have heq : (fun y : ℝ ↦ (sqrtComplexExtension ((0 : ℝ) + y * Complex.I)).re) =
      fun y : ℝ ↦ Real.sqrt (1 + y ^ 2) - y := by
    ext y
    rw [sqrtComplexExtension_def, Complex.ofReal_zero, zero_add, Complex.add_re,
      exp_half_log_imag_axis, Complex.ofReal_re]
    simp [sub_eq_add_neg]
  rw [heq]
  have hev : ∀ᶠ y : ℝ in atTop, Real.sqrt (1 + y ^ 2) - y = 1 / (Real.sqrt (1 + y ^ 2) + y) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hpos : 0 < Real.sqrt (1 + y ^ 2) + y := by positivity
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + y ^ 2)
    field_simp [hpos.ne']; linarith [hsq]
  have hden : Tendsto (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2) + y) atTop atTop :=
    tendsto_atTop_mono (fun y ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  exact (tendsto_const_nhds.div_atTop hden).congr' (EventuallyEq.symm hev)

/-- Erratum refutation of line 228: along `z = y * I`, `(sqrtComplexPaperExtension (y * I)).re → +∞`
as `y → +∞`. -/
theorem tendsto_sqrtComplexPaperExtension_re_atTop :
    Tendsto (fun y : ℝ ↦ (sqrtComplexPaperExtension ((y : ℂ) * Complex.I)).re) atTop atTop := by
  simp_rw [sqrtComplexPaperExtension_re_imag_axis]
  exact tendsto_atTop_mono (fun y ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id

/-- Global boundary trace `(sqrtComplexExtension (x + y * I)).re → sqrtBall1D x` as `y → 0⁺` for
every `x : ℝ`. -/
theorem tendsto_sqrtComplexExtension_re_boundary (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (sqrtComplexExtension ((x : ℂ) + y * Complex.I)).re) (𝓝[>] 0)
      (𝓝 (sqrtBall1D x)) := by
  have hlin : Tendsto (fun y : ℝ ↦ (Complex.I * ((x : ℂ) + y * Complex.I)).re) (𝓝[>] 0) (𝓝 0) := by
    rw [show (fun y : ℝ ↦ (Complex.I * ((x : ℂ) + y * Complex.I)).re) = fun y : ℝ ↦ -y from
      funext fun y ↦ by simp]
    simpa using (continuous_neg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hexp_re : Tendsto (fun y : ℝ ↦
      (Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
        Complex.log (1 + ((x : ℂ) + y * Complex.I))))).re) (𝓝[>] 0) (𝓝 (sqrtBall1D x)) := by
    by_cases h1 : |x| = 1
    · rw [sqrtBall1D_of_one_le_abs h1.ge]
      have hnorm : Tendsto (fun y : ℝ ↦
          ‖Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
            Complex.log (1 + ((x : ℂ) + y * Complex.I))))‖) (𝓝[>] 0) (𝓝 0) := by
        have heq_n : ∀ y : ℝ, 0 < y →
            ‖Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
              Complex.log (1 + ((x : ℂ) + y * Complex.I))))‖ =
              Real.sqrt (‖1 - ((x : ℂ) + y * Complex.I)‖ * ‖1 + ((x : ℂ) + y * Complex.I)‖) := by
          intro y hy
          have hnz1 : 1 - ((x : ℂ) + y * Complex.I) ≠ 0 := by
            intro h; have := congrArg Complex.im h; simp at this; linarith
          have hnz2 : 1 + ((x : ℂ) + y * Complex.I) ≠ 0 := by
            intro h; have := congrArg Complex.im h; simp at this; linarith
          rw [Complex.norm_exp, show ((1 / 2 : ℂ) * (Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
              Complex.log (1 + ((x : ℂ) + y * Complex.I)))).re =
              (Real.log ‖1 - ((x : ℂ) + y * Complex.I)‖ +
                Real.log ‖1 + ((x : ℂ) + y * Complex.I)‖) * (1 / 2 : ℝ) by
              simp [Complex.log_re]; ring,
            ← Real.log_mul (norm_pos_iff.mpr hnz1).ne' (norm_pos_iff.mpr hnz2).ne',
            ← Real.rpow_def_of_pos (mul_pos (norm_pos_iff.mpr hnz1) (norm_pos_iff.mpr hnz2)),
            ← Real.sqrt_eq_rpow]
        have hc_n : Continuous (fun y : ℝ ↦
            Real.sqrt (‖1 - ((x : ℂ) + y * Complex.I)‖ * ‖1 + ((x : ℂ) + y * Complex.I)‖)) := by
          fun_prop
        have h0_n : Real.sqrt (‖1 - ((x : ℂ) + (0 : ℝ) * Complex.I)‖ *
            ‖1 + ((x : ℂ) + (0 : ℝ) * Complex.I)‖) = 0 := by
          rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl <;> simp
        have hlim_n : Tendsto (fun y : ℝ ↦
            Real.sqrt (‖1 - ((x : ℂ) + y * Complex.I)‖ * ‖1 + ((x : ℂ) + y * Complex.I)‖))
            (𝓝[>] 0) (𝓝 0) := by
          simpa only [h0_n] using (hc_n.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        refine hlim_n.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy; exact (heq_n y hy).symm
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ Complex.abs_re_le_norm _) hnorm)
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hxpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hlt]
        have hval : Complex.exp ((1 / 2 : ℂ) * ((Real.log (1 - x ^ 2) : ℝ) : ℂ)) =
            (sqrtBall1D x : ℂ) := by
          rw [sqrtBall1D_of_abs_lt hlt,
            show (1 / 2 : ℂ) * ((Real.log (1 - x ^ 2) : ℝ) : ℂ) =
              ((Real.log (1 - x ^ 2) * (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hxpos, ← Real.sqrt_eq_rpow]
        have hre := Complex.continuous_re.continuousAt.tendsto.comp
          (Complex.continuous_exp.continuousAt.tendsto.comp
            ((log_one_sub_add_one_add_tendsto_of_abs_lt hlt).const_mul (1 / 2 : ℂ)))
        simpa only [Function.comp_def, hval, Complex.ofReal_re] using hre
      · have hxpos : 0 < x ^ 2 - 1 := by nlinarith [sq_abs x]
        rw [sqrtBall1D_of_one_le_abs hgt.le]
        rcases lt_abs.mp hgt with hx1 | hx1
        · have hpi : Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I) = -Complex.I := by
            simpa [neg_div] using Complex.exp_neg_pi_div_two_mul_I
          have hval : Complex.exp ((1 / 2 : ℂ) * ((Real.log (x ^ 2 - 1) : ℂ) -
              Real.pi * Complex.I)) = -Complex.I * Real.sqrt (x ^ 2 - 1) := by
            rw [show (1 / 2 : ℂ) * ((Real.log (x ^ 2 - 1) : ℂ) - Real.pi * Complex.I) =
                ((Real.log (x ^ 2 - 1) * (1 / 2 : ℝ) : ℝ) : ℂ) +
                  (-(Real.pi / 2 : ℂ)) * Complex.I by push_cast; ring,
              Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hxpos,
              ← Real.sqrt_eq_rpow, hpi]; ring
          have hre := Complex.continuous_re.continuousAt.tendsto.comp
            (Complex.continuous_exp.continuousAt.tendsto.comp
              ((log_one_sub_add_one_add_tendsto_of_one_lt hx1).const_mul (1 / 2 : ℂ)))
          simpa only [Function.comp_def, hval, neg_mul, Complex.neg_re, Complex.I_mul_re,
            Complex.ofReal_im, neg_zero] using hre
        · have hpi : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
            simpa [mul_comm] using Complex.exp_pi_div_two_mul_I
          have hval : Complex.exp ((1 / 2 : ℂ) * ((Real.log (x ^ 2 - 1) : ℂ) +
              Real.pi * Complex.I)) = Complex.I * Real.sqrt (x ^ 2 - 1) := by
            rw [show (1 / 2 : ℂ) * ((Real.log (x ^ 2 - 1) : ℂ) + Real.pi * Complex.I) =
                ((Real.log (x ^ 2 - 1) * (1 / 2 : ℝ) : ℝ) : ℂ) +
                  (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hxpos,
              ← Real.sqrt_eq_rpow, hpi]; ring
          have hre := Complex.continuous_re.continuousAt.tendsto.comp
            (Complex.continuous_exp.continuousAt.tendsto.comp
              ((log_one_sub_add_one_add_tendsto_of_lt_neg_one (by linarith)).const_mul
                (1 / 2 : ℂ)))
          simpa only [Function.comp_def, hval, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
            using hre
  simpa only [sqrtComplexExtension_def, Complex.add_re, add_zero] using hexp_re.add hlin

private lemma hasDerivAt_sqrtComplex_base {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ ↦
        Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - w) + Complex.log (1 + w))))
      (Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - z) + Complex.log (1 + z))) *
        (-z / (1 - z ^ 2))) z := by
  have h1z : 1 - z ∈ Complex.slitPlane := Or.inr (by simp [hz.ne'])
  have h2z : 1 + z ∈ Complex.slitPlane := Or.inr (by simp [hz.ne'])
  have hd1 := HasDerivAt.clog (by simpa using (hasDerivAt_id z).const_sub (1 : ℂ)) h1z
  have hd2 := HasDerivAt.clog (by simpa using (hasDerivAt_id z).const_add (1 : ℂ)) h2z
  refine (((hd1.add hd2).const_mul (1 / 2 : ℂ)).cexp).congr_deriv ?_
  rw [show Complex.exp ((1 / 2 : ℂ) * ((fun w : ℂ ↦ Complex.log (1 - w)) +
      fun w : ℂ ↦ Complex.log (1 + w)) z) =
      Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - z) + Complex.log (1 + z))) from rfl,
    show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
  field_simp [Complex.slitPlane_ne_zero h1z, Complex.slitPlane_ne_zero h2z]; ring

private lemma deriv_sqrtComplex_signed_re_im_pos (σ x y : ℝ) (hy : 0 < y) :
    deriv (fun t : ℝ ↦ (Complex.exp ((1 / 2 : ℂ) *
      (Complex.log (1 - ((x : ℂ) + t * Complex.I)) +
        Complex.log (1 + ((x : ℂ) + t * Complex.I)))) +
      (σ : ℂ) * Complex.I * ((x : ℂ) + t * Complex.I)).re) y =
      (Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
        Complex.log (1 + ((x : ℂ) + y * Complex.I)))) *
        (-((x : ℂ) + y * Complex.I) / (1 - ((x : ℂ) + y * Complex.I) ^ 2)) * Complex.I).re - σ := by
  set z : ℂ := (x : ℂ) + y * Complex.I
  have hz : 0 < z.im := by simp [z, hy]
  have hline : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    simpa using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
  have hbase : HasDerivAt (fun t : ℝ ↦ Complex.exp ((1 / 2 : ℂ) *
      (Complex.log (1 - ((x : ℂ) + t * Complex.I)) +
        Complex.log (1 + ((x : ℂ) + t * Complex.I)))))
      (Complex.I • (Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - z) + Complex.log (1 + z))) *
        (-z / (1 - z ^ 2)))) y :=
    HasDerivAt.scomp (g₁ := fun w : ℂ ↦
      Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - w) + Complex.log (1 + w)))) y
      (hasDerivAt_sqrtComplex_base hz) hline
  have hlin : HasDerivAt (fun t : ℝ ↦ (σ : ℂ) * Complex.I * ((x : ℂ) + t * Complex.I))
      ((σ : ℂ) * Complex.I * Complex.I) y := by
    simpa [mul_assoc] using hline.const_mul ((σ : ℂ) * Complex.I)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hbase.add hlin)
  change deriv (Complex.reCLM ∘ ((fun t : ℝ ↦ Complex.exp ((1 / 2 : ℂ) *
      (Complex.log (1 - ((x : ℂ) + t * Complex.I)) +
        Complex.log (1 + ((x : ℂ) + t * Complex.I))))) +
      fun t : ℝ ↦ (σ : ℂ) * Complex.I * ((x : ℂ) + t * Complex.I))) y = _
  rw [hre.deriv]
  simp only [Complex.reCLM_apply, Complex.add_re, smul_eq_mul]
  have hlin_re : ((σ : ℂ) * Complex.I * Complex.I).re = -σ := by
    rw [mul_assoc, Complex.I_mul_I]; simp
  rw [hlin_re, sub_eq_add_neg]; congr 1; congr 1; simp only [z]; ring

private lemma tendsto_neg_deriv_sqrtComplex_signed {x : ℝ} (hx : |x| < 1) (σ : ℝ) :
    Tendsto (fun y : ℝ ↦ -(deriv (fun t : ℝ ↦ (Complex.exp ((1 / 2 : ℂ) *
      (Complex.log (1 - ((x : ℂ) + t * Complex.I)) +
        Complex.log (1 + ((x : ℂ) + t * Complex.I)))) +
      (σ : ℂ) * Complex.I * ((x : ℂ) + t * Complex.I)).re) y)) (𝓝[>] 0) (𝓝 σ) := by
  have hxpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hbase : Tendsto (fun y : ℝ ↦
      Complex.exp ((1 / 2 : ℂ) * (Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
        Complex.log (1 + ((x : ℂ) + y * Complex.I)))))
      (𝓝[>] 0) (𝓝 (sqrtBall1D x : ℂ)) := by
    have hval : Complex.exp ((1 / 2 : ℂ) * ((Real.log (1 - x ^ 2) : ℝ) : ℂ)) =
        (sqrtBall1D x : ℂ) := by
      rw [sqrtBall1D_of_abs_lt hx,
        show (1 / 2 : ℂ) * ((Real.log (1 - x ^ 2) : ℝ) : ℂ) =
          ((Real.log (1 - x ^ 2) * (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hxpos, ← Real.sqrt_eq_rpow]
    have hexp := Complex.continuous_exp.continuousAt.tendsto.comp
      ((log_one_sub_add_one_add_tendsto_of_abs_lt hx).const_mul (1 / 2 : ℂ))
    simpa only [Function.comp_def, hval] using hexp
  have hrat : Tendsto (fun y : ℝ ↦ -((x : ℂ) + y * Complex.I) /
      (1 - ((x : ℂ) + y * Complex.I) ^ 2)) (𝓝[>] 0) (𝓝 (-(x : ℂ) / (1 - (x : ℂ) ^ 2))) := by
    have hneg := (tendsto_complex_div_one_sub_sq (by linarith : 1 - x ^ 2 ≠ 0)).neg
    simpa only [neg_div] using hneg
  have hre := Complex.continuous_re.continuousAt.tendsto.comp
    ((hbase.mul hrat).mul (tendsto_const_nhds (x := Complex.I)))
  have hval0 : ((sqrtBall1D x : ℂ) * (-(x : ℂ) / (1 - (x : ℂ) ^ 2)) * Complex.I).re = 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hre0 : Tendsto (fun y : ℝ ↦ (Complex.exp ((1 / 2 : ℂ) *
      (Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
        Complex.log (1 + ((x : ℂ) + y * Complex.I)))) *
      (-((x : ℂ) + y * Complex.I) / (1 - ((x : ℂ) + y * Complex.I) ^ 2)) * Complex.I).re)
      (𝓝[>] 0) (𝓝 0) := by simpa only [Function.comp_def, hval0] using hre
  have hre_sub : Tendsto (fun y : ℝ ↦ -((Complex.exp ((1 / 2 : ℂ) *
      (Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
        Complex.log (1 + ((x : ℂ) + y * Complex.I)))) *
      (-((x : ℂ) + y * Complex.I) / (1 - ((x : ℂ) + y * Complex.I) ^ 2)) * Complex.I).re - σ))
      (𝓝[>] 0) (𝓝 σ) := by
    simpa only [zero_sub, neg_neg] using (hre0.sub_const σ).neg
  refine hre_sub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy; rw [deriv_sqrtComplex_signed_re_im_pos σ x y hy]

/-- Boundary normal derivative `-∂_y w₅(x, 0⁺) = 1` for `|x| < 1` (`\eqref{soln_2_proof}`). -/
theorem tendsto_neg_deriv_sqrtComplexExtension_re_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun y : ℝ ↦
        -(deriv (fun t : ℝ ↦ (sqrtComplexExtension ((x : ℂ) + t * Complex.I)).re) y))
      (𝓝[>] 0) (𝓝 1) := by
  simpa [sqrtComplexExtension_def] using tendsto_neg_deriv_sqrtComplex_signed hx 1

/-- Erratum refutation of line 228: the paper's `-i z` extension yields normal derivative
`-∂_y w_bad(x, 0⁺) = -1 ≠ 1` for `|x| < 1`. -/
theorem tendsto_neg_deriv_sqrtComplexPaperExtension_re_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun y : ℝ ↦
        -(deriv (fun t : ℝ ↦ (sqrtComplexPaperExtension ((x : ℂ) + t * Complex.I)).re) y))
      (𝓝[>] 0) (𝓝 (-1)) := by
  have heq : (fun t : ℝ ↦ (sqrtComplexPaperExtension ((x : ℂ) + t * Complex.I)).re) =
      fun t : ℝ ↦ (Complex.exp ((1 / 2 : ℂ) *
        (Complex.log (1 - ((x : ℂ) + t * Complex.I)) +
          Complex.log (1 + ((x : ℂ) + t * Complex.I)))) +
        ((-1 : ℝ) : ℂ) * Complex.I * ((x : ℂ) + t * Complex.I)).re := by
    ext t; simp [sqrtComplexPaperExtension_def, sub_eq_add_neg]
  simpa [heq] using tendsto_neg_deriv_sqrtComplex_signed hx (-1)

/-- Nonlinear boundary growth at `x = 1`: `sqrtBall1D x / √(1 - x) → √2` as `x → 1⁻`. -/
theorem tendsto_sqrtBall1D_div_sqrt_one_sub_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ sqrtBall1D x / Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 (Real.sqrt 2)) := by
  have hsqrt2 : Tendsto (fun x : ℝ ↦ Real.sqrt (1 + x)) (𝓝[<] 1) (𝓝 (Real.sqrt 2)) := by
    have hc : Continuous (fun x : ℝ ↦ Real.sqrt (1 + x)) := by fun_prop
    simpa [one_add_one_eq_two] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  refine hsqrt2.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))]
    with x (hx1 : x < 1) (hxm1 : -1 < x)
  have hsq_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (sub_pos.mpr hx1)
  rw [sqrtBall1D_of_abs_lt (abs_lt.mpr ⟨hxm1, hx1⟩),
    show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
    Real.sqrt_mul (by linarith), mul_div_cancel_right₀ _ hsq_pos.ne']

/-- Failure of linear decay at `x = 1`: `sqrtBall1D x / (1 - x) → +∞` as `x → 1⁻`. -/
theorem tendsto_sqrtBall1D_div_one_sub_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ sqrtBall1D x / (1 - x)) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ ↦ 1 - x) := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr (mem_Iio.mp hx)
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact Real.sqrt_pos.mpr (mem_Ioi.mp ht)
  have hprod := Tendsto.pos_mul_atTop (Real.sqrt_pos.mpr zero_lt_two)
    tendsto_sqrtBall1D_div_sqrt_one_sub_nhdsLT_one (tendsto_inv_nhdsGT_zero.comp (hsqrt.comp hsub))
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
  dsimp only [Function.comp_apply]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt (sub_pos.mpr hx).le]

/-- Symmetric nonlinear boundary growth at `x = -1`: `sqrtBall1D x / √(1 + x) → √2` as
`x → (-1)⁺`. -/
theorem tendsto_sqrtBall1D_div_sqrt_one_add_nhdsGT_neg_one :
    Tendsto (fun x : ℝ ↦ sqrtBall1D x / Real.sqrt (1 + x)) (𝓝[>] (-1)) (𝓝 (Real.sqrt 2)) := by
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (-1 : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx; simpa using neg_lt_neg (mem_Ioi.mp hx)
  refine (tendsto_sqrtBall1D_div_sqrt_one_sub_nhdsLT_one.comp hneg).congr fun x ↦ ?_
  dsimp only [Function.comp_apply]; rw [sqrtBall1D_neg, sub_neg_eq_add]

/-- Symmetric failure of linear decay at `x = -1`: `sqrtBall1D x / (1 + x) → +∞` as
`x → (-1)⁺`. -/
theorem tendsto_sqrtBall1D_div_one_add_nhdsGT_neg_one :
    Tendsto (fun x : ℝ ↦ sqrtBall1D x / (1 + x)) (𝓝[>] (-1)) atTop := by
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (-1 : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx; simpa using neg_lt_neg (mem_Ioi.mp hx)
  refine (tendsto_sqrtBall1D_div_one_sub_nhdsLT_one.comp hneg).congr fun x ↦ ?_
  dsimp only [Function.comp_apply]; rw [sqrtBall1D_neg, sub_neg_eq_add]

end Surprise5

end Papers.arxiv_2205_04084
