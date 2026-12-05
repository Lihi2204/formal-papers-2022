module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Two-Dimensional Fourier Smoothing Estimate

This module defines the two-dimensional characteristic function `ProbabilityTheory.charFun2` and
open centered square `ProbabilityTheory.openBox2` on `EuclideanSpace ℝ (Fin 2)`, exhibits a
counterexample to the literal statement of Lemma 8 of `arXiv:2212.01411` without a multiplicative
constant on the right-hand side, and proves the repaired Fourier smoothing inequality with an
explicit universal constant via a compactly supported two-dimensional Jackson-type smoothing kernel.

## Main declarations

* `ProbabilityTheory.charFun2`, `ProbabilityTheory.charFun2_def`,
  `ProbabilityTheory.charFun2_dirac`, `ProbabilityTheory.norm_charFun2_le_one`,
  `ProbabilityTheory.charFun2_map`: two-dimensional characteristic function on
  `EuclideanSpace ℝ (Fin 2)` and its basic API.
* `ProbabilityTheory.openBox2`, `ProbabilityTheory.openBox2_def`,
  `ProbabilityTheory.mem_openBox2`, `ProbabilityTheory.measurableSet_openBox2`: open centered
  square `(-R, R)²` in `EuclideanSpace ℝ (Fin 2)`.
* `ProbabilityTheory.exists_counterexample_fourierEstimate_without_const`: explicit counterexample
  showing that the literal inequality without the multiplicative constant `c` fails.
* `ProbabilityTheory.exists_const_abs_integral_sub_integral_le_fourier`: repaired Fourier smoothing
  bound with a universal constant `c > 0`.

## Source correspondence

Corresponds to `Selberg_Multivariate_Rate_of_Convergence.tex`
(`arXiv:2212.01411`):
* :
  `ProbabilityTheory.exists_counterexample_fourierEstimate_without_const` (refutation of the
  literal display without the multiplicative constant `c`) and
  `ProbabilityTheory.exists_const_abs_integral_sub_integral_le_fourier` (repaired inequality with
  an explicit universal constant `c > 0`).

## Formalization Notes

In  of `arXiv:2212.01411`, the text introduces "There exists constant
`c > 0` such that ...", but the displayed inequality omits the factor `c` on the right-hand side.
`ProbabilityTheory.exists_counterexample_fourierEstimate_without_const` shows that the literal
display without `c` fails, while
`ProbabilityTheory.exists_const_abs_integral_sub_integral_le_fourier` proves the repaired bound
with the universal constant `c > 0` restored.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2212_01411

namespace ProbabilityTheory

/-! ### 1. Characteristic Function and Centered Open Square on `ℝ²` -/

/-- Two-dimensional characteristic function of a measure `μ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def charFun2 (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ x, Complex.exp (Complex.I * ((ξ 0 * x 0 + ξ 1 * x 1 : ℝ) : ℂ)) ∂μ

/-- Unfolding equation for `ProbabilityTheory.charFun2`. -/
theorem charFun2_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun2 μ ξ =
      ∫ x, Complex.exp (Complex.I * ((ξ 0 * x 0 + ξ 1 * x 1 : ℝ) : ℂ)) ∂μ :=
  rfl

/-- Evaluation of `charFun2` on a Dirac measure. -/
@[simp, grind =]
theorem charFun2_dirac (a ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun2 (Measure.dirac a) ξ =
      Complex.exp (Complex.I * ((ξ 0 * a 0 + ξ 1 * a 1 : ℝ) : ℂ)) := by
  rw [charFun2_def, integral_dirac]

/-- Every probability measure has characteristic function bounded in norm by `1`. -/
theorem norm_charFun2_le_one (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (ξ : EuclideanSpace ℝ (Fin 2)) : ‖charFun2 μ ξ‖ ≤ 1 := by
  rw [charFun2_def]
  calc ‖∫ x, Complex.exp (Complex.I * ((ξ 0 * x 0 + ξ 1 * x 1 : ℝ) : ℂ)) ∂μ‖
      ≤ ∫ x, ‖Complex.exp (Complex.I * ((ξ 0 * x 0 + ξ 1 * x 1 : ℝ) : ℂ))‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ _x, (1 : ℝ) ∂μ := by simp only [Complex.norm_exp_I_mul_ofReal]
    _ = 1 := by simp

/-- Pushforward formula for `charFun2` along an a.e.-measurable map. -/
theorem charFun2_map {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → EuclideanSpace ℝ (Fin 2)} (hφ : AEMeasurable φ μ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun2 (μ.map φ) ξ =
      ∫ ω, Complex.exp (Complex.I * ((ξ 0 * (φ ω) 0 + ξ 1 * (φ ω) 1 : ℝ) : ℂ)) ∂μ := by
  rw [charFun2_def]
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  exact integral_map hφ (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    Complex.exp (Complex.I * ((ξ 0 * x 0 + ξ 1 * x 1 : ℝ) : ℂ))).aestronglyMeasurable

/-- Open centered square `(-R, R)²` in `EuclideanSpace ℝ (Fin 2)`. -/
def openBox2 (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x | |x 0| < R ∧ |x 1| < R }

/-- Unfolding equation for `ProbabilityTheory.openBox2`. -/
theorem openBox2_def (R : ℝ) :
    openBox2 R = { x : EuclideanSpace ℝ (Fin 2) | |x 0| < R ∧ |x 1| < R } :=
  rfl

/-- Membership characterization for `ProbabilityTheory.openBox2`. -/
@[simp, grind =]
theorem mem_openBox2 {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openBox2 R ↔ |x 0| < R ∧ |x 1| < R :=
  Iff.rfl

/-- `openBox2 R` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openBox2 (R : ℝ) : IsOpen (openBox2 R) :=
  (isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 1).abs continuous_const)

/-- `openBox2 R` is measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_openBox2 (R : ℝ) : MeasurableSet (openBox2 R) :=
  (isOpen_openBox2 R).measurableSet

/-! ### 2. Counterexample Without Multiplicative Constant -/

private lemma lipschitzWith_clamp_sub_one :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ max (-1 : ℝ) (min 1 (x 0 - 1))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hclamp : ∀ a b : ℝ,
      |max (-1 : ℝ) (min 1 (a - 1)) - max (-1 : ℝ) (min 1 (b - 1))| ≤ |a - b| := fun a b ↦ by
    have h1 := abs_max_sub_max_le_abs (min 1 (a - 1)) (min 1 (b - 1)) (-1 : ℝ)
    rw [max_comm _ (-1 : ℝ), max_comm _ (-1 : ℝ)] at h1
    have h2 : |min (1 : ℝ) (a - 1) - min 1 (b - 1)| ≤ |a - b| := by
      have hm := abs_max_sub_max_le_abs (-(a - 1)) (-(b - 1)) (-1 : ℝ)
      have hmin : ∀ t : ℝ, min (1 : ℝ) t = -max (-t) (-1) := fun t ↦ by
        rcases le_total (1 : ℝ) t with h | h
        · rw [min_eq_left h, max_eq_right (by linarith), neg_neg]
        · rw [min_eq_right h, max_eq_left (by linarith), neg_neg]
      rw [hmin (a - 1), hmin (b - 1), neg_sub_neg, abs_sub_comm]
      have hneg : |-(a - 1) - -(b - 1)| = |a - b| := by
        rw [show -(a - 1) - -(b - 1) = -(a - b) by ring, abs_neg]
      linarith
    linarith
  have h4 : |x 0 - y 0| ≤ dist x y := by
    rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  exact (hclamp (x 0) (y 0)).trans h4

/-- Counterexample showing that the literal display of  without the
multiplicative constant `c > 0` on the right-hand side is false: taking two Dirac measures at
`(0, 0)` and `(3, 0)`, the `1`-Lipschitz bounded test function `x ↦ max (-1) (min 1 (x₀ - 1))`,
`R = 1 / 1000`, and `F = 100` yields a right-hand side at most `1.03`, whereas the difference of
expectations equals `2`. -/
theorem exists_counterexample_fourierEstimate_without_const :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ),
        LipschitzWith 1 f ∧ (∀ x, |f x| ≤ 1) ∧
        ∃ (R F : ℝ), 0 < R ∧ 0 < F ∧
          1 / F + (1 : ℝ) * ((R * F) ^ 2 *
            (sSup { r : ℝ | ∃ ξ ∈ openBox2 F, r = ‖charFun2 μ ξ - charFun2 ν ξ‖ }) +
            (μ (openBox2 R)ᶜ).toReal + (ν (openBox2 R)ᶜ).toReal) <
          |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max (-1 : ℝ) (min 1 (x 0 - 1))
  refine ⟨Measure.dirac a, Measure.dirac b, inferInstance, inferInstance, f,
    lipschitzWith_clamp_sub_one, ?_, 1 / 1000, 100, by norm_num, by norm_num, ?_⟩
  · intro x; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · have hfa : f a = -1 := by simp [f, a]
    have hfb : f b = 1 := by simp only [f, b]; norm_num
    have hint : |∫ x, f x ∂Measure.dirac a - ∫ x, f x ∂Measure.dirac b| = 2 := by
      rw [integral_dirac, integral_dirac, hfa, hfb]; norm_num
    have hμ_compl : (Measure.dirac a (openBox2 (1 / 1000))ᶜ).toReal = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_openBox2 _).compl]
      have hnot : a ∉ (openBox2 (1 / 1000))ᶜ := by simp [openBox2, a]
      rw [Set.indicator_of_notMem hnot]; simp
    have hν_compl : (Measure.dirac b (openBox2 (1 / 1000))ᶜ).toReal ≤ 1 := by
      have hle : Measure.dirac b (openBox2 (1 / 1000))ᶜ ≤ 1 := by
        simpa [measure_univ] using
          (measure_mono (μ := Measure.dirac b) (Set.subset_univ (openBox2 (1 / 1000))ᶜ))
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    let S : Set ℝ :=
      { r : ℝ | ∃ ξ ∈ openBox2 100,
        r = ‖charFun2 (Measure.dirac a) ξ - charFun2 (Measure.dirac b) ξ‖ }
    have hS_le : sSup S ≤ 2 := by
      refine csSup_le ⟨_, 0, by simp [openBox2], rfl⟩ ?_
      rintro r ⟨ξ, _, rfl⟩
      calc ‖charFun2 (Measure.dirac a) ξ - charFun2 (Measure.dirac b) ξ‖
          ≤ ‖charFun2 (Measure.dirac a) ξ‖ + ‖charFun2 (Measure.dirac b) ξ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_charFun2_le_one _ _) (norm_charFun2_le_one _ _)
        _ = 2 := by norm_num
    rw [hint, hμ_compl]
    change 1 / (100 : ℝ) + (1 : ℝ) * ((1 / 1000 * 100) ^ 2 * sSup S + 0 +
      (Measure.dirac b (openBox2 (1 / 1000))ᶜ).toReal) < 2
    nlinarith

/-! ### 3. One-Dimensional Jackson Smoothing Kernel -/

private noncomputable def triKernel (t : ℝ) : ℝ := max 0 (1 - 2 * |t|)
private noncomputable def jacksonWeight (ξ : ℝ) : ℝ :=
  ∫ t in (-1 / 2 : ℝ)..(1 / 2), triKernel t * triKernel (ξ - t)
private noncomputable def jacksonRaw (u : ℝ) : ℝ := (1 / 4 : ℝ) * Real.sinc (u / 4) ^ 4

private lemma continuous_triKernel : Continuous triKernel := by unfold triKernel; fun_prop
private lemma triKernel_nonneg (t : ℝ) : 0 ≤ triKernel t := le_max_left _ _
private lemma triKernel_le_one (t : ℝ) : triKernel t ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg t])
private lemma triKernel_eq_zero_of_abs_ge_half {t : ℝ} (ht : 1 / 2 ≤ |t|) : triKernel t = 0 :=
  max_eq_left (by linarith)
private lemma triKernel_neg (t : ℝ) : triKernel (-t) = triKernel t := by simp [triKernel]

private lemma intervalIntegral_triKernel_cos (u : ℝ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), triKernel t * Real.cos (t * u) =
      (1 / 2 : ℝ) * Real.sinc (u / 4) ^ 2 := by
  have hcont : Continuous (fun t : ℝ ↦ triKernel t * Real.cos (t * u)) :=
    continuous_triKernel.mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1 / 2) 0) (hcont.intervalIntegrable 0 (1 / 2))]
  have hsymm : (∫ t in (-1 / 2 : ℝ)..0, triKernel t * Real.cos (t * u)) =
      ∫ t in (0 : ℝ)..(1 / 2), triKernel t * Real.cos (t * u) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ ↦ triKernel t * Real.cos (t * u)) (a := (0 : ℝ)) (b := 1 / 2)
    have heq : (fun t : ℝ ↦ triKernel (-t) * Real.cos (-t * u)) =
        fun t : ℝ ↦ triKernel t * Real.cos (t * u) := by
      ext t; rw [triKernel_neg, neg_mul, Real.cos_neg]
    rw [heq, neg_zero] at h; simpa [neg_div] using h.symm
  rw [hsymm, ← two_mul]
  have hpos : ∫ t in (0 : ℝ)..(1 / 2), triKernel t * Real.cos (t * u) =
      ∫ t in (0 : ℝ)..(1 / 2), (1 - 2 * t) * Real.cos (t * u) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    rw [show triKernel t = 1 - 2 * t by
      unfold triKernel; rw [abs_of_nonneg ht.1]; exact max_eq_right (by linarith [ht.2])]
  rw [hpos]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - 2 * t) * Real.cos (t * u)) volume 0 (1 / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2)
  rcases eq_or_ne u 0 with rfl | hu
  · have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun s : ℝ ↦ s - s ^ 2) ((1 - 2 * t) * Real.cos (t * 0)) t := fun t _ ↦ by
      convert (hasDerivAt_id' t).sub ((hasDerivAt_id' t).pow 2) using 1
      simp only [mul_zero, Real.cos_zero, mul_one, Nat.cast_ofNat]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; norm_num
  · let F : ℝ → ℝ := fun s ↦ (1 - 2 * s) * (Real.sin (s * u) / u) - 2 * Real.cos (s * u) / u ^ 2
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt F ((1 - 2 * t) * Real.cos (t * u)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (0 - 2 * 1) t :=
        (hasDerivAt_const t 1).sub ((hasDerivAt_id' t).const_mul 2)
      have h2 := (((hasDerivAt_id' t).mul_const u).sin).div_const u
      have h3 := ((((hasDerivAt_id' t).mul_const u).cos).const_mul 2).div_const (u ^ 2)
      convert (h1.mul h2).sub h3 using 1; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hcos : 1 - Real.cos (u / 2) = 2 * Real.sin (u / 4) ^ 2 := by
      rw [show u / 2 = 2 * (u / 4) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    rw [Real.sinc_of_ne_zero (div_ne_zero hu (by norm_num))]
    simp only [F, zero_mul, Real.sin_zero, zero_div, mul_zero, sub_zero, Real.cos_zero, mul_one]
    rw [show (1 / 2 : ℝ) * u = u / 2 by ring,
      show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, zero_mul,
      show 2 * (0 - 2 * Real.cos (u / 2) / u ^ 2 - (0 - 2 / u ^ 2)) =
        4 * (1 - Real.cos (u / 2)) / u ^ 2 by ring, hcos]
    field_simp; ring

private lemma intervalIntegral_triKernel_sin (u : ℝ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), triKernel t * Real.sin (t * u) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (f := fun t : ℝ ↦ triKernel t * Real.sin (t * u)) (a := (-1 / 2 : ℝ)) (b := 1 / 2)
  have heq : (fun t : ℝ ↦ triKernel (-t) * Real.sin (-t * u)) =
      fun t : ℝ ↦ -(triKernel t * Real.sin (t * u)) := by
    ext t; rw [triKernel_neg, neg_mul, Real.sin_neg, mul_neg]
  rw [heq, intervalIntegral.integral_neg, neg_div, neg_neg] at h
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]; linarith

private lemma intervalIntegral_triKernel_cexp (u : ℝ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2),
        (triKernel t : ℂ) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) =
      (((1 / 2 : ℝ) * Real.sinc (u / 4) ^ 2 : ℝ) : ℂ) := by
  have hcexp : ∀ t : ℝ, (triKernel t : ℂ) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) =
      ((triKernel t * Real.cos (t * u) : ℝ) : ℂ) +
        ((triKernel t * Real.sin (t * u) : ℝ) : ℂ) * Complex.I := fun t ↦ by
    rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
  simp_rw [hcexp]
  have hc : IntervalIntegrable (fun t : ℝ ↦ ((triKernel t * Real.cos (t * u) : ℝ) : ℂ))
      volume (-1 / 2) (1 / 2) :=
    (Complex.continuous_ofReal.comp
      (continuous_triKernel.mul (by fun_prop))).intervalIntegrable _ _
  have hs : IntervalIntegrable
      (fun t : ℝ ↦ ((triKernel t * Real.sin (t * u) : ℝ) : ℂ) * Complex.I)
      volume (-1 / 2) (1 / 2) :=
    ((Complex.continuous_ofReal.comp
      (continuous_triKernel.mul (by fun_prop))).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral_triKernel_cos, intervalIntegral_triKernel_sin]
  simp

private lemma jacksonWeight_nonneg (ξ : ℝ) : 0 ≤ jacksonWeight ξ :=
  intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
    mul_nonneg (triKernel_nonneg t) (triKernel_nonneg (ξ - t))

private lemma jacksonWeight_le_one (ξ : ℝ) : jacksonWeight ξ ≤ 1 := by
  have hle : jacksonWeight ξ ≤ ∫ _t in (-1 / 2 : ℝ)..(1 / 2), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const fun t _ ↦ ?_
    · exact (continuous_triKernel.mul
        (continuous_triKernel.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    · nlinarith [triKernel_le_one t, triKernel_le_one (ξ - t), triKernel_nonneg t]
  exact hle.trans_eq (by simp; norm_num)

private lemma continuous_jacksonWeight : Continuous jacksonWeight := by
  refine continuous_iff_continuousAt.mpr fun ξ₀ ↦
    intervalIntegral.continuousAt_of_dominated_interval
      (F := fun ξ t ↦ triKernel t * triKernel (ξ - t)) (bound := fun _ ↦ (1 : ℝ))
      (a := -1 / 2) (b := 1 / 2) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun ξ ↦
      (continuous_triKernel.mul
        (continuous_triKernel.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ ↦ ae_of_all _ fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (triKernel_nonneg _) (triKernel_nonneg _))]
      nlinarith [triKernel_le_one t, triKernel_le_one (ξ - t), triKernel_nonneg t]
  · exact ae_of_all _ fun t _ ↦
      (continuous_const.mul
        (continuous_triKernel.comp (continuous_id.sub continuous_const))).continuousAt

private lemma intervalIntegral_jacksonWeight_cexp (u : ℝ) :
    ∫ ξ in (-1 : ℝ)..1,
        (jacksonWeight ξ : ℂ) * Complex.exp (Complex.I * ((ξ * u : ℝ) : ℂ)) =
      (jacksonRaw u : ℂ) := by
  let I : Set ℝ := Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  let J : Set ℝ := Set.Ioc (-1 : ℝ) 1
  have hμI : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I]⟩
  have hμJ : IsFiniteMeasure (volume.restrict J) := ⟨by simp [J]⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hinner : ∀ ξ : ℝ, (jacksonWeight ξ : ℂ) * Complex.exp (Complex.I * ((ξ * u : ℝ) : ℂ)) =
      ∫ t in I, ((triKernel t * triKernel (ξ - t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ξ * u : ℝ) : ℂ)) := fun ξ ↦ by
    unfold jacksonWeight
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      ← integral_complex_ofReal, ← integral_mul_const]
  simp_rw [hinner]
  let F : ℝ → ℝ → ℂ := fun ξ t ↦
    ((triKernel t * triKernel (ξ - t) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ξ * u : ℝ) : ℂ))
  have hF_cont : Continuous (Function.uncurry F) :=
    (Complex.continuous_ofReal.comp ((continuous_triKernel.comp continuous_snd).mul
      (continuous_triKernel.comp (continuous_fst.sub continuous_snd)))).mul (by fun_prop)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict J).prod (volume.restrict I)) := by
    refine Integrable.of_bound hF_cont.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one, abs_of_nonneg (triKernel_nonneg _)]
    nlinarith [triKernel_le_one p.2, triKernel_le_one (p.1 - p.2), triKernel_nonneg p.2]
  change ∫ ξ in J, ∫ t in I, F ξ t = (jacksonRaw u : ℂ)
  rw [integral_integral_swap hF_int]
  have houter : ∀ t ∈ I, (∫ ξ in J, F ξ t) =
      (triKernel t : ℂ) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        (((1 / 2 : ℝ) * Real.sinc (u / 4) ^ 2 : ℝ) : ℂ) := by
    intro t ht
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let g : ℝ → ℂ := fun s ↦ ((triKernel t * triKernel s : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((s + t) * u : ℝ) : ℂ))
    have hshift := intervalIntegral.integral_comp_add_right (f := g) (a := -1) (b := 1) (-t)
    rw [show (fun ξ : ℝ ↦ g (ξ + -t)) = fun ξ : ℝ ↦ F ξ t by
      ext ξ; simp [g, F, sub_eq_add_neg]] at hshift
    rw [hshift]
    have hg_cont : Continuous g :=
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_triKernel)).mul (by fun_prop)
    have h1 : ∫ s in (-1 + -t)..(-1 / 2), g s = 0 := by
      trans ∫ _s in (-1 + -t)..(-1 / 2), (0 : ℂ)
      · refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by linarith [ht.1, ht.2] : -1 + -t ≤ -1 / 2)] at hs
        have habs : 1 / 2 ≤ |s| := by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2]
        simp [g, triKernel_eq_zero_of_abs_ge_half habs]
      · simp
    have h2 : ∫ s in (1 / 2 : ℝ)..(1 + -t), g s = 0 := by
      trans ∫ _s in (1 / 2 : ℝ)..(1 + -t), (0 : ℂ)
      · refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by linarith [ht.1, ht.2] : (1 / 2 : ℝ) ≤ 1 + -t)] at hs
        have habs : 1 / 2 ≤ |s| := by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1
        simp [g, triKernel_eq_zero_of_abs_ge_half habs]
      · simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (-1 + -t) (1 / 2))
        (hg_cont.intervalIntegrable (1 / 2) (1 + -t)),
      ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (-1 + -t) (-1 / 2))
        (hg_cont.intervalIntegrable (-1 / 2) (1 / 2)), h1, h2, zero_add, add_zero]
    have hfactor : ∀ s : ℝ, g s =
        ((triKernel t : ℂ) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))) *
          ((triKernel s : ℂ) * Complex.exp (Complex.I * ((s * u : ℝ) : ℂ))) := fun s ↦ by
      simp only [g]
      have hexp : Complex.exp (Complex.I * (((s + t) * u : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((s * u : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; push_cast; ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_triKernel_cexp]
  rw [setIntegral_congr_fun measurableSet_Ioc houter, integral_mul_const,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    intervalIntegral_triKernel_cexp]
  unfold jacksonRaw; push_cast; ring

private lemma jacksonRaw_nonneg (u : ℝ) : 0 ≤ jacksonRaw u := by unfold jacksonRaw; positivity
private lemma continuous_jacksonRaw : Continuous jacksonRaw :=
  continuous_const.mul ((Real.continuous_sinc.comp (continuous_id.div_const 4)).pow 4)

private lemma jacksonRaw_le_bound (u : ℝ) : jacksonRaw u ≤ 256 / (1 + u ^ 2) ^ 2 := by
  by_cases hu : |u| ≤ 1
  · have hsq : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have hsc : Real.sinc (u / 4) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [Real.abs_sinc_le_one (u / 4), abs_nonneg (Real.sinc (u / 4))]
    have hq : jacksonRaw u ≤ 1 / 4 := by
      unfold jacksonRaw; nlinarith [sq_nonneg (Real.sinc (u / 4))]
    exact hq.trans (by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg u])
  · push Not at hu
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hu; linarith
    have hsinc : |Real.sinc (u / 4)| ≤ 4 / |u| := by
      rw [Real.sinc_of_ne_zero (div_ne_zero hu0 (by norm_num)), abs_div, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), div_div_eq_mul_div]
      gcongr; linarith [Real.abs_sin_le_one (u / 4)]
    have hpow : Real.sinc (u / 4) ^ 4 ≤ 256 / u ^ 4 := by
      have habs := pow_le_pow_left₀ (abs_nonneg _) hsinc 4
      have h1 : Real.sinc (u / 4) ^ 4 = |Real.sinc (u / 4)| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      have h2 : (4 / |u|) ^ 4 = 256 / u ^ 4 := by
        rw [div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (|u|), sq_abs, ← pow_mul]; norm_num
      linarith
    have hu2 : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have hden : (1 + u ^ 2) ^ 2 ≤ 4 * u ^ 4 := by nlinarith [sq_nonneg u]
    have hraw : jacksonRaw u ≤ 64 / u ^ 4 := by
      unfold jacksonRaw
      calc (1 / 4 : ℝ) * Real.sinc (u / 4) ^ 4 ≤ (1 / 4 : ℝ) * (256 / u ^ 4) := by gcongr
        _ = 64 / u ^ 4 := by ring
    exact hraw.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)

private lemma integrable_jacksonRaw : Integrable jacksonRaw := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 256)
    continuous_jacksonRaw.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (jacksonRaw_nonneg u)]
  have h1 : (1 + u ^ 2) ≤ (1 + u ^ 2) ^ 2 := by nlinarith [sq_nonneg u]
  exact (jacksonRaw_le_bound u).trans (by rw [div_eq_mul_inv]; gcongr)

private lemma integrable_abs_mul_jacksonRaw : Integrable (fun u : ℝ ↦ |u| * jacksonRaw u) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 256)
    (continuous_abs.mul continuous_jacksonRaw).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg u) (jacksonRaw_nonneg u))]
  have h1 : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  refine (mul_le_mul_of_nonneg_left (jacksonRaw_le_bound u) (abs_nonneg u)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity),
    show 256 * (1 + u ^ 2)⁻¹ * (1 + u ^ 2) ^ 2 = 256 * (1 + u ^ 2) by field_simp]
  linarith

private noncomputable def jacksonMass : ℝ := ∫ u : ℝ, jacksonRaw u

private lemma jacksonMass_pos : 0 < jacksonMass :=
  integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
    continuous_jacksonRaw integrable_jacksonRaw jacksonRaw_nonneg (by simp [jacksonRaw])

private noncomputable def jacksonKernel1 (u : ℝ) : ℝ := jacksonMass⁻¹ * jacksonRaw u
private noncomputable def jacksonMoment1 : ℝ := ∫ u : ℝ, |u| * jacksonKernel1 u

private lemma jacksonKernel1_nonneg (u : ℝ) : 0 ≤ jacksonKernel1 u :=
  mul_nonneg (inv_nonneg.mpr jacksonMass_pos.le) (jacksonRaw_nonneg u)
private lemma continuous_jacksonKernel1 : Continuous jacksonKernel1 :=
  continuous_const.mul continuous_jacksonRaw
private lemma integrable_jacksonKernel1 : Integrable jacksonKernel1 :=
  integrable_jacksonRaw.const_mul jacksonMass⁻¹
private lemma integral_jacksonKernel1 : ∫ u : ℝ, jacksonKernel1 u = 1 := by
  unfold jacksonKernel1; rw [integral_const_mul]; exact inv_mul_cancel₀ jacksonMass_pos.ne'
private lemma integrable_abs_mul_jacksonKernel1 :
    Integrable (fun u : ℝ ↦ |u| * jacksonKernel1 u) := by
  rw [show (fun u : ℝ ↦ |u| * jacksonKernel1 u) =
    fun u : ℝ ↦ jacksonMass⁻¹ * (|u| * jacksonRaw u) by ext u; unfold jacksonKernel1; ring]
  exact integrable_abs_mul_jacksonRaw.const_mul jacksonMass⁻¹
private lemma jacksonMoment1_nonneg : 0 ≤ jacksonMoment1 :=
  integral_nonneg fun u ↦ mul_nonneg (abs_nonneg u) (jacksonKernel1_nonneg u)

private lemma jacksonKernel1_eq_fourier (u : ℝ) :
    (jacksonKernel1 u : ℂ) = (jacksonMass⁻¹ : ℂ) *
      ∫ ξ in Set.Ioo (-1 : ℝ) 1,
        (jacksonWeight ξ : ℂ) * Complex.exp (Complex.I * ((ξ * u : ℝ) : ℂ)) := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral_jacksonWeight_cexp]
  unfold jacksonKernel1; push_cast; rfl

/-! ### 4. Two-Dimensional Cutoff and Convolution Estimates -/

private noncomputable def cutoff1 (R u : ℝ) : ℝ := max 0 (min 1 (4 - 2 * |u| / R))
private noncomputable def cutoff2 (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cutoff1 R (x 0) * cutoff1 R (x 1)
private noncomputable def mkE2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]
private noncomputable def truncShift (f : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (f x - f 0) * cutoff2 R x
private noncomputable def smoothTrunc (f : EuclideanSpace ℝ (Fin 2) → ℝ) (R F : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ u : ℝ, ∫ v : ℝ,
    truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) * jacksonKernel1 u * jacksonKernel1 v

@[simp] private lemma mkE2_zero (u v : ℝ) : mkE2 u v 0 = u := rfl
@[simp] private lemma mkE2_one (u v : ℝ) : mkE2 u v 1 = v := rfl

private lemma cutoff1_nonneg (R u : ℝ) : 0 ≤ cutoff1 R u := le_max_left _ _
private lemma cutoff1_le_one (R u : ℝ) : cutoff1 R u ≤ 1 := max_le zero_le_one (min_le_left _ _)
private lemma cutoff1_eq_one {R u : ℝ} (hR : 0 < R) (hu : |u| ≤ 3 / 2 * R) :
    cutoff1 R u = 1 := by
  have h1 : 1 ≤ 4 - 2 * |u| / R := by
    have : 2 * |u| / R ≤ 3 := (div_le_iff₀ hR).mpr (by linarith); linarith
  unfold cutoff1; rw [min_eq_left h1, max_eq_right zero_le_one]
private lemma cutoff1_eq_zero {R u : ℝ} (hR : 0 < R) (hu : 2 * R ≤ |u|) :
    cutoff1 R u = 0 := by
  have h1 : 4 - 2 * |u| / R ≤ 0 := by
    have : 4 ≤ 2 * |u| / R := (le_div_iff₀ hR).mpr (by linarith); linarith
  unfold cutoff1; rw [min_eq_right (by linarith), max_eq_left h1]

private lemma cutoff2_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ cutoff2 R x :=
  mul_nonneg (cutoff1_nonneg _ _) (cutoff1_nonneg _ _)
private lemma cutoff2_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : cutoff2 R x ≤ 1 := by
  unfold cutoff2
  nlinarith [cutoff1_le_one R (x 0), cutoff1_le_one R (x 1), cutoff1_nonneg R (x 0)]
private lemma continuous_truncShift {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) (R : ℝ) :
    Continuous (truncShift f R) := by
  have hc1 : Continuous (cutoff1 R) := by unfold cutoff1; fun_prop
  exact (hf.sub continuous_const).mul
    ((hc1.comp (PiLp.continuous_apply 2 _ 0)).mul (hc1.comp (PiLp.continuous_apply 2 _ 1)))
private lemma continuous_mkE2 : Continuous (fun p : ℝ × ℝ ↦ mkE2 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

private lemma norm_euclidean2_le_abs_add (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ Real.sqrt ((|x 0| + |x 1|) ^ 2) := by
    apply Real.sqrt_le_sqrt; simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  simpa [Real.sqrt_sq (add_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)))] using hsq

private lemma truncShift_eq_sub_of_mem_openBox2 {f : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openBox2 R) :
    truncShift f R x = f x - f 0 := by
  unfold truncShift cutoff2
  rw [cutoff1_eq_one hR (by linarith [hx.1]), cutoff1_eq_one hR (by linarith [hx.2]),
    mul_one, mul_one]

private lemma truncShift_eq_zero_of_outside {f : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)} (hx : 2 * R ≤ |x 0| ∨ 2 * R ≤ |x 1|) :
    truncShift f R x = 0 := by
  unfold truncShift cutoff2
  rcases hx with h0 | h1
  · rw [cutoff1_eq_zero hR h0, zero_mul, mul_zero]
  · rw [cutoff1_eq_zero hR h1, mul_zero, mul_zero]

private lemma abs_truncShift_le_two_mul {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    |truncShift f R x| ≤ 2 * M := by
  unfold truncShift
  rw [abs_mul, abs_of_nonneg (cutoff2_nonneg R x)]
  have h1 : |f x - f 0| ≤ 2 * M := by
    calc |f x - f 0| ≤ |f x| + |f 0| := abs_sub _ _
      _ ≤ M + M := add_le_add (hfM x) (hfM 0)
      _ = 2 * M := by ring
  exact (mul_le_mul_of_nonneg_right h1 (cutoff2_nonneg R x)).trans
    (mul_le_of_le_one_right (by linarith) (cutoff2_le_one R x))

private lemma norm_truncShift_mul_kernel_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    ‖truncShift f R x * jacksonKernel1 u * jacksonKernel1 v‖ ≤
      2 * M * jacksonKernel1 u * jacksonKernel1 v := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (jacksonKernel1_nonneg u),
    abs_of_nonneg (jacksonKernel1_nonneg v)]
  have h1 := abs_truncShift_le_two_mul (R := R) hM hfM x
  have h2 := jacksonKernel1_nonneg u; have h3 := jacksonKernel1_nonneg v; gcongr

private lemma abs_truncShift_sub_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hR : 0 < R) (hfL : LipschitzWith 1 f)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openBox2 R) (u v : ℝ) :
    |truncShift f R x - truncShift f R (mkE2 (x 0 - u) (x 1 - v))| ≤ 17 * (|u| + |v|) := by
  let y : EuclideanSpace ℝ (Fin 2) := mkE2 (x 0 - u) (x 1 - v)
  have hxy : x - y = mkE2 u v := by ext i; fin_cases i <;> simp [y]
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |f a - f b| ≤ ‖a - b‖ := fun a b ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hfL.dist_le_mul a b
  have hfx : |f x - f 0| ≤ 2 * R := by
    calc |f x - f 0| ≤ ‖x - 0‖ := hlip x 0
      _ = ‖x‖ := by simp
      _ ≤ |x 0| + |x 1| := norm_euclidean2_le_abs_add x
      _ ≤ 2 * R := by linarith [hx.1, hx.2]
  by_cases huv : |u| + |v| ≤ R / 2
  · have hy0 : |y 0| ≤ 3 / 2 * R := by
      simp only [y, mkE2_zero]; linarith [abs_sub (x 0) u, hx.1, abs_nonneg v]
    have hy1 : |y 1| ≤ 3 / 2 * R := by
      simp only [y, mkE2_one]; linarith [abs_sub (x 1) v, hx.2, abs_nonneg u]
    rw [truncShift_eq_sub_of_mem_openBox2 hR hx]
    change |(f x - f 0) - (f y - f 0) * (cutoff1 R (y 0) * cutoff1 R (y 1))| ≤ 17 * (|u| + |v|)
    rw [cutoff1_eq_one hR hy0, cutoff1_eq_one hR hy1, mul_one, mul_one,
      show (f x - f 0) - (f y - f 0) = f x - f y by ring]
    calc |f x - f y| ≤ ‖x - y‖ := hlip x y
      _ = ‖mkE2 u v‖ := by rw [hxy]
      _ ≤ |u| + |v| := by simpa using norm_euclidean2_le_abs_add (mkE2 u v)
      _ ≤ 17 * (|u| + |v|) := by linarith [abs_nonneg u, abs_nonneg v]
  · push Not at huv
    have hts_y : |truncShift f R y| ≤ 4 * R := by
      by_cases hybox : 2 * R ≤ |y 0| ∨ 2 * R ≤ |y 1|
      · rw [truncShift_eq_zero_of_outside hR hybox, abs_zero]; linarith
      · push Not at hybox; unfold truncShift
        rw [abs_mul, abs_of_nonneg (cutoff2_nonneg R y)]
        have hy0 : |f y - f 0| ≤ 4 * R := by
          calc |f y - f 0| ≤ ‖y - 0‖ := hlip y 0
            _ = ‖y‖ := by simp
            _ ≤ |y 0| + |y 1| := norm_euclidean2_le_abs_add y
            _ ≤ 4 * R := by linarith [hybox.1, hybox.2]
        exact (mul_le_of_le_one_right (abs_nonneg _) (cutoff2_le_one R y)).trans hy0
    rw [truncShift_eq_sub_of_mem_openBox2 hR hx]
    linarith [abs_sub (f x - f 0) (truncShift f R y)]

private lemma integrable_smoothTrunc_prod {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hf : Continuous f) (hfM : ∀ x, |f x| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun p : ℝ × ℝ ↦
      truncShift f R (mkE2 (x 0 - p.1 / F) (x 1 - p.2 / F)) *
        jacksonKernel1 p.1 * jacksonKernel1 p.2) (volume.prod volume) := by
  have hprod_cont : Continuous (fun p : ℝ × ℝ ↦
      truncShift f R (mkE2 (x 0 - p.1 / F) (x 1 - p.2 / F)) *
        jacksonKernel1 p.1 * jacksonKernel1 p.2) :=
    (((continuous_truncShift hf R).comp (continuous_mkE2.comp
      ((continuous_const.sub (continuous_fst.div_const F)).prodMk
        (continuous_const.sub (continuous_snd.div_const F))))).mul
      (continuous_jacksonKernel1.comp continuous_fst)).mul
      (continuous_jacksonKernel1.comp continuous_snd)
  exact Integrable.mono'
    ((integrable_jacksonKernel1.const_mul (2 * M)).mul_prod integrable_jacksonKernel1)
    hprod_cont.aestronglyMeasurable
    (ae_of_all _ fun p ↦ norm_truncShift_mul_kernel_le hM hfM _ p.1 p.2)

private lemma norm_inner_smoothTrunc_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    ‖∫ v : ℝ, truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) *
        jacksonKernel1 u * jacksonKernel1 v‖ ≤ 2 * M * jacksonKernel1 u := by
  calc ‖∫ v : ℝ, truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) *
          jacksonKernel1 u * jacksonKernel1 v‖
      ≤ ∫ v : ℝ, (2 * M * jacksonKernel1 u) * jacksonKernel1 v :=
        norm_integral_le_of_norm_le (integrable_jacksonKernel1.const_mul _)
          (ae_of_all _ fun v ↦ norm_truncShift_mul_kernel_le hM hfM _ u v)
    _ = 2 * M * jacksonKernel1 u := by rw [integral_const_mul, integral_jacksonKernel1, mul_one]

private lemma abs_smoothTrunc_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    |smoothTrunc f R F x| ≤ 2 * M := by
  unfold smoothTrunc
  calc |∫ u : ℝ, ∫ v : ℝ, truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) *
        jacksonKernel1 u * jacksonKernel1 v|
      = ‖∫ u : ℝ, ∫ v : ℝ, truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) *
          jacksonKernel1 u * jacksonKernel1 v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : ℝ, 2 * M * jacksonKernel1 u :=
        norm_integral_le_of_norm_le (integrable_jacksonKernel1.const_mul _)
          (ae_of_all _ fun u ↦ norm_inner_smoothTrunc_le hM hfM x u)
    _ = 2 * M := by rw [integral_const_mul, integral_jacksonKernel1, mul_one]

private lemma continuous_smoothTrunc {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hf : Continuous f) (hfM : ∀ x, |f x| ≤ M) :
    Continuous (smoothTrunc f R F) := by
  have hcont_ts := continuous_truncShift hf R
  unfold smoothTrunc
  have hinner_cont : ∀ u : ℝ, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫ v : ℝ, truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) *
        jacksonKernel1 u * jacksonKernel1 v) := fun u ↦
    continuous_of_dominated (bound := fun v ↦ 2 * M * jacksonKernel1 u * jacksonKernel1 v)
      (fun x ↦ (((hcont_ts.comp (continuous_mkE2.comp
        (continuous_const.prodMk (continuous_const.sub (continuous_id.div_const F))))).mul
        continuous_const).mul continuous_jacksonKernel1).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun v ↦ norm_truncShift_mul_kernel_le hM hfM _ u v)
      (integrable_jacksonKernel1.const_mul _)
      (ae_of_all _ fun v ↦ by
        have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - u / F) :=
          (PiLp.continuous_apply 2 _ 0).sub continuous_const
        have hx1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - v / F) :=
          (PiLp.continuous_apply 2 _ 1).sub continuous_const
        exact ((hcont_ts.comp (continuous_mkE2.comp (hx0.prodMk hx1))).mul
          continuous_const).mul continuous_const)
  exact continuous_of_dominated (bound := fun u ↦ 2 * M * jacksonKernel1 u)
    (fun x ↦ (integrable_smoothTrunc_prod (R := R) (F := F)
      hM hf hfM x).integral_prod_left.aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun u ↦ norm_inner_smoothTrunc_le hM hfM x u)
    (integrable_jacksonKernel1.const_mul _) (ae_of_all _ hinner_cont)

private lemma abs_sub_smoothTrunc_le_on_openBox2 {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hfL : LipschitzWith 1 f) (hfM : ∀ x, |f x| ≤ M)
    (hR : 0 < R) (hF : 0 < F) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openBox2 R) :
    |(f x - f 0) - smoothTrunc f R F x| ≤ 34 * jacksonMoment1 / F := by
  have hcont_ts := continuous_truncShift hfL.continuous R
  have hconst_int : (f x - f 0) =
      ∫ u : ℝ, ∫ v : ℝ, truncShift f R x * jacksonKernel1 u * jacksonKernel1 v := by
    rw [truncShift_eq_sub_of_mem_openBox2 hR hx]
    simp_rw [integral_const_mul, integral_jacksonKernel1, mul_one]
    rw [integral_const_mul, integral_jacksonKernel1, mul_one]
  have hint_inner : ∀ u : ℝ, Integrable (fun v : ℝ ↦
      truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) *
        jacksonKernel1 u * jacksonKernel1 v) := fun u ↦
    Integrable.mono' (integrable_jacksonKernel1.const_mul (2 * M * jacksonKernel1 u))
      ((((hcont_ts.comp (continuous_mkE2.comp
        (continuous_const.prodMk (continuous_const.sub (continuous_id.div_const F))))).mul
        continuous_const).mul continuous_jacksonKernel1)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ norm_truncShift_mul_kernel_le hM hfM _ u v)
  have hint_outer1 :
      Integrable (fun u : ℝ ↦ ∫ v : ℝ, truncShift f R x * jacksonKernel1 u * jacksonKernel1 v) := by
    simp_rw [integral_const_mul, integral_jacksonKernel1, mul_one]
    exact integrable_jacksonKernel1.const_mul _
  rw [hconst_int]; unfold smoothTrunc
  rw [← integral_sub hint_outer1
    (integrable_smoothTrunc_prod (R := R) (F := F) hM hfL.continuous hfM x).integral_prod_left]
  have hsub_inner : ∀ u : ℝ,
      (∫ v : ℝ, truncShift f R x * jacksonKernel1 u * jacksonKernel1 v) -
        (∫ v : ℝ, truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) *
          jacksonKernel1 u * jacksonKernel1 v) =
      ∫ v : ℝ, (truncShift f R x - truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F))) *
        jacksonKernel1 u * jacksonKernel1 v := fun u ↦ by
    rw [← integral_sub (integrable_jacksonKernel1.const_mul _) (hint_inner u)]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
  simp_rw [hsub_inner]
  have hbound_u : ∀ u : ℝ,
      ‖∫ v : ℝ, (truncShift f R x - truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F))) *
          jacksonKernel1 u * jacksonKernel1 v‖ ≤
        (17 / F) * (|u| * jacksonKernel1 u + jacksonMoment1 * jacksonKernel1 u) := fun u ↦ by
    have hdom_v := ((integrable_jacksonKernel1.const_mul (|u| * jacksonKernel1 u)).add
      (integrable_abs_mul_jacksonKernel1.const_mul (jacksonKernel1 u))).const_mul (17 / F)
    calc ‖∫ v : ℝ, (truncShift f R x - truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F))) *
            jacksonKernel1 u * jacksonKernel1 v‖
        ≤ ∫ v : ℝ, (17 / F) * (|u| * jacksonKernel1 u * jacksonKernel1 v +
            jacksonKernel1 u * (|v| * jacksonKernel1 v)) := by
          refine norm_integral_le_of_norm_le hdom_v (ae_of_all _ fun v ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (jacksonKernel1_nonneg u),
            abs_of_nonneg (jacksonKernel1_nonneg v)]
          have hts := abs_truncShift_sub_le hR hfL hx (u / F) (v / F)
          rw [abs_div, abs_div, abs_of_pos hF,
            show 17 * (|u| / F + |v| / F) = (17 / F) * (|u| + |v|) by ring] at hts
          have hku := jacksonKernel1_nonneg u; have hkv := jacksonKernel1_nonneg v
          calc |truncShift f R x - truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F))| *
                jacksonKernel1 u * jacksonKernel1 v
              ≤ ((17 / F) * (|u| + |v|)) * jacksonKernel1 u * jacksonKernel1 v := by gcongr
            _ = _ := by ring
      _ = (17 / F) * (|u| * jacksonKernel1 u + jacksonMoment1 * jacksonKernel1 u) := by
          rw [integral_const_mul, integral_add (integrable_jacksonKernel1.const_mul _)
            (integrable_abs_mul_jacksonKernel1.const_mul _),
            integral_const_mul, integral_const_mul, integral_jacksonKernel1]
          unfold jacksonMoment1; ring
  have hdom_u := (integrable_abs_mul_jacksonKernel1.add
    (integrable_jacksonKernel1.const_mul jacksonMoment1)).const_mul (17 / F)
  calc |∫ u : ℝ, ∫ v : ℝ, (truncShift f R x - truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F))) *
        jacksonKernel1 u * jacksonKernel1 v|
      = ‖∫ u : ℝ, ∫ v : ℝ,
          (truncShift f R x - truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F))) *
            jacksonKernel1 u * jacksonKernel1 v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : ℝ, (17 / F) * (|u| * jacksonKernel1 u + jacksonMoment1 * jacksonKernel1 u) :=
        norm_integral_le_of_norm_le hdom_u (ae_of_all _ hbound_u)
    _ = 34 * jacksonMoment1 / F := by
        rw [integral_const_mul, integral_add integrable_abs_mul_jacksonKernel1
          (integrable_jacksonKernel1.const_mul jacksonMoment1),
          integral_const_mul, integral_jacksonKernel1]
        unfold jacksonMoment1; ring

/-! ### 5. Fourier Representation of the Smoothed Integral -/

private lemma integral_change_var_box {F R a : ℝ} (hF : 0 < F) (hR : 0 < R)
    (φ : ℝ → ℝ) (hzero : ∀ y, 2 * R ≤ |y| → φ y = 0) :
    (∫ v : ℝ, φ (a - v / F) * jacksonKernel1 v) =
      F * ∫ y in Set.Ioc (-2 * R) (2 * R), φ y * jacksonKernel1 (F * (a - y)) := by
  have h1 := Measure.integral_comp_mul_left (fun w : ℝ ↦ φ (a - w) * jacksonKernel1 (F * w)) (F⁻¹)
  simp only [abs_of_pos hF, inv_inv, mul_inv_cancel_left₀ hF.ne', smul_eq_mul] at h1
  have h1' : (∫ v : ℝ, φ (a - v / F) * jacksonKernel1 v) =
      F * ∫ w : ℝ, φ (a - w) * jacksonKernel1 (F * w) := by
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; rw [div_eq_inv_mul (a := v)])
  rw [h1']; congr 1
  have h2 := integral_sub_left_eq_self (fun y : ℝ ↦ φ y * jacksonKernel1 (F * (a - y))) volume a
  rw [show (∫ w : ℝ, φ (a - w) * jacksonKernel1 (F * w)) =
      ∫ y : ℝ, φ y * jacksonKernel1 (F * (a - y)) by
    rw [← h2]; exact integral_congr_ae (ae_of_all _ fun w ↦ by simp)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  have hout : 2 * R ≤ |y| := by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  simp [hzero y hout]

private lemma smoothTrunc_eq_box_integral {f : EuclideanSpace ℝ (Fin 2) → ℝ} {R F : ℝ}
    (hR : 0 < R) (hF : 0 < F) (x : EuclideanSpace ℝ (Fin 2)) :
    smoothTrunc f R F x =
      F ^ 2 * ∫ y₀ in Set.Ioc (-2 * R) (2 * R), ∫ y₁ in Set.Ioc (-2 * R) (2 * R),
        truncShift f R (mkE2 y₀ y₁) *
          jacksonKernel1 (F * (x 0 - y₀)) * jacksonKernel1 (F * (x 1 - y₁)) := by
  unfold smoothTrunc
  have hinner : ∀ u : ℝ,
      (∫ v : ℝ, truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) *
          jacksonKernel1 u * jacksonKernel1 v) =
      (F * ∫ y₁ in Set.Ioc (-2 * R) (2 * R),
          truncShift f R (mkE2 (x 0 - u / F) y₁) * jacksonKernel1 (F * (x 1 - y₁))) *
        jacksonKernel1 u := fun u ↦ by
    have hpull : (∫ v : ℝ, truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) *
        jacksonKernel1 u * jacksonKernel1 v) =
        (∫ v : ℝ, truncShift f R (mkE2 (x 0 - u / F) (x 1 - v / F)) * jacksonKernel1 v) *
          jacksonKernel1 u := by
      rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
    rw [hpull, integral_change_var_box hF hR (fun y₁ ↦ truncShift f R (mkE2 (x 0 - u / F) y₁))
      (fun y₁ hy₁ ↦ truncShift_eq_zero_of_outside hR (Or.inr (by simpa using hy₁)))]
  simp_rw [hinner, mul_assoc, integral_const_mul]
  rw [integral_change_var_box hF hR
    (fun y₀ ↦ ∫ y₁ in Set.Ioc (-2 * R) (2 * R),
      truncShift f R (mkE2 y₀ y₁) * jacksonKernel1 (F * (x 1 - y₁)))
    (fun y₀ hy₀ ↦ by
      have hz : ∀ y₁, truncShift f R (mkE2 y₀ y₁) = 0 := fun y₁ ↦
        truncShift_eq_zero_of_outside hR (Or.inl (by simpa using hy₀))
      simp [hz])]
  rw [← mul_assoc, ← sq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun y₀ _ ↦ ?_
  rw [← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioc fun y₁ _ ↦ by ring

private noncomputable def truncHat (f : EuclideanSpace ℝ (Fin 2) → ℝ) (R F : ℝ)
    (ξ : ℝ × ℝ) : ℂ :=
  ∫ y₀ in Set.Ioc (-2 * R) (2 * R), ∫ y₁ in Set.Ioc (-2 * R) (2 * R),
    (truncShift f R (mkE2 y₀ y₁) : ℂ) *
      Complex.exp (Complex.I * ((-((F * ξ.1) * y₀ + (F * ξ.2) * y₁) : ℝ) : ℂ))

private lemma smoothTrunc_eq_fourier {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hf : Continuous f) (hfM : ∀ x, |f x| ≤ M)
    (hR : 0 < R) (hF : 0 < F) (x : EuclideanSpace ℝ (Fin 2)) :
    (smoothTrunc f R F x : ℂ) =
      ((F ^ 2 * jacksonMass⁻¹ ^ 2 : ℝ) : ℂ) *
        ∫ ξ₀ in Set.Ioo (-1 : ℝ) 1, ∫ ξ₁ in Set.Ioo (-1 : ℝ) 1,
          ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((F * ξ₀) * x 0 + (F * ξ₁) * x 1 : ℝ) : ℂ)) *
            truncHat f R F (ξ₀, ξ₁) := by
  let B : Set ℝ := Set.Ioc (-2 * R) (2 * R)
  let Q : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hμB : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B]⟩
  have hμQ : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [Q]⟩
  rw [smoothTrunc_eq_box_integral hR hF x, Complex.ofReal_mul, ← integral_complex_ofReal]
  simp_rw [← integral_complex_ofReal]
  have hK_prod : ∀ y₀ y₁ : ℝ,
      ((truncShift f R (mkE2 y₀ y₁) * jacksonKernel1 (F * (x 0 - y₀)) *
          jacksonKernel1 (F * (x 1 - y₁)) : ℝ) : ℂ) =
        ((jacksonMass⁻¹ ^ 2 : ℝ) : ℂ) *
          ∫ ξ₀ in Q, ∫ ξ₁ in Q,
            ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((F * ξ₀) * x 0 + (F * ξ₁) * x 1 : ℝ) : ℂ)) *
              ((truncShift f R (mkE2 y₀ y₁) : ℂ) *
                Complex.exp (Complex.I * ((-((F * ξ₀) * y₀ + (F * ξ₁) * y₁) : ℝ) : ℂ))) := by
    intro y₀ y₁
    have hfactor : ∀ ξ₀ : ℝ,
        (jacksonWeight ξ₀ : ℂ) * Complex.exp (Complex.I * ((ξ₀ * (F * (x 0 - y₀)) : ℝ) : ℂ)) *
          (∫ ξ₁ in Q, (jacksonWeight ξ₁ : ℂ) *
            Complex.exp (Complex.I * ((ξ₁ * (F * (x 1 - y₁)) : ℝ) : ℂ))) =
        ∫ ξ₁ in Q,
          ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((F * ξ₀) * x 0 + (F * ξ₁) * x 1 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-((F * ξ₀) * y₀ + (F * ξ₁) * y₁) : ℝ) : ℂ)) := fun ξ₀ ↦ by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun ξ₁ _ ↦ ?_
      have hexp : Complex.exp (Complex.I * ((ξ₀ * (F * (x 0 - y₀)) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((ξ₁ * (F * (x 1 - y₁)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((F * ξ₀) * x 0 + (F * ξ₁) * x 1 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-((F * ξ₀) * y₀ + (F * ξ₁) * y₁) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hmul : ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) =
          (jacksonWeight ξ₀ : ℂ) * (jacksonWeight ξ₁ : ℂ) := Complex.ofReal_mul _ _
      rw [hmul]
      linear_combination (jacksonWeight ξ₀ : ℂ) * (jacksonWeight ξ₁ : ℂ) * hexp
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      jacksonKernel1_eq_fourier (F * (x 0 - y₀)), jacksonKernel1_eq_fourier (F * (x 1 - y₁))]
    calc (truncShift f R (mkE2 y₀ y₁) : ℂ) *
          ((jacksonMass⁻¹ : ℂ) * ∫ ξ₀ in Q, (jacksonWeight ξ₀ : ℂ) *
              Complex.exp (Complex.I * ((ξ₀ * (F * (x 0 - y₀)) : ℝ) : ℂ))) *
          ((jacksonMass⁻¹ : ℂ) * ∫ ξ₁ in Q, (jacksonWeight ξ₁ : ℂ) *
              Complex.exp (Complex.I * ((ξ₁ * (F * (x 1 - y₁)) : ℝ) : ℂ)))
        = (jacksonMass⁻¹ : ℂ) ^ 2 * ((truncShift f R (mkE2 y₀ y₁) : ℂ) *
            ((∫ ξ₀ in Q, (jacksonWeight ξ₀ : ℂ) *
                Complex.exp (Complex.I * ((ξ₀ * (F * (x 0 - y₀)) : ℝ) : ℂ))) *
              (∫ ξ₁ in Q, (jacksonWeight ξ₁ : ℂ) *
                Complex.exp (Complex.I * ((ξ₁ * (F * (x 1 - y₁)) : ℝ) : ℂ))))) := by ring
      _ = (jacksonMass⁻¹ : ℂ) ^ 2 * ((truncShift f R (mkE2 y₀ y₁) : ℂ) *
            ∫ ξ₀ in Q, ∫ ξ₁ in Q, ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((F * ξ₀) * x 0 + (F * ξ₁) * x 1 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((-((F * ξ₀) * y₀ + (F * ξ₁) * y₁) : ℝ) : ℂ))) := by
            rw [← integral_mul_const]; simp_rw [hfactor]
      _ = (jacksonMass⁻¹ : ℂ) ^ 2 * ∫ ξ₀ in Q, ∫ ξ₁ in Q,
            ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((F * ξ₀) * x 0 + (F * ξ₁) * x 1 : ℝ) : ℂ)) *
              ((truncShift f R (mkE2 y₀ y₁) : ℂ) *
                Complex.exp (Complex.I * ((-((F * ξ₀) * y₀ + (F * ξ₁) * y₁) : ℝ) : ℂ))) := by
            rw [← integral_const_mul]; congr 1
            refine setIntegral_congr_fun measurableSet_Ioo fun ξ₀ _ ↦ ?_
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioo fun ξ₁ _ ↦ by ring
  simp_rw [hK_prod, integral_const_mul]
  let G : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun y ξ ↦
    ((jacksonWeight ξ.1 * jacksonWeight ξ.2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((F * ξ.1) * x 0 + (F * ξ.2) * x 1 : ℝ) : ℂ)) *
      ((truncShift f R (mkE2 y.1 y.2) : ℂ) *
        Complex.exp (Complex.I * ((-((F * ξ.1) * y.1 + (F * ξ.2) * y.2) : ℝ) : ℂ)))
  have hG_cont : Continuous (Function.uncurry G) := by
    have h1 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((jacksonWeight p.2.1 * jacksonWeight p.2.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_jacksonWeight.comp (continuous_fst.comp continuous_snd)).mul
          (continuous_jacksonWeight.comp (continuous_snd.comp continuous_snd)))
    have h3 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (truncShift f R (mkE2 p.1.1 p.1.2) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_truncShift hf R).comp
        (continuous_mkE2.comp continuous_fst))
    exact (h1.mul (by fun_prop)).mul (h3.mul (by fun_prop))
  have hG_bound : ∀ y ξ, ‖G y ξ‖ ≤ 2 * M := fun y ξ ↦ by
    simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
      mul_one, abs_of_nonneg (jacksonWeight_nonneg _)]
    have h4 : jacksonWeight ξ.1 * jacksonWeight ξ.2 ≤ 1 := by
      nlinarith [jacksonWeight_le_one ξ.1, jacksonWeight_le_one ξ.2, jacksonWeight_nonneg ξ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h4).trans
      (abs_truncShift_le_two_mul hM hfM (mkE2 y.1 y.2))
  let μB2 := (volume.restrict B).prod (volume.restrict B)
  let μQ2 := (volume.restrict Q).prod (volume.restrict Q)
  have hG_int : Integrable (Function.uncurry G) (μB2.prod μQ2) :=
    Integrable.of_bound hG_cont.aestronglyMeasurable (2 * M) (ae_of_all _ fun p ↦ hG_bound p.1 p.2)
  have hG_int_Q : ∀ y : ℝ × ℝ, Integrable (fun ξ : ℝ × ℝ ↦ G y ξ) μQ2 := fun y ↦
    Integrable.of_bound (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (2 * M) (ae_of_all _ fun ξ ↦ hG_bound y ξ)
  have hG_int_B : ∀ ξ : ℝ × ℝ, Integrable (fun y : ℝ × ℝ ↦ G y ξ) μB2 := fun ξ ↦
    Integrable.of_bound (hG_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (2 * M) (ae_of_all _ fun y ↦ hG_bound y ξ)
  have hFubini :
      (∫ y₀ in B, ∫ y₁ in B, ∫ ξ₀ in Q, ∫ ξ₁ in Q, G (y₀, y₁) (ξ₀, ξ₁)) =
      ∫ ξ₀ in Q, ∫ ξ₁ in Q, ∫ y₀ in B, ∫ y₁ in B, G (y₀, y₁) (ξ₀, ξ₁) := by
    have hL : (∫ y₀ in B, ∫ y₁ in B, ∫ ξ₀ in Q, ∫ ξ₁ in Q, G (y₀, y₁) (ξ₀, ξ₁)) =
        ∫ y, (∫ ξ, G y ξ ∂μQ2) ∂μB2 := by
      simp_rw [fun y : ℝ × ℝ ↦ (integral_prod (fun ξ ↦ G y ξ) (hG_int_Q y)).symm]
      exact (integral_prod _ hG_int.integral_prod_left).symm
    have hR' : (∫ ξ₀ in Q, ∫ ξ₁ in Q, ∫ y₀ in B, ∫ y₁ in B, G (y₀, y₁) (ξ₀, ξ₁)) =
        ∫ ξ, (∫ y, G y ξ ∂μB2) ∂μQ2 := by
      simp_rw [fun ξ : ℝ × ℝ ↦ (integral_prod (fun y ↦ G y ξ) (hG_int_B ξ)).symm]
      exact (integral_prod _ hG_int.integral_prod_right).symm
    rw [hL, hR']; exact integral_integral_swap hG_int
  have hRHS :
      (∫ ξ₀ in Q, ∫ ξ₁ in Q, ∫ y₀ in B, ∫ y₁ in B, G (y₀, y₁) (ξ₀, ξ₁)) =
      ∫ ξ₀ in Q, ∫ ξ₁ in Q, ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((F * ξ₀) * x 0 + (F * ξ₁) * x 1 : ℝ) : ℂ)) *
        truncHat f R F (ξ₀, ξ₁) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ξ₀ _ ↦
      setIntegral_congr_fun measurableSet_Ioo fun ξ₁ _ ↦ ?_
    simp only [G, truncHat]; simp_rw [integral_const_mul]; rfl
  change ((F ^ 2 : ℝ) : ℂ) * (((jacksonMass⁻¹ ^ 2 : ℝ) : ℂ) *
    ∫ y₀ in B, ∫ y₁ in B, ∫ ξ₀ in Q, ∫ ξ₁ in Q, G (y₀, y₁) (ξ₀, ξ₁)) = _
  rw [hFubini, hRHS, ← mul_assoc, ← Complex.ofReal_mul]

private lemma norm_truncHat_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) (hR : 0 < R) (ξ : ℝ × ℝ) :
    ‖truncHat f R F ξ‖ ≤ 32 * M * R ^ 2 := by
  let B : Set ℝ := Set.Ioc (-2 * R) (2 * R)
  have hμB : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B]⟩
  have hvolB : volume.real B = 4 * R := by
    simp only [Measure.real, B, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * R - -2 * R)]; ring
  have hinner : ∀ y₀ : ℝ,
      ‖∫ y₁ in B, (truncShift f R (mkE2 y₀ y₁) : ℂ) *
          Complex.exp (Complex.I * ((-((F * ξ.1) * y₀ + (F * ξ.2) * y₁) : ℝ) : ℂ))‖ ≤
        8 * M * R := fun y₀ ↦ by
    have h1 : ‖∫ y₁ in B, (truncShift f R (mkE2 y₀ y₁) : ℂ) *
          Complex.exp (Complex.I * ((-((F * ξ.1) * y₀ + (F * ξ.2) * y₁) : ℝ) : ℂ))‖ ≤
        ∫ _y₁ in B, (2 * M) :=
      norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun y₁ ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
          mul_one]
        exact abs_truncShift_le_two_mul hM hfM _)
    exact h1.trans_eq (by rw [setIntegral_const, smul_eq_mul, hvolB]; ring)
  unfold truncHat
  exact (norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ hinner)).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, hvolB]; ring)

private lemma continuous_truncHat {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hf : Continuous f) (hfM : ∀ x, |f x| ≤ M) (hR : 0 < R) :
    Continuous (truncHat f R F) := by
  let B : Set ℝ := Set.Ioc (-2 * R) (2 * R)
  have hμB : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B]⟩
  have hvolB : volume.real B = 4 * R := by
    simp only [Measure.real, B, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * R - -2 * R)]; ring
  have hcont_ts := continuous_truncShift hf R
  unfold truncHat
  have hinner_cont : ∀ y₀ : ℝ, Continuous (fun ξ : ℝ × ℝ ↦
      ∫ y₁ in B, (truncShift f R (mkE2 y₀ y₁) : ℂ) *
        Complex.exp (Complex.I * ((-((F * ξ.1) * y₀ + (F * ξ.2) * y₁) : ℝ) : ℂ))) := fun y₀ ↦
    continuous_of_dominated (bound := fun _ ↦ 2 * M)
      (fun ξ ↦ ((Complex.continuous_ofReal.comp
        (hcont_ts.comp (continuous_mkE2.comp (continuous_const.prodMk continuous_id)))).mul
        (by fun_prop)).aestronglyMeasurable)
      (fun ξ ↦ ae_of_all _ fun y₁ ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
          mul_one]
        exact abs_truncShift_le_two_mul hM hfM _)
      (integrable_const _) (ae_of_all _ fun y₁ ↦ continuous_const.mul (by fun_prop))
  refine continuous_of_dominated (bound := fun _ ↦ 8 * M * R) ?_ ?_ (integrable_const _)
    (ae_of_all _ hinner_cont)
  · intro ξ
    have hprod_cont : Continuous (fun p : ℝ × ℝ ↦ (truncShift f R (mkE2 p.1 p.2) : ℂ) *
        Complex.exp (Complex.I * ((-((F * ξ.1) * p.1 + (F * ξ.2) * p.2) : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.comp (hcont_ts.comp continuous_mkE2)).mul (by fun_prop)
    exact (Integrable.of_bound hprod_cont.aestronglyMeasurable (2 * M) (ae_of_all _ fun p ↦ by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
        mul_one]
      exact abs_truncShift_le_two_mul hM hfM _)).integral_prod_left.aestronglyMeasurable
  · intro ξ
    refine ae_of_all _ fun y₀ ↦
      (norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun y₁ ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
          mul_one]
        exact abs_truncShift_le_two_mul hM hfM _)).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, hvolB]; ring)

private lemma continuous_charFun2_scaled (ρ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure ρ] (F : ℝ) :
    Continuous (fun ξ : ℝ × ℝ ↦ charFun2 ρ (mkE2 (F * ξ.1) (F * ξ.2))) := by
  simp_rw [charFun2_def, mkE2_zero, mkE2_one]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_
    (fun ξ ↦ ae_of_all _ fun x ↦ by rw [Complex.norm_exp_I_mul_ofReal]) (integrable_const _) ?_
  · intro ξ
    have hre : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (F * ξ.1) * x 0 + (F * ξ.2) * x 1) :=
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
        (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hre))).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have hre : Continuous (fun ξ : ℝ × ℝ ↦ (F * ξ.1) * x 0 + (F * ξ.2) * x 1) :=
      ((continuous_const.mul continuous_fst).mul continuous_const).add
        ((continuous_const.mul continuous_snd).mul continuous_const)
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hre))

private lemma integral_smoothTrunc_eq_charFun2
    (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hf : Continuous f) (hfM : ∀ x, |f x| ≤ M) (hR : 0 < R) (hF : 0 < F) :
    ((∫ x, smoothTrunc f R F x ∂ρ : ℝ) : ℂ) =
      ((F ^ 2 * jacksonMass⁻¹ ^ 2 : ℝ) : ℂ) *
        ∫ ξ₀ in Set.Ioo (-1 : ℝ) 1, ∫ ξ₁ in Set.Ioo (-1 : ℝ) 1,
          ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
            truncHat f R F (ξ₀, ξ₁) * charFun2 ρ (mkE2 (F * ξ₀) (F * ξ₁)) := by
  let Q : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hμQ : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [Q]⟩
  let μQ2 := (volume.restrict Q).prod (volume.restrict Q)
  rw [← integral_complex_ofReal]
  simp_rw [smoothTrunc_eq_fourier hM hf hfM hR hF]
  rw [integral_const_mul]; congr 1
  let H : EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) → ℂ := fun x ξ ↦
    ((jacksonWeight ξ.1 * jacksonWeight ξ.2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((F * ξ.1) * x 0 + (F * ξ.2) * x 1 : ℝ) : ℂ)) *
      truncHat f R F ξ
  have hH_cont : Continuous (Function.uncurry H) := by
    have hx0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦ p.1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    have hx1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦ p.1 1) :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_fst
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
        ((jacksonWeight p.2.1 * jacksonWeight p.2.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_jacksonWeight.comp (continuous_fst.comp continuous_snd)).mul
          (continuous_jacksonWeight.comp (continuous_snd.comp continuous_snd)))
    exact (h1.mul (by fun_prop)).mul ((continuous_truncHat hM hf hfM hR).comp continuous_snd)
  have hH_bound : ∀ x ξ, ‖H x ξ‖ ≤ 32 * M * R ^ 2 := fun x ξ ↦ by
    simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
      mul_one, abs_of_nonneg (jacksonWeight_nonneg _)]
    have h4 : jacksonWeight ξ.1 * jacksonWeight ξ.2 ≤ 1 := by
      nlinarith [jacksonWeight_le_one ξ.1, jacksonWeight_le_one ξ.2, jacksonWeight_nonneg ξ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans (norm_truncHat_le hM hfM hR ξ)
  have hH_int : Integrable (Function.uncurry H) (ρ.prod μQ2) :=
    Integrable.of_bound hH_cont.aestronglyMeasurable (32 * M * R ^ 2)
      (ae_of_all _ fun p ↦ hH_bound p.1 p.2)
  have hL : (∫ x, (∫ ξ₀ in Q, ∫ ξ₁ in Q, H x (ξ₀, ξ₁)) ∂ρ) = ∫ x, (∫ ξ, H x ξ ∂μQ2) ∂ρ :=
    integral_congr_ae (ae_of_all _ fun x ↦ (integral_prod _ (Integrable.of_bound
      (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (32 * M * R ^ 2) (ae_of_all _ fun ξ ↦ hH_bound x ξ))).symm)
  have hR' : (∫ ξ₀ in Q, ∫ ξ₁ in Q, ∫ x, H x (ξ₀, ξ₁) ∂ρ) = ∫ ξ, (∫ x, H x ξ ∂ρ) ∂μQ2 :=
    (integral_prod _ hH_int.integral_prod_right).symm
  change (∫ x, (∫ ξ₀ in Q, ∫ ξ₁ in Q, H x (ξ₀, ξ₁)) ∂ρ) = _
  rw [hL, integral_integral_swap hH_int, ← hR']
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ₀ _ ↦
    setIntegral_congr_fun measurableSet_Ioo fun ξ₁ _ ↦ ?_
  have hfactor : ∀ x : EuclideanSpace ℝ (Fin 2), H x (ξ₀, ξ₁) =
      (((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) * truncHat f R F (ξ₀, ξ₁)) *
        Complex.exp (Complex.I * (((F * ξ₀) * x 0 + (F * ξ₁) * x 1 : ℝ) : ℂ)) := fun x ↦ by
    simp only [H]; ring
  simp_rw [hfactor]; rw [integral_const_mul, charFun2_def]; simp only [mkE2_zero, mkE2_one]

private lemma abs_integral_smoothTrunc_sub_le
    (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F D : ℝ}
    (hM : 0 ≤ M) (hf : Continuous f) (hfM : ∀ x, |f x| ≤ M)
    (hR : 0 < R) (hF : 0 < F)
    (hchar : ∀ ξ ∈ openBox2 F, ‖charFun2 μ ξ - charFun2 ν ξ‖ ≤ D) :
    |∫ x, smoothTrunc f R F x ∂μ - ∫ x, smoothTrunc f R F x ∂ν| ≤
      128 * jacksonMass⁻¹ ^ 2 * M * (R * F) ^ 2 * D := by
  let Q : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hμQ : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [Q]⟩
  let μQ2 := (volume.restrict Q).prod (volume.restrict Q)
  have hvolQ : volume.real Q = 2 := by
    simp only [Measure.real, Q, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]; norm_num
  have hint_char : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ],
      Integrable (fun ξ : ℝ × ℝ ↦ ((jacksonWeight ξ.1 * jacksonWeight ξ.2 : ℝ) : ℂ) *
        truncHat f R F ξ * charFun2 ρ (mkE2 (F * ξ.1) (F * ξ.2))) μQ2 := fun ρ _ ↦ by
    have hc : Continuous (fun ξ : ℝ × ℝ ↦ ((jacksonWeight ξ.1 * jacksonWeight ξ.2 : ℝ) : ℂ) *
        truncHat f R F ξ * charFun2 ρ (mkE2 (F * ξ.1) (F * ξ.2))) :=
      ((Complex.continuous_ofReal.comp ((continuous_jacksonWeight.comp continuous_fst).mul
        (continuous_jacksonWeight.comp continuous_snd))).mul
        (continuous_truncHat hM hf hfM hR)).mul (continuous_charFun2_scaled ρ F)
    refine Integrable.of_bound hc.aestronglyMeasurable (32 * M * R ^ 2) (ae_of_all _ fun ξ ↦ ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (jacksonWeight_nonneg _)]
    have h4 : jacksonWeight ξ.1 * jacksonWeight ξ.2 ≤ 1 := by
      nlinarith [jacksonWeight_le_one ξ.1, jacksonWeight_le_one ξ.2, jacksonWeight_nonneg ξ.1]
    have h5 := norm_charFun2_le_one ρ (mkE2 (F * ξ.1) (F * ξ.2))
    have h6 := norm_truncHat_le hM hfM hR (F := F) ξ
    calc jacksonWeight ξ.1 * jacksonWeight ξ.2 * ‖truncHat f R F ξ‖ *
          ‖charFun2 ρ (mkE2 (F * ξ.1) (F * ξ.2))‖
        ≤ 1 * (32 * M * R ^ 2) * 1 := by gcongr
      _ = 32 * M * R ^ 2 := by ring
  have hdiff :
      (((∫ x, smoothTrunc f R F x ∂μ - ∫ x, smoothTrunc f R F x ∂ν : ℝ) : ℂ)) =
        ((F ^ 2 * jacksonMass⁻¹ ^ 2 : ℝ) : ℂ) *
          ∫ ξ₀ in Q, ∫ ξ₁ in Q, ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
            truncHat f R F (ξ₀, ξ₁) *
            (charFun2 μ (mkE2 (F * ξ₀) (F * ξ₁)) - charFun2 ν (mkE2 (F * ξ₀) (F * ξ₁))) := by
    rw [Complex.ofReal_sub, integral_smoothTrunc_eq_charFun2 μ hM hf hfM hR hF,
      integral_smoothTrunc_eq_charFun2 ν hM hf hfM hR hF, ← mul_sub]
    congr 1
    have hμ_int := hint_char μ; have hν_int := hint_char ν
    have hsub_int : Integrable (fun ξ : ℝ × ℝ ↦
        ((jacksonWeight ξ.1 * jacksonWeight ξ.2 : ℝ) : ℂ) * truncHat f R F ξ *
          (charFun2 μ (mkE2 (F * ξ.1) (F * ξ.2)) - charFun2 ν (mkE2 (F * ξ.1) (F * ξ.2)))) μQ2 := by
      have heq : (fun ξ : ℝ × ℝ ↦ ((jacksonWeight ξ.1 * jacksonWeight ξ.2 : ℝ) : ℂ) *
          truncHat f R F ξ * (charFun2 μ (mkE2 (F * ξ.1) (F * ξ.2)) -
            charFun2 ν (mkE2 (F * ξ.1) (F * ξ.2)))) =
          fun ξ : ℝ × ℝ ↦
            ((jacksonWeight ξ.1 * jacksonWeight ξ.2 : ℝ) : ℂ) * truncHat f R F ξ *
              charFun2 μ (mkE2 (F * ξ.1) (F * ξ.2)) -
            ((jacksonWeight ξ.1 * jacksonWeight ξ.2 : ℝ) : ℂ) * truncHat f R F ξ *
              charFun2 ν (mkE2 (F * ξ.1) (F * ξ.2)) := by ext ξ; ring
      rw [heq]; exact hμ_int.sub hν_int
    rw [← integral_prod _ hμ_int, ← integral_prod _ hν_int, ← integral_sub hμ_int hν_int,
      ← integral_prod _ hsub_int]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
  rw [show |∫ x, smoothTrunc f R F x ∂μ - ∫ x, smoothTrunc f R F x ∂ν| =
      ‖(((∫ x, smoothTrunc f R F x ∂μ - ∫ x, smoothTrunc f R F x ∂ν : ℝ) : ℂ))‖ by
    rw [Complex.norm_real, Real.norm_eq_abs], hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ F ^ 2 * jacksonMass⁻¹ ^ 2)]
  have hbound_inner : ∀ ξ₀ ∈ Q,
      ‖∫ ξ₁ in Q, ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) * truncHat f R F (ξ₀, ξ₁) *
          (charFun2 μ (mkE2 (F * ξ₀) (F * ξ₁)) - charFun2 ν (mkE2 (F * ξ₀) (F * ξ₁)))‖ ≤
        64 * M * R ^ 2 * D := fun ξ₀ hξ₀ ↦ by
    have h1 : ‖∫ ξ₁ in Q, ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
          truncHat f R F (ξ₀, ξ₁) *
          (charFun2 μ (mkE2 (F * ξ₀) (F * ξ₁)) - charFun2 ν (mkE2 (F * ξ₀) (F * ξ₁)))‖ ≤
        ∫ _ξ₁ in Q, (32 * M * R ^ 2 * D) := by
      refine norm_integral_le_of_norm_le (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ₁ hξ₁
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (jacksonWeight_nonneg _)]
      have hw : jacksonWeight ξ₀ * jacksonWeight ξ₁ ≤ 1 := by
        nlinarith [jacksonWeight_le_one ξ₀, jacksonWeight_le_one ξ₁, jacksonWeight_nonneg ξ₀]
      have hmem : mkE2 (F * ξ₀) (F * ξ₁) ∈ openBox2 F := by
        rw [mem_openBox2, mkE2_zero, mkE2_one, abs_mul, abs_mul, abs_of_pos hF]
        exact ⟨by nlinarith [abs_lt.mpr hξ₀], by nlinarith [abs_lt.mpr hξ₁]⟩
      have hcf := hchar _ hmem; have hg := norm_truncHat_le hM hfM hR (F := F) (ξ₀, ξ₁)
      calc jacksonWeight ξ₀ * jacksonWeight ξ₁ * ‖truncHat f R F (ξ₀, ξ₁)‖ *
            ‖charFun2 μ (mkE2 (F * ξ₀) (F * ξ₁)) - charFun2 ν (mkE2 (F * ξ₀) (F * ξ₁))‖
          ≤ 1 * (32 * M * R ^ 2) * D := by gcongr
        _ = 32 * M * R ^ 2 * D := by ring
    exact h1.trans_eq (by rw [setIntegral_const, smul_eq_mul, hvolQ]; ring)
  have hbound_outer :
      ‖∫ ξ₀ in Q, ∫ ξ₁ in Q, ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
          truncHat f R F (ξ₀, ξ₁) *
          (charFun2 μ (mkE2 (F * ξ₀) (F * ξ₁)) - charFun2 ν (mkE2 (F * ξ₀) (F * ξ₁)))‖ ≤
        128 * M * R ^ 2 * D :=
    (norm_integral_le_of_norm_le (integrable_const _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ₀ hξ₀
          exact hbound_inner ξ₀ hξ₀)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, hvolQ]; ring)
  calc F ^ 2 * jacksonMass⁻¹ ^ 2 *
        ‖∫ ξ₀ in Q, ∫ ξ₁ in Q, ((jacksonWeight ξ₀ * jacksonWeight ξ₁ : ℝ) : ℂ) *
          truncHat f R F (ξ₀, ξ₁) *
          (charFun2 μ (mkE2 (F * ξ₀) (F * ξ₁)) - charFun2 ν (mkE2 (F * ξ₀) (F * ξ₁)))‖
      ≤ F ^ 2 * jacksonMass⁻¹ ^ 2 * (128 * M * R ^ 2 * D) := by gcongr
    _ = 128 * jacksonMass⁻¹ ^ 2 * M * (R * F) ^ 2 * D := by ring

/-! ### 6. Main Repaired Fourier Smoothing Theorem -/

private lemma abs_integral_sub_smoothTrunc_le
    (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M R F : ℝ}
    (hM : 0 ≤ M) (hfL : LipschitzWith 1 f) (hfM : ∀ x, |f x| ≤ M) (hR : 0 < R) (hF : 0 < F) :
    |∫ x, (f x - f 0) ∂ρ - ∫ x, smoothTrunc f R F x ∂ρ| ≤
      34 * jacksonMoment1 / F + 4 * M * (ρ (openBox2 R)ᶜ).toReal := by
  have hint_h : Integrable (fun x ↦ f x - f 0) ρ :=
    Integrable.of_bound (hfL.continuous.sub continuous_const).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; linarith [abs_sub (f x) (f 0), hfM x, hfM 0])
  have hint_s : Integrable (smoothTrunc f R F) ρ :=
    Integrable.of_bound (continuous_smoothTrunc hM hfL.continuous hfM).aestronglyMeasurable
      (2 * M) (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_smoothTrunc_le hM hfM x)
  rw [← integral_sub hint_h hint_s]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (openBox2 R).indicator (fun _ ↦ 34 * jacksonMoment1 / F) x +
      (openBox2 R)ᶜ.indicator (fun _ ↦ 4 * M) x
  have hint_g : Integrable g ρ :=
    ((integrable_const _).indicator (measurableSet_openBox2 R)).add
      ((integrable_const _).indicator (measurableSet_openBox2 R).compl)
  have hle : ∀ x : EuclideanSpace ℝ (Fin 2), ‖(f x - f 0) - smoothTrunc f R F x‖ ≤ g x := fun x ↦ by
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ openBox2 R
    · simp only [g, Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
        add_zero]
      exact abs_sub_smoothTrunc_le_on_openBox2 hM hfL hfM hR hF hx
    · have hxc : x ∈ (openBox2 R)ᶜ := hx
      simp only [g, Set.indicator_of_notMem hx, Set.indicator_of_mem hxc, zero_add]
      linarith [abs_sub (f x - f 0) (smoothTrunc f R F x), abs_sub (f x) (f 0),
        abs_smoothTrunc_le (R := R) (F := F) hM hfM x, hfM x, hfM 0]
  calc |∫ x, ((f x - f 0) - smoothTrunc f R F x) ∂ρ|
      = ‖∫ x, ((f x - f 0) - smoothTrunc f R F x) ∂ρ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, g x ∂ρ := norm_integral_le_of_norm_le hint_g (ae_of_all _ hle)
    _ = (∫ _x in openBox2 R, (34 * jacksonMoment1 / F) ∂ρ) +
          ∫ _x in (openBox2 R)ᶜ, (4 * M) ∂ρ := by
        simp only [g]
        rw [integral_add ((integrable_const _).indicator (measurableSet_openBox2 R))
          ((integrable_const _).indicator (measurableSet_openBox2 R).compl),
          integral_indicator (measurableSet_openBox2 R),
          integral_indicator (measurableSet_openBox2 R).compl]
    _ = (ρ (openBox2 R)).toReal * (34 * jacksonMoment1 / F) +
          (ρ (openBox2 R)ᶜ).toReal * (4 * M) := by simp [Measure.real, smul_eq_mul]
    _ ≤ 1 * (34 * jacksonMoment1 / F) + (ρ (openBox2 R)ᶜ).toReal * (4 * M) := by
        have hle1 : (ρ (openBox2 R)).toReal ≤ 1 := by
          have h1 : ρ (openBox2 R) ≤ 1 := by
            simpa [measure_univ] using (measure_mono (μ := ρ) (Set.subset_univ (openBox2 R)))
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
        have hnn : 0 ≤ 34 * jacksonMoment1 / F :=
          div_nonneg (mul_nonneg (by norm_num) jacksonMoment1_nonneg) hF.le
        gcongr
    _ = 34 * jacksonMoment1 / F + 4 * M * (ρ (openBox2 R)ᶜ).toReal := by ring

/-- Repaired two-dimensional Fourier smoothing inequality: there
exists a universal constant `c > 0` such that for any two probability measures `μ, ν` on
`EuclideanSpace ℝ (Fin 2)`, any `1`-Lipschitz test function `f` uniformly bounded by `M ≥ 0`, any
`R, F > 0`, and any upper bound `D ≥ 0` on `‖charFun2 μ ξ - charFun2 ν ξ‖` over `openBox2 F`,
the difference of expectations `|∫ f dμ - ∫ f dν|` is bounded by
`c * (1 / F + M * ((R * F)^2 * D + μ((openBox2 R)ᶜ).toReal + ν((openBox2 R)ᶜ).toReal))`. -/
theorem exists_const_abs_integral_sub_integral_le_fourier :
    ∃ c : ℝ, 0 < c ∧
      ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (f : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ),
        0 ≤ M → LipschitzWith 1 f → (∀ x, |f x| ≤ M) →
        ∀ (R F D : ℝ), 0 < R → 0 < F → 0 ≤ D →
          (∀ ξ ∈ openBox2 F, ‖charFun2 μ ξ - charFun2 ν ξ‖ ≤ D) →
          |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
            c * (1 / F + M * ((R * F) ^ 2 * D +
              (μ (openBox2 R)ᶜ).toReal + (ν (openBox2 R)ᶜ).toReal)) := by
  let c : ℝ := max 4 (max (68 * jacksonMoment1) (128 * jacksonMass⁻¹ ^ 2))
  refine ⟨c, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _), ?_⟩
  intro μ ν _ _ f M hM hfL hfM R F D hR hF hD hchar
  have hint_f : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ],
      Integrable f ρ := fun ρ _ ↦
    Integrable.of_bound hfL.continuous.aestronglyMeasurable M
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hfM x)
  have hshift : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, (f x - f 0) ∂μ - ∫ x, (f x - f 0) ∂ν := by
    rw [integral_sub (hint_f μ) (integrable_const _),
      integral_sub (hint_f ν) (integrable_const _)]
    simp
  rw [hshift]
  have htri : |∫ x, (f x - f 0) ∂μ - ∫ x, (f x - f 0) ∂ν| ≤
      |∫ x, (f x - f 0) ∂μ - ∫ x, smoothTrunc f R F x ∂μ| +
        |∫ x, smoothTrunc f R F x ∂μ - ∫ x, smoothTrunc f R F x ∂ν| +
        |∫ x, (f x - f 0) ∂ν - ∫ x, smoothTrunc f R F x ∂ν| := by
    have h1 := abs_sub_le (∫ x, (f x - f 0) ∂μ) (∫ x, smoothTrunc f R F x ∂μ)
      (∫ x, (f x - f 0) ∂ν)
    have h2 := abs_sub_le (∫ x, smoothTrunc f R F x ∂μ) (∫ x, smoothTrunc f R F x ∂ν)
      (∫ x, (f x - f 0) ∂ν)
    rw [abs_sub_comm (∫ x, smoothTrunc f R F x ∂ν) (∫ x, (f x - f 0) ∂ν)] at h2
    linarith
  have hμ := abs_integral_sub_smoothTrunc_le μ hM hfL hfM hR hF
  have hν := abs_integral_sub_smoothTrunc_le ν hM hfL hfM hR hF
  have hsm := abs_integral_smoothTrunc_sub_le μ ν hM hfL.continuous hfM hR hF hchar
  have hc1 : 68 * jacksonMoment1 ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc2 : 128 * jacksonMass⁻¹ ^ 2 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hc3 : 4 ≤ c := le_max_left _ _
  have h1F : 0 ≤ 1 / F := by positivity
  have hRF : 0 ≤ M * (R * F) ^ 2 * D := by positivity
  have hμc : 0 ≤ M * (μ (openBox2 R)ᶜ).toReal := mul_nonneg hM ENNReal.toReal_nonneg
  have hνc : 0 ≤ M * (ν (openBox2 R)ᶜ).toReal := mul_nonneg hM ENNReal.toReal_nonneg
  calc |∫ x, (f x - f 0) ∂μ - ∫ x, (f x - f 0) ∂ν|
      ≤ (34 * jacksonMoment1 / F + 4 * M * (μ (openBox2 R)ᶜ).toReal) +
          (128 * jacksonMass⁻¹ ^ 2 * M * (R * F) ^ 2 * D) +
          (34 * jacksonMoment1 / F + 4 * M * (ν (openBox2 R)ᶜ).toReal) := by linarith
    _ = (68 * jacksonMoment1) * (1 / F) + (128 * jacksonMass⁻¹ ^ 2) * (M * (R * F) ^ 2 * D) +
          4 * (M * (μ (openBox2 R)ᶜ).toReal) + 4 * (M * (ν (openBox2 R)ᶜ).toReal) := by ring
    _ ≤ c * (1 / F) + c * (M * (R * F) ^ 2 * D) +
          c * (M * (μ (openBox2 R)ᶜ).toReal) + c * (M * (ν (openBox2 R)ᶜ).toReal) := by gcongr
    _ = c * (1 / F + M * ((R * F) ^ 2 * D +
          (μ (openBox2 R)ᶜ).toReal + (ν (openBox2 R)ᶜ).toReal)) := by ring

end ProbabilityTheory

end Papers.arxiv_2212_01411
