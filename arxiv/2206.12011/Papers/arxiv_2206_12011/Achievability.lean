module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2206_12011.Errata
public import Papers.arxiv_2206_12011.Inequalities
public import Papers.arxiv_2206_12011.Model

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.Pi

/-!
# Detection Achievability via Sum-of-Inner-Products

This module formalizes the moment-generating function of the sum-of-inner-products detection
statistic under both hypotheses, the Chernoff upper bounds on false-alarm and missed-detection
probabilities, the pointwise and infimum detection achievability bounds, the closed-form
exponential upper bound `2 * exp (-d * ρ ^ 2 / 60)`, and asymptotic vanishing of the minimax
detection risk as `d * ρ ^ 2 → ∞` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12011.one_sub_two_mul_abs_sub_sq_pos_iff`: completing-the-square equivalence
  for the moment-generating function domain under the alternate hypothesis.
* `Papers.arxiv_2206_12011.mgf_sumInnerProducts_alt` and
  `Papers.arxiv_2206_12011.mgf_sumInnerProducts_null`: exact moment-generating functions and
  exponential integrability of `sumInnerProducts` under `altMeasure` and `nullMeasure`.
* `Papers.arxiv_2206_12011.falseAlarmProb_thresholdTest_le` and
  `Papers.arxiv_2206_12011.missedDetectionProb_thresholdTest_le`: Chernoff upper bounds for the
  threshold test at `t = √γ * (d * n / 2)` in terms of `gFA` and `gMD`.
* `Papers.arxiv_2206_12011.detection_achievability_pointwise` and
  `Papers.arxiv_2206_12011.detection_achievability_inf`: pointwise and infimum upper bounds on
  `optThresholdDetectionRisk` via `thm1Objective`.
* `Papers.arxiv_2206_12011.gFA_lower_bound` and
  `Papers.arxiv_2206_12011.gMD_sq_lower_bound`: quadratic lower bounds on the Chernoff exponents.
* `Papers.arxiv_2206_12011.detection_achievability_exp`,
  `Papers.arxiv_2206_12011.minimax_detection_achievability_exp`,
  `Papers.arxiv_2206_12011.detection_achievability_vanish`, and
  `Papers.arxiv_2206_12011.minimax_detection_achievability_vanish`: closed-form exponential risk
  upper bound and asymptotic vanishing as `d * ρ ^ 2 → ∞`.

## Source correspondence

* `4-Ach.tex`:
  - `lemma: mgf-T`: `one_sub_two_mul_abs_sub_sq_pos_iff`, `mgf_sumInnerProducts_alt`,
    `mgf_sumInnerProducts_null`.
  - Section 4 Chernoff and exponent estimates: `falseAlarmProb_thresholdTest_le`,
    `missedDetectionProb_thresholdTest_le`, `gFA_lower_bound`, `gMD_sq_lower_bound`.
* `3-Results.tex`:
  - `thm:detectionachievable`: `detection_achievability_pointwise`, `detection_achievability_inf`,
    `detection_achievability_exp`, `minimax_detection_achievability_exp`.
  - Asymptotic vanishing corollary: `detection_achievability_vanish`,
    `minimax_detection_achievability_vanish`.

## Formalization Notes

In `3-Results.tex`, the compiled display for
`thm:detectionachievable` writes `\min_{\gamma \in (0, 4\rho^2)}` over the open interval
`(0, 4 \rho ^ 2)`. As formalized in `Papers.arxiv_2206_12011.Errata`
(`thm1Objective_no_min_on_open_interval`), this infimum is not attained on `(0, 4 \rho ^ 2)` in
general, so `detection_achievability_inf` formalizes the sharp infimum statement
`optThresholdDetectionRisk d n ρ ≤ sInf ((thm1Objective d ρ) '' Set.Ioo (0 : ℝ) (4 * ρ ^ 2))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_12011

/-! ### Moment Generating Function of the Sum-of-Inner-Products Statistic -/

/-- Completing-the-square characterization of the MGF integrability interval under the alternate
hypothesis. -/
theorem one_sub_two_mul_abs_sub_sq_pos_iff {n : ℕ} (hn : 1 ≤ n) {ρ lam : ℝ} (hρ : |ρ| < 1) :
    0 < 1 - 2 * (n : ℝ) * lam * |ρ| - (n : ℝ) ^ 2 * lam ^ 2 * (1 - ρ ^ 2) ↔
      -1 / ((n : ℝ) * (1 - |ρ|)) < lam ∧ lam < 1 / ((n : ℝ) * (1 + |ρ|)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1m : 0 < 1 - |ρ| := sub_pos.mpr hρ
  have h1p : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  set A : ℝ := 1 + (n : ℝ) * lam * (1 - |ρ|)
  set B : ℝ := 1 - (n : ℝ) * lam * (1 + |ρ|)
  have hprod : 1 - 2 * (n : ℝ) * lam * |ρ| - (n : ℝ) ^ 2 * lam ^ 2 * (1 - ρ ^ 2) = A * B := by
    dsimp [A, B]
    rw [← sq_abs ρ]
    ring
  have hsum : A * (1 + |ρ|) + B * (1 - |ρ|) = 2 := by
    dsimp [A, B]
    ring
  have hAB : 0 < A * B ↔ 0 < A ∧ 0 < B := by
    refine ⟨fun h => ?_, fun ⟨hA, hB⟩ => mul_pos hA hB⟩
    rcases mul_pos_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact ⟨hA, hB⟩
    · have hle : A * (1 + |ρ|) + B * (1 - |ρ|) ≤ 0 := by nlinarith
      linarith
  have hA_iff : 0 < A ↔ -1 / ((n : ℝ) * (1 - |ρ|)) < lam := by
    dsimp [A]
    rw [div_lt_iff₀ (mul_pos hn_pos h1m)]
    constructor <;> intro h <;> linarith
  have hB_iff : 0 < B ↔ lam < 1 / ((n : ℝ) * (1 + |ρ|)) := by
    dsimp [B]
    rw [lt_div_iff₀ (mul_pos hn_pos h1p)]
    constructor <;> intro h <;> linarith
  rw [hprod, hAB, hA_iff, hB_iff]

/-- Characterization of the MGF integrability interval under the null hypothesis. -/
theorem one_sub_sq_mul_sq_pos_iff {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} :
    0 < 1 - (n : ℝ) ^ 2 * lam ^ 2 ↔ |lam| < 1 / (n : ℝ) := by
  have h := one_sub_two_mul_abs_sub_sq_pos_iff hn (lam := lam) (by norm_num : |(0 : ℝ)| < 1)
  norm_num at h
  rw [abs_lt, sub_pos]
  simp only [one_div, neg_div] at h ⊢
  exact h

private lemma sign_sq_eq_one_of_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) : Real.sign ρ ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hρ with hneg | hpos
  · rw [Real.sign_of_neg hneg]
    norm_num
  · rw [Real.sign_of_pos hpos]
    norm_num

private lemma map_sum_pi_gaussianReal (n : ℕ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun u : Fin n → ℝ => ∑ i, u i) =
      gaussianReal 0 n := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I, complexMGF_id_map (by fun_prop)]
  simp only [complexMGF, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => Complex.exp ((t * Complex.I) * x))
    (μ := gaussianReal 0 1)]
  have h1 : (∫ x : ℝ, Complex.exp ((t * Complex.I) * x) ∂(gaussianReal 0 1)) =
      complexMGF id (gaussianReal 0 1) (t * Complex.I) := rfl
  rw [h1, complexMGF_id_gaussianReal, ← Complex.exp_nat_mul]
  change Complex.exp _ = complexMGF id (gaussianReal 0 n) (t * Complex.I)
  rw [complexMGF_id_gaussianReal]
  congr 1
  simp only [Fintype.card_fin]
  push_cast
  ring

private lemma two_var_gaussian_quad_mgf (n : ℕ) {a b : ℝ}
    (hpos : 0 < 1 - 2 * (n : ℝ) * a - (n : ℝ) ^ 2 * b ^ 2) :
    Integrable (fun x : ℝ × ℝ => Real.exp (a * x.1 ^ 2 + b * x.2 * x.1))
        ((gaussianReal 0 n).prod (gaussianReal 0 n)) ∧
      ∫ x : ℝ × ℝ, Real.exp (a * x.1 ^ 2 + b * x.2 * x.1)
          ∂((gaussianReal 0 n).prod (gaussianReal 0 n)) =
        (1 - 2 * (n : ℝ) * a - (n : ℝ) ^ 2 * b ^ 2) ^ (-1 / 2 : ℝ) := by
  let γn : Measure ℝ := gaussianReal 0 n
  have hz_int : ∀ u : ℝ, Integrable (fun z : ℝ => Real.exp (a * u ^ 2 + b * z * u)) γn := by
    intro u
    have hfun : (fun z : ℝ => Real.exp (a * u ^ 2 + b * z * u)) =
        fun z : ℝ => Real.exp (a * u ^ 2) * Real.exp ((b * u) * z) := by
      ext z
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfun]
    exact (integrable_exp_mul_gaussianReal (b * u)).const_mul _
  have hz_val : ∀ u : ℝ,
      (∫ z : ℝ, Real.exp (a * u ^ 2 + b * z * u) ∂γn) =
        Real.exp ((a + (n : ℝ) * b ^ 2 / 2) * u ^ 2) := by
    intro u
    have hfun : (fun z : ℝ => Real.exp (a * u ^ 2 + b * z * u)) =
        fun z : ℝ => Real.exp (a * u ^ 2) * Real.exp ((b * u) * z) := by
      ext z
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfun, integral_const_mul]
    have hmgf : (∫ z : ℝ, Real.exp ((b * u) * z) ∂γn) = mgf id γn (b * u) := rfl
    rw [hmgf, mgf_id_gaussianReal, ← Real.exp_add]
    congr 1
    simp only [NNReal.coe_natCast]
    ring
  set w : ℝ := (n : ℝ) * a + (n : ℝ) ^ 2 * b ^ 2 / 2
  have hw_lt : 2 * 1 * w < 1 := by
    dsimp [w]
    linarith
  have hu_std_int : Integrable (fun g : ℝ => Real.exp (1 * (w * g ^ 2))) (gaussianReal 0 1) := by
    have hmem : (1 : ℝ) ∈ integrableExpSet (fun g : ℝ => w * g ^ 2) (gaussianReal 0 1) :=
      (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff w 1).mpr hw_lt
    exact integrable_of_mem_integrableExpSet hmem
  have hmap_n : (gaussianReal 0 1).map (Real.sqrt n * ·) = γn := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hcomp_eq : (fun u : ℝ => Real.exp ((a + (n : ℝ) * b ^ 2 / 2) * u ^ 2)) ∘
      (fun g : ℝ => Real.sqrt n * g) = fun g : ℝ => Real.exp (1 * (w * g ^ 2)) := by
    ext g
    simp only [Function.comp_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), w]
    congr 1
    ring
  have hu_int : Integrable (fun u : ℝ => Real.exp ((a + (n : ℝ) * b ^ 2 / 2) * u ^ 2)) γn := by
    rw [← hmap_n, integrable_map_measure (by fun_prop) (by fun_prop), hcomp_eq]
    exact hu_std_int
  have hu_val : (∫ u : ℝ, Real.exp ((a + (n : ℝ) * b ^ 2 / 2) * u ^ 2) ∂γn) =
      (1 - 2 * (n : ℝ) * a - (n : ℝ) ^ 2 * b ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [← hmap_n, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [← Function.comp_apply
      (f := fun u : ℝ => Real.exp ((a + (n : ℝ) * b ^ 2 / 2) * u ^ 2)), hcomp_eq]
    have hmgf : (∫ g : ℝ, Real.exp (1 * (w * g ^ 2)) ∂(gaussianReal 0 1)) =
        mgf (fun g : ℝ => w * g ^ 2) (gaussianReal 0 1) 1 := rfl
    rw [hmgf, TauCeti.Probability.mgf_mul_sq_gaussianReal hw_lt]
    congr 1
    dsimp [w]
    ring
  have hprod_int : Integrable (fun x : ℝ × ℝ => Real.exp (a * x.1 ^ 2 + b * x.2 * x.1))
      (γn.prod γn) := by
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨.of_forall hz_int, ?_⟩
    have hnorm : (fun u : ℝ => ∫ z : ℝ, ‖Real.exp (a * u ^ 2 + b * z * u)‖ ∂γn) =
        fun u : ℝ => Real.exp ((a + (n : ℝ) * b ^ 2 / 2) * u ^ 2) := by
      ext u
      simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, hz_val u]
    rw [hnorm]
    exact hu_int
  refine ⟨hprod_int, ?_⟩
  rw [integral_prod _ hprod_int]
  simp_rw [hz_val]
  exact hu_val

private def dbSwapEquiv (d n : ℕ) : Database d n ≃ (Fin d → Fin n → ℝ) where
  toFun x k i := x i k
  invFun y i k := y k i
  left_inv x := by ext i k; rfl
  right_inv y := by ext k i; rfl

private def dbSwap (d n : ℕ) : Database d n ≃ᵐ (Fin d → Fin n → ℝ) where
  toEquiv := dbSwapEquiv d n
  measurable_toFun := by
    change Measurable (fun (x : Database d n) k i => x i k)
    fun_prop
  measurable_invFun := by
    change Measurable (fun (y : Fin d → Fin n → ℝ) i k => y k i)
    fun_prop

private lemma measurePreserving_dbSwap (d n : ℕ) :
    MeasurePreserving (dbSwap d n) (stdDatabaseMeasure d n)
      (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  rw [stdDatabaseMeasure_def]
  simp_rw [stdGaussianRow_def]
  induction n with
  | zero =>
    refine ⟨(dbSwap d 0).measurable, ?_⟩
    ext s _
    by_cases hs : s = ∅
    · subst hs
      simp
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hs
      have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y => by
        convert hx
      subst huniv
      simp
  | succ n ih =>
    let μ0 : Measure ℝ := gaussianReal 0 1
    have h1 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin d → ℝ) 0)
        (Measure.pi fun _ : Fin (n + 1) => Measure.pi fun _ : Fin d => μ0)
        ((Measure.pi fun _ : Fin d => μ0).prod
          (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => μ0)) :=
      @measurePreserving_piFinSuccAbove n (fun _ : Fin (n + 1) => Fin d → ℝ) _
        (fun _ : Fin (n + 1) => Measure.pi fun _ : Fin d => μ0) _ 0
    have h2 : MeasurePreserving
        (Prod.map (id : (Fin d → ℝ) → Fin d → ℝ) (dbSwap d n))
        ((Measure.pi fun _ : Fin d => μ0).prod
          (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => μ0))
        ((Measure.pi fun _ : Fin d => μ0).prod
          (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin n => μ0)) :=
      (MeasurePreserving.id _).prod ih
    have h3 : MeasurePreserving
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin n → ℝ) (Fin d)).symm
        ((Measure.pi fun _ : Fin d => μ0).prod
          (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin n => μ0))
        (Measure.pi fun _ : Fin d => μ0.prod (Measure.pi fun _ : Fin n => μ0)) :=
      MeasurePreserving.symm
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin n → ℝ) (Fin d))
        (measurePreserving_arrowProdEquivProdArrow ℝ (Fin n → ℝ) (Fin d)
          (fun _ => μ0) (fun _ => Measure.pi fun _ : Fin n => μ0))
    have h4 : MeasurePreserving
        (fun (w : Fin d → ℝ × (Fin n → ℝ)) (k : Fin d) =>
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (w k))
        (Measure.pi fun _ : Fin d => μ0.prod (Measure.pi fun _ : Fin n => μ0))
        (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin (n + 1) => μ0) :=
      measurePreserving_pi _ _ fun _ =>
        MeasurePreserving.symm
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
          (@measurePreserving_piFinSuccAbove n (fun _ : Fin (n + 1) => ℝ) _
            (fun _ : Fin (n + 1) => μ0) _ 0)
    have hcomp :
        (fun (w : Fin d → ℝ × (Fin n → ℝ)) (k : Fin d) =>
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (w k)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin n → ℝ) (Fin d)).symm ∘
        (Prod.map (id : (Fin d → ℝ) → Fin d → ℝ) (dbSwap d n)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin d → ℝ) 0) =
        dbSwap d (n + 1) := by
      ext x k i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        rfl
    have hmp := ((h4.comp h3).comp h2).comp h1
    simpa only [Function.comp_assoc, hcomp] using hmp

private def pairToColsEquiv (d n : ℕ) :
    DatabasePair d n ≃ (Fin d → (Fin n → ℝ) × (Fin n → ℝ)) where
  toFun p k := (fun i => p.1 i k, fun i => p.2 i k)
  invFun w := (fun i k => (w k).1 i, fun i k => (w k).2 i)
  left_inv p := by ext <;> rfl
  right_inv w := by ext <;> rfl

private def pairToCols (d n : ℕ) :
    DatabasePair d n ≃ᵐ (Fin d → (Fin n → ℝ) × (Fin n → ℝ)) where
  toEquiv := pairToColsEquiv d n
  measurable_toFun := by
    change Measurable (fun (p : DatabasePair d n) k => (fun i => p.1 i k, fun i => p.2 i k))
    fun_prop
  measurable_invFun := by
    change Measurable
      (fun (w : Fin d → (Fin n → ℝ) × (Fin n → ℝ)) => (fun i k => (w k).1 i, fun i k => (w k).2 i))
    fun_prop

private lemma measurePreserving_pairToCols (d n : ℕ) :
    MeasurePreserving (pairToCols d n) (nullMeasure d n)
      (Measure.pi fun _ : Fin d =>
        (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  rw [nullMeasure_def]
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have h1 : MeasurePreserving (Prod.map (dbSwap d n) (dbSwap d n))
      ((stdDatabaseMeasure d n).prod (stdDatabaseMeasure d n))
      ((Measure.pi fun _ : Fin d => ν).prod (Measure.pi fun _ : Fin d => ν)) :=
    (measurePreserving_dbSwap d n).prod (measurePreserving_dbSwap d n)
  have h2 : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ℝ) (Fin n → ℝ) (Fin d)).symm
      ((Measure.pi fun _ : Fin d => ν).prod (Measure.pi fun _ : Fin d => ν))
      (Measure.pi fun _ : Fin d => ν.prod ν) :=
    MeasurePreserving.symm
      (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ℝ) (Fin n → ℝ) (Fin d))
      (measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ) (Fin n → ℝ) (Fin d)
        (fun _ => ν) (fun _ => ν))
  have hcomp :
      ((MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ℝ) (Fin n → ℝ) (Fin d)).symm :
        (Fin d → Fin n → ℝ) × (Fin d → Fin n → ℝ) → Fin d → (Fin n → ℝ) × (Fin n → ℝ)) ∘
      Prod.map (dbSwap d n) (dbSwap d n) = pairToCols d n := by
    ext p k <;> rfl
  have hmp := h2.comp h1
  rwa [hcomp] at hmp

private lemma null_col_quad_mgf (d n : ℕ) {a b : ℝ}
    (hpos : 0 < 1 - 2 * (n : ℝ) * a - (n : ℝ) ^ 2 * b ^ 2) :
    Integrable (fun p : DatabasePair d n =>
        Real.exp (∑ k : Fin d,
          (a * (∑ i : Fin n, p.1 i k) ^ 2 +
            b * (∑ i : Fin n, p.2 i k) * (∑ j : Fin n, p.1 j k))))
        (nullMeasure d n) ∧
      ∫ p : DatabasePair d n,
          Real.exp (∑ k : Fin d,
            (a * (∑ i : Fin n, p.1 i k) ^ 2 +
              b * (∑ i : Fin n, p.2 i k) * (∑ j : Fin n, p.1 j k)))
          ∂(nullMeasure d n) =
        (1 - 2 * (n : ℝ) * a - (n : ℝ) ^ 2 * b ^ 2) ^ (-(d : ℝ) / 2) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let γn : Measure ℝ := gaussianReal 0 n
  have hsum_mp : MeasurePreserving (fun u : Fin n → ℝ => ∑ i, u i) ν γn :=
    ⟨by fun_prop, map_sum_pi_gaussianReal n⟩
  have hpair_mp : MeasurePreserving
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) => (∑ i, x.1 i, ∑ i, x.2 i))
      (ν.prod ν) (γn.prod γn) :=
    hsum_mp.prod hsum_mp
  obtain ⟨h2_int, h2_val⟩ := two_var_gaussian_quad_mgf n hpos
  let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun x => Real.exp (a * (∑ i : Fin n, x.1 i) ^ 2 +
      b * (∑ i : Fin n, x.2 i) * (∑ j : Fin n, x.1 j))
  have hF_comp : F = (fun y : ℝ × ℝ => Real.exp (a * y.1 ^ 2 + b * y.2 * y.1)) ∘
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) => (∑ i, x.1 i, ∑ i, x.2 i)) := rfl
  have hF_int : Integrable F (ν.prod ν) := by
    rw [hF_comp]
    exact hpair_mp.integrable_comp_of_integrable h2_int
  have hF_val : (∫ x, F x ∂(ν.prod ν)) =
      (1 - 2 * (n : ℝ) * a - (n : ℝ) ^ 2 * b ^ 2) ^ (-1 / 2 : ℝ) := by
    have himg :
        (∫ y : ℝ × ℝ, Real.exp (a * y.1 ^ 2 + b * y.2 * y.1)
          ∂((ν.prod ν).map (fun x : (Fin n → ℝ) × (Fin n → ℝ) => (∑ i, x.1 i, ∑ i, x.2 i)))) =
        ∫ x, F x ∂(ν.prod ν) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [← himg, hpair_mp.map_eq]
    exact h2_val
  have hpi_int : Integrable (fun w : Fin d → (Fin n → ℝ) × (Fin n → ℝ) => ∏ k : Fin d, F (w k))
      (Measure.pi fun _ : Fin d => ν.prod ν) :=
    Integrable.fintype_prod fun _ => hF_int
  have hpi_val : (∫ w : Fin d → (Fin n → ℝ) × (Fin n → ℝ), ∏ k : Fin d, F (w k)
      ∂(Measure.pi fun _ : Fin d => ν.prod ν)) =
      (1 - 2 * (n : ℝ) * a - (n : ℝ) ^ 2 * b ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [integral_fintype_prod_eq_pow F, hF_val, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
      Fintype.card_fin]
    congr 1
    ring
  have hmp := measurePreserving_pairToCols d n
  have heq : (fun p : DatabasePair d n =>
      Real.exp (∑ k : Fin d,
        (a * (∑ i : Fin n, p.1 i k) ^ 2 +
          b * (∑ i : Fin n, p.2 i k) * (∑ j : Fin n, p.1 j k)))) =
      (fun w : Fin d → (Fin n → ℝ) × (Fin n → ℝ) => ∏ k : Fin d, F (w k)) ∘
        pairToCols d n := by
    ext p
    simp only [Function.comp_apply, F, Real.exp_sum, pairToCols, pairToColsEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [heq]
  refine ⟨(hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hpi_int, ?_⟩
  have hmeas_prod :
      Measurable (fun w : Fin d → (Fin n → ℝ) × (Fin n → ℝ) => ∏ k : Fin d, F (w k)) :=
    Finset.measurable_prod Finset.univ fun k _ => by
      dsimp [F]
      fun_prop
  have himg2 :
      (∫ w : Fin d → (Fin n → ℝ) × (Fin n → ℝ), ∏ k : Fin d, F (w k)
        ∂((nullMeasure d n).map (pairToCols d n))) =
      ∫ p, ((fun w : Fin d → (Fin n → ℝ) × (Fin n → ℝ) => ∏ k : Fin d, F (w k)) ∘
        pairToCols d n) p ∂(nullMeasure d n) := by
    rw [integral_map (pairToCols d n).measurable.aemeasurable hmeas_prod.aestronglyMeasurable]
    rfl
  rw [← himg2, hmp.map_eq]
  exact hpi_val

private lemma mul_sumInnerProducts_corrMap {d n : ℕ} (ρ₀ ρ₁ lam : ℝ)
    (σ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    lam * sumInnerProducts ρ₀ (corrMap ρ₁ σ p) =
      ∑ k : Fin d,
        ((lam * (Real.sign ρ₀ * ρ₁)) * (∑ i : Fin n, p.1 i k) ^ 2 +
          (lam * (Real.sign ρ₀ * Real.sqrt (1 - ρ₁ ^ 2))) *
            (∑ i : Fin n, p.2 i k) * (∑ j : Fin n, p.1 j k)) := by
  have hlhs :
      lam * sumInnerProducts ρ₀ (corrMap ρ₁ σ p) =
      ∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n,
        lam * (Real.sign ρ₀ * (p.1 i k *
          (ρ₁ * p.1 (σ⁻¹ j) k + Real.sqrt (1 - ρ₁ ^ 2) * p.2 (σ⁻¹ j) k))) := by
    simp only [sumInnerProducts_apply, corrMap_apply, corrStep_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hA :
        (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin d,
          lam * (Real.sign ρ₀ * (p.1 i k *
            (ρ₁ * p.1 (σ⁻¹ j) k + Real.sqrt (1 - ρ₁ ^ 2) * p.2 (σ⁻¹ j) k)))) =
        ∑ j : Fin n, ∑ k : Fin d, ∑ i : Fin n,
          lam * (Real.sign ρ₀ * (p.1 i k *
            (ρ₁ * p.1 (σ⁻¹ j) k + Real.sqrt (1 - ρ₁ ^ 2) * p.2 (σ⁻¹ j) k))) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hA, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hlhs]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hperm1 : (∑ j : Fin n, p.1 (σ⁻¹ j) k) = ∑ j : Fin n, p.1 j k :=
    Equiv.sum_comp σ⁻¹ (fun j => p.1 j k)
  have hperm2 : (∑ j : Fin n, p.2 (σ⁻¹ j) k) = ∑ j : Fin n, p.2 j k :=
    Equiv.sum_comp σ⁻¹ (fun j => p.2 j k)
  have hinner :
      (∑ i : Fin n, ∑ j : Fin n,
        lam * (Real.sign ρ₀ * (p.1 i k *
          (ρ₁ * p.1 (σ⁻¹ j) k + Real.sqrt (1 - ρ₁ ^ 2) * p.2 (σ⁻¹ j) k)))) =
      (lam * (Real.sign ρ₀ * ρ₁)) * (∑ i : Fin n, ∑ j : Fin n, p.1 i k * p.1 (σ⁻¹ j) k) +
        (lam * (Real.sign ρ₀ * Real.sqrt (1 - ρ₁ ^ 2))) *
          (∑ i : Fin n, ∑ j : Fin n, p.1 i k * p.2 (σ⁻¹ j) k) := by
    have hterm : ∀ i j : Fin n,
        lam * (Real.sign ρ₀ * (p.1 i k *
          (ρ₁ * p.1 (σ⁻¹ j) k + Real.sqrt (1 - ρ₁ ^ 2) * p.2 (σ⁻¹ j) k))) =
        (lam * (Real.sign ρ₀ * ρ₁)) * (p.1 i k * p.1 (σ⁻¹ j) k) +
          (lam * (Real.sign ρ₀ * Real.sqrt (1 - ρ₁ ^ 2))) * (p.1 i k * p.2 (σ⁻¹ j) k) := by
      intro i j
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  have hsum1 : (∑ i : Fin n, ∑ j : Fin n, p.1 i k * p.1 (σ⁻¹ j) k) =
      (∑ i : Fin n, p.1 i k) ^ 2 := by
    simp_rw [← Finset.mul_sum, hperm1, ← Finset.sum_mul, sq]
  have hsum2 : (∑ i : Fin n, ∑ j : Fin n, p.1 i k * p.2 (σ⁻¹ j) k) =
      (∑ i : Fin n, p.2 i k) * (∑ j : Fin n, p.1 j k) := by
    simp_rw [← Finset.mul_sum, hperm2, ← Finset.sum_mul]
    ring
  rw [hinner, hsum1, hsum2]
  ring

private lemma mgf_sumInnerProducts_alt_param (d n : ℕ) {ρ₀ ρ₁ lam : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (hρ₁ : |ρ₁| ≤ 1) (σ : Equiv.Perm (Fin n))
    (hpos : 0 < 1 - 2 * (n : ℝ) * lam * (Real.sign ρ₀ * ρ₁) -
      (n : ℝ) ^ 2 * lam ^ 2 * (1 - ρ₁ ^ 2)) :
    Integrable (fun p => Real.exp (lam * sumInnerProducts ρ₀ p)) (altMeasure d n ρ₁ σ) ∧
      ∫ p, Real.exp (lam * sumInnerProducts ρ₀ p) ∂(altMeasure d n ρ₁ σ) =
        (1 - 2 * (n : ℝ) * lam * (Real.sign ρ₀ * ρ₁) -
          (n : ℝ) ^ 2 * lam ^ 2 * (1 - ρ₁ ^ 2)) ^ (-(d : ℝ) / 2) := by
  let a : ℝ := lam * (Real.sign ρ₀ * ρ₁)
  let b : ℝ := lam * (Real.sign ρ₀ * Real.sqrt (1 - ρ₁ ^ 2))
  have h1ρ : 0 ≤ 1 - ρ₁ ^ 2 := by nlinarith [abs_le.mp hρ₁]
  have hb_sq : b ^ 2 = lam ^ 2 * (1 - ρ₁ ^ 2) := by
    dsimp [b]
    rw [mul_pow, mul_pow, sign_sq_eq_one_of_ne_zero hρ₀, Real.sq_sqrt h1ρ]
    ring
  have hab_pos : 0 < 1 - 2 * (n : ℝ) * a - (n : ℝ) ^ 2 * b ^ 2 := by
    dsimp [a]
    rw [hb_sq]
    linarith
  obtain ⟨hint, hval⟩ := null_col_quad_mgf d n hab_pos
  have hcomp : (fun p => Real.exp (lam * sumInnerProducts ρ₀ p)) ∘ corrMap ρ₁ σ =
      fun p : DatabasePair d n =>
        Real.exp (∑ k : Fin d,
          (a * (∑ i : Fin n, p.1 i k) ^ 2 +
            b * (∑ i : Fin n, p.2 i k) * (∑ j : Fin n, p.1 j k))) := by
    ext p
    simp only [Function.comp_apply, mul_sumInnerProducts_corrMap, a, b]
  have hmeas_exp : AEMeasurable (fun p : DatabasePair d n =>
      Real.exp (lam * sumInnerProducts ρ₀ p)) ((nullMeasure d n).map (corrMap ρ₁ σ)) :=
    (measurable_exp.comp (measurable_const.mul (measurable_sumInnerProducts d n ρ₀))).aemeasurable
  rw [altMeasure_def]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hmeas_exp.aestronglyMeasurable
      (measurable_corrMap ρ₁ σ).aemeasurable, hcomp]
    exact hint
  · rw [integral_map (measurable_corrMap ρ₁ σ).aemeasurable hmeas_exp.aestronglyMeasurable]
    change ∫ p, ((fun q => Real.exp (lam * sumInnerProducts ρ₀ q)) ∘ corrMap ρ₁ σ) p
      ∂(nullMeasure d n) = _
    rw [hcomp, hval]
    congr 1
    dsimp [a]
    rw [hb_sq]
    ring

/-- Moment-generating function and exponential integrability of `sumInnerProducts` under the
alternate hypothesis `altMeasure d n ρ σ` in terms of positivity of the quadratic discriminant. -/
theorem mgf_sumInnerProducts_alt_of_pos (d n : ℕ) {ρ lam : ℝ} (hρ0 : ρ ≠ 0) (hρ : |ρ| ≤ 1)
    (σ : Equiv.Perm (Fin n))
    (hpos : 0 < 1 - 2 * (n : ℝ) * lam * |ρ| - (n : ℝ) ^ 2 * lam ^ 2 * (1 - ρ ^ 2)) :
    Integrable (fun p => Real.exp (lam * sumInnerProducts ρ p)) (altMeasure d n ρ σ) ∧
      ∫ p, Real.exp (lam * sumInnerProducts ρ p) ∂(altMeasure d n ρ σ) =
        (1 - 2 * (n : ℝ) * lam * |ρ| -
          (n : ℝ) ^ 2 * lam ^ 2 * (1 - ρ ^ 2)) ^ (-(d : ℝ) / 2) := by
  have hsign : Real.sign ρ * ρ = |ρ| := by
    rcases lt_or_gt_of_ne hρ0 with hneg | hpos'
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
      ring
    · rw [Real.sign_of_pos hpos', abs_of_pos hpos']
      ring
  rw [← hsign] at hpos ⊢
  exact mgf_sumInnerProducts_alt_param d n hρ0 hρ σ hpos

/-- Moment-generating function and exponential integrability of `sumInnerProducts` under the
alternate hypothesis `altMeasure d n ρ σ`. -/
theorem mgf_sumInnerProducts_alt (d : ℕ) {n : ℕ} (hn : 1 ≤ n) {ρ lam : ℝ}
    (hρ0 : ρ ≠ 0) (hρ : |ρ| < 1)
    (hlam_low : -1 / ((n : ℝ) * (1 - |ρ|)) < lam)
    (hlam_high : lam < 1 / ((n : ℝ) * (1 + |ρ|)))
    (σ : Equiv.Perm (Fin n)) :
    Integrable (fun p => Real.exp (lam * sumInnerProducts ρ p)) (altMeasure d n ρ σ) ∧
      ∫ p, Real.exp (lam * sumInnerProducts ρ p) ∂(altMeasure d n ρ σ) =
        (1 - 2 * (n : ℝ) * lam * |ρ| -
          (n : ℝ) ^ 2 * lam ^ 2 * (1 - ρ ^ 2)) ^ (-(d : ℝ) / 2) :=
  mgf_sumInnerProducts_alt_of_pos d n hρ0 hρ.le σ
    ((one_sub_two_mul_abs_sub_sq_pos_iff hn hρ).mpr ⟨hlam_low, hlam_high⟩)

/-- Moment-generating function and exponential integrability of `sumInnerProducts` under the
null hypothesis `nullMeasure d n` in terms of `0 < 1 - n ^ 2 * lam ^ 2`. -/
theorem mgf_sumInnerProducts_null_of_pos (d n : ℕ) {ρ lam : ℝ} (hρ0 : ρ ≠ 0)
    (hpos : 0 < 1 - (n : ℝ) ^ 2 * lam ^ 2) :
    Integrable (fun p => Real.exp (lam * sumInnerProducts ρ p)) (nullMeasure d n) ∧
      ∫ p, Real.exp (lam * sumInnerProducts ρ p) ∂(nullMeasure d n) =
        (1 - (n : ℝ) ^ 2 * lam ^ 2) ^ (-(d : ℝ) / 2) := by
  have h := mgf_sumInnerProducts_alt_param d n (ρ₀ := ρ) (ρ₁ := 0) hρ0
    (by norm_num : |(0 : ℝ)| ≤ 1) 1 (by simpa using hpos)
  rw [altMeasure_zero_eq_nullMeasure] at h
  have hsimp :
      1 - 2 * (n : ℝ) * lam * (Real.sign ρ * 0) -
        (n : ℝ) ^ 2 * lam ^ 2 * (1 - (0 : ℝ) ^ 2) =
      1 - (n : ℝ) ^ 2 * lam ^ 2 := by
    ring
  rw [hsimp] at h
  exact h

/-- Moment-generating function and exponential integrability of `sumInnerProducts` under the
null hypothesis `nullMeasure d n`. -/
theorem mgf_sumInnerProducts_null (d : ℕ) {n : ℕ} (hn : 1 ≤ n) {ρ lam : ℝ}
    (hρ0 : ρ ≠ 0) (hlam : |lam| < 1 / (n : ℝ)) :
    Integrable (fun p => Real.exp (lam * sumInnerProducts ρ p)) (nullMeasure d n) ∧
      ∫ p, Real.exp (lam * sumInnerProducts ρ p) ∂(nullMeasure d n) =
        (1 - (n : ℝ) ^ 2 * lam ^ 2) ^ (-(d : ℝ) / 2) :=
  mgf_sumInnerProducts_null_of_pos d n hρ0 ((one_sub_sq_mul_sq_pos_iff hn).mpr hlam)

/-! ### Chernoff Bounds and Detection Achievability -/

/-- Chernoff upper bound on the false-alarm probability of the threshold test at
`t = √γ * (d * n / 2)`. -/
theorem falseAlarmProb_thresholdTest_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (ρ : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    falseAlarmProb (thresholdTest (d := d) (n := n) ρ (Real.sqrt γ * ((d : ℝ) * n / 2))) ≤
      Real.exp (-(d : ℝ) / 2 * gFA γ) := by
  set t : ℝ := Real.sqrt γ * ((d : ℝ) * n / 2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t := by positivity
  by_cases hρ : ρ = 0
  · subst hρ
    rw [falseAlarmProb_thresholdTest]
    have hempty : {p : DatabasePair d n | t ≤ sumInnerProducts 0 p} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, sumInnerProducts_apply, Real.sign_zero, zero_mul,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact ht_pos
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · set a : ℝ := -t / (n : ℝ)
    have ha_neg : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ht_pos) hn_pos
    have ha_ne : a ≠ 0 := ha_neg.ne
    set x : ℝ := minimizeGMinimizer d a
    have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := minimizeGMinimizer_mem_Ioo hd_pos ha_ne
    have hax_neg : a * x < 0 := mul_minimizeGMinimizer_neg hd_pos ha_ne
    have hx_pos : 0 < x := pos_of_mul_neg_right hax_neg ha_neg.le
    set lam : ℝ := x / (n : ℝ)
    have hlam_pos : 0 < lam := div_pos hx_pos hn_pos
    have hlam_abs : |lam| < 1 / (n : ℝ) := by
      rw [abs_of_pos hlam_pos]
      exact div_lt_div_of_pos_right hx_Ioo.2 hn_pos
    obtain ⟨hint, hmgf⟩ := mgf_sumInnerProducts_null d hn hρ hlam_abs
    rw [falseAlarmProb_thresholdTest]
    have hchernoff := measure_ge_le_exp_mul_mgf t hlam_pos.le hint
    have hmgf_eq : mgf (sumInnerProducts ρ) (nullMeasure d n) lam =
        (1 - (n : ℝ) ^ 2 * lam ^ 2) ^ (-(d : ℝ) / 2) := hmgf
    have hx_sq : 0 < 1 - x ^ 2 := by nlinarith [hx_Ioo.1, hx_Ioo.2]
    have hnx : (n : ℝ) ^ 2 * lam ^ 2 = x ^ 2 := by
      dsimp [lam]
      field_simp
    have hrpow : (1 - x ^ 2) ^ (-(d : ℝ) / 2) =
        Real.exp (((d : ℝ) / 2) * Real.log (1 / (1 - x ^ 2))) := by
      rw [Real.rpow_def_of_pos hx_sq, one_div, Real.log_inv]
      ring_nf
    have hlam_t : -lam * t = a * x := by
      dsimp [lam, a]
      ring
    have hobj : Real.exp (-lam * t) * mgf (sumInnerProducts ρ) (nullMeasure d n) lam =
        Real.exp (minimizeGObjective d a x) := by
      rw [hmgf_eq, hnx, hrpow, hlam_t, ← Real.exp_add, minimizeGObjective_def]
    have hval := minimizeG_value_at_minimizer hd_pos ha_ne
    have hγ_eq : (2 * a / (d : ℝ)) ^ 2 = γ := by
      have h2a : 2 * a / (d : ℝ) = -Real.sqrt γ := by
        dsimp [a, t]
        field_simp
      rw [h2a, neg_sq, Real.sq_sqrt hγ.le]
    have hlog_fa : Real.log ((Real.sqrt ((2 * a / (d : ℝ)) ^ 2 + 1) + 1) / 2) =
        Real.log ((1 + Real.sqrt (1 + γ)) / 2) := by
      rw [hγ_eq, add_comm γ 1, add_comm (Real.sqrt (1 + γ)) 1]
    have hsqrt_fa : Real.sqrt ((2 * a / (d : ℝ)) ^ 2 + 1) = Real.sqrt (1 + γ) := by
      rw [hγ_eq, add_comm γ 1]
    have hexp_eq : minimizeGObjective d a x = -(d : ℝ) / 2 * gFA γ := by
      change minimizeGObjective d a (minimizeGMinimizer d a) = _
      rw [hval, hlog_fa, hsqrt_fa, gFA_apply]
      ring
    rw [hobj, hexp_eq] at hchernoff
    exact hchernoff

/-- Chernoff upper bound on the missed-detection probability of the threshold test at
`t = √γ * (d * n / 2)`. -/
theorem missedDetectionProb_thresholdTest_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm (Fin n))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) (4 * ρ ^ 2)) :
    missedDetectionProb ρ σ (thresholdTest (d := d) (n := n) ρ (Real.sqrt γ * ((d : ℝ) * n / 2))) ≤
      Real.exp (-(d : ℝ) / 2 * gMD ρ γ) := by
  rcases hγ with ⟨hγ0, hγ4⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ_sq_pos : 0 < ρ ^ 2 := by linarith
  have hρ0 : ρ ≠ 0 := sq_pos_iff.mp hρ_sq_pos
  have hρ_abs_pos : 0 < |ρ| := abs_pos.mpr hρ0
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  set t : ℝ := Real.sqrt γ * ((d : ℝ) * n / 2)
  have ht_pos : 0 < t := by positivity
  set a : ℝ := t / ((n : ℝ) * (1 - ρ ^ 2))
  have ha_pos : 0 < a := by positivity
  set x : ℝ := minimizeGMinimizer d a
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := minimizeGMinimizer_mem_Ioo hd_pos ha_pos.ne'
  have hx_gt_neg_abs : -|ρ| < x := by
    change -|ρ| < minimizeGMinimizer d a
    rw [minimizeGMinimizer_def, Real.sign_of_pos ha_pos, one_mul]
    set s : ℝ := (d : ℝ) / (2 * a)
    have hs_eq : s = (1 - ρ ^ 2) / Real.sqrt γ := by
      dsimp [s, a, t]
      field_simp
    have hs_pos : 0 < s := by positivity
    have hlt : Real.sqrt (1 + s ^ 2) < |ρ| + s := by
      refine (Real.sqrt_lt (by positivity) (by positivity)).mpr ?_
      have hsqrt_γ : Real.sqrt γ < 2 * |ρ| := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * |ρ|)]
        refine Real.sqrt_lt_sqrt hγ0.le ?_
        rw [mul_pow, sq_abs]
        linarith
      have hdiff : (|ρ| + s) ^ 2 - (1 + s ^ 2) =
          (1 - ρ ^ 2) * (2 * |ρ| - Real.sqrt γ) / Real.sqrt γ := by
        rw [hs_eq]
        have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
        have hsqrt_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
        field_simp
        ring_nf
        rw [sq_abs, hsq]
        ring
      have hpos_diff : 0 < (1 - ρ ^ 2) * (2 * |ρ| - Real.sqrt γ) / Real.sqrt γ := by
        have h2 : 0 < 2 * |ρ| - Real.sqrt γ := sub_pos.mpr hsqrt_γ
        positivity
      linarith
    linarith
  set lam : ℝ := (x + |ρ|) / ((n : ℝ) * (1 - ρ ^ 2))
  have hlam_pos : 0 < lam := div_pos (by linarith) (mul_pos hn_pos h1ρ)
  have hlam_low : -1 / ((n : ℝ) * (1 - |ρ|)) < -lam := by
    have h1m : 0 < 1 - |ρ| := sub_pos.mpr hρ
    have h1p : 0 < 1 + |ρ| := by linarith
    have h1ρ_fac : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by
      rw [← sq_abs ρ]
      ring
    have hlam_lt : lam < 1 / ((n : ℝ) * (1 - |ρ|)) := by
      dsimp [lam]
      rw [h1ρ_fac, div_lt_div_iff₀ (mul_pos hn_pos (mul_pos h1m h1p)) (mul_pos hn_pos h1m)]
      have h1x : 0 < 1 - x := sub_pos.mpr hx_Ioo.2
      nlinarith [mul_pos hn_pos (mul_pos h1m h1x)]
    rw [neg_div]
    exact neg_lt_neg hlam_lt
  have hlam_high : -lam < 1 / ((n : ℝ) * (1 + |ρ|)) := by
    have h1p : 0 < 1 + |ρ| := by linarith
    have hrhs_pos : 0 < 1 / ((n : ℝ) * (1 + |ρ|)) := div_pos zero_lt_one (mul_pos hn_pos h1p)
    linarith
  obtain ⟨hint, hmgf⟩ := mgf_sumInnerProducts_alt d hn hρ0 hρ hlam_low hlam_high σ
  rw [missedDetectionProb_thresholdTest]
  have hmono : (altMeasure d n ρ σ).real {p | sumInnerProducts ρ p < t} ≤
      (altMeasure d n ρ σ).real {p | sumInnerProducts ρ p ≤ t} := by
    refine measureReal_mono (fun p hp => ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact hp.le
  have hchernoff := measure_le_le_exp_mul_mgf t (t := -lam) (by linarith) hint
  have hmgf_eq : mgf (sumInnerProducts ρ) (altMeasure d n ρ σ) (-lam) =
      (1 - 2 * (n : ℝ) * (-lam) * |ρ| -
        (n : ℝ) ^ 2 * (-lam) ^ 2 * (1 - ρ ^ 2)) ^ (-(d : ℝ) / 2) := hmgf
  have hdisc_eq :
      1 - 2 * (n : ℝ) * (-lam) * |ρ| - (n : ℝ) ^ 2 * (-lam) ^ 2 * (1 - ρ ^ 2) =
        (1 - x ^ 2) / (1 - ρ ^ 2) := by
    have hnx : (n : ℝ) * (1 - ρ ^ 2) * lam - |ρ| = x := by
      dsimp [lam]
      field_simp
      ring
    have h1 : 1 - 2 * (n : ℝ) * (-lam) * |ρ| - (n : ℝ) ^ 2 * (-lam) ^ 2 * (1 - ρ ^ 2) =
        (1 - ((n : ℝ) * (1 - ρ ^ 2) * lam - |ρ|) ^ 2) / (1 - ρ ^ 2) := by
      rw [eq_div_iff h1ρ.ne']
      calc
        (1 - 2 * (n : ℝ) * (-lam) * |ρ| - (n : ℝ) ^ 2 * (-lam) ^ 2 * (1 - ρ ^ 2)) * (1 - ρ ^ 2)
            = 1 - ρ ^ 2 + 2 * (n : ℝ) * lam * |ρ| * (1 - ρ ^ 2) -
                (n : ℝ) ^ 2 * lam ^ 2 * (1 - ρ ^ 2) ^ 2 := by ring
        _ = 1 - |ρ| ^ 2 + 2 * (n : ℝ) * lam * |ρ| * (1 - ρ ^ 2) -
                (n : ℝ) ^ 2 * lam ^ 2 * (1 - ρ ^ 2) ^ 2 := by rw [sq_abs]
        _ = 1 - ((n : ℝ) * (1 - ρ ^ 2) * lam - |ρ|) ^ 2 := by ring
    rw [h1, hnx]
  have hx_sq : 0 < 1 - x ^ 2 := by nlinarith [hx_Ioo.1, hx_Ioo.2]
  have hquot_pos : 0 < (1 - x ^ 2) / (1 - ρ ^ 2) := div_pos hx_sq h1ρ
  have hrpow : ((1 - x ^ 2) / (1 - ρ ^ 2)) ^ (-(d : ℝ) / 2) =
      Real.exp (((d : ℝ) / 2) * Real.log (1 / (1 - x ^ 2)) +
        ((d : ℝ) / 2) * Real.log (1 - ρ ^ 2)) := by
    rw [Real.rpow_def_of_pos hquot_pos, Real.log_div hx_sq.ne' h1ρ.ne', one_div, Real.log_inv]
    ring_nf
  have hlam_t : -(-lam) * t = a * x + t * |ρ| / ((n : ℝ) * (1 - ρ ^ 2)) := by
    dsimp [lam, a]
    ring
  have hobj : Real.exp (-(-lam) * t) * mgf (sumInnerProducts ρ) (altMeasure d n ρ σ) (-lam) =
      Real.exp (minimizeGObjective d a x +
        (t * |ρ| / ((n : ℝ) * (1 - ρ ^ 2)) + ((d : ℝ) / 2) * Real.log (1 - ρ ^ 2))) := by
    rw [hmgf_eq, hdisc_eq, hrpow, hlam_t, ← Real.exp_add, minimizeGObjective_def]
    congr 1
    ring
  have hval := minimizeG_value_at_minimizer hd_pos ha_pos.ne'
  set R : ℝ := Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_id : Real.sqrt ((2 * a / (d : ℝ)) ^ 2 + 1) = R / (1 - ρ ^ 2) := by
    have h2a : (2 * a / (d : ℝ)) ^ 2 + 1 = ((1 - ρ ^ 2) ^ 2 + γ) / (1 - ρ ^ 2) ^ 2 := by
      have hlin : 2 * a / (d : ℝ) = Real.sqrt γ / (1 - ρ ^ 2) := by
        dsimp [a, t]
        field_simp
      rw [hlin, div_pow, Real.sq_sqrt hγ0.le]
      field_simp
      ring
    rw [h2a, Real.sqrt_div (by positivity), Real.sqrt_sq h1ρ.le]
  have hlog_id :
      Real.log ((R / (1 - ρ ^ 2) + 1) / 2) + Real.log (1 - ρ ^ 2) =
        Real.log ((1 - ρ ^ 2 + R) / 2) := by
    have harg1 : 0 < (R / (1 - ρ ^ 2) + 1) / 2 := by positivity
    rw [← Real.log_mul harg1.ne' h1ρ.ne']
    congr 1
    field_simp
    ring
  have ht_rho : t * |ρ| / ((n : ℝ) * (1 - ρ ^ 2)) =
      ((d : ℝ) / 2) * (Real.sqrt (ρ ^ 2 * γ) / (1 - ρ ^ 2)) := by
    have hsqrt_prod : Real.sqrt (ρ ^ 2 * γ) = |ρ| * Real.sqrt γ := by
      rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq_eq_abs]
    rw [hsqrt_prod]
    dsimp [t]
    field_simp
  have hexp_eq :
      minimizeGObjective d a x +
          (t * |ρ| / ((n : ℝ) * (1 - ρ ^ 2)) + ((d : ℝ) / 2) * Real.log (1 - ρ ^ 2)) =
        -(d : ℝ) / 2 * gMD ρ γ := by
    change minimizeGObjective d a (minimizeGMinimizer d a) + _ = _
    rw [hval, hsqrt_id, ht_rho]
    have hrearr :
        ((d : ℝ) / 2) * (Real.log ((R / (1 - ρ ^ 2) + 1) / 2) + 1 - R / (1 - ρ ^ 2)) +
          (((d : ℝ) / 2) * (Real.sqrt (ρ ^ 2 * γ) / (1 - ρ ^ 2)) +
            ((d : ℝ) / 2) * Real.log (1 - ρ ^ 2)) =
        ((d : ℝ) / 2) * ((Real.log ((R / (1 - ρ ^ 2) + 1) / 2) + Real.log (1 - ρ ^ 2)) + 1 -
          (R - Real.sqrt (ρ ^ 2 * γ)) / (1 - ρ ^ 2)) := by
      ring
    rw [hrearr, hlog_id, gMD_apply]
    dsimp [R]
    ring
  rw [hobj, hexp_eq] at hchernoff
  exact hmono.trans hchernoff

/-- Pointwise detection achievability bound: for every `γ ∈ (0, 4 ρ ^ 2)`, the optimal threshold
detection risk is bounded above by `thm1Objective d ρ γ`. -/
theorem detection_achievability_pointwise (d n : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    {ρ : ℝ} (hρ_lt : |ρ| < 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) (4 * ρ ^ 2)) :
    optThresholdDetectionRisk d n ρ ≤ thm1Objective d ρ γ := by
  set t : ℝ := Real.sqrt γ * ((d : ℝ) * n / 2)
  have hle := optThresholdDetectionRisk_le d n ρ t
  rw [detectionRisk_thresholdTest] at hle
  have hFA := falseAlarmProb_thresholdTest_le hd hn ρ hγ.1
  have hMD := missedDetectionProb_thresholdTest_le hd hn hρ_lt 1 hγ
  rw [thm1Objective_apply]
  exact hle.trans (add_le_add hFA hMD)

/-- Infimum detection achievability bound: the optimal threshold detection risk is bounded above
by the infimum of `thm1Objective d ρ γ` over `γ ∈ (0, 4 ρ ^ 2)`. -/
theorem detection_achievability_inf (d n : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    {ρ : ℝ} (hρ_pos : 0 < |ρ|) (hρ_lt : |ρ| < 1) :
    optThresholdDetectionRisk d n ρ ≤
      sInf ((thm1Objective d ρ) '' Set.Ioo (0 : ℝ) (4 * ρ ^ 2)) := by
  have hρ_sq_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hρ_pos)
  have hnonempty : ((thm1Objective d ρ) '' Set.Ioo (0 : ℝ) (4 * ρ ^ 2)).Nonempty :=
    ⟨thm1Objective d ρ (ρ ^ 2), ρ ^ 2, ⟨hρ_sq_pos, by linarith⟩, rfl⟩
  refine le_csInf hnonempty ?_
  rintro y ⟨γ, hγ, rfl⟩
  exact detection_achievability_pointwise d n hn hd hρ_lt hγ

/-! ### Closed-Form Exponential Bound and Asymptotic Vanishing -/

/-- Quadratic lower bound `((√2 - 1) / 2) * γ ≤ gFA γ` on `[0, 1]`. -/
theorem gFA_lower_bound {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ((Real.sqrt 2 - 1) / 2) * γ ≤ gFA γ := by
  rcases hγ with ⟨hγ0, hγ1⟩
  set s : ℝ := Real.sqrt (1 + γ)
  have hs_ge : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_le : s ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  have hs_sq : s ^ 2 = 1 + γ := Real.sq_sqrt (by linarith)
  have harg_pos : 0 < (1 + s) / 2 := by linarith
  have hlog_le : Real.log ((1 + s) / 2) ≤ (s - 1) / 2 := by
    have h := Real.log_le_sub_one_of_pos harg_pos
    linarith
  have hgFA_ge : (s - 1) / 2 ≤ gFA γ := by
    rw [gFA_apply]
    change (s - 1) / 2 ≤ s - 1 - Real.log ((1 + s) / 2)
    linarith
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff : (s - 1) - (Real.sqrt 2 - 1) * γ =
      (s - 1) * (Real.sqrt 2 - 1) * (Real.sqrt 2 - s) := by
    have hγ_eq : γ = s ^ 2 - 1 := by linarith
    have h1 : (Real.sqrt 2 - 1) * (Real.sqrt 2 - s) = 1 - (Real.sqrt 2 - 1) * (s + 1) := by
      calc
        (Real.sqrt 2 - 1) * (Real.sqrt 2 - s)
            = Real.sqrt 2 ^ 2 - 1 - (Real.sqrt 2 - 1) * (s + 1) := by ring
        _ = 2 - 1 - (Real.sqrt 2 - 1) * (s + 1) := by rw [h2_sq]
        _ = 1 - (Real.sqrt 2 - 1) * (s + 1) := by ring
    rw [hγ_eq]
    calc
      (s - 1) - (Real.sqrt 2 - 1) * (s ^ 2 - 1)
          = (s - 1) * (1 - (Real.sqrt 2 - 1) * (s + 1)) := by ring
      _ = (s - 1) * ((Real.sqrt 2 - 1) * (Real.sqrt 2 - s)) := by rw [h1]
      _ = (s - 1) * (Real.sqrt 2 - 1) * (Real.sqrt 2 - s) := by ring
  have hnonneg : 0 ≤ (s - 1) * (Real.sqrt 2 - 1) * (Real.sqrt 2 - s) := by
    have h1 : 0 ≤ s - 1 := sub_nonneg.mpr hs_ge
    have h2 : 0 ≤ Real.sqrt 2 - 1 := sub_nonneg.mpr (hs_ge.trans hs_le)
    have h3 : 0 ≤ Real.sqrt 2 - s := sub_nonneg.mpr hs_le
    positivity
  linarith

/-- Quadratic lower bound `ρ ^ 2 / 30 ≤ gMD ρ (ρ ^ 2)` for `0 < |ρ| < 1`. -/
theorem gMD_sq_lower_bound {ρ : ℝ} (hρ_pos : 0 < |ρ|) (hρ_lt : |ρ| < 1) :
    ρ ^ 2 / 30 ≤ gMD ρ (ρ ^ 2) := by
  set x : ℝ := ρ ^ 2
  have hx0 : 0 < x := sq_pos_of_ne_zero (abs_pos.mp hρ_pos)
  have hx1 : x < 1 := by nlinarith [abs_lt.mp hρ_lt]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1px : 0 < 1 + x := by linarith
  have hquad : 0 < 1 - x + x ^ 2 := by nlinarith [sq_nonneg (1 - x)]
  have h_ach := ach_f_func ⟨hx0, hx1⟩
  have hgFA_ge := gFA_lower_bound ⟨hx0.le, hx1.le⟩
  have hlog_eq :
      Real.log ((Real.sqrt (1 - x + x ^ 2) + 1 - x) / (Real.sqrt (1 + x) + 1)) =
        Real.log ((1 - x + Real.sqrt ((1 - x) ^ 2 + x)) / 2) -
          Real.log ((1 + Real.sqrt (1 + x)) / 2) := by
    have h1 : 0 < (1 - x + Real.sqrt ((1 - x) ^ 2 + x)) / 2 := by
      have hsq_eq : (1 - x) ^ 2 + x = 1 - x + x ^ 2 := by ring
      rw [hsq_eq]
      positivity
    have h2 : 0 < (1 + Real.sqrt (1 + x)) / 2 := by positivity
    rw [← Real.log_div h1.ne' h2.ne']
    congr 1
    have hsq_eq : (1 - x) ^ 2 + x = 1 - x + x ^ 2 := by ring
    rw [hsq_eq]
    have hden : Real.sqrt (1 + x) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hdiff_eq : gFA x - gMD ρ x =
      Real.log ((Real.sqrt (1 - x + x ^ 2) + 1 - x) / (Real.sqrt (1 + x) + 1)) +
        (1 / (1 - x)) * (x - Real.sqrt (1 - x + x ^ 2)) + Real.sqrt (1 + x) := by
    rw [gFA_apply, gMD_apply]
    change Real.sqrt (1 + x) - 1 - Real.log ((1 + Real.sqrt (1 + x)) / 2) -
      ((Real.sqrt ((1 - x) ^ 2 + x) - Real.sqrt (x * x)) / (1 - x) - 1 -
        Real.log ((1 - x + Real.sqrt ((1 - x) ^ 2 + x)) / 2)) = _
    have hsq_eq : (1 - x) ^ 2 + x = 1 - x + x ^ 2 := by ring
    have hsqrt_xx : Real.sqrt (x * x) = x := Real.sqrt_mul_self hx0.le
    rw [hlog_eq, hsq_eq, hsqrt_xx]
    have h1x_ne : 1 - x ≠ 0 := h1x.ne'
    field_simp
    ring
  have hgMD_ge : ((Real.sqrt 2 - 1) / 2 - (Real.sqrt 2 - 1) ^ 2) * x ≤ gMD ρ x := by
    linarith
  have hconst : (1 / 30 : ℝ) ≤ (Real.sqrt 2 - 1) / 2 - (Real.sqrt 2 - 1) ^ 2 := by
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h_rew : (Real.sqrt 2 - 1) / 2 - (Real.sqrt 2 - 1) ^ 2 = (5 * Real.sqrt 2 - 7) / 2 := by
      ring_nf
      rw [h2_sq]
      ring
    have h_sqrt2 : (106 : ℝ) ≤ 75 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 106),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 75 * Real.sqrt 2), mul_pow, h2_sq]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hmul : (1 / 30 : ℝ) * x ≤ ((Real.sqrt 2 - 1) / 2 - (Real.sqrt 2 - 1) ^ 2) * x :=
    mul_le_mul_of_nonneg_right hconst hx0.le
  linarith

/-- Closed-form exponential upper bound on `optThresholdDetectionRisk d n ρ`. -/
theorem detection_achievability_exp (d n : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    {ρ : ℝ} (hρ_pos : 0 < |ρ|) (hρ_lt : |ρ| < 1) :
    optThresholdDetectionRisk d n ρ ≤ 2 * Real.exp (-(d : ℝ) * ρ ^ 2 / 60) := by
  have hρ_sq_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hρ_pos)
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ_lt]
  have hpt := detection_achievability_pointwise d n hn hd hρ_lt
    (γ := ρ ^ 2) ⟨hρ_sq_pos, by linarith⟩
  rw [thm1Objective_apply] at hpt
  have hgFA_ge : ρ ^ 2 / 30 ≤ gFA (ρ ^ 2) := by
    have h1 := gFA_lower_bound ⟨hρ_sq_pos.le, hρ_sq_lt.le⟩
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h_sqrt2 : (16 : ℝ) ≤ 15 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 15 * Real.sqrt 2), mul_pow, h2_sq]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hconst : (1 / 30 : ℝ) ≤ (Real.sqrt 2 - 1) / 2 := by linarith
    have hmul : (1 / 30 : ℝ) * ρ ^ 2 ≤ ((Real.sqrt 2 - 1) / 2) * ρ ^ 2 :=
      mul_le_mul_of_nonneg_right hconst hρ_sq_pos.le
    linarith
  have hgMD_ge : ρ ^ 2 / 30 ≤ gMD ρ (ρ ^ 2) := gMD_sq_lower_bound hρ_pos hρ_lt
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hexp1 : Real.exp (-(d : ℝ) / 2 * gFA (ρ ^ 2)) ≤
      Real.exp (-(d : ℝ) * ρ ^ 2 / 60) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : (d : ℝ) / 2 * (ρ ^ 2 / 30) ≤ (d : ℝ) / 2 * gFA (ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hgFA_ge hd_nonneg
    linarith
  have hexp2 : Real.exp (-(d : ℝ) / 2 * gMD ρ (ρ ^ 2)) ≤
      Real.exp (-(d : ℝ) * ρ ^ 2 / 60) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : (d : ℝ) / 2 * (ρ ^ 2 / 30) ≤ (d : ℝ) / 2 * gMD ρ (ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hgMD_ge hd_nonneg
    linarith
  linarith

/-- Second step of the Theorem 1 bound:
`sInf ((thm1Objective d ρ) '' Set.Ioo 0 (4 * ρ ^ 2)) ≤ 2 * Real.exp (-(d : ℝ) * ρ ^ 2 / 60)`. -/
theorem sInf_thm1Objective_le_exp (d : ℕ) {ρ : ℝ} (hρ_pos : 0 < |ρ|) (hρ_lt : |ρ| < 1) :
    sInf ((thm1Objective d ρ) '' Set.Ioo (0 : ℝ) (4 * ρ ^ 2)) ≤
      2 * Real.exp (-(d : ℝ) * ρ ^ 2 / 60) := by
  have hρ_sq_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hρ_pos)
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ_lt]
  have hle : sInf ((thm1Objective d ρ) '' Set.Ioo (0 : ℝ) (4 * ρ ^ 2)) ≤
      thm1Objective d ρ (ρ ^ 2) :=
    sInf_thm1Objective_le_at_sq d (abs_pos.mp hρ_pos)
  rw [thm1Objective_apply] at hle
  have hgFA_ge : ρ ^ 2 / 30 ≤ gFA (ρ ^ 2) := by
    have h1 := gFA_lower_bound ⟨hρ_sq_pos.le, hρ_sq_lt.le⟩
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h_sqrt2 : (16 : ℝ) ≤ 15 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 15 * Real.sqrt 2), mul_pow, h2_sq]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hconst : (1 / 30 : ℝ) ≤ (Real.sqrt 2 - 1) / 2 := by linarith
    have hmul : (1 / 30 : ℝ) * ρ ^ 2 ≤ ((Real.sqrt 2 - 1) / 2) * ρ ^ 2 :=
      mul_le_mul_of_nonneg_right hconst hρ_sq_pos.le
    linarith
  have hgMD_ge : ρ ^ 2 / 30 ≤ gMD ρ (ρ ^ 2) := gMD_sq_lower_bound hρ_pos hρ_lt
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hexp1 : Real.exp (-(d : ℝ) / 2 * gFA (ρ ^ 2)) ≤
      Real.exp (-(d : ℝ) * ρ ^ 2 / 60) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : (d : ℝ) / 2 * (ρ ^ 2 / 30) ≤ (d : ℝ) / 2 * gFA (ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hgFA_ge hd_nonneg
    linarith
  have hexp2 : Real.exp (-(d : ℝ) / 2 * gMD ρ (ρ ^ 2)) ≤
      Real.exp (-(d : ℝ) * ρ ^ 2 / 60) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : (d : ℝ) / 2 * (ρ ^ 2 / 30) ≤ (d : ℝ) / 2 * gMD ρ (ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hgMD_ge hd_nonneg
    linarith
  linarith

/-- Closed-form exponential upper bound on `minimaxDetectionRisk d n ρ`. -/
theorem minimax_detection_achievability_exp (d n : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    {ρ : ℝ} (hρ_pos : 0 < |ρ|) (hρ_lt : |ρ| < 1) :
    minimaxDetectionRisk d n ρ ≤ 2 * Real.exp (-(d : ℝ) * ρ ^ 2 / 60) :=
  (minimaxDetectionRisk_le_optThresholdDetectionRisk d n ρ).trans
    (detection_achievability_exp d n hn hd hρ_pos hρ_lt)

/-- Asymptotic vanishing of `optThresholdDetectionRisk` as `d * ρ ^ 2 → ∞`. -/
theorem detection_achievability_vanish {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hd : ∀ k, 1 ≤ d k)
    (hρ_pos : ∀ k, 0 < |ρ k|) (hρ_lt : ∀ k, |ρ k| < 1)
    (htend : Filter.Tendsto (fun k : ℕ => (d k : ℝ) * ρ k ^ 2) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k => optThresholdDetectionRisk (d k) (n k) (ρ k))
      Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun k : ℕ => (d k : ℝ) * ρ k ^ 2 / 60)
      Filter.atTop Filter.atTop :=
    htend.atTop_div_const (by norm_num)
  have hneg : Filter.Tendsto (fun k : ℕ => -(d k : ℝ) * ρ k ^ 2 / 60)
      Filter.atTop Filter.atBot := by
    have h := Filter.tendsto_neg_atTop_atBot.comp hdiv
    refine h.congr fun k => ?_
    simp only [Function.comp_apply]
    ring
  have hexp : Filter.Tendsto (fun k : ℕ => 2 * Real.exp (-(d k : ℝ) * ρ k ^ 2 / 60))
      Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_exp_atBot.comp hneg).const_mul 2
    rw [mul_zero] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun k => optThresholdDetectionRisk_nonneg (d k) (n k) (ρ k))
    (fun k => detection_achievability_exp (d k) (n k) (hn k) (hd k) (hρ_pos k) (hρ_lt k))

/-- Asymptotic vanishing of `minimaxDetectionRisk` as `d * ρ ^ 2 → ∞`. -/
theorem minimax_detection_achievability_vanish {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hd : ∀ k, 1 ≤ d k)
    (hρ_pos : ∀ k, 0 < |ρ k|) (hρ_lt : ∀ k, |ρ k| < 1)
    (htend : Filter.Tendsto (fun k : ℕ => (d k : ℝ) * ρ k ^ 2) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k => minimaxDetectionRisk (d k) (n k) (ρ k))
      Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun k : ℕ => (d k : ℝ) * ρ k ^ 2 / 60)
      Filter.atTop Filter.atTop :=
    htend.atTop_div_const (by norm_num)
  have hneg : Filter.Tendsto (fun k : ℕ => -(d k : ℝ) * ρ k ^ 2 / 60)
      Filter.atTop Filter.atBot := by
    have h := Filter.tendsto_neg_atTop_atBot.comp hdiv
    refine h.congr fun k => ?_
    simp only [Function.comp_apply]
    ring
  have hexp : Filter.Tendsto (fun k : ℕ => 2 * Real.exp (-(d k : ℝ) * ρ k ^ 2 / 60))
      Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_exp_atBot.comp hneg).const_mul 2
    rw [mul_zero] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun k => minimaxDetectionRisk_nonneg (d k) (n k) (ρ k))
    (fun k => minimax_detection_achievability_exp (d k) (n k) (hn k) (hd k) (hρ_pos k) (hρ_lt k))

end Papers.arxiv_2206_12011

end
