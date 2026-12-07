module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2204_04436.WeightedLeastSquaresNoise

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Counterexamples to Unweighted `L_∞` Terms in Theorems 1.1, 3.2, and 3.4

This module formalizes the joint two-point `Bool` counterexample showing that the literal
unweighted `e(f, V_m, L_2)_{L_∞}` / `‖f - P(f, V_m, L_∞)‖_{L_2}` formulations of Theorems 1.1,
3.2, and 3.4 in Felix Bartel, *Error
Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation*
(`arXiv:2204.04436v3`) fail when `ϱ` is not included inside the residual `L_∞` / `L_2` norms.

## Main declarations

* `Papers.arxiv_2204_04436.erratum_line465_theorem32_L2wo`: counterexample to unweighted
  Theorem 3.2.
* `Papers.arxiv_2204_04436.erratum_line156_theorem11_L2w`: counterexample to unweighted
  Theorem 1.1.
* `Papers.arxiv_2204_04436.erratum_lines608_619_theorem34_Linfw`: counterexample to unweighted
  Theorem 3.4.

## Source correspondence

* `paper_expand.tex`: lines 156, 465, and 608–619.
-/

public section

namespace Papers.arxiv_2204_04436

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology

section BoolCounterexample

lemma iIndepFun_const_zero {ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Zero β] {P : Measure Ω} [IsProbabilityMeasure P] :
    iIndepFun (fun (_ : ι) (_ : Ω) ↦ (0 : β)) P := by
  rw [ProbabilityTheory.iIndepFun_iff]
  intro s f' hf'
  classical
  have hmem : ∀ i ∈ s, f' i = ∅ ∨ f' i = Set.univ := fun i hi ↦ by
    obtain ⟨t, _, ht⟩ := hf' i hi
    by_cases h0 : (0 : β) ∈ t
    · right; ext ω; simp [← ht, h0]
    · left; ext ω; simp [← ht, h0]
  by_cases hempty : ∃ i ∈ s, f' i = ∅
  · obtain ⟨i₀, hi₀, hfi₀⟩ := hempty
    have hL : (⋂ i ∈ s, f' i) = ∅ :=
      Set.eq_empty_of_subset_empty (Set.iInter₂_subset_of_subset i₀ hi₀ hfi₀.subset)
    have hR : ∏ i ∈ s, P (f' i) = 0 :=
      Finset.prod_eq_zero hi₀ (by rw [hfi₀, measure_empty])
    rw [hL, measure_empty, hR]
  · push Not at hempty
    have hall : ∀ i ∈ s, f' i = Set.univ := fun i hi ↦
      (hmem i hi).resolve_left (hempty i hi).ne_empty
    have hL : (⋂ i ∈ s, f' i) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_univ, iff_true]
      intro i hi; rw [hall i hi]; trivial
    have hR : ∏ i ∈ s, P (f' i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by rw [hall i hi, measure_univ]
    rw [hL, measure_univ, hR]

private lemma exp_neg_thirteen_lt : Real.exp (-13 : ℝ) < 1 / 400000 := by
  have h271 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2.71 : ℝ) ^ 13 < Real.exp 13 := by
    simpa [← Real.exp_nat_mul] using pow_lt_pow_left₀ h271 (by norm_num) (by norm_num : 13 ≠ 0)
  have hnum : (400000 : ℝ) < (2.71 : ℝ) ^ 13 := by norm_num
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (hnum.trans hpow)

private lemma one_sub_pow_le_bonferroni {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n : ℕ, (1 - p) ^ n ≤ 1 - (n : ℝ) * p + (n * (n - 1) : ℝ) / 2 * p ^ 2
  | 0 => by norm_num
  | n + 1 => by
    have ih := one_sub_pow_le_bonferroni hp0 hp1 n
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hmul := mul_le_mul_of_nonneg_left ih h1p
    have hcube : 0 ≤ (n * (n - 1) : ℝ) / 2 * p ^ 3 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        positivity
    calc (1 - p) ^ (n + 1)
        = (1 - p) * (1 - p) ^ n := pow_succ' _ _
      _ ≤ (1 - p) * (1 - (n : ℝ) * p + (n * (n - 1) : ℝ) / 2 * p ^ 2) := hmul
      _ = 1 - ((n + 1 : ℕ) : ℝ) * p + (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1)) / 2 * p ^ 2 -
            (n * (n - 1) : ℝ) / 2 * p ^ 3 := by push_cast; ring
      _ ≤ 1 - ((n + 1 : ℕ) : ℝ) * p + (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1)) / 2 * p ^ 2 := by
            linarith

/-- Base probability measure `μ = (1/10) δ_{false} + (9/10) δ_{true}` on `Bool`. -/
noncomputable def boolErrataMeasure : Measure Bool :=
  (1 / 10 : ℝ≥0∞) • Measure.dirac false + (9 / 10 : ℝ≥0∞) • Measure.dirac true

theorem boolErrataMeasure_def :
    boolErrataMeasure =
      (1 / 10 : ℝ≥0∞) • Measure.dirac false + (9 / 10 : ℝ≥0∞) • Measure.dirac true := by
  rfl

lemma boolErrataMeasure_pt (b : Bool) :
    boolErrataMeasure.real {b} = if b then 9 / 10 else 1 / 10 := by
  rw [boolErrataMeasure_def, measureReal_def]
  cases b <;>
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton _),
      ENNReal.toReal_div, ENNReal.toReal_ofNat]

lemma boolErrataMeasure_isProb : IsProbabilityMeasure boolErrataMeasure := by
  refine ⟨?_⟩
  rw [boolErrataMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [show (1 / 10 : ℝ≥0∞) + 9 / 10 = (1 + 9 : ℝ≥0∞) / 10 by rw [ENNReal.add_div],
    show (1 + 9 : ℝ≥0∞) = 10 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]

/-- `L₂(μ)`-orthonormal `1`-element basis on `Bool` with small value `1 / 750` at `false`. -/
noncomputable def boolErrataBasis : Fin 1 → Bool → ℂ :=
  fun _ b ↦ if b then
    ((Real.sqrt ((1 - (1 / 10 : ℝ) * (1 / 750 : ℝ) ^ 2) / (9 / 10 : ℝ)) : ℝ) : ℂ)
  else ((1 / 750 : ℝ) : ℂ)

theorem boolErrataBasis_def :
    boolErrataBasis = fun (_ : Fin 1) (b : Bool) ↦ if b then
      ((Real.sqrt ((1 - (1 / 10 : ℝ) * (1 / 750 : ℝ) ^ 2) / (9 / 10 : ℝ)) : ℝ) : ℂ)
    else ((1 / 750 : ℝ) : ℂ) := by
  rfl

@[simp]
theorem boolErrataBasis_apply (k : Fin 1) (b : Bool) :
    boolErrataBasis k b = if b then
      ((Real.sqrt ((1 - (1 / 10 : ℝ) * (1 / 750 : ℝ) ^ 2) / (9 / 10 : ℝ)) : ℝ) : ℂ)
    else ((1 / 750 : ℝ) : ℂ) := by
  rfl

lemma boolErrataBasis_false (k : Fin 1) :
    boolErrataBasis k false = ((1 / 750 : ℝ) : ℂ) := by
  simp [boolErrataBasis_apply]

lemma boolErrataBasis_true (k : Fin 1) :
    boolErrataBasis k true =
      ((Real.sqrt ((1 - (1 / 10 : ℝ) * (1 / 750 : ℝ) ^ 2) / (9 / 10 : ℝ)) : ℝ) : ℂ) := by
  simp [boolErrataBasis_apply]

/-- Sampling density `ϱ` on `Bool` making `christoffel η false / ϱ false = 200` and
`ν {false} = 1 / 1125000000`. -/
noncomputable def boolErrataDensity (b : Bool) : ℝ :=
  if b then (1 - (1 / 10 : ℝ) * (1 / 112500000 : ℝ)) / (9 / 10 : ℝ) else 1 / 112500000

theorem boolErrataDensity_def :
    boolErrataDensity = fun b : Bool ↦
      if b then (1 - (1 / 10 : ℝ) * (1 / 112500000 : ℝ)) / (9 / 10 : ℝ) else 1 / 112500000 := by
  rfl

@[simp]
theorem boolErrataDensity_apply (b : Bool) :
    boolErrataDensity b =
      if b then (1 - (1 / 10 : ℝ) * (1 / 112500000 : ℝ)) / (9 / 10 : ℝ) else 1 / 112500000 := by
  rfl

lemma boolErrataDensity_false :
    boolErrataDensity false = 1 / 112500000 := by
  simp [boolErrataDensity_apply]

lemma boolErrataDensity_true :
    boolErrataDensity true = (1 - (1 / 10 : ℝ) * (1 / 112500000 : ℝ)) / (9 / 10 : ℝ) := by
  simp [boolErrataDensity_apply]

/-- Joint product probability measure for `n = 26000` i.i.d. draws from `ϱ dμ` on `Bool`. -/
noncomputable def boolErrataSampleMeasure : Measure (Fin 26000 → Bool) :=
  Measure.pi fun _ : Fin 26000 ↦
    boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)

theorem boolErrataSampleMeasure_def :
    boolErrataSampleMeasure = Measure.pi fun _ : Fin 26000 ↦
      boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x) := by
  rfl

/-- Indicator target function `f(false) = 1`, `f(true) = 0` on `Bool`. -/
def boolErrataTarget (b : Bool) : ℂ := if b then 0 else 1

theorem boolErrataTarget_def : boolErrataTarget = fun b : Bool ↦ if b then 0 else 1 := by rfl

@[simp]
theorem boolErrataTarget_apply (b : Bool) :
    boolErrataTarget b = if b then 0 else 1 := by rfl

lemma boolErrataTarget_false : boolErrataTarget false = 1 := by
  simp [boolErrataTarget_apply]

lemma boolErrataTarget_true : boolErrataTarget true = 0 := by
  simp [boolErrataTarget_apply]

private lemma boolErrataBasis_memLp (k : Fin 1) :
    MemLp (boolErrataBasis k) 2 boolErrataMeasure := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  refine MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 2 (.of_forall fun x ↦ ?_)
  cases x
  · rw [boolErrataBasis_false, Complex.norm_real]; norm_num
  · rw [boolErrataBasis_true, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- `L₂(μ)` representative of `boolErrataBasis`. -/
noncomputable def boolErrataBasisLp : Fin 1 → Lp ℂ 2 boolErrataMeasure :=
  fun k ↦ (boolErrataBasis_memLp k).toLp (boolErrataBasis k)

theorem boolErrataBasisLp_coeFn (k : Fin 1) :
    (boolErrataBasisLp k : Bool → ℂ) =ᵐ[boolErrataMeasure] boolErrataBasis k :=
  (boolErrataBasis_memLp k).coeFn_toLp

private lemma boolErrataTarget_memLp : MemLp boolErrataTarget 2 boolErrataMeasure := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  exact MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
    (.of_forall fun b ↦ by cases b <;> simp)

/-- `L₂(μ)` representative of `boolErrataTarget`. -/
noncomputable def boolErrataTargetLp : Lp ℂ 2 boolErrataMeasure :=
  boolErrataTarget_memLp.toLp boolErrataTarget

theorem boolErrataTargetLp_coeFn :
    (boolErrataTargetLp : Bool → ℂ) =ᵐ[boolErrataMeasure] boolErrataTarget :=
  boolErrataTarget_memLp.coeFn_toLp

/-- Best `L_∞(μ)` coefficient vector for `boolErrataTarget` in `span {boolErrataBasis}`. -/
noncomputable def boolErrataBestLInfCoeffs : Fin 1 → ℂ :=
  fun _ ↦ (boolErrataBasis 0 false + boolErrataBasis 0 true)⁻¹

theorem boolErrataBestLInfCoeffs_def :
    boolErrataBestLInfCoeffs = fun _ ↦ (boolErrataBasis 0 false + boolErrataBasis 0 true)⁻¹ := by
  rfl

@[simp]
theorem boolErrataBestLInfCoeffs_apply (k : Fin 1) :
    boolErrataBestLInfCoeffs k = (boolErrataBasis 0 false + boolErrataBasis 0 true)⁻¹ := by
  rfl

lemma boolErrataDensity_pos (b : Bool) : 0 < boolErrataDensity b := by
  cases b <;> simp [boolErrataDensity_apply]; norm_num

lemma boolErrataNu_isProb :
    IsProbabilityMeasure
      (boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint_eq :
      ∫⁻ x, ENNReal.ofReal (boolErrataDensity x) ∂boolErrataMeasure =
        ENNReal.ofReal (∫ x, boolErrataDensity x ∂boolErrataMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal (Integrable.of_finite)
      (.of_forall fun x ↦ (boolErrataDensity_pos x).le)).symm
  rw [hint_eq, integral_fintype (Integrable.of_finite)]
  have hsum : ∑ x : Bool, boolErrataMeasure.real {x} • boolErrataDensity x = 1 := by
    rw [Fintype.sum_bool]
    simp only [boolErrataMeasure_pt, boolErrataDensity_false, boolErrataDensity_true,
      ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    norm_num
  rw [hsum, ENNReal.ofReal_one]

private lemma boolErrataNu_false :
    (boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) {false} =
      ENNReal.ofReal (1 / 1125000000 : ℝ) := by
  rw [withDensity_apply _ (MeasurableSet.singleton false), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac]
  have hm : boolErrataMeasure {false} = ENNReal.ofReal (1 / 10 : ℝ) := by
    rw [boolErrataMeasure_def]
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  rw [hm, boolErrataDensity_false, smul_eq_mul, mul_comm, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; norm_num

private lemma boolErrataBasis_true_sq :
    ((boolErrataBasis 0 true).re) ^ 2 = (1 - (1 / 10 : ℝ) * (1 / 750 : ℝ) ^ 2) / (9 / 10 : ℝ) := by
  rw [boolErrataBasis_true, Complex.ofReal_re]
  exact Real.sq_sqrt (by norm_num)

lemma boolErrataBasis_true_gt_one : 1 < (boolErrataBasis 0 true).re := by
  rw [boolErrataBasis_true, Complex.ofReal_re]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

lemma boolErrata_orthonormal : Orthonormal ℂ boolErrataBasisLp := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  rw [orthonormal_iff_ite]; intro k l
  have hkl : k = l := Subsingleton.elim k l
  subst hkl
  simp only [↓reduceIte, L2.inner_def]
  have hae : (fun b : Bool ↦
      inner ℂ ((boolErrataBasisLp k : Bool → ℂ) b) ((boolErrataBasisLp k : Bool → ℂ) b)) =ᵐ[
        boolErrataMeasure] fun b ↦ ((‖boolErrataBasis k b‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [boolErrataBasisLp_coeFn k] with b hb
    rw [hb, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [integral_congr_ae hae, integral_fintype (Integrable.of_finite), Fintype.sum_bool]
  simp only [boolErrataMeasure_pt, ↓reduceIte, Bool.false_eq_true, Complex.real_smul]
  have h0k : k = 0 := Subsingleton.elim k 0
  subst h0k
  have hnt : ‖boolErrataBasis 0 true‖ ^ 2 =
      (1 - (1 / 10 : ℝ) * (1 / 750 : ℝ) ^ 2) / (9 / 10 : ℝ) := by
    rw [boolErrataBasis_true, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (by norm_num)
  have hnf : ‖boolErrataBasis 0 false‖ ^ 2 = (1 / 750 : ℝ) ^ 2 := by
    rw [boolErrataBasis_false, Complex.norm_real]; norm_num
  rw [hnt, hnf]; norm_num

lemma boolErrata_leverage_le (x : Bool) :
    christoffel boolErrataBasis x / boolErrataDensity x ≤ 200 := by
  rw [christoffel_apply, Fin.sum_univ_one]
  cases x
  · rw [boolErrataBasis_false, boolErrataDensity_false, Complex.norm_real]
    norm_num
  · rw [boolErrataBasis_true, boolErrataDensity_true, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    norm_num

lemma boolErrata_christoffelSup_lt : christoffelSup boolErrataBasis < 5 / 4 := by
  have hle : christoffelSup boolErrataBasis ≤ 9 / 8 := by
    rw [christoffelSup_def]
    refine Real.iSup_le (fun x ↦ ?_) (by norm_num)
    rw [christoffel_apply, Fin.sum_univ_one]
    cases x
    · rw [boolErrataBasis_false, Complex.norm_real]; norm_num
    · rw [boolErrataBasis_true, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      norm_num
  linarith

lemma boolErrata_eLpNorm_top_le {g : Bool → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ b : Bool, ‖g b‖ ≤ C) : (eLpNorm g ∞ boolErrataMeasure).toReal ≤ C := by
  have hm : AEStronglyMeasurable g boolErrataMeasure :=
    (Measurable.of_discrete).aestronglyMeasurable
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  rw [eLpNorm_exponent_top hm]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall hle)

lemma boolErrata_norm_le_eLpNorm_top (g : Bool → ℂ) (b : Bool) :
    ‖g b‖ ≤ (eLpNorm g ∞ boolErrataMeasure).toReal := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  have hm : MemLp g ∞ boolErrataMeasure :=
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable (max ‖g false‖ ‖g true‖)
      (.of_forall fun x ↦ by cases x <;> simp)
  have hae : ∀ᵐ x ∂boolErrataMeasure, ‖g x‖ₑ ≤ eLpNorm g ∞ boolErrataMeasure := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
  have hb_mem : ‖g b‖ₑ ≤ eLpNorm g ∞ boolErrataMeasure := by
    by_contra hnot
    have h0 : boolErrataMeasure {x | ¬ (‖g x‖ₑ ≤ eLpNorm g ∞ boolErrataMeasure)} = 0 :=
      ae_iff.mp hae
    have hsub : {b} ⊆ {x | ¬ (‖g x‖ₑ ≤ eLpNorm g ∞ boolErrataMeasure)} := fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; subst hx; exact hnot
    have hzero : boolErrataMeasure.real {b} = 0 := by
      rw [measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
    rw [boolErrataMeasure_pt b] at hzero
    cases b <;> norm_num at hzero
  have h1 := ENNReal.toReal_mono hm.eLpNorm_lt_top.ne hb_mem
  rwa [toReal_eNorm] at h1

lemma boolErrata_gHat_gt {n : ℕ} (hn : n ≤ 26000) (ω : Fin n → Bool)
    (hω : ∃ i, ω i = false) :
    (57 / 10 : ℝ) < (weightedLSHat boolErrataBasis (fun i ↦ ω i)
      (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i)) 0).re := by
  let sF : Finset (Fin n) := Finset.univ.filter fun i ↦ ω i = false
  let sT : Finset (Fin n) := Finset.univ.filter fun i ↦ ω i = true
  have hk1_pos : 1 ≤ sF.card := Finset.card_pos.mpr (by
    obtain ⟨i, hi⟩ := hω; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  have hdisj : Disjoint sF sT := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by
    rw [h1] at h2; cases h2
  have hun : sF ∪ sT = Finset.univ := by
    ext i
    simp only [sF, sT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (Bool.eq_false_or_eq_true (ω i)).symm
  have hcard : sF.card + sT.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
  have hsplit {α : Type} [AddCommMonoid α] (g : Bool → α) :
      (∑ i : Fin n, g (ω i)) = sF.card • g false + sT.card • g true := by
    rw [← hun, Finset.sum_union hdisj]
    have hF : ∑ i ∈ sF, g (ω i) = sF.card • g false := by
      calc ∑ i ∈ sF, g (ω i) = ∑ _i ∈ sF, g false :=
            Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
        _ = sF.card • g false := Finset.sum_const _
    have hT : ∑ i ∈ sT, g (ω i) = sT.card • g true := by
      calc ∑ i ∈ sT, g (ω i) = ∑ _i ∈ sT, g true :=
            Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
        _ = sT.card • g true := Finset.sum_const _
    rw [hF, hT]
  let cT : ℝ := (boolErrataDensity true)⁻¹ * (boolErrataBasis 0 true).re ^ 2
  have hcT_pos : 0 < cT :=
    mul_pos (inv_pos.mpr (boolErrataDensity_pos true)) (sq_pos_of_pos (by
      linarith [boolErrataBasis_true_gt_one]))
  have hcT_lt : cT < 1 := by
    dsimp only [cT]
    rw [boolErrataDensity_true, boolErrataBasis_true_sq]
    norm_num
  have hgram_eq :
      gramSampleMatrix boolErrataBasis (fun i ↦ ω i)
        (fun i ↦ (boolErrataDensity (ω i))⁻¹) 0 0 =
        (((sF.card : ℝ) * 200 + (sT.card : ℝ) * cT : ℝ) : ℂ) := by
    have hsum := hsplit fun b ↦
      (((boolErrataDensity b)⁻¹ : ℝ) : ℂ) * star (boolErrataBasis 0 b) * boolErrataBasis 0 b
    have hgram0 : gramSampleMatrix boolErrataBasis (fun i ↦ ω i)
        (fun i ↦ (boolErrataDensity (ω i))⁻¹) 0 0 =
        sF.card • ((((boolErrataDensity false)⁻¹ : ℝ) : ℂ) * star (boolErrataBasis 0 false) *
          boolErrataBasis 0 false) +
        sT.card • ((((boolErrataDensity true)⁻¹ : ℝ) : ℂ) * star (boolErrataBasis 0 true) *
          boolErrataBasis 0 true) :=
      (gramSampleMatrix_apply _ _ _ _ _).trans hsum
    rw [hgram0]
    have hF : (((boolErrataDensity false)⁻¹ : ℝ) : ℂ) * star (boolErrataBasis 0 false) *
        boolErrataBasis 0 false = (200 : ℂ) := by
      rw [boolErrataDensity_false, boolErrataBasis_false]
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      norm_num
    have hT : (((boolErrataDensity true)⁻¹ : ℝ) : ℂ) * star (boolErrataBasis 0 true) *
        boolErrataBasis 0 true = (cT : ℂ) := by
      have hb_real : boolErrataBasis 0 true = ((boolErrataBasis 0 true).re : ℂ) := by
        rw [boolErrataBasis_true, Complex.ofReal_re]
      rw [hb_real]
      simp only [Complex.star_def, Complex.conj_ofReal]
      dsimp only [cT]
      push_cast; ring
    rw [hF, hT, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have hden_pos : 0 < (sF.card : ℝ) * 200 + (sT.card : ℝ) * cT := by positivity
  have hinv_eq :
      (gramSampleMatrix boolErrataBasis (fun i ↦ ω i)
        (fun i ↦ (boolErrataDensity (ω i))⁻¹))⁻¹ 0 0 =
        ((((sF.card : ℝ) * 200 + (sT.card : ℝ) * cT)⁻¹ : ℝ) : ℂ) := by
    have h11 : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, M⁻¹ 0 0 = (M 0 0)⁻¹ := fun M ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, Matrix.det_fin_one, Ring.inverse_eq_inv,
        Matrix.adjugate_fin_one, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [h11, hgram_eq, Complex.ofReal_inv]
  have hrhs_eq :
      ((sampleMatrix boolErrataBasis (fun i ↦ ω i))ᴴ *ᵥ
        (weightMatrix (fun i ↦ (boolErrataDensity (ω i))⁻¹) *ᵥ
          fun i ↦ boolErrataTarget (ω i))) 0 = (((sF.card : ℝ) * 150000 : ℝ) : ℂ) := by
    rw [show (weightMatrix (fun i ↦ (boolErrataDensity (ω i))⁻¹) *ᵥ
        fun i ↦ boolErrataTarget (ω i)) =
        fun i ↦ (((boolErrataDensity (ω i))⁻¹ : ℝ) : ℂ) * boolErrataTarget (ω i) from
      funext fun i ↦ by rw [weightMatrix_def, Matrix.mulVec_diagonal, Complex.coe_algebraMap]]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, sampleMatrix_apply]
    have hsum := hsplit fun b ↦ star (boolErrataBasis 0 b) *
      ((((boolErrataDensity b)⁻¹ : ℝ) : ℂ) * boolErrataTarget b)
    rw [hsum]
    have hT0 : star (boolErrataBasis 0 true) *
        ((((boolErrataDensity true)⁻¹ : ℝ) : ℂ) * boolErrataTarget true) = 0 := by
      rw [boolErrataTarget_true]
      simp only [mul_zero]
    have hF0 : star (boolErrataBasis 0 false) *
        ((((boolErrataDensity false)⁻¹ : ℝ) : ℂ) * boolErrataTarget false) = (150000 : ℂ) := by
      rw [boolErrataBasis_false, boolErrataDensity_false, boolErrataTarget_false]
      simp only [Complex.star_def, Complex.conj_ofReal]
      norm_num
    rw [hT0, hF0, smul_zero, add_zero, nsmul_eq_mul]
    push_cast; ring
  have hgHat_eq :
      (weightedLSHat boolErrataBasis (fun i ↦ ω i) (fun i ↦ (boolErrataDensity (ω i))⁻¹)
        (fun i ↦ boolErrataTarget (ω i)) 0).re =
        ((sF.card : ℝ) * 150000) / ((sF.card : ℝ) * 200 + (sT.card : ℝ) * cT) := by
    rw [weightedLSHat_def, weightedLSSolveMatrix_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hinv_eq, hrhs_eq,
      ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul, mul_comm]
  rw [hgHat_eq, lt_div_iff₀ hden_pos]
  have hk1_r : (1 : ℝ) ≤ (sF.card : ℝ) := by exact_mod_cast hk1_pos
  have hk12_r : (sF.card : ℝ) + (sT.card : ℝ) ≤ 26000 := by
    have : sF.card + sT.card ≤ 26000 := by omega
    exact_mod_cast this
  have hden_le : (sF.card : ℝ) * 200 + (sT.card : ℝ) * cT ≤
      (sF.card : ℝ) * 199 + 26000 := by
    have h1 : (sT.card : ℝ) * cT ≤ (sT.card : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hcT_lt.le (Nat.cast_nonneg _)
    linarith
  linarith

lemma boolErrataSample_isProb : IsProbabilityMeasure boolErrataSampleMeasure := by
  rw [boolErrataSampleMeasure_def]
  have _ : IsProbabilityMeasure
      (boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) :=
    boolErrataNu_isProb
  exact Measure.pi.instIsProbabilityMeasure _

lemma boolErrata_prob_badEvent :
    3 * Real.exp (-13) <
      boolErrataSampleMeasure.real {ω : Fin 26000 → Bool | ∃ i, ω i = false} := by
  let E : Set (Fin 26000 → Bool) := {ω | ∃ i, ω i = false}
  let p : ℝ := 1 / 1125000000
  have hp0 : 0 ≤ p := by norm_num
  have hp1 : p ≤ 1 := by norm_num
  have hEc : Eᶜ = Set.univ.pi fun _ : Fin 26000 ↦ ({true} : Set Bool) := by
    ext ω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Set.mem_pi, Set.mem_univ,
      Set.mem_singleton_iff, true_implies]
    constructor <;> intro h i
    · have hi := h i; cases hb : ω i <;> simp_all
    · rw [h i]; decide
  have hnu_true :
      (boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) {true} =
        ENNReal.ofReal (1 - p) := by
    have _ := boolErrataNu_isProb
    have hunion : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
    have hadd := measure_union (μ := boolErrataMeasure.withDensity
        fun x ↦ ENNReal.ofReal (boolErrataDensity x))
      (by simp : Disjoint ({false} : Set Bool) {true}) (MeasurableSet.singleton true)
    rw [hunion, measure_univ, boolErrataNu_false, ← ENNReal.ofReal_one] at hadd
    have hsub := ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans hadd.symm)
    rw [hsub, ← ENNReal.ofReal_sub _ hp0]
  have hEc_meas :
      boolErrataSampleMeasure Eᶜ = ENNReal.ofReal ((1 - p) ^ 26000) := by
    have _ := boolErrataNu_isProb
    rw [hEc, boolErrataSampleMeasure_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hnu_true, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
  have hEc_measSet : MeasurableSet Eᶜ := by
    rw [hEc]; exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.singleton true
  have _ : IsProbabilityMeasure boolErrataSampleMeasure := boolErrataSample_isProb
  have hE_real : boolErrataSampleMeasure.real E = 1 - (1 - p) ^ 26000 := by
    rw [← compl_compl E, measureReal_compl hEc_measSet, probReal_univ, measureReal_def,
      hEc_meas, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp1) _)]
  have hbonf := one_sub_pow_le_bonferroni hp0 hp1 26000
  have hnum : (2.3e-5 : ℝ) < 1 - (1 - (26000 : ℝ) * p +
      ((26000 : ℝ) * (26000 - 1)) / 2 * p ^ 2) := by
    dsimp only [p]; norm_num
  have hE_gt : (2.3e-5 : ℝ) < boolErrataSampleMeasure.real E := by
    rw [hE_real]
    have hbonf' : (1 - p) ^ 26000 ≤
        1 - (26000 : ℝ) * p + ((26000 : ℝ) * ((26000 : ℝ) - 1)) / 2 * p ^ 2 := by
      simpa only [Nat.cast_ofNat] using hbonf
    exact lt_of_lt_of_le hnum (sub_le_sub_left hbonf' 1)
  have hexp3 : 3 * Real.exp (-13) < 2.3e-5 :=
    (mul_lt_mul_of_pos_left exp_neg_thirteen_lt (by norm_num)).trans (by norm_num)
  exact hexp3.trans hE_gt

/-- Best `L_∞` approximation witness on `Bool` for `boolErrataTarget`. -/
theorem boolErrata_isBestLInfApprox :
    IsBestLInfApprox boolErrataBasis boolErrataMeasure
      boolErrataTarget boolErrataBestLInfCoeffs := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  have hf_mem : MemLp boolErrataTarget ∞ boolErrataMeasure :=
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (.of_forall fun b ↦ by cases b <;> simp)
  have hη_mem : ∀ k, MemLp (boolErrataBasis k) ∞ boolErrataMeasure := fun k ↦
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 2
      (.of_forall fun b ↦ by
        cases b <;> simp only [boolErrataBasis_apply, ↓reduceIte, Complex.norm_real,
          Bool.false_eq_true]
        · norm_num
        · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  rw [isBestLInfApprox_iff_toReal hf_mem hη_mem]
  intro a
  set af : ℝ := (boolErrataBasis 0 false).re
  set at_ : ℝ := (boolErrataBasis 0 true).re
  have haf_pos : 0 < af := by
    dsimp only [af]; rw [boolErrataBasis_false, Complex.ofReal_re]
    norm_num
  have hat_pos : 0 < at_ := lt_trans zero_lt_one boolErrataBasis_true_gt_one
  have hbf : boolErrataBasis 0 false = (af : ℂ) := by
    dsimp only [af]; rw [boolErrataBasis_false, Complex.ofReal_re]
  have hbt : boolErrataBasis 0 true = (at_ : ℂ) := by
    dsimp only [at_]; rw [boolErrataBasis_true, Complex.ofReal_re]
  set M : ℝ := at_ / (af + at_)
  have hc_le : ∀ b : Bool,
      ‖boolErrataTarget b - evalSpan boolErrataBasis boolErrataBestLInfCoeffs b‖ ≤ M := by
    intro b
    rw [evalSpan_apply, Fin.sum_univ_one, boolErrataBestLInfCoeffs_apply, hbf, hbt]
    cases b
    · rw [boolErrataTarget_false, hbf]
      have heq : (1 : ℂ) - ((af : ℂ) + (at_ : ℂ))⁻¹ * (af : ℂ) = (M : ℂ) := by
        dsimp only [M]; push_cast; field_simp [(add_pos haf_pos hat_pos).ne']; ring
      rw [heq, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hat_pos.le (add_pos haf_pos hat_pos).le)]
    · rw [boolErrataTarget_true, hbt]
      have heq : (0 : ℂ) - ((af : ℂ) + (at_ : ℂ))⁻¹ * (at_ : ℂ) = -(M : ℂ) := by
        dsimp only [M]; push_cast; field_simp [(add_pos haf_pos hat_pos).ne']; ring
      rw [heq, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hat_pos.le (add_pos haf_pos hat_pos).le)]
  have hLHS : (eLpNorm (fun x ↦ boolErrataTarget x -
      evalSpan boolErrataBasis boolErrataBestLInfCoeffs x) ∞ boolErrataMeasure).toReal ≤ M :=
    boolErrata_eLpNorm_top_le (div_nonneg hat_pos.le (add_pos haf_pos hat_pos).le) hc_le
  have hRHS_f := boolErrata_norm_le_eLpNorm_top
    (fun x ↦ boolErrataTarget x - evalSpan boolErrataBasis a x) false
  have hRHS_t := boolErrata_norm_le_eLpNorm_top
    (fun x ↦ boolErrataTarget x - evalSpan boolErrataBasis a x) true
  have htri : at_ ≤ (at_ * ‖1 - a 0 * (af : ℂ)‖ + af * ‖0 - a 0 * (at_ : ℂ)‖) := by
    have hid : (at_ : ℂ) =
        (at_ : ℂ) * (1 - a 0 * (af : ℂ)) + (af : ℂ) * (-(0 - a 0 * (at_ : ℂ))) := by ring
    have hnorm := congrArg norm hid
    rw [Complex.norm_real, Real.norm_of_nonneg hat_pos.le] at hnorm
    calc at_ = ‖(at_ : ℂ) * (1 - a 0 * (af : ℂ)) + (af : ℂ) * (-(0 - a 0 * (at_ : ℂ)))‖ := hnorm
      _ ≤ ‖(at_ : ℂ) * (1 - a 0 * (af : ℂ))‖ + ‖(af : ℂ) * (-(0 - a 0 * (at_ : ℂ)))‖ :=
          norm_add_le _ _
      _ = at_ * ‖1 - a 0 * (af : ℂ)‖ + af * ‖0 - a 0 * (at_ : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hat_pos.le, Real.norm_of_nonneg haf_pos.le]
  rw [show boolErrataTarget false - evalSpan boolErrataBasis a false = 1 - a 0 * (af : ℂ) by
    rw [boolErrataTarget_false, evalSpan_apply, Fin.sum_univ_one, hbf]] at hRHS_f
  rw [show boolErrataTarget true - evalSpan boolErrataBasis a true = 0 - a 0 * (at_ : ℂ) by
    rw [boolErrataTarget_true, evalSpan_apply, Fin.sum_univ_one, hbt]] at hRHS_t
  have hcomb : at_ ≤ (af + at_) *
      (eLpNorm (fun x ↦ boolErrataTarget x - evalSpan boolErrataBasis a x) ∞
        boolErrataMeasure).toReal := by
    calc at_
        ≤ at_ * ‖1 - a 0 * (af : ℂ)‖ + af * ‖0 - a 0 * (at_ : ℂ)‖ := htri
      _ ≤ at_ * (eLpNorm (fun x ↦ boolErrataTarget x - evalSpan boolErrataBasis a x) ∞
            boolErrataMeasure).toReal +
          af * (eLpNorm (fun x ↦ boolErrataTarget x - evalSpan boolErrataBasis a x) ∞
            boolErrataMeasure).toReal :=
          add_le_add (mul_le_mul_of_nonneg_left hRHS_f hat_pos.le)
            (mul_le_mul_of_nonneg_left hRHS_t haf_pos.le)
      _ = (af + at_) *
          (eLpNorm (fun x ↦ boolErrataTarget x - evalSpan boolErrataBasis a x) ∞
            boolErrataMeasure).toReal := by ring
  exact hLHS.trans ((div_le_iff₀ (add_pos haf_pos hat_pos)).mpr (by
    simpa only [mul_comm] using hcomb)).ge

end BoolCounterexample

end Papers.arxiv_2204_04436
