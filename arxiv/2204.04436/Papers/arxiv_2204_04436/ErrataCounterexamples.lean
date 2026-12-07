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
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2204_04436.PolynomialUnitInterval
public import Papers.arxiv_2204_04436.WeightedLeastSquaresNoise

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples to Source Paper Statement Discrepancies (Part 1)

This module formalizes explicit, standard-Lean-axiom counterexamples refuting the Section 1–2 and
Chebyshev-density literal statement discrepancies identified in Felix Bartel, *Error Guarantees for
Least Squares Approximation with Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v3`).
Additional counterexamples appear in `ErrataBoolCounterexample.lean` (Theorems 1.1, 3.2, and 3.4)
and `ErrataCounterexamples2.lean` (Remark 3.3, Remark 4.4, Legendre total-variation exponent,
`B₂^cut`, Lemma A.1, and `d = 5`).

## Main declarations

* `Papers.arxiv_2204_04436.erratum_line205_bos_oversampling_missing_sq`: counterexample to the
  Section 1 uniform BOS oversampling formula missing the exponent `2` on `B`.
* `Papers.arxiv_2204_04436.erratum_line224_cheb_density_factor`: counterexample to the Section 1
  uniform-sampling Chebyshev density `(4 / π) √(1 - (2x - 1)²)`.
* `Papers.arxiv_2204_04436.erratum_line851_cheb_prob_density`: proof that
  `(1 / π) (1 - (2x - 1)²)^{-1/2}` integrates to `1 / 2 ≠ 1` on `(0, 1)`.
* `erratum_line284_theorem22_ADsigma`: counterexample to Theorem 2.2 with `‖A D_σ‖` in place of
  `‖A‖`.
* `Papers.arxiv_2204_04436.erratum_line284_theorem22_sigma_gt_two_B`: counterexample to
  Theorem 2.2 showing that the missing `σ_i ≤ 2 B` hypothesis makes both the
  `‖A‖`-repaired and literal `‖A D_σ‖` tail bounds fail when `2 B < σ_1`.
* `Papers.arxiv_2204_04436.erratum_line400_svd_nonsquare_shape`,
  `Papers.arxiv_2204_04436.erratum_line400_svd_two_by_two`: counterexamples to `\eqref{eq:svd}`
  printing `Σ` instead of `Σᴴ`.

## Source correspondence

* `paper_expand.tex`: lines 205, 224, 284, 400, and 851.

## Formalization Notes

Every theorem in this module constructs an explicit object satisfying all standing and local
hypotheses of the corresponding claim in `arXiv:2204.04436v3` and proves the strict negation of
the flawed statement.
-/

public section

namespace Papers.arxiv_2204_04436

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### Finite-Space Measure and Exponential Helpers -/

section Helpers

private lemma iIndepFun_finOne {Ω β : Type*} [MeasurableSpace Ω] {m : Fin 1 → MeasurableSpace β}
    {P : Measure Ω} [IsProbabilityMeasure P] (f : Fin 1 → Ω → β) :
    @iIndepFun Ω (Fin 1) _ (fun _ ↦ β) m f P := by
  rw [ProbabilityTheory.iIndepFun_iff]
  intro s f' hf'
  by_cases h0 : (0 : Fin 1) ∈ s
  · have hs : s = ({0} : Finset (Fin 1)) := by
      ext i; simp [Fin.eq_zero i, h0]
    subst hs; simp
  · have hs : s = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]
      rw [Fin.eq_zero i]; exact h0
    subst hs; simp [measure_univ]

private lemma exp_neg_thirty_lt : Real.exp (-30 : ℝ) < 5 * (10 : ℝ) ^ (-13 : ℝ) := by
  have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2.7 : ℝ) ^ 30 < Real.exp 30 := by
    simpa [← Real.exp_nat_mul] using pow_lt_pow_left₀ h27 (by norm_num) (by norm_num : 30 ≠ 0)
  have hnum : (2 : ℝ) * 10 ^ 12 < (2.7 : ℝ) ^ 30 := by norm_num
  have hexp : (2 : ℝ) * 10 ^ 12 < Real.exp 30 := hnum.trans hpow
  rw [Real.exp_neg]
  have hinv := one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 2 * 10 ^ 12) hexp
  rw [one_div] at hinv
  exact hinv.trans_eq (by norm_num)

end Helpers

/-! ### Line 205: BOS Uniform Oversampling Missing `B²` -/

/-- Uniform BOS oversampling counterexample showing that replacing `‖N(V_m, ⋅) / ϱ‖_∞` by
`μ(D) B m` (with exponent `1` instead of `2` on `B`) fails even for `m = 1` on `Fin 4`. -/
theorem erratum_line205_bos_oversampling_missing_sq :
    let μ : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
    let η : Fin 1 → Fin 4 → ℂ := fun _ j ↦ if j = 0 then 2 else 0
    let ϱ : Fin 4 → ℝ := uniformDensity μ
    IsProbabilityMeasure μ ∧
      (∃ hmem : ∀ k, MemLp (η k) 2 μ,
        Orthonormal ℂ (fun k ↦ (hmem k).toLp (η k))) ∧
      (∀ k x, ‖η k x‖ ≤ 2) ∧
      ∫ x, ϱ x ∂μ = 1 ∧
      10 * (μ.real Set.univ) * 2 * (1 : ℝ) * (Real.log (1 : ℕ) + 1) <
        10 * leverageRatioSup η ϱ * (Real.log (1 : ℕ) + 1) := by
  intro μ η ϱ
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, Measure.count_apply MeasurableSet.univ, ENNReal.inv_mul_cancel]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_real : μ.real Set.univ = 1 := by simp [measureReal_def, hμ_univ]
  have hmem : ∀ k : Fin 1, MemLp (η k) 2 μ := fun k ↦
    MemLp.of_bound ((Measurable.of_discrete).aestronglyMeasurable) 2 (.of_forall fun j ↦ by
      dsimp only [η]; split_ifs <;> norm_num)
  have horth : Orthonormal ℂ (fun k ↦ (hmem k).toLp (η k)) := by
    rw [orthonormal_iff_ite]
    intro k l
    have hkl : k = l := Subsingleton.elim k l
    subst hkl
    simp only [↓reduceIte, L2.inner_def]
    have hae : (fun j : Fin 4 ↦
        inner ℂ (((hmem k).toLp (η k) : Fin 4 → ℂ) j) (((hmem k).toLp (η k) : Fin 4 → ℂ) j)) =ᵐ[
          μ] fun j ↦ ((‖η k j‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [(hmem k).coeFn_toLp] with j hj
      rw [hj, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [integral_congr_ae hae, integral_fintype (Integrable.of_finite)]
    have hpt (j : Fin 4) : μ.real {j} = 1 / 4 := by
      simp [μ, measureReal_def]
    simp_rw [hpt, Complex.real_smul, η]
    norm_num [Fin.sum_univ_four]
  have hbdd : ∀ k x, ‖η k x‖ ≤ 2 := fun k j ↦ by dsimp only [η]; split_ifs <;> norm_num
  have hϱ_int : ∫ x, ϱ x ∂μ = 1 :=
    integral_uniformDensity_eq_one μ (by rw [hμ_real]; exact zero_lt_one)
  have hϱ_val (x : Fin 4) : ϱ x = 1 := by
    rw [show ϱ = uniformDensity μ from rfl, uniformDensity_def, hμ_real, one_div_one]
  have hlev : leverageRatioSup η ϱ = 4 := by
    rw [leverageRatioSup_def]
    have hfn : (fun x : Fin 4 ↦ christoffel η x / ϱ x) =
        fun x ↦ if x = 0 then (4 : ℝ) else 0 := by
      ext x; rw [christoffel_apply, hϱ_val x, div_one]; simp only [Fin.sum_univ_one, η]
      split_ifs <;> norm_num
    rw [hfn]
    exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun x ↦ by split_ifs <;> norm_num) fun w hw ↦ ⟨0, by simpa using hw⟩
  refine ⟨hprob, ⟨hmem, horth⟩, hbdd, hϱ_int, ?_⟩
  rw [hμ_real, hlev]
  norm_num

/-! ### Lines 224 and 851: Shifted Chebyshev Density Errata -/

/-- Counterexample showing that `ϱ(x) = (4 / π) √(1 - (2x - 1)²)` integrates to `4 / π ≠ 1`
against the shifted Chebyshev measure on `(0, 1)` and does not recover Lebesgue measure. -/
theorem erratum_line224_cheb_density_factor :
    let ϱ_bad : ℝ → ℝ := fun x ↦ (4 / Real.pi) * Real.sqrt (1 - (2 * x - 1) ^ 2)
    (∫ x, ϱ_bad x ∂shiftedChebyshevMeasure = 4 / Real.pi) ∧
      (∫ x, ϱ_bad x ∂shiftedChebyshevMeasure ≠ 1) ∧
      shiftedChebyshevMeasure.withDensity (fun x ↦ ENNReal.ofReal (ϱ_bad x)) ≠
        unitIntervalMeasure := by
  intro ϱ_bad
  have hϱ_eq : ϱ_bad = fun x ↦ (4 / Real.pi) * chebUniformDensity x := by
    ext x; rw [chebUniformDensity_def]
  have hint_cu : Integrable chebUniformDensity shiftedChebyshevMeasure := by
    refine Integrable.of_bound ?_ 1 ?_
    · rw [show chebUniformDensity = fun x ↦ Real.sqrt (1 - (2 * x - 1) ^ 2) from
        funext chebUniformDensity_def]
      exact (by fun_prop :
        Continuous fun x : ℝ ↦ Real.sqrt (1 - (2 * x - 1) ^ 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      rw [chebUniformDensity_def, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (2 * x - 1)])
  have hcu_int : ∫ x, chebUniformDensity x ∂shiftedChebyshevMeasure = 1 := by
    have hdens : ∫ x, (1 : ℝ) ∂(shiftedChebyshevMeasure.withDensity
        (fun x ↦ ENNReal.ofReal (chebUniformDensity x))) = 1 := by
      rw [shiftedChebyshevMeasure_withDensity_chebUniformDensity, integral_const, smul_eq_mul,
        mul_one, measureReal_def, unitIntervalMeasure_def, Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    have hm : Measurable fun x ↦ ENNReal.ofReal (chebUniformDensity x) := by
      rw [show chebUniformDensity = fun x ↦ Real.sqrt (1 - (2 * x - 1) ^ 2) from
        funext chebUniformDensity_def]
      fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hdens
    have hae : (fun x ↦ (ENNReal.ofReal (chebUniformDensity x)).toReal • (1 : ℝ)) =ᵐ[
        shiftedChebyshevMeasure] chebUniformDensity :=
      Eventually.of_forall fun x ↦ by
        dsimp only
        rw [smul_eq_mul, mul_one, ENNReal.toReal_ofReal (by
          rw [chebUniformDensity_def]; exact Real.sqrt_nonneg _)]
    rwa [integral_congr_ae hae] at hdens
  have hint_bad : ∫ x, ϱ_bad x ∂shiftedChebyshevMeasure = 4 / Real.pi := by
    rw [hϱ_eq, integral_const_mul, hcu_int, mul_one]
  have hne1 : ∫ x, ϱ_bad x ∂shiftedChebyshevMeasure ≠ 1 := by
    rw [hint_bad]
    have hlt : 1 < 4 / Real.pi := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
    exact hlt.ne'
  have hmeas_ne :
      shiftedChebyshevMeasure.withDensity (fun x ↦ ENNReal.ofReal (ϱ_bad x)) ≠
        unitIntervalMeasure := by
    intro heq
    have hu := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) heq
    have h1 : unitIntervalMeasure Set.univ = 1 := by
      rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one]
    have h0 :
        shiftedChebyshevMeasure.withDensity (fun x ↦ ENNReal.ofReal (ϱ_bad x)) Set.univ =
          ENNReal.ofReal (4 / Real.pi) := by
      have hm_bad : Measurable ϱ_bad := by dsimp only [ϱ_bad]; fun_prop
      have hnn_bad : ∀ x, 0 ≤ ϱ_bad x := fun x ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal
          (by rw [hϱ_eq]; exact hint_cu.const_mul _) (Eventually.of_forall hnn_bad),
        hint_bad]
    rw [h0, h1] at hu
    have hreal := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at hreal
    exact hne1 (hint_bad.trans hreal)
  exact ⟨hint_bad, hne1, hmeas_ne⟩

/-- Counterexample showing that `(1 / π) (1 - (2x - 1)²)^{-1/2}` integrates to `1 / 2 ≠ 1` on
`(0, 1)` and is not a probability density with respect to Lebesgue measure on `(0, 1)`. -/
theorem erratum_line851_cheb_prob_density :
    (∫ x in (0 : ℝ)..1, (1 / Real.pi) / Real.sqrt (1 - (2 * x - 1) ^ 2)) = 1 / 2 ∧
      (∫ x in (0 : ℝ)..1, (1 / Real.pi) / Real.sqrt (1 - (2 * x - 1) ^ 2)) ≠ 1 ∧
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
          (fun x ↦ ENNReal.ofReal ((1 / Real.pi) / Real.sqrt (1 - (2 * x - 1) ^ 2)))
          Set.univ ≠ 1 := by
  have hwt_lint :
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (shiftedChebyshevWeight x) ∂volume =
        ENNReal.ofReal (Real.pi / 2) := by
    have h := shiftedChebyshevMeasure_univ
    rw [shiftedChebyshevMeasure_def, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] at h
    exact h
  have hwt_int : ∫ x in (0 : ℝ)..1, shiftedChebyshevWeight x = Real.pi / 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ by
        rw [shiftedChebyshevWeight_def]; positivity)
        measurable_shiftedChebyshevWeight.aestronglyMeasurable,
      hwt_lint, ENNReal.toReal_ofReal (by positivity)]
  have hpi_pt (x : ℝ) :
      (1 / Real.pi) / Real.sqrt (1 - (2 * x - 1) ^ 2) =
        (1 / Real.pi) * shiftedChebyshevWeight x := by
    rw [shiftedChebyshevWeight_def]; ring
  have hpi_eq :
      (fun x : ℝ ↦ (1 / Real.pi) / Real.sqrt (1 - (2 * x - 1) ^ 2)) =
        fun x ↦ (1 / Real.pi) * shiftedChebyshevWeight x := funext hpi_pt
  have hval : (∫ x in (0 : ℝ)..1, (1 / Real.pi) / Real.sqrt (1 - (2 * x - 1) ^ 2)) = 1 / 2 := by
    rw [hpi_eq, intervalIntegral.integral_const_mul, hwt_int]
    field_simp [Real.pi_ne_zero]
  have hmeas_univ :
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
          (fun x ↦ ENNReal.ofReal ((1 / Real.pi) / Real.sqrt (1 - (2 * x - 1) ^ 2)))
          Set.univ = ENNReal.ofReal (1 / 2) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simp_rw [hpi_pt]
    have hmul : (fun x ↦ ENNReal.ofReal ((1 / Real.pi) * shiftedChebyshevWeight x)) =
        fun x ↦ ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal (shiftedChebyshevWeight x) := by
      ext x; rw [ENNReal.ofReal_mul (by positivity)]
    rw [hmul, lintegral_const_mul _ measurable_shiftedChebyshevWeight.ennreal_ofReal, hwt_lint,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero]
  refine ⟨hval, by rw [hval]; norm_num, ?_⟩
  rw [hmeas_univ]
  intro h1
  have hr := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at hr
  norm_num at hr

/-! ### Line 284: Theorem 2.2 (`‖A D_σ‖` vs `‖A‖`) -/

/-- Counterexample showing that replacing `‖A‖` by `‖A D_σ‖` in the linear-in-`t` term of
Hanson–Wright under Bernstein moment growth fails even for `n = 1` and `σ_0 ≤ 2 B`. -/
theorem erratum_line284_theorem22_ADsigma :
    let σ : Fin 1 → ℝ := fun _ ↦ (10 : ℝ) ^ (-6 : ℝ)
    let p0 : ℝ := σ 0 ^ 2 / 4
    let p1 : ℝ := 1 - σ 0 ^ 2 / 2
    let P : Measure (Fin 3) :=
      ENNReal.ofReal p0 • Measure.dirac 0 + ENNReal.ofReal p1 • Measure.dirac 1 +
        ENNReal.ofReal p0 • Measure.dirac 2
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
    let D_σ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun j ↦ (σ j : ℂ)
    let ξ : Fin 1 → Fin 3 → ℂ := fun _ j ↦ if j = 0 then -1 else if j = 1 then 0 else 1
    let t : ℝ := 30
    IsProbabilityMeasure P ∧
      iIndepFun ξ P ∧
      (∀ i, AEMeasurable (ξ i) P) ∧
      (∀ i, ∫ ω, ξ i ω ∂P = 0) ∧
      (∀ i, 0 ≤ σ i ∧ σ i ≤ 2 * (1 : ℝ)) ∧
      (∀ i (p : ℕ), 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) P) ∧
      (∀ i (p : ℕ), 1 ≤ p →
        ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂P ≤ (p.factorial : ℝ) * (1 : ℝ) ^ (2 * p - 2) * σ i ^ 2 / 2) ∧
      Real.exp (-t) < P.real {ω |
        256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * t +
          8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
        Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
          ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P} := by
  intro σ p0 p1 P A D_σ ξ t
  have hp0_nn : 0 ≤ p0 := by dsimp [p0, σ]; norm_num
  have hp1_nn : 0 ≤ p1 := by dsimp [p1, σ]; norm_num
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp0_nn hp1_nn,
      ← ENNReal.ofReal_add (add_nonneg hp0_nn hp1_nn) hp0_nn]
    have hsum : p0 + p1 + p0 = 1 := by dsimp [p0, p1]; ring
    rw [hsum, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hP_pt (j : Fin 3) : P.real {j} = if j = 0 then p0 else if j = 1 then p1 else p0 := by
    rw [measureReal_def]
    simp only [P, add_apply, smul_apply, smul_eq_mul]
    fin_cases j <;>
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hp0_nn, hp1_nn,
        ENNReal.toReal_ofReal]
  have hindep : iIndepFun ξ P := iIndepFun_finOne ξ
  have hmeas : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (Measurable.of_discrete).aemeasurable
  have hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0 := fun i ↦ by
    rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_three]
    simp only [hP_pt, ξ, ↓reduceIte, Fin.isValue, Fin.reduceEq, Complex.real_smul]
    ring
  have hint_pow : ∀ i (p : ℕ), 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) P :=
    fun _ _ _ ↦ Integrable.of_finite
  have hint_mom_eq : ∀ i (p : ℕ), 1 ≤ p → ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂P = σ 0 ^ 2 / 2 :=
    fun i p hp ↦ by
      rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_three]
      have hp2 : 2 * p ≠ 0 := by omega
      simp only [hP_pt, ξ, ↓reduceIte, Fin.isValue, Fin.reduceEq, norm_neg, norm_one, one_pow,
        norm_zero, zero_pow hp2, smul_eq_mul, mul_one, mul_zero, add_zero]
      dsimp only [p0]; ring
  have hmom : ∀ i (p : ℕ), 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂P ≤ (p.factorial : ℝ) * (1 : ℝ) ^ (2 * p - 2) * σ i ^ 2 / 2 :=
    fun i p hp ↦ by
      rw [hint_mom_eq i p hp, one_pow, mul_one]
      have hfac : (1 : ℝ) ≤ (p.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt p.factorial_pos
      calc σ 0 ^ 2 / 2 = 1 * σ (0 : Fin 1) ^ 2 / 2 := by rw [one_mul]
        _ ≤ (p.factorial : ℝ) * σ i ^ 2 / 2 := by
          rw [show i = 0 from Subsingleton.elim i 0]; gcongr
  have hquad_pt (ω : Fin 3) :
      Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) = ‖ξ 0 ω‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, A, one_mul,
      Pi.star_apply, Fin.isValue]
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hexp_quad :
      ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P = σ 0 ^ 2 / 2 := by
    simp_rw [hquad_pt]
    simpa using hint_mom_eq 0 1 le_rfl
  have hAD_eq : A * D_σ = Matrix.diagonal (fun j : Fin 1 ↦ (σ j : ℂ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, D_σ]
  have hAD_frob : frobeniusNorm (A * D_σ) = σ 0 := by
    rw [hAD_eq, frobeniusNorm_def, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.diagonal_apply_eq]
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [σ]; positivity : 0 ≤ σ 0),
      Real.sqrt_sq (by dsimp [σ]; norm_num)]
  have hAD_op : ‖A * D_σ‖ ≤ σ 0 := (l2_opNorm_le_frobeniusNorm (A * D_σ)).trans_eq hAD_frob
  have hrhs_lt :
      256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * t +
        8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t < 1 - σ 0 ^ 2 / 2 := by
    have h1 : 256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * t ≤ 256 * σ 0 * 30 := by
      dsimp only [t]
      calc 256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * 30 = 256 * ‖A * D_σ‖ * 30 := by ring
        _ ≤ 256 * σ 0 * 30 := by gcongr
    have h2 : 8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
        8 * 2 * σ 0 * 6 := by
      rw [hAD_frob]
      have hσ0 : 0 < σ 0 := by dsimp [σ]; norm_num
      have hsqrt3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hsqrt30 : Real.sqrt 30 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hsq : Real.sqrt 3 * Real.sqrt 30 < 2 * 6 :=
        mul_lt_mul'' hsqrt3 hsqrt30 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      dsimp only [t]
      calc 8 * Real.sqrt 3 * 1 * σ 0 * Real.sqrt 30
          = 8 * σ 0 * (Real.sqrt 3 * Real.sqrt 30) := by ring
        _ < 8 * σ 0 * (2 * 6) := mul_lt_mul_of_pos_left hsq (mul_pos (by norm_num) hσ0)
        _ = 8 * 2 * σ 0 * 6 := by ring
    have hnum : 256 * σ 0 * 30 + 8 * 2 * σ 0 * 6 < 1 - σ 0 ^ 2 / 2 := by
      dsimp [σ]; norm_num
    exact (add_lt_add_of_le_of_lt h1 h2).trans hnum
  have hsub : ({0, 2} : Set (Fin 3)) ⊆ {ω |
      256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * t +
        8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
      Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
        ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P} := by
    intro ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hω ⊢
    rw [hquad_pt, hexp_quad]
    rcases hω with rfl | rfl
    · simpa [ξ] using hrhs_lt
    · simpa [ξ] using hrhs_lt
  have hprob_ge : 5 * (10 : ℝ) ^ (-13 : ℝ) ≤ P.real ({0, 2} : Set (Fin 3)) := by
    rw [show ({0, 2} : Set (Fin 3)) = {0} ∪ {2} from rfl,
      measureReal_union (by simp) (MeasurableSet.singleton _), hP_pt 0, hP_pt 2]
    dsimp only [p0, σ]; norm_num
  have htail_lt : Real.exp (-t) < P.real {ω |
      256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * t +
        8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
      Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
        ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P} :=
    exp_neg_thirty_lt.trans_le (hprob_ge.trans (measureReal_mono hsub))
  exact ⟨hprob, hindep, hmeas, hmean, fun i ↦ ⟨by dsimp [σ]; norm_num, by dsimp [σ]; norm_num⟩,
    hint_pow, hmom, htail_lt⟩

/-- Counterexample showing that Theorem 2.2 omits the necessary assumption
`σ_i ≤ 2 B`: when `σ_0 ≤ 2 B < σ_1`, the Bernstein moment condition holds for all `p ≥ 1`, yet
both the `‖A‖`-repaired bound and the literal `.tex:284` `‖A D_σ‖` bound fail at `t = 1`. -/
theorem erratum_line284_theorem22_sigma_gt_two_B :
    let σ : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.sqrt 2 else Real.sqrt 2 * Real.exp (500 ^ 2 / 2)
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 0], ![1, 0]]
    let D_σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun j ↦ (σ j : ℂ)
    let P0 : Measure (Fin 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let P : Measure (Fin 2 → Fin 2) := Measure.pi (fun _ : Fin 2 ↦ P0)
    let ξ : Fin 2 → (Fin 2 → Fin 2) → ℂ :=
      fun i ω ↦ if i = 0 then (if ω 0 = 0 then -1 else 1) else (if ω 1 = 0 then -500 else 500)
    let t : ℝ := 1
    IsProbabilityMeasure P ∧
      iIndepFun ξ P ∧
      (∀ i, AEMeasurable (ξ i) P) ∧
      (∀ i, ∫ ω, ξ i ω ∂P = 0) ∧
      ((∀ i, 0 ≤ σ i) ∧ σ 0 ≤ 2 * (1 : ℝ) ∧ 2 * (1 : ℝ) < σ 1) ∧
      (∀ i (p : ℕ), 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) P) ∧
      (∀ i (p : ℕ), 1 ≤ p →
        ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂P ≤ (p.factorial : ℝ) * (1 : ℝ) ^ (2 * p - 2) * σ i ^ 2 / 2) ∧
      Real.exp (-t) < P.real {ω |
        256 * (1 : ℝ) ^ 2 * ‖A‖ * t +
          8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
        Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
          ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P} ∧
      Real.exp (-t) < P.real {ω |
        256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * t +
          8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
        Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
          ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P} := by
  intro σ A D_σ P0 P ξ t
  have hP0_univ : P0 Set.univ = 1 := by
    simp only [P0, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hP0_prob : IsProbabilityMeasure P0 := ⟨hP0_univ⟩
  have hprob : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  have hP0_pt (j : Fin 2) : P0 {j} = 1 / 2 := by
    fin_cases j <;> simp [P0, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  have hP_pt (ω : Fin 2 → Fin 2) : P.real {ω} = 1 / 4 := by
    rw [measureReal_def]
    dsimp only [P]
    rw [Measure.pi_singleton, Fin.prod_univ_two, hP0_pt (ω 0), hP0_pt (ω 1)]
    norm_num
  have hindep : iIndepFun ξ P := by
    let X : (i : Fin 2) → Fin 2 → ℂ := fun i j ↦
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then -500 else 500)
    have hX : ∀ i : Fin 2, AEMeasurable (X i) P0 := fun i ↦
      (Measurable.of_discrete).aemeasurable
    have h_pi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ P0) hX
    have hξ_eq : ξ = fun i ω ↦ X i (ω i) := by
      ext i ω
      fin_cases i <;> rfl
    rwa [hξ_eq]
  have hmeas : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (Measurable.of_discrete).aemeasurable
  have hsum_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : (Fin 2 → Fin 2) → E) :
      ∫ ω, f ω ∂P = (1 / 4 : ℝ) •
        (f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1]) := by
    rw [integral_fintype (Integrable.of_finite)]
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hP_pt, finTwoArrowEquiv_symm_apply]
    simp only [smul_add, add_assoc]
  have hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0 := fun i ↦ by
    rw [hsum_pi (ξ i)]
    fin_cases i <;> simp [ξ]
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ by
    fin_cases i <;> dsimp [σ] <;> positivity
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hσ0_le : σ 0 ≤ 2 * (1 : ℝ) := by
    dsimp [σ]
    linarith
  have hσ1_gt : 2 * (1 : ℝ) < σ 1 := by
    have h1 : (2 : ℝ) < 500 ^ 2 / 2 := by norm_num
    have hexp : Real.exp 2 < Real.exp (500 ^ 2 / 2) := Real.exp_lt_exp.mpr h1
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have hpow : (2 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
        pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      exact hpow
    have hexp4 : (4 : ℝ) < Real.exp (500 ^ 2 / 2) := h4.trans hexp
    have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [σ]
    change 2 * (1 : ℝ) < Real.sqrt 2 * Real.exp (500 ^ 2 / 2)
    nlinarith
  have hint_pow : ∀ i (p : ℕ), 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) P :=
    fun _ _ _ ↦ Integrable.of_finite
  have hmom0 : ∀ (p : ℕ), 1 ≤ p →
      ∫ ω, ‖ξ 0 ω‖ ^ (2 * p) ∂P ≤ (p.factorial : ℝ) * (1 : ℝ) ^ (2 * p - 2) * σ 0 ^ 2 / 2 := by
    intro p hp
    have hnorm0 (ω : Fin 2 → Fin 2) : ‖ξ 0 ω‖ = 1 := by
      dsimp only [ξ]
      simp only [Fin.isValue, ↓reduceIte]
      split_ifs <;> simp
    have hint0 : ∫ ω, ‖ξ 0 ω‖ ^ (2 * p) ∂P = 1 := by
      simp_rw [hnorm0, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hfac : (1 : ℝ) ≤ (p.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt p.factorial_pos
    have hσ0_sq : σ 0 ^ 2 / 2 = 1 := by
      dsimp [σ]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    calc ∫ ω, ‖ξ 0 ω‖ ^ (2 * p) ∂P = 1 := hint0
      _ = 1 * (σ 0 ^ 2 / 2) := by rw [hσ0_sq, mul_one]
      _ ≤ (p.factorial : ℝ) * (σ 0 ^ 2 / 2) := by gcongr
      _ = (p.factorial : ℝ) * (1 : ℝ) ^ (2 * p - 2) * σ 0 ^ 2 / 2 := by ring
  have hmom1 : ∀ (p : ℕ), 1 ≤ p →
      ∫ ω, ‖ξ 1 ω‖ ^ (2 * p) ∂P ≤ (p.factorial : ℝ) * (1 : ℝ) ^ (2 * p - 2) * σ 1 ^ 2 / 2 := by
    intro p hp
    have hnorm1 (ω : Fin 2 → Fin 2) : ‖ξ 1 ω‖ = 500 := by
      dsimp only [ξ]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      split_ifs <;> norm_num
    have hint1 : ∫ ω, ‖ξ 1 ω‖ ^ (2 * p) ∂P = (500 : ℝ) ^ (2 * p) := by
      simp_rw [hnorm1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hσ1_sq : σ 1 ^ 2 / 2 = Real.exp (500 ^ 2) := by
      dsimp [σ]
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
      norm_num
    have hpow_le : (500 : ℝ) ^ (2 * p) ≤ (p.factorial : ℝ) * Real.exp (500 ^ 2) := by
      have h1 : ((500 ^ 2 : ℝ) ^ p) / (p.factorial : ℝ) ≤ Real.exp (500 ^ 2) :=
        @Real.pow_div_factorial_le_exp (500 ^ 2 : ℝ) (by positivity) p
      have h2 :=
        (div_le_iff₀ (Nat.cast_pos.mpr p.factorial_pos : (0 : ℝ) < p.factorial)).mp h1
      rwa [← pow_mul, mul_comm (Real.exp (500 ^ 2))] at h2
    calc ∫ ω, ‖ξ 1 ω‖ ^ (2 * p) ∂P = (500 : ℝ) ^ (2 * p) := hint1
      _ ≤ (p.factorial : ℝ) * Real.exp (500 ^ 2) := hpow_le
      _ = (p.factorial : ℝ) * (1 : ℝ) ^ (2 * p - 2) * σ 1 ^ 2 / 2 := by
          rw [one_pow, mul_one, show (p.factorial : ℝ) * σ 1 ^ 2 / 2 =
            (p.factorial : ℝ) * (σ 1 ^ 2 / 2) by ring, hσ1_sq]
  have hmom : ∀ i (p : ℕ), 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂P ≤ (p.factorial : ℝ) * (1 : ℝ) ^ (2 * p - 2) * σ i ^ 2 / 2 := by
    intro i p hp
    fin_cases i
    · exact hmom0 p hp
    · exact hmom1 p hp
  have hquad_pt (ω : Fin 2 → Fin 2) :
      Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) =
        Complex.re (star (ξ 1 ω) * ξ 0 ω) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, A,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.star_apply, Fin.isValue, zero_mul, add_zero, one_mul, mul_zero, zero_add]
  have hexp_quad :
      ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P = 0 := by
    simp_rw [hquad_pt]
    rw [hsum_pi (fun ω' ↦ Complex.re (star (ξ 1 ω') * ξ 0 ω'))]
    simp [ξ, smul_eq_mul]
  have hA_frob : frobeniusNorm A = 1 := by
    rw [frobeniusNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A]
  have hA_op : ‖A‖ ≤ 1 := (l2_opNorm_le_frobeniusNorm A).trans_eq hA_frob
  have hAD_eq : A * D_σ = Matrix.of ![![(0 : ℂ), 0], ![(σ 0 : ℂ), 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, D_σ, Matrix.mul_apply, Fin.sum_univ_two]
  have hAD_frob : frobeniusNorm (A * D_σ) = Real.sqrt 2 := by
    rw [hAD_eq, frobeniusNorm_def]
    simp_rw [Fin.sum_univ_two]
    simp [Complex.norm_real, σ]
  have hAD_op : ‖A * D_σ‖ ≤ Real.sqrt 2 :=
    (l2_opNorm_le_frobeniusNorm (A * D_σ)).trans_eq hAD_frob
  have hsqrt3_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hcross_lt : Real.sqrt 3 * Real.sqrt 2 < 2 * (3 / 2) :=
    mul_lt_mul'' hsqrt3_lt hsqrt2_lt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbound_A :
      256 * (1 : ℝ) ^ 2 * ‖A‖ * t + 8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
        500 := by
    dsimp only [t]
    rw [hAD_frob, Real.sqrt_one, mul_one, mul_one, one_pow, mul_one, mul_one]
    linarith [hA_op, hcross_lt]
  have hbound_AD :
      256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * t +
          8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t < 500 := by
    dsimp only [t]
    rw [hAD_frob, Real.sqrt_one, mul_one, mul_one, one_pow, mul_one, mul_one]
    have hAD_lt : ‖A * D_σ‖ < 3 / 2 := hAD_op.trans_lt hsqrt2_lt
    linarith [hAD_lt, hcross_lt]
  have hsub_A : ({![0, 0], ![1, 1]} : Set (Fin 2 → Fin 2)) ⊆ {ω |
      256 * (1 : ℝ) ^ 2 * ‖A‖ * t +
        8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
      Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
        ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P} := by
    intro ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hω ⊢
    rw [hquad_pt, hexp_quad, sub_zero]
    rcases hω with rfl | rfl
    · have hval : Complex.re (star (ξ 1 ![0, 0]) * ξ 0 ![0, 0]) = 500 := by simp [ξ]
      exact hval ▸ hbound_A
    · have hval : Complex.re (star (ξ 1 ![1, 1]) * ξ 0 ![1, 1]) = 500 := by simp [ξ]
      exact hval ▸ hbound_A
  have hsub_AD : ({![0, 0], ![1, 1]} : Set (Fin 2 → Fin 2)) ⊆ {ω |
      256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * t +
        8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
      Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
        ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P} := by
    intro ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hω ⊢
    rw [hquad_pt, hexp_quad, sub_zero]
    rcases hω with rfl | rfl
    · have hval : Complex.re (star (ξ 1 ![0, 0]) * ξ 0 ![0, 0]) = 500 := by simp [ξ]
      exact hval ▸ hbound_AD
    · have hval : Complex.re (star (ξ 1 ![1, 1]) * ξ 0 ![1, 1]) = 500 := by simp [ξ]
      exact hval ▸ hbound_AD
  have hprob_set : P.real ({![0, 0], ![1, 1]} : Set (Fin 2 → Fin 2)) = 1 / 2 := by
    have hdisj : Disjoint ({![0, 0]} : Set (Fin 2 → Fin 2)) {![1, 1]} := by
      rw [Set.disjoint_singleton]
      intro h
      have := congrFun h 0
      norm_num at this
    rw [show ({![0, 0], ![1, 1]} : Set (Fin 2 → Fin 2)) = {![0, 0]} ∪ {![1, 1]} from rfl,
      measureReal_union hdisj (MeasurableSet.singleton _), hP_pt ![0, 0], hP_pt ![1, 1]]
    norm_num
  have hexp_lt_half : Real.exp (-t) < 1 / 2 := by
    dsimp only [t]
    rw [Real.exp_neg, ← one_div]
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  have htail_A : Real.exp (-t) < P.real {ω |
      256 * (1 : ℝ) ^ 2 * ‖A‖ * t +
        8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
      Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
        ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P} :=
    hexp_lt_half.trans_le (hprob_set ▸ measureReal_mono hsub_A)
  have htail_AD : Real.exp (-t) < P.real {ω |
      256 * (1 : ℝ) ^ 2 * ‖A * D_σ‖ * t +
        8 * Real.sqrt 3 * 1 * frobeniusNorm (A * D_σ) * Real.sqrt t <
      Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
        ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂P} :=
    hexp_lt_half.trans_le (hprob_set ▸ measureReal_mono hsub_AD)
  exact ⟨hprob, hindep, hmeas, hmean, ⟨hσ_nn, hσ0_le, hσ1_gt⟩, hint_pow, hmom, htail_A, htail_AD⟩

/-! ### Line 400: SVD Formula Shape and `Σ` vs `Σᴴ` Counterexamples -/

/-- Counterexample showing that for a non-square `2 × 1` weighted design matrix
`W^{1/2} L = U Σ Vᴴ`, `(Σᴴ Σ)⁻¹` is `1 × 1` and `Σᴴ` is `1 × 2`, whereas printing `Σ` (`2 × 1`)
without conjugate transpose is dimensionally incompatible. -/
theorem erratum_line400_svd_nonsquare_shape :
    let η : Fin 1 → Fin 2 → ℂ := fun _ j ↦ if j = 0 then 1 else 0
    let xs : Fin 2 → Fin 2 := id
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let Sigma : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let U : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let V : Matrix.unitaryGroup (Fin 1) ℂ := 1
    let target : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    weightedDesignMatrix η xs w =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * Sigma * (V : Matrix (Fin 1) (Fin 1) ℂ)ᴴ ∧
      IsUnit (Sigmaᴴ * Sigma) ∧
      (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w = target ∧
      (V : Matrix (Fin 1) (Fin 1) ℂ) * (Sigmaᴴ * Sigma)⁻¹ * Sigmaᴴ *
          (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = target ∧
      Fintype.card (Fin 1) ≠ Fintype.card (Fin 2) := by
  intro η xs w Sigma U V target
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  have hV : (V : Matrix (Fin 1) (Fin 1) ℂ) = 1 := rfl
  have hsvd : weightedDesignMatrix η xs w =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * Sigma * (V : Matrix (Fin 1) (Fin 1) ℂ)ᴴ := by
    rw [hU, hV, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i k
    simp [weightedDesignMatrix_apply, η, w, xs, Sigma]
  have hSS : Sigmaᴴ * Sigma = 1 := by
    ext k l
    fin_cases k; fin_cases l
    simp [Sigma, Matrix.mul_apply]
  have hSig : IsUnit (Sigmaᴴ * Sigma) := hSS ▸ isUnit_one
  have hlhs : (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w =
      (V : Matrix (Fin 1) (Fin 1) ℂ) * (Sigmaᴴ * Sigma)⁻¹ * Sigmaᴴ *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
    weightedLSSolve_svd_identity η xs (fun _ ↦ zero_le_one) U V Sigma hsvd hSig
  have hrhs : (V : Matrix (Fin 1) (Fin 1) ℂ) * (Sigmaᴴ * Sigma)⁻¹ * Sigmaᴴ *
      (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = target := by
    rw [hSS, inv_one]
    ext k j
    fin_cases k; fin_cases j <;>
      simp [U, V, Sigma, target, Matrix.conjTranspose_apply]
  exact ⟨hsvd, hSig, hlhs.trans hrhs, hrhs, by simp⟩

/-- Counterexample showing that even when `n = m = 2` so `V (Σᴴ Σ)⁻¹ Σ Uᴴ` typechecks, it
disagrees with `(Lᴴ W L)⁻¹ Lᴴ W^{1/2}` unless `Σ` is replaced by `Σᴴ`. -/
theorem erratum_line400_svd_two_by_two :
    let Sigma : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
    let η : Fin 2 → Fin 2 → ℂ := fun k i ↦ Sigma i k
    let xs : Fin 2 → Fin 2 := id
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let U : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let V : Matrix.unitaryGroup (Fin 2) ℂ := 1
    sampleMatrix η xs = Sigma ∧
      weightedDesignMatrix η xs w =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * Sigma * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      IsUnit (Sigmaᴴ * Sigma) ∧
      (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w ≠
        (V : Matrix (Fin 2) (Fin 2) ℂ) * (Sigmaᴴ * Sigma)⁻¹ * Sigma *
          (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w =
        (V : Matrix (Fin 2) (Fin 2) ℂ) * (Sigmaᴴ * Sigma)⁻¹ * Sigmaᴴ *
          (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  intro Sigma η xs w U V
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  have hL : sampleMatrix η xs = Sigma := by
    ext i k; simp [sampleMatrix_apply, η, xs]
  have hsvd : weightedDesignMatrix η xs w =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * Sigma * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [hU, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i k
    simp [weightedDesignMatrix_apply, w, η, xs]
  have hSS_eq : Sigmaᴴ * Sigma = Matrix.of ![![(1 : ℂ), 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma, Matrix.mul_apply]
  have hSS_inv_eq : (Sigmaᴴ * Sigma)⁻¹ = Matrix.of ![![(2 : ℂ), -1], ![-1, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hSS_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · norm_num
    · norm_num
  have hSig : IsUnit (Sigmaᴴ * Sigma) :=
    isUnit_iff_exists_inv.mpr ⟨Matrix.of ![![(2 : ℂ), -1], ![-1, 1]], by
      rw [hSS_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num
      · norm_num⟩
  have hid := weightedLSSolve_svd_identity η xs (fun _ ↦ zero_le_one) U V Sigma hsvd hSig
  have hne : (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w ≠
      (V : Matrix (Fin 2) (Fin 2) ℂ) * (Sigmaᴴ * Sigma)⁻¹ * Sigma *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [hid]
    intro heq
    rw [hU, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hSS_inv_eq] at heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.conjTranspose_apply,
      Sigma] at h00
    norm_num at h00
  exact ⟨hL, hsvd, hSig, hne, hid⟩

end Papers.arxiv_2204_04436
