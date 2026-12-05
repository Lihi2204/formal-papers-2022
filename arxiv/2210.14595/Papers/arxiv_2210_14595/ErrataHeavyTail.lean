module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2210_14595.Defs
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexamples for Heavy-Tail Source Discrepancies

This module constructs concrete, 0-`sorry` standard-Lean-axiom counterexamples on 1D controllable
plants with i.i.d. symmetric Rademacher process noise $w_k \in \{\pm \sigma\}$ to the four
literal heavy-tail formulas in `extension.tex` and `proof_opt.tex`:

1. `Papers.«arxiv-2210.14595».counterexample_lemma_fourth_order_moment_of_response`
   (`proof_opt.tex`, lines 181–187; `extension.tex`, line 20):
   $\mathbb{E}[\|\tilde{w}_1\|_{P_0}^4] = 41 > 32 = \tilde{\mu}_{4,\mathrm{lit}}$, disproving the
   missing square on $\mathrm{tr}(W P_0)$ and coefficient $2$ in place of $6$.
2. `Papers.«arxiv-2210.14595».counterexample_lemma_escape_prob_heavytail`
   (`proof_opt.tex`, lines 227–234; `extension.tex`, line 37):
   scaling $P = c I$ with small $c > 0$ sends $\mathcal{P}_{\mathrm{lit}}(1) \to 0$ while
   $\mathbb{P}(\|\tilde{x}_1\| \ge 1) = 1$, disproving the omitted $\|P^{-1}\|^2$ factor.
3. `Papers.«arxiv-2210.14595».counterexample_thm_moment_prob_heavytail_part2`
   (`extension.tex`, lines 33–38):
   for the same 1D system at $k = 1$, $\mathbb{P}(u_1 \neq K_1 x_1) = 1 >
   t \, \mathcal{P}_{\mathrm{lit}}(M / \mathcal{K})$.
4. `Papers.«arxiv-2210.14595».counterexample_thm_gap_heavytail`
   (`extension.tex`, lines 46–56):
   for the same 1D system with $P = 10^{-12} I$, $J^{K_1, M, t} - J^{K_1} \ge 1/2$ while
   $2 C_1 C_2 \tilde{\mathcal{G}}_{\mathrm{lit}} + (C_2^2 + C_3)\tilde{\mathcal{G}}_{\mathrm{lit}}^2
   < 1/100$.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2210_14595

section MatrixAndNormHelpers

private lemma isControllable_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.IsControllable A (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro x _
  simpa only [Matrix.one_mulVec] using Matrix.mulVec_mem_reachableSubmodule A 1 x

private lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hsymm : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hdot : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
  simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_pos hc hdot

private lemma l2_opNorm_smul_one {n : ℕ} [NeZero n] (c : ℝ) :
    ‖c • (1 : Matrix (Fin n) (Fin n) ℝ)‖ = |c| := by
  have hdiag : c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  rw [Finset.sup_const hne, coe_nnNorm, Real.norm_eq_abs]

private lemma inv_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • 1 := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma posDefMatNorm_smul_one_right {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (c : ℝ) :
    posDefMatNorm P (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = |c| * ‖P⁻¹‖ := by
  have hinv_sq : (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  rw [posDefMatNorm_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hinv_sq]
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [norm_smul, Real.norm_eq_abs]

private lemma posDefMatNorm_one_left {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    posDefMatNorm (1 : Matrix (Fin n) (Fin n) ℝ) Q = ‖Q‖ := by
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := CFC.sqrt_one
  have hinv1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [posDefMatNorm_def, hsqrt1, hinv1, Matrix.one_mul, Matrix.mul_one]

private lemma inducedMatNorm_one_eq_one {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    inducedMatNorm Q (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have hunit : IsUnit (CFC.sqrt Q).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt Q)).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)
  rw [inducedMatNorm_def, Matrix.mul_one, Matrix.mul_nonsing_inv _ hunit]
  simp

private lemma inducedMatNorm_zero_right {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    inducedMatNorm Q (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [inducedMatNorm_def]

private lemma steinSeries_smul_one_smul_one {n : ℕ} (a w : ℝ) (ha : |a| < 1) :
    Matrix.steinSeries (a • (1 : Matrix (Fin n) (Fin n) ℝ)) (w • 1) =
      (w / (1 - a ^ 2)) • 1 := by
  have hstab : (a • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSchurStable :=
    Matrix.isSchurStable_smul_one ha
  have hsol : Matrix.steinLinearMap (a • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((w / (1 - a ^ 2)) • 1) = w • 1 := by
    have hne : 1 - a ^ 2 ≠ 0 := by nlinarith [abs_lt.mp ha]
    rw [Matrix.steinLinearMap_apply]
    ext i j
    by_cases hij : i = j <;> simp [hij, smul_smul]
    field_simp [hne]
  exact (hstab.eq_steinSeries_of_steinLinearMap_eq hsol).symm

private lemma trace_smul_one_fin1 (c : ℝ) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace = c := by
  simp [Matrix.trace]

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma toEuclideanLin_smul_one_fin1 (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x = c • x := by
  ext i
  fin_cases i
  simp [Matrix.toEuclideanLin]

private lemma steadyStateNoiseCov_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    steadyStateNoiseCov A B K₀ W = Matrix.steinSeries (A + B * K₀)ᵀ W := rfl

private lemma posDefMatNorm_smul_one_smul_one {n : ℕ} [NeZero n] {a b : ℝ} (ha : 0 < a) :
    posDefMatNorm (a • (1 : Matrix (Fin n) (Fin n) ℝ)) (b • 1) = |b| / a := by
  rw [posDefMatNorm_smul_one_right (posDef_smul_one ha), inv_smul_one ha.ne',
    l2_opNorm_smul_one, abs_inv, abs_of_pos ha, div_eq_mul_inv]

private lemma posDefVecNorm_sq_smul_one_fin1 {c : ℝ} (hc : 0 < c)
    (v : EuclideanSpace ℝ (Fin 1)) :
    posDefVecNorm (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) v ^ 2 = c * (v 0) ^ 2 := by
  rw [posDefVecNorm_sq_eq_dotProduct (posDef_smul_one hc).posSemidef]
  simp [dotProduct, Matrix.smul_mulVec]
  ring

private lemma posDefVecNorm_sq_one_fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    posDefVecNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) v ^ 2 = (v 0) ^ 2 := by
  rw [posDefVecNorm_sq_eq_dotProduct Matrix.PosDef.one.posSemidef]
  simp [dotProduct]
  ring

private lemma one_sub_half_rpow_quarter_pow_four_gt :
    (1 / 4096 : ℝ) < (1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
  have hpow : ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) < 7 / 8 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [hpow]
    norm_num
  have hsub : (1 / 8 : ℝ) < 1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by linarith
  calc (1 / 4096 : ℝ) = (1 / 8 : ℝ) ^ 4 := by norm_num
    _ < (1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by gcongr

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Ω → Prop} (h : ∀ᵐ ω ∂μ, P ω) :
    μ.real {ω | P ω} = 1 := by
  have hcompl : μ {ω | P ω}ᶜ = 0 := by
    simpa [Set.compl_ofPred] using ae_iff.mp h
  have hge : (1 : ℝ≥0∞) ≤ μ {ω | P ω} := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ ({ω | P ω} ∪ {ω | P ω}ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ {ω | P ω} + μ {ω | P ω}ᶜ := measure_union_le _ _
      _ = μ {ω | P ω} := by rw [hcompl, add_zero]
  have hle : μ {ω | P ω} ≤ 1 := by
    calc μ {ω | P ω} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [measureReal_def, le_antisymm hle hge, ENNReal.toReal_one]

end MatrixAndNormHelpers

section RademacherHelpers

private noncomputable def radVec (x : ℝ) : EuclideanSpace ℝ (Fin 1) := !₂[x]

@[simp]
private lemma radVec_apply (x : ℝ) (i : Fin 1) : radVec x i = x := by
  fin_cases i
  rfl

private lemma norm_radVec (x : ℝ) : ‖radVec x‖ = |x| := by
  rw [norm_fin1_eq_abs, radVec_apply]

private noncomputable def radStepMeasure (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (radVec σ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (radVec (-σ))

private instance isProbabilityMeasure_radStepMeasure (σ : ℝ) :
    IsProbabilityMeasure (radStepMeasure σ) := by
  refine ⟨?_⟩
  simp [radStepMeasure, ENNReal.inv_two_add_inv_two]

private noncomputable def radMeasure (σ : ℝ) : Measure (ℕ → EuclideanSpace ℝ (Fin 1)) :=
  Measure.infinitePi (fun _ ↦ radStepMeasure σ)

private instance isProbabilityMeasure_radMeasure (σ : ℝ) :
    IsProbabilityMeasure (radMeasure σ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ ↦ radStepMeasure σ)))

private lemma radMeasure_map_eval (σ : ℝ) (k : ℕ) :
    (radMeasure σ).map (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ ω k) = radStepMeasure σ :=
  Measure.infinitePi_map_eval (fun _ ↦ radStepMeasure σ) k

private lemma integral_radStepMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (σ : ℝ) (f : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ x, f x ∂(radStepMeasure σ) = (1 / 2 : ℝ) • f (radVec σ) + (1 / 2 : ℝ) • f (radVec (-σ)) := by
  have h1 : Integrable f (Measure.dirac (radVec σ)) := integrable_dirac (by simp)
  have h2 : Integrable f (Measure.dirac (radVec (-σ))) := integrable_dirac (by simp)
  have h1s : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (radVec σ)) :=
    h1.smul_measure (by simp)
  have h2s : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (radVec (-σ))) :=
    h2.smul_measure (by simp)
  rw [radStepMeasure, integral_add_measure h1s h2s, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [one_div]

private lemma ae_radMeasure_eq_pm (σ : ℝ) :
    ∀ᵐ ω ∂(radMeasure σ), ∀ k : ℕ, ω k = radVec σ ∨ ω k = radVec (-σ) := by
  rw [ae_all_iff]
  intro k
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {radVec σ, radVec (-σ)}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton _).insert (radVec σ)
  have hpre : {ω : ℕ → EuclideanSpace ℝ (Fin 1) | ¬ (ω k = radVec σ ∨ ω k = radVec (-σ))} =
      (fun ω ↦ ω k) ⁻¹' Sᶜ := by
    ext ω
    simp [S]
  rw [ae_iff, hpre, ← Measure.map_apply (measurable_pi_apply k) hS_meas.compl,
    radMeasure_map_eval σ k]
  have h1 : radVec σ ∉ Sᶜ := by simp [S]
  have h2 : radVec (-σ) ∉ Sᶜ := by simp [S]
  simp [radStepMeasure, Measure.dirac_apply' _ hS_meas.compl, h1, h2]

private lemma memLp_radMeasure_eval {σ : ℝ} (hσ : 0 ≤ σ) (p : ℝ≥0∞) (k : ℕ) :
    MemLp (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ ω k) p (radMeasure σ) := by
  refine MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable σ ?_
  filter_upwards [ae_radMeasure_eq_pm σ] with ω hω
  rcases hω k with hk | hk
  · rw [hk, norm_radVec, abs_of_nonneg hσ]
  · rw [hk, norm_radVec, abs_neg, abs_of_nonneg hσ]

private lemma integral_radMeasure_eval (σ : ℝ) (k : ℕ) :
    ∫ ω : ℕ → EuclideanSpace ℝ (Fin 1), ω k ∂(radMeasure σ) = 0 := by
  have hmap : ∫ ω : ℕ → EuclideanSpace ℝ (Fin 1), ω k ∂(radMeasure σ) =
      ∫ x : EuclideanSpace ℝ (Fin 1), x ∂((radMeasure σ).map (fun ω ↦ ω k)) :=
    (integral_map (μ := radMeasure σ) (φ := fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ ω k)
      (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ x)
      (measurable_pi_apply k).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  rw [hmap, radMeasure_map_eval σ k, integral_radStepMeasure]
  ext i
  fin_cases i
  simp

private lemma covMatrix_radMeasure_eval {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    TauCeti.covMatrix ((radMeasure σ).map (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ ω k)) =
      (σ ^ 2 : ℝ) • 1 := by
  rw [radMeasure_map_eval σ k]
  ext i j
  fin_cases i
  fin_cases j
  change TauCeti.covMatrix (radStepMeasure σ) 0 0 =
    ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
  rw [TauCeti.covMatrix_apply]
  have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) 2 (radStepMeasure σ) := by
    refine MemLp.of_bound
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.aestronglyMeasurable σ ?_
    have hae : ∀ᵐ z ∂(radStepMeasure σ), z = radVec σ ∨ z = radVec (-σ) := by
      let S : Set (EuclideanSpace ℝ (Fin 1)) := {radVec σ, radVec (-σ)}
      have hS_meas : MeasurableSet S := (measurableSet_singleton _).insert (radVec σ)
      have hpre : {z : EuclideanSpace ℝ (Fin 1) | ¬ (z = radVec σ ∨ z = radVec (-σ))} = Sᶜ := by
        ext z; simp [S]
      rw [ae_iff, hpre]
      have h1 : radVec σ ∉ Sᶜ := by simp [S]
      have h2 : radVec (-σ) ∉ Sᶜ := by simp [S]
      simp [radStepMeasure, Measure.dirac_apply' _ hS_meas.compl, h1, h2]
    filter_upwards [hae] with z hz
    rcases hz with rfl | rfl
    · simp [abs_of_nonneg hσ]
    · simp [abs_of_nonneg hσ]
  change cov[fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0,
    fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0; radStepMeasure σ] =
    ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
  rw [covariance_eq_sub hmem hmem]
  have hmul : ∫ z : EuclideanSpace ℝ (Fin 1), z 0 * z 0 ∂(radStepMeasure σ) = σ ^ 2 := by
    rw [integral_radStepMeasure]
    simp
    ring
  have hmean : ∫ z : EuclideanSpace ℝ (Fin 1), z 0 ∂(radStepMeasure σ) = 0 := by
    rw [integral_radStepMeasure]
    simp
  simp only [Pi.mul_apply]
  rw [hmul, hmean]
  simp

private lemma integral_norm_pow_four_radMeasure_eval (σ : ℝ) (k : ℕ) :
    ∫ ω : ℕ → EuclideanSpace ℝ (Fin 1), ‖ω k‖ ^ 4 ∂(radMeasure σ) = σ ^ 4 := by
  have hmap : ∫ ω : ℕ → EuclideanSpace ℝ (Fin 1), ‖ω k‖ ^ 4 ∂(radMeasure σ) =
      ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 4 ∂((radMeasure σ).map (fun ω ↦ ω k)) :=
    (integral_map (μ := radMeasure σ) (φ := fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ ω k)
      (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 4)
      (measurable_pi_apply k).aemeasurable
      (continuous_norm.pow 4).aestronglyMeasurable).symm
  rw [hmap, radMeasure_map_eval σ k, integral_radStepMeasure]
  simp only [norm_radVec, abs_neg, smul_eq_mul]
  rw [show |σ| ^ 4 = (|σ| ^ 2) ^ 2 by ring, sq_abs]
  ring

private lemma indepFun_prefix_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hw_meas : ∀ s, Measurable (w s)) (hw_indep : iIndepFun w μ)
    (f : (ℕ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
    (hf_meas : Measurable f) (k : ℕ)
    (hf_congr : ∀ w₁ w₂, (∀ s < k, w₁ s = w₂ s) → f w₁ = f w₂) :
    IndepFun (fun ω ↦ f (fun s ↦ w s ω) 0) (fun ω ↦ w k ω 0) μ := by
  let φ : (Finset.range k → EuclideanSpace ℝ (Fin 1)) → (ℕ → EuclideanSpace ℝ (Fin 1)) :=
    fun g s ↦ if h : s < k then g ⟨s, Finset.mem_range.mpr h⟩ else 0
  have hφ_meas : Measurable φ := by
    refine measurable_pi_iff.mpr fun s ↦ ?_
    dsimp [φ]
    split_ifs with h
    · exact measurable_pi_apply (⟨s, Finset.mem_range.mpr h⟩ : Finset.range k)
    · exact measurable_const
  have h0_meas : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hind := hw_indep.indepFun_finset (Finset.range k) {k} (by simp) hw_meas
  have hind_comp := hind.comp (h0_meas.comp (hf_meas.comp hφ_meas))
    (h0_meas.comp (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ))))
  have hleft : ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘ f ∘ φ) ∘
      (fun ω (i : Finset.range k) ↦ w i ω) = fun ω ↦ f (fun s ↦ w s ω) 0 := by
    ext ω
    dsimp [Function.comp_def]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (hf_congr (φ fun i : Finset.range k ↦ w i ω) (fun s ↦ w s ω) fun s hs ↦ by
        dsimp [φ]
        split_ifs
        rfl)
  rwa [hleft] at hind_comp

end RademacherHelpers

section SharedRad1DSystem

private abbrev rad1dΩ : Type := ℕ → EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev rad1dμ : Measure rad1dΩ := radMeasure 2
private abbrev rad1dw : ℕ → rad1dΩ → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ ω k
private abbrev rad1dA : Matrix (Fin 1) (Fin 1) ℝ := 0
private abbrev rad1dB : Matrix (Fin 1) (Fin 1) ℝ := 1
private noncomputable abbrev rad1dK₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
private abbrev rad1dK₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
private noncomputable abbrev rad1dQ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
private abbrev rad1dR : Matrix (Fin 1) (Fin 1) ℝ := 1
private abbrev rad1dW : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
private abbrev rad1dP₀ : Matrix (Fin 1) (Fin 1) ℝ := 1

private lemma rad1d_system_hyps (c : ℝ) (hc : 0 < c) :
    let P : Matrix (Fin 1) (Fin 1) ℝ := c • 1
    rad1dQ.PosDef ∧ rad1dR.PosDef ∧ rad1dW.PosDef ∧ rad1dP₀.PosDef ∧ P.PosDef ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    1 ≤ (2 : ℕ) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
    ‖rad1dK₁ - rad1dK₀‖ ≤ (1 / 2 : ℝ) ∧
    (rad1dA + rad1dB * rad1dK₀).IsSchurStable ∧ (rad1dA + rad1dB * rad1dK₁).IsSchurStable ∧
    (rad1dA + rad1dB * rad1dK₀)ᵀ * rad1dP₀ * (rad1dA + rad1dB * rad1dK₀) - rad1dP₀ +
      rad1dQ + rad1dK₀ᵀ * rad1dR * rad1dK₀ = 0 ∧
    ((1 / 2 : ℝ) • rad1dP₀ -
      (rad1dA + rad1dB * rad1dK₀)ᵀ * rad1dP₀ * (rad1dA + rad1dB * rad1dK₀)).PosDef ∧
    ((1 / 2 : ℝ) • P - (rad1dA + rad1dB * rad1dK₁)ᵀ * P * (rad1dA + rad1dB * rad1dK₁)).PosDef ∧
    ((1 / 2 : ℝ) • P -
      ((rad1dA + rad1dB * rad1dK₀) ^ 2)ᵀ * P * (rad1dA + rad1dB * rad1dK₀) ^ 2).PosDef ∧
    (∀ k, Measurable (rad1dw k)) ∧ iIndepFun rad1dw rad1dμ ∧ (∀ k, MemLp (rad1dw k) 4 rad1dμ) ∧
    (∀ k, ∫ ω, rad1dw k ω ∂rad1dμ = 0) ∧
    (∀ k, TauCeti.covMatrix (rad1dμ.map (rad1dw k)) = rad1dW) ∧
    (∀ k, ∫ ω, ‖rad1dw k ω‖ ^ 4 ∂rad1dμ = (16 : ℝ)) := by
  intro P
  have hK₀_eq : rad1dA + rad1dB * rad1dK₀ = (1 / 2 : ℝ) • 1 := by simp [rad1dA, rad1dB, rad1dK₀]
  have hK₁_eq : rad1dA + rad1dB * rad1dK₁ = 0 := by simp [rad1dA, rad1dB, rad1dK₁]
  have hK_le : ‖rad1dK₁ - rad1dK₀‖ ≤ (1 / 2 : ℝ) := by
    dsimp [rad1dK₁, rad1dK₀]
    rw [zero_sub, ← neg_smul, l2_opNorm_smul_one]
    norm_num
  have hS₀ : (rad1dA + rad1dB * rad1dK₀).IsSchurStable := by
    rw [hK₀_eq]
    exact Matrix.isSchurStable_smul_one (by norm_num)
  have hS₁ : (rad1dA + rad1dB * rad1dK₁).IsSchurStable := by
    rw [hK₁_eq]
    exact Matrix.isSchurStable_zero
  have hlyap₀ : (rad1dA + rad1dB * rad1dK₀)ᵀ * rad1dP₀ * (rad1dA + rad1dB * rad1dK₀) -
      rad1dP₀ + rad1dQ + rad1dK₀ᵀ * rad1dR * rad1dK₀ = 0 := by
    rw [hK₀_eq]
    ext i j
    fin_cases i
    fin_cases j
    simp [rad1dP₀, rad1dQ, rad1dK₀, rad1dR]
    norm_num
  have hdec₀ : ((1 / 2 : ℝ) • rad1dP₀ -
      (rad1dA + rad1dB * rad1dK₀)ᵀ * rad1dP₀ * (rad1dA + rad1dB * rad1dK₀)).PosDef := by
    have hmat : (1 / 2 : ℝ) • rad1dP₀ -
        (rad1dA + rad1dB * rad1dK₀)ᵀ * rad1dP₀ * (rad1dA + rad1dB * rad1dK₀) = (1 / 4 : ℝ) • 1 := by
      rw [hK₀_eq]
      ext i j
      fin_cases i
      fin_cases j
      simp [rad1dP₀]
      norm_num
    rw [hmat]
    exact posDef_smul_one (by norm_num)
  have hdec₁ : ((1 / 2 : ℝ) • P -
      (rad1dA + rad1dB * rad1dK₁)ᵀ * P * (rad1dA + rad1dB * rad1dK₁)).PosDef := by
    have hmat : (1 / 2 : ℝ) • P -
        (rad1dA + rad1dB * rad1dK₁)ᵀ * P * (rad1dA + rad1dB * rad1dK₁) = (c / 2) • 1 := by
      rw [hK₁_eq]
      ext i j
      fin_cases i
      fin_cases j
      simp [P]
      ring
    rw [hmat]
    exact posDef_smul_one (by positivity)
  have hdec₀t : ((1 / 2 : ℝ) • P -
      ((rad1dA + rad1dB * rad1dK₀) ^ 2)ᵀ * P * (rad1dA + rad1dB * rad1dK₀) ^ 2).PosDef := by
    have hmat : (1 / 2 : ℝ) • P -
        ((rad1dA + rad1dB * rad1dK₀) ^ 2)ᵀ * P * (rad1dA + rad1dB * rad1dK₀) ^ 2 =
        (7 * c / 16) • 1 := by
      rw [hK₀_eq]
      ext i j
      fin_cases i
      fin_cases j
      simp [P, sq]
      ring
    rw [hmat]
    exact posDef_smul_one (by positivity)
  have hw_meas : ∀ k, Measurable (rad1dw k) := fun k ↦ measurable_pi_apply k
  have hw_indep : iIndepFun rad1dw rad1dμ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ radStepMeasure 2)
  have hw_mem4 : ∀ k, MemLp (rad1dw k) 4 rad1dμ := fun k ↦ memLp_radMeasure_eval (by norm_num) 4 k
  have hw_mean : ∀ k, ∫ ω, rad1dw k ω ∂rad1dμ = 0 := fun k ↦ integral_radMeasure_eval 2 k
  have hw_cov : ∀ k, TauCeti.covMatrix (rad1dμ.map (rad1dw k)) = rad1dW := fun k ↦ by
    rw [covMatrix_radMeasure_eval (σ := 2) (by norm_num) k]
    norm_num
  have hw_four : ∀ k, ∫ ω, ‖rad1dw k ω‖ ^ 4 ∂rad1dμ = (16 : ℝ) := fun k ↦ by
    rw [integral_norm_pow_four_radMeasure_eval 2 k]
    norm_num
  exact ⟨posDef_smul_one (by norm_num), Matrix.PosDef.one, posDef_smul_one (by norm_num),
    Matrix.PosDef.one, posDef_smul_one hc, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hK_le, hS₀, hS₁, hlyap₀, hdec₀, hdec₁, hdec₀t,
    hw_meas, hw_indep, hw_mem4, hw_mean, hw_cov, hw_four⟩

private lemma rad1d_muTilde4_lit_eq :
    ‖rad1dP₀‖ ^ 2 * (16 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2) +
      2 * (1 / 2 : ℝ) * (rad1dW * rad1dP₀).trace /
        ((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ))) = 32 := by
  have h1 : ‖rad1dP₀‖ = 1 := by simp [rad1dP₀]
  have htr : (rad1dW * rad1dP₀).trace = 4 := by simp [rad1dW, rad1dP₀]
  rw [h1, htr]
  norm_num

private lemma rad1d_step_one (ω : rad1dΩ) :
    switchedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 ω 1 = ω 0 ∧
    switchedCounter rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 ω 1 = 0 ∧
    renewalIndex rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 ω 1 = 1 ∧
    transformedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 ω 1 = ω 0 := by
  have h0 : ‖Matrix.toEuclideanLin (rad1dK₁ - rad1dK₀) 0‖ < (1 : ℝ) := by simp
  have hu0 : switchedInput rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 ω 0 = 0 := by
    rw [switchedInput_def, switchedState_zero, switchedCounter_zero,
      switchStep_of_zero_lt rad1dK₁ rad1dK₀ 1 2 h0]
    simp [rad1dK₁]
  have hx1 : switchedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 ω 1 = ω 0 := by
    rw [switchedState_succ, switchedState_zero, hu0]
    simp
  have hξ1 : switchedCounter rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 ω 1 = 0 := by
    rw [switchedCounter_succ, switchedState_zero, switchedCounter_zero,
      switchStep_of_zero_lt rad1dK₁ rad1dK₀ 1 2 h0]
  have hi1 : renewalIndex rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 ω 1 = 1 := by
    rw [renewalIndex_succ, renewalIndex_zero, switchedState_zero]
    simp
  have htx1 : transformedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 ω 1 = ω 0 := by
    rw [transformedState_def, hi1, hx1]
  exact ⟨hx1, hξ1, hi1, htx1⟩

end SharedRad1DSystem

section Counterexample1FourthMoment

/-- **Counterexample to literal `lemma:fourth_order_moment_of_response`** (`proof_opt.tex`,
lines 181–187; `extension.tex`, line 20): on a 1D controllable plant with i.i.d. Rademacher noise
$w_k \in \{\pm 2\}$ ($\sigma = 2$, $W = 4 I$, $\mu_4 = 16$) and fallback parameters
$K_0 = \frac{1}{2} I$, $P_0 = I$, $\rho_0 = \frac{1}{2}$, $t = 2$, $M = 1$, all standing,
Lyapunov, and fourth-moment assumptions hold, while at $j = 1$ we have $\tilde{w}_1 =
\frac{1}{2} w_1 + w_2$ almost surely and
$$\mathbb{E}[\|\tilde{w}_1\|_{P_0}^4] = 41 > 32 =
  \frac{\|P_0\|^2 \mu_4}{1 - \rho_0^2} +
    \frac{2 \rho_0 \mathrm{tr}(W P_0)}{(1 - \rho_0^2)(1 - \rho_0)}.$$ -/
theorem counterexample_lemma_fourth_order_moment_of_response :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B K₁ K₀ Q R W P₀ P : Matrix (Fin 1) (Fin 1) ℝ) (ρ₀ ρ M μ₄ K_bound : ℝ) (t : ℕ)
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ P₀.PosDef ∧ P.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ t ∧ 0 < M ∧ 0 < K_bound ∧
      ‖K₁ - K₀‖ ≤ K_bound ∧
      Matrix.IsControllable A B ∧
      (A + B * K₀).IsSchurStable ∧ (A + B * K₁).IsSchurStable ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef ∧
      (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef ∧
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef ∧
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧
      (∀ k, μ.map (w k) = μ.map (w 0)) ∧ (∀ k, MemLp (w k) 4 μ) ∧
      (∀ k, ∫ ω, w k ω ∂μ = 0) ∧ (∀ k, TauCeti.covMatrix (μ.map (w k)) = W) ∧
      (∀ k, ∫ ω, ‖w k ω‖ ^ 4 ∂μ = μ₄) ∧
      let μtilde₄_lit := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
        2 * ρ₀ * (W * P₀).trace / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
      ∃ j : ℕ, ¬ (∫ ω, posDefVecNorm P₀
        (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4 ∂μ ≤ μtilde₄_lit) := by
  obtain ⟨hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM, hKb, hK_le, hS₀, hS₁, hlyap₀,
    hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep, hw_mem4, hw_mean, hw_cov, hw_four⟩ :=
    rad1d_system_hyps 1 (by norm_num)
  refine ⟨rad1dΩ, inferInstance, rad1dμ, inferInstance, rad1dA, rad1dB, rad1dK₁, rad1dK₀,
    rad1dQ, rad1dR, rad1dW, rad1dP₀, (1 : ℝ) • 1, 1 / 2, 1 / 2, 1, 16, 1 / 2, 2, rad1dw,
    hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM, hKb, hK_le, isControllable_one rad1dA,
    hS₀, hS₁, hlyap₀, hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep,
    fun k ↦ by rw [radMeasure_map_eval, radMeasure_map_eval],
    hw_mem4, hw_mean, hw_cov, hw_four, 1, ?_⟩
  have hK₀_eq : rad1dA + rad1dB * rad1dK₀ = (1 / 2 : ℝ) • 1 := by simp [rad1dA, rad1dB, rad1dK₀]
  have hnoise_ae : ∀ᵐ ω ∂rad1dμ, posDefVecNorm rad1dP₀
      (transformedNoise rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1) ^ 4 =
      ((1 / 2 : ℝ) * ω 1 0 + ω 2 0) ^ 4 := by
    filter_upwards [ae_radMeasure_eq_pm 2] with ω hω
    obtain ⟨_, _, hi1, htx1⟩ := rad1d_step_one ω
    have htrig : ¬ (‖Matrix.toEuclideanLin (rad1dK₁ - rad1dK₀)
        (transformedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1)‖ < 1) := by
      rw [show transformedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1 = ω 0
        from htx1]
      have hsub : rad1dK₁ - rad1dK₀ = (-1 / 2 : ℝ) • 1 := by
        ext i j; fin_cases i; fin_cases j; simp [rad1dK₁, rad1dK₀]; norm_num
      rw [hsub, toEuclideanLin_smul_one_fin1, norm_smul, Real.norm_eq_abs]
      have hw0_norm : ‖ω 0‖ = 2 := by
        rcases hω 0 with h | h <;> rw [h, norm_radVec] <;> norm_num
      rw [hw0_norm]
      norm_num
    have htn : transformedNoise rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1 =
        (1 / 2 : ℝ) • ω 1 + ω 2 := by
      rw [transformedNoise_def,
        show renewalIndex rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1 = 1 from hi1]
      simp only [htrig, ↓reduceIte]
      rw [blockNoise_succ, blockNoise_succ, blockNoise_zero, map_zero, hK₀_eq, zero_add,
        toEuclideanLin_smul_one_fin1]
    rw [htn, posDefVecNorm_def, show rad1dP₀ =
      1 from rfl, CFC.sqrt_one, Matrix.toEuclideanCLM_apply,
      toEuclideanLin_one_apply, norm_fin1_eq_abs]
    have habs4 : ∀ y : ℝ, |y| ^ 4 = y ^ 4 := fun y ↦ by
      calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
        _ = (y ^ 2) ^ 2 := by rw [sq_abs]
        _ = y ^ 4 := by ring
    rw [habs4]
    simp
  have hX_bdd : ∀ k, ∀ᵐ ω ∂rad1dμ, |ω k 0| ≤ 2 := fun k ↦ by
    filter_upwards [ae_radMeasure_eq_pm 2] with ω hω
    rcases hω k with h | h <;> rw [h, radVec_apply] <;> norm_num
  have hX_meas : ∀ k, Measurable (fun ω : rad1dΩ ↦ ω k 0) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (hw_meas k)
  have hpow_int : ∀ (k p : ℕ), Integrable (fun ω : rad1dΩ ↦ ω k 0 ^ p) rad1dμ := fun k p ↦ by
    refine Integrable.of_bound ((hX_meas k).pow_const p).aestronglyMeasurable ((2 : ℝ) ^ p) ?_
    filter_upwards [hX_bdd k] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω p
  have hprod_int : ∀ p q : ℕ, Integrable (fun ω : rad1dΩ ↦ ω 1 0 ^ p * ω 2 0 ^ q) rad1dμ :=
    fun p q ↦ by
      refine Integrable.of_bound
        (((hX_meas 1).pow_const p).mul ((hX_meas 2).pow_const q)).aestronglyMeasurable
        ((2 : ℝ) ^ p * (2 : ℝ) ^ q) ?_
      filter_upwards [hX_bdd 1, hX_bdd 2] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 p)
        (pow_le_pow_left₀ (abs_nonneg _) h2 q) (by positivity) (by positivity)
  have h12 : IndepFun (rad1dw 1) (rad1dw 2) rad1dμ := hw_indep.indepFun (by decide)
  have hprod_eq : ∀ p q : ℕ,
      ∫ ω : rad1dΩ, ω 1 0 ^ p * ω 2 0 ^ q ∂rad1dμ =
        (∫ ω : rad1dΩ, ω 1 0 ^ p ∂rad1dμ) * (∫ ω : rad1dΩ, ω 2 0 ^ q ∂rad1dμ) := fun p q ↦ by
    have hind_pq : IndepFun (fun ω : rad1dΩ ↦ ω 1 0 ^ p) (fun ω : rad1dΩ ↦ ω 2 0 ^ q) rad1dμ :=
      h12.comp ((continuous_pow p).measurable.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable)
        ((continuous_pow q).measurable.comp
          (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable)
    exact hind_pq.integral_mul_eq_mul_integral ((hX_meas 1).pow_const p).aestronglyMeasurable
      ((hX_meas 2).pow_const q).aestronglyMeasurable
  have hmom_eval : ∀ (k p : ℕ), ∫ ω : rad1dΩ, ω k 0 ^ p ∂rad1dμ =
      (1 / 2 : ℝ) * (2 : ℝ) ^ p + (1 / 2 : ℝ) * (-2 : ℝ) ^ p := fun k p ↦ by
    have hmap : ∫ ω : rad1dΩ, ω k 0 ^ p ∂rad1dμ =
        ∫ x : EuclideanSpace ℝ (Fin 1), x 0 ^ p ∂(rad1dμ.map (rad1dw k)) :=
      (integral_map (μ := rad1dμ) (φ := rad1dw k)
        (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 ^ p)
        (hw_meas k).aemeasurable
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.pow_const
          p).aestronglyMeasurable).symm
    rw [hmap, radMeasure_map_eval 2 k, integral_radStepMeasure]
    simp [smul_eq_mul]
  have hint_exp : ∫ ω : rad1dΩ, ((1 / 2 : ℝ) * ω 1 0 + ω 2 0) ^ 4 ∂rad1dμ = 41 := by
    have hexp : ∀ ω : rad1dΩ, ((1 / 2 : ℝ) * ω 1 0 + ω 2 0) ^ 4 =
        (1 / 16 : ℝ) * ω 1 0 ^ 4 +
        (1 / 2 : ℝ) * (ω 1 0 ^ 3 * ω 2 0 ^ 1) +
        (3 / 2 : ℝ) * (ω 1 0 ^ 2 * ω 2 0 ^ 2) +
        (2 : ℝ) * (ω 1 0 ^ 1 * ω 2 0 ^ 3) +
        ω 2 0 ^ 4 := fun ω ↦ by ring
    have hi1 : Integrable (fun ω : rad1dΩ ↦ (1 / 16 : ℝ) * ω 1 0 ^ 4) rad1dμ :=
      (hpow_int 1 4).const_mul _
    have hi2 : Integrable (fun ω : rad1dΩ ↦ (1 / 2 : ℝ) * (ω 1 0 ^ 3 * ω 2 0 ^ 1)) rad1dμ :=
      (hprod_int 3 1).const_mul _
    have hi3 : Integrable (fun ω : rad1dΩ ↦ (3 / 2 : ℝ) * (ω 1 0 ^ 2 * ω 2 0 ^ 2)) rad1dμ :=
      (hprod_int 2 2).const_mul _
    have hi4 : Integrable (fun ω : rad1dΩ ↦ (2 : ℝ) * (ω 1 0 ^ 1 * ω 2 0 ^ 3)) rad1dμ :=
      (hprod_int 1 3).const_mul _
    have hi5 : Integrable (fun ω : rad1dΩ ↦ ω 2 0 ^ 4) rad1dμ := hpow_int 2 4
    have hi12 : Integrable (fun ω : rad1dΩ ↦
        (1 / 16 : ℝ) * ω 1 0 ^ 4 + (1 / 2 : ℝ) * (ω 1 0 ^ 3 * ω 2 0 ^ 1)) rad1dμ := hi1.add hi2
    have hi123 : Integrable (fun ω : rad1dΩ ↦
        (1 / 16 : ℝ) * ω 1 0 ^ 4 + (1 / 2 : ℝ) * (ω 1 0 ^ 3 * ω 2 0 ^ 1) +
        (3 / 2 : ℝ) * (ω 1 0 ^ 2 * ω 2 0 ^ 2)) rad1dμ := hi12.add hi3
    have hi1234 : Integrable (fun ω : rad1dΩ ↦
        (1 / 16 : ℝ) * ω 1 0 ^ 4 + (1 / 2 : ℝ) * (ω 1 0 ^ 3 * ω 2 0 ^ 1) +
        (3 / 2 : ℝ) * (ω 1 0 ^ 2 * ω 2 0 ^ 2) +
        (2 : ℝ) * (ω 1 0 ^ 1 * ω 2 0 ^ 3)) rad1dμ := hi123.add hi4
    rw [integral_congr_ae (Eventually.of_forall hexp),
      integral_add hi1234 hi5, integral_add hi123 hi4, integral_add hi12 hi3,
      integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hprod_eq 3 1, hprod_eq 2 2, hprod_eq 1 3,
      hmom_eval 1 4, hmom_eval 1 3, hmom_eval 2 1, hmom_eval 1 2, hmom_eval 2 2,
      hmom_eval 1 1, hmom_eval 2 3, hmom_eval 2 4]
    norm_num
  rw [integral_congr_ae hnoise_ae, hint_exp, rad1d_muTilde4_lit_eq]
  norm_num

end Counterexample1FourthMoment

section Counterexample2EscapeProb

/-- **Counterexample to literal `lemma:escape_prob_heavytail`** (`proof_opt.tex`, lines 227–234;
`extension.tex`, line 37): scaling $P = 10^{-3} I$ on the 1D Rademacher plant makes
$\mathcal{P}_{\mathrm{lit}}(1) < 1$ while $\|\tilde{x}_1\| = \|w_0\| = 2 \ge 1$ almost surely,
so $\mathbb{P}(\|\tilde{x}_1\| \ge 1) = 1 > \mathcal{P}_{\mathrm{lit}}(1)$. -/
theorem counterexample_lemma_escape_prob_heavytail :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B K₁ K₀ Q R W P₀ P : Matrix (Fin 1) (Fin 1) ℝ) (ρ₀ ρ M μ₄ K_bound a : ℝ) (t j : ℕ)
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ P₀.PosDef ∧ P.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ t ∧ 0 < M ∧ 0 < K_bound ∧ 0 < a ∧
      ‖K₁ - K₀‖ ≤ K_bound ∧
      Matrix.IsControllable A B ∧
      (A + B * K₀).IsSchurStable ∧ (A + B * K₁).IsSchurStable ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef ∧
      (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef ∧
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef ∧
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧
      (∀ k, μ.map (w k) = μ.map (w 0)) ∧ (∀ k, MemLp (w k) 4 μ) ∧
      (∀ k, ∫ ω, w k ω ∂μ = 0) ∧ (∀ k, TauCeti.covMatrix (μ.map (w k)) = W) ∧
      (∀ k, ∫ ω, ‖w k ω‖ ^ 4 ∂μ = μ₄) ∧
      let μtilde₄_lit := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
        2 * ρ₀ * (W * P₀).trace / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
      let P_lit := posDefMatNorm P₀ P ^ 2 * μtilde₄_lit /
        ((1 - ρ ^ (1 / 4 : ℝ)) ^ 4 * (1 - ρ) * a ^ 4)
      P_lit < μ.real {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖} := by
  obtain ⟨hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM, hKb, hK_le, hS₀, hS₁, hlyap₀,
    hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep, hw_mem4, hw_mean, hw_cov, hw_four⟩ :=
    rad1d_system_hyps (1 / 1000) (by norm_num)
  refine ⟨rad1dΩ, inferInstance, rad1dμ, inferInstance, rad1dA, rad1dB, rad1dK₁, rad1dK₀,
    rad1dQ, rad1dR, rad1dW, rad1dP₀, (1 / 1000 : ℝ) • 1, 1 / 2, 1 / 2, 1, 16, 1 / 2, 1, 2, 1,
    rad1dw, hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM, hKb, by norm_num, hK_le,
    isControllable_one rad1dA, hS₀, hS₁, hlyap₀, hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep,
    fun k ↦ by rw [radMeasure_map_eval, radMeasure_map_eval],
    hw_mem4, hw_mean, hw_cov, hw_four, ?_⟩
  have hprob : rad1dμ.real
      {ω | (1 : ℝ) ≤ ‖transformedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1‖} =
      1 := by
    refine measureReal_eq_one_of_ae ?_
    filter_upwards [ae_radMeasure_eq_pm 2] with ω hω
    rw [show transformedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1 = ω 0
      from (rad1d_step_one ω).2.2.2]
    rcases hω 0 with h | h <;> rw [h, norm_radVec] <;> norm_num
  have hnormP : posDefMatNorm rad1dP₀ ((1 / 1000 : ℝ) • 1) = 1 / 1000 := by
    rw [show rad1dP₀ = 1 from rfl, posDefMatNorm_one_left, l2_opNorm_smul_one]
    norm_num
  have hden : (1 / 8192 : ℝ) <
      (1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (1 - 1 / 2) * (1 : ℝ) ^ 4 := by
    have h4 := one_sub_half_rpow_quarter_pow_four_gt
    linarith
  dsimp only
  rw [hprob, hnormP, rad1d_muTilde4_lit_eq]
  have hnum_lt : (1 / 1000 : ℝ) ^ 2 * 32 /
      ((1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (1 - 1 / 2) * (1 : ℝ) ^ 4) <
      (1 / 1000 : ℝ) ^ 2 * 32 / (1 / 8192 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
  linarith

end Counterexample2EscapeProb

section Counterexample3MomentProb

/-- **Counterexample to literal `thm:moment_prob_heavytail` part (2)** (`extension.tex`,
lines 33–38): on the same 1D Rademacher plant with $P = 10^{-3} I$, $M = 1$, $\mathcal{K} = 1/2$,
at $k = 1$ we have $u_1 = K_0 x_1 \neq K_1 x_1$ almost surely, so
$\mathbb{P}(u_1 \neq K_1 x_1) = 1 > t \, \mathcal{P}_{\mathrm{lit}}(M / \mathcal{K})$. -/
theorem counterexample_thm_moment_prob_heavytail_part2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B K₁ K₀ Q R W P₀ P : Matrix (Fin 1) (Fin 1) ℝ) (ρ₀ ρ M μ₄ K_bound : ℝ) (t k : ℕ)
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ P₀.PosDef ∧ P.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ t ∧ 0 < M ∧ 0 < K_bound ∧
      ‖K₁ - K₀‖ ≤ K_bound ∧
      Matrix.IsControllable A B ∧
      (A + B * K₀).IsSchurStable ∧ (A + B * K₁).IsSchurStable ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef ∧
      (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef ∧
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef ∧
      (∀ s, Measurable (w s)) ∧ iIndepFun w μ ∧
      (∀ s, μ.map (w s) = μ.map (w 0)) ∧ (∀ s, MemLp (w s) 4 μ) ∧
      (∀ s, ∫ ω, w s ω ∂μ = 0) ∧ (∀ s, TauCeti.covMatrix (μ.map (w s)) = W) ∧
      (∀ s, ∫ ω, ‖w s ω‖ ^ 4 ∂μ = μ₄) ∧
      let μtilde₄_lit := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
        2 * ρ₀ * (W * P₀).trace / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
      let P_lit := posDefMatNorm P₀ P ^ 2 * μtilde₄_lit /
        ((1 - ρ ^ (1 / 4 : ℝ)) ^ 4 * (1 - ρ) * (M / K_bound) ^ 4)
      (t : ℝ) * P_lit < μ.real {ω |
        switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
          Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} := by
  obtain ⟨hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM, hKb, hK_le, hS₀, hS₁, hlyap₀,
    hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep, hw_mem4, hw_mean, hw_cov, hw_four⟩ :=
    rad1d_system_hyps (1 / 1000) (by norm_num)
  refine ⟨rad1dΩ, inferInstance, rad1dμ, inferInstance, rad1dA, rad1dB, rad1dK₁, rad1dK₀,
    rad1dQ, rad1dR, rad1dW, rad1dP₀, (1 / 1000 : ℝ) • 1, 1 / 2, 1 / 2, 1, 16, 1 / 2, 2, 1,
    rad1dw, hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM, hKb, hK_le,
    isControllable_one rad1dA, hS₀, hS₁, hlyap₀, hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep,
    fun s ↦ by rw [radMeasure_map_eval, radMeasure_map_eval],
    hw_mem4, hw_mean, hw_cov, hw_four, ?_⟩
  have hprob : rad1dμ.real {ω |
      switchedInput rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1 ≠
        Matrix.toEuclideanLin rad1dK₁
          (switchedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1)} = 1 := by
    refine measureReal_eq_one_of_ae ?_
    filter_upwards [ae_radMeasure_eq_pm 2] with ω hω
    obtain ⟨hx1, hξ1, _, _⟩ := rad1d_step_one ω
    have hw0_norm : ‖ω 0‖ = 2 := by
      rcases hω 0 with h | h <;> rw [h, norm_radVec] <;> norm_num
    have htrig : (1 : ℝ) ≤ ‖Matrix.toEuclideanLin (rad1dK₁ - rad1dK₀) (ω 0)‖ := by
      have hsub : rad1dK₁ - rad1dK₀ = (-1 / 2 : ℝ) • 1 := by
        ext i j; fin_cases i; fin_cases j; simp [rad1dK₁, rad1dK₀]; norm_num
      rw [hsub, toEuclideanLin_smul_one_fin1, norm_smul, Real.norm_eq_abs, hw0_norm]
      norm_num
    have hu1 : switchedInput rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1 =
        (1 / 2 : ℝ) • ω 0 := by
      rw [switchedInput_def,
        show switchedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1 = ω 0 from hx1,
        show switchedCounter rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) 1 = 0 from hξ1,
        switchStep_of_zero_ge rad1dK₁ rad1dK₀ 1 2 htrig]
      exact toEuclideanLin_smul_one_fin1 (1 / 2) (ω 0)
    rw [hu1, show rad1dK₁ = 0 from rfl, map_zero, LinearMap.zero_apply]
    intro heq
    have hnorm := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs, hw0_norm, norm_zero] at hnorm
    norm_num at hnorm
  have hnormP : posDefMatNorm rad1dP₀ ((1 / 1000 : ℝ) • 1) = 1 / 1000 := by
    rw [show rad1dP₀ = 1 from rfl, posDefMatNorm_one_left, l2_opNorm_smul_one]
    norm_num
  have hden : (1 / 512 : ℝ) <
      (1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (1 - 1 / 2) * (1 / (1 / 2 : ℝ)) ^ 4 := by
    have h4 := one_sub_half_rpow_quarter_pow_four_gt
    linarith
  dsimp only
  rw [hprob, hnormP, rad1d_muTilde4_lit_eq]
  have hnum_lt : (1 / 1000 : ℝ) ^ 2 * 32 /
      ((1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (1 - 1 / 2) * (1 / (1 / 2 : ℝ)) ^ 4) <
      (1 / 1000 : ℝ) ^ 2 * 32 / (1 / 512 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
  norm_num at hnum_lt ⊢
  linarith

end Counterexample3MomentProb

section Counterexample4Gap

private lemma rad1d_nominal_cost_le :
    let Ω := ℕ → EuclideanSpace ℝ (Fin 1)
    let μ : Measure Ω := radMeasure 2
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    lqCost μ Q R
      (fun k (ω : Ω) ↦ linearFeedbackState A B K₁ ω k)
      (fun k (ω : Ω) ↦ Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ ω k)) ≤ 2 := by
  intro Ω μ A B K₁ Q R
  have hstage_eq : ∀ k, ∀ᵐ ω ∂μ,
      stageCost Q R (linearFeedbackState A B K₁ ω k)
        (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ ω k)) =
        if k = 0 then (0 : ℝ) else 2 := fun k ↦ by
    filter_upwards [ae_radMeasure_eq_pm 2] with ω hω
    cases k with
    | zero =>
      simp [stageCost_def]
    | succ k =>
      have hx : linearFeedbackState A B K₁ ω (k + 1) = ω k := by
        rw [linearFeedbackState_succ]
        simp [A, B, K₁]
      rw [hx, stageCost_def, show K₁ = 0 from rfl, map_zero, LinearMap.zero_apply,
        posDefVecNorm_zero, posDefVecNorm_sq_smul_one_fin1 (by norm_num)]
      rcases hω k with h | h <;> rw [h, radVec_apply] <;> norm_num
  have hint : ∀ k, Integrable (fun ω : Ω ↦
      stageCost Q R (linearFeedbackState A B K₁ ω k)
        (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ ω k))) μ := fun k ↦
    (integrable_const _).congr ((hstage_eq k).mono fun _ h ↦ h.symm)
  have hle : ∀ k, ∫ ω : Ω, stageCost Q R (linearFeedbackState A B K₁ ω k)
      (Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ ω k)) ∂μ ≤ 2 := fun k ↦ by
    rw [integral_congr_ae (hstage_eq k), integral_const, probReal_univ, smul_eq_mul, one_mul]
    split_ifs <;> norm_num
  exact lqCost_le_of_forall_integral_le μ Q R _ _ (by norm_num) hint hle

private lemma rad1d_switched_cost_ge :
    let Ω := ℕ → EuclideanSpace ℝ (Fin 1)
    let μ : Measure Ω := radMeasure 2
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let K₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    (5 / 2 : ℝ) ≤ lqCost μ Q R
      (fun k (ω : Ω) ↦ switchedState A B K₁ K₀ 1 2 ω k)
      (fun k (ω : Ω) ↦ switchedInput A B K₁ K₀ 1 2 ω k) := by
  intro Ω μ A B K₁ K₀ Q R
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ switchedState A B K₁ K₀ 1 2 ω k
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ switchedInput A B K₁ K₀ 1 2 ω k
  have hw_meas : ∀ k, Measurable (fun ω : Ω ↦ ω k) := fun k ↦ measurable_pi_apply k
  have hw_indep : iIndepFun (fun k (ω : Ω) ↦ ω k) μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ radStepMeasure 2)
  have h0_meas : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hu_le_half : ∀ k ω, ‖u k ω‖ ≤ (1 / 2 : ℝ) * ‖x k ω‖ := by
    intro k ω
    dsimp [u, x]
    rw [switchedInput_def, switchStep_def]
    split_ifs
    · rw [toEuclideanLin_smul_one_fin1, norm_smul, Real.norm_eq_abs]; norm_num
    · rw [toEuclideanLin_smul_one_fin1, norm_smul, Real.norm_eq_abs]; norm_num
    · simp [K₁]
  have hx_bdd : ∀ᵐ ω ∂μ, ∀ k, ‖x k ω‖ ≤ 6 := by
    filter_upwards [ae_radMeasure_eq_pm 2] with ω hω k
    induction k with
    | zero => simp [x]
    | succ k ih =>
      have hsucc : x (k + 1) ω = (1 / 2 : ℝ) • x k ω +
          (u k ω - Matrix.toEuclideanLin K₀ (x k ω)) + ω k := by
        change switchedState A B K₁ K₀ 1 2 ω (k + 1) = _
        rw [switchedState_succ_eq_K₀_add, show A + B * K₀ = (1 / 2 : ℝ) • 1 by simp [A, B, K₀],
          toEuclideanLin_smul_one_fin1, show B = 1 from rfl, toEuclideanLin_one_apply]
      have hdiff : ‖u k ω - Matrix.toEuclideanLin K₀ (x k ω)‖ ≤ 1 := by
        dsimp [u, x]
        rw [switchedInput_def]
        exact switchStep_diff_norm_le K₁ K₀ (by norm_num) 2 _ _
      have hw_norm : ‖ω k‖ = 2 := by
        rcases hω k with h | h <;> rw [h, norm_radVec] <;> norm_num
      rw [hsucc]
      calc ‖(1 / 2 : ℝ) • x k ω + (u k ω - Matrix.toEuclideanLin K₀ (x k ω)) + ω k‖
          ≤ ‖(1 / 2 : ℝ) • x k ω + (u k ω - Matrix.toEuclideanLin K₀ (x k ω))‖ + ‖ω k‖ :=
            norm_add_le _ _
        _ ≤ ‖(1 / 2 : ℝ) • x k ω‖ + ‖u k ω - Matrix.toEuclideanLin K₀ (x k ω)‖ + ‖ω k‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖x k ω‖ + 1 + 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hw_norm]
            linarith
        _ ≤ 6 := by linarith
  have hx0_meas : ∀ k, Measurable (fun ω : Ω ↦ x k ω 0) := fun k ↦
    h0_meas.comp (measurable_switchedState A B K₁ K₀ 1 2 k)
  have hu0_meas : ∀ k, Measurable (fun ω : Ω ↦ u k ω 0) := fun k ↦
    h0_meas.comp (measurable_switchedInput A B K₁ K₀ 1 2 k)
  have hw0_meas : ∀ k, Measurable (fun ω : Ω ↦ ω k 0) := fun k ↦ h0_meas.comp (hw_meas k)
  have hu_sq_int : ∀ k, Integrable (fun ω : Ω ↦ (u k ω 0) ^ 2) μ := fun k ↦ by
    refine Integrable.of_bound ((hu0_meas k).pow_const 2).aestronglyMeasurable 9 ?_
    filter_upwards [hx_bdd] with ω hω
    have hle : |u k ω 0| ≤ 3 := by
      calc |u k ω 0| = ‖u k ω‖ := (norm_fin1_eq_abs _).symm
        _ ≤ (1 / 2 : ℝ) * ‖x k ω‖ := hu_le_half k ω
        _ ≤ 3 := by linarith [hω k]
    rw [Real.norm_eq_abs, abs_pow]
    nlinarith only [hle, abs_nonneg (u k ω 0)]
  have hx_sq_int : ∀ k, Integrable (fun ω : Ω ↦ (x k ω 0) ^ 2) μ := fun k ↦ by
    refine Integrable.of_bound ((hx0_meas k).pow_const 2).aestronglyMeasurable 36 ?_
    filter_upwards [hx_bdd] with ω hω
    have hle : |x k ω 0| ≤ 6 := by simpa [norm_fin1_eq_abs] using hω k
    rw [Real.norm_eq_abs, abs_pow]
    nlinarith only [hle, abs_nonneg (x k ω 0)]
  have hstage_eq : ∀ k ω, stageCost Q R (x k ω) (u k ω) =
      (1 / 2 : ℝ) * (x k ω 0) ^ 2 + (u k ω 0) ^ 2 := fun k ω ↦ by
    rw [stageCost_def, posDefVecNorm_sq_smul_one_fin1 (by norm_num), posDefVecNorm_sq_one_fin1]
  have hstage_int : ∀ k, Integrable (fun ω : Ω ↦ stageCost Q R (x k ω) (u k ω)) μ := fun k ↦ by
    have heq : (fun ω : Ω ↦ stageCost Q R (x k ω) (u k ω)) =
        fun ω ↦ (1 / 2 : ℝ) * (x k ω 0) ^ 2 + (u k ω 0) ^ 2 := funext (hstage_eq k)
    rw [heq]
    exact ((hx_sq_int k).const_mul _).add (hu_sq_int k)
  have hstage_ub : ∀ k, ∫ ω : Ω, stageCost Q R (x k ω) (u k ω) ∂μ ≤ 27 := fun k ↦ by
    calc ∫ ω : Ω, stageCost Q R (x k ω) (u k ω) ∂μ
        ≤ ∫ _ : Ω, (27 : ℝ) ∂μ := by
          refine integral_mono_ae (hstage_int k) (integrable_const 27) ?_
          filter_upwards [hx_bdd] with ω hω
          rw [hstage_eq]
          have hxle : |x k ω 0| ≤ 6 := by simpa [norm_fin1_eq_abs] using hω k
          have hule : |u k ω 0| ≤ 3 := by
            calc |u k ω 0| = ‖u k ω‖ := (norm_fin1_eq_abs _).symm
              _ ≤ (1 / 2 : ℝ) * ‖x k ω‖ := hu_le_half k ω
              _ ≤ 3 := by linarith only [hω k]
          nlinarith only [hxle, hule, sq_abs (x k ω 0), sq_abs (u k ω 0),
            abs_nonneg (x k ω 0), abs_nonneg (u k ω 0)]
      _ = 27 := by simp
  have hind_u : ∀ k, IndepFun (fun ω : Ω ↦ u k ω 0) (fun ω : Ω ↦ ω k 0) μ := fun k ↦
    indepFun_prefix_coord hw_meas hw_indep
      (fun w ↦ switchedInput A B K₁ K₀ 1 2 w k) (measurable_switchedInput A B K₁ K₀ 1 2 k) k
      fun w₁ w₂ hw ↦ by
        have htr := switchedTrajectory_congr_of_lt A B K₁ K₀ 1 2 hw
        rw [switchedInput_def, switchedInput_def]
        change (switchStep K₁ K₀ 1 2 (switchedTrajectory A B K₁ K₀ 1 2 w₁ k).1
          (switchedTrajectory A B K₁ K₀ 1 2 w₁ k).2).1 =
          (switchStep K₁ K₀ 1 2 (switchedTrajectory A B K₁ K₀ 1 2 w₂ k).1
            (switchedTrajectory A B K₁ K₀ 1 2 w₂ k).2).1
        rw [htr]
  have hrad_val : ∀ k (v : ℝ), v = 2 ∨ v = -2 →
      μ {ω : Ω | ω k 0 = v} = (2⁻¹ : ℝ≥0∞) := by
    intro k v hv
    let Sv : Set (EuclideanSpace ℝ (Fin 1)) :=
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ⁻¹' {v}
    have hSv_meas : MeasurableSet Sv := (measurableSet_singleton v).preimage h0_meas
    have hpre : {ω : Ω | ω k 0 = v} = (fun ω : Ω ↦ ω k) ⁻¹' Sv := rfl
    rw [hpre, ← Measure.map_apply (hw_meas k) hSv_meas, radMeasure_map_eval 2 k]
    rcases hv with rfl | rfl
    · have h1 : radVec 2 ∈ Sv := by simp [Sv]
      have h2 : radVec (-2) ∉ Sv := by simp [Sv]; norm_num
      simp [radStepMeasure, Measure.dirac_apply' _ hSv_meas, h1, h2]
    · have h1 : radVec 2 ∉ Sv := by simp [Sv]; norm_num
      have h2 : radVec (-2) ∈ Sv := by simp [Sv]
      simp [radStepMeasure, Measure.dirac_apply' _ hSv_meas, h1, h2]
  have hstep_ge : ∀ k, (5 / 2 : ℝ) ≤ ∫ ω : Ω, stageCost Q R (x (k + 1) ω) (u (k + 1) ω) ∂μ := by
    intro k
    have hx_step : ∀ ω, x (k + 1) ω 0 = u k ω 0 + ω k 0 := fun ω ↦ by
      dsimp [x, u]
      simp [A, B]
    have hw_sq_int : Integrable (fun ω : Ω ↦ (ω k 0) ^ 2) μ := by
      refine Integrable.of_bound ((hw0_meas k).pow_const 2).aestronglyMeasurable 4 ?_
      filter_upwards [ae_radMeasure_eq_pm 2] with ω hω
      rcases hω k with h | h <;> rw [h, radVec_apply] <;> norm_num
    have hcross_int : Integrable (fun ω : Ω ↦ 2 * (u k ω 0 * ω k 0)) μ := by
      refine Integrable.of_bound
        ((((hu0_meas k).mul (hw0_meas k)).const_mul 2)).aestronglyMeasurable 12 ?_
      filter_upwards [hx_bdd, ae_radMeasure_eq_pm 2] with ω hω hr
      have hule : |u k ω 0| ≤ 3 := by
        calc |u k ω 0| = ‖u k ω‖ := (norm_fin1_eq_abs _).symm
          _ ≤ (1 / 2 : ℝ) * ‖x k ω‖ := hu_le_half k ω
          _ ≤ 3 := by linarith [hω k]
      have hwle : |ω k 0| = 2 := by
        rcases hr k with h | h <;> rw [h, radVec_apply] <;> norm_num
      rw [Real.norm_eq_abs, abs_mul, abs_mul, hwle]
      norm_num
      linarith
    have hw_mean0 : ∫ ω : Ω, ω k 0 ∂μ = 0 := by
      have hmap : ∫ ω : Ω, ω k 0 ∂μ =
          ∫ z : EuclideanSpace ℝ (Fin 1), z 0 ∂(μ.map (fun ω : Ω ↦ ω k)) :=
        (integral_map (μ := μ) (φ := fun ω : Ω ↦ ω k)
          (f := fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
          (hw_meas k).aemeasurable h0_meas.aestronglyMeasurable).symm
      rw [hmap, radMeasure_map_eval 2 k, integral_radStepMeasure]
      simp
    have hw_sq_val : ∫ ω : Ω, (ω k 0) ^ 2 ∂μ = 4 := by
      have hmap : ∫ ω : Ω, (ω k 0) ^ 2 ∂μ =
          ∫ z : EuclideanSpace ℝ (Fin 1), (z 0) ^ 2 ∂(μ.map (fun ω : Ω ↦ ω k)) :=
        (integral_map (μ := μ) (φ := fun ω : Ω ↦ ω k)
          (f := fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2)
          (hw_meas k).aemeasurable (h0_meas.pow_const 2).aestronglyMeasurable).symm
      rw [hmap, radMeasure_map_eval 2 k, integral_radStepMeasure]
      simp
      norm_num
    have hcross_zero : ∫ ω : Ω, 2 * (u k ω 0 * ω k 0) ∂μ = 0 := by
      have hmul := (hind_u k).integral_mul_eq_mul_integral (hu0_meas k).aestronglyMeasurable
        (hw0_meas k).aestronglyMeasurable
      simp only [Pi.mul_apply] at hmul
      rw [integral_const_mul, hmul, hw_mean0, mul_zero, mul_zero]
    have hx_sq_ge : (4 : ℝ) ≤ ∫ ω : Ω, (x (k + 1) ω 0) ^ 2 ∂μ := by
      have hexp : ∀ ω : Ω, (x (k + 1) ω 0) ^ 2 =
          (u k ω 0) ^ 2 + 2 * (u k ω 0 * ω k 0) + (ω k 0) ^ 2 := fun ω ↦ by
        rw [hx_step ω]; ring
      have h12 : Integrable (fun ω : Ω ↦ (u k ω 0) ^ 2 + 2 * (u k ω 0 * ω k 0)) μ :=
        (hu_sq_int k).add hcross_int
      rw [integral_congr_ae (Eventually.of_forall hexp), integral_add h12 hw_sq_int,
        integral_add (hu_sq_int k) hcross_int, hcross_zero, hw_sq_val, add_zero]
      linarith [integral_nonneg (μ := μ) (f := fun ω : Ω ↦ (u k ω 0) ^ 2) (fun _ ↦ sq_nonneg _)]
    let Apos : Set Ω := (fun ω : Ω ↦ u k ω 0) ⁻¹' Set.Ici (0 : ℝ)
    let Aneg : Set Ω := (fun ω : Ω ↦ u k ω 0) ⁻¹' Set.Iio (0 : ℝ)
    let Bpos : Set Ω := (fun ω : Ω ↦ ω k 0) ⁻¹' {(2 : ℝ)}
    let Bneg : Set Ω := (fun ω : Ω ↦ ω k 0) ⁻¹' {(-2 : ℝ)}
    let E : Set Ω := (Apos ∩ Bpos) ∪ (Aneg ∩ Bneg)
    have hApos_m : MeasurableSet Apos := measurableSet_Ici.preimage (hu0_meas k)
    have hAneg_m : MeasurableSet Aneg := measurableSet_Iio.preimage (hu0_meas k)
    have hBpos_m : MeasurableSet Bpos := (measurableSet_singleton 2).preimage (hw0_meas k)
    have hBneg_m : MeasurableSet Bneg := (measurableSet_singleton (-2)).preimage (hw0_meas k)
    have hE_meas : MeasurableSet E := (hApos_m.inter hBpos_m).union (hAneg_m.inter hBneg_m)
    have hdisj : Disjoint (Apos ∩ Bpos) (Aneg ∩ Bneg) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact (not_lt.mpr h1.1) h2.1
    have hAdisj : Disjoint Apos Aneg := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact (not_lt.mpr h1) h2
    have hAuniv : Apos ∪ Aneg = Set.univ := by
      ext ω
      simp [Apos, Aneg, le_or_gt]
    have hE_prob : μ E = (2⁻¹ : ℝ≥0∞) := by
      rw [measure_union hdisj (hAneg_m.inter hBneg_m),
        (hind_u k).measure_inter_preimage_eq_mul _ _ measurableSet_Ici (measurableSet_singleton 2),
        (hind_u k).measure_inter_preimage_eq_mul _ _ measurableSet_Iio
          (measurableSet_singleton (-2)),
        show μ Bpos = (2⁻¹ : ℝ≥0∞) from hrad_val k 2 (Or.inl rfl),
        show μ Bneg = (2⁻¹ : ℝ≥0∞) from hrad_val k (-2) (Or.inr rfl),
        ← add_mul, ← measure_union hAdisj hAneg_m, hAuniv, measure_univ, one_mul]
    have hE_real : μ.real E = 1 / 2 := by
      rw [measureReal_def, hE_prob]
      simp [one_div]
    have hu_ge_one : ∀ ω ∈ E, (1 : ℝ) ≤ (u (k + 1) ω 0) ^ 2 := by
      intro ω hω
      have hxabs : (2 : ℝ) ≤ |x (k + 1) ω 0| := by
        rw [hx_step ω]
        rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2' : ω k 0 = 2 := h2
          have h1' : 0 ≤ u k ω 0 := h1
          rw [h2', abs_of_nonneg (by linarith)]
          linarith
        · have h2' : ω k 0 = -2 := h2
          have h1' : u k ω 0 < 0 := h1
          rw [h2', abs_of_neg (by linarith)]
          linarith
      have htrig : (1 : ℝ) ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) (x (k + 1) ω)‖ := by
        have hsub : K₁ - K₀ = (-1 / 2 : ℝ) • 1 := by
          ext i j; fin_cases i; fin_cases j; simp [K₁, K₀]; norm_num
        rw [hsub, toEuclideanLin_smul_one_fin1, norm_smul, Real.norm_eq_abs, norm_fin1_eq_abs]
        norm_num
        linarith
      have hu_eq : u (k + 1) ω = (1 / 2 : ℝ) • x (k + 1) ω := by
        dsimp [u, x]
        rw [switchedInput_def, switchStep_def]
        split_ifs
        · exact toEuclideanLin_smul_one_fin1 (1 / 2) _
        · exact toEuclideanLin_smul_one_fin1 (1 / 2) _
      have hu_sq : (u (k + 1) ω 0) ^ 2 = (1 / 4 : ℝ) * (x (k + 1) ω 0) ^ 2 := by
        rw [hu_eq, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hu_sq]
      nlinarith only [hxabs, sq_abs (x (k + 1) ω 0)]
    have hu_sq_ge : (1 / 2 : ℝ) ≤ ∫ ω : Ω, (u (k + 1) ω 0) ^ 2 ∂μ := by
      have hind_int : Integrable (E.indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator hE_meas
      have hpt : ∀ ω, E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ≤ (u (k + 1) ω 0) ^ 2 := fun ω ↦ by
        by_cases hω : ω ∈ E
        · simp only [Set.indicator_of_mem hω]
          exact hu_ge_one ω hω
        · simp only [Set.indicator_of_notMem hω]
          exact sq_nonneg _
      calc (1 / 2 : ℝ) = μ.real E := hE_real.symm
        _ = ∫ ω : Ω, E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂μ := by
            rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
        _ ≤ ∫ ω : Ω, (u (k + 1) ω 0) ^ 2 ∂μ := integral_mono hind_int (hu_sq_int (k + 1)) hpt
    have hsplit : (∫ ω : Ω, stageCost Q R (x (k + 1) ω) (u (k + 1) ω) ∂μ) =
        (1 / 2 : ℝ) * (∫ ω : Ω, (x (k + 1) ω 0) ^ 2 ∂μ) +
          (∫ ω : Ω, (u (k + 1) ω 0) ^ 2 ∂μ) := by
      rw [integral_congr_ae (Eventually.of_forall (hstage_eq (k + 1))),
        integral_add ((hx_sq_int (k + 1)).const_mul _) (hu_sq_int (k + 1)), integral_const_mul]
    linarith only [hsplit, hx_sq_ge, hu_sq_ge]
  let avg : ℕ → ℝ := fun T ↦
    (T : ℝ)⁻¹ * ∫ ω : Ω, ∑ k ∈ Finset.range T, stageCost Q R (x k ω) (u k ω) ∂μ
  have havg_bdd : ∀ T, avg T ≤ 27 := fun T ↦ by
    dsimp [avg]
    by_cases hT : T = 0
    · subst hT; norm_num
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      rw [integral_finsetSum _ fun k _ ↦ hstage_int k]
      calc (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω : Ω, stageCost Q R (x k ω) (u k ω) ∂μ
          ≤ (T : ℝ)⁻¹ * ∑ _k ∈ Finset.range T, (27 : ℝ) := by gcongr with k _; exact hstage_ub k
        _ = 27 := by simp [inv_mul_cancel_left₀ hTpos.ne']
  have havg_ge : ∀ T ≥ 1, (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (5 / 2 : ℝ) ≤ avg T := by
    intro T hT
    dsimp [avg]
    rw [integral_finsetSum _ fun k _ ↦ hstage_int k]
    have hsum_ge : ((T - 1 : ℕ) : ℝ) * (5 / 2 : ℝ) ≤
        ∑ k ∈ Finset.range T, ∫ ω : Ω, stageCost Q R (x k ω) (u k ω) ∂μ := by
      have hsub : Finset.Ico 1 T ⊆ Finset.range T := fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hterm_ge : ∀ k ∈ Finset.Ico 1 T,
          (5 / 2 : ℝ) ≤ ∫ ω : Ω, stageCost Q R (x k ω) (u k ω) ∂μ := fun k hk ↦ by
        have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        exact hstep_ge m
      calc ((T - 1 : ℕ) : ℝ) * (5 / 2 : ℝ)
          = ∑ _k ∈ Finset.Ico 1 T, (5 / 2 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.Ico 1 T, ∫ ω : Ω, stageCost Q R (x k ω) (u k ω) ∂μ :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑ k ∈ Finset.range T, ∫ ω : Ω, stageCost Q R (x k ω) (u k ω) ∂μ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
              integral_nonneg fun ω ↦ stageCost_nonneg Q R _ _
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Nat.cast_nonneg T))
  have hlim_c : Tendsto (fun T : ℕ ↦ (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (5 / 2 : ℝ))
      atTop (𝓝 (5 / 2 : ℝ)) := by
    have h1 : Tendsto (fun T : ℕ ↦ ((T : ℝ) - 1) / (T : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun T : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (T : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hTne : (T : ℝ) ≠ 0 := by positivity
      field_simp [hTne]
    have h2 : Tendsto (fun T : ℕ ↦ (((T - 1 : ℕ) : ℝ) / (T : ℝ))) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      rw [Nat.cast_sub hT, Nat.cast_one]
    simpa using h2.mul_const (5 / 2 : ℝ)
  by_contra hlt
  push Not at hlt
  set m : ℝ := (lqCost μ Q R x u + (5 / 2 : ℝ)) / 2
  have hm1 : lqCost μ Q R x u < m := by dsimp [m]; linarith only [hlt]
  have hm2 : m < 5 / 2 := by dsimp [m]; linarith only [hlt]
  have hbdd : IsBoundedUnder (· ≤ ·) atTop avg :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall havg_bdd)
  have hev1 : ∀ᶠ T in atTop, avg T < m :=
    Filter.eventually_lt_of_limsup_lt (by simpa [lqCost_def] using hm1) hbdd
  have hev2 : ∀ᶠ T in atTop, m < (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (5 / 2 : ℝ) :=
    hlim_c.eventually (Ioi_mem_nhds hm2)
  have hev3 : ∀ᶠ T in atTop, (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (5 / 2 : ℝ) ≤ avg T :=
    (eventually_ge_atTop 1).mono havg_ge
  obtain ⟨T, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  linarith only [h1, h2, h3]

/-- **Counterexample to literal `thm:gap_heavytail`** (`extension.tex`, lines 46–56): on the 1D
Rademacher plant with $P = 10^{-12} I$, $M = 1$, $\mathcal{K} = 1/2$, $t = 2$, all standing,
Lyapunov, and heavy-tail fourth-moment hypotheses hold, while $J^{K_1, M, t} - J^{K_1} \ge 1/2$
and $2 C_1 C_2 \tilde{\mathcal{G}}_{\mathrm{lit}} +
(C_2^2 + C_3)\tilde{\mathcal{G}}_{\mathrm{lit}}^2 < 1/100$. -/
theorem counterexample_thm_gap_heavytail :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B K₁ K₀ Q R W P₀ P : Matrix (Fin 1) (Fin 1) ℝ) (ρ₀ ρ M μ₄ K_bound : ℝ) (t : ℕ)
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ P₀.PosDef ∧ P.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ t ∧ 0 < M ∧ 0 < K_bound ∧
      ‖K₁ - K₀‖ ≤ K_bound ∧
      Matrix.IsControllable A B ∧
      (A + B * K₀).IsSchurStable ∧ (A + B * K₁).IsSchurStable ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef ∧
      (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef ∧
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef ∧
      (∀ s, Measurable (w s)) ∧ iIndepFun w μ ∧
      (∀ s, μ.map (w s) = μ.map (w 0)) ∧ (∀ s, MemLp (w s) 4 μ) ∧
      (∀ s, ∫ ω, w s ω ∂μ = 0) ∧ (∀ s, TauCeti.covMatrix (μ.map (w s)) = W) ∧
      (∀ s, ∫ ω, ‖w s ω‖ ^ 4 ∂μ = μ₄) ∧
      let Q₁ := Q + K₁ᵀ * R * K₁
      let A₁ := A + B * K₁
      let Δ₁ := B * (K₀ - K₁)
      let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
      let W_tilde := steadyStateNoiseCov A B K₀ W
      let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
      let C₂ := ‖Δ₁‖ * posDefMatNorm P₀ Q₁ * ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
      let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
      let μtilde₄_lit := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
        2 * ρ₀ * (W * P₀).trace / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
      let Q_tilde_lit := (6 * ρ * (W_tilde * P).trace ^ 2 +
        (1 - ρ) * posDefMatNorm P₀ P ^ 2 * μtilde₄_lit) / ((1 - ρ) * (1 - ρ ^ 2))
      let P_lit := posDefMatNorm P₀ P ^ 2 * μtilde₄_lit /
        ((1 - ρ ^ (1 / 4 : ℝ)) ^ 4 * (1 - ρ) * (M / K_bound) ^ 4)
      let G_tilde_lit := (2 : ℝ) ^ (3 / 4 : ℝ) *
        (Q_tilde_lit * posDefMatNorm P P₀ ^ 2 + μtilde₄_lit) ^ (1 / 4 : ℝ) *
          ((t : ℝ) * P_lit) ^ (1 / 4 : ℝ)
      2 * C₁ * C₂ * G_tilde_lit + (C₂ ^ 2 + C₃) * G_tilde_lit ^ 2 <
        lqCost μ Q R
          (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
          (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
        lqCost μ Q R
          (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
          (fun k ω ↦ Matrix.toEuclideanLin K₁
            (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) := by
  let c : ℝ := 1 / 10 ^ 12
  let P : Matrix (Fin 1) (Fin 1) ℝ := c • 1
  obtain ⟨hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM, hKb, hK_le, hS₀, hS₁, hlyap₀,
    hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep, hw_mem4, hw_mean, hw_cov, hw_four⟩ :=
    rad1d_system_hyps c (by norm_num [c])
  refine ⟨rad1dΩ, inferInstance, rad1dμ, inferInstance, rad1dA, rad1dB, rad1dK₁, rad1dK₀,
    rad1dQ, rad1dR, rad1dW, rad1dP₀, P, 1 / 2, 1 / 2, 1, 16, 1 / 2, 2, rad1dw,
    hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM, hKb, hK_le,
    isControllable_one rad1dA, hS₀, hS₁, hlyap₀, hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep,
    fun s ↦ by rw [radMeasure_map_eval, radMeasure_map_eval],
    hw_mem4, hw_mean, hw_cov, hw_four, ?_⟩
  intro Q₁ A₁ Δ₁ Δ₂ W_tilde C₁ C₂ C₃ μtilde₄_lit Q_tilde_lit P_lit G_tilde_lit
  have hQ₁ : Q₁ = (1 / 2 : ℝ) • 1 := by simp [Q₁, rad1dQ, rad1dK₁]
  have hA₁ : A₁ = 0 := by simp [A₁, rad1dB, rad1dK₁]
  have hΔ₁ : Δ₁ = (1 / 2 : ℝ) • 1 := by simp [Δ₁, rad1dK₀, rad1dK₁]
  have hΔ₂ : Δ₂ = (1 / 4 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Δ₂, rad1dK₀, rad1dK₁, rad1dR]; norm_num
  have hW_tilde : W_tilde = (16 / 3 : ℝ) • 1 := by
    dsimp [W_tilde]
    rw [steadyStateNoiseCov_eq]
    have hAT : (rad1dA + rad1dB * rad1dK₀)ᵀ = (1 / 2 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [rad1dA, rad1dB, rad1dK₀]
    rw [hAT, show rad1dW = (4 : ℝ) • 1 from rfl,
      steinSeries_smul_one_smul_one (1 / 2) 4 (by norm_num)]
    norm_num
  have hWP : (rad1dW * P).trace = 4 * c := by
    have hmul : rad1dW * P = (4 * c) • 1 := by simp [rad1dW, P, smul_smul]; ring
    rw [hmul, trace_smul_one_fin1]
  have hWtP : (W_tilde * P).trace = (16 / 3) * c := by
    rw [hW_tilde]
    have hmul : ((16 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * P = ((16 / 3) * c) • 1 := by
      simp [P, smul_smul]; ring
    rw [hmul, trace_smul_one_fin1]
  have hPQ₁ : posDefMatNorm P Q₁ = 1 / (2 * c) := by
    rw [hQ₁]
    dsimp [P]
    rw [posDefMatNorm_smul_one_smul_one (by norm_num [c])]
    norm_num [c]
  have hP₀P : posDefMatNorm rad1dP₀ P = c := by
    dsimp [rad1dP₀, P]
    rw [posDefMatNorm_one_left, l2_opNorm_smul_one]
    norm_num [c]
  have hPP₀ : posDefMatNorm P rad1dP₀ = 1 / c := by
    dsimp [P, rad1dP₀]
    simpa using posDefMatNorm_smul_one_smul_one (n := 1) (a := c) (b := 1) (by norm_num [c])
  have hC₁ : C₁ = 2 := by
    dsimp [C₁]
    rw [hWP, hPQ₁]
    have heq : 4 * c * (1 / (2 * c)) / (1 - 1 / 2) = 2 ^ 2 := by
      dsimp [c]; norm_num
    rw [heq, Real.sqrt_sq (by norm_num)]
  have htsum : (∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)) = 1 := by
    rw [hQ₁, hA₁, tsum_eq_single 0]
    · rw [pow_zero]
      exact inducedMatNorm_one_eq_one (posDef_smul_one (by norm_num))
    · intro s hs
      rw [zero_pow hs, inducedMatNorm_zero_right]
  have hC₂ : C₂ = 1 / 4 := by
    dsimp [C₂]
    rw [htsum, hΔ₁, hQ₁, show rad1dP₀ = 1 from rfl, posDefMatNorm_one_left, l2_opNorm_smul_one]
    norm_num
  have hC₃ : C₃ = 1 / 4 := by
    dsimp [C₃]
    have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    rw [hΔ₂, l2_opNorm_smul_one, show rad1dP₀ = 1 from rfl, hinv1]
    norm_num
  have hμ4 : μtilde₄_lit = 32 := rad1d_muTilde4_lit_eq
  have hQt_eq : Q_tilde_lit * posDefMatNorm P rad1dP₀ ^ 2 + μtilde₄_lit = 2720 / 9 := by
    dsimp [Q_tilde_lit]
    rw [hWtP, hP₀P, hPP₀, hμ4]
    dsimp [c]
    norm_num
  have hP_lit_nn : 0 ≤ P_lit := by
    dsimp [P_lit]
    rw [hP₀P, hμ4]
    have h4 := one_sub_half_rpow_quarter_pow_four_gt
    have hden : 0 < (1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (1 - 1 / 2) * (1 / (1 / 2 : ℝ)) ^ 4 := by
      linarith only [h4]
    exact div_nonneg (by dsimp [c]; norm_num) hden.le
  have hP_lit_lt : ((2 : ℕ) : ℝ) * P_lit < 32768 / 10 ^ 24 := by
    have hden : (1 / 512 : ℝ) <
        (1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (1 - 1 / 2) * (1 / (1 / 2 : ℝ)) ^ 4 := by
      have h4 := one_sub_half_rpow_quarter_pow_four_gt
      linarith only [h4]
    have hP_lt : P_lit < c ^ 2 * 32 / (1 / 512 : ℝ) := by
      dsimp [P_lit]
      rw [hP₀P, hμ4]
      exact div_lt_div_of_pos_left (by dsimp [c]; norm_num) (by norm_num) hden
    dsimp [c] at hP_lt ⊢
    norm_num at hP_lt ⊢
    linarith only [hP_lt]
  have hG_nn : 0 ≤ G_tilde_lit := by
    dsimp [G_tilde_lit]
    rw [hQt_eq]
    positivity
  have hG_lt : G_tilde_lit < 1 / 1000 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    have hG4 : G_tilde_lit ^ 4 = 8 * (2720 / 9 : ℝ) * ((2 : ℝ) * P_lit) := by
      dsimp [G_tilde_lit]
      rw [hQt_eq, mul_pow, mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hP_lit_nn)]
      norm_num
    rw [hG4]
    norm_num at hP_lit_lt
    linarith only [hP_lit_lt]
  have hnom : lqCost rad1dμ rad1dQ rad1dR
      (fun k ω ↦ linearFeedbackState rad1dA rad1dB rad1dK₁ (fun s ↦ rad1dw s ω) k)
      (fun k ω ↦ Matrix.toEuclideanLin rad1dK₁
        (linearFeedbackState rad1dA rad1dB rad1dK₁ (fun s ↦ rad1dw s ω) k)) ≤ 2 :=
    rad1d_nominal_cost_le
  have hsw : (5 / 2 : ℝ) ≤ lqCost rad1dμ rad1dQ rad1dR
      (fun k ω ↦ switchedState rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) k)
      (fun k ω ↦ switchedInput rad1dA rad1dB rad1dK₁ rad1dK₀ 1 2 (fun s ↦ rad1dw s ω) k) :=
    rad1d_switched_cost_ge
  have hG_sq : G_tilde_lit ^ 2 < (1 / 1000 : ℝ) ^ 2 := by
    nlinarith only [hG_nn, hG_lt]
  rw [hC₁, hC₂, hC₃]
  linarith only [hG_lt, hG_sq, hnom, hsw]

end Counterexample4Gap

end Papers.arxiv_2210_14595
