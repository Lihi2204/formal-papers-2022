module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_12573.Defs
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Subsampled Exact Newton and Mini-Batch Variance Theory (`arXiv:2210.12573v1`)

Mini-batch variance reduction, random-iterate total-expectation bridges, and global/local
convergence bounds for Subsampled Exact Newton from Section 3.2.2 (`method.tex`, lines 361–384)
and Appendix B.4 (`supplement.tex`, lines 830–902) of `arXiv:2210.12573v1`, formalized on
`MeasureTheory.Measure Ω`, `ProbabilityTheory.IndepFun`, `TauCeti.covMatrix`,
`TauCeti.HasLipschitzGrad`, and the Loewner order under standard Lean axioms.

## Source correspondence & formalization notes

- `supplement.tex`, lines 830–873 (`\label{alg: subsample-Newton}`, `E_1`–`E_4`):
  `batchGradAvg`, `batchHessAvg`, `integral_norm_sub_sq_eq_trace_covMatrix_map`,
  `batchGradAvg_variance_bound_of_indepFun`, `batchGradAvg_random_variance_bound`,
  `batchGradAvg_random_inner_eq_zero`.
- `supplement.tex`, lines 878–895 (`\label{thm:SNewton-global}`, `\label{thm:subsample-Newton}`):
  `subsampleNewton_expected_suboptimality_step`, `subsampleNewton_global_linear_convergence`,
  `norm_subsampleNewtonStep_sub_le`, `subsampleNewton_unit_step_expected_error`.
- `supplement.tex`, lines 896–902 (`\label{lemma: Hessian-variance}`):
  `batchHessAvg_vec_variance_bound`, `batchHessAvg_opNorm_variance_bound`,
  `batchHessAvg_opNorm_vec_variance_bound`, `batchHessAvg_random_opNorm_vecField_variance_bound`,
  `batchHessAvg_random_opNorm_variance_bound` (repaired squared operator-norm second-moment bound
  `∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)‖ ^ 2 ∂P ≤ σ ^ 2` for `A_4`/`E_4`).
-/

public section

namespace Papers.arxiv_2210_12573

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Empirical Subsample Estimators and Bochner Variance Reduction -/

/-- Empirical mini-batch gradient average `b⁻¹ • ∑ j : Fin b, F_ξ x (ξ j ω)`. -/
@[expose] noncomputable def batchGradAvg {I Ξ Ω : Type*} {b : ℕ}
    (F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I) (ξ : Fin b → Ω → Ξ)
    (x : EuclideanSpace ℝ I) (ω : Ω) : EuclideanSpace ℝ I :=
  (b : ℝ)⁻¹ • ∑ j : Fin b, F_ξ x (ξ j ω)

/-- Definitional unfolding of `batchGradAvg`. -/
theorem batchGradAvg_def {I Ξ Ω : Type*} {b : ℕ}
    (F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I) (ξ : Fin b → Ω → Ξ)
    (x : EuclideanSpace ℝ I) (ω : Ω) :
    batchGradAvg F_ξ ξ x ω = (b : ℝ)⁻¹ • ∑ j : Fin b, F_ξ x (ξ j ω) := rfl

/-- Empirical mini-batch Hessian average `β⁻¹ • ∑ j : Fin β, J_ξ x (ζ j ω)`. -/
@[expose] noncomputable def batchHessAvg {I Ξ Ω : Type*} {β : ℕ}
    (J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ) (ζ : Fin β → Ω → Ξ)
    (x : EuclideanSpace ℝ I) (ω : Ω) : Matrix I I ℝ :=
  (β : ℝ)⁻¹ • ∑ j : Fin β, J_ξ x (ζ j ω)

/-- Definitional unfolding of `batchHessAvg`. -/
theorem batchHessAvg_def {I Ξ Ω : Type*} {β : ℕ}
    (J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ) (ζ : Fin β → Ω → Ξ)
    (x : EuclideanSpace ℝ I) (ω : Ω) :
    batchHessAvg J_ξ ζ x ω = (β : ℝ)⁻¹ • ∑ j : Fin β, J_ξ x (ζ j ω) := rfl

private lemma aemeasurable_euclidean_of_coord {Ω I : Type*} [Finite I] [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → EuclideanSpace ℝ I}
    (hf : ∀ i : I, AEMeasurable (fun ω ↦ (f ω).ofLp i) P) : AEMeasurable f P :=
  (WithLp.measurable_toLp 2 (I → ℝ)).comp_aemeasurable (aemeasurable_pi_iff.2 hf)

private lemma aemeasurable_of_aestronglyMeasurable_euclidean {Ω I : Type*} [Finite I]
    [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → EuclideanSpace ℝ I}
    (hf : AEStronglyMeasurable f P) : AEMeasurable f P := by
  have := Fintype.ofFinite I
  exact aemeasurable_euclidean_of_coord fun i ↦
    (((continuous_apply i).comp (EuclideanSpace.equiv I ℝ).continuous).comp_aestronglyMeasurable
      hf).aemeasurable

/-- For any square-integrable unbiased random vector `Z` with mean `μZ`, the expected squared error
`∫ ω, ‖Z ω - μZ‖ ^ 2 ∂P` equals `(TauCeti.covMatrix (P.map Z)).trace`. -/
theorem integral_norm_sub_sq_eq_trace_covMatrix_map {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → EuclideanSpace ℝ I}
    {μZ : EuclideanSpace ℝ I} (hZ : MemLp Z 2 P) (hmean : ∫ ω, Z ω ∂P = μZ) :
    ∫ ω, ‖Z ω - μZ‖ ^ 2 ∂P = (TauCeti.covMatrix (P.map Z)).trace := by
  have hZm := aemeasurable_of_aestronglyMeasurable_euclidean hZ.aestronglyMeasurable
  have hmap : MemLp id 2 (P.map Z) := (memLp_map_measure_iff aestronglyMeasurable_id hZm).2 hZ
  have hprob : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZm).2 ‹_›
  have hcov :=
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix (P.map Z) hmap μZ
  have hm : ∫ y, y ∂(P.map Z) = μZ := (integral_map hZm aestronglyMeasurable_id).trans hmean
  have hint : ∫ y, ‖y - μZ‖ ^ 2 ∂(P.map Z) = ∫ ω, ‖Z ω - μZ‖ ^ 2 ∂P := integral_map hZm
    ((continuous_pow 2).comp (continuous_id.sub continuous_const).norm).aestronglyMeasurable
  rwa [hint, hm, sub_self, norm_zero, sq, mul_zero, zero_add] at hcov

private lemma integral_norm_le_of_integral_norm_sq_le {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E} {B : ℝ}
    (hZ : MemLp Z 2 P) (hB : 0 ≤ B) (hsq : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ B ^ 2) : ∫ ω, ‖Z ω‖ ∂P ≤ B := by
  set m : ℝ := ∫ ω, ‖Z ω‖ ∂P
  have hZ1 := (hZ.integrable one_le_two).norm
  have hZ2 := (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).1 hZ
  have hnn : 0 ≤ ∫ ω, (‖Z ω‖ - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun ω ↦ (‖Z ω‖ - m) ^ 2) = fun ω ↦ (‖Z ω‖ ^ 2 - (2 * m) * ‖Z ω‖) + m ^ 2 from
      funext fun _ ↦ by ring,
    integral_add (f := fun ω ↦ ‖Z ω‖ ^ 2 - (2 * m) * ‖Z ω‖)
      (hZ2.sub (hZ1.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub hZ2 (hZ1.const_mul (2 * m)), integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hnn
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) hB).1 (by linarith)

private lemma memLp_finset_sum_two {E Ω ι : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω from
      funext fun _ ↦ by simp [ha]]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inv_smul_sum_sub {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (hn : 0 < n)
    (f : Fin n → V) (c : V) :
    ((n : ℝ)⁻¹ • ∑ j : Fin n, f j) - c = (n : ℝ)⁻¹ • ∑ j : Fin n, (f j - c) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne', one_smul]

private lemma sub_toEuclideanLin_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (M - N).toEuclideanLin v = M.toEuclideanLin v - N.toEuclideanLin v :=
  WithLp.ofLp_injective 2 (by simp)

private lemma batchHessAvg_sub_toEuclideanLin {I Ξ Ω : Type*} [Fintype I] [DecidableEq I] {β : ℕ}
    (hβ : 0 < β) (J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ) (M : Matrix I I ℝ)
    (ζ : Fin β → Ω → Ξ) (x v : EuclideanSpace ℝ I) (ω : Ω) :
    (batchHessAvg J_ξ ζ x ω - M).toEuclideanLin v =
      (β : ℝ)⁻¹ • ∑ j : Fin β, (J_ξ x (ζ j ω) - M).toEuclideanLin v := by
  rw [batchHessAvg_def, inv_smul_sum_sub hβ (fun j ↦ J_ξ x (ζ j ω)) M, map_smul,
    LinearMap.smul_apply]
  have hsum (s : Finset (Fin β)) (A : Fin β → Matrix I I ℝ) :
      (∑ j ∈ s, A j).toEuclideanLin v = ∑ j ∈ s, (A j).toEuclideanLin v := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha, map_add]
  rw [hsum]

private lemma memLp_inv_smul_sum_and_integral_norm_sq_le {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {P : Measure Ω} {b : ℕ} (hb : 0 < b)
    {e : Fin b → Ω → E} {v : ℝ} (he : ∀ j, MemLp (e j) 2 P)
    (horth : ∀ i j, i ≠ j → ∫ ω, ⟪e i ω, e j ω⟫_ℝ ∂P = 0)
    (hvar : ∀ j, ∫ ω, ‖e j ω‖ ^ 2 ∂P ≤ v) :
    MemLp (fun ω ↦ (b : ℝ)⁻¹ • ∑ j : Fin b, e j ω) 2 P ∧
      ∫ ω, ‖(b : ℝ)⁻¹ • ∑ j : Fin b, e j ω‖ ^ 2 ∂P ≤ v / b := by
  refine ⟨(memLp_finset_sum_two Finset.univ fun j _ ↦ he j).const_smul (b : ℝ)⁻¹, ?_⟩
  have hpt (ω : Ω) : ‖∑ j : Fin b, e j ω‖ ^ 2 = ∑ i : Fin b, ∑ j : Fin b, ⟪e i ω, e j ω⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ inner_sum ..
  have hint_ij (i j : Fin b) := (he i).integrable_inner (𝕜 := ℝ) (he j)
  have hsum_int : ∫ ω, ‖∑ j : Fin b, e j ω‖ ^ 2 ∂P = ∑ i : Fin b, ∫ ω, ‖e i ω‖ ^ 2 ∂P := by
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j,
      Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp_rw [real_inner_self_eq_norm_sq]
  have hsum_le : ∫ ω, ‖∑ j : Fin b, e j ω‖ ^ 2 ∂P ≤ (b : ℝ) * v := by
    rw [hsum_int]; exact (Finset.sum_le_sum fun j _ ↦ hvar j).trans (by simp)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  simp_rw [show ∀ ω, ‖(b : ℝ)⁻¹ • ∑ j : Fin b, e j ω‖ ^ 2 =
    ((b : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin b, e j ω‖ ^ 2 from fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb_pos.le), mul_pow]]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq ?_
  have := hb_pos.ne'; field_simp

private lemma integral_inner_eq_zero_of_indepFun {E Ξ₁ Ξ₂ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {ξ₁ : Ω → Ξ₁} {ξ₂ : Ω → Ξ₂} (f₁ : Ξ₁ → E) (f₂ : Ξ₂ → E)
    (hind : ξ₁ ⟂ᵢ[P] ξ₂) (hξ₁ : AEMeasurable ξ₁ P) (hξ₂ : AEMeasurable ξ₂ P)
    (hf₁ : AEStronglyMeasurable f₁ (P.map ξ₁)) (hf₂ : AEStronglyMeasurable f₂ (P.map ξ₂))
    (hint₁ : Integrable (fun ω ↦ f₁ (ξ₁ ω)) P) (hint₂ : Integrable (fun ω ↦ f₂ (ξ₂ ω)) P)
    (hmean₂ : ∫ ω, f₂ (ξ₂ ω) ∂P = 0) : ∫ ω, ⟪f₁ (ξ₁ ω), f₂ (ξ₂ ω)⟫_ℝ ∂P = 0 := by
  have hbilin := hind.integral_bilin_comp_comp (𝕜 := ℝ) hξ₁ hξ₂
    ((integrable_map_measure hf₁ hξ₁).2 hint₁) ((integrable_map_measure hf₂ hξ₂).2 hint₂)
    (innerSL ℝ)
  change ∫ ω, (innerSL ℝ (f₁ (ξ₁ ω))) (f₂ (ξ₂ ω)) ∂P = 0; rw [hbilin, hmean₂, map_zero]

private lemma integral_sub_const_eq_zero {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → E} {m : E} (hZ : Integrable Z P) (hmean : ∫ ω, Z ω ∂P = m) :
    ∫ ω, (Z ω - m) ∂P = 0 := by
  rw [integral_sub hZ (integrable_const m), integral_const, probReal_univ, one_smul, hmean,
    sub_self]

/-- Mini-batch gradient `L^2` (`C^2 / b`) and `L^1` (`C / √b`) variance reduction for pairwise
independent unbiased gradient samples with covariance trace at most `C^2`. -/
theorem batchGradAvg_variance_bound_of_indepFun {I Ξ Ω : Type*} [Fintype I] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ} (hb : 0 < b)
    (F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I)
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (ξ : Fin b → Ω → Ξ) (x : EuclideanSpace ℝ I)
    {C : ℝ} (hC : 0 ≤ C) (hξ : ∀ j, AEMeasurable (ξ j) P)
    (hFξ : ∀ j, AEStronglyMeasurable (F_ξ x) (P.map (ξ j)))
    (hind : Pairwise fun i j ↦ ξ i ⟂ᵢ[P] ξ j) (hL2 : ∀ j, MemLp (fun ω ↦ F_ξ x (ξ j ω)) 2 P)
    (hunbiased : ∀ j, ∫ ω, F_ξ x (ξ j ω) ∂P = F x)
    (hcov : ∀ j, (TauCeti.covMatrix (P.map (fun ω ↦ F_ξ x (ξ j ω)))).trace ≤ C ^ 2) :
    MemLp (fun ω ↦ batchGradAvg F_ξ ξ x ω - F x) 2 P ∧
      ∫ ω, ‖batchGradAvg F_ξ ξ x ω - F x‖ ^ 2 ∂P ≤ C ^ 2 / b ∧
      ∫ ω, ‖batchGradAvg F_ξ ξ x ω - F x‖ ∂P ≤ C / Real.sqrt b := by
  have herr_L2 (j : Fin b) := (hL2 j).sub (memLp_const (F x))
  have hvar (j : Fin b) : ∫ ω, ‖F_ξ x (ξ j ω) - F x‖ ^ 2 ∂P ≤ C ^ 2 :=
    (integral_norm_sub_sq_eq_trace_covMatrix_map (hL2 j) (hunbiased j)).trans_le (hcov j)
  have horth (i j : Fin b) (hij : i ≠ j) :
      ∫ ω, ⟪F_ξ x (ξ i ω) - F x, F_ξ x (ξ j ω) - F x⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_indepFun (fun s ↦ F_ξ x s - F x) (fun s ↦ F_ξ x s - F x)
      (hind hij) (hξ i) (hξ j) ((hFξ i).sub aestronglyMeasurable_const)
      ((hFξ j).sub aestronglyMeasurable_const) ((herr_L2 i).integrable one_le_two)
      ((herr_L2 j).integrable one_le_two)
      (integral_sub_const_eq_zero ((hL2 j).integrable one_le_two) (hunbiased j))
  simp_rw [show ∀ ω, batchGradAvg F_ξ ξ x ω - F x =
    (b : ℝ)⁻¹ • ∑ j : Fin b, (F_ξ x (ξ j ω) - F x) from
      fun ω ↦ inv_smul_sum_sub hb (fun j ↦ F_ξ x (ξ j ω)) (F x)]
  obtain ⟨hmem, hsq⟩ := memLp_inv_smul_sum_and_integral_norm_sq_le hb herr_L2 horth hvar
  exact ⟨hmem, hsq, integral_norm_le_of_integral_norm_sq_le hmem
    (div_nonneg hC (Real.sqrt_nonneg _))
    (hsq.trans_eq (by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg b)]))⟩

/-- Directional Hessian mini-batch variance bound `(σ / √β) * ‖x - xStar‖` for pairwise
independent unbiased directional Hessian samples. -/
theorem batchHessAvg_vec_variance_bound {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ}
    (hβ : 0 < β) (J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (ζ : Fin β → Ω → Ξ) (x xStar : EuclideanSpace ℝ I)
    {σ : ℝ} (hσ : 0 ≤ σ) (hζ : ∀ j, AEMeasurable (ζ j) P)
    (hJζ : ∀ j, AEStronglyMeasurable (fun s ↦ (J_ξ x s).toEuclideanLin (x - xStar)) (P.map (ζ j)))
    (hind : Pairwise fun i j ↦ ζ i ⟂ᵢ[P] ζ j)
    (hL2 : ∀ j, MemLp (fun ω ↦ (J_ξ x (ζ j ω)).toEuclideanLin (x - xStar)) 2 P)
    (hunbiased : ∀ j,
      ∫ ω, (J_ξ x (ζ j ω)).toEuclideanLin (x - xStar) ∂P = (J x).toEuclideanLin (x - xStar))
    (hvar : ∀ j, ∫ ω, ‖(J_ξ x (ζ j ω) - J x).toEuclideanLin (x - xStar)‖ ^ 2 ∂P ≤
      σ ^ 2 * ‖x - xStar‖ ^ 2) :
    ∫ ω, ‖(batchHessAvg J_ξ ζ x ω - J x).toEuclideanLin (x - xStar)‖ ∂P ≤
      (σ / Real.sqrt β) * ‖x - xStar‖ := by
  have herr_L2 (j : Fin β) :
      MemLp (fun ω ↦ (J_ξ x (ζ j ω) - J x).toEuclideanLin (x - xStar)) 2 P := by
    simp_rw [sub_toEuclideanLin_apply]; exact (hL2 j).sub (memLp_const _)
  have herr_meas (j : Fin β) :
      AEStronglyMeasurable (fun s ↦ (J_ξ x s - J x).toEuclideanLin (x - xStar)) (P.map (ζ j)) := by
    simp_rw [sub_toEuclideanLin_apply]; exact (hJζ j).sub aestronglyMeasurable_const
  have hmean0 (j : Fin β) : ∫ ω, (J_ξ x (ζ j ω) - J x).toEuclideanLin (x - xStar) ∂P = 0 := by
    simp_rw [sub_toEuclideanLin_apply]
    exact integral_sub_const_eq_zero ((hL2 j).integrable one_le_two) (hunbiased j)
  have horth (i j : Fin β) (hij : i ≠ j) :
      ∫ ω, ⟪(J_ξ x (ζ i ω) - J x).toEuclideanLin (x - xStar),
        (J_ξ x (ζ j ω) - J x).toEuclideanLin (x - xStar)⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_indepFun
      (fun s ↦ (J_ξ x s - J x).toEuclideanLin (x - xStar))
      (fun s ↦ (J_ξ x s - J x).toEuclideanLin (x - xStar)) (hind hij) (hζ i) (hζ j)
      (herr_meas i) (herr_meas j) ((herr_L2 i).integrable one_le_two)
      ((herr_L2 j).integrable one_le_two) (hmean0 j)
  simp_rw [batchHessAvg_sub_toEuclideanLin hβ J_ξ (J x) ζ x (x - xStar)]
  obtain ⟨hmem, hsq⟩ := memLp_inv_smul_sum_and_integral_norm_sq_le hβ herr_L2 horth hvar
  refine integral_norm_le_of_integral_norm_sq_le hmem
    (mul_nonneg (div_nonneg hσ (Real.sqrt_nonneg _)) (norm_nonneg _)) (hsq.trans_eq ?_)
  rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg β), mul_div_right_comm]

/-- Operator-norm Hessian mini-batch variance bound `(σ / √β) * ‖x - xStar‖` for pairwise
independent unbiased Hessian samples satisfying the squared operator-norm deviation bound
`∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)‖ ^ 2 ∂P ≤ σ ^ 2`. -/
theorem batchHessAvg_opNorm_variance_bound {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ}
    (hβ : 0 < β) (J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (ζ : Fin β → Ω → Ξ) (x xStar : EuclideanSpace ℝ I)
    {σ : ℝ} (hσ : 0 ≤ σ) (hζ : ∀ j, AEMeasurable (ζ j) P)
    (hJζ : ∀ j, AEStronglyMeasurable (J_ξ x) (P.map (ζ j)))
    (hind : Pairwise fun i j ↦ ζ i ⟂ᵢ[P] ζ j)
    (hL2 : ∀ j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω))) 2 P)
    (hunbiased : ∀ j,
      ∫ ω, (J_ξ x (ζ j ω)).toEuclideanLin (x - xStar) ∂P = (J x).toEuclideanLin (x - xStar))
    (hvar : ∀ j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ‖(batchHessAvg J_ξ ζ x ω - J x).toEuclideanLin (x - xStar)‖ ∂P ≤
      (σ / Real.sqrt β) * ‖x - xStar‖ := by
  set v := x - xStar
  have hv_cont : Continuous (fun M : Matrix I I ℝ ↦ M.toEuclideanLin v) := by
    have hsum (s : Finset I) {f : I → Matrix I I ℝ → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) :
        Continuous (fun M ↦ ∑ k ∈ s, f k M) := by
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        rw [show (fun M ↦ ∑ k ∈ insert a s, f k M) = fun M ↦ f a M + ∑ k ∈ s, f k M from
          funext fun _ ↦ Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    rw [show (fun M : Matrix I I ℝ ↦ M.toEuclideanLin v) = fun M ↦
      (EuclideanSpace.equiv I ℝ).symm (fun i ↦ ∑ k : I, M i k * v.ofLp k) from by ext; rfl]
    exact (EuclideanSpace.equiv I ℝ).symm.continuous.comp (continuous_pi fun i ↦
      hsum Finset.univ fun k _ ↦ (continuous_id.matrix_elem i k).mul continuous_const)
  have herr_clm_L2 (j : Fin β) :
      MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)) 2 P := by
    rw [show (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)) =
      fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (J x) from by ext ω u; simp [map_sub]]
    exact (hL2 j).sub (memLp_const _)
  have herr_vec_L2 (j : Fin β) := (herr_clm_L2 j).continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ I) v)
  refine batchHessAvg_vec_variance_bound hβ J_ξ J ζ x xStar hσ hζ
    (fun j ↦ hv_cont.comp_aestronglyMeasurable (hJζ j)) hind
    (fun j ↦ (hL2 j).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ I) v)) hunbiased fun j ↦ ?_
  have hnorm_int :=
    (memLp_two_iff_integrable_sq_norm (herr_clm_L2 j).aestronglyMeasurable).1 (herr_clm_L2 j)
  have hvec_int :=
    (memLp_two_iff_integrable_sq_norm (herr_vec_L2 j).aestronglyMeasurable).1 (herr_vec_L2 j)
  have hpt (ω : Ω) : ‖(J_ξ x (ζ j ω) - J x).toEuclideanLin v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)‖ ^ 2 * ‖v‖ ^ 2 := by
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)).le_opNorm v
    rw [Matrix.toEuclideanCLM_apply] at hle
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ _)
  refine (integral_mono hvec_int (hnorm_int.mul_const _) hpt).trans ?_
  rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (hvar j) (sq_nonneg _)

/-- Operator-norm Hessian mini-batch variance bound `(σ / √β) * ‖v‖` along an arbitrary vector
`v : EuclideanSpace ℝ I` for pairwise independent unbiased Hessian samples. -/
theorem batchHessAvg_opNorm_vec_variance_bound {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ}
    (hβ : 0 < β) (J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (ζ : Fin β → Ω → Ξ) (x v : EuclideanSpace ℝ I)
    {σ : ℝ} (hσ : 0 ≤ σ) (hζ : ∀ j, AEMeasurable (ζ j) P)
    (hJζ : ∀ j, AEStronglyMeasurable (J_ξ x) (P.map (ζ j)))
    (hind : Pairwise fun i j ↦ ζ i ⟂ᵢ[P] ζ j)
    (hL2 : ∀ j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω))) 2 P)
    (hunbiased : ∀ j, ∫ ω, (J_ξ x (ζ j ω)).toEuclideanLin v ∂P = (J x).toEuclideanLin v)
    (hvar : ∀ j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ‖(batchHessAvg J_ξ ζ x ω - J x).toEuclideanLin v‖ ∂P ≤ (σ / Real.sqrt β) * ‖v‖ := by
  simpa only [sub_sub_cancel] using batchHessAvg_opNorm_variance_bound hβ J_ξ J ζ x (x - v) hσ hζ
    hJζ hind hL2 (by simpa only [sub_sub_cancel] using hunbiased) hvar

/-! ### 2. Random-Iterate Total-Expectation Bridges via Product-Measure Fubini -/

private lemma indepFun_integrable_and_integral_eq {α γ E Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → γ}
    {Φ : α × γ → E} {bound : α → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hΦ : StronglyMeasurable Φ) (hBound_sm : StronglyMeasurable bound)
    (hBound_int : Integrable (fun ω ↦ bound (X ω)) P)
    (hSlice_int : ∀ a, Integrable (fun ω ↦ Φ (a, Y ω)) P)
    (hSlice_le : ∀ a, ∫ ω, ‖Φ (a, Y ω)‖ ∂P ≤ bound a) :
    Integrable (fun ω ↦ Φ (X ω, Y ω)) P ∧ Integrable (fun ω ↦ ∫ ω', Φ (X ω, Y ω') ∂P) P ∧
      ∫ ω, Φ (X ω, Y ω) ∂P = ∫ ω, (∫ ω', Φ (X ω, Y ω') ∂P) ∂P := by
  have hprobX : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  have hprobY : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 ‹_›
  have hmap_eq := hXY.map_prod_eq_prod_map_map hX hY
  have hSlice_eq (a : α) : ∫ y, Φ (a, y) ∂(P.map Y) = ∫ ω', Φ (a, Y ω') ∂P :=
    integral_map hY (hΦ.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hSlice_norm_eq (a : α) : ∫ y, ‖Φ (a, y)‖ ∂(P.map Y) = ∫ ω', ‖Φ (a, Y ω')‖ ∂P :=
    integral_map hY (hΦ.norm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hInt_prod : Integrable Φ ((P.map X).prod (P.map Y)) :=
    (integrable_prod_iff hΦ.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun a ↦ (integrable_map_measure
          (hΦ.comp_measurable measurable_prodMk_left).aestronglyMeasurable hY).2 (hSlice_int a),
        ((integrable_map_measure hBound_sm.aestronglyMeasurable hX).2 hBound_int).mono'
          hΦ.norm.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun a ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hSlice_norm_eq a]
            exact hSlice_le a)⟩
  have hXY_meas : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have hOuter_map : Integrable (fun ω ↦ ∫ y, Φ (X ω, y) ∂(P.map Y)) P :=
    ((integrable_map_measure hΦ.integral_prod_right'.aestronglyMeasurable hX).1
      hInt_prod.integral_prod_left).congr (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨(integrable_map_measure hΦ.aestronglyMeasurable hXY_meas).1 (hmap_eq ▸ hInt_prod),
    hOuter_map.congr (Eventually.of_forall fun ω ↦ hSlice_eq (X ω)), ?_⟩
  calc ∫ ω, Φ (X ω, Y ω) ∂P
      = ∫ z, Φ z ∂(P.map (fun ω ↦ (X ω, Y ω))) :=
          (integral_map hXY_meas hΦ.aestronglyMeasurable).symm
    _ = ∫ z, Φ z ∂((P.map X).prod (P.map Y)) := by rw [hmap_eq]
    _ = ∫ a, (∫ y, Φ (a, y) ∂(P.map Y)) ∂(P.map X) := integral_prod Φ hInt_prod
    _ = ∫ ω, (∫ y, Φ (X ω, y) ∂(P.map Y)) ∂P :=
          integral_map hX hΦ.integral_prod_right'.aestronglyMeasurable
    _ = ∫ ω, (∫ ω', Φ (X ω, Y ω') ∂P) ∂P := by simp_rw [hSlice_eq]

private lemma measurable_coord_of_euclidean {α I : Type*} [MeasurableSpace α]
    {f : α → EuclideanSpace ℝ I} (hf : Measurable f) (i : I) : Measurable (fun a ↦ (f a).ofLp i) :=
  ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (I → ℝ))).comp hf

private lemma measurable_euclidean_of_coord {α I : Type*} [MeasurableSpace α]
    {f : α → EuclideanSpace ℝ I} (hf : ∀ i : I, Measurable (fun a ↦ (f a).ofLp i)) :
    Measurable f :=
  (WithLp.measurable_toLp 2 (I → ℝ)).comp (measurable_pi_iff.2 hf)

private lemma stronglyMeasurable_euclidean_of_measurable {α I : Type*} [Finite I]
    [MeasurableSpace α] {f : α → EuclideanSpace ℝ I} (hf : Measurable f) :
    StronglyMeasurable f := by
  have := Fintype.ofFinite I
  exact (EuclideanSpace.equiv I ℝ).symm.continuous.comp_stronglyMeasurable
    (measurable_pi_iff.2 fun i ↦ measurable_coord_of_euclidean hf i).stronglyMeasurable

private lemma measurable_euclidean_sub {α I : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ I} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a - g a) :=
  measurable_euclidean_of_coord fun i ↦ by
    have h := (measurable_coord_of_euclidean hf i).sub (measurable_coord_of_euclidean hg i)
    rwa [show ((fun a ↦ (f a).ofLp i) - fun a ↦ (g a).ofLp i) = fun a ↦ (f a - g a).ofLp i from
      funext fun _ ↦ by simp] at h

private lemma measurable_batchGrad {I Ξ : Type*} [MeasurableSpace Ξ] {b : ℕ}
    {F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I} (hFξ : Measurable (uncurry F_ξ)) :
    Measurable (fun z : EuclideanSpace ℝ I × (Fin b → Ξ) ↦
      (b : ℝ)⁻¹ • ∑ j : Fin b, F_ξ z.1 (z.2 j)) :=
  measurable_euclidean_of_coord fun i ↦ by
    rw [show (fun z : EuclideanSpace ℝ I × (Fin b → Ξ) ↦
      ((b : ℝ)⁻¹ • ∑ j : Fin b, F_ξ z.1 (z.2 j)).ofLp i) =
      fun z ↦ (b : ℝ)⁻¹ * ∑ j : Fin b, (F_ξ z.1 (z.2 j)).ofLp i from funext fun _ ↦ by simp]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_coord_of_euclidean
      (hFξ.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
      i).const_mul (b : ℝ)⁻¹

/-- Random-iterate mini-batch gradient `L^2` (`C^2 / b`) and `L^1` (`C / √b`) variance bounds when
the current iterate `xCur` is independent of the fresh sample batch `fun ω j ↦ ξ j ω`. -/
theorem batchGradAvg_random_variance_bound {I Ξ Ω : Type*} [Fintype I] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ} (hb : 0 < b)
    (F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I)
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (ξ : Fin b → Ω → Ξ)
    (xCur : Ω → EuclideanSpace ℝ I) {C : ℝ} (hC : 0 ≤ C) (hFξ : Measurable (uncurry F_ξ))
    (hF : Measurable F) (hx : AEMeasurable xCur P) (hξ : ∀ j, AEMeasurable (ξ j) P)
    (hIndep_step : xCur ⟂ᵢ[P] (fun ω j ↦ ξ j ω)) (hIndep_batch : Pairwise fun i j ↦ ξ i ⟂ᵢ[P] ξ j)
    (hL2 : ∀ x j, MemLp (fun ω ↦ F_ξ x (ξ j ω)) 2 P)
    (hunbiased : ∀ x j, ∫ ω, F_ξ x (ξ j ω) ∂P = F x)
    (hcov : ∀ x j, (TauCeti.covMatrix (P.map (fun ω ↦ F_ξ x (ξ j ω)))).trace ≤ C ^ 2) :
    MemLp (fun ω ↦ batchGradAvg F_ξ ξ (xCur ω) ω - F (xCur ω)) 2 P ∧
      ∫ ω, ‖batchGradAvg F_ξ ξ (xCur ω) ω - F (xCur ω)‖ ^ 2 ∂P ≤ C ^ 2 / b ∧
      ∫ ω, ‖batchGradAvg F_ξ ξ (xCur ω) ω - F (xCur ω)‖ ∂P ≤ C / Real.sqrt b := by
  set Y : Ω → Fin b → Ξ := fun ω j ↦ ξ j ω
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.2 hξ
  have hErr_sm := stronglyMeasurable_euclidean_of_measurable
    (measurable_euclidean_sub (measurable_batchGrad (b := b) hFξ)
      (hF.comp (measurable_fst (α := EuclideanSpace ℝ I) (β := Fin b → Ξ))))
  set Φ : EuclideanSpace ℝ I × (Fin b → Ξ) → ℝ :=
    fun z ↦ ‖(b : ℝ)⁻¹ • ∑ j : Fin b, F_ξ z.1 (z.2 j) - F z.1‖ ^ 2
  have hFixed (a : EuclideanSpace ℝ I) := batchGradAvg_variance_bound_of_indepFun hb F_ξ F ξ a hC
    hξ (fun _ ↦ (stronglyMeasurable_euclidean_of_measurable
      (hFξ.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    hIndep_batch (hL2 a) (hunbiased a) (hcov a)
  obtain ⟨hSq_int, hOuter_int, hSq_eq⟩ := indepFun_integrable_and_integral_eq (Φ := Φ)
    (bound := fun _ ↦ C ^ 2 / b) hIndep_step hx hY
    ((continuous_pow 2).comp_stronglyMeasurable hErr_sm.norm)
    stronglyMeasurable_const (integrable_const _)
    (fun a ↦ (memLp_two_iff_integrable_sq_norm (hFixed a).1.aestronglyMeasurable).1 (hFixed a).1)
    (fun a ↦ (integral_congr_ae (Eventually.of_forall fun _ ↦
      Real.norm_of_nonneg (sq_nonneg _))).trans_le (hFixed a).2.1)
  have hMem : MemLp (fun ω ↦ batchGradAvg F_ξ ξ (xCur ω) ω - F (xCur ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      ((hErr_sm.aestronglyMeasurable.comp_aemeasurable (hx.prodMk hY)).congr
        (Eventually.of_forall fun _ ↦ rfl))).2 (hSq_int.congr (Eventually.of_forall fun _ ↦ rfl))
  have hSq_le : ∫ ω, ‖batchGradAvg F_ξ ξ (xCur ω) ω - F (xCur ω)‖ ^ 2 ∂P ≤ C ^ 2 / b := by
    change ∫ ω, Φ (xCur ω, Y ω) ∂P ≤ C ^ 2 / b; rw [hSq_eq]
    refine (integral_mono hOuter_int (integrable_const (C ^ 2 / b))
      fun ω ↦ (hFixed (xCur ω)).2.1).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  exact ⟨hMem, hSq_le, integral_norm_le_of_integral_norm_sq_le hMem
    (div_nonneg hC (Real.sqrt_nonneg _))
    (hSq_le.trans_eq (by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg b)]))⟩

/-- Vanishing expected inner product `∫ ω, ⟪u ω, batchGradAvg F_ξ ξ (xCur ω) ω - F (xCur ω)⟫_ℝ ∂P`
when `(xCur, u)` is independent of the fresh unbiased gradient sample batch `fun ω j ↦ ξ j ω`. -/
theorem batchGradAvg_random_inner_eq_zero {I Ξ Ω : Type*} [Fintype I] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ} (hb : 0 < b)
    (F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I)
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (ξ : Fin b → Ω → Ξ)
    (xCur u : Ω → EuclideanSpace ℝ I) {C : ℝ} (hFξ : Measurable (uncurry F_ξ)) (hF : Measurable F)
    (hx : AEMeasurable xCur P) (hu : Integrable u P) (hξ : ∀ j, AEMeasurable (ξ j) P)
    (hIndep_step : (fun ω ↦ (xCur ω, u ω)) ⟂ᵢ[P] (fun ω j ↦ ξ j ω))
    (hIndep_batch : Pairwise fun i j ↦ ξ i ⟂ᵢ[P] ξ j)
    (hL2 : ∀ x j, MemLp (fun ω ↦ F_ξ x (ξ j ω)) 2 P)
    (hunbiased : ∀ x j, ∫ ω, F_ξ x (ξ j ω) ∂P = F x)
    (hcov : ∀ x j, (TauCeti.covMatrix (P.map (fun ω ↦ F_ξ x (ξ j ω)))).trace ≤ C ^ 2) :
    Integrable (fun ω ↦ ⟪u ω, batchGradAvg F_ξ ξ (xCur ω) ω - F (xCur ω)⟫_ℝ) P ∧
      ∫ ω, ⟪u ω, batchGradAvg F_ξ ξ (xCur ω) ω - F (xCur ω)⟫_ℝ ∂P = 0 := by
  set Y : Ω → Fin b → Ξ := fun ω j ↦ ξ j ω
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.2 hξ
  have hu_meas := aemeasurable_of_aestronglyMeasurable_euclidean hu.aestronglyMeasurable
  let α := (EuclideanSpace ℝ I × EuclideanSpace ℝ I) × (Fin b → Ξ)
  set err : α → EuclideanSpace ℝ I := fun z ↦ (b : ℝ)⁻¹ • ∑ j : Fin b, F_ξ z.1.1 (z.2 j) - F z.1.1
  set Φ : α → ℝ := fun z ↦ ⟪z.1.2, err z⟫_ℝ
  have hErr : Measurable err := measurable_euclidean_sub
    ((measurable_batchGrad (b := b) hFξ).comp
      (((measurable_fst (α := EuclideanSpace ℝ I)).comp measurable_fst).prodMk measurable_snd))
    (hF.comp ((measurable_fst (α := EuclideanSpace ℝ I)).comp measurable_fst))
  have hΦ_meas : Measurable Φ := by
    rw [show Φ = fun z : α ↦ ∑ i : I, (err z).ofLp i * z.1.2.ofLp i from by
      ext z; change ∑ i : I, _ = _; exact Finset.sum_congr rfl fun _ _ ↦ by simp]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_coord_of_euclidean hErr i).mul
      (measurable_coord_of_euclidean
        ((measurable_snd (α := EuclideanSpace ℝ I)).comp measurable_fst) i)
  have hNorm_meas : Measurable (fun p : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ ‖p.2‖) := by
    rw [show (fun p : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ ‖p.2‖) =
        fun p ↦ Real.sqrt (∑ i : I, (p.2.ofLp i) ^ 2) from by
      ext p; rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs])]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_coord_of_euclidean measurable_snd i).pow_const 2).sqrt
  have hFixed (x : EuclideanSpace ℝ I) := batchGradAvg_variance_bound_of_indepFun hb F_ξ F ξ x
    (abs_nonneg C) hξ (fun _ ↦ (stronglyMeasurable_euclidean_of_measurable
      (hFξ.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    hIndep_batch (hL2 x) (hunbiased x) (fun j ↦ by simpa only [sq_abs] using hcov x j)
  obtain ⟨hInt, _, hEq⟩ := indepFun_integrable_and_integral_eq (Φ := Φ)
    (bound := fun p : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ ‖p.2‖ * (|C| / Real.sqrt b))
    hIndep_step (hx.prodMk hu_meas) hY hΦ_meas.stronglyMeasurable
    (hNorm_meas.mul_const _).stronglyMeasurable (hu.norm.mul_const _)
    (fun p ↦ (innerSL ℝ p.2).integrable_comp ((hFixed p.1).1.integrable one_le_two))
    (fun p ↦ by
      have he_int := ((hFixed p.1).1.integrable one_le_two).norm
      have hin_int := ((innerSL ℝ p.2).integrable_comp ((hFixed p.1).1.integrable one_le_two)).norm
      refine (integral_mono hin_int (he_int.const_mul ‖p.2‖)
        fun ω ↦ norm_inner_le_norm p.2 _).trans ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hFixed p.1).2.2 (norm_nonneg p.2))
  refine ⟨hInt.congr (Eventually.of_forall fun _ ↦ rfl), ?_⟩
  rw [show ∫ ω, ⟪u ω, batchGradAvg F_ξ ξ (xCur ω) ω - F (xCur ω)⟫_ℝ ∂P =
    ∫ ω, Φ ((xCur ω, u ω), Y ω) ∂P from rfl, hEq]
  have hZero (p : EuclideanSpace ℝ I × EuclideanSpace ℝ I) : ∫ ω', Φ (p, Y ω') ∂P = 0 := by
    rw [show ∫ ω', Φ (p, Y ω') ∂P = (innerSL ℝ p.2) (∫ ω', (batchGradAvg F_ξ ξ p.1 ω' - F p.1) ∂P)
      from (innerSL ℝ p.2).integral_comp_comm ((hFixed p.1).1.integrable one_le_two)]
    have hmean_zero : ∫ ω', (batchGradAvg F_ξ ξ p.1 ω' - F p.1) ∂P = 0 := by
      simp_rw [show ∀ ω', batchGradAvg F_ξ ξ p.1 ω' - F p.1 =
        (b : ℝ)⁻¹ • ∑ j : Fin b, (F_ξ p.1 (ξ j ω') - F p.1) from
          fun ω' ↦ inv_smul_sum_sub hb (fun j ↦ F_ξ p.1 (ξ j ω')) (F p.1)]
      rw [integral_smul, integral_finsetSum (f := fun j ω' ↦ F_ξ p.1 (ξ j ω') - F p.1) Finset.univ
        fun j _ ↦ ((hL2 p.1 j).sub (memLp_const (F p.1))).integrable one_le_two]
      simp [fun j ↦ integral_sub_const_eq_zero ((hL2 p.1 j).integrable one_le_two)
        (hunbiased p.1 j)]
    rw [hmean_zero, map_zero]
  simp [hZero]

/-- Random-iterate operator-norm Hessian mini-batch variance bound
`(σ / √β) * ∫ ω, ‖v (xCur ω)‖ ∂P` along a measurable vector field
`v : EuclideanSpace ℝ I → EuclideanSpace ℝ I` when the current iterate `xCur` is independent of the
fresh Hessian sample batch `fun ω j ↦ ζ j ω`. -/
theorem batchHessAvg_random_opNorm_vecField_variance_bound {I Ξ Ω : Type*} [Fintype I]
    [DecidableEq I] [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℕ} (hβ : 0 < β) (J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (ζ : Fin β → Ω → Ξ) (xCur : Ω → EuclideanSpace ℝ I)
    (v : EuclideanSpace ℝ I → EuclideanSpace ℝ I) {σ : ℝ} (hσ : 0 ≤ σ)
    (hJξ : Measurable (uncurry J_ξ)) (hJ : Measurable J) (hv : Measurable v)
    (hx : AEMeasurable xCur P) (hv_int : Integrable (fun ω ↦ v (xCur ω)) P)
    (hζ : ∀ j, AEMeasurable (ζ j) P) (hIndep_step : xCur ⟂ᵢ[P] (fun ω j ↦ ζ j ω))
    (hIndep_batch : Pairwise fun i j ↦ ζ i ⟂ᵢ[P] ζ j)
    (hL2 : ∀ x j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω))) 2 P)
    (hunbiased : ∀ x j, ∫ ω, (J_ξ x (ζ j ω)).toEuclideanLin (v x) ∂P = (J x).toEuclideanLin (v x))
    (hvar : ∀ x j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)‖ ^ 2 ∂P ≤ σ ^ 2) :
    Integrable (fun ω ↦
        ‖(batchHessAvg J_ξ ζ (xCur ω) ω - J (xCur ω)).toEuclideanLin (v (xCur ω))‖) P ∧
      ∫ ω, ‖(batchHessAvg J_ξ ζ (xCur ω) ω - J (xCur ω)).toEuclideanLin (v (xCur ω))‖ ∂P ≤
        (σ / Real.sqrt β) * ∫ ω, ‖v (xCur ω)‖ ∂P := by
  set Y : Ω → Fin β → Ξ := fun ω j ↦ ζ j ω
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.2 hζ
  let γ := EuclideanSpace ℝ I × (Fin β → Ξ)
  set Φ : γ → ℝ :=
    fun z ↦ ‖((β : ℝ)⁻¹ • ∑ j : Fin β, J_ξ z.1 (z.2 j) - J z.1).toEuclideanLin (v z.1)‖
  have hΦ_meas : Measurable Φ := by
    rw [show Φ = fun z ↦ Real.sqrt (∑ i : I, (∑ k : I,
        ((β : ℝ)⁻¹ * ∑ j : Fin β, J_ξ z.1 (z.2 j) i k - J z.1 i k) *
          (v z.1).ofLp k) ^ 2) from by
      ext z; dsimp only [Φ]; rw [EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Real.norm_eq_abs, sq_abs]; congr 1
      change ∑ k : I, (((β : ℝ)⁻¹ • ∑ j : Fin β, J_ξ z.1 (z.2 j) - J z.1) i k) *
        (v z.1).ofLp k = _
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦
      (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).pow_const 2).sqrt
    exact (((Finset.measurable_sum Finset.univ fun j _ ↦
      (hJξ.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).eval_matrix
        (i := i) (j := k)).const_mul (β : ℝ)⁻¹).sub
      ((hJ.comp measurable_fst).eval_matrix (i := i) (j := k))).mul
      (measurable_coord_of_euclidean (hv.comp measurable_fst) k)
  have hSlice_int (a : EuclideanSpace ℝ I) : Integrable (fun ω ↦ Φ (a, Y ω)) P := by
    have hj_L2 (j : Fin β) :
        MemLp (fun ω ↦ (J_ξ a (ζ j ω) - J a).toEuclideanLin (v a)) 2 P := by
      simp_rw [sub_toEuclideanLin_apply]
      exact ((hL2 a j).continuousLinearMap_comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ I) (v a))).sub (memLp_const _)
    have hsum_L2 :
        MemLp (fun ω ↦ (batchHessAvg J_ξ ζ a ω - J a).toEuclideanLin (v a)) 2 P := by
      simp_rw [batchHessAvg_sub_toEuclideanLin hβ J_ξ (J a) ζ a (v a)]
      exact (memLp_finset_sum_two Finset.univ fun j _ ↦ hj_L2 j).const_smul (β : ℝ)⁻¹
    exact (hsum_L2.integrable one_le_two).norm
  have hSlice_le (a : EuclideanSpace ℝ I) : ∫ ω, Φ (a, Y ω) ∂P ≤ (σ / Real.sqrt β) * ‖v a‖ :=
    batchHessAvg_opNorm_vec_variance_bound hβ J_ξ J ζ a (v a) hσ hζ
      (fun _ ↦ ((continuous_id : Continuous (Matrix.of : (I → I → ℝ) → Matrix I I ℝ))
        |>.comp_stronglyMeasurable (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun k ↦
          (hJξ.comp (measurable_const.prodMk measurable_id)).eval_matrix
            (i := i) (j := k)).stronglyMeasurable).aestronglyMeasurable)
      hIndep_batch (hL2 a) (hunbiased a) (hvar a)
  obtain ⟨hInt, hOuter_int, hEq⟩ := indepFun_integrable_and_integral_eq (Φ := Φ)
    (bound := fun z ↦ (σ / Real.sqrt β) * ‖v z‖) hIndep_step hx hY
    hΦ_meas.stronglyMeasurable
    ((stronglyMeasurable_euclidean_of_measurable hv).norm.const_mul _)
    (hv_int.norm.const_mul _) hSlice_int (fun a ↦ (integral_congr_ae (Eventually.of_forall fun _ ↦
      Real.norm_of_nonneg (norm_nonneg _))).trans_le (hSlice_le a))
  refine ⟨hInt.congr (Eventually.of_forall fun _ ↦ rfl), ?_⟩
  rw [show ∫ ω, ‖(batchHessAvg J_ξ ζ (xCur ω) ω - J (xCur ω)).toEuclideanLin (v (xCur ω))‖ ∂P =
    ∫ ω, Φ (xCur ω, Y ω) ∂P from rfl, hEq, ← integral_const_mul]
  exact integral_mono hOuter_int (hv_int.norm.const_mul _) fun ω ↦ hSlice_le (xCur ω)

/-- Random-iterate operator-norm Hessian mini-batch variance bound
`(σ / √β) * ∫ ω, ‖xCur ω - xStar‖ ∂P` when the current iterate `xCur` is independent of the fresh
Hessian sample batch `fun ω j ↦ ζ j ω`. -/
theorem batchHessAvg_random_opNorm_variance_bound {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ}
    (hβ : 0 < β) (J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (ζ : Fin β → Ω → Ξ) (xCur : Ω → EuclideanSpace ℝ I)
    (xStar : EuclideanSpace ℝ I) {σ : ℝ} (hσ : 0 ≤ σ) (hJξ : Measurable (uncurry J_ξ))
    (hJ : Measurable J) (hx : Integrable (fun ω ↦ xCur ω - xStar) P)
    (hζ : ∀ j, AEMeasurable (ζ j) P) (hIndep_step : xCur ⟂ᵢ[P] (fun ω j ↦ ζ j ω))
    (hIndep_batch : Pairwise fun i j ↦ ζ i ⟂ᵢ[P] ζ j)
    (hL2 : ∀ x j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω))) 2 P)
    (hunbiased : ∀ x j,
      ∫ ω, (J_ξ x (ζ j ω)).toEuclideanLin (x - xStar) ∂P = (J x).toEuclideanLin (x - xStar))
    (hvar : ∀ x j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)‖ ^ 2 ∂P ≤ σ ^ 2) :
    Integrable (fun ω ↦
        ‖(batchHessAvg J_ξ ζ (xCur ω) ω - J (xCur ω)).toEuclideanLin (xCur ω - xStar)‖) P ∧
      ∫ ω, ‖(batchHessAvg J_ξ ζ (xCur ω) ω - J (xCur ω)).toEuclideanLin (xCur ω - xStar)‖ ∂P ≤
        (σ / Real.sqrt β) * ∫ ω, ‖xCur ω - xStar‖ ∂P := by
  have hx_meas : AEMeasurable xCur P := by
    have h := aemeasurable_of_aestronglyMeasurable_euclidean
      (hx.aestronglyMeasurable.add (aestronglyMeasurable_const (b := xStar)))
    rwa [show ((fun ω ↦ xCur ω - xStar) + fun _ ↦ xStar) = xCur from
      funext fun ω ↦ sub_add_cancel (xCur ω) xStar] at h
  exact batchHessAvg_random_opNorm_vecField_variance_bound hβ J_ξ J ζ xCur (fun z ↦ z - xStar)
    hσ hJξ hJ (measurable_euclidean_sub measurable_id measurable_const) hx_meas hx hζ hIndep_step
    hIndep_batch hL2 hunbiased hvar

/-! ### 3. Loewner Order Matrix Spectral Bounds -/

private lemma measurable_matrix_inv {I : Type*} [Fintype I] [DecidableEq I] :
    Measurable (fun M : Matrix I I ℝ ↦ M⁻¹) := by
  rw [show (fun M : Matrix I I ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma inner_posSemidef_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ I) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hM).2 v.ofLp
  rwa [show ⟪v, M.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) from by
    simpa [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M v v]

private lemma eigenvalues_ge_of_smul_one_le {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {μ_β : ℝ} (hSymm : H.IsSymm) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (j : I) :
    μ_β ≤ (Matrix.isHermitian_iff_isSymm.2 hSymm).eigenvalues j := by
  set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis j
  have hnn := inner_posSemidef_nonneg (Matrix.le_iff.1 hLow) b
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    show (1 : Matrix I I ℝ).toEuclideanLin b = b from WithLp.ofLp_injective 2 (by simp),
    hH.toEuclideanLin_eigenvectorBasis j] at hnn
  change 0 ≤ ⟪b, hH.eigenvalues j • b - μ_β • b⟫_ℝ at hnn
  rw [← sub_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 j, one_pow, mul_one] at hnn; linarith

private lemma eigenvalues_le_of_le_smul_one {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {L_β : ℝ} (hSymm : H.IsSymm) (hUpp : H ≤ L_β • (1 : Matrix I I ℝ)) (j : I) :
    (Matrix.isHermitian_iff_isSymm.2 hSymm).eigenvalues j ≤ L_β := by
  set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis j
  have hnn := inner_posSemidef_nonneg (Matrix.le_iff.1 hUpp) b
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    show (1 : Matrix I I ℝ).toEuclideanLin b = b from WithLp.ofLp_injective 2 (by simp),
    hH.toEuclideanLin_eigenvectorBasis j] at hnn
  change 0 ≤ ⟪b, L_β • b - hH.eigenvalues j • b⟫_ℝ at hnn
  rw [← sub_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 j, one_pow, mul_one] at hnn; linarith

private lemma inv_toEuclideanLin_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {μ_β : ℝ} (hSymm : H.IsSymm) (hμ : 0 < μ_β)
    (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (u : EuclideanSpace ℝ I) :
    H⁻¹.toEuclideanLin (H.toEuclideanLin u) = u := by
  have hUnit : IsUnit H := ((Matrix.isHermitian_iff_isSymm.2 hSymm).posDef_iff_eigenvalues_pos.2
    fun j ↦ hμ.trans_le (eigenvalues_ge_of_smul_one_le hSymm hLow j)).isUnit
  exact WithLp.ofLp_injective 2 <| by
    change H⁻¹ *ᵥ (H *ᵥ u.ofLp) = u.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H (H.isUnit_iff_isUnit_det.1 hUnit),
      Matrix.one_mulVec]

private lemma spectral_inv_identities {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {μ_β : ℝ} (hSymm : H.IsSymm) (hμ : 0 < μ_β)
    (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (u : EuclideanSpace ℝ I) :
    let hH := Matrix.isHermitian_iff_isSymm.2 hSymm; let b := hH.eigenvectorBasis
    ‖u‖ ^ 2 = ∑ j : I, (b.repr u j) ^ 2 ∧
      ‖H⁻¹.toEuclideanLin u‖ ^ 2 = ∑ j : I, ((hH.eigenvalues j)⁻¹) ^ 2 * (b.repr u j) ^ 2 ∧
      ⟪u, H⁻¹.toEuclideanLin u⟫_ℝ = ∑ j : I, (hH.eigenvalues j)⁻¹ * (b.repr u j) ^ 2 := by
  dsimp only; set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis
  have hu : u = ∑ j : I, (b.repr u j) • b j := (b.sum_repr u).symm
  have hinv_b (j : I) : H⁻¹.toEuclideanLin (b j) = (hH.eigenvalues j)⁻¹ • b j := by
    have hpos : 0 < hH.eigenvalues j := hμ.trans_le (eigenvalues_ge_of_smul_one_le hSymm hLow j)
    have h1 := congrArg H⁻¹.toEuclideanLin (hH.toEuclideanLin_eigenvectorBasis j)
    rw [inv_toEuclideanLin_toEuclideanLin hSymm hμ hLow] at h1
    simpa [map_smul, smul_smul, inv_mul_cancel₀ hpos.ne'] using
      congrArg (fun v ↦ (hH.eigenvalues j)⁻¹ • v) h1.symm
  have hinv_u : H⁻¹.toEuclideanLin u = ∑ j : I, ((hH.eigenvalues j)⁻¹ * b.repr u j) • b j := by
    conv_lhs => rw [hu]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hinv_b j, smul_smul, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← real_inner_self_eq_norm_sq, ← b.sum_repr u]
    rw [b.orthonormal.inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  · rw [← real_inner_self_eq_norm_sq, hinv_u, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  · have hinner : ⟪∑ j : I, (b.repr u j) • b j, H⁻¹.toEuclideanLin u⟫_ℝ =
        ∑ j : I, (hH.eigenvalues j)⁻¹ * (b.repr u j) ^ 2 := by
      rw [hinv_u, b.orthonormal.inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
    rwa [← hu] at hinner

private lemma norm_inv_toEuclideanLin_le_of_smul_one_le {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {μ_β : ℝ} (hSymm : H.IsSymm) (hμ : 0 < μ_β)
    (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (u : EuclideanSpace ℝ I) :
    ‖H⁻¹.toEuclideanLin u‖ ≤ μ_β⁻¹ * ‖u‖ := by
  obtain ⟨hnu, hninv, _⟩ := spectral_inv_identities hSymm hμ hLow u
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.2 hμ.le) (norm_nonneg _))).1 ?_
  rw [hninv, mul_pow, hnu, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlam := eigenvalues_ge_of_smul_one_le hSymm hLow j
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.2 (hμ.trans_le hlam).le) (inv_anti₀ hμ hlam) 2) (sq_nonneg _)

/-! ### 4. Subsampled Exact Newton Global Linear Convergence -/

private lemma strongConvex_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {φ : E → ℝ} {F : E → E} (hμ : 0 < μ) (hStrong : StrongConvexOn univ μ φ)
    (hSmooth : TauCeti.HasLipschitzGrad L φ F) (xStar x : E) :
    2 * μ * (φ x - φ xStar) ≤ ‖F x‖ ^ 2 ∧ -(‖F xStar‖ ^ 2 / (2 * μ)) ≤ φ x - φ xStar ∧
      ‖F x‖ ^ 2 ≤ 2 * ‖F xStar‖ ^ 2 + (8 * L ^ 2 / μ) * ((φ x - φ xStar) + ‖F xStar‖ ^ 2 / μ) := by
  obtain ⟨_, hd, hLip⟩ := TauCeti.hasLipschitzGrad_iff.1 hSmooth
  have hpl : 2 * μ * (φ x - φ xStar) ≤ ‖F x‖ ^ 2 := by
    have hlow := hStrong.add_inner_add_half_le_of_hasFDerivAt (hd x) xStar
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, norm_neg] at hlow
    have hsq : 0 ≤ ‖F x - μ • (x - xStar)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_smul_right,
      mul_pow] at hsq; nlinarith
  have hlow := hStrong.add_inner_add_half_le_of_hasFDerivAt (hd xStar) x
  have hcs : -‖F xStar‖ * ‖x - xStar‖ ≤ ⟪F xStar, x - xStar⟫_ℝ := by
    linarith [abs_real_inner_le_norm (F xStar) (x - xStar), neg_abs_le ⟪F xStar, x - xStar⟫_ℝ]
  have hlb : -(‖F xStar‖ ^ 2 / (2 * μ)) ≤ φ x - φ xStar := by
    have hnn := div_nonneg (by nlinarith [sq_nonneg (μ * ‖x - xStar‖ - ‖F xStar‖)] :
      0 ≤ 2 * μ * (φ x - φ xStar) + ‖F xStar‖ ^ 2) (by positivity : 0 ≤ 2 * μ)
    linarith [show (2 * μ * (φ x - φ xStar) + ‖F xStar‖ ^ 2) / (2 * μ) =
      (φ x - φ xStar) + ‖F xStar‖ ^ 2 / (2 * μ) by have := hμ.ne'; field_simp]
  refine ⟨hpl, hlb, ?_⟩
  have hdist_sq : ‖x - xStar‖ ^ 2 ≤ (4 / μ) * ((φ x - φ xStar) + ‖F xStar‖ ^ 2 / μ) := by
    have hdiv := div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg (μ * ‖x - xStar‖ - 2 * ‖F xStar‖)] :
        μ ^ 2 * ‖x - xStar‖ ^ 2 ≤ 4 * μ * (φ x - φ xStar) + 4 * ‖F xStar‖ ^ 2) (sq_nonneg μ)
    rwa [show μ ^ 2 * ‖x - xStar‖ ^ 2 / μ ^ 2 = ‖x - xStar‖ ^ 2 by have := hμ.ne'; field_simp,
      show (4 * μ * (φ x - φ xStar) + 4 * ‖F xStar‖ ^ 2) / μ ^ 2 =
        (4 / μ) * ((φ x - φ xStar) + ‖F xStar‖ ^ 2 / μ) by have := hμ.ne'; field_simp] at hdiv
  have hF_tri : ‖F x‖ ≤ ‖F xStar‖ + L * ‖x - xStar‖ := by
    have h1 := norm_add_le (F xStar) (F x - F xStar)
    rw [add_sub_cancel] at h1; linarith [hLip x xStar]
  have hF_sq : ‖F x‖ ^ 2 ≤ 2 * ‖F xStar‖ ^ 2 + 2 * L ^ 2 * ‖x - xStar‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hF_tri 2, sq_nonneg (‖F xStar‖ - L * ‖x - xStar‖)]
  have hscaled := mul_le_mul_of_nonneg_left hdist_sq (by positivity : 0 ≤ 2 * L ^ 2)
  linarith [show (2 * L ^ 2) * ((4 / μ) * ((φ x - φ xStar) + ‖F xStar‖ ^ 2 / μ)) =
    (8 * L ^ 2 / μ) * ((φ x - φ xStar) + ‖F xStar‖ ^ 2 / μ) by ring]

private lemma subsampleNewton_pointwise_suboptimality_le {I : Type*} [Fintype I] [DecidableEq I]
    {φ : EuclideanSpace ℝ I → ℝ} {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {xStar x : EuclideanSpace ℝ I} {μ L μ_β L_β : ℝ} {H : Matrix I I ℝ} {g : EuclideanSpace ℝ I}
    (hμ : 0 < μ) (hL : 0 < L) (hμβ : 0 < μ_β) (hLβ : μ_β ≤ L_β)
    (hStrong : StrongConvexOn univ μ φ) (hSmooth : TauCeti.HasLipschitzGrad L φ F)
    (hSymm : H.IsSymm) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (hUpp : H ≤ L_β • (1 : Matrix I I ℝ)) :
    let s := μ_β / L
    let u := (-s) • H⁻¹.toEuclideanLin (F x) +
      (L * s ^ 2) • H⁻¹.toEuclideanLin (H⁻¹.toEuclideanLin (F x))
    φ (subsampleNewtonStep x s H g) - φ xStar ≤
      ((1 - μ * μ_β / (L * L_β)) * (φ x - φ xStar) + ⟪u, g - F x⟫_ℝ) +
        (1 / (2 * L)) * ‖g - F x‖ ^ 2 := by
  dsimp only; have hLβ_pos : 0 < L_β := hμβ.trans_le hLβ
  set s : ℝ := μ_β / L; have hs_pos : 0 < s := div_pos hμβ hL
  set e := g - F x; set dDet := H⁻¹.toEuclideanLin (F x); set dNoise := H⁻¹.toEuclideanLin e
  set u := (-s) • dDet + (L * s ^ 2) • H⁻¹.toEuclideanLin dDet
  have hInvSymm (w : EuclideanSpace ℝ I) : ⟪H⁻¹.toEuclideanLin w, e⟫_ℝ = ⟪w, dNoise⟫_ℝ := by
    have hIS : (H⁻¹).IsSymm := by ext i j; simp [Matrix.inv_def, hSymm.adjugate.apply i j]
    have ha := Matrix.inner_toEuclideanCLM (H⁻¹) e w
    have hb := Matrix.inner_toEuclideanCLM (H⁻¹) w e
    rw [Matrix.toEuclideanCLM_apply] at ha hb
    rw [real_inner_comm, ha, hb, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hIS.eq, dotProduct_comm]
  have hcross_eq : -s * ⟪F x, dNoise⟫_ℝ + L * s ^ 2 * ⟪dDet, dNoise⟫_ℝ = ⟪u, e⟫_ℝ := by
    rw [← hInvSymm (F x), ← hInvSymm dDet]; dsimp only [u]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hstep_diff : subsampleNewtonStep x s H g - x = -(s • (dDet + dNoise)) := by
    rw [subsampleNewtonStep_def, show g = F x + e from (add_sub_cancel _ _).symm, map_add]; abel
  have hdesc := hSmooth.apply_le_add_inner_add_div_norm_sq x (subsampleNewtonStep x s H g)
  rw [hstep_diff, inner_neg_right, real_inner_smul_right, inner_add_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hs_pos.le, mul_pow, norm_add_sq_real] at hdesc
  rw [show φ x + -(s * (⟪F x, dDet⟫_ℝ + ⟪F x, dNoise⟫_ℝ)) +
      L / 2 * (s ^ 2 * (‖dDet‖ ^ 2 + 2 * ⟪dDet, dNoise⟫_ℝ + ‖dNoise‖ ^ 2)) =
    φ x - s * ⟪F x, dDet⟫_ℝ + L / 2 * (s ^ 2 * ‖dDet‖ ^ 2) +
      (-s * ⟪F x, dNoise⟫_ℝ + L * s ^ 2 * ⟪dDet, dNoise⟫_ℝ) +
      L / 2 * (s ^ 2 * ‖dNoise‖ ^ 2) by ring, hcross_eq] at hdesc
  obtain ⟨hnu, hninv, hinner⟩ := spectral_inv_identities hSymm hμβ hLow (F x)
  have hdDet_sq : ‖dDet‖ ^ 2 ≤ μ_β⁻¹ * ⟪F x, dDet⟫_ℝ := by
    rw [hninv, hinner, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlam := eigenvalues_ge_of_smul_one_le hSymm hLow j
    have hsq : (((Matrix.isHermitian_iff_isSymm.2 hSymm).eigenvalues j)⁻¹) ^ 2 ≤
        μ_β⁻¹ * ((Matrix.isHermitian_iff_isSymm.2 hSymm).eigenvalues j)⁻¹ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hμβ hlam) (inv_nonneg.2 (hμβ.trans_le hlam).le)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hinner_low : L_β⁻¹ * ‖F x‖ ^ 2 ≤ ⟪F x, dDet⟫_ℝ := by
    rw [hnu, hinner, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (inv_anti₀ (hμβ.trans_le (eigenvalues_ge_of_smul_one_le hSymm hLow j))
        (eigenvalues_le_of_le_smul_one hSymm hUpp j)) (sq_nonneg _)
  have h1 : L / 2 * (s ^ 2 * ‖dDet‖ ^ 2) ≤ (μ_β / (2 * L)) * ⟪F x, dDet⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left hdDet_sq (by positivity : 0 ≤ L / 2 * s ^ 2)
    have hid : (L / 2 * s ^ 2) * (μ_β⁻¹ * ⟪F x, dDet⟫_ℝ) = (μ_β / (2 * L)) * ⟪F x, dDet⟫_ℝ := by
      dsimp only [s]; have := hL.ne'; have := hμβ.ne'; field_simp
    linarith
  have h3 : (μ * μ_β / (L * L_β)) * (φ x - φ xStar) ≤ (μ_β / (2 * L)) * ⟪F x, dDet⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (strongConvex_bounds hμ hStrong hSmooth xStar x).1 (inv_nonneg.2 hLβ_pos.le)).trans
      hinner_low) (by positivity : 0 ≤ μ_β / (2 * L))
    linarith [show (μ_β / (2 * L)) * (L_β⁻¹ * (2 * μ * (φ x - φ xStar))) =
      (μ * μ_β / (L * L_β)) * (φ x - φ xStar) by have := hL.ne'; have := hLβ_pos.ne'; field_simp]
  have hnoise_scaled : L / 2 * (s ^ 2 * ‖dNoise‖ ^ 2) ≤ (1 / (2 * L)) * ‖e‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_inv_toEuclideanLin_le_of_smul_one_le hSymm hμβ hLow e) 2).trans_eq (mul_pow _ _ _))
      (by positivity : 0 ≤ L / 2 * s ^ 2)
    have hid : (L / 2 * s ^ 2) * ((μ_β⁻¹) ^ 2 * ‖e‖ ^ 2) = (1 / (2 * L)) * ‖e‖ ^ 2 := by
      dsimp only [s]; have := hL.ne'; have := hμβ.ne'; field_simp
    linarith
  have h2 : -s * ⟪F x, dDet⟫_ℝ + (μ_β / (2 * L)) * ⟪F x, dDet⟫_ℝ =
      -(μ_β / (2 * L)) * ⟪F x, dDet⟫_ℝ := by dsimp only [s]; ring
  linarith [show φ x - φ xStar = (1 - μ * μ_β / (L * L_β)) * (φ x - φ xStar) +
    (μ * μ_β / (L * L_β)) * (φ x - φ xStar) by ring]

private lemma measurable_inv_mulVec {I : Type*} [Fintype I] [DecidableEq I] :
    Measurable (fun p : Matrix I I ℝ × EuclideanSpace ℝ I ↦ p.1⁻¹.toEuclideanLin p.2) :=
  measurable_euclidean_of_coord fun i ↦ by
    rw [show (fun p : Matrix I I ℝ × EuclideanSpace ℝ I ↦ (p.1⁻¹.toEuclideanLin p.2).ofLp i) =
      fun p ↦ ∑ k : I, p.1⁻¹ i k * p.2.ofLp k from
        funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_matrix_inv.comp measurable_fst).eval_matrix (i := i) (j := k)).mul
        (measurable_coord_of_euclidean measurable_snd k)

private lemma aemeasurable_subsampleNewtonStep {I Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ω] {P : Measure Ω} (s : ℝ) {x g : Ω → EuclideanSpace ℝ I}
    {H : Ω → Matrix I I ℝ} (hx : AEMeasurable x P) (hH : AEMeasurable H P)
    (hg : AEMeasurable g P) : AEMeasurable (fun ω ↦ subsampleNewtonStep (x ω) s (H ω) (g ω)) P :=
  aemeasurable_euclidean_of_coord fun i ↦ by
    have hx_i := (measurable_coord_of_euclidean measurable_id i).comp_aemeasurable hx
    have hv_i : AEMeasurable (fun ω ↦ ∑ k : I, (H ω)⁻¹ i k * (g ω).ofLp k) P :=
      (Finset.aemeasurable_sum Finset.univ fun k _ ↦
        ((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable
          (measurable_matrix_inv.comp_aemeasurable hH)).mul
          ((measurable_coord_of_euclidean measurable_id k).comp_aemeasurable hg)).congr
        (Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])
    exact (hx_i.sub (hv_i.const_mul s)).congr (Eventually.of_forall fun ω ↦ by
      simp [subsampleNewtonStep_def, Matrix.mulVec, dotProduct])

/-- One-step expected suboptimality recurrence for Subsampled Exact Newton with step size
`s = μ_β / L` and mini-batch gradient `batchGradAvg F_ξ ξ (xCur ω) ω`, deriving cross-term
vanishing, mini-batch variance `C^2 / b`, and next-iterate integrability from fresh-batch
independence and covariance-trace bound `C^2`. -/
theorem subsampleNewton_expected_suboptimality_step {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : EuclideanSpace ℝ I → ℝ} {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I} {xStar : EuclideanSpace ℝ I}
    {μ L μ_β L_β C : ℝ} {b : ℕ} {xCur : Ω → EuclideanSpace ℝ I} {H : Ω → Matrix I I ℝ}
    {ξ : Fin b → Ω → Ξ} (hμ : 0 < μ) (hL : 0 < L) (hμβ : 0 < μ_β) (hLβ : μ_β ≤ L_β)
    (hb : 0 < b) (hStrong : StrongConvexOn univ μ φ) (hSmooth : TauCeti.HasLipschitzGrad L φ F)
    (hH_symm : ∀ ω, (H ω).IsSymm) (hH_low : ∀ ω, μ_β • (1 : Matrix I I ℝ) ≤ H ω)
    (hH_upp : ∀ ω, H ω ≤ L_β • (1 : Matrix I I ℝ)) (hFξ_meas : Measurable (uncurry F_ξ))
    (hx_meas : AEMeasurable xCur P) (hH_meas : AEMeasurable H P)
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P)
    (hIndep_step : (fun ω ↦ (xCur ω, H ω)) ⟂ᵢ[P] (fun ω j ↦ ξ j ω))
    (hIndep_batch : Pairwise fun j₁ j₂ ↦ ξ j₁ ⟂ᵢ[P] ξ j₂)
    (hGrad_L2 : ∀ z j, MemLp (fun ω ↦ F_ξ z (ξ j ω)) 2 P)
    (hUnbiased : ∀ z j, ∫ ω, F_ξ z (ξ j ω) ∂P = F z)
    (hCov : ∀ z j, (TauCeti.covMatrix (P.map (fun ω ↦ F_ξ z (ξ j ω)))).trace ≤ C ^ 2)
    (hInt_cur : Integrable (fun ω ↦ φ (xCur ω) - φ xStar) P) :
    let xNext := fun ω ↦
      subsampleNewtonStep (xCur ω) (μ_β / L) (H ω) (batchGradAvg F_ξ ξ (xCur ω) ω)
    AEMeasurable xNext P ∧ Integrable (fun ω ↦ φ (xNext ω) - φ xStar) P ∧
      ∫ ω, (φ (xNext ω) - φ xStar) ∂P ≤
        (1 - μ * μ_β / (L * L_β)) * (∫ ω, (φ (xCur ω) - φ xStar) ∂P) + C ^ 2 / (2 * L * b) := by
  dsimp only; obtain ⟨hL0, hd, hLip⟩ := TauCeti.hasLipschitzGrad_iff.1 hSmooth
  have hφ_cont : Continuous φ := Differentiable.continuous fun x ↦ (hd x).differentiableAt
  have hF_cont : Continuous F := Metric.continuous_iff.2 fun x ε hε ↦
    ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      have h2 := mul_le_mul_of_nonneg_right (by linarith : L ≤ L + 1) (norm_nonneg (y - x))
      have h3 := (mul_lt_mul_of_pos_left hy (by linarith : 0 < L + 1)).trans_eq
        (mul_div_cancel₀ ε (by linarith))
      linarith [hLip y x]⟩
  set s : ℝ := μ_β / L; set g : Ω → EuclideanSpace ℝ I := fun ω ↦ batchGradAvg F_ξ ξ (xCur ω) ω
  set xNext : Ω → EuclideanSpace ℝ I := fun ω ↦ subsampleNewtonStep (xCur ω) s (H ω) (g ω)
  have hF_meas : Measurable F := by
    have hg := (EuclideanSpace.equiv I ℝ).continuous.comp
      (hF_cont.comp (EuclideanSpace.equiv I ℝ).symm.continuous)
    exact (measurable_euclidean_of_coord fun i ↦ ((continuous_apply i).comp hg).measurable).comp
      (WithLp.measurable_ofLp 2 (I → ℝ))
  have hg_meas : AEMeasurable g P := aemeasurable_euclidean_of_coord fun i ↦
    ((Finset.aemeasurable_sum Finset.univ fun j _ ↦
      (measurable_coord_of_euclidean hFξ_meas i).comp_aemeasurable
        (hx_meas.prodMk (hξ_meas j))).const_mul (b : ℝ)⁻¹).congr
      (Eventually.of_forall fun _ ↦ by simp [g, batchGradAvg_def])
  have hxNext_meas := aemeasurable_subsampleNewtonStep s hx_meas hH_meas hg_meas
  set d1 : EuclideanSpace ℝ I × Matrix I I ℝ → EuclideanSpace ℝ I := fun p ↦
    p.2⁻¹.toEuclideanLin (F p.1)
  set d2 : EuclideanSpace ℝ I × Matrix I I ℝ → EuclideanSpace ℝ I := fun p ↦
    p.2⁻¹.toEuclideanLin (d1 p)
  set ψ : EuclideanSpace ℝ I × Matrix I I ℝ → EuclideanSpace ℝ I := fun p ↦
    (-s) • d1 p + (L * s ^ 2) • d2 p
  have hd1_meas : Measurable d1 := fun {t} ht ↦
    (measurable_inv_mulVec.comp (measurable_snd.prodMk (hF_meas.comp measurable_fst))) ht
  have hd2_meas : Measurable d2 := fun {t} ht ↦
    (measurable_inv_mulVec.comp (measurable_snd.prodMk hd1_meas)) ht
  have hψ_meas : Measurable ψ := measurable_euclidean_of_coord fun i ↦ by
    have h := ((measurable_coord_of_euclidean hd1_meas i).const_mul (-s)).add
      ((measurable_coord_of_euclidean hd2_meas i).const_mul (L * s ^ 2))
    rwa [show ((fun p ↦ (-s) * (d1 p).ofLp i) + fun p ↦ (L * s ^ 2) * (d2 p).ofLp i) =
      fun p ↦ (ψ p).ofLp i from funext fun _ ↦ by simp [ψ]] at h
  set u : Ω → EuclideanSpace ℝ I := fun ω ↦ ψ (xCur ω, H ω)
  have hF_L2 : MemLp (fun ω ↦ F (xCur ω)) 2 P := by
    have hF_asm : AEStronglyMeasurable (fun ω ↦ F (xCur ω)) P :=
      ((stronglyMeasurable_euclidean_of_measurable hF_meas).aestronglyMeasurable.comp_aemeasurable
        hx_meas).congr (Eventually.of_forall fun _ ↦ rfl)
    exact (memLp_two_iff_integrable_sq_norm hF_asm).2
      (((integrable_const (2 * ‖F xStar‖ ^ 2)).add
        ((hInt_cur.add (integrable_const (‖F xStar‖ ^ 2 / μ))).const_mul (8 * L ^ 2 / μ))).mono'
        ((continuous_pow 2).comp continuous_norm |>.comp_aestronglyMeasurable hF_asm)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (strongConvex_bounds hμ hStrong hSmooth xStar (xCur ω)).2.2))
  have hu_int : Integrable u P := by
    have hu_asm : AEStronglyMeasurable u P :=
      ((stronglyMeasurable_euclidean_of_measurable hψ_meas).aestronglyMeasurable.comp_aemeasurable
        (hx_meas.prodMk hH_meas)).congr (Eventually.of_forall fun _ ↦ rfl)
    refine ((hF_L2.integrable one_le_two).norm.const_mul
      (|s| * μ_β⁻¹ + L * s ^ 2 * (μ_β⁻¹) ^ 2)).mono' hu_asm (Eventually.of_forall fun ω ↦ ?_)
    have hd1 := norm_inv_toEuclideanLin_le_of_smul_one_le (hH_symm ω) hμβ (hH_low ω) (F (xCur ω))
    have hd2 := (norm_inv_toEuclideanLin_le_of_smul_one_le (hH_symm ω) hμβ (hH_low ω)
      ((H ω)⁻¹.toEuclideanLin (F (xCur ω)))).trans
      (mul_le_mul_of_nonneg_left hd1 (inv_nonneg.2 hμβ.le))
    have htri := norm_add_le ((-s) • (H ω)⁻¹.toEuclideanLin (F (xCur ω)))
      ((L * s ^ 2) • (H ω)⁻¹.toEuclideanLin ((H ω)⁻¹.toEuclideanLin (F (xCur ω))))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ L * s ^ 2)] at htri
    dsimp only [u, ψ, d1, d2]
    nlinarith [abs_nonneg s, mul_le_mul_of_nonneg_left hd1 (abs_nonneg s),
      mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ L * s ^ 2)]
  obtain ⟨hNoise_L2, hVar_abs, _⟩ := batchGradAvg_random_variance_bound hb F_ξ F ξ xCur
    (abs_nonneg C) hFξ_meas hF_meas hx_meas hξ_meas (hIndep_step.comp measurable_fst measurable_id)
    hIndep_batch hGrad_L2 hUnbiased (fun z j ↦ by simpa only [sq_abs] using hCov z j)
  have hVar : ∫ ω, ‖g ω - F (xCur ω)‖ ^ 2 ∂P ≤ C ^ 2 / b := by simpa only [sq_abs] using hVar_abs
  obtain ⟨hCross_int, hCross_zero⟩ := batchGradAvg_random_inner_eq_zero hb F_ξ F ξ xCur u
    hFξ_meas hF_meas hx_meas hu_int hξ_meas
    (hIndep_step.comp (measurable_fst.prodMk hψ_meas) measurable_id)
    hIndep_batch hGrad_L2 hUnbiased hCov
  have hpt (ω : Ω) : φ (xNext ω) - φ xStar ≤
      ((1 - μ * μ_β / (L * L_β)) * (φ (xCur ω) - φ xStar) + ⟪u ω, g ω - F (xCur ω)⟫_ℝ) +
        (1 / (2 * L)) * ‖g ω - F (xCur ω)‖ ^ 2 :=
    subsampleNewton_pointwise_suboptimality_le hμ hL hμβ hLβ hStrong hSmooth
      (hH_symm ω) (hH_low ω) (hH_upp ω)
  have hNoise_sq : Integrable (fun ω ↦ ‖g ω - F (xCur ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hNoise_L2.aestronglyMeasurable).1 hNoise_L2
  have hi1 : Integrable (fun ω ↦ (1 - μ * μ_β / (L * L_β)) * (φ (xCur ω) - φ xStar)) P :=
    hInt_cur.const_mul _
  have hi2 : Integrable
      (fun ω ↦ (1 - μ * μ_β / (L * L_β)) * (φ (xCur ω) - φ xStar) + ⟪u ω, g ω - F (xCur ω)⟫_ℝ) P :=
    hi1.add hCross_int
  have hi3 : Integrable (fun ω ↦ (1 / (2 * L)) * ‖g ω - F (xCur ω)‖ ^ 2) P := hNoise_sq.const_mul _
  have hi23 : Integrable (fun ω ↦
      ((1 - μ * μ_β / (L * L_β)) * (φ (xCur ω) - φ xStar) + ⟪u ω, g ω - F (xCur ω)⟫_ℝ) +
        (1 / (2 * L)) * ‖g ω - F (xCur ω)‖ ^ 2) P := hi2.add hi3
  have hInt_next : Integrable (fun ω ↦ φ (xNext ω) - φ xStar) P := by
    have hNext_asm : AEStronglyMeasurable (fun ω ↦ φ (xNext ω) - φ xStar) P :=
      (hφ_cont.measurable.comp_aemeasurable hxNext_meas).aestronglyMeasurable.sub
        aestronglyMeasurable_const
    refine ((integrable_const (‖F xStar‖ ^ 2 / (2 * μ))).add hi23.norm).mono' hNext_asm
      (Eventually.of_forall fun ω ↦ ?_)
    have hlb := (strongConvex_bounds hμ hStrong hSmooth xStar (xNext ω)).2.1
    have hub := (hpt ω).trans (le_abs_self _)
    have hpos_c : 0 ≤ ‖F xStar‖ ^ 2 / (2 * μ) := by positivity
    have hpos_r : 0 ≤ |((1 - μ * μ_β / (L * L_β)) * (φ (xCur ω) - φ xStar) +
        ⟪u ω, g ω - F (xCur ω)⟫_ℝ) + (1 / (2 * L)) * ‖g ω - F (xCur ω)‖ ^ 2| := abs_nonneg _
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; linarith,
      by dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; linarith⟩
  refine ⟨hxNext_meas, hInt_next, ?_⟩
  have hint_le := integral_mono hInt_next hi23 hpt
  rw [integral_add hi2 hi3, integral_add hi1 hCross_int, integral_const_mul, hCross_zero,
    add_zero, integral_const_mul] at hint_le
  have hm := mul_le_mul_of_nonneg_left hVar (by positivity : 0 ≤ 1 / (2 * L))
  linarith [show (1 / (2 * L)) * (C ^ 2 / b) = C ^ 2 / (2 * L * b) by ring]

/-- Global linear convergence of Subsampled Exact Newton with step size `s = μ_β / L`,
geometrically growing gradient batches `(b i : ℝ) ≥ η ^ i` (`1 < η`), and independent unbiased
mini-batch gradients satisfying covariance-trace bound `C^2`. -/
theorem subsampleNewton_global_linear_convergence {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : EuclideanSpace ℝ I → ℝ} {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I} {xStar : EuclideanSpace ℝ I}
    {μ L μ_β L_β C η : ℝ} {b : ℕ → ℕ} {x : ℕ → Ω → EuclideanSpace ℝ I}
    {H : ℕ → Ω → Matrix I I ℝ} {ξ : ∀ i, Fin (b i) → Ω → Ξ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμβ : 0 < μ_β) (hLβ : μ_β ≤ L_β)
    (hη : 1 < η) (hb_geom : ∀ i, η ^ i ≤ (b i : ℝ))
    (hStrong : StrongConvexOn univ μ φ) (hSmooth : TauCeti.HasLipschitzGrad L φ F)
    (hStep : ∀ i ω, x (i + 1) ω =
      subsampleNewtonStep (x i ω) (μ_β / L) (H i ω) (batchGradAvg F_ξ (ξ i) (x i ω) ω))
    (hH_symm : ∀ i ω, (H i ω).IsSymm) (hH_low : ∀ i ω, μ_β • (1 : Matrix I I ℝ) ≤ H i ω)
    (hH_upp : ∀ i ω, H i ω ≤ L_β • (1 : Matrix I I ℝ)) (hFξ_meas : Measurable (uncurry F_ξ))
    (hx₀_meas : AEMeasurable (x 0) P) (hH_meas : ∀ i, AEMeasurable (H i) P)
    (hξ_meas : ∀ i j, AEMeasurable (ξ i j) P)
    (hIndep_step : ∀ i, (fun ω ↦ (x i ω, H i ω)) ⟂ᵢ[P] (fun ω j ↦ ξ i j ω))
    (hIndep_batch : ∀ i, Pairwise fun j₁ j₂ ↦ ξ i j₁ ⟂ᵢ[P] ξ i j₂)
    (hGrad_L2 : ∀ i z j, MemLp (fun ω ↦ F_ξ z (ξ i j ω)) 2 P)
    (hUnbiased : ∀ i z j, ∫ ω, F_ξ z (ξ i j ω) ∂P = F z)
    (hCov : ∀ i z j, (TauCeti.covMatrix (P.map (fun ω ↦ F_ξ z (ξ i j ω)))).trace ≤ C ^ 2)
    (hInt₀ : Integrable (fun ω ↦ φ (x 0 ω) - φ xStar) P) :
    let α := max (∫ ω, (φ (x 0 ω) - φ xStar) ∂P) (C ^ 2 * L_β / (μ * μ_β))
    let τ := max (1 - μ * μ_β / (2 * L * L_β)) (1 / η)
    ∀ k, ∫ ω, (φ (x k ω) - φ xStar) ∂P ≤ α * τ ^ k := by
  dsimp only; set α := max (∫ ω, (φ (x 0 ω) - φ xStar) ∂P) (C ^ 2 * L_β / (μ * μ_β))
  set τ := max (1 - μ * μ_β / (2 * L * L_β)) (1 / η)
  have hL : 0 < L := hμ.trans_le hμL; have hLβ_pos : 0 < L_β := hμβ.trans_le hLβ
  have hη_pos : 0 < η := zero_lt_one.trans hη
  have hb_pos (i : ℕ) : 0 < b i := Nat.cast_pos.1 ((pow_pos hη_pos i).trans_le (hb_geom i))
  have hτ_pos : 0 < τ := (one_div_pos.2 hη_pos).trans_le (le_max_right _ _)
  have hα_nn : 0 ≤ α :=
    (div_nonneg (mul_nonneg (sq_nonneg C) hLβ_pos.le) (mul_pos hμ hμβ).le).trans (le_max_right _ _)
  have hρ_nn : 0 ≤ 1 - μ * μ_β / (L * L_β) :=
    sub_nonneg.2 ((div_le_one (mul_pos hL hLβ_pos)).2 (mul_le_mul hμL hLβ hμβ.le hL.le))
  have hAll (k : ℕ) : AEMeasurable (x k) P ∧ Integrable (fun ω ↦ φ (x k ω) - φ xStar) P ∧
      ∫ ω, (φ (x k ω) - φ xStar) ∂P ≤ α * τ ^ k := by
    induction k with
    | zero => refine ⟨hx₀_meas, hInt₀, ?_⟩; rw [pow_zero, mul_one]; exact le_max_left _ _
    | succ k ih =>
      obtain ⟨hxk_meas, hInt_k, hBound_k⟩ := ih
      obtain ⟨hxNext_meas, hInt_next, hrec⟩ := subsampleNewton_expected_suboptimality_step
        hμ hL hμβ hLβ (hb_pos k) hStrong hSmooth (hH_symm k) (hH_low k) (hH_upp k)
        hFξ_meas hxk_meas (hH_meas k) (hξ_meas k) (hIndep_step k) (hIndep_batch k)
        (hGrad_L2 k) (hUnbiased k) (hCov k) hInt_k
      rw [show x (k + 1) = fun ω ↦
        subsampleNewtonStep (x k ω) (μ_β / L) (H k ω) (batchGradAvg F_ξ (ξ k) (x k ω) ω) from
          funext (hStep k)]
      refine ⟨hxNext_meas, hInt_next, ?_⟩
      have hterm1 := mul_le_mul_of_nonneg_left hBound_k hρ_nn
      have hterm2 : C ^ 2 / (2 * L * b k) ≤ (μ * μ_β / (2 * L * L_β)) * (α * τ ^ k) := by
        have hb_le : C ^ 2 / (2 * L * b k) ≤ (C ^ 2 / (2 * L)) * (1 / η) ^ k :=
          (div_le_div_of_nonneg_left (sq_nonneg C) (mul_pos (by positivity) (pow_pos hη_pos k))
            (mul_le_mul_of_nonneg_left (hb_geom k) (by positivity))).trans_eq
            (by rw [one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv (C ^ 2 / (2 * L))])
        have hC_le : C ^ 2 / (2 * L) ≤ (μ * μ_β / (2 * L * L_β)) * α := by
          have hm := mul_le_mul_of_nonneg_left (le_max_right _ _ : C ^ 2 * L_β / (μ * μ_β) ≤ α)
            (by positivity : 0 ≤ μ * μ_β / (2 * L * L_β))
          rwa [show (μ * μ_β / (2 * L * L_β)) * (C ^ 2 * L_β / (μ * μ_β)) = C ^ 2 / (2 * L) by
            have := hμ.ne'; have := hμβ.ne'; have := hL.ne'; have := hLβ_pos.ne'; field_simp] at hm
        exact hb_le.trans ((mul_le_mul hC_le
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k) (by positivity)
          (by positivity)).trans_eq (by ring))
      have hstep_final : (1 - μ * μ_β / (2 * L * L_β)) * (α * τ ^ k) ≤ α * τ ^ (k + 1) :=
        (mul_le_mul_of_nonneg_right (le_max_left (1 - μ * μ_β / (2 * L * L_β)) (1 / η))
          (mul_nonneg hα_nn (pow_nonneg hτ_pos.le k))).trans_eq (by rw [pow_succ]; ring)
      linarith [show (1 - μ * μ_β / (L * L_β)) * (α * τ ^ k) +
        (μ * μ_β / (2 * L * L_β)) * (α * τ ^ k) =
        (1 - μ * μ_β / (2 * L * L_β)) * (α * τ ^ k) by
          have := hL.ne'; have := hLβ_pos.ne'; field_simp; ring]
  exact fun k ↦ (hAll k).2.2

/-! ### 5. Local Unit-Step Bound for Subsampled Exact Newton -/

/-- Deterministic pointwise error bound for a unit-step (`s = 1`) Subsampled Exact Newton update
under `M`-Lipschitz Jacobian `J` and Loewner lower bound `μ_β • 1 ≤ H`. -/
theorem norm_subsampleNewtonStep_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    {xStar x : EuclideanSpace ℝ I} {M μ_β : ℝ} {H : Matrix I I ℝ} {g : EuclideanSpace ℝ I}
    (hμβ : 0 < μ_β) (hRoot : F xStar = 0)
    (hDeriv : ∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z)
    (hLipJ : ∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ M * ‖y - z‖)
    (hSymm : H.IsSymm) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) :
    ‖subsampleNewtonStep x 1 H g - xStar‖ ≤
      μ_β⁻¹ * (M / 2 * ‖x - xStar‖ ^ 2 + ‖(H - J x).toEuclideanLin (x - xStar)‖ + ‖g - F x‖) := by
  set v := x - xStar
  have htaylor : ‖F x - (J x).toEuclideanLin v‖ ≤ M / 2 * ‖v‖ ^ 2 := by
    set γ : ℝ → EuclideanSpace ℝ I := fun t ↦ F (xStar + t • v) - t • (J x).toEuclideanLin v
    set B : ℝ → ℝ := fun t ↦ (M * ‖v‖ ^ 2 / 2) * (1 - (1 - t) ^ 2)
    have hγ_deriv (t : ℝ) : HasDerivAt γ ((J (xStar + t • v) - J x).toEuclideanLin v) t := by
      have hpath : HasDerivAt (fun s : ℝ ↦ xStar + s • v) v t :=
        (((hasDerivAt_id t).smul_const v).const_add xStar).congr_deriv (by simp)
      have hlin : HasDerivAt (fun s : ℝ ↦ s • (J x).toEuclideanLin v) ((J x).toEuclideanLin v) t :=
        ((hasDerivAt_id t).smul_const ((J x).toEuclideanLin v)).congr_deriv (one_smul _ _)
      exact (((hDeriv (xStar + t • v)).comp_hasDerivAt t hpath).sub hlin).congr_deriv
        (by simp [Matrix.toEuclideanCLM_apply, map_sub])
    have hB_deriv (t : ℝ) : HasDerivAt B (M * ‖v‖ ^ 2 * (1 - t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) * (-1)) t :=
        (h1.pow 2).congr_deriv (by ring)
      exact (((hasDerivAt_const t (1 : ℝ)).sub h2).const_mul (M * ‖v‖ ^ 2 / 2)).congr_deriv
        (by ring)
    have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖(J (xStar + t • v) - J x).toEuclideanLin v‖ ≤ M * ‖v‖ ^ 2 * (1 - t) := fun t ht ↦ by
      have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (J (xStar + t • v) - J x)).le_opNorm v
      rw [Matrix.toEuclideanCLM_apply] at hop
      have hlip := hLipJ (xStar + t • v) x
      have hsub : (xStar + t • v) - x = -((1 - t) • v) := by
        dsimp only [v]; rw [sub_smul, one_smul]; abel
      rw [show ‖(xStar + t • v) - x‖ = (1 - t) * ‖v‖ by
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le)]] at hlip
      exact hop.trans ((mul_le_mul_of_nonneg_right hlip (norm_nonneg v)).trans_eq (by ring))
    have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt) (by simp [γ, B, hRoot]) hB_deriv hbound
      (right_mem_Icc.2 zero_le_one)
    rwa [show γ 1 = F x - (J x).toEuclideanLin v by
        dsimp only [γ, v]; rw [one_smul, one_smul, add_sub_cancel],
      show B 1 = M / 2 * ‖v‖ ^ 2 by dsimp only [B]; ring] at hres
  rw [show subsampleNewtonStep x 1 H g - xStar =
      H⁻¹.toEuclideanLin (H.toEuclideanLin v - g) by
    rw [subsampleNewtonStep_def, one_smul, map_sub,
      inv_toEuclideanLin_toEuclideanLin hSymm hμβ hLow]; dsimp only [v]; abel]
  refine (norm_inv_toEuclideanLin_le_of_smul_one_le hSymm hμβ hLow _).trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hμβ.le))
  rw [show H.toEuclideanLin v - g =
      -(F x - (J x).toEuclideanLin v) + (H - J x).toEuclideanLin v - (g - F x) by
    rw [sub_toEuclideanLin_apply]; abel]
  have h1 := norm_sub_le (-(F x - (J x).toEuclideanLin v) + (H - J x).toEuclideanLin v) (g - F x)
  have h2 := norm_add_le (-(F x - (J x).toEuclideanLin v)) ((H - J x).toEuclideanLin v)
  rw [norm_neg] at h2; linarith

/-- Expected one-step error bound for unit-step (`s = 1`) Subsampled Exact Newton with empirical
mini-batch Hessian `batchHessAvg J_ξ ζ x_n ω` and pairwise independent unbiased mini-batch gradient
`batchGradAvg F_ξ ξ x_n ω` having covariance trace at most `C^2`. -/
theorem subsampleNewton_unit_step_expected_error {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I}
    {J : EuclideanSpace ℝ I → Matrix I I ℝ} {J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ}
    {xStar x_n : EuclideanSpace ℝ I} {M μ_β C : ℝ} {b_n β_n : ℕ}
    {ξ : Fin b_n → Ω → Ξ} {ζ : Fin β_n → Ω → Ξ}
    (hμβ : 0 < μ_β) (hC : 0 ≤ C) (hb : 0 < b_n) (hβ : 0 < β_n) (hRoot : F xStar = 0)
    (hDeriv : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x)
    (hLipJ : ∀ x y, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x - J y)‖ ≤ M * ‖x - y‖)
    (hH_symm : ∀ ω, (batchHessAvg J_ξ ζ x_n ω).IsSymm)
    (hH_low : ∀ ω, μ_β • (1 : Matrix I I ℝ) ≤ batchHessAvg J_ξ ζ x_n ω)
    (hHess_meas : ∀ k, AEMeasurable (fun ω ↦ J_ξ x_n (ζ k ω)) P)
    (hHess_int : ∀ k, Integrable (fun ω ↦ (J_ξ x_n (ζ k ω)).toEuclideanLin (x_n - xStar)) P)
    (hξ : ∀ j, AEMeasurable (ξ j) P) (hFξ : ∀ j, AEStronglyMeasurable (F_ξ x_n) (P.map (ξ j)))
    (hGrad_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[P] ξ j)
    (hGrad_L2 : ∀ j, MemLp (fun ω ↦ F_ξ x_n (ξ j ω)) 2 P)
    (hGrad_unbiased : ∀ j, ∫ ω, F_ξ x_n (ξ j ω) ∂P = F x_n)
    (hGrad_cov : ∀ j, (TauCeti.covMatrix (P.map (fun ω ↦ F_ξ x_n (ξ j ω)))).trace ≤ C ^ 2) :
    Integrable (fun ω ↦
        ‖subsampleNewtonStep x_n 1 (batchHessAvg J_ξ ζ x_n ω) (batchGradAvg F_ξ ξ x_n ω) -
          xStar‖) P ∧
      ∫ ω, ‖subsampleNewtonStep x_n 1 (batchHessAvg J_ξ ζ x_n ω)
          (batchGradAvg F_ξ ξ x_n ω) - xStar‖ ∂P ≤
        (1 / μ_β) * (M / 2 * ‖x_n - xStar‖ ^ 2 +
          (∫ ω, ‖(batchHessAvg J_ξ ζ x_n ω - J x_n).toEuclideanLin (x_n - xStar)‖ ∂P) +
          C / Real.sqrt b_n) := by
  set H_n : Ω → Matrix I I ℝ := fun ω ↦ batchHessAvg J_ξ ζ x_n ω
  set g_n : Ω → EuclideanSpace ℝ I := fun ω ↦ batchGradAvg F_ξ ξ x_n ω
  obtain ⟨hBatch_mem, _, hBatch_L1⟩ := batchGradAvg_variance_bound_of_indepFun hb F_ξ F ξ x_n hC
    hξ hFξ hGrad_indep hGrad_L2 hGrad_unbiased hGrad_cov
  have hBatch_int : Integrable (fun ω ↦ ‖g_n ω - F x_n‖) P :=
    (hBatch_mem.integrable one_le_two).norm
  have hHn_meas : AEMeasurable H_n P := by
    have hentry (i l : I) : AEMeasurable (fun ω ↦ (β_n : ℝ)⁻¹ * ∑ k : Fin β_n,
        J_ξ x_n (ζ k ω) i l) P :=
      ((Finset.aemeasurable_sum Finset.univ fun k _ ↦
        (Matrix.measurable_apply (i := i) (j := l)).comp_aemeasurable
          (hHess_meas k)).const_mul (β_n : ℝ)⁻¹).congr
        (Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])
    exact ((Matrix.measurable_of I I ℝ).comp_aemeasurable
      (aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 (hentry i))).congr
      (Eventually.of_forall fun _ ↦ by ext i l; simp [H_n, batchHessAvg_def, Matrix.sum_apply])
  have hInt_hess : Integrable (fun ω ↦ ‖(H_n ω - J x_n).toEuclideanLin (x_n - xStar)‖) P := by
    have hdiff (ω : Ω) : (H_n ω - J x_n).toEuclideanLin (x_n - xStar) =
        (β_n : ℝ)⁻¹ • ∑ k : Fin β_n,
          ((J_ξ x_n (ζ k ω)).toEuclideanLin (x_n - xStar) - (J x_n).toEuclideanLin (x_n - xStar)) :=
      (batchHessAvg_sub_toEuclideanLin hβ J_ξ (J x_n) ζ x_n (x_n - xStar) ω).trans
        (by simp_rw [sub_toEuclideanLin_apply])
    exact ((integrable_finsetSum Finset.univ fun k _ ↦
      (hHess_int k).sub (integrable_const _)).smul (β_n : ℝ)⁻¹).congr
      (Eventually.of_forall fun ω ↦ (hdiff ω).symm) |>.norm
  have hpt (ω : Ω) : ‖subsampleNewtonStep x_n 1 (H_n ω) (g_n ω) - xStar‖ ≤
      (1 / μ_β) * (M / 2 * ‖x_n - xStar‖ ^ 2 + ‖(H_n ω - J x_n).toEuclideanLin (x_n - xStar)‖ +
        ‖g_n ω - F x_n‖) := by
    rw [one_div]
    exact norm_subsampleNewtonStep_sub_le hμβ hRoot hDeriv hLipJ (hH_symm ω) (hH_low ω)
  have hi1 : Integrable
      (fun ω ↦ M / 2 * ‖x_n - xStar‖ ^ 2 + ‖(H_n ω - J x_n).toEuclideanLin (x_n - xStar)‖) P :=
    (integrable_const _).add hInt_hess
  have hi2 : Integrable (fun ω ↦ M / 2 * ‖x_n - xStar‖ ^ 2 +
      ‖(H_n ω - J x_n).toEuclideanLin (x_n - xStar)‖ + ‖g_n ω - F x_n‖) P := hi1.add hBatch_int
  have hInt_next : Integrable (fun ω ↦ ‖subsampleNewtonStep x_n 1 (H_n ω) (g_n ω) - xStar‖) P := by
    have hg_meas : AEMeasurable g_n P := by
      have h := aemeasurable_of_aestronglyMeasurable_euclidean
        (hBatch_mem.aestronglyMeasurable.add (aestronglyMeasurable_const (b := F x_n)))
      rwa [show ((fun ω ↦ g_n ω - F x_n) + fun _ ↦ F x_n) = g_n from
        funext fun ω ↦ sub_add_cancel (g_n ω) (F x_n)] at h
    have hStep_asm : AEStronglyMeasurable (fun ω ↦ subsampleNewtonStep x_n 1 (H_n ω) (g_n ω)) P :=
      ((stronglyMeasurable_euclidean_of_measurable measurable_id).aestronglyMeasurable
        |>.comp_aemeasurable (aemeasurable_subsampleNewtonStep 1 (aemeasurable_const (b := x_n))
          hHn_meas hg_meas)).congr (Eventually.of_forall fun _ ↦ rfl)
    refine (hi2.const_mul (1 / μ_β)).mono'
      (((hStep_asm.sub (aestronglyMeasurable_const (b := xStar))).congr
        (Eventually.of_forall fun _ ↦ rfl)).norm) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω
  refine ⟨hInt_next, ?_⟩
  have hint := integral_mono hInt_next (hi2.const_mul _) hpt
  rw [integral_const_mul, integral_add hi1 hBatch_int,
    integral_add (integrable_const _) hInt_hess, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hint
  exact hint.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Papers.arxiv_2210_12573
