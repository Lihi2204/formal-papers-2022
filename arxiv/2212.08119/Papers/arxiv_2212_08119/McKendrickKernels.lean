module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.Examples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# McKendrick PDE Scalar Kernels and Generator Identity (`arXiv:2212.08119v1`)

This module derives the explicit scalar Volterra kernel representation of the McKendrick
state-reconstruction operator $\mathcal{T}$ and proves the PIE generator identity
$\mathcal{A} = -\mathcal{T} - I$ for mortality rate $c = -1$.

## Main declarations

- **Scalar $L_2$ and kernel helpers**: `ae_prod_diag_null`, `aesm_coord0`,
  `scalar_lp_coord0_integrable`, `scalar_interval_inner`, `scalar_kernel_slice_integral`,
  `integral_split_at_s`.
- **McKendrick kernels and operators**: `mckendrickQ`, `mckendrickQ_continuous`, `mckendrickKVal`,
  `mckendrickKVal_bound`, `mckendrick_coeFn_piTOp_kVal`, `mckendrick_coeFn_piTOp_split`,
  `mckendrick_piAOp_eq_neg_piTOp_sub_id`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section VII.A: McKendrick population PDE on $[0, 1]$ with birth kernel
    $B_I(s) = [(1 - s)s\;\; 0]$ and mortality rate $c = -1$.
  - Appendix: evaluation of $B_Q$, $\mathcal{T}$, and $\mathcal{A}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-- The diagonal `{z : ℝ × ℝ | z.1 = z.2}` has product measure zero for any atomless
sigma-finite measure on `ℝ`. -/
theorem ae_prod_diag_null (μ : Measure ℝ) [NullSingletonClass μ] [SigmaFinite μ] :
    μ.prod μ {z : ℝ × ℝ | z.1 = z.2} = 0 := by
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hmeas]
  have h0 : ∀ s : ℝ, μ (Prod.mk s ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0 := by
    intro s
    have heq : Prod.mk s ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {s} := by
      ext θ
      simp [eq_comm]
    rw [heq, measure_singleton]
  simp_rw [h0]
  simp

/-- Strong measurability of coordinate `0` evaluation for `v : IntervalL2 0 1 1`. -/
theorem aesm_coord0 (v : IntervalL2 0 1 1) :
    AEStronglyMeasurable (fun s : ℝ ↦ v s 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  simpa only [euclidCoordCLM_apply] using
    (euclidCoordCLM 0).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)

/-- Bochner integrability on `(a, b)` of coordinate `0` of `v : IntervalL2 a b 1`. -/
theorem scalar_lp_coord0_integrable {a b : ℝ} (v : IntervalL2 a b 1) :
    Integrable (fun s : ℝ ↦ v s 0) (volume.restrict (Set.Ioo a b)) := by
  simpa only [euclidCoordCLM_apply] using
    (euclidCoordCLM 0).integrable_comp (IntervalL2.integrableOn_Ioo v)

/-- $L_2$-inner product formula for scalar functions `u, v : IntervalL2 a b 1` when `a ≤ b`. -/
theorem scalar_interval_inner {a b : ℝ} (hab : a ≤ b) (u v : IntervalL2 a b 1) :
    inner ℝ u v = ∫ s in Set.Ioo a b, u s 0 * v s 0 := by
  rw [IntervalL2.inner_eq_intervalIntegral hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [mul_comm]

private lemma split3_010_eq (v : EuclideanSpace ℝ (Fin (nxDim 0 1 0))) :
    v = euclidIncl30 (m₀ := 0) (m₁ := 1) (m₂ := 0) 0 +
      euclidIncl31 (m₀ := 0) (m₂ := 0) v +
      euclidIncl32 (m₀ := 0) (m₁ := 1) 0 := by
  ext i
  fin_cases i
  simp only [map_zero, zero_add, add_zero]
  have hidx : (0 : Fin (0 + 1 + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := rfl
  change v 0 = (euclidIncl31 (m₀ := 0) (m₂ := 0) v) 0
  conv_rhs => rw [hidx, ← euclidProj31_apply, euclidProj31_euclidIncl31]

private lemma split3_10_eq (w : EuclideanSpace ℝ (Fin (nsDim 1 0))) :
    w = euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0) w +
      euclidIncl31 (m₀ := 1) (m₁ := 0) (m₂ := 0) 0 +
      euclidIncl32 (m₀ := 1) (m₁ := 0) (m₂ := 0) 0 := by
  ext i
  fin_cases i
  simp only [map_zero, add_zero]
  exact (euclidIncl30_zero_apply w).symm

private lemma liftU1_010_apply (v : EuclideanSpace ℝ (Fin (nxDim 0 1 0))) :
    matrixToEuclideanCLM (liftU1Matrix 0 1 0) v =
      euclidInclRight (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0) v) := by
  have hv := split3_010_eq v
  conv_lhs =>
    rw [hv, euclidIncl30_def, euclidIncl31_def, euclidIncl32_def, ← map_add,
      liftU1Matrix_def, matrixToEuclideanCLM_block2x1_apply,
      matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block2x2_apply,
      matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block2x2_apply]
  simp only [map_zero, zero_apply, matrixToEuclideanCLM_one_apply, zero_add, add_zero]
  rw [← euclidIncl30_def]

private lemma shiftQ_010_apply (τ : ℝ) (v : EuclideanSpace ℝ (Fin (nxDim 0 1 0))) :
    matrixToEuclideanCLM (shiftQMatrix 0 1 0 τ) v =
      euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0) v +
        euclidIncl31 (m₀ := 1) (m₁ := 0) (m₂ := 0) 0 +
        euclidIncl32 (m₀ := 1) (m₁ := 0) (m₂ := 0) 0 := by
  conv_lhs => rw [split3_010_eq v]
  rw [shiftQ_apply_split3]
  simp only [smul_zero, map_zero]

private lemma injectState_projState_010_apply (w : EuclideanSpace ℝ (Fin (nsDim 1 0))) :
    matrixToEuclideanCLM (injectStateMatrix 0 1 0 * projStateMatrix 1 0) w =
      euclidIncl31 (m₀ := 0) (m₂ := 0) w := by
  have hM : injectStateMatrix 0 1 0 * projStateMatrix 1 0 =
      (1 : Matrix (Fin (nxDim 0 1 0)) (Fin (nsDim 1 0)) ℝ) := by
    have hi0 : ∀ i : Fin (nxDim 0 1 0), i = 0 := fun i ↦ by fin_cases i; rfl
    have hj0 : ∀ j : Fin (nsDim 1 0), j = 0 := fun j ↦ by fin_cases j; rfl
    have hk0 : ∀ k : Fin (1 + 0), k = 0 := fun k ↦ by fin_cases k; rfl
    ext i j
    rw [hi0 i, hj0 j, Matrix.mul_apply,
      Finset.sum_eq_single (0 : Fin (1 + 0)) (fun k _ hk ↦ absurd (hk0 k) hk)
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
    have hA : injectStateMatrix 0 1 0 0 0 = 1 := by
      change injectStateMatrix 0 1 0
        (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr (0 : Fin 1))))) 0 = 1
      simp only [injectStateMatrix_def, block2x2_def, block2x1_def, block1x2_def, Matrix.of_apply,
        Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      have h01 : (0 : Fin (1 + 0)) = 0 := rfl
      rw [h01]
      change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1
      simp
    have hB : projStateMatrix 1 0 0 0 = 1 := by
      change projStateMatrix 1 0 (finSumFinEquiv (Sum.inl (0 : Fin 1)))
        (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl (0 : Fin 1))))) = 1
      simp only [projStateMatrix_def, block1x2_def, Matrix.of_apply, Equiv.symm_apply_apply,
        Sum.elim_inl]
      have h10 : ∀ x : Fin (1 + 0), x = finSumFinEquiv (Sum.inl (0 : Fin 1)) := fun x ↦ by
        fin_cases x; rfl
      rw [h10 (finSumFinEquiv (Sum.inl 0)), Matrix.one_apply_eq]
    rw [hA, hB, mul_one]
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1
    simp
  rw [hM, matrixToEuclideanCLM_one_apply]
  ext i
  fin_cases i
  have hidx : (0 : Fin (0 + 1 + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := rfl
  change w 0 = (euclidIncl31 (m₀ := 0) (m₂ := 0) w) 0
  conv_rhs => rw [hidx, ← euclidProj31_apply, euclidProj31_euclidIncl31]

private lemma fin1_eq_coord0_smul_euclid (v : EuclideanSpace ℝ (Fin 1)) :
    v = (v 0) • EuclideanSpace.single (0 : Fin 1) 1 := by
  ext i
  fin_cases i
  simp

/-- Scalar polynomial $Q(\theta) = (1 - 3\theta^2 + 2\theta^3)/5$ determining the boundary kernel
$B_Q(\theta)$ of the McKendrick population PDE. -/
def mckendrickQ (θ : ℝ) : ℝ :=
  (1 - 3 * θ ^ 2 + 2 * θ ^ 3) / 5

/-- Unfolding identity for `mckendrickQ`. -/
theorem mckendrickQ_def (θ : ℝ) :
    mckendrickQ θ = (1 - 3 * θ ^ 2 + 2 * θ ^ 3) / 5 := by
  unfold mckendrickQ
  rfl

/-- Continuity of `mckendrickQ`. -/
theorem mckendrickQ_continuous : Continuous mckendrickQ := by
  unfold mckendrickQ
  fun_prop

private lemma mckendrick_boundaryTCLM_eq :
    boundaryTCLM mckendrickBoundaryParams =
      (5 / 6 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  apply ContinuousLinearMap.ext
  intro v
  have hv := fin1_eq_coord0_smul_euclid v
  conv_lhs => rw [hv, map_smul]
  have h1 : boundaryTCLM mckendrickBoundaryParams (EuclideanSpace.single (0 : Fin 1) 1) =
      (5 / 6 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext i
    fin_cases i
    have h00 : boundaryTCLM mckendrickBoundaryParams (EuclideanSpace.single (0 : Fin 1) 1) 0 =
        boundaryTMatrix 0 1 mckendrickBoundaryParams 0 0 := by
      rw [boundaryTMatrix_def, matrixToEuclideanCLM_symm_entry]
    change boundaryTCLM mckendrickBoundaryParams (EuclideanSpace.single (0 : Fin 1) 1) 0 =
      ((5 / 6 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
    rw [h00, mckendrick_boundaryTMatrix_entry, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single]
    simp
  rw [h1, smul_smul, mul_comm (v 0) (5 / 6 : ℝ), ← smul_smul, ← hv]
  rfl

private lemma mckendrick_boundaryInvCLM_eq :
    boundaryInvCLM 0 1 mckendrickBoundaryParams =
      (6 / 5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  apply ContinuousLinearMap.ext
  intro v
  have hcomp := ContinuousLinearMap.ext_iff.mp
    (boundaryInvCLM_comp_boundaryTCLM isAdmissibleBC_mckendrick) ((6 / 5 : ℝ) • v)
  rw [ContinuousLinearMap.comp_apply, mckendrick_boundaryTCLM_eq] at hcomp
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
    show (5 / 6 : ℝ) * (6 / 5) = 1 by norm_num, one_smul] using hcomp

private lemma mckendrick_BI_ae :
    (mckendrickBoundaryParams.BI : ℝ →
      EuclideanSpace ℝ (Fin (xdDim 0 1 0)) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun s ↦ matrixToEuclideanCLM
        (block1x2 (((1 - s) * s) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
          (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)) := by
  rw [mckendrickBoundaryParams_BI, mckendrickBI_def]
  exact IntervalLinfty.coeFn_ofContinuousOn _ continuousOn_mckendrickBIMap

private lemma mckendrick_BI_u2_shiftQ_integrand (_θ : ℝ) (_hθ : _θ ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hBIβ : mckendrickBoundaryParams.BI β = matrixToEuclideanCLM
      (block1x2 (((1 - β) * β) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
        (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)))
    (w : EuclideanSpace ℝ (Fin 1)) :
    ((mckendrickBoundaryParams.BI β)
      ((matrixToEuclideanCLM (liftU2Matrix 0 1 0))
        ((matrixToEuclideanCLM (shiftQMatrix 0 1 0 (β - _θ))) w))) =
      (β - β ^ 2) • w := by
  rw [hBIβ, shiftQ_010_apply, liftU2_apply_split3]
  simp only [map_zero, add_zero]
  rw [← add_zero (euclidInclLeft _), ← map_zero euclidInclRight,
    matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_zero_apply, add_zero]
  ext i
  fin_cases i
  have hidx : (0 : Fin (0 + 1 + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := rfl
  have h31 : (euclidIncl31 (m₀ := 0) (m₂ := 0) w).ofLp 0 = w.ofLp 0 := by
    rw [hidx, ← euclidProj31_apply, euclidProj31_euclidIncl31]
    rfl
  change (matrixToEuclideanCLM (((1 - β) * β) • 1) (euclidIncl31 (m₀ := 0) (m₂ := 0) w)).ofLp 0 =
    ((β - β ^ 2) • w).ofLp 0
  simp only [matrixToEuclideanCLM_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, h31, PiLp.smul_apply]
  ring

private lemma mckendrick_coeFn_boundaryQFn :
    ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      boundaryQFn 0 1 mckendrickBoundaryParams θ =
        (mckendrickQ θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  filter_upwards [coeFn_boundaryQFn 0 1 mckendrickBoundaryParams, mckendrick_BI_ae,
    ae_restrict_mem measurableSet_Ioo] with θ hQ hBIθ hθ
  rw [hQ, mckendrick_boundaryInvCLM_eq]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply]
  have h1 : (mckendrickBoundaryParams.BI θ) (matrixToEuclideanCLM (liftU1Matrix 0 1 0) v) = 0 := by
    rw [hBIθ, liftU1_010_apply, ← zero_add (euclidInclRight _), ← map_zero euclidInclLeft,
      matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_zero_apply, map_zero, zero_add]
  have h2 : (matrixToEuclideanCLM mckendrickBoundaryParams.B)
      (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix 0 1 0 (1 - θ))) v) = 0 := by
    rw [mckendrickBoundaryParams_B, mckendrickB_def,
      matrixToEuclideanCLM_block2x1_apply, matrixToEuclideanCLM_zero_apply,
      ← map_zero euclidInclLeft, matrixToEuclideanCLM_block1x2_apply,
      matrixToEuclideanCLM_zero_apply, map_zero, matrixToEuclideanCLM_one_apply, add_zero]
  have hsub : Set.Ioo θ 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hθ.1.le le_rfl
  have hint_fn : IntervalIntegrable
      (fun β ↦ (mckendrickBoundaryParams.BI β).comp
        ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
          (matrixToEuclideanCLM (shiftQMatrix 0 1 0 (β - θ))))) volume θ 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hθ.2.le).mpr ?_
    have hint_poly : IntegrableOn (fun β : ℝ ↦ (β - β ^ 2) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (Set.Ioo θ 1) volume :=
      ((continuous_id'.sub (continuous_pow 2)).smul
        continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    refine hint_poly.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub mckendrick_BI_ae] with β hBIβ
    apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    exact (mckendrick_BI_u2_shiftQ_integrand θ hθ hBIβ w).symm
  have h3_ae :
      (fun β ↦ ((mckendrickBoundaryParams.BI β).comp
        ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
          (matrixToEuclideanCLM (shiftQMatrix 0 1 0 (β - θ))))) v) =ᵐ[
        volume.restrict (Set.Ioo θ 1)]
      fun β ↦ (β - β ^ 2) • v := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub mckendrick_BI_ae] with β hBIβ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact mckendrick_BI_u2_shiftQ_integrand θ hθ hBIβ v
  have h3_int : (∫ β in θ..1, (mckendrickBoundaryParams.BI β).comp
      ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
        (matrixToEuclideanCLM (shiftQMatrix 0 1 0 (β - θ))))) v =
      (1 / 6 - θ ^ 2 / 2 + θ ^ 3 / 3) • v := by
    let Lv : (EuclideanSpace ℝ (Fin (nxDim 0 1 0)) →L[ℝ] EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) v
    have hcomm := Lv.intervalIntegral_comp_comm hint_fn
    change Lv (∫ β in θ..1, (mckendrickBoundaryParams.BI β).comp
      ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
        (matrixToEuclideanCLM (shiftQMatrix 0 1 0 (β - θ))))) = _
    rw [← hcomm, intervalIntegral.integral_of_le hθ.2.le, integral_Ioc_eq_integral_Ioo]
    have h_ae' : (fun β ↦ Lv ((mckendrickBoundaryParams.BI β).comp
        ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
          (matrixToEuclideanCLM (shiftQMatrix 0 1 0 (β - θ)))))) =ᵐ[
        volume.restrict (Set.Ioo θ 1)]
        fun β ↦ (β - β ^ 2) • v := by
      simpa only [Lv, ContinuousLinearMap.apply_apply] using h3_ae
    rw [integral_congr_ae h_ae', ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hθ.2.le, intervalIntegral.integral_smul_const]
    congr 1
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable θ 1)
      ((continuous_pow 2).intervalIntegrable θ 1), integral_id, integral_pow]
    ring
  rw [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h1, h2, sub_zero, zero_add, h3_int]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mckendrickQ]
  congr 1
  ring

private lemma mckendrick_piTKernel0_zero : piTKernel0 0 1 0 1 0 = 0 := by
  rw [piTKernel0_def]
  have hM : block2x2 (block2x2 (1 : Matrix (Fin 0) (Fin 0) ℝ) 0 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := by
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨i1 | i2, rfl⟩
    · rcases finSumFinEquiv.surjective i1 with ⟨i1a | i1b, rfl⟩
      · exact Fin.elim0 i1a
      · rcases finSumFinEquiv.surjective j with ⟨j1 | j2, rfl⟩
        · rcases finSumFinEquiv.surjective j1 with ⟨j1a | j1b, rfl⟩
          · exact Fin.elim0 j1a
          · simp [block2x2_def, block2x1_def, block1x2_def]
        · exact Fin.elim0 j2
    · exact Fin.elim0 i2
  rw [hM, matrixToEuclideanCLM_zero]
  apply Lp.ext_iff.mpr
  filter_upwards [IntervalLinfty.coeFn_const 0 1
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 1))] with s h1 h2
  rw [h1, h2]
  rfl

private lemma mckendrick_piTKernel2_ae :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        piTKernel2 0 1 mckendrickBoundaryParams (s, θ) =
          (mckendrickQ θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  filter_upwards [coeFn_piTKernel2 0 1 mckendrickBoundaryParams,
    ae_restrict_mem measurableSet_Ioo] with s hs _
  filter_upwards [hs, mckendrick_coeFn_boundaryQFn] with θ hθ hQ
  rw [hθ, hQ]
  have hid : matrixToEuclideanCLM
      (injectStateMatrix 0 1 0 * projStateMatrix 1 0 * shiftTMatrix 1 0 (s - 0)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [matrixToEuclideanCLM_mul, ContinuousLinearMap.comp_apply, split3_10_eq w,
      shiftT_apply_split3]
    simp only [smul_zero, map_zero, add_zero]
    have hsplit := split3_10_eq w
    simp only [map_zero, add_zero] at hsplit
    rw [← hsplit, injectState_projState_010_apply]
    ext i; fin_cases i
    have hidx : (0 : Fin (0 + 1 + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := rfl
    change (euclidIncl31 (m₀ := 0) (m₂ := 0) w) 0 = w 0
    conv_lhs => rw [hidx, ← euclidProj31_apply, euclidProj31_euclidIncl31]
  rw [hid, ContinuousLinearMap.id_comp]

private lemma mckendrick_piTKernel1_ae :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        piTKernel1 0 1 mckendrickBoundaryParams (s, θ) =
          (1 + mckendrickQ θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  filter_upwards [coeFn_piTKernel1 0 1 mckendrickBoundaryParams,
    mckendrick_piTKernel2_ae] with s hs1 hs2
  filter_upwards [hs1, hs2] with θ h1 h2
  rw [h1, h2]
  have hid : matrixToEuclideanCLM
      (injectStateMatrix 0 1 0 * projStateMatrix 1 0 * shiftQMatrix 0 1 0 (s - θ)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [matrixToEuclideanCLM_mul, ContinuousLinearMap.comp_apply, shiftQ_010_apply]
    simp only [map_zero, add_zero]
    have hsplit := split3_10_eq (v : EuclideanSpace ℝ (Fin (nsDim 1 0)))
    simp only [map_zero, add_zero] at hsplit
    rw [← hsplit, injectState_projState_010_apply]
    ext i; fin_cases i
    have hidx : (0 : Fin (0 + 1 + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := rfl
    change (euclidIncl31 (m₀ := 0) (m₂ := 0) (v : EuclideanSpace ℝ (Fin (nsDim 1 0)))) 0 = v 0
    conv_lhs => rw [hidx, ← euclidProj31_apply, euclidProj31_euclidIncl31]
  rw [hid, add_smul, one_smul]

/-- Scalar kernel $K(s, \theta) = \mathbf{1}_{\theta < s} + Q(\theta)$ for the McKendrick
state-reconstruction operator $\mathcal{T}$. -/
def mckendrickKVal (s θ : ℝ) : ℝ :=
  (if θ < s then 1 else 0) + mckendrickQ θ

/-- Unfolding identity for `mckendrickKVal`. -/
theorem mckendrickKVal_def (s θ : ℝ) :
    mckendrickKVal s θ = (if θ < s then 1 else 0) + mckendrickQ θ := by
  unfold mckendrickKVal
  rfl

/-- Uniform bound on `|mckendrickKVal s θ|` on `(0, 1) × (0, 1)`. -/
theorem mckendrickKVal_bound :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ s θ : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 → θ ∈ Set.Ioo (0 : ℝ) 1 →
      |mckendrickKVal s θ| ≤ Cq := by
  refine ⟨3, by norm_num, fun s θ _ hθ ↦ ?_⟩
  have hq : |mckendrickQ θ| ≤ 2 := by
    unfold mckendrickQ
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    have hnum : |1 - 3 * θ ^ 2 + 2 * θ ^ 3| ≤ 10 := by
      have hθ0 : 0 ≤ θ := hθ.1.le
      have hθ1 : θ ≤ 1 := hθ.2.le
      have hsq : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith⟩
      have hcub : 0 ≤ θ ^ 3 ∧ θ ^ 3 ≤ 1 := ⟨by positivity, by nlinarith⟩
      rw [abs_le]
      constructor <;> linarith
    linarith
  dsimp only [mckendrickKVal]
  refine le_trans (abs_add_le _ _) ?_
  split_ifs <;> norm_num <;> linarith

/-- Evaluation of a scalar Volterra slice integral $\int_u^v K(s, \theta) w(\theta)\,d\theta$ on
coordinate `0` when $K(s, \theta) = k(\theta) I_1$ a.e. -/
theorem scalar_kernel_slice_integral {s u v C : ℝ}
    (hsub : Set.Ioo u v ⊆ Set.Ioo (0 : ℝ) 1) (huv : u ≤ v)
    (K : IntervalLinfty2 0 1 1 1) (k : ℝ → ℝ) (hk_cont : Continuous k)
    (hk_bound : ∀ θ ∈ Set.Ioo u v, |k θ| ≤ C)
    (hK_ae : ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      K (s, θ) = k θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
    (w : IntervalL2 0 1 1) :
    IntervalIntegrable (fun θ ↦ K (s, θ) (w θ)) volume u v ∧
      (∫ θ in u..v, K (s, θ) (w θ)) 0 = ∫ θ in Set.Ioo u v, k θ * w θ 0 := by
  have hint_fn : IntervalIntegrable (fun θ ↦ K (s, θ) (w θ)) volume u v := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).mpr ?_
    have hw : IntegrableOn (fun θ ↦ w θ) (Set.Ioo u v) volume :=
      (IntervalL2.integrableOn_Ioo w).mono_set hsub
    have hsm : IntegrableOn (fun θ ↦ k θ • w θ) (Set.Ioo u v) volume := by
      refine (hw.norm.const_mul (max C 0)).mono'
        ((hk_cont.continuousOn.aestronglyMeasurable measurableSet_Ioo).smul
          ((Lp.aestronglyMeasurable w).mono_measure (Measure.restrict_mono hsub le_rfl))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (le_trans (hk_bound θ hθ) (le_max_left _ _)) (norm_nonneg _)
    refine hsm.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hK_ae] with θ hθ
    rw [hθ, smul_apply, ContinuousLinearMap.id_apply]
  refine ⟨hint_fn, ?_⟩
  have hc := ((euclidCoordCLM 0).intervalIntegral_comp_comm hint_fn).symm
  rw [euclidCoordCLM_apply] at hc
  rw [hc, intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hK_ae] with θ hθ
  rw [euclidCoordCLM_apply, hθ, smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
    smul_eq_mul]

private lemma integrable_mckendrickQ_mul (v : IntervalL2 0 1 1) :
    Integrable (fun θ : ℝ ↦ mckendrickQ θ * v θ 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rcases isCompact_Icc.exists_bound_of_continuousOn mckendrickQ_continuous.continuousOn with
    ⟨Cq, hCq⟩
  refine ((scalar_lp_coord0_integrable v).norm.const_mul (max Cq 0)).mono'
    (mckendrickQ_continuous.aestronglyMeasurable.mul (aesm_coord0 v)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by simpa only [Real.norm_eq_abs] using hCq θ (Set.Ioo_subset_Icc_self hθ))
      (le_max_left _ _)) (abs_nonneg _)

/-- Splitting an interval integral over `(0, 1)` at an interior point `s ∈ (0, 1)`. -/
theorem integral_split_at_s {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ θ in Set.Ioo (0 : ℝ) 1, f θ =
      (∫ θ in Set.Ioo 0 s, f θ) + ∫ θ in Set.Ioo s 1, f θ := by
  have h1 : IntervalIntegrable f volume 0 s :=
    hf.mono_set (by
      rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl hs.2.le)
  have h2 : IntervalIntegrable f volume s 1 :=
    hf.mono_set (by
      rw [Set.uIcc_of_le hs.2.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc hs.1.le le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo] at hadd
  exact hadd.symm

/-- Scalar kernel integral representation of `piTOp 0 1 mckendrickBoundaryParams`. -/
theorem mckendrick_coeFn_piTOp_kVal (v : IntervalL2 0 1 1) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      piTOp 0 1 mckendrickBoundaryParams v s 0 =
        ∫ θ in Set.Ioo (0 : ℝ) 1, mckendrickKVal s θ * v θ 0 := by
  rw [piTOp_def, mckendrick_piTKernel0_zero]
  have hint_all := scalar_lp_coord0_integrable v
  have hQ_int := integrable_mckendrickQ_mul v
  rcases isCompact_Icc.exists_bound_of_continuousOn mckendrickQ_continuous.continuousOn with
    ⟨Cq, hCq⟩
  filter_upwards [coeFn_threePIOp (0 : IntervalLinfty 0 1 1 1)
      (piTKernel1 0 1 mckendrickBoundaryParams) (piTKernel2 0 1 mckendrickBoundaryParams) v,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 1)),
    mckendrick_piTKernel1_ae, mckendrick_piTKernel2_ae,
    ae_restrict_mem measurableSet_Ioo] with s hs hz h1s h2s hmem
  have h0s : ((0 : IntervalLinfty 0 1 1 1) s) (v s) = 0 := by rw [hz]; rfl
  have hs1 := scalar_kernel_slice_integral (C := 1 + Cq)
    (Set.Ioo_subset_Ioo le_rfl hmem.2.le) hmem.1.le
    (piTKernel1 0 1 mckendrickBoundaryParams) (fun θ ↦ 1 + mckendrickQ θ)
    (continuous_const.add mckendrickQ_continuous)
    (fun θ hθ ↦ by
      have hq : |mckendrickQ θ| ≤ Cq := by
        simpa only [Real.norm_eq_abs] using
          hCq θ (Set.Ioo_subset_Icc_self (Set.Ioo_subset_Ioo le_rfl hmem.2.le hθ))
      have hle := abs_add_le 1 (mckendrickQ θ)
      rw [abs_one] at hle
      linarith)
    h1s v
  have hs2 := scalar_kernel_slice_integral (C := Cq)
    (Set.Ioo_subset_Ioo hmem.1.le le_rfl) hmem.2.le
    (piTKernel2 0 1 mckendrickBoundaryParams) mckendrickQ mckendrickQ_continuous
    (fun θ hθ ↦ by
      simpa only [Real.norm_eq_abs] using
        hCq θ (Set.Ioo_subset_Icc_self (Set.Ioo_subset_Ioo hmem.1.le le_rfl hθ)))
    h2s v
  rw [hs, PiLp.add_apply, PiLp.add_apply, h0s, PiLp.zero_apply, zero_add, hs1.2, hs2.2]
  have hint_k : IntervalIntegrable (fun θ ↦ mckendrickKVal s θ * v θ 0) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ?_
    have heq_fn : (fun θ ↦ mckendrickKVal s θ * v θ 0) =
        fun θ ↦ (Set.Iio s).indicator (fun θ ↦ v θ 0) θ + mckendrickQ θ * v θ 0 := by
      funext θ; dsimp only [mckendrickKVal]
      by_cases hlt : θ < s <;> simp [hlt, add_mul]
    rw [heq_fn]
    exact (hint_all.indicator measurableSet_Iio).add hQ_int
  rw [integral_split_at_s hmem hint_k]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    simp [mckendrickKVal, hθ.2]
  · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    simp [mckendrickKVal, hθ.1.not_gt]

/-- Explicit scalar integral evaluation of the McKendrick state-reconstruction operator
$\mathcal{T}$. -/
theorem mckendrick_coeFn_piTOp_split (v : IntervalL2 0 1 1) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      piTOp 0 1 mckendrickBoundaryParams v s 0 =
        (∫ θ in Set.Ioo (0 : ℝ) 1, mckendrickQ θ * v θ 0) +
          ∫ θ in Set.Ioo (0 : ℝ) s, v θ 0 := by
  have hint_all := scalar_lp_coord0_integrable v
  have hQ_int := integrable_mckendrickQ_mul v
  filter_upwards [mckendrick_coeFn_piTOp_kVal v, ae_restrict_mem measurableSet_Ioo] with s hs hmem
  rw [hs]
  have hsum : (fun θ ↦ mckendrickKVal s θ * v θ 0) =
      fun θ ↦ mckendrickQ θ * v θ 0 + (Set.Iio s).indicator (fun θ ↦ v θ 0) θ := by
    funext θ; dsimp only [mckendrickKVal]
    by_cases hlt : θ < s <;> simp [hlt]; ring
  rw [hsum, integral_add hQ_int (hint_all.indicator measurableSet_Iio),
    integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hinter : Set.Iio s ∩ Set.Ioo 0 1 = Set.Ioo 0 s := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, lt_trans h2 hmem.2⟩⟩
  rw [hinter]

/-- Operator identity $\mathcal{A} = -\mathcal{T} - I$ for the McKendrick PIE generator with
mortality parameter $c = -1$. -/
theorem mckendrick_piAOp_eq_neg_piTOp_sub_id (xf : IntervalL2 0 1 (nxDim 0 1 0)) :
    piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams (-1)) xf =
      -(piTOp 0 1 mckendrickBoundaryParams xf) - xf := by
  rw [← pdeRHS_piState_eq_piAOp 0 1 zero_lt_one mckendrickBoundaryParams
    (mckendrickDynamicsParams (-1)) xf]
  let y := piState 0 1 zero_lt_one mckendrickBoundaryParams xf
  have hy_toL2 : SobolevState.toL2 y = piTOp 0 1 mckendrickBoundaryParams xf :=
    toL2_piState 0 1 zero_lt_one mckendrickBoundaryParams xf
  have hy_deriv : IntervalH1.deriv y.x1 = IntervalL2.proj31 xf := by
    simp [y, piState_def]
  rw [pdeRHS_def, mckendrickDynamicsParams_A0, mckendrickDynamicsParams_A1,
    mckendrickDynamicsParams_A2, threePIOp_zero_kernels, IntervalLinfty.mulCLM_const]
  apply Lp.ext_iff.mpr
  let M := matrixToEuclideanCLM
    (block1x2 ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
      (-(1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)))
  filter_upwards [M.coeFn_compLpL (SobolevState.allDerivs y),
    Lp.coeFn_sub (-(piTOp 0 1 mckendrickBoundaryParams xf)) xf,
    Lp.coeFn_neg (piTOp 0 1 mckendrickBoundaryParams xf),
    IntervalL2.coeFn_inclLeft (SobolevState.toL2 y),
    IntervalL2.coeFn_inclRight
      (IntervalL2.incl30 (IntervalH1.deriv y.x1) +
        IntervalL2.incl31 (IntervalH2.deriv y.x2) +
        IntervalL2.incl32 (IntervalH2.deriv2 y.x2)),
    Lp.coeFn_add (IntervalL2.inclLeft (SobolevState.toL2 y)) _,
    Lp.coeFn_add (IntervalL2.incl30 (IntervalH1.deriv y.x1))
      (IntervalL2.incl31 (IntervalH2.deriv y.x2)),
    Lp.coeFn_add
      (IntervalL2.incl30 (IntervalH1.deriv y.x1) + IntervalL2.incl31 (IntervalH2.deriv y.x2))
      (IntervalL2.incl32 (IntervalH2.deriv2 y.x2)),
    IntervalL2.coeFn_incl30 (IntervalH1.deriv y.x1),
    IntervalL2.coeFn_incl31 (IntervalH2.deriv y.x2),
    IntervalL2.coeFn_incl32 (IntervalH2.deriv2 y.x2),
    IntervalL2.coeFn_proj31 xf] with
    s hM hsub hneg hil hir hadd1 hadd2 hadd3 hi0 hi1 hi2 hp1
  rw [hM, hsub, Pi.sub_apply, hneg, Pi.neg_apply, ← hy_toL2]
  have hall_s : SobolevState.allDerivs y s =
      euclidInclLeft (SobolevState.toL2 y s) + euclidInclRight (xf s) := by
    rw [SobolevState.allDerivs_def, hadd1, Pi.add_apply, hil, hir]
    congr 1
    rw [hadd3, Pi.add_apply, hadd2, Pi.add_apply, hi0, hi1, hi2, hy_deriv, hp1]
    have hx2a : IntervalH2.deriv y.x2 s = 0 := by ext i; exact Fin.elim0 i
    have hx2b : IntervalH2.deriv2 y.x2 s = 0 := by ext i; exact Fin.elim0 i
    congr 1
    ext i; fin_cases i
    rw [hx2a, hx2b, map_zero, map_zero]
    simp only [add_zero]
    have h1 : (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0)
        (euclidProj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) (xf s))).ofLp 0 =
        (euclidProj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) (xf s)).ofLp 0 :=
      euclidIncl30_zero_apply _
    have h2 : (euclidProj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) (xf s)).ofLp 0 = (xf s).ofLp 0 := by
      rw [euclidProj31_apply]
      rfl
    change (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0)
      (euclidProj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) (xf s))).ofLp 0 = (xf s).ofLp 0
    rw [h1, h2]
  rw [hall_s]
  dsimp only [M]
  rw [matrixToEuclideanCLM_block1x2_apply]
  ext i; fin_cases i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, matrixToEuclideanCLM_apply,
    Matrix.mulVec, dotProduct]
  have hj1 : ∀ j : Fin (nxDim 0 1 0), j = 0 := fun j ↦ by fin_cases j; rfl
  have hj2 : ∀ j : Fin (nsDim 1 0), j = 0 := fun j ↦ by fin_cases j; rfl
  rw [Finset.sum_eq_single (0 : Fin (nxDim 0 1 0)) (fun j _ hj ↦ absurd (hj1 j) hj)
      (fun h ↦ absurd (Finset.mem_univ 0) h),
    Finset.sum_eq_single (0 : Fin (nsDim 1 0)) (fun j _ hj ↦ absurd (hj2 j) hj)
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
  have h11 : ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ)) 0 0 = -1 := by
    rw [Matrix.smul_apply, smul_eq_mul]
    change (-1 : ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1
    simp
  have h12 : (-(1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)) 0 0 = -1 := by
    rw [Matrix.neg_apply]
    change -((1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = -1
    simp
  change ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ)) 0 0 *
        (SobolevState.toL2 y s).ofLp 0 +
      (-(1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)) 0 0 * (xf s).ofLp 0 =
    -(SobolevState.toL2 y s).ofLp 0 - (xf s).ofLp 0
  rw [h11, h12]
  ring

end Papers.arxiv_2212_08119
