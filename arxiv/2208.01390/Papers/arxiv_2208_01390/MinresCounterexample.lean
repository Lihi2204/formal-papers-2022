module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01390.Preconditioner
public import Papers.arxiv_2208_01390.ManufacturedSolutions

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Single-Simplex Counterexample to Linear MINRES Chebyshev Rate

This module formalizes an explicit 1D conforming finite element counterexample on `unitIntervalMesh`
(`Ω = (0, 1)`, `α = 1/24`, `β = 1`, `r = 0`) showing that Theorems 5.2 and 5.3 of Xue-Cheng Tai,
Ragnar Winther, Xiaodi Zhang, and Weiying Zheng, *A Uniform Preconditioner for a Newton Algorithm
for Total-Variation Minimization and Minimum-surface Problems* (`arXiv:2208.01390v1`), cannot
replace exponent `⌊m / 2⌋` with `m` when taking `δ = (κ - 1) / (κ + 1)`
(`README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2208_01390.exists_discreteExactPrecond_minres_linear_chebyshev_counterexample`:
  explicit 1D single-simplex witness (`1 ≤ κ ≤ 21/8 < 3`) whose step-1 exact preconditioned MINRES
  residual satisfies `‖r¹‖ = ‖r⁰‖ > 2((κ-1)/(κ+1))¹‖r⁰‖`.
* `Papers.arxiv_2208_01390.exists_discreteInexactPrecond_minres_linear_chebyshev_counterexample`:
  corresponding 1D witness for `discreteInexactPrecond` with exact elliptic block inverse
  `S_tilde = S_{0, h}⁻¹` (`c₁s = c₂s = 1`).

## Formalization Notes

* Theorems 5.2 and 5.3 (`ROF20211230.tex`, lines 598--601 and 666--669) state that one may take
  `δ = (κ - 1) / (κ + 1)` in the linear $2 \delta^m$ rate; at $m = 1$ with $1 < \kappa < 3$ on
  `unitIntervalMesh`, that fails, while `⌊m / 2⌋` (`discreteExactPrecond_minres_chebyshev`,
  `discreteInexactPrecond_minres_chebyshev`) and the existential `∃ δ ∈ (0, 1)` rate hold.
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

section MinresCounterexample

local notation "WPot" => WeightedPotentialSpace
local notation "μI" => volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))

private lemma w1p_val_add (u v : lagrangeP1Subspace unitIntervalOpens unitIntervalMesh) :
    TauCeti.W1p.value (u + v).1 = TauCeti.W1p.value u.1 + TauCeti.W1p.value v.1 := by
  simp only [← TauCeti.W1p.valueL_apply]; exact map_add _ u.1 v.1

private lemma w1p_val_smul (c : ℝ) (u : lagrangeP1Subspace unitIntervalOpens unitIntervalMesh) :
    TauCeti.W1p.value (c • u).1 = c • TauCeti.W1p.value u.1 := by
  simp only [← TauCeti.W1p.valueL_apply]; exact map_smul _ c u.1

private lemma w1p_grad_add (u v : lagrangeP1Subspace unitIntervalOpens unitIntervalMesh) :
    TauCeti.W1p.gradient (u + v).1 = TauCeti.W1p.gradient u.1 + TauCeti.W1p.gradient v.1 := by
  simp only [← TauCeti.W1p.gradientL_apply]; exact map_add _ u.1 v.1

private lemma w1p_grad_smul (c : ℝ) (u : lagrangeP1Subspace unitIntervalOpens unitIntervalMesh) :
    TauCeti.W1p.gradient (c • u).1 = c • TauCeti.W1p.gradient u.1 := by
  simp only [← TauCeti.W1p.gradientL_apply]; exact map_smul _ c u.1

private noncomputable def intervalMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma intervalMeasEquiv_measurePreserving :
    MeasurePreserving intervalMeasEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma setIntegral_unitIntervalOpens (g : ℝ → ℝ) :
    (∫ x in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))), g (x 0)) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hpre : (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) =
      intervalMeasEquiv ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [intervalMeasEquiv]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) =
      fun x ↦ g (intervalMeasEquiv x) := rfl
  rw [hpre, hfun, intervalMeasEquiv_measurePreserving.setIntegral_preimage_emb
    intervalMeasEquiv.measurableEmbedding g (Set.Ioo (0 : ℝ) 1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

private noncomputable def intervalLinearPotential :
    {u : TauCeti.W1p volume unitIntervalOpens 2 //
      (∀ᵐ x ∂μI, TauCeti.W1p.value u x = x 0 - 1 / 2) ∧
      TauCeti.W1p.gradient u = Lp.const 2 μI (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))} := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let h := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
    (Omega := unitIntervalOpens) (p := (2 : ℝ≥0∞))
    isConformingSimplexMesh_unitIntervalMesh.isBounded (innerSL ℝ e₀)
  let w_lin := Classical.choose h
  have hw_val := (Classical.choose_spec h).1
  have hw_grad := (Classical.choose_spec h).2
  let u₁ : TauCeti.W1p volume unitIntervalOpens 2 := w_lin + TauCeti.W1p.const (-1 / 2 : ℝ)
  refine ⟨u₁, ?_, ?_⟩
  · filter_upwards [TauCeti.W1p.value_add_const_ae w_lin (-1 / 2 : ℝ), hw_val] with x hx1 hx2
    have hinner : innerSL ℝ e₀ x = x 0 := by simp [e₀, EuclideanSpace.inner_single_left]
    rw [hx1, hx2, hinner]; ring
  · rw [Lp.ext_iff]
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm (innerSL ℝ e₀) = e₀ :=
      ext_inner_right ℝ fun v ↦ by simp [InnerProductSpace.toDual_symm_apply]
    filter_upwards [hw_grad, Lp.coeFn_const 2 μI e₀] with x hxg hxc
    rw [TauCeti.W1p.gradient_add_const, hxg, hdual, hxc]; rfl

private lemma interval_inner_const_one :
    ⟪Lp.const 2 μI (1 : ℝ), Lp.const 2 μI (1 : ℝ)⟫_ℝ = 1 := by
  have hae : (fun x ↦ ⟪Lp.const 2 μI (1 : ℝ) x, Lp.const 2 μI (1 : ℝ) x⟫_ℝ) =ᵐ[μI] fun _ ↦ 1 := by
    filter_upwards [Lp.coeFn_const 2 μI (1 : ℝ)] with x hx
    rw [hx]; norm_num
  change (∫ x in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
    ⟪Lp.const 2 μI (1 : ℝ) x, Lp.const 2 μI (1 : ℝ) x⟫_ℝ) = 1
  rw [integral_congr_ae hae, setIntegral_unitIntervalOpens (fun _ ↦ 1)]
  simp

private lemma interval_inner_e0 :
    let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    ⟪Lp.const 2 μI e₀, Lp.const 2 μI e₀⟫_ℝ = 1 := by
  intro e₀
  have hae : (fun x ↦ ⟪Lp.const 2 μI e₀ x, Lp.const 2 μI e₀ x⟫_ℝ) =ᵐ[μI] fun _ ↦ 1 := by
    filter_upwards [Lp.coeFn_const 2 μI e₀] with x hx
    rw [hx]; simp [e₀]
  change (∫ x in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
    ⟪Lp.const 2 μI e₀ x, Lp.const 2 μI e₀ x⟫_ℝ) = 1
  rw [integral_congr_ae hae, setIntegral_unitIntervalOpens (fun _ ↦ 1)]
  simp

private lemma interval_inner_one_linear {v : Lp ℝ 2 μI}
    (hv : ∀ᵐ x ∂μI, v x = x 0 - 1 / 2) :
    ⟪Lp.const 2 μI (1 : ℝ), v⟫_ℝ = 0 := by
  have hae : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪Lp.const 2 μI (1 : ℝ) x, v x⟫_ℝ) =ᵐ[μI]
      fun x ↦ x 0 - 1 / 2 := by
    filter_upwards [Lp.coeFn_const 2 μI (1 : ℝ), hv] with x hx1 hxv
    rw [hx1, hxv]; simp
  change (∫ x in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
    ⟪Lp.const 2 μI (1 : ℝ) x, v x⟫_ℝ) = 0
  have hsub := intervalIntegral.integral_sub (μ := volume)
    (f := fun t : ℝ ↦ t) (g := fun _ ↦ (1 / 2 : ℝ))
    (continuous_id.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
  rw [integral_congr_ae hae, setIntegral_unitIntervalOpens (fun t ↦ t - 1 / 2), hsub,
    integral_id, intervalIntegral.integral_const]
  norm_num

private lemma interval_inner_linear_linear {v : Lp ℝ 2 μI}
    (hv : ∀ᵐ x ∂μI, v x = x 0 - 1 / 2) :
    ⟪v, v⟫_ℝ = 1 / 12 := by
  change (∫ x in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))), ⟪v x, v x⟫_ℝ) = 1 / 12
  have hae : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪v x, v x⟫_ℝ) =ᵐ[μI]
      fun x ↦ x 0 ^ 2 - x 0 + 1 / 4 := by
    filter_upwards [hv] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]; ring
  have hadd := intervalIntegral.integral_add (μ := volume)
    (f := fun t : ℝ ↦ t ^ 2 - t) (g := fun _ ↦ (1 / 4 : ℝ))
    (((continuous_pow 2).sub continuous_id).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1)
  have hsub := intervalIntegral.integral_sub (μ := volume)
    (f := fun t : ℝ ↦ t ^ 2) (g := fun t : ℝ ↦ t)
    ((continuous_pow 2).intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)
  rw [integral_congr_ae hae, setIntegral_unitIntervalOpens (fun t ↦ t ^ 2 - t + 1 / 4), hadd,
    hsub, integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

private noncomputable def unitIntervalCoordMatrix (c : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![c 0 - c 3, c 1, (2 / 3) * c 2 + (Real.sqrt 3)⁻¹ * c 3, -c 0 + (Real.sqrt 3)⁻¹ * c 2]

private lemma unitIntervalCoordMatrix_upper (c : Fin 4 → ℝ) :
    ∑ i : Fin 4, (unitIntervalCoordMatrix c i) ^ 2 ≤ (49 / 16 : ℝ) * ∑ i : Fin 4, (c i) ^ 2 := by
  simp only [unitIntervalCoordMatrix, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  let s3 := Real.sqrt 3
  have hs3 : s3 ^ 2 - 3 = 0 := by dsimp [s3]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hinv : (Real.sqrt 3)⁻¹ = s3 / 3 := by
    have hs0 : s3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp [s3]; field_simp [hs0]; rw [Real.sq_sqrt (by norm_num)]
  rw [hinv]
  have hsos : 0 ≤ (33 / 16 : ℝ) * c 1 ^ 2 +
      (17 / 16 : ℝ) * (c 0 + (16 / 51 : ℝ) * s3 * c 2 + (16 / 17 : ℝ) * c 3) ^ 2 +
      (4825 / 2448 : ℝ) * (c 2 - (1312 / 4825 : ℝ) * s3 * c 3) ^ 2 +
      (27081 / 77200 : ℝ) * c 3 ^ 2 := by positivity
  have hid : (49 / 16 : ℝ) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) -
      ((c 0 - c 3) ^ 2 + c 1 ^ 2 + (2 / 3 * c 2 + s3 / 3 * c 3) ^ 2 +
        (-c 0 + s3 / 3 * c 2) ^ 2) =
      ((33 / 16 : ℝ) * c 1 ^ 2 +
        (17 / 16 : ℝ) * (c 0 + (16 / 51 : ℝ) * s3 * c 2 + (16 / 17 : ℝ) * c 3) ^ 2 +
        (4825 / 2448 : ℝ) * (c 2 - (1312 / 4825 : ℝ) * s3 * c 3) ^ 2 +
        (27081 / 77200 : ℝ) * c 3 ^ 2) +
      (-(11 / 51 : ℝ) * c 2 ^ 2 - (63203 / 246075 : ℝ) * c 3 ^ 2) * (s3 ^ 2 - 3) := by ring
  rw [hs3, mul_zero, add_zero] at hid
  linarith only [hsos, hid]

private lemma unitIntervalCoordMatrix_lower (c : Fin 4 → ℝ) :
    (4 / 9 : ℝ) * ∑ i : Fin 4, (c i) ^ 2 ≤ ∑ i : Fin 4, (unitIntervalCoordMatrix c i) ^ 2 := by
  simp only [unitIntervalCoordMatrix, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  let s3 := Real.sqrt 3
  have hs3 : s3 ^ 2 - 3 = 0 := by dsimp [s3]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hinv : (Real.sqrt 3)⁻¹ = s3 / 3 := by
    have hs0 : s3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp [s3]; field_simp [hs0]; rw [Real.sq_sqrt (by norm_num)]
  rw [hinv]
  have hsos : 0 ≤ (5 / 9 : ℝ) * c 1 ^ 2 +
      (14 / 9 : ℝ) * (c 0 - (3 / 14 : ℝ) * s3 * c 2 - (9 / 14 : ℝ) * c 3) ^ 2 +
      (5 / 42 : ℝ) * (c 2 + (1 / 15 : ℝ) * s3 * c 3) ^ 2 +
      (11 / 45 : ℝ) * c 3 ^ 2 := by positivity
  have hid : ((c 0 - c 3) ^ 2 + c 1 ^ 2 + (2 / 3 * c 2 + s3 / 3 * c 3) ^ 2 +
        (-c 0 + s3 / 3 * c 2) ^ 2) -
      (4 / 9 : ℝ) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) =
      ((5 / 9 : ℝ) * c 1 ^ 2 +
        (14 / 9 : ℝ) * (c 0 - (3 / 14 : ℝ) * s3 * c 2 - (9 / 14 : ℝ) * c 3) ^ 2 +
        (5 / 42 : ℝ) * (c 2 + (1 / 15 : ℝ) * s3 * c 3) ^ 2 +
        (11 / 45 : ℝ) * c 3 ^ 2) +
      ((5 / 126 : ℝ) * c 2 ^ 2 + (209 / 1890 : ℝ) * c 3 ^ 2) * (s3 ^ 2 - 3) := by ring
  rw [hs3, mul_zero, add_zero] at hid
  linarith only [hsos, hid]

private noncomputable def unitIntervalZeroWeight :
    EllipticWeight unitIntervalOpens unitIntervalMesh :=
  newtonEllipticWeight isConformingSimplexMesh_unitIntervalMesh zero_lt_one 0

private lemma unitIntervalZeroWeight_op_ae :
    ∀ᵐ z ∂μI,
      unitIntervalZeroWeight.op z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 μI] with z hz
  ext ξ i
  have hz0 : (0 : piecewiseConstVecSubspace unitIntervalOpens unitIntervalMesh).1 z = 0 := hz
  change (newtonEllipticWeight isConformingSimplexMesh_unitIntervalMesh
    zero_lt_one 0).op z ξ i = _
  rw [newtonEllipticWeight_op, hz0, newtonMatrix_apply]
  simp [regNorm_def]

private lemma unitIntervalZeroWeight_invOp_ae :
    ∀ᵐ z ∂μI,
      unitIntervalZeroWeight.invOp z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 μI] with z hz
  ext ξ i
  have hz0 : (0 : piecewiseConstVecSubspace unitIntervalOpens unitIntervalMesh).1 z = 0 := hz
  change (newtonEllipticWeight isConformingSimplexMesh_unitIntervalMesh
    zero_lt_one 0).invOp z ξ i = _
  rw [newtonEllipticWeight_invOp, hz0, newtonMatrixInv_apply]
  simp [regNorm_def]

private lemma unitIntervalZeroWeight_op_integral (p q : Lp (EuclideanSpace ℝ (Fin 1)) 2 μI) :
    (∫ z in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
        (1 / 24 : ℝ) * ⟪unitIntervalZeroWeight.op z (p z), q z⟫_ℝ) = (1 / 24 : ℝ) * ⟪p, q⟫_ℝ := by
  rw [integral_congr_ae
      (unitIntervalZeroWeight_op_ae.mono fun z hz ↦ by rw [hz, ContinuousLinearMap.id_apply]),
    integral_const_mul]
  rfl

private lemma unitIntervalZeroWeight_invOp_integral (p q : Lp (EuclideanSpace ℝ (Fin 1)) 2 μI) :
    (∫ z in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
        (1 / 24 : ℝ)⁻¹ * ⟪unitIntervalZeroWeight.invOp z (p z), q z⟫_ℝ) =
      (24 : ℝ) * ⟪p, q⟫_ℝ := by
  rw [integral_congr_ae
      (unitIntervalZeroWeight_invOp_ae.mono fun z hz ↦ by rw [hz, ContinuousLinearMap.id_apply]),
    integral_const_mul, show (1 / 24 : ℝ)⁻¹ = (24 : ℝ) by norm_num]
  rfl

private noncomputable def unitIntervalBasisVec :
    piecewiseConstVecSubspace unitIntervalOpens unitIntervalMesh :=
  ⟨Lp.const 2 μI (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)),
    const_mem_piecewiseConstVecSubspace _⟩

private noncomputable def unitIntervalBasisU0 :
    lagrangeP1Subspace unitIntervalOpens unitIntervalMesh :=
  ⟨TauCeti.W1p.const 1, const_mem_lagrangeP1Subspace 1⟩

private noncomputable def unitIntervalBasisU1 :
    lagrangeP1Subspace unitIntervalOpens unitIntervalMesh :=
  ⟨intervalLinearPotential.1, by
    rw [mem_lagrangeP1Subspace_iff_of_conforming isConformingSimplexMesh_unitIntervalMesh]
    intro T hT
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    refine ⟨fun x ↦ (-1 / 2 : ℝ) + ⟪e₀, x⟫_ℝ,
      mem_polyFunSubmodule_one_iff_affine.mpr ⟨-1 / 2, e₀, fun _ ↦ rfl⟩, ?_⟩
    filter_upwards [ae_mono
      (Measure.restrict_mono (isConformingSimplexMesh_unitIntervalMesh.interior_subset hT) le_rfl)
      intervalLinearPotential.2.1] with x hx
    have he0x : ⟪e₀, x⟫_ℝ = x 0 := by simp [e₀, EuclideanSpace.inner_single_left]
    rw [hx, he0x]; ring⟩

private noncomputable def unitIntervalRawMap :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
      piecewiseConstVecSubspace unitIntervalOpens unitIntervalMesh ×
      lagrangeP1Subspace unitIntervalOpens unitIntervalMesh ×
      multiplierFESubspace unitIntervalOpens unitIntervalMesh where
  toFun c := ((Real.sqrt 24 * c 0) • unitIntervalBasisVec,
    c 1 • unitIntervalBasisU0 + (Real.sqrt 8 * c 2) • unitIntervalBasisU1,
    ((Real.sqrt 24)⁻¹ * c 3) • unitIntervalBasisVec)
  map_add' a b := by
    have h0 : (a + b) 0 = a 0 + b 0 := rfl
    have h1 : (a + b) 1 = a 1 + b 1 := rfl
    have h2 : (a + b) 2 = a 2 + b 2 := rfl
    have h3 : (a + b) 3 = a 3 + b 3 := rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (Real.sqrt 24 * (a + b) 0) • unitIntervalBasisVec =
        (Real.sqrt 24 * a 0) • unitIntervalBasisVec +
          (Real.sqrt 24 * b 0) • unitIntervalBasisVec
      exact (congrArg (· • unitIntervalBasisVec) (by rw [h0, mul_add])).trans (add_smul _ _ _)
    · change (a + b) 1 • unitIntervalBasisU0 + (Real.sqrt 8 * (a + b) 2) • unitIntervalBasisU1 =
        (a 1 • unitIntervalBasisU0 + (Real.sqrt 8 * a 2) • unitIntervalBasisU1) +
          (b 1 • unitIntervalBasisU0 + (Real.sqrt 8 * b 2) • unitIntervalBasisU1)
      exact (congrArg₂ (· + ·) (congrArg (· • unitIntervalBasisU0) h1)
          (congrArg (· • unitIntervalBasisU1) (by rw [h2, mul_add]))).trans
        ((congrArg₂ (· + ·) (add_smul _ _ _) (add_smul _ _ _)).trans
          (add_add_add_comm _ _ _ _))
    · change ((Real.sqrt 24)⁻¹ * (a + b) 3) • unitIntervalBasisVec =
        ((Real.sqrt 24)⁻¹ * a 3) • unitIntervalBasisVec +
          ((Real.sqrt 24)⁻¹ * b 3) • unitIntervalBasisVec
      exact (congrArg (· • unitIntervalBasisVec) (by rw [h3, mul_add])).trans (add_smul _ _ _)
  map_smul' s a := by
    have h0 : (s • a) 0 = s * a 0 := rfl
    have h1 : (s • a) 1 = s * a 1 := rfl
    have h2 : (s • a) 2 = s * a 2 := rfl
    have h3 : (s • a) 3 = s * a 3 := rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (Real.sqrt 24 * (s • a) 0) • unitIntervalBasisVec =
        s • ((Real.sqrt 24 * a 0) • unitIntervalBasisVec)
      exact (congrArg (· • unitIntervalBasisVec) (by rw [h0, mul_left_comm])).trans
        (mul_smul _ _ _)
    · change (s • a) 1 • unitIntervalBasisU0 + (Real.sqrt 8 * (s • a) 2) • unitIntervalBasisU1 =
        s • (a 1 • unitIntervalBasisU0 + (Real.sqrt 8 * a 2) • unitIntervalBasisU1)
      exact (congrArg₂ (· + ·)
          ((congrArg (· • unitIntervalBasisU0) h1).trans (mul_smul _ _ _))
          ((congrArg (· • unitIntervalBasisU1) (by rw [h2, mul_left_comm])).trans
            (mul_smul _ _ _))).trans (smul_add s _ _).symm
    · change ((Real.sqrt 24)⁻¹ * (s • a) 3) • unitIntervalBasisVec =
        s • (((Real.sqrt 24)⁻¹ * a 3) • unitIntervalBasisVec)
      exact (congrArg (· • unitIntervalBasisVec) (by rw [h3, mul_left_comm])).trans
        (mul_smul _ _ _)

private noncomputable def unitIntervalToWDisc (hα : (0 : ℝ) < 1 / 24) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] WeightedDiscreteSpace unitIntervalZeroWeight hα :=
  (weightedDiscreteLinearEquiv unitIntervalZeroWeight hα).symm.toLinearMap.comp
    unitIntervalRawMap

private lemma unitIntervalToWDisc_fst_fst (hα : (0 : ℝ) < 1 / 24)
    (c : EuclideanSpace ℝ (Fin 4)) :
    (unitIntervalToWDisc hα c).fst.fst.val = (Real.sqrt 24 * c 0) • unitIntervalBasisVec := rfl

private lemma unitIntervalToWDisc_fst_snd (hα : (0 : ℝ) < 1 / 24)
    (c : EuclideanSpace ℝ (Fin 4)) :
    (unitIntervalToWDisc hα c).fst.snd.val =
      c 1 • unitIntervalBasisU0 + (Real.sqrt 8 * c 2) • unitIntervalBasisU1 := rfl

private lemma unitIntervalToWDisc_snd (hα : (0 : ℝ) < 1 / 24)
    (c : EuclideanSpace ℝ (Fin 4)) :
    (unitIntervalToWDisc hα c).snd.val = ((Real.sqrt 24)⁻¹ * c 3) • unitIntervalBasisVec := rfl

private lemma unitIntervalToWDisc_val (hα : (0 : ℝ) < 1 / 24) (c : EuclideanSpace ℝ (Fin 4)) :
    TauCeti.W1p.value (unitIntervalToWDisc hα c).fst.snd.val.1 =
      c 1 • TauCeti.W1p.value unitIntervalBasisU0.1 +
        (Real.sqrt 8 * c 2) • TauCeti.W1p.value unitIntervalBasisU1.1 := by
  rw [unitIntervalToWDisc_fst_snd, w1p_val_add, w1p_val_smul, w1p_val_smul]

private lemma unitIntervalToWDisc_grad (hα : (0 : ℝ) < 1 / 24) (c : EuclideanSpace ℝ (Fin 4)) :
    TauCeti.W1p.gradient (unitIntervalToWDisc hα c).fst.snd.val.1 =
      (Real.sqrt 8 * c 2) • unitIntervalBasisVec.1 := by
  have hu0g : TauCeti.W1p.gradient unitIntervalBasisU0.1 = 0 := TauCeti.W1p.gradient_const 1
  have hu1g : TauCeti.W1p.gradient unitIntervalBasisU1.1 = unitIntervalBasisVec.1 :=
    intervalLinearPotential.2.2
  rw [unitIntervalToWDisc_fst_snd, w1p_grad_add, w1p_grad_smul, w1p_grad_smul, hu0g, hu1g,
    smul_zero, zero_add]

private lemma unitInterval_u0_inner_u0 :
    ⟪TauCeti.W1p.value unitIntervalBasisU0.1, TauCeti.W1p.value unitIntervalBasisU0.1⟫_ℝ = 1 := by
  have h : TauCeti.W1p.value unitIntervalBasisU0.1 = Lp.const 2 μI (1 : ℝ) :=
    TauCeti.W1p.value_const 1
  rw [h]; exact interval_inner_const_one

private lemma unitInterval_u0_inner_u1 :
    ⟪TauCeti.W1p.value unitIntervalBasisU0.1, TauCeti.W1p.value unitIntervalBasisU1.1⟫_ℝ = 0 := by
  have h : TauCeti.W1p.value unitIntervalBasisU0.1 = Lp.const 2 μI (1 : ℝ) :=
    TauCeti.W1p.value_const 1
  rw [h]; exact interval_inner_one_linear intervalLinearPotential.2.1

private lemma unitInterval_u1_inner_u0 :
    ⟪TauCeti.W1p.value unitIntervalBasisU1.1, TauCeti.W1p.value unitIntervalBasisU0.1⟫_ℝ = 0 :=
  (real_inner_comm _ _).trans unitInterval_u0_inner_u1

private lemma unitInterval_u1_inner_u1 :
    ⟪TauCeti.W1p.value unitIntervalBasisU1.1,
      TauCeti.W1p.value unitIntervalBasisU1.1⟫_ℝ = 1 / 12 :=
  interval_inner_linear_linear intervalLinearPotential.2.1

private lemma unitIntervalToWDisc_val_inner (hα : (0 : ℝ) < 1 / 24)
    (a b : EuclideanSpace ℝ (Fin 4)) :
    ⟪TauCeti.W1p.value (unitIntervalToWDisc hα a).fst.snd.val.1,
        TauCeti.W1p.value (unitIntervalToWDisc hα b).fst.snd.val.1⟫_ℝ =
      a 1 * b 1 + (2 / 3 : ℝ) * a 2 * b 2 := by
  rw [unitIntervalToWDisc_val, unitIntervalToWDisc_val]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    unitInterval_u0_inner_u0, unitInterval_u0_inner_u1, unitInterval_u1_inner_u0,
    unitInterval_u1_inner_u1]
  have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  linear_combination (a 2 * b 2 / 12) * hs8

private lemma unitIntervalToWDisc_inner (hα : (0 : ℝ) < 1 / 24) (a b : EuclideanSpace ℝ (Fin 4)) :
    ⟪unitIntervalToWDisc hα a, unitIntervalToWDisc hα b⟫_ℝ = ⟪a, b⟫_ℝ := by
  have hv₁ : ⟪unitIntervalBasisVec.1, unitIntervalBasisVec.1⟫_ℝ = 1 := interval_inner_e0
  have hi1 := unitIntervalZeroWeight_op_integral (unitIntervalToWDisc hα a).fst.fst.val.1
    (unitIntervalToWDisc hα b).fst.fst.val.1
  have hi2 := unitIntervalZeroWeight_op_integral
    (TauCeti.W1p.gradient (unitIntervalToWDisc hα a).fst.snd.val.1)
    (TauCeti.W1p.gradient (unitIntervalToWDisc hα b).fst.snd.val.1)
  have hi3 := unitIntervalZeroWeight_invOp_integral (unitIntervalToWDisc hα a).snd.val.1
    (unitIntervalToWDisc hα b).snd.val.1
  have h1 : (1 / 24 : ℝ) * ⟪(unitIntervalToWDisc hα a).fst.fst.val.1,
      (unitIntervalToWDisc hα b).fst.fst.val.1⟫_ℝ = a 0 * b 0 := by
    rw [unitIntervalToWDisc_fst_fst, unitIntervalToWDisc_fst_fst, Submodule.coe_smul,
      Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right, hv₁]
    have hs24 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
    linear_combination (a 0 * b 0 / 24) * hs24
  have h2 := unitIntervalToWDisc_val_inner hα a b
  have h3 : (1 / 24 : ℝ) * ⟪TauCeti.W1p.gradient (unitIntervalToWDisc hα a).fst.snd.val.1,
      TauCeti.W1p.gradient (unitIntervalToWDisc hα b).fst.snd.val.1⟫_ℝ =
      (1 / 3 : ℝ) * a 2 * b 2 := by
    rw [unitIntervalToWDisc_grad, unitIntervalToWDisc_grad, real_inner_smul_left,
      real_inner_smul_right, hv₁]
    have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    linear_combination (a 2 * b 2 / 24) * hs8
  have h4 : (24 : ℝ) * ⟪(unitIntervalToWDisc hα a).snd.val.1,
      (unitIntervalToWDisc hα b).snd.val.1⟫_ℝ = a 3 * b 3 := by
    rw [unitIntervalToWDisc_snd, unitIntervalToWDisc_snd, Submodule.coe_smul, Submodule.coe_smul,
      real_inner_smul_left, real_inner_smul_right, hv₁]
    have hs24 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
    have hinv : (Real.sqrt 24)⁻¹ ^ 2 = (1 / 24 : ℝ) := by rw [inv_pow, hs24]; norm_num
    linear_combination (24 * a 3 * b 3) * hinv
  have hR : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  linarith only [inner_weightedDiscreteSpace_eq unitIntervalZeroWeight hα
    (unitIntervalToWDisc hα a) (unitIntervalToWDisc hα b), hi1, hi2, hi3, h1, h2, h3, h4, hR]

private lemma unitIntervalToWDisc_surjective (hα : (0 : ℝ) < 1 / 24) :
    Function.Surjective (unitIntervalToWDisc hα) := fun y ↦ by
  let hmesh := isConformingSimplexMesh_unitIntervalMesh
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  obtain ⟨gp, hgp⟩ := (mem_piecewiseConstVecSubspace_iff_of_conforming hmesh).mp y.fst.fst.val.2
    unitIntervalSimplex (by simp)
  obtain ⟨gl, hgl⟩ := (mem_piecewiseConstVecSubspace_iff_of_conforming hmesh).mp y.snd.val.2
    unitIntervalSimplex (by simp)
  obtain ⟨p_aff, hp_aff, hpae⟩ :=
    (mem_lagrangeP1Subspace_iff_of_conforming hmesh).mp y.fst.snd.val.2
      unitIntervalSimplex (by simp)
  obtain ⟨c₀, g, hcg⟩ := mem_polyFunSubmodule_one_iff_affine.mp hp_aff
  rw [unitIntervalSimplex_interior_eq] at hgp hgl hpae
  let a : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
    ![(Real.sqrt 24)⁻¹ * gp 0, c₀ + g 0 / 2, (Real.sqrt 8)⁻¹ * g 0, Real.sqrt 24 * gl 0]
  have hs24_ne : Real.sqrt 24 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs8_ne : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hvec_coe :
      unitIntervalBasisVec.1 = Lp.const 2 μI (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := rfl
  have hu0_ae : ∀ᵐ x ∂μI, TauCeti.W1p.value unitIntervalBasisU0.1 x = (1 : ℝ) := by
    have hv0 : TauCeti.W1p.value unitIntervalBasisU0.1 = Lp.const 2 μI (1 : ℝ) :=
      TauCeti.W1p.value_const 1
    filter_upwards [hv0 ▸ Lp.coeFn_const 2 μI (1 : ℝ)] with x hx
    exact hx
  have hu1_ae : ∀ᵐ x ∂μI, TauCeti.W1p.value unitIntervalBasisU1.1 x = x 0 - 1 / 2 :=
    intervalLinearPotential.2.1
  refine ⟨a, WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) ?_)⟩
  · apply WeightedFluxSpace.ext; apply Subtype.ext
    change (unitIntervalToWDisc hα a).fst.fst.val.1 = y.fst.fst.val.1
    rw [Lp.ext_iff]
    have hconst : (unitIntervalToWDisc hα a).fst.fst.val.1 =
        gp 0 • Lp.const 2 μI (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [unitIntervalToWDisc_fst_fst, Submodule.coe_smul, hvec_coe]; congr 1
      change Real.sqrt 24 * ((Real.sqrt 24)⁻¹ * gp 0) = gp 0
      exact mul_inv_cancel_left₀ hs24_ne (gp 0)
    rw [hconst]
    filter_upwards [Lp.coeFn_smul (gp 0) (Lp.const 2 μI e₀),
      Lp.coeFn_const 2 μI e₀, hgp] with x hs hc hx
    rw [hs, Pi.smul_apply, hc, hx]; ext i; fin_cases i; simp [e₀]
  · apply WeightedPotentialSpace.ext; apply Subtype.ext
    change (unitIntervalToWDisc hα a).fst.snd.val.1 = y.fst.snd.val.1
    refine TauCeti.W1p.ext_value (Lp.ext_iff.mpr ?_)
    rw [unitIntervalToWDisc_val]
    filter_upwards [Lp.coeFn_add (a 1 • TauCeti.W1p.value unitIntervalBasisU0.1)
        ((Real.sqrt 8 * a 2) • TauCeti.W1p.value unitIntervalBasisU1.1),
      Lp.coeFn_smul (a 1) (TauCeti.W1p.value unitIntervalBasisU0.1),
      Lp.coeFn_smul (Real.sqrt 8 * a 2) (TauCeti.W1p.value unitIntervalBasisU1.1),
      hu0_ae, hu1_ae, hpae] with x hadd hs1 hs2 hc hx hpy
    have ha1 : a 1 = c₀ + g 0 / 2 := rfl
    have ha2 : Real.sqrt 8 * a 2 = g 0 := by
      change Real.sqrt 8 * ((Real.sqrt 8)⁻¹ * g 0) = g 0
      exact mul_inv_cancel_left₀ hs8_ne (g 0)
    have hlhs : (a 1 • TauCeti.W1p.value unitIntervalBasisU0.1 +
        (Real.sqrt 8 * a 2) • TauCeti.W1p.value unitIntervalBasisU1.1) x =
        a 1 * 1 + (Real.sqrt 8 * a 2) * (x 0 - 1 / 2) := by
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hc, hx,
        smul_eq_mul, smul_eq_mul]
    have hg_in : ⟪g, x⟫_ℝ = g 0 * x 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    have hval : TauCeti.W1p.value y.fst.snd.val.1 x = c₀ + g 0 * x 0 := by
      rw [hpy, hcg x, hg_in]
    rw [hlhs, hval, ha1, ha2]; ring
  · apply WeightedMultiplierSpace.ext; apply Subtype.ext
    change (unitIntervalToWDisc hα a).snd.val.1 = y.snd.val.1
    rw [Lp.ext_iff]
    have hconst : (unitIntervalToWDisc hα a).snd.val.1 =
        gl 0 • Lp.const 2 μI (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [unitIntervalToWDisc_snd, Submodule.coe_smul, hvec_coe]; congr 1
      change (Real.sqrt 24)⁻¹ * (Real.sqrt 24 * gl 0) = gl 0
      exact inv_mul_cancel_left₀ hs24_ne (gl 0)
    rw [hconst]
    filter_upwards [Lp.coeFn_smul (gl 0) (Lp.const 2 μI e₀),
      Lp.coeFn_const 2 μI e₀, hgl] with x hs hc hx
    rw [hs, Pi.smul_apply, hc, hx]; ext i; fin_cases i; simp [e₀]

private noncomputable def unitIntervalCoordEquiv (hα : (0 : ℝ) < 1 / 24) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] WeightedDiscreteSpace unitIntervalZeroWeight hα :=
  have hnorm : ∀ a, ‖unitIntervalToWDisc hα a‖ = ‖a‖ := fun a ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact unitIntervalToWDisc_inner hα a a
  have hinj : Function.Injective (unitIntervalToWDisc hα) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun a ha ↦
      norm_eq_zero.mp ((hnorm a).symm.trans (by rw [ha, norm_zero])))
  { toLinearEquiv := LinearEquiv.ofBijective (unitIntervalToWDisc hα)
      ⟨hinj, unitIntervalToWDisc_surjective hα⟩
    norm_map' := hnorm }

private lemma unitIntervalBasisVec_coe :
    unitIntervalBasisVec.1 = Lp.const 2 μI (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := rfl

private lemma unitIntervalCoordEquiv_apply (hα : (0 : ℝ) < 1 / 24)
    (c : EuclideanSpace ℝ (Fin 4)) :
    unitIntervalCoordEquiv hα c = unitIntervalToWDisc hα c := rfl

private lemma unitIntervalCoordEquiv_ht1 (hα : (0 : ℝ) < 1 / 24)
    (c d : EuclideanSpace ℝ (Fin 4)) :
    (1 / 24 : ℝ) *
        ⟪(unitIntervalCoordEquiv hα c).fst.fst.val.1,
          (unitIntervalCoordEquiv hα d).fst.fst.val.1⟫_ℝ =
      c 0 * d 0 := by
  rw [unitIntervalCoordEquiv_apply, unitIntervalCoordEquiv_apply, unitIntervalToWDisc_fst_fst,
    unitIntervalToWDisc_fst_fst, Submodule.coe_smul, Submodule.coe_smul, real_inner_smul_left,
    real_inner_smul_right, unitIntervalBasisVec_coe, interval_inner_e0]
  have hs24 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  linear_combination (c 0 * d 0 / 24) * hs24

private lemma unitIntervalCoordEquiv_ht3 (hα : (0 : ℝ) < 1 / 24)
    (c d : EuclideanSpace ℝ (Fin 4)) :
    ⟪(unitIntervalCoordEquiv hα c).snd.val.1,
        (unitIntervalCoordEquiv hα d).fst.fst.val.1⟫_ℝ =
      c 3 * d 0 := by
  rw [unitIntervalCoordEquiv_apply, unitIntervalCoordEquiv_apply, unitIntervalToWDisc_snd,
    unitIntervalToWDisc_fst_fst, Submodule.coe_smul, Submodule.coe_smul, real_inner_smul_left,
    real_inner_smul_right, unitIntervalBasisVec_coe, interval_inner_e0]
  have hs24_ne : Real.sqrt 24 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  linear_combination (c 3 * d 0) * inv_mul_cancel₀ hs24_ne

private lemma unitIntervalCoordEquiv_ht4 (hα : (0 : ℝ) < 1 / 24)
    (c d : EuclideanSpace ℝ (Fin 4)) :
    ⟪(unitIntervalCoordEquiv hα c).snd.val.1,
        TauCeti.W1p.gradient (unitIntervalCoordEquiv hα d).fst.snd.val.1⟫_ℝ =
      (Real.sqrt 3)⁻¹ * c 3 * d 2 := by
  rw [unitIntervalCoordEquiv_apply, unitIntervalCoordEquiv_apply, unitIntervalToWDisc_snd,
    unitIntervalToWDisc_grad, Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right,
    unitIntervalBasisVec_coe, interval_inner_e0]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs8_ne : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h8_24 : Real.sqrt 8 * (Real.sqrt 24)⁻¹ = (Real.sqrt 3)⁻¹ := by
    have hmul : Real.sqrt 8 * Real.sqrt 3 = Real.sqrt 24 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [← hmul]; field_simp [hs3, hs8_ne]
  linear_combination (c 3 * d 2) * h8_24

private lemma unitIntervalCoordEquiv_ht5 (hα : (0 : ℝ) < 1 / 24)
    (c d : EuclideanSpace ℝ (Fin 4)) :
    ⟪(unitIntervalCoordEquiv hα c).fst.fst.val.1,
        (unitIntervalCoordEquiv hα d).snd.val.1⟫_ℝ =
      c 0 * d 3 :=
  (real_inner_comm _ _).trans ((unitIntervalCoordEquiv_ht3 hα d c).trans (mul_comm (d 3) (c 0)))

private lemma unitIntervalCoordEquiv_ht6 (hα : (0 : ℝ) < 1 / 24)
    (c d : EuclideanSpace ℝ (Fin 4)) :
    ⟪TauCeti.W1p.gradient (unitIntervalCoordEquiv hα c).fst.snd.val.1,
        (unitIntervalCoordEquiv hα d).snd.val.1⟫_ℝ =
      (Real.sqrt 3)⁻¹ * c 2 * d 3 :=
  (real_inner_comm _ _).trans
    ((unitIntervalCoordEquiv_ht4 hα d c).trans (by ring))

private lemma weightedExactPrecondOp_unitIntervalCoordEquiv (hα : (0 : ℝ) < 1 / 24)
    (c : EuclideanSpace ℝ (Fin 4)) :
    weightedExactPrecondOp unitIntervalZeroWeight isConformingSimplexMesh_unitIntervalMesh hα
        (unitIntervalCoordEquiv hα c) =
      unitIntervalCoordEquiv hα (WithLp.toLp 2 (unitIntervalCoordMatrix c)) := by
  let hmesh := isConformingSimplexMesh_unitIntervalMesh
  let Φ := unitIntervalCoordEquiv hα
  apply ext_inner_right ℝ; intro y
  obtain ⟨d, rfl⟩ := Φ.surjective y
  have hL : ⟪weightedExactPrecondOp unitIntervalZeroWeight hmesh hα (Φ c), Φ d⟫_ℝ =
      weightedSaddleOp unitIntervalZeroWeight hα (Φ c) (Φ d) := by
    rw [weightedExactPrecondOp_apply, weightedExactPrecond_def_pairing, weightedSaddleEquiv_apply]
  have hR : ⟪Φ (WithLp.toLp 2 (unitIntervalCoordMatrix c)), Φ d⟫_ℝ =
      (c 0 - c 3) * d 0 + c 1 * d 1 + ((2 / 3) * c 2 + (Real.sqrt 3)⁻¹ * c 3) * d 2 +
        (-c 0 + (Real.sqrt 3)⁻¹ * c 2) * d 3 := by
    rw [Φ.inner_map_map, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, unitIntervalCoordMatrix,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have ht1 := unitIntervalCoordEquiv_ht1 hα c d
  have ht2 : ⟪TauCeti.W1p.value (Φ c).fst.snd.val.1,
      TauCeti.W1p.value (Φ d).fst.snd.val.1⟫_ℝ = c 1 * d 1 + (2 / 3 : ℝ) * c 2 * d 2 := by
    rw [show Φ c = unitIntervalToWDisc hα c from rfl,
      show Φ d = unitIntervalToWDisc hα d from rfl]
    exact unitIntervalToWDisc_val_inner hα c d
  have ht3 := unitIntervalCoordEquiv_ht3 hα c d
  have ht4 := unitIntervalCoordEquiv_ht4 hα c d
  have ht5 := unitIntervalCoordEquiv_ht5 hα c d
  have ht6 := unitIntervalCoordEquiv_ht6 hα c d
  have hi1 := unitIntervalZeroWeight_op_integral (Φ c).fst.fst.val.1 (Φ d).fst.fst.val.1
  have hSaddle := weightedSaddleOp_apply unitIntervalZeroWeight hα (Φ c) (Φ d)
  have hPrimal := weightedPrimalForm_apply unitIntervalZeroWeight hα (Φ c).fst (Φ d).fst
  have hFlux := WeightedFluxSpace.inner_eq unitIntervalZeroWeight hα (Φ c).fst.fst (Φ d).fst.fst
  have hC1 := weightedConstraintForm_apply unitIntervalZeroWeight hα (Φ d).fst (Φ c).snd
  have hC2 := weightedConstraintForm_apply unitIntervalZeroWeight hα (Φ c).fst (Φ d).snd
  have hCom1 : ⟪(Φ d).fst.fst.val.1, (Φ c).snd.val.1⟫_ℝ = c 3 * d 0 :=
    (real_inner_comm _ _).trans ht3
  have hCom2 : ⟪TauCeti.W1p.gradient (Φ d).fst.snd.val.1, (Φ c).snd.val.1⟫_ℝ =
      (Real.sqrt 3)⁻¹ * c 3 * d 2 :=
    (real_inner_comm _ _).trans ht4
  linarith only [hL, hR, hSaddle, hPrimal, hFlux, hC1, hC2, hi1, ht1, ht2, hCom1, hCom2, ht5, ht6]

private lemma unitIntervalOpNorm_bounds (hα : (0 : ℝ) < 1 / 24) :
    let T := weightedExactPrecondOp unitIntervalZeroWeight isConformingSimplexMesh_unitIntervalMesh
      hα
    1 ≤ T.condNumber ∧ T.condNumber ≤ 21 / 8 := by
  let hmesh := isConformingSimplexMesh_unitIntervalMesh
  let T := weightedExactPrecondOp unitIntervalZeroWeight hmesh hα
  let Φ := unitIntervalCoordEquiv hα
  have hΦT := weightedExactPrecondOp_unitIntervalCoordEquiv hα
  have := finiteDimensional_weightedDiscreteSpace unitIntervalZeroWeight hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WeightedDiscreteSpace unitIntervalZeroWeight hα)
  have := nontrivial_weightedDiscreteSpace unitIntervalZeroWeight hmesh hα
  have hT_norm :
      ‖(T : WeightedDiscreteSpace unitIntervalZeroWeight hα →L[ℝ]
          WeightedDiscreteSpace unitIntervalZeroWeight hα)‖ ≤ (7 / 4 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    obtain ⟨c, rfl⟩ := Φ.surjective y
    refine le_of_sq_le_sq ?_ (by positivity)
    have hTΦ : T (Φ c) = Φ (WithLp.toLp 2 (unitIntervalCoordMatrix c)) := hΦT c
    change ‖T (Φ c)‖ ^ 2 ≤ (7 / 4 * ‖Φ c‖) ^ 2
    rw [hTΦ, Φ.norm_map, Φ.norm_map, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp] using
      (unitIntervalCoordMatrix_upper c).trans_eq (by norm_num)
  have hTinv_norm :
      ‖(T.symm : WeightedDiscreteSpace unitIntervalZeroWeight hα →L[ℝ]
          WeightedDiscreteSpace unitIntervalZeroWeight hα)‖ ≤ (2 / 3 : ℝ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    obtain ⟨c, hc⟩ := Φ.surjective (T.symm y)
    have hy : y = Φ (WithLp.toLp 2 (unitIntervalCoordMatrix c)) := by
      rw [← hΦT c, hc, T.apply_symm_apply]
    refine le_of_sq_le_sq ?_ (by positivity)
    change ‖T.symm y‖ ^ 2 ≤ ((2 / 3 : ℝ)⁻¹ * ‖y‖) ^ 2
    rw [← hc, hy, Φ.norm_map, Φ.norm_map, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hlow := unitIntervalCoordMatrix_lower c
    simp only [Real.norm_eq_abs, sq_abs] at hlow ⊢
    linarith only [hlow]
  exact ⟨T.one_le_condNumber,
    (T.condNumber_le_of_bounds (by norm_num) hT_norm hTinv_norm).trans_eq (by norm_num)⟩

private lemma exists_unitIntervalZero_minres_counterexample (hα : (0 : ℝ) < 1 / 24) :
    let hmesh := isConformingSimplexMesh_unitIntervalMesh
    ∃ (x x₀ : WeightedDiscreteSpace unitIntervalZeroWeight hα),
      let hB := isRieszPreconditioner_weightedExactPrecond unitIntervalZeroWeight hmesh hα
      let A := weightedSaddleEquiv unitIntervalZeroWeight hmesh hα
      let x₁ := weightedPrecondMinresIterate unitIntervalZeroWeight hmesh hα hB A (A x) x₀ 1
      let κ := (weightedExactPrecondOp unitIntervalZeroWeight hmesh hα).condNumber
      1 ≤ κ ∧ κ ≤ 21 / 8 ∧
      0 < Real.sqrt (A (x - x₀)
        (weightedExactPrecond unitIntervalZeroWeight hmesh hα (A (x - x₀)))) ∧
      2 * ((κ - 1) / (κ + 1)) ^ 1 *
          Real.sqrt (A (x - x₀)
            (weightedExactPrecond unitIntervalZeroWeight hmesh hα (A (x - x₀)))) <
        Real.sqrt (A (x - x₁)
          (weightedExactPrecond unitIntervalZeroWeight hmesh hα (A (x - x₁)))) := by
  let hmesh := isConformingSimplexMesh_unitIntervalMesh
  let T := weightedExactPrecondOp unitIntervalZeroWeight hmesh hα
  have := finiteDimensional_weightedDiscreteSpace unitIntervalZeroWeight hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WeightedDiscreteSpace unitIntervalZeroWeight hα)
  have := nontrivial_weightedDiscreteSpace unitIntervalZeroWeight hmesh hα
  let Φ := unitIntervalCoordEquiv hα
  have hΦT := weightedExactPrecondOp_unitIntervalCoordEquiv hα
  obtain ⟨hκ1, hκ2⟩ := unitIntervalOpNorm_bounds hα
  let x : WeightedDiscreteSpace unitIntervalZeroWeight hα :=
    Φ (WithLp.toLp 2 ![(1 : ℝ), 2 / 3, 0, 1])
  let hB := isRieszPreconditioner_weightedExactPrecond unitIntervalZeroWeight hmesh hα
  let A := weightedSaddleEquiv unitIntervalZeroWeight hmesh hα
  let T' := A.trans hB.toEquiv
  have hTT' : ∀ y, T' y = T y := fun y ↦ by
    change hB.toEquiv (A y) = _
    rw [hB.toEquiv_apply]
    exact (weightedExactPrecondOp_apply unitIntervalZeroWeight hmesh hα y).symm
  have hres_eq (y : WeightedDiscreteSpace unitIntervalZeroWeight hα) :
      Real.sqrt (A y (weightedExactPrecond unitIntervalZeroWeight hmesh hα (A y))) = ‖T y‖ := by
    have hp : A y (weightedExactPrecond unitIntervalZeroWeight hmesh hα (A y)) = ‖T y‖ ^ 2 := by
      have hTy : weightedExactPrecond unitIntervalZeroWeight hmesh hα (A y) = T y :=
        (weightedExactPrecondOp_apply unitIntervalZeroWeight hmesh hα y).symm
      rw [hTy, ← weightedExactPrecond_def_pairing unitIntervalZeroWeight hmesh hα (A y) (T y),
        hTy, real_inner_self_eq_norm_sq]
    rw [hp, Real.sqrt_sq (norm_nonneg _)]
  have hTx : T x = Φ (WithLp.toLp 2 ![0, 2 / 3, (Real.sqrt 3)⁻¹, -1]) := by
    change weightedExactPrecondOp unitIntervalZeroWeight hmesh hα (Φ _) = _
    rw [hΦT]
    apply congrArg Φ; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [unitIntervalCoordMatrix]
  have hTTx : T (T x) = Φ (WithLp.toLp 2 ![1, 2 / 3, -(3 * Real.sqrt 3)⁻¹, 1 / 3]) := by
    rw [hTx]
    change weightedExactPrecondOp unitIntervalZeroWeight hmesh hα (Φ _) = _
    rw [hΦT]
    apply congrArg Φ; apply WithLp.ofLp_injective 2; ext i
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    fin_cases i
    · simp [unitIntervalCoordMatrix]
    · simp [unitIntervalCoordMatrix]
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, unitIntervalCoordMatrix]
      field_simp [hs3_ne]; norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, unitIntervalCoordMatrix]
      rw [neg_zero, zero_add, ← mul_inv, hsq3]; norm_num
  have horth : ⟪T (T x), T x⟫_ℝ = 0 := by
    rw [hTTx, hTx, Φ.inner_map_map, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3 : (Real.sqrt 3)⁻¹ * -(3 * Real.sqrt 3)⁻¹ = -(1 / 9 : ℝ) := by
      calc (Real.sqrt 3)⁻¹ * -(3 * Real.sqrt 3)⁻¹
          = -(3 * (Real.sqrt 3 * Real.sqrt 3))⁻¹ := by rw [mul_neg, ← mul_inv]; ring_nf
        _ = -(1 / 9 : ℝ) := by rw [hsq3]; norm_num
    linarith only [h3]
  have hx₀_norm : ‖T (x - 0)‖ = 4 / 3 := by
    rw [sub_zero, hTx, Φ.norm_map, PiLp.norm_eq_of_L2,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    refine congrArg Real.sqrt ?_
    rw [Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hinv3 : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith only [hinv3]
  let x₁ := weightedPrecondMinresIterate unitIntervalZeroWeight hmesh hα hB A (A x) 0 1
  have hx₁_mem : x₁ ∈ ℝ ∙ T x := by
    have hm := ContinuousLinearMap.precondMinresIterate_sub_mem_krylovSubspace hB A (A x) 0 1
    rw [← weightedPrecondMinresIterate_eq unitIntervalZeroWeight hmesh hα] at hm
    change x₁ - 0 ∈ Module.End.krylovSubspace
      (T' : WeightedDiscreteSpace unitIntervalZeroWeight hα →ₗ[ℝ]
        WeightedDiscreteSpace unitIntervalZeroWeight hα)
      (weightedExactPrecond unitIntervalZeroWeight hmesh hα (A x - A 0)) 1 at hm
    rw [sub_zero, map_zero, sub_zero] at hm
    have hBx : weightedExactPrecond unitIntervalZeroWeight hmesh hα (A x) = T x :=
      (weightedExactPrecondOp_apply unitIntervalZeroWeight hmesh hα x).symm
    rw [hBx, Module.End.krylovSubspace_one] at hm
    exact hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx₁_mem
  have hx₁_ge : ‖T (x - 0)‖ ≤ ‖T (x - x₁)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [sub_zero]
    have hsplit : T (x - x₁) = T x - c • T (T x) := by
      rw [map_sub, ← hc, map_smul]
    have horth' : ⟪T x, T (T x)⟫_ℝ = 0 := (real_inner_comm _ _).trans horth
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, horth', mul_zero, mul_zero, sub_zero,
      norm_smul]
    nlinarith only [sq_nonneg (‖c‖ * ‖T (T x)‖)]
  refine ⟨x, 0, hκ1, hκ2, ?_, ?_⟩
  · rw [hres_eq, hx₀_norm]; norm_num
  · rw [hres_eq, hres_eq, hx₀_norm]
    have hrat : (T.condNumber - 1) / (T.condNumber + 1) ≤ (13 / 29 : ℝ) := by
      have hden : 0 < T.condNumber + 1 := by linarith
      rw [div_le_iff₀ hden]; linarith only [hκ2]
    have hlt1 : 2 * ((T.condNumber - 1) / (T.condNumber + 1)) ^ 1 * (4 / 3 : ℝ) < 4 / 3 := by
      rw [pow_one]; nlinarith only [hrat]
    exact hlt1.trans_le (hx₀_norm ▸ hx₁_ge)

private lemma unitIntervalZeroWeight_eq :
    unitIntervalZeroWeight =
      newtonEllipticWeight isConformingSimplexMesh_unitIntervalMesh zero_lt_one 0 := rfl

private lemma weightedMinresCounterexample_transport
    {M₁ M₂ : EllipticWeight unitIntervalOpens unitIntervalMesh} (hM : M₁ = M₂)
    (hα : (0 : ℝ) < 1 / 24) :
    let hmesh := isConformingSimplexMesh_unitIntervalMesh
    (∃ (x x₀ : WeightedDiscreteSpace M₁ hα),
      let hB := isRieszPreconditioner_weightedExactPrecond M₁ hmesh hα
      let A := weightedSaddleEquiv M₁ hmesh hα
      let x₁ := weightedPrecondMinresIterate M₁ hmesh hα hB A (A x) x₀ 1
      let κ := (weightedExactPrecondOp M₁ hmesh hα).condNumber
      1 ≤ κ ∧ κ ≤ 21 / 8 ∧
      0 < Real.sqrt (A (x - x₀) (weightedExactPrecond M₁ hmesh hα (A (x - x₀)))) ∧
      2 * ((κ - 1) / (κ + 1)) ^ 1 *
          Real.sqrt (A (x - x₀) (weightedExactPrecond M₁ hmesh hα (A (x - x₀)))) <
        Real.sqrt (A (x - x₁) (weightedExactPrecond M₁ hmesh hα (A (x - x₁))))) →
    (∃ (x x₀ : WeightedDiscreteSpace M₂ hα),
      let hB := isRieszPreconditioner_weightedExactPrecond M₂ hmesh hα
      let A := weightedSaddleEquiv M₂ hmesh hα
      let x₁ := weightedPrecondMinresIterate M₂ hmesh hα hB A (A x) x₀ 1
      let κ := (weightedExactPrecondOp M₂ hmesh hα).condNumber
      1 ≤ κ ∧ κ ≤ 21 / 8 ∧
      0 < Real.sqrt (A (x - x₀) (weightedExactPrecond M₂ hmesh hα (A (x - x₀)))) ∧
      2 * ((κ - 1) / (κ + 1)) ^ 1 *
          Real.sqrt (A (x - x₀) (weightedExactPrecond M₂ hmesh hα (A (x - x₀)))) <
        Real.sqrt (A (x - x₁) (weightedExactPrecond M₂ hmesh hα (A (x - x₁))))) := by
  subst hM; exact id

/-- **Refutation of the linear $2((\kappa - 1)/(\kappa + 1))^m$ claim in Theorem 5.2
(`README.md#formalization-notes`)**: on the 1D single-simplex mesh `unitIntervalMesh` with
$\alpha = 1/24, \beta = 1, r = 0$, we have $1 \le \kappa(\mathcal{B}_h \mathcal{A}_h) \le 21/8 < 3$,
yet at $m = 1$ there exists a nonzero initial residual achieving exact stagnation
$\|r^1\|_{\mathcal{B}_h} = \|r^0\|_{\mathcal{B}_h} >
2 ((\kappa - 1) / (\kappa + 1))^1 \|r^0\|_{\mathcal{B}_h}$. -/
theorem exists_discreteExactPrecond_minres_linear_chebyshev_counterexample :
    let hmesh := isConformingSimplexMesh_unitIntervalMesh
    let hα : (0 : ℝ) < 1 / 24 := by norm_num
    let r : piecewiseConstVecSubspace unitIntervalOpens unitIntervalMesh := 0
    ∃ (x x₀ : NewtonWeightedSpace hmesh hα zero_lt_one r),
      let hB := isRieszPreconditioner_discreteExactPrecond hmesh hα zero_lt_one r
      let A := discreteSaddleEquiv hmesh hα zero_lt_one r
      let x₁ := weightedPrecondMinresIterate (newtonEllipticWeight hmesh zero_lt_one r)
        hmesh hα hB A (A x) x₀ 1
      let κ := (discreteExactPrecondOp hmesh hα zero_lt_one r).condNumber
      1 ≤ κ ∧ κ ≤ 21 / 8 ∧
      0 < Real.sqrt (A (x - x₀) (discreteExactPrecond hmesh hα zero_lt_one r (A (x - x₀)))) ∧
      2 * ((κ - 1) / (κ + 1)) ^ 1 *
          Real.sqrt (A (x - x₀) (discreteExactPrecond hmesh hα zero_lt_one r (A (x - x₀)))) <
        Real.sqrt (A (x - x₁) (discreteExactPrecond hmesh hα zero_lt_one r (A (x - x₁)))) :=
  weightedMinresCounterexample_transport unitIntervalZeroWeight_eq (by norm_num)
    (exists_unitIntervalZero_minres_counterexample (by norm_num))

private lemma exists_unitIntervalZero_inexact_minres_counterexample (hα : (0 : ℝ) < 1 / 24) :
    let hmesh := isConformingSimplexMesh_unitIntervalMesh
    ∃ (S_tilde : StrongDual ℝ (WPot unitIntervalZeroWeight hα) →L[ℝ]
          WPot unitIntervalZeroWeight hα)
      (hS : IsSpectrallyEquivalentInvElliptic unitIntervalZeroWeight hmesh hα S_tilde 1 1)
      (x x₀ : WeightedDiscreteSpace unitIntervalZeroWeight hα),
      let hB := isRieszPreconditioner_weightedInexactPrecond
        unitIntervalZeroWeight hmesh hα hS
      let A := weightedSaddleEquiv unitIntervalZeroWeight hmesh hα
      let x₁ := weightedPrecondMinresIterate unitIntervalZeroWeight
        hmesh hα hB A (A x) x₀ 1
      let κ := (weightedInexactPrecondOp unitIntervalZeroWeight hmesh hα hS).condNumber
      1 ≤ κ ∧ κ ≤ 21 / 8 ∧
      0 < Real.sqrt (A (x - x₀) (weightedInexactPrecond unitIntervalZeroWeight hmesh hα S_tilde
        (A (x - x₀)))) ∧
      2 * ((κ - 1) / (κ + 1)) ^ 1 * Real.sqrt (A (x - x₀)
          (weightedInexactPrecond unitIntervalZeroWeight hmesh hα S_tilde (A (x - x₀)))) <
        Real.sqrt (A (x - x₁) (weightedInexactPrecond unitIntervalZeroWeight hmesh hα S_tilde
          (A (x - x₁)))) := by
  dsimp only
  let hmesh := isConformingSimplexMesh_unitIntervalMesh
  let M := unitIntervalZeroWeight
  have := finiteDimensional_weightedFluxSpace M hmesh hα
  have := finiteDimensional_weightedPotentialSpace M hmesh hα
  have := finiteDimensional_weightedMultiplierSpace M hmesh hα
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WeightedFluxSpace M hα)
  have := FiniteDimensional.completeSpace ℝ (WPot M hα)
  have := FiniteDimensional.completeSpace ℝ (WeightedMultiplierSpace M hα)
  have := FiniteDimensional.completeSpace ℝ (WeightedDiscreteSpace M hα)
  let S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα :=
    ((ellipticBlockEquiv M hmesh hα).symm : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα)
  have hS_eq : ∀ φ : StrongDual ℝ (WPot M hα),
      S_tilde φ = (InnerProductSpace.toDual ℝ (WPot M hα)).symm φ := fun φ ↦ by
    apply ext_inner_right ℝ; intro v
    have h1 : ⟪S_tilde φ, v⟫_ℝ = ellipticBlockOp M hα (S_tilde φ) v :=
      (ellipticBlockOp_eq_inner M hα _ _).symm
    have h2 : ellipticBlockOp M hα (S_tilde φ) v = ellipticBlockEquiv M hmesh hα (S_tilde φ) v :=
      (ellipticBlockEquiv_apply M hmesh hα _ _).symm
    have h3 : ellipticBlockEquiv M hmesh hα (S_tilde φ) v = φ v := by
      change (ellipticBlockEquiv M hmesh hα ((ellipticBlockEquiv M hmesh hα).symm φ)) v = φ v
      rw [ContinuousLinearEquiv.apply_symm_apply]
    exact h1.trans (h2.trans (h3.trans InnerProductSpace.toDual_symm_apply.symm))
  have hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde 1 1 := by
    rw [isSpectrallyEquivalentInvElliptic_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun φ ψ ↦ ?_, fun φ ↦ ?_⟩
    · rw [hS_eq φ, hS_eq ψ, ← InnerProductSpace.toDual_symm_apply,
        ← InnerProductSpace.toDual_symm_apply, real_inner_comm]
    · simp only [one_mul]; exact ⟨le_rfl, le_rfl⟩
  have hB_eq : weightedInexactPrecond M hmesh hα S_tilde = weightedExactPrecond M hmesh hα := by
    ext φ; apply ext_inner_right ℝ; intro y
    let ψ : StrongDual ℝ (WeightedDiscreteSpace M hα) :=
      InnerProductSpace.toDual ℝ (WeightedDiscreteSpace M hα) y
    have hp := weightedInexactPrecond_pairing M hmesh hα S_tilde ψ φ
    rw [show ⟪weightedInexactPrecond M hmesh hα S_tilde φ, y⟫_ℝ =
        ψ (weightedInexactPrecond M hmesh hα S_tilde φ) from by
      rw [real_inner_comm]; exact (InnerProductSpace.toDual_apply_apply).symm, hp, hS_eq]
    let z := weightedExactPrecond M hmesh hα φ
    have hz1 : (InnerProductSpace.toDual ℝ (WeightedFluxSpace M hα)).symm (φ.comp (fluxInjL M hα))
        = z.fst.fst := by
      apply ext_inner_right ℝ; intro p
      rw [InnerProductSpace.toDual_symm_apply]; change φ (fluxInjL M hα p) = _
      rw [← weightedExactPrecond_def_pairing M hmesh hα φ (fluxInjL M hα p)]
      change ⟪z, fluxInjL M hα p⟫_ℝ = _
      rw [WithLp.prod_inner_apply (𝕜 := ℝ), WithLp.prod_inner_apply (𝕜 := ℝ), fluxInjL_apply]
      simp
    have hz2 : (InnerProductSpace.toDual ℝ (WPot M hα)).symm (φ.comp (potInjL M hα)) =
        z.fst.snd := by
      apply ext_inner_right ℝ; intro u
      rw [InnerProductSpace.toDual_symm_apply]; change φ (potInjL M hα u) = _
      rw [← weightedExactPrecond_def_pairing M hmesh hα φ (potInjL M hα u)]
      change ⟪z, potInjL M hα u⟫_ℝ = _
      rw [WithLp.prod_inner_apply (𝕜 := ℝ), WithLp.prod_inner_apply (𝕜 := ℝ), potInjL_apply]
      simp
    have hz3 : (InnerProductSpace.toDual ℝ (WeightedMultiplierSpace M hα)).symm
        (φ.comp (multInjL M hα)) = z.snd := by
      apply ext_inner_right ℝ; intro lam
      rw [InnerProductSpace.toDual_symm_apply]; change φ (multInjL M hα lam) = _
      rw [← weightedExactPrecond_def_pairing M hmesh hα φ (multInjL M hα lam)]
      change ⟪z, multInjL M hα lam⟫_ℝ = _
      rw [WithLp.prod_inner_apply (𝕜 := ℝ), multInjL_apply]
      simp
    have ha1 : ψ (fluxInjL M hα z.fst.fst) = ⟪z.fst.fst, y.fst.fst⟫_ℝ := by
      simp only [ψ, InnerProductSpace.toDual_apply_apply]
      rw [WithLp.prod_inner_apply (𝕜 := ℝ), WithLp.prod_inner_apply (𝕜 := ℝ), fluxInjL_apply]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_zero_right, add_zero]
      exact real_inner_comm _ _
    have ha2 : ψ (potInjL M hα z.fst.snd) = ⟪z.fst.snd, y.fst.snd⟫_ℝ := by
      simp only [ψ, InnerProductSpace.toDual_apply_apply]
      rw [WithLp.prod_inner_apply (𝕜 := ℝ), WithLp.prod_inner_apply (𝕜 := ℝ), potInjL_apply]
      simp only [WithLp.ofLp_fst, inner_zero_right, WithLp.ofLp_snd, zero_add, add_zero]
      exact real_inner_comm _ _
    have ha3 : ψ (multInjL M hα z.snd) = ⟪z.snd, y.snd⟫_ℝ := by
      simp only [ψ, InnerProductSpace.toDual_apply_apply]
      rw [WithLp.prod_inner_apply (𝕜 := ℝ), multInjL_apply]
      simp only [WithLp.ofLp_fst, inner_zero_right, WithLp.ofLp_snd, zero_add]
      exact real_inner_comm _ _
    rw [hz1, hz2, hz3]
    change ψ (fluxInjL M hα z.fst.fst) + ψ (potInjL M hα z.fst.snd) +
      ψ (multInjL M hα z.snd) = ⟪z, y⟫_ℝ
    rw [ha1, ha2, ha3, WithLp.prod_inner_apply (𝕜 := ℝ), WithLp.prod_inner_apply (𝕜 := ℝ)]
    rfl
  have hOp_eq :
      weightedInexactPrecondOp M hmesh hα hS = weightedExactPrecondOp M hmesh hα := by
    ext y; rw [weightedInexactPrecondOp_apply, hB_eq]
    exact (weightedExactPrecondOp_apply M hmesh hα y).symm
  obtain ⟨x, x₀, hκ1, hκ2, hpos, hlt⟩ :=
    exists_unitIntervalZero_minres_counterexample hα
  have hcongr : ∀ {c₁₁ c₁₂ c₂₁ c₂₂ : ℝ}
      (B₁ B₂ : StrongDual ℝ (WeightedDiscreteSpace M hα) →L[ℝ] WeightedDiscreteSpace M hα)
      (h₁ : B₁.IsRieszPreconditioner c₁₁ c₁₂) (h₂ : B₂.IsRieszPreconditioner c₂₁ c₂₂),
      c₁₁ = c₂₁ → c₁₂ = c₂₂ → B₁ = B₂ →
      h₁.precondMinresIterate (weightedSaddleEquiv M hmesh hα)
        (weightedSaddleEquiv M hmesh hα x) x₀ 1 =
      h₂.precondMinresIterate (weightedSaddleEquiv M hmesh hα)
        (weightedSaddleEquiv M hmesh hα x) x₀ 1 := by
    intro c₁₁ c₁₂ c₂₁ c₂₂ B₁ B₂ h₁ h₂ hc₁ hc₂ heq
    subst hc₁; subst hc₂; subst heq; rfl
  have hiter :
      weightedPrecondMinresIterate M hmesh hα
        (isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS)
        (weightedSaddleEquiv M hmesh hα)
        (weightedSaddleEquiv M hmesh hα x) x₀ 1 =
      weightedPrecondMinresIterate M hmesh hα
        (isRieszPreconditioner_weightedExactPrecond M hmesh hα)
        (weightedSaddleEquiv M hmesh hα)
        (weightedSaddleEquiv M hmesh hα x) x₀ 1 := by
    rw [weightedPrecondMinresIterate_eq, weightedPrecondMinresIterate_eq]
    exact hcongr _ _ _ _ (by simp) (by simp) hB_eq
  refine ⟨S_tilde, hS, x, x₀, ?_, ?_, ?_, ?_⟩
  · rw [hOp_eq]; exact hκ1
  · rw [hOp_eq]; exact hκ2
  · rw [hB_eq]; exact hpos
  · rw [hiter, hOp_eq, hB_eq]; exact hlt

private lemma weightedInexactMinresCounterexample_transport
    {M₁ M₂ : EllipticWeight unitIntervalOpens unitIntervalMesh} (hM : M₁ = M₂)
    (hα : (0 : ℝ) < 1 / 24) :
    let hmesh := isConformingSimplexMesh_unitIntervalMesh
    (∃ (S_tilde : StrongDual ℝ (WPot M₁ hα) →L[ℝ] WPot M₁ hα)
      (hS : IsSpectrallyEquivalentInvElliptic M₁ hmesh hα S_tilde 1 1)
      (x x₀ : WeightedDiscreteSpace M₁ hα),
      let hB := isRieszPreconditioner_weightedInexactPrecond M₁ hmesh hα hS
      let A := weightedSaddleEquiv M₁ hmesh hα
      let x₁ := weightedPrecondMinresIterate M₁ hmesh hα hB A (A x) x₀ 1
      let κ := (weightedInexactPrecondOp M₁ hmesh hα hS).condNumber
      1 ≤ κ ∧ κ ≤ 21 / 8 ∧
      0 < Real.sqrt (A (x - x₀) (weightedInexactPrecond M₁ hmesh hα S_tilde (A (x - x₀)))) ∧
      2 * ((κ - 1) / (κ + 1)) ^ 1 * Real.sqrt (A (x - x₀)
          (weightedInexactPrecond M₁ hmesh hα S_tilde (A (x - x₀)))) <
        Real.sqrt (A (x - x₁) (weightedInexactPrecond M₁ hmesh hα S_tilde (A (x - x₁))))) →
    (∃ (S_tilde : StrongDual ℝ (WPot M₂ hα) →L[ℝ] WPot M₂ hα)
      (hS : IsSpectrallyEquivalentInvElliptic M₂ hmesh hα S_tilde 1 1)
      (x x₀ : WeightedDiscreteSpace M₂ hα),
      let hB := isRieszPreconditioner_weightedInexactPrecond M₂ hmesh hα hS
      let A := weightedSaddleEquiv M₂ hmesh hα
      let x₁ := weightedPrecondMinresIterate M₂ hmesh hα hB A (A x) x₀ 1
      let κ := (weightedInexactPrecondOp M₂ hmesh hα hS).condNumber
      1 ≤ κ ∧ κ ≤ 21 / 8 ∧
      0 < Real.sqrt (A (x - x₀) (weightedInexactPrecond M₂ hmesh hα S_tilde (A (x - x₀)))) ∧
      2 * ((κ - 1) / (κ + 1)) ^ 1 * Real.sqrt (A (x - x₀)
          (weightedInexactPrecond M₂ hmesh hα S_tilde (A (x - x₀)))) <
        Real.sqrt (A (x - x₁) (weightedInexactPrecond M₂ hmesh hα S_tilde (A (x - x₁))))) := by
  subst hM; exact id

/-- **Refutation of the linear $2((\kappa - 1)/(\kappa + 1))^m$ claim in Theorem 5.3
(`README.md#formalization-notes`)**: with exact elliptic block inverse $S_{\mathbf{r}, h}^{-1}$
($c_{1, s} = c_{2, s} = 1$), the inexact block preconditioner coincides with $\mathcal{B}_h$,
inheriting the 1D `m = 1` counterexample. -/
theorem exists_discreteInexactPrecond_minres_linear_chebyshev_counterexample :
    let hmesh := isConformingSimplexMesh_unitIntervalMesh
    let hα : (0 : ℝ) < 1 / 24 := by norm_num
    let r : piecewiseConstVecSubspace unitIntervalOpens unitIntervalMesh := 0
    ∃ (S_tilde : StrongDual ℝ (WPot (newtonEllipticWeight hmesh zero_lt_one r) hα) →L[ℝ]
          WPot (newtonEllipticWeight hmesh zero_lt_one r) hα)
      (hS : IsSpectrallyEquivalentInvElliptic (newtonEllipticWeight hmesh zero_lt_one r)
          hmesh hα S_tilde 1 1)
      (x x₀ : NewtonWeightedSpace hmesh hα zero_lt_one r),
      let hB := isRieszPreconditioner_weightedInexactPrecond
        (newtonEllipticWeight hmesh zero_lt_one r) hmesh hα hS
      let A := discreteSaddleEquiv hmesh hα zero_lt_one r
      let x₁ := weightedPrecondMinresIterate (newtonEllipticWeight hmesh zero_lt_one r)
        hmesh hα hB A (A x) x₀ 1
      let κ := (weightedInexactPrecondOp (newtonEllipticWeight hmesh zero_lt_one r)
        hmesh hα hS).condNumber
      1 ≤ κ ∧ κ ≤ 21 / 8 ∧
      0 < Real.sqrt (A (x - x₀) (discreteInexactPrecond hmesh hα zero_lt_one r S_tilde
        (A (x - x₀)))) ∧
      2 * ((κ - 1) / (κ + 1)) ^ 1 * Real.sqrt (A (x - x₀)
          (discreteInexactPrecond hmesh hα zero_lt_one r S_tilde (A (x - x₀)))) <
        Real.sqrt (A (x - x₁) (discreteInexactPrecond hmesh hα zero_lt_one r S_tilde
          (A (x - x₁)))) :=
  weightedInexactMinresCounterexample_transport unitIntervalZeroWeight_eq (by norm_num)
    (exists_unitIntervalZero_inexact_minres_counterexample (by norm_num))

end MinresCounterexample

end Papers.arxiv_2208_01390
