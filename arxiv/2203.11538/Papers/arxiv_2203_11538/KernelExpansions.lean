module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Kanduc, "Isoparametric singularity
   extraction technique for 3D potential problems in BEM", arXiv:2203.11538,
   https://arxiv.org/abs/2203.11538, DOI: https://doi.org/10.1016/j.cma.2022.115271. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.NumericalAnalysis.BoundaryElement.Kernel3D
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2203_11538.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# 3D BEM Kernel Expansions and Taylor Polynomials (Sections 2.1–2.2, Part 1)

Formalization of Sections 2.1–2.2 (Part 1) of Kanduč (`arXiv:2203.11538`, eqs. (3)–(17)):
3D single- and double-layer kernels `𝒢`, `ℋ`, `ℋ̄ = ℋ J`, eqs. `(11)`–`(12)` missing `1/(4π)`
discrepancy, multi-index Taylor coefficients `a_α`, `c_α`, `d_α`, homogeneous polynomials
`P_ℓ`, `Q_ℓ`, analytic Cauchy bounds, explicit leading terms `gTerm1`–`gTerm3` and
`hTerm1`–`hTerm3`, `singleLayerKernelSeries`, `doubleLayerKernelSeries`, and line restriction.
-/

public section

namespace Papers.arxiv_2203_11538

open scoped Nat

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: 3D Single- and Double-Layer Kernels (Eqs. (3), (11)–(12)) -/

/-- 3D single-layer potential kernel `𝒢(x, y) = 1 / (4π ‖x - y‖)` (eq. (3)). -/
noncomputable def singleLayerKernel3D (x y : ℝ³) : ℝ := TauCeti.newtonianKernel 3 (x - y)

lemma singleLayerKernel3D_def (x y : ℝ³) :
    singleLayerKernel3D x y = TauCeti.newtonianKernel 3 (x - y) := by rfl

lemma singleLayerKernel3D_eq (x y : ℝ³) :
    singleLayerKernel3D x y = (4 * Real.pi * ‖x - y‖)⁻¹ := by
  rw [singleLayerKernel3D_def, TauCeti.newtonianKernel_three]

lemma singleLayerKernel3D_eq_neg_greenKernel3D (x y : ℝ³) :
    singleLayerKernel3D x y = -BoundaryElement.greenKernel3D (x - y) := by
  rw [singleLayerKernel3D_def, BoundaryElement.greenKernel3D_eq_neg_newtonianKernel_three, neg_neg]

lemma four_pi_mul_singleLayerKernel3D (x y : ℝ³) :
    4 * Real.pi * singleLayerKernel3D x y = ‖x - y‖⁻¹ := by
  rw [singleLayerKernel3D_eq, mul_inv_rev, mul_comm ‖x - y‖⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero four_ne_zero Real.pi_ne_zero), one_mul]

/-- 3D double-layer kernel `ℋ(F(s), F(t)) = ⟨n(t), F(s) - F(t)⟩ / (4π ‖F(s) - F(t)‖³)`. -/
noncomputable def doubleLayerKernel3DParam (F : ℝ² → ℝ³) (s t : ℝ²) : ℝ :=
  BoundaryElement.doubleLayerKernel3D (F s) (F t) (ParametricSurface.unitNormal F t)

lemma doubleLayerKernel3DParam_def (F : ℝ² → ℝ³) (s t : ℝ²) :
    doubleLayerKernel3DParam F s t =
      BoundaryElement.doubleLayerKernel3D (F s) (F t) (ParametricSurface.unitNormal F t) := by rfl

/-- Eq. (3): `ℋ(F(s), F(t)) = ∂𝒢(F(s), y)/∂n_y |_{y = F(t)}` when `F s ≠ F t`. -/
theorem doubleLayerKernel3DParam_eq_fderiv_newtonianKernel (F : ℝ² → ℝ³)
    {s t : ℝ²} (hne : F s ≠ F t) :
    doubleLayerKernel3DParam F s t =
      fderiv ℝ (fun y ↦ TauCeti.newtonianKernel 3 (F s - y)) (F t)
        (ParametricSurface.unitNormal F t) := by
  have hfun : (fun y ↦ TauCeti.newtonianKernel 3 (F s - y)) =
      -(fun y ↦ BoundaryElement.greenKernel3D (F s - y)) := by
    ext y; simp [BoundaryElement.greenKernel3D_eq_neg_newtonianKernel_three]
  rw [doubleLayerKernel3DParam_def, BoundaryElement.doubleLayerKernel3D_def, hfun, fderiv_neg,
    neg_apply, BoundaryElement.fderiv_greenKernel3D_sub_right_apply hne, ← neg_div,
    ← inner_neg_right, neg_sub]

/-- Area-weighted double-layer kernel `ℋ̄(F(s), F(t)) = ℋ(F(s), F(t)) J(t)` (repaired eq. (11)). -/
noncomputable def weightedDoubleLayerKernel (F : ℝ² → ℝ³) (s t : ℝ²) : ℝ :=
  BoundaryElement.doubleLayerKernel3D (F s) (F t) (ParametricSurface.normalCross F t)

lemma weightedDoubleLayerKernel_def (F : ℝ² → ℝ³) (s t : ℝ²) :
    weightedDoubleLayerKernel F s t =
      BoundaryElement.doubleLayerKernel3D (F s) (F t) (ParametricSurface.normalCross F t) := by rfl

/-- Sharp repaired eq. (11): `ℋ̄(F(s), F(t)) = ℋ(F(s), F(t)) * J(t)` unconditionally. -/
theorem weightedDoubleLayerKernel_eq_mul_areaElement (F : ℝ² → ℝ³) (s t : ℝ²) :
    weightedDoubleLayerKernel F s t =
      doubleLayerKernel3DParam F s t * ParametricSurface.surfaceAreaElement F t := by
  rw [weightedDoubleLayerKernel_def, doubleLayerKernel3DParam_def,
    BoundaryElement.doubleLayerKernel3D_def, BoundaryElement.doubleLayerKernel3D_def,
    ParametricSurface.unitNormal_def, ParametricSurface.surfaceAreaElement_def,
    real_inner_smul_left]
  by_cases h : ParametricSurface.normalCross F t = 0
  · simp [h]
  · have hn : ‖ParametricSurface.normalCross F t‖ ≠ 0 := norm_ne_zero_iff.mpr h
    field_simp [hn]

/-- Sharp `1/(4π)` formula for `ℋ J`. -/
theorem doubleLayerKernel3DParam_mul_areaElement_eq (F : ℝ² → ℝ³) (s t : ℝ²) :
    doubleLayerKernel3DParam F s t * ParametricSurface.surfaceAreaElement F t =
      (4 * Real.pi)⁻¹ *
        (inner ℝ (F s - F t) (ParametricSurface.normalCross F t) / ‖F s - F t‖ ^ 3) := by
  rw [← weightedDoubleLayerKernel_eq_mul_areaElement, weightedDoubleLayerKernel_def,
    BoundaryElement.doubleLayerKernel3D_def, real_inner_comm]; ring

lemma four_pi_mul_weightedDoubleLayerKernel (F : ℝ² → ℝ³) (s t : ℝ²) :
    4 * Real.pi * weightedDoubleLayerKernel F s t =
      inner ℝ (F s - F t) (ParametricSurface.normalCross F t) / ‖F s - F t‖ ^ 3 := by
  rw [weightedDoubleLayerKernel_eq_mul_areaElement, doubleLayerKernel3DParam_mul_areaElement_eq,
    ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero four_ne_zero Real.pi_ne_zero), one_mul]

/-- 3D Levi-Civita symbol `ε_{i j k} ∈ {-1, 0, 1}` on `Fin 3`. -/
def leviCivita (i j k : Fin 3) : ℝ :=
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
  else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1
  else 0

/-- Scalar triple product `u · (v × w)` in `ℝ³`. -/
noncomputable def tripleProd (u v w : ℝ³) : ℝ :=
  inner ℝ u (WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w)))

lemma tripleProd_def (u v w : ℝ³) :
    tripleProd u v w =
      inner ℝ u (WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w))) := by rfl

lemma tripleProd_eq_leviCivita_sum (u v w : ℝ³) :
    tripleProd u v w =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k * u i * v j * w k := by
  rw [tripleProd_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, leviCivita]
  norm_num; ring

lemma tripleProd_eq_det (u v w : ℝ³) :
    tripleProd u v w = Matrix.det (Matrix.of ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w]) := by
  rw [tripleProd_def, EuclideanSpace.inner_eq_star_dotProduct, Matrix.det_fin_three]
  simp [star_trivial, dotProduct, Fin.sum_univ_three, crossProduct]
  ring

lemma tripleProd_self_left (u v : ℝ³) : tripleProd u u v = 0 := by
  rw [tripleProd_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    dotProduct_comm, dot_self_cross]

lemma tripleProd_self_right (u v : ℝ³) : tripleProd v u v = 0 := by
  rw [tripleProd_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    dotProduct_comm, dot_cross_self]

lemma abs_tripleProd_le (u v w : ℝ³) : |tripleProd u v w| ≤ ‖u‖ * ‖v‖ * ‖w‖ := by
  rw [tripleProd_def]
  have hcr : ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w))‖ ≤ ‖v‖ * ‖w‖ := by
    have hsq : ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w))‖ ^ 2 ≤
        (‖v‖ * ‖w‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        WithLp.ofLp_toLp, cross_dot_cross, mul_pow,
        dotProduct_comm (WithLp.ofLp w) (WithLp.ofLp v)]
      have hvv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hww : WithLp.ofLp w ⬝ᵥ WithLp.ofLp w = ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [hvv, hww]; nlinarith [sq_nonneg (WithLp.ofLp v ⬝ᵥ WithLp.ofLp w)]
    nlinarith [norm_nonneg (WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w))),
      mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hcr (norm_nonneg u)).trans (by ring_nf; rfl))

/-- Repaired eq. (12): Levi-Civita component expansion of `ℋ̄(F(s), F(t))`. -/
theorem weightedDoubleLayerKernel_eq_triple_sum (F : ℝ² → ℝ³) (s t : ℝ²) :
    weightedDoubleLayerKernel F s t =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita i j k * (F s - F t) i *
          ParametricSurface.paramTangent F t 0 j * ParametricSurface.paramTangent F t 1 k) /
        (4 * Real.pi * ‖F s - F t‖ ^ 3) := by
  rw [weightedDoubleLayerKernel_def, BoundaryElement.doubleLayerKernel3D_def, real_inner_comm,
    ParametricSurface.normalCross_def, ← tripleProd_def, tripleProd_eq_leviCivita_sum]

/-- Quadratic surface graph `p ↦ (p 0, p 1, a p₀² + b p₀ p₁ + c p₁²)` in `ℝ³`. -/
def quadGraph (a b c : ℝ) (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![p 0, p 1, a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2]

lemma quadGraph_def (a b c : ℝ) (p : ℝ²) :
    quadGraph a b c p =
      WithLp.toLp 2 ![p 0, p 1, a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2] := by rfl

private lemma hasFDerivAt_quadGraph (a b c : ℝ) (t : ℝ²) :
    HasFDerivAt (quadGraph a b c)
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ), EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ),
            (2 * a * t 0 + b * t 1) • EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ) +
              (b * t 0 + 2 * c * t 1) • EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)])) t := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := t)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := t)
  have h2 : HasFDerivAt (fun p : ℝ² ↦ a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2)
      ((2 * a * t 0 + b * t 1) • EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ) +
        (b * t 0 + 2 * c * t 1) • EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)) t := by
    have hsum : HasFDerivAt (fun p : ℝ² ↦ a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2) _ t :=
      (((h0.pow 2).const_mul a).fun_add ((h0.const_mul b).fun_mul h1)).fun_add
        ((h1.pow 2).const_mul c)
    refine hsum.congr_fderiv ?_
    ext v; simp; ring
  have hpi : HasFDerivAt (fun p : ℝ² ↦ ![p 0, p 1, a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2])
      (ContinuousLinearMap.pi
        ![EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ), EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ),
          (2 * a * t 0 + b * t 1) • EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ) +
            (b * t 0 + 2 * c * t 1) • EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)]) t := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp t hpi

lemma paramTangent_quadGraph_zero (a b c : ℝ) (t : ℝ²) :
    ParametricSurface.paramTangent (quadGraph a b c) t 0 =
      WithLp.toLp 2 ![1, 0, 2 * a * t 0 + b * t 1] := by
  ext i; rw [ParametricSurface.paramTangent_def, (hasFDerivAt_quadGraph a b c t).fderiv]
  fin_cases i <;> simp [EuclideanSpace.single]

lemma paramTangent_quadGraph_one (a b c : ℝ) (t : ℝ²) :
    ParametricSurface.paramTangent (quadGraph a b c) t 1 =
      WithLp.toLp 2 ![0, 1, b * t 0 + 2 * c * t 1] := by
  ext i; rw [ParametricSurface.paramTangent_def, (hasFDerivAt_quadGraph a b c t).fderiv]
  fin_cases i <;> simp [EuclideanSpace.single]

lemma normalCross_quadGraph (a b c : ℝ) (t : ℝ²) :
    ParametricSurface.normalCross (quadGraph a b c) t =
      WithLp.toLp 2 ![-(2 * a * t 0 + b * t 1), -(b * t 0 + 2 * c * t 1), 1] := by
  ext i; rw [ParametricSurface.normalCross_def, paramTangent_quadGraph_zero,
    paramTangent_quadGraph_one]
  fin_cases i <;> simp [crossProduct]

private lemma analyticAt_quadGraph (a b c : ℝ) (s : ℝ²) : AnalyticAt ℝ (quadGraph a b c) s := by
  have heq : quadGraph a b c = fun p : ℝ² ↦
      (p 0) • (WithLp.toLp 2 ![1, 0, 0] : ℝ³) + (p 1) • (WithLp.toLp 2 ![0, 1, 0] : ℝ³) +
        (a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2) • (WithLp.toLp 2 ![0, 0, 1] : ℝ³) := by
    ext p i; fin_cases i <;> simp [quadGraph_def]
  rw [heq]
  have h0 : AnalyticAt ℝ (fun p : ℝ² ↦ p 0) s :=
    (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).analyticAt _
  have h1 : AnalyticAt ℝ (fun p : ℝ² ↦ p 1) s :=
    (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).analyticAt _
  exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add
    (((((analyticAt_const.mul (h0.pow 2)).add
      ((analyticAt_const.mul h0).mul h1)).add
      (analyticAt_const.mul (h1.pow 2)))).smul analyticAt_const)

/-- Normalization discrepancy at eqs. (11)–(12): the literal unscaled display
`⟨F s - F t, D₁F(t) × D₂F(t)⟩ / ‖F s - F t‖³` differs from `ℋ(F s, F t) J(t)` by factor `4π`
on the analytic regular surface `F(x, y) = (x, y, x² + y²)` at `s = (0, 0), t = (1, 0)`. -/
theorem eqn11_missing_four_pi_counterexample :
    ∃ (F : ℝ² → ℝ³) (s t : ℝ²),
      AnalyticAt ℝ F s ∧ AnalyticAt ℝ F t ∧ F s ≠ F t ∧ ParametricSurface.normalCross F t ≠ 0 ∧
      doubleLayerKernel3DParam F s t * ParametricSurface.surfaceAreaElement F t ≠
        inner ℝ (F s - F t) (ParametricSurface.normalCross F t) / ‖F s - F t‖ ^ 3 ∧
      inner ℝ (F s - F t) (ParametricSurface.normalCross F t) / ‖F s - F t‖ ^ 3 =
        4 * Real.pi *
          (doubleLayerKernel3DParam F s t * ParametricSurface.surfaceAreaElement F t) := by
  let F := quadGraph 1 0 1; let s := mkVec2 0 0; let t := mkVec2 1 0
  have hnc : ParametricSurface.normalCross F t = WithLp.toLp 2 ![-2, 0, 1] := by
    rw [normalCross_quadGraph]; ext i; fin_cases i <;> simp [t]
  have hsub : F s - F t = WithLp.toLp 2 ![-1, 0, -1] := by
    ext i; fin_cases i <;> simp [F, quadGraph, s, t]
  have hne : F s ≠ F t := fun h ↦ by
    have h0 := congrArg (fun v : ℝ³ ↦ v 0) h; simp [F, quadGraph, s, t] at h0
  have hnc_ne : ParametricSurface.normalCross F t ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) h; rw [hnc] at h2; simp at h2
  have hnum : inner ℝ (F s - F t) (ParametricSurface.normalCross F t) = 1 := by
    rw [hsub, hnc, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hratio : inner ℝ (F s - F t) (ParametricSurface.normalCross F t) / ‖F s - F t‖ ^ 3 ≠ 0 := by
    rw [hnum]; exact one_div_ne_zero (pow_ne_zero 3 (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).ne')
  refine ⟨F, s, t, analyticAt_quadGraph 1 0 1 s, analyticAt_quadGraph 1 0 1 t, hne, hnc_ne, ?_, ?_⟩
  · rw [doubleLayerKernel3DParam_mul_areaElement_eq]
    intro heq
    have h4pi : (4 * Real.pi)⁻¹ = 1 := mul_right_cancel₀ hratio (by simpa using heq)
    have hpi : 4 * Real.pi = 1 := by simpa using congrArg Inv.inv h4pi
    linarith [Real.pi_gt_three]
  · rw [← weightedDoubleLayerKernel_eq_mul_areaElement, four_pi_mul_weightedDoubleLayerKernel]

/-! ### Section 2: Taylor Coefficients `a_α`, `c_α`, `d_α` and Polynomials `P_ℓ`, `Q_ℓ` -/

/-- Coordinate basis tuple `(e₀, ..., e₀, e₁, ..., e₁)` of length `α₁ + α₂`. -/
noncomputable def basisTuple (α₁ α₂ : ℕ) : Fin (α₁ + α₂) → ℝ² :=
  fun i ↦ if (i : ℕ) < α₁ then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1

/-- Multi-index Taylor vector coefficient `a_{(α₁,α₂)} = ((-1)^{α₁+α₂}/(α₁! α₂!)) D^α F(s)`. -/
noncomputable def taylorVectorCoeff (F : ℝ² → ℝ³) (s : ℝ²) (α₁ α₂ : ℕ) : ℝ³ :=
  ((-1 : ℝ) ^ (α₁ + α₂) / ((α₁ ! * α₂ ! : ℕ) : ℝ)) •
    iteratedFDeriv ℝ (α₁ + α₂) F s (basisTuple α₁ α₂)

lemma taylorVectorCoeff_def (F : ℝ² → ℝ³) (s : ℝ²) (α₁ α₂ : ℕ) :
    taylorVectorCoeff F s α₁ α₂ =
      ((-1 : ℝ) ^ (α₁ + α₂) / ((α₁ ! * α₂ ! : ℕ) : ℝ)) •
        iteratedFDeriv ℝ (α₁ + α₂) F s (basisTuple α₁ α₂) := by rfl

lemma taylorVectorCoeff_one_zero (F : ℝ² → ℝ³) (s : ℝ²) :
    taylorVectorCoeff F s 1 0 = -ParametricSurface.paramTangent F s 0 := by
  rw [taylorVectorCoeff_def, iteratedFDeriv_one_apply, ParametricSurface.paramTangent_def]
  simp [basisTuple]

lemma taylorVectorCoeff_zero_one (F : ℝ² → ℝ³) (s : ℝ²) :
    taylorVectorCoeff F s 0 1 = -ParametricSurface.paramTangent F s 1 := by
  rw [taylorVectorCoeff_def, iteratedFDeriv_one_apply, ParametricSurface.paramTangent_def]
  simp [basisTuple]

/-- Taylor coefficient `c_α = ∑_{β+γ=α, |β|≥1, |γ|≥1} ⟨a_β, a_γ⟩` (eq. (5)). -/
noncomputable def cCoeff (F : ℝ² → ℝ³) (s : ℝ²) (α₁ α₂ : ℕ) : ℝ :=
  ∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
    if 1 ≤ β₁ + β₂ ∧ 1 ≤ (α₁ - β₁) + (α₂ - β₂) then
      inner ℝ (taylorVectorCoeff F s β₁ β₂) (taylorVectorCoeff F s (α₁ - β₁) (α₂ - β₂))
    else 0

lemma cCoeff_def (F : ℝ² → ℝ³) (s : ℝ²) (α₁ α₂ : ℕ) :
    cCoeff F s α₁ α₂ = ∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
      if 1 ≤ β₁ + β₂ ∧ 1 ≤ (α₁ - β₁) + (α₂ - β₂) then
        inner ℝ (taylorVectorCoeff F s β₁ β₂) (taylorVectorCoeff F s (α₁ - β₁) (α₂ - β₂))
      else 0 := by rfl

lemma cCoeff_two_zero (F : ℝ² → ℝ³) (s : ℝ²) : cCoeff F s 2 0 = (surfaceFirstForm F s).a := by
  simp [cCoeff_def, Finset.sum_range_succ, taylorVectorCoeff_one_zero, surfaceFirstForm_a,
    ParametricSurface.firstFundForm_apply]

lemma cCoeff_one_one (F : ℝ² → ℝ³) (s : ℝ²) : cCoeff F s 1 1 = (surfaceFirstForm F s).b := by
  simp [cCoeff_def, Finset.sum_range_succ, taylorVectorCoeff_one_zero,
    taylorVectorCoeff_zero_one, surfaceFirstForm_b, ParametricSurface.firstFundForm_apply,
    real_inner_comm]; ring

lemma cCoeff_zero_two (F : ℝ² → ℝ³) (s : ℝ²) : cCoeff F s 0 2 = (surfaceFirstForm F s).c := by
  simp [cCoeff_def, Finset.sum_range_succ, taylorVectorCoeff_zero_one, surfaceFirstForm_c,
    ParametricSurface.firstFundForm_apply]

/-- Taylor coefficient `d_α` of `⟨F(s) - F(s - z), D₁F(s - z) × D₂F(s - z)⟩` (eq. (13)). -/
noncomputable def dCoeff (F : ℝ² → ℝ³) (s : ℝ²) (α₁ α₂ : ℕ) : ℝ :=
  -∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
    ∑ γ₁ ∈ Finset.range (α₁ - β₁ + 1), ∑ γ₂ ∈ Finset.range (α₂ - β₂ + 1),
      if 1 ≤ β₁ + β₂ then
        tripleProd (taylorVectorCoeff F s β₁ β₂)
          (((γ₁ + 1 : ℕ) : ℝ) • taylorVectorCoeff F s (γ₁ + 1) γ₂)
          (((α₂ - β₂ - γ₂ + 1 : ℕ) : ℝ) •
            taylorVectorCoeff F s (α₁ - β₁ - γ₁) (α₂ - β₂ - γ₂ + 1))
      else 0

lemma dCoeff_def (F : ℝ² → ℝ³) (s : ℝ²) (α₁ α₂ : ℕ) :
    dCoeff F s α₁ α₂ =
      -∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
        ∑ γ₁ ∈ Finset.range (α₁ - β₁ + 1), ∑ γ₂ ∈ Finset.range (α₂ - β₂ + 1),
          if 1 ≤ β₁ + β₂ then
            tripleProd (taylorVectorCoeff F s β₁ β₂)
              (((γ₁ + 1 : ℕ) : ℝ) • taylorVectorCoeff F s (γ₁ + 1) γ₂)
              (((α₂ - β₂ - γ₂ + 1 : ℕ) : ℝ) •
                taylorVectorCoeff F s (α₁ - β₁ - γ₁) (α₂ - β₂ - γ₂ + 1))
          else 0 := by rfl

lemma dCoeff_eq_leviCivita_sum (F : ℝ² → ℝ³) (s : ℝ²) (α₁ α₂ : ℕ) :
    dCoeff F s α₁ α₂ =
      -∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
        ∑ γ₁ ∈ Finset.range (α₁ - β₁ + 1), ∑ γ₂ ∈ Finset.range (α₂ - β₂ + 1),
          if 1 ≤ β₁ + β₂ then
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita i j k * (taylorVectorCoeff F s β₁ β₂) i *
                ((((γ₁ + 1 : ℕ) : ℝ) • taylorVectorCoeff F s (γ₁ + 1) γ₂) j) *
                ((((α₂ - β₂ - γ₂ + 1 : ℕ) : ℝ) •
                  taylorVectorCoeff F s (α₁ - β₁ - γ₁) (α₂ - β₂ - γ₂ + 1)) k)
          else 0 := by
  rw [dCoeff_def]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs
  · exact tripleProd_eq_leviCivita_sum _ _ _
  · rfl

@[simp] lemma dCoeff_zero_zero (F : ℝ² → ℝ³) (s : ℝ²) : dCoeff F s 0 0 = 0 := by simp [dCoeff_def]
@[simp] lemma dCoeff_one_zero (F : ℝ² → ℝ³) (s : ℝ²) : dCoeff F s 1 0 = 0 := by
  simp [dCoeff_def, Finset.sum_range_succ, tripleProd_self_left]
@[simp] lemma dCoeff_zero_one (F : ℝ² → ℝ³) (s : ℝ²) : dCoeff F s 0 1 = 0 := by
  simp [dCoeff_def, Finset.sum_range_succ, tripleProd_self_right]

/-- Homogeneous polynomial `P_ℓ(z) = ∑_{|α|=ℓ} c_α z^α` of degree `ℓ` (Section 2.2.1). -/
noncomputable def cPoly (F : ℝ² → ℝ³) (s : ℝ²) (ℓ : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.range (ℓ + 1), MvPolynomial.C (cCoeff F s (ℓ - k) k) *
    MvPolynomial.X (0 : Fin 2) ^ (ℓ - k) * MvPolynomial.X (1 : Fin 2) ^ k

lemma cPoly_def (F : ℝ² → ℝ³) (s : ℝ²) (ℓ : ℕ) :
    cPoly F s ℓ = ∑ k ∈ Finset.range (ℓ + 1), MvPolynomial.C (cCoeff F s (ℓ - k) k) *
      MvPolynomial.X (0 : Fin 2) ^ (ℓ - k) * MvPolynomial.X (1 : Fin 2) ^ k := by rfl

/-- Homogeneous polynomial `Q_ℓ(z) = ∑_{|α|=ℓ} d_α z^α` of degree `ℓ` (Section 2.2.2). -/
noncomputable def dPoly (F : ℝ² → ℝ³) (s : ℝ²) (ℓ : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.range (ℓ + 1), MvPolynomial.C (dCoeff F s (ℓ - k) k) *
    MvPolynomial.X (0 : Fin 2) ^ (ℓ - k) * MvPolynomial.X (1 : Fin 2) ^ k

lemma dPoly_def (F : ℝ² → ℝ³) (s : ℝ²) (ℓ : ℕ) :
    dPoly F s ℓ = ∑ k ∈ Finset.range (ℓ + 1), MvPolynomial.C (dCoeff F s (ℓ - k) k) *
      MvPolynomial.X (0 : Fin 2) ^ (ℓ - k) * MvPolynomial.X (1 : Fin 2) ^ k := by rfl

private lemma isHomogeneous_C_mul_X0_X1 (a : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ (n - k) *
      MvPolynomial.X (1 : Fin 2) ^ k).IsHomogeneous n := by
  have h1 : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ (n - k)).IsHomogeneous (n - k) := by
    simpa using MvPolynomial.isHomogeneous_C_mul_X_pow a (0 : Fin 2) (n - k)
  have h2 : (MvPolynomial.X (1 : Fin 2) ^ k : MvPolynomial (Fin 2) ℝ).IsHomogeneous k := by
    simpa using (MvPolynomial.isHomogeneous_X (R := ℝ) (1 : Fin 2)).pow k
  simpa [Nat.sub_add_cancel hk] using h1.mul h2

lemma isHomogeneous_cPoly (F : ℝ² → ℝ³) (s : ℝ²) (ℓ : ℕ) : (cPoly F s ℓ).IsHomogeneous ℓ := by
  rw [cPoly_def]; exact MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦
    isHomogeneous_C_mul_X0_X1 _ ℓ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

lemma isHomogeneous_dPoly (F : ℝ² → ℝ³) (s : ℝ²) (ℓ : ℕ) : (dPoly F s ℓ).IsHomogeneous ℓ := by
  rw [dPoly_def]; exact MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦
    isHomogeneous_C_mul_X0_X1 _ ℓ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem cPoly_two_eq_formPoly (F : ℝ² → ℝ³) (s : ℝ²) :
    cPoly F s 2 = formPoly (surfaceFirstForm F s) := by
  rw [cPoly_def, formPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.reduceSub, pow_one, Nat.sub_self,
    cCoeff_two_zero, cCoeff_one_one, cCoeff_zero_two]

@[simp] lemma dPoly_zero (F : ℝ² → ℝ³) (s : ℝ²) : dPoly F s 0 = 0 := by simp [dPoly_def]
@[simp] lemma dPoly_one (F : ℝ² → ℝ³) (s : ℝ²) : dPoly F s 1 = 0 := by
  simp [dPoly_def, Finset.sum_range_succ]

/-! ### Section 3: Analytic Taylor Expansion, Cauchy Bounds, and Cauchy Products -/

private lemma nat_succ_le_two_pow (n : ℕ) : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; omega
  exact_mod_cast h

private lemma abs_sum_range_le {m : ℕ} {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ i < m, |f i| ≤ M) : |∑ i ∈ Finset.range m, f i| ≤ (m : ℝ) * M := by
  calc |∑ i ∈ Finset.range m, f i| ≤ ∑ i ∈ Finset.range m, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range m, M := Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_range.mp hi)
    _ = (m : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma l1Norm_pow_le (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    (P ^ k).l1Norm ≤ P.l1Norm ^ k := by
  induction k with
  | zero => simp [MvPolynomial.l1Norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (MvPolynomial.l1Norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (MvPolynomial.l1Norm_nonneg _))

private lemma l1Norm_homogSum_le (n : ℕ) (c : ℕ → ℝ) (M : ℝ) (hc : ∀ k ≤ n, |c k| ≤ M) :
    (∑ k ∈ Finset.range (n + 1), MvPolynomial.C (c k) *
      MvPolynomial.X (0 : Fin 2) ^ (n - k) * MvPolynomial.X (1 : Fin 2) ^ k).l1Norm ≤
      (n + 1 : ℝ) * M := by
  let term : ℕ → MvPolynomial (Fin 2) ℝ := fun k ↦
    MvPolynomial.C (c k) * MvPolynomial.X (0 : Fin 2) ^ (n - k) * MvPolynomial.X (1 : Fin 2) ^ k
  refine (MvPolynomial.l1Norm_sum_le (Finset.range (n + 1)) term).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1), (term k).l1Norm ≤ M := fun k hk ↦ by
    have hx0 : (MvPolynomial.X (R := ℝ) (0 : Fin 2) ^ (n - k)).l1Norm ≤ 1 := by
      simpa [MvPolynomial.l1Norm_X] using
        l1Norm_pow_le (MvPolynomial.X (R := ℝ) (0 : Fin 2)) (n - k)
    have hx1 : (MvPolynomial.X (R := ℝ) (1 : Fin 2) ^ k).l1Norm ≤ 1 := by
      simpa [MvPolynomial.l1Norm_X] using
        l1Norm_pow_le (MvPolynomial.X (R := ℝ) (1 : Fin 2)) k
    have h1 : (MvPolynomial.C (c k) * MvPolynomial.X (0 : Fin 2) ^ (n - k)).l1Norm ≤ |c k| := by
      refine (MvPolynomial.l1Norm_mul_le (MvPolynomial.C (c k))
        (MvPolynomial.X (0 : Fin 2) ^ (n - k))).trans ?_
      rw [MvPolynomial.l1Norm_C, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left hx0 (abs_nonneg (c k))
    refine (MvPolynomial.l1Norm_mul_le (MvPolynomial.C (c k) * MvPolynomial.X (0 : Fin 2) ^ (n - k))
      (MvPolynomial.X (1 : Fin 2) ^ k)).trans ?_
    have h2 := mul_le_mul h1 hx1 (MvPolynomial.l1Norm_nonneg _) (abs_nonneg (c k))
    rw [mul_one] at h2
    exact h2.trans (hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  exact (Finset.sum_le_sum hterm).trans (by simp [Finset.sum_const, nsmul_eq_mul])

private def rotLeft (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases (Fin.last n) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv := Fin.cases (by simp) (fun _ ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)

private noncomputable def basisTuplePad (n k : ℕ) : Fin n → ℝ² :=
  fun i ↦ if (i : ℕ) < n - k then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1

private lemma symm_multilinear_binom :
    ∀ {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ²) ℝ³),
      (∀ v (τ : Equiv.Perm (Fin n)), M (v ∘ τ) = M v) → ∀ (a b : ℝ),
        M (fun _ ↦ a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) =
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℕ) : ℝ) • ((a ^ (n - k) * b ^ k) • M (basisTuplePad n k)) := by
  intro n; induction n with
  | zero =>
    intro M _ a b
    simp only [Fin.isValue, zero_add, Finset.range_one, zero_tsub, pow_zero, one_mul,
      Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_smul]
    congr 1; ext i; exact Fin.elim0 i
  | succ n ih =>
    intro M hsymm a b
    let e0 : ℝ² := EuclideanSpace.single 0 1; let e1 : ℝ² := EuclideanSpace.single 1 1
    let w : ℝ² := a • e0 + b • e1
    have hsplit : M (fun _ ↦ w) =
        a • M.curryLeft e0 (fun _ ↦ w) + b • M.curryLeft e1 (fun _ ↦ w) := by
      have h1 : (fun _ : Fin (n + 1) ↦ w) = Fin.cons w (fun _ ↦ w) := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [h1, ← ContinuousMultilinearMap.curryLeft_apply, map_add, map_smul, map_smul]; simp
    have hcur : ∀ (x : ℝ²) (v : Fin n → ℝ²) (τ : Equiv.Perm (Fin n)),
        M.curryLeft x (v ∘ τ) = M.curryLeft x v := fun x v τ ↦ by
      simp only [ContinuousMultilinearMap.curryLeft_apply]
      let τ' : Equiv.Perm (Fin (n + 1)) :=
        (finSuccEquiv n).trans ((Equiv.optionCongr τ).trans (finSuccEquiv n).symm)
      have hcomp : Fin.cons x (v ∘ τ) = Fin.cons x v ∘ τ' := by
        ext i; refine Fin.cases (by simp [τ']) (fun j ↦ by simp [τ']) i
      rw [hcomp, hsymm]
    have h0 : ∀ k ≤ n, M.curryLeft e0 (basisTuplePad n k) = M (basisTuplePad (n + 1) k) := by
      intro k hk; simp only [ContinuousMultilinearMap.curryLeft_apply]
      congr 1; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [basisTuplePad, e0, show 0 < n + 1 - k by omega]
      · simp only [Fin.cons_succ, basisTuplePad, Fin.val_succ]; split_ifs <;> first | rfl | omega
    have h1 : ∀ k ≤ n, M.curryLeft e1 (basisTuplePad n k) = M (basisTuplePad (n + 1) (k + 1)) := by
      intro k hk; simp only [ContinuousMultilinearMap.curryLeft_apply]
      have hrot : Fin.cons e1 (basisTuplePad n k) =
          (basisTuplePad (n + 1) (k + 1)) ∘ rotLeft n := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero, Function.comp_apply, rotLeft, Equiv.coe_fn_mk,
            Fin.cases_zero, basisTuplePad, Fin.val_last,
            show ¬(n < n + 1 - (k + 1)) by omega, ite_false, e1]
        · have hj : (j : ℕ) < n := j.isLt
          simp only [Fin.cons_succ, Function.comp_apply, rotLeft, Equiv.coe_fn_mk,
            Fin.cases_succ, basisTuplePad, Fin.val_castSucc, Nat.add_sub_add_right]
      rw [hrot, hsymm]
    rw [hsplit, ih _ (hcur e0) a b, ih _ (hcur e1) a b, Finset.smul_sum, Finset.smul_sum]
    let g : ℕ → ℝ³ := fun k ↦ (a ^ (n + 1 - k) * b ^ k) • M (basisTuplePad (n + 1) k)
    have hS0 : (∑ k ∈ Finset.range (n + 1), a • ((n.choose k : ℕ) : ℝ) •
        ((a ^ (n - k) * b ^ k) • M.curryLeft e0 (basisTuplePad n k))) =
        ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℝ) • g k :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [h0 k hkn, smul_smul, smul_smul, smul_smul]
        congr 1; rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
    have hS1 : (∑ k ∈ Finset.range (n + 1), b • ((n.choose k : ℕ) : ℝ) •
        ((a ^ (n - k) * b ^ k) • M.curryLeft e1 (basisTuplePad n k))) =
        ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℝ) • g (k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [h1 k hkn, smul_smul, smul_smul, smul_smul]
        congr 1; simp only [Nat.add_sub_add_right, pow_succ]; ring
    rw [hS0, hS1]
    change _ = ∑ k ∈ Finset.range (n + 2), (((n + 1).choose k : ℕ) : ℝ) • g k
    rw [Finset.sum_range_succ' (f := fun k ↦ (((n + 1).choose k : ℕ) : ℝ) • g k),
      Finset.sum_range_succ' (f := fun k ↦ ((n.choose k : ℕ) : ℝ) • g k),
      Finset.sum_range_succ (f := fun k ↦ ((n.choose k : ℕ) : ℝ) • g (k + 1)),
      Finset.sum_range_succ (f := fun k ↦ (((n + 1).choose (k + 1) : ℕ) : ℝ) • g (k + 1))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    have hmid : ∑ k ∈ Finset.range n, (((n + 1).choose (k + 1) : ℕ) : ℝ) • g (k + 1) =
        ∑ k ∈ Finset.range n, ((n.choose (k + 1) : ℕ) : ℝ) • g (k + 1) +
        ∑ k ∈ Finset.range n, ((n.choose k : ℕ) : ℝ) • g (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
    rw [hmid]; abel

private lemma iteratedFDeriv_perm_eq {F : ℝ² → ℝ³} {p : FormalMultilinearSeries ℝ ℝ² ℝ³}
    {s : ℝ²} {r : ENNReal} (hp : HasFPowerSeriesOnBall F p s r) {n : ℕ}
    (v : Fin n → ℝ²) (τ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n F s (v ∘ τ) = iteratedFDeriv ℝ n F s v := by
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace, hp.iteratedFDeriv_eq_sum_of_completeSpace]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by simp [Function.comp]

private lemma iteratedFDeriv_cast {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {s : E} {m n : ℕ} (h : m = n)
    {v : Fin m → E} {w : Fin n → E} (hvw : ∀ i : Fin m, v i = w (i.cast h)) :
    iteratedFDeriv ℝ m F s v = iteratedFDeriv ℝ n F s w := by
  subst h; congr 1; ext i; exact hvw i

lemma inv_factorial_iteratedFDeriv_eq_sum {F : ℝ² → ℝ³}
    {p : FormalMultilinearSeries ℝ ℝ² ℝ³} {s : ℝ²} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall F p s r) (n : ℕ) (z : ℝ²) :
    ((n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n F s fun _ ↦ -z) =
      ∑ k ∈ Finset.range (n + 1),
        ((z 0) ^ (n - k) * (z 1) ^ k) • taylorVectorCoeff F s (n - k) k := by
  have hz : -z = (-z 0) • EuclideanSpace.single 0 1 + (-z 1) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [hz, symm_multilinear_binom (iteratedFDeriv ℝ n F s) (iteratedFDeriv_perm_eq hp),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [smul_smul, smul_smul, taylorVectorCoeff_def, smul_smul]
  have hEq : iteratedFDeriv ℝ n F s (basisTuplePad n k) =
      iteratedFDeriv ℝ (n - k + k) F s (basisTuple (n - k) k) :=
    iteratedFDeriv_cast (Nat.sub_add_cancel hkn).symm fun i ↦ by
      simp [basisTuplePad, basisTuple]
  rw [hEq]; congr 1
  have hchoose : ((n.choose k : ℕ) : ℝ) * (((n - k)! * k ! : ℕ) : ℝ) = (n ! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial hkn
    exact_mod_cast (by linarith : n.choose k * ((n - k)! * k !) = n !)
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (((n - k)! * k ! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hneg : (-z 0) ^ (n - k) * (-z 1) ^ k =
      (-1 : ℝ) ^ (n - k + k) * ((z 0) ^ (n - k) * (z 1) ^ k) := by
    rw [neg_eq_neg_one_mul (z 0), neg_eq_neg_one_mul (z 1), mul_pow, mul_pow, pow_add]; ring
  rw [hneg]
  field_simp [hnf, hkf]
  rw [show ((n.choose k : ℕ) : ℝ) * (z 0) ^ (n - k) * (z 1) ^ k *
      (((n - k)! * k ! : ℕ) : ℝ) =
      (((n.choose k : ℕ) : ℝ) * (((n - k)! * k ! : ℕ) : ℝ)) *
        ((z 0) ^ (n - k) * (z 1) ^ k) by ring, hchoose]
  ring

lemma taylorVectorCoeff_paramTangent_zero {F : ℝ² → ℝ³}
    {p : FormalMultilinearSeries ℝ ℝ² ℝ³} {s : ℝ²} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall F p s r) (γ₁ γ₂ : ℕ) :
    taylorVectorCoeff (fun t ↦ ParametricSurface.paramTangent F t 0) s γ₁ γ₂ =
      -(((γ₁ + 1 : ℕ) : ℝ) • taylorVectorCoeff F s (γ₁ + 1) γ₂) := by
  have hcont : ContDiffAt ℝ (γ₁ + γ₂ : ℕ) (fderiv ℝ F) s := hp.fderiv.analyticAt.contDiffAt
  have hcomp : iteratedFDeriv ℝ (γ₁ + γ₂) (fun t ↦ ParametricSurface.paramTangent F t 0) s
      (basisTuple γ₁ γ₂) = iteratedFDeriv ℝ (γ₁ + 1 + γ₂) F s (basisTuple (γ₁ + 1) γ₂) := by
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_left
      (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single (0 : Fin 2) 1)) hcont le_rfl
    have hf : (fun t ↦ ParametricSurface.paramTangent F t 0) =
        (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single (0 : Fin 2) 1)) ∘ fderiv ℝ F := rfl
    rw [hf, h1, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]
    have hstep : iteratedFDeriv ℝ (γ₁ + γ₂) (fderiv ℝ F) s (basisTuple γ₁ γ₂)
        (EuclideanSpace.single 0 1) =
        iteratedFDeriv ℝ (γ₁ + γ₂ + 1) F s
          (Fin.snoc (basisTuple γ₁ γ₂) (EuclideanSpace.single 0 1)) := by
      rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
    rw [hstep]
    have hrot : Fin.snoc (basisTuple γ₁ γ₂) (EuclideanSpace.single 0 1) =
        (Fin.cons (EuclideanSpace.single 0 1) (basisTuple γ₁ γ₂)) ∘ (rotLeft (γ₁ + γ₂)).symm := by
      ext i; refine Fin.lastCases (by simp [rotLeft]) (fun j ↦ by simp [rotLeft]) i
    rw [hrot, iteratedFDeriv_perm_eq hp]
    refine iteratedFDeriv_cast (by omega : γ₁ + γ₂ + 1 = γ₁ + 1 + γ₂) fun i ↦ ?_
    refine Fin.cases (by simp [basisTuple]) (fun j ↦ ?_) i
    simp only [Fin.cons_succ, basisTuple, Fin.val_cast, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  rw [taylorVectorCoeff_def, taylorVectorCoeff_def, hcomp, ← neg_smul, smul_smul]; congr 1
  have h1 : ((γ₁ + 1)! : ℝ) = ((γ₁ + 1 : ℕ) : ℝ) * (γ₁ ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ γ₁
  have hf1 : (γ₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (γ₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hg1 : ((γ₁ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, h1, show γ₁ + 1 + γ₂ = (γ₁ + γ₂) + 1 by omega, pow_succ]
  field_simp [hf1, hf2, hg1]

lemma taylorVectorCoeff_paramTangent_one {F : ℝ² → ℝ³}
    {p : FormalMultilinearSeries ℝ ℝ² ℝ³} {s : ℝ²} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall F p s r) (γ₁ γ₂ : ℕ) :
    taylorVectorCoeff (fun t ↦ ParametricSurface.paramTangent F t 1) s γ₁ γ₂ =
      -(((γ₂ + 1 : ℕ) : ℝ) • taylorVectorCoeff F s γ₁ (γ₂ + 1)) := by
  have hcont : ContDiffAt ℝ (γ₁ + γ₂ : ℕ) (fderiv ℝ F) s := hp.fderiv.analyticAt.contDiffAt
  have hcomp : iteratedFDeriv ℝ (γ₁ + γ₂) (fun t ↦ ParametricSurface.paramTangent F t 1) s
      (basisTuple γ₁ γ₂) = iteratedFDeriv ℝ (γ₁ + (γ₂ + 1)) F s (basisTuple γ₁ (γ₂ + 1)) := by
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_left
      (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single (1 : Fin 2) 1)) hcont le_rfl
    have hf : (fun t ↦ ParametricSurface.paramTangent F t 1) =
        (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single (1 : Fin 2) 1)) ∘ fderiv ℝ F := rfl
    rw [hf, h1, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]
    have hstep : iteratedFDeriv ℝ (γ₁ + γ₂) (fderiv ℝ F) s (basisTuple γ₁ γ₂)
        (EuclideanSpace.single 1 1) =
        iteratedFDeriv ℝ (γ₁ + γ₂ + 1) F s
          (Fin.snoc (basisTuple γ₁ γ₂) (EuclideanSpace.single 1 1)) := by
      rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
    rw [hstep]
    refine iteratedFDeriv_cast (by omega : γ₁ + γ₂ + 1 = γ₁ + (γ₂ + 1)) fun i ↦ ?_
    refine Fin.lastCases (by simp [basisTuple, show ¬(γ₁ + γ₂ < γ₁) by omega]) (fun j ↦ ?_) i
    simp only [Fin.snoc_castSucc, Fin.val_cast, Fin.val_castSucc, basisTuple]
  rw [taylorVectorCoeff_def, taylorVectorCoeff_def, hcomp, ← neg_smul, smul_smul]; congr 1
  have h1 : ((γ₂ + 1)! : ℝ) = ((γ₂ + 1 : ℕ) : ℝ) * (γ₂ ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ γ₂
  have hf1 : (γ₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (γ₂ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hg2 : ((γ₂ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, h1, show γ₁ + (γ₂ + 1) = (γ₁ + γ₂) + 1 by omega, pow_succ]
  field_simp [hf1, hf2, hg2]

lemma norm_taylorVectorCoeff_le_of_analytic {F : ℝ² → ℝ³} {s : ℝ²}
    (hF : AnalyticAt ℝ F s) :
    ∃ C > 0, ∃ ρ > 0, ∀ α₁ α₂ : ℕ, ‖taylorVectorCoeff F s α₁ α₂‖ ≤ C * ρ ^ (α₁ + α₂) := by
  obtain ⟨p, r, hp⟩ := hF
  obtain ⟨r₀, hr₀pos, hr₀lt⟩ :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_lt_of_le hp.r_pos hp.r_le)
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀pos
  obtain ⟨C, hCpos, hC⟩ := p.norm_le_div_pow_of_pos_of_lt_radius (by exact_mod_cast hr₀pos) hr₀lt
  refine ⟨C, hCpos, 2 / (r₀ : ℝ), div_pos two_pos hr₀_pos, fun α₁ α₂ ↦ ?_⟩
  rw [taylorVectorCoeff_def, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, Nat.abs_cast, hp.iteratedFDeriv_eq_sum_of_completeSpace]
  have hsum : ‖∑ σ : Equiv.Perm (Fin (α₁ + α₂)), p (α₁ + α₂) (fun i ↦ basisTuple α₁ α₂ (σ i))‖ ≤
      ((α₁ + α₂)! : ℝ) * ‖p (α₁ + α₂)‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ ↦ by
      have hprod : (∏ i : Fin (α₁ + α₂), ‖basisTuple α₁ α₂ (σ i)‖) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp only [basisTuple]; split_ifs <;> simp
      simpa [hprod] using (p (α₁ + α₂)).le_opNorm (fun i ↦ basisTuple α₁ α₂ (σ i))).trans
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]))
  have hch : (((α₁ + α₂)! : ℝ) / ((α₁ ! * α₂ ! : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (α₁ + α₂) := by
    have hfac : (((α₁ + α₂).choose α₂ : ℕ) : ℝ) * ((α₁ ! * α₂ ! : ℕ) : ℝ) = ((α₁ + α₂)! : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left α₂ α₁)
      rw [Nat.add_sub_cancel] at h1
      exact_mod_cast (by linarith : (α₁ + α₂).choose α₂ * (α₁ ! * α₂ !) = (α₁ + α₂)!)
    have hkf : (0 : ℝ) < ((α₁ ! * α₂ ! : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    rw [div_le_iff₀ hkf, ← hfac]
    have hle : (α₁ + α₂).choose α₂ ≤ 2 ^ (α₁ + α₂) :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left α₂ α₁)))).trans
        (Nat.sum_range_choose (α₁ + α₂)).le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hkf.le
  calc _ ≤ (1 / ((α₁ ! * α₂ ! : ℕ) : ℝ)) * (((α₁ + α₂)! : ℝ) * ‖p (α₁ + α₂)‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (((α₁ + α₂)! : ℝ) / ((α₁ ! * α₂ ! : ℕ) : ℝ)) * ‖p (α₁ + α₂)‖ := by ring
    _ ≤ (2 : ℝ) ^ (α₁ + α₂) * (C / (r₀ : ℝ) ^ (α₁ + α₂)) :=
        mul_le_mul hch (hC (α₁ + α₂)) (norm_nonneg _) (by positivity)
    _ = C * (2 / (r₀ : ℝ)) ^ (α₁ + α₂) := by rw [div_pow]; ring

lemma l1Norm_cPoly_le_of_analytic {F : ℝ² → ℝ³} {s : ℝ²} (hF : AnalyticAt ℝ F s) :
    ∃ K ≥ (1 : ℝ), ∃ ρ ≥ (1 : ℝ), ∀ n : ℕ, (cPoly F s n).l1Norm ≤ K * ρ ^ n := by
  obtain ⟨C, hC, ρ₀, hρ₀, hbound⟩ := norm_taylorVectorCoeff_le_of_analytic hF
  refine ⟨max 1 (C ^ 2), le_max_left _ _, max 1 (8 * ρ₀), le_max_left _ _, fun n ↦ ?_⟩
  rw [cPoly_def]
  have hc : ∀ k ≤ n, |cCoeff F s (n - k) k| ≤ (n + 1 : ℝ) ^ 2 * C ^ 2 * ρ₀ ^ n := fun k hk ↦ by
    rw [cCoeff_def]
    set M := C ^ 2 * ρ₀ ^ n
    have hM : 0 ≤ M := by positivity
    have hcard : ∀ m ≤ n, ((m + 1 : ℕ) : ℝ) ≤ n + 1 := fun m hm ↦ by
      exact_mod_cast Nat.succ_le_succ hm
    refine (abs_sum_range_le fun β₁ hβ₁ ↦
      (abs_sum_range_le (M := M) fun β₂ hβ₂ ↦ ?_).trans
        (mul_le_mul_of_nonneg_right (hcard k hk) hM)).trans ?_
    · split_ifs
      · have hsum : (β₁ + β₂) + ((n - k - β₁) + (k - β₂)) = n := by omega
        calc |inner ℝ _ _| ≤ ‖taylorVectorCoeff F s β₁ β₂‖ *
              ‖taylorVectorCoeff F s (n - k - β₁) (k - β₂)‖ := abs_real_inner_le_norm _ _
          _ ≤ (C * ρ₀ ^ (β₁ + β₂)) * (C * ρ₀ ^ ((n - k - β₁) + (k - β₂))) :=
              mul_le_mul (hbound _ _) (hbound _ _) (norm_nonneg _) (by positivity)
          _ = C ^ 2 * (ρ₀ ^ (β₁ + β₂) * ρ₀ ^ ((n - k - β₁) + (k - β₂))) := by ring
          _ = M := by rw [← pow_add, hsum]
      · rw [abs_zero]; exact hM
    · have h1 := mul_le_mul_of_nonneg_right (hcard (n - k) (by omega))
        (show 0 ≤ (n + 1 : ℝ) * M by positivity)
      simp only [M] at h1 ⊢; linarith
  have h1 := l1Norm_homogSum_le n (fun k ↦ cCoeff F s (n - k) k)
    ((n + 1 : ℝ) ^ 2 * C ^ 2 * ρ₀ ^ n) hc
  have hpow : (n + 1 : ℝ) ^ 3 ≤ (8 : ℝ) ^ n := by
    calc _ ≤ ((2 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) (nat_succ_le_two_pow n) 3
      _ = (8 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc _ ≤ (n + 1 : ℝ) ^ 3 * (C ^ 2 * ρ₀ ^ n) := by linarith
    _ ≤ (8 : ℝ) ^ n * (C ^ 2 * ρ₀ ^ n) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = C ^ 2 * (8 * ρ₀) ^ n := by rw [mul_pow]; ring
    _ ≤ max 1 (C ^ 2) * (max 1 (8 * ρ₀)) ^ n :=
        mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
          (by positivity) (by positivity)

lemma l1Norm_dPoly_le_of_analytic {F : ℝ² → ℝ³} {s : ℝ²} (hF : AnalyticAt ℝ F s) :
    ∃ K ≥ (1 : ℝ), ∃ ρ ≥ (1 : ℝ), ∀ n : ℕ, (dPoly F s n).l1Norm ≤ K * ρ ^ n := by
  obtain ⟨C, hC, ρ₀, hρ₀, hbound⟩ := norm_taylorVectorCoeff_le_of_analytic hF
  refine ⟨max 1 (C ^ 3 * ρ₀ ^ 2), le_max_left _ _, max 1 (128 * ρ₀), le_max_left _ _, fun n ↦ ?_⟩
  rw [dPoly_def]
  have hd : ∀ k ≤ n, |dCoeff F s (n - k) k| ≤ (n + 1 : ℝ) ^ 6 * (C ^ 3 * ρ₀ ^ 2) * ρ₀ ^ n :=
    fun k hk ↦ by
      rw [dCoeff_def, abs_neg]
      set M := (n + 1 : ℝ) ^ 2 * (C ^ 3 * ρ₀ ^ 2) * ρ₀ ^ n
      have hM : 0 ≤ M := by positivity
      have hcard : ∀ m ≤ n, ((m + 1 : ℕ) : ℝ) ≤ n + 1 := fun m hm ↦ by
        exact_mod_cast Nat.succ_le_succ hm
      refine (abs_sum_range_le (M := (n + 1 : ℝ) ^ 3 * M) fun β₁ hβ₁ ↦
        (abs_sum_range_le (M := (n + 1 : ℝ) ^ 2 * M) fun β₂ hβ₂ ↦
          (abs_sum_range_le (M := (n + 1 : ℝ) * M) fun γ₁ hγ₁ ↦
            (abs_sum_range_le (M := M) fun γ₂ hγ₂ ↦ ?_).trans
              (mul_le_mul_of_nonneg_right (hcard (k - β₂) (by omega)) hM)).trans (by
              have := mul_le_mul_of_nonneg_right (hcard (n - k - β₁) (by omega))
                (show 0 ≤ (n + 1 : ℝ) * M by positivity)
              nlinarith)).trans (by
            have := mul_le_mul_of_nonneg_right (hcard k hk)
              (show 0 ≤ (n + 1 : ℝ) ^ 2 * M by positivity)
            nlinarith)).trans ?_
      · split_ifs
        · have hsum : (β₁ + β₂) + (γ₁ + 1 + γ₂) +
              ((n - k - β₁ - γ₁) + (k - β₂ - γ₂ + 1)) = n + 2 := by omega
          have h1 := abs_tripleProd_le (taylorVectorCoeff F s β₁ β₂)
            (((γ₁ + 1 : ℕ) : ℝ) • taylorVectorCoeff F s (γ₁ + 1) γ₂)
            (((k - β₂ - γ₂ + 1 : ℕ) : ℝ) •
              taylorVectorCoeff F s (n - k - β₁ - γ₁) (k - β₂ - γ₂ + 1))
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
            Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
          have hc1 := hcard γ₁ (by omega); have hc2 := hcard (k - β₂ - γ₂) (by omega)
          calc _ ≤ _ := h1
            _ ≤ (C * ρ₀ ^ (β₁ + β₂)) * ((n + 1 : ℝ) * (C * ρ₀ ^ (γ₁ + 1 + γ₂))) *
                  ((n + 1 : ℝ) * (C * ρ₀ ^ ((n - k - β₁ - γ₁) + (k - β₂ - γ₂ + 1)))) := by
                gcongr <;> exact hbound _ _
            _ = (n + 1 : ℝ) ^ 2 * C ^ 3 * (ρ₀ ^ (β₁ + β₂) * ρ₀ ^ (γ₁ + 1 + γ₂) *
                  ρ₀ ^ ((n - k - β₁ - γ₁) + (k - β₂ - γ₂ + 1))) := by ring
            _ = M := by rw [← pow_add, ← pow_add, hsum, pow_add]; simp only [M]; ring
        · rw [abs_zero]; exact hM
      · have := mul_le_mul_of_nonneg_right (hcard (n - k) (by omega))
          (show 0 ≤ (n + 1 : ℝ) ^ 3 * M by positivity)
        simp only [M] at this ⊢; linarith
  have h1 := l1Norm_homogSum_le n (fun k ↦ dCoeff F s (n - k) k)
    ((n + 1 : ℝ) ^ 6 * (C ^ 3 * ρ₀ ^ 2) * ρ₀ ^ n) hd
  have hpow : (n + 1 : ℝ) ^ 7 ≤ (128 : ℝ) ^ n := by
    calc _ ≤ ((2 : ℝ) ^ n) ^ 7 := pow_le_pow_left₀ (by positivity) (nat_succ_le_two_pow n) 7
      _ = (128 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc _ ≤ (n + 1 : ℝ) ^ 7 * ((C ^ 3 * ρ₀ ^ 2) * ρ₀ ^ n) := by linarith
    _ ≤ (128 : ℝ) ^ n * ((C ^ 3 * ρ₀ ^ 2) * ρ₀ ^ n) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (C ^ 3 * ρ₀ ^ 2) * (128 * ρ₀) ^ n := by rw [mul_pow]; ring
    _ ≤ max 1 (C ^ 3 * ρ₀ ^ 2) * (max 1 (128 * ρ₀)) ^ n :=
        mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
          (by positivity) (by positivity)

/-! ### Section 4: Series Construction, Explicit Terms, `HasExpGrowth`, and Convergence -/

/-- Recursive homogeneous polynomial `S_{j, m}` for `(∑_{k≥1} P_{k+2}/R²)^j` (degree `m + 2j`). -/
noncomputable def cTailPowerPoly (F : ℝ² → ℝ³) (s : ℝ²) : ℕ → ℕ → MvPolynomial (Fin 2) ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, m => ∑ k ∈ Finset.Icc 1 m, cPoly F s (k + 2) * cTailPowerPoly F s j (m - k)

lemma cTailPowerPoly_zero_zero (F : ℝ² → ℝ³) (s : ℝ²) : cTailPowerPoly F s 0 0 = 1 := by rfl
lemma cTailPowerPoly_zero_succ (F : ℝ² → ℝ³) (s : ℝ²) (m : ℕ) :
    cTailPowerPoly F s 0 (m + 1) = 0 := by rfl
lemma cTailPowerPoly_succ (F : ℝ² → ℝ³) (s : ℝ²) (j m : ℕ) :
    cTailPowerPoly F s (j + 1) m =
      ∑ k ∈ Finset.Icc 1 m, cPoly F s (k + 2) * cTailPowerPoly F s j (m - k) := by rfl

lemma cTailPowerPoly_eq_zero_of_lt (F : ℝ² → ℝ³) (s : ℝ²) :
    ∀ j m : ℕ, m < j → cTailPowerPoly F s j m = 0
  | 0, _, h => by omega
  | j + 1, m, h => by
      rw [cTailPowerPoly_succ]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2
        rw [cTailPowerPoly_eq_zero_of_lt F s j (m - k) (by omega), mul_zero]

lemma isHomogeneous_cTailPowerPoly (F : ℝ² → ℝ³) (s : ℝ²) :
    ∀ j m : ℕ, (cTailPowerPoly F s j m).IsHomogeneous (m + 2 * j)
  | 0, 0 => by simpa [cTailPowerPoly_zero_zero] using MvPolynomial.isHomogeneous_one (Fin 2) ℝ
  | 0, m + 1 => by rw [cTailPowerPoly_zero_succ]; exact MvPolynomial.isHomogeneous_zero (Fin 2) ℝ _
  | j + 1, m => by
      rw [cTailPowerPoly_succ]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦ ?_
      have hkm := (Finset.mem_Icc.mp hk).2
      have hdeg : (k + 2) + ((m - k) + 2 * j) = m + 2 * (j + 1) := by omega
      simpa [hdeg] using (isHomogeneous_cPoly F s (k + 2)).mul
        (isHomogeneous_cTailPowerPoly F s j (m - k))

/-- Homogeneous polynomial `B_m(a)` of degree `3m` in `(1 + ∑_{k≥1} P_{k+2}/R²)^a`. -/
noncomputable def binomialHomogPoly (a : ℝ) (F : ℝ² → ℝ³) (s : ℝ²) (m : ℕ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    MvPolynomial.C (Ring.choose a j) * cPoly F s 2 ^ (m - j) * cTailPowerPoly F s j m

lemma binomialHomogPoly_def (a : ℝ) (F : ℝ² → ℝ³) (s : ℝ²) (m : ℕ) :
    binomialHomogPoly a F s m = ∑ j ∈ Finset.range (m + 1),
      MvPolynomial.C (Ring.choose a j) * cPoly F s 2 ^ (m - j) * cTailPowerPoly F s j m := by rfl

lemma isHomogeneous_binomialHomogPoly (a : ℝ) (F : ℝ² → ℝ³) (s : ℝ²) (m : ℕ) :
    (binomialHomogPoly a F s m).IsHomogeneous (3 * m) := by
  rw [binomialHomogPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (MvPolynomial.C (Ring.choose a j) *
      cPoly F s 2 ^ (m - j)).IsHomogeneous (2 * (m - j)) := by
    simpa [mul_comm] using ((isHomogeneous_cPoly F s 2).pow (m - j)).C_mul (Ring.choose a j)
  have hdeg : 2 * (m - j) + (m + 2 * j) = 3 * m := by omega
  simpa [hdeg] using h1.mul (isHomogeneous_cTailPowerPoly F s j m)

/-- Single-layer singular kernel series `4π 𝒢_s = ∑_{ℓ=1}^∞ R^{-2ℓ+1} P_{3ℓ-3}^{[ℓ]}`. -/
noncomputable def singleLayerKernelSeries (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) : SingularKernelSeries where
  Q := surfaceFirstForm F s
  hQ := (isPosDefForm_surfaceFirstForm_iff F s).mpr hreg
  m₁ := 0
  m₂ := -3
  hm₂ := le_rfl
  hm_neg := by norm_num
  poly := fun ℓ ↦ if ℓ = 0 then 0 else binomialHomogPoly (-1 / 2) F s (ℓ - 1)
  poly_homog := fun ℓ hℓ ↦ by
    have hne : ℓ ≠ 0 := by omega
    have hdeg : (3 * (ℓ : ℤ) + -3).toNat = 3 * (ℓ - 1) := by omega
    rw [ite_eq_right hne, hdeg]; exact isHomogeneous_binomialHomogPoly (-1 / 2) F s (ℓ - 1)

/-- Double-layer singular kernel series `4π ℋ̄_s = ∑_{ℓ=1}^∞ R^{-2ℓ-1} P_{3ℓ-1}^{[ℓ]}`. -/
noncomputable def doubleLayerKernelSeries (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) : SingularKernelSeries where
  Q := surfaceFirstForm F s
  hQ := (isPosDefForm_surfaceFirstForm_iff F s).mpr hreg
  m₁ := 1
  m₂ := -1
  hm₂ := by norm_num
  hm_neg := by norm_num
  poly := fun ℓ ↦
    if ℓ = 0 then 0
    else ∑ r ∈ Finset.range ℓ,
      cPoly F s 2 ^ r * dPoly F s (r + 2) * binomialHomogPoly (-3 / 2) F s (ℓ - 1 - r)
  poly_homog := fun ℓ hℓ ↦ by
    have hne : ℓ ≠ 0 := by omega
    have hdeg : (3 * (ℓ : ℤ) + -1).toNat = 3 * ℓ - 1 := by omega
    rw [ite_eq_right hne, hdeg]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r hr ↦ ?_
    have hrℓ : r ≤ ℓ - 1 := by have := Finset.mem_range.mp hr; omega
    have h1 : (cPoly F s 2 ^ r).IsHomogeneous (2 * r) := by
      simpa [mul_comm] using (isHomogeneous_cPoly F s 2).pow r
    have hsum : 2 * r + (r + 2) + 3 * (ℓ - 1 - r) = 3 * ℓ - 1 := by omega
    simpa [hsum] using (h1.mul (isHomogeneous_dPoly F s (r + 2))).mul
      (isHomogeneous_binomialHomogPoly (-3 / 2) F s (ℓ - 1 - r))

lemma singleLayerKernelSeries_Q (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) :
    (singleLayerKernelSeries F s hreg).Q = surfaceFirstForm F s := by rfl

lemma singleLayerKernelSeries_m₁ (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) :
    (singleLayerKernelSeries F s hreg).m₁ = 0 := by rfl

lemma singleLayerKernelSeries_poly (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) (ℓ : ℕ) :
    (singleLayerKernelSeries F s hreg).poly ℓ =
      if ℓ = 0 then 0 else binomialHomogPoly (-1 / 2) F s (ℓ - 1) := by rfl

lemma doubleLayerKernelSeries_Q (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) :
    (doubleLayerKernelSeries F s hreg).Q = surfaceFirstForm F s := by rfl

lemma doubleLayerKernelSeries_m₁ (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) :
    (doubleLayerKernelSeries F s hreg).m₁ = 1 := by rfl

lemma doubleLayerKernelSeries_poly (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) (ℓ : ℕ) :
    (doubleLayerKernelSeries F s hreg).poly ℓ =
      if ℓ = 0 then 0
      else ∑ r ∈ Finset.range ℓ,
        cPoly F s 2 ^ r * dPoly F s (r + 2) * binomialHomogPoly (-3 / 2) F s (ℓ - 1 - r) := by rfl

lemma singleLayerKernelSeries_order (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) :
    (singleLayerKernelSeries F s hreg).order = -1 := by
  rw [SingularKernelSeries.order_def]; norm_num [singleLayerKernelSeries]

lemma doubleLayerKernelSeries_order (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) :
    (doubleLayerKernelSeries F s hreg).order = -1 := by
  rw [SingularKernelSeries.order_def]; norm_num [doubleLayerKernelSeries]

private lemma choose_neg_half_zero : Ring.choose (-1 / 2 : ℝ) 0 = 1 := by simp
private lemma choose_neg_half_one : Ring.choose (-1 / 2 : ℝ) 1 = -1 / 2 := by simp
private lemma choose_neg_half_two : Ring.choose (-1 / 2 : ℝ) 2 = 3 / 8 := by
  rw [Ring.choose_eq_smul]; norm_num [descPochhammer_succ_right, Polynomial.smeval_mul]

private lemma choose_neg_three_halves_zero : Ring.choose (-3 / 2 : ℝ) 0 = 1 := by simp
private lemma choose_neg_three_halves_one : Ring.choose (-3 / 2 : ℝ) 1 = -3 / 2 := by simp
private lemma choose_neg_three_halves_two : Ring.choose (-3 / 2 : ℝ) 2 = 15 / 8 := by
  rw [Ring.choose_eq_smul]; norm_num [descPochhammer_succ_right, Polynomial.smeval_mul]

/-- First three explicit terms of `4π 𝒢_s` (eq. (9)). -/
noncomputable def gTerm1 (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  quadR (surfaceFirstForm F s) z ^ (-1 : ℤ)

lemma gTerm1_def (F : ℝ² → ℝ³) (s z : ℝ²) :
    gTerm1 F s z = quadR (surfaceFirstForm F s) z ^ (-1 : ℤ) := by rfl

/-- Second explicit term `g₂` of the single-layer kernel expansion `4π 𝒢_s` (eq. (9)). -/
noncomputable def gTerm2 (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  -(1 / 2) * quadR (surfaceFirstForm F s) z ^ (-3 : ℤ) *
    MvPolynomial.eval (fun i ↦ z i) (cPoly F s 3)

/-- Third explicit term `g₃` of the single-layer kernel expansion `4π 𝒢_s` (eq. (9)). -/
noncomputable def gTerm3 (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  -(1 / 2) * quadR (surfaceFirstForm F s) z ^ (-3 : ℤ) *
      MvPolynomial.eval (fun i ↦ z i) (cPoly F s 4) +
    (3 / 8) * quadR (surfaceFirstForm F s) z ^ (-5 : ℤ) *
      MvPolynomial.eval (fun i ↦ z i) (cPoly F s 3) ^ 2

/-- First explicit term `h₁` of the double-layer kernel expansion `4π ℋ̄_s` (eq. (16)). -/
noncomputable def hTerm1 (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  quadR (surfaceFirstForm F s) z ^ (-3 : ℤ) * MvPolynomial.eval (fun i ↦ z i) (dPoly F s 2)

/-- Second explicit term `h₂` of the double-layer kernel expansion `4π ℋ̄_s` (eq. (16)). -/
noncomputable def hTerm2 (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  quadR (surfaceFirstForm F s) z ^ (-3 : ℤ) * MvPolynomial.eval (fun i ↦ z i) (dPoly F s 3) -
    (3 / 2) * quadR (surfaceFirstForm F s) z ^ (-5 : ℤ) *
      MvPolynomial.eval (fun i ↦ z i) (dPoly F s 2) *
      MvPolynomial.eval (fun i ↦ z i) (cPoly F s 3)

/-- Third explicit term `h₃` of the double-layer kernel expansion `4π ℋ̄_s` (eq. (16)). -/
noncomputable def hTerm3 (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  quadR (surfaceFirstForm F s) z ^ (-3 : ℤ) * MvPolynomial.eval (fun i ↦ z i) (dPoly F s 4) -
    (3 / 2) * quadR (surfaceFirstForm F s) z ^ (-5 : ℤ) *
      MvPolynomial.eval (fun i ↦ z i) (dPoly F s 3) *
      MvPolynomial.eval (fun i ↦ z i) (cPoly F s 3) -
    (3 / 2) * quadR (surfaceFirstForm F s) z ^ (-5 : ℤ) *
      MvPolynomial.eval (fun i ↦ z i) (dPoly F s 2) *
      MvPolynomial.eval (fun i ↦ z i) (cPoly F s 4) +
    (15 / 8) * quadR (surfaceFirstForm F s) z ^ (-7 : ℤ) *
      MvPolynomial.eval (fun i ↦ z i) (dPoly F s 2) *
      MvPolynomial.eval (fun i ↦ z i) (cPoly F s 3) ^ 2

private lemma binomialHomogPoly_zero (a : ℝ) (F : ℝ² → ℝ³) (s : ℝ²) :
    binomialHomogPoly a F s 0 = 1 := by simp [binomialHomogPoly_def, cTailPowerPoly_zero_zero]

private lemma binomialHomogPoly_one (a : ℝ) (F : ℝ² → ℝ³) (s : ℝ²) :
    binomialHomogPoly a F s 1 = MvPolynomial.C a * cPoly F s 3 := by
  simp [binomialHomogPoly_def, Finset.sum_range_succ, cTailPowerPoly_zero_succ,
    cTailPowerPoly_succ, cTailPowerPoly_zero_zero]

private lemma binomialHomogPoly_two (a : ℝ) (F : ℝ² → ℝ³) (s : ℝ²) :
    binomialHomogPoly a F s 2 =
      MvPolynomial.C a * cPoly F s 2 * cPoly F s 4 +
        MvPolynomial.C (Ring.choose a 2) * cPoly F s 3 ^ 2 := by
  have hS12 : cTailPowerPoly F s 1 2 = cPoly F s 4 := by
    rw [cTailPowerPoly_succ, Finset.Icc_eq_cons_Ico (by norm_num : 1 ≤ 2)]
    simp [cTailPowerPoly_zero_succ, cTailPowerPoly_zero_zero]
  have hS22 : cTailPowerPoly F s 2 2 = cPoly F s 3 ^ 2 := by
    rw [cTailPowerPoly_succ, Finset.Icc_eq_cons_Ico (by norm_num : 1 ≤ 2)]
    simp [cTailPowerPoly_succ, cTailPowerPoly_zero_zero, sq]
  rw [binomialHomogPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [cTailPowerPoly_zero_succ, hS12, hS22]

lemma gTerm1_eq_term_one (F : ℝ² → ℝ³) (s : ℝ²) (hreg : ParametricSurface.normalCross F s ≠ 0)
    (z : ℝ²) : gTerm1 F s z = (singleLayerKernelSeries F s hreg).term 1 z := by
  simp [gTerm1, SingularKernelSeries.term_def, singleLayerKernelSeries, binomialHomogPoly_zero]

lemma gTerm2_eq_term_two (F : ℝ² → ℝ³) (s : ℝ²) (hreg : ParametricSurface.normalCross F s ≠ 0)
    (z : ℝ²) : gTerm2 F s z = (singleLayerKernelSeries F s hreg).term 2 z := by
  simp [gTerm2, SingularKernelSeries.term_def, singleLayerKernelSeries, binomialHomogPoly_one]; ring

private lemma eval_cPoly_two_eq {F : ℝ² → ℝ³} {s z : ℝ²}
    (hreg : ParametricSurface.normalCross F s ≠ 0) :
    MvPolynomial.eval (fun i ↦ z i) (cPoly F s 2) =
      quadR (surfaceFirstForm F s) z ^ 2 := by
  have hQ : IsPosDefForm (surfaceFirstForm F s) := (isPosDefForm_surfaceFirstForm_iff F s).mpr hreg
  rw [cPoly_two_eq_formPoly, eval_formPoly, hQ.quadR_sq]

private lemma quadR_zpow_mul_sq {F : ℝ² → ℝ³} {s z : ℝ²}
    (hreg : ParametricSurface.normalCross F s ≠ 0) (hz : z ≠ 0) (p q : ℤ) (k : ℕ)
    (hk : p + 2 * (k : ℤ) = q) :
    quadR (surfaceFirstForm F s) z ^ p * (quadR (surfaceFirstForm F s) z ^ 2) ^ k =
      quadR (surfaceFirstForm F s) z ^ q := by
  have hR := ((isPosDefForm_surfaceFirstForm_iff F s).mpr hreg).quadR_ne_zero hz
  rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hR, show p + ((2 * k : ℕ) : ℤ) = q by omega]

lemma gTerm3_eq_term_three (F : ℝ² → ℝ³) (s : ℝ²) (hreg : ParametricSurface.normalCross F s ≠ 0)
    {z : ℝ²} (hz : z ≠ 0) : gTerm3 F s z = (singleLayerKernelSeries F s hreg).term 3 z := by
  have hR2 := eval_cPoly_two_eq (z := z) hreg
  have hp3 : quadR (surfaceFirstForm F s) z ^ (-5 : ℤ) * quadR (surfaceFirstForm F s) z ^ 2 =
      quadR (surfaceFirstForm F s) z ^ (-3 : ℤ) := by
    simpa using quadR_zpow_mul_sq (z := z) hreg hz (-5) (-3) 1 rfl
  rw [SingularKernelSeries.term_def]
  simp only [singleLayerKernelSeries, show (3 : ℕ) ≠ 0 by norm_num, ite_false, Nat.reduceSub,
    binomialHomogPoly_two, choose_neg_half_two, map_add, map_mul, map_pow, MvPolynomial.eval_C,
    hR2, Nat.cast_zero, add_zero, Nat.cast_ofNat]
  rw [show (-2 * (3 : ℤ) + 1 : ℤ) = -5 by norm_num, gTerm3, ← hp3]
  ring

lemma hTerm1_eq_term_one (F : ℝ² → ℝ³) (s : ℝ²) (hreg : ParametricSurface.normalCross F s ≠ 0)
    (z : ℝ²) : hTerm1 F s z = (doubleLayerKernelSeries F s hreg).term 1 z := by
  simp [hTerm1, SingularKernelSeries.term_def, doubleLayerKernelSeries, binomialHomogPoly_zero]

lemma hTerm2_eq_term_two (F : ℝ² → ℝ³) (s : ℝ²) (hreg : ParametricSurface.normalCross F s ≠ 0)
    {z : ℝ²} (hz : z ≠ 0) : hTerm2 F s z = (doubleLayerKernelSeries F s hreg).term 2 z := by
  have hR2 := eval_cPoly_two_eq (z := z) hreg
  have hp3 : quadR (surfaceFirstForm F s) z ^ (-5 : ℤ) * quadR (surfaceFirstForm F s) z ^ 2 =
      quadR (surfaceFirstForm F s) z ^ (-3 : ℤ) := by
    simpa using quadR_zpow_mul_sq (z := z) hreg hz (-5) (-3) 1 rfl
  rw [SingularKernelSeries.term_def]
  simp only [doubleLayerKernelSeries, show (2 : ℕ) ≠ 0 by norm_num, ite_false,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, one_mul, binomialHomogPoly_zero, binomialHomogPoly_one,
    map_add, map_mul, MvPolynomial.eval_C, hR2, mul_one, Nat.cast_ofNat, Nat.cast_one]
  rw [show (-2 * ((2 : ℤ) + 1) + 1 : ℤ) = -5 by norm_num, hTerm2, ← hp3]
  ring

lemma hTerm3_eq_term_three (F : ℝ² → ℝ³) (s : ℝ²) (hreg : ParametricSurface.normalCross F s ≠ 0)
    {z : ℝ²} (hz : z ≠ 0) : hTerm3 F s z = (doubleLayerKernelSeries F s hreg).term 3 z := by
  have hR2 := eval_cPoly_two_eq (z := z) hreg
  have hp5 : quadR (surfaceFirstForm F s) z ^ (-7 : ℤ) * quadR (surfaceFirstForm F s) z ^ 2 =
      quadR (surfaceFirstForm F s) z ^ (-5 : ℤ) := by
    simpa using quadR_zpow_mul_sq (z := z) hreg hz (-7) (-5) 1 rfl
  have hp3 := quadR_zpow_mul_sq (z := z) hreg hz (-7) (-3) 2 rfl
  rw [SingularKernelSeries.term_def]
  simp only [doubleLayerKernelSeries, show (3 : ℕ) ≠ 0 by norm_num, ite_false,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, one_mul, binomialHomogPoly_zero, binomialHomogPoly_one,
    binomialHomogPoly_two, choose_neg_three_halves_two, map_add, map_mul, map_pow,
    MvPolynomial.eval_C, hR2, mul_one, Nat.cast_ofNat, Nat.cast_one]
  rw [show (-2 * ((3 : ℤ) + 1) + 1 : ℤ) = -7 by norm_num, hTerm3, ← hp3, ← hp5]
  ring

lemma gTerm_hTerm_zeta_values (F : ℝ² → ℝ³) (s : ℝ²)
    (hreg : ParametricSurface.normalCross F s ≠ 0) :
    ((1 : ℤ) + (singleLayerKernelSeries F s hreg).order - 1 = -1 ∧
      (2 : ℤ) + (singleLayerKernelSeries F s hreg).order - 1 = 0 ∧
      (3 : ℤ) + (singleLayerKernelSeries F s hreg).order - 1 = 1) ∧
    ((1 : ℤ) + (doubleLayerKernelSeries F s hreg).order - 1 = -1 ∧
      (2 : ℤ) + (doubleLayerKernelSeries F s hreg).order - 1 = 0 ∧
      (3 : ℤ) + (doubleLayerKernelSeries F s hreg).order - 1 = 1) := by
  rw [singleLayerKernelSeries_order, doubleLayerKernelSeries_order]; norm_num

/-- Line point `(z₁, v z₁)` on `L_v` (eqs. (6)–(8), (13)–(15)). -/
def lineVec (v z₁ : ℝ) : ℝ² := mkVec2 z₁ (v * z₁)

lemma lineVec_eq_smul (v z₁ : ℝ) : lineVec v z₁ = z₁ • mkVec2 1 v := by
  ext i; fin_cases i <;> simp [lineVec, mul_comm]

/-- 1D line-restricted regular part `r_v(z₁) = |z₁| · 4π 𝒢_v(z₁)` (eq. (6)). -/
noncomputable def singleLayerLineReg (F : ℝ² → ℝ³) (s : ℝ²) (v z₁ : ℝ) : ℝ :=
  |z₁| * (4 * Real.pi * singleLayerKernel3D (F s) (F (s - lineVec v z₁)))

/-- 1D line-restricted regular part `r_v(z₁) = |z₁| · 4π ℋ̄_v(z₁)` (eq. (13)). -/
noncomputable def doubleLayerLineReg (F : ℝ² → ℝ³) (s : ℝ²) (v z₁ : ℝ) : ℝ :=
  |z₁| * (4 * Real.pi * weightedDoubleLayerKernel F s (s - lineVec v z₁))

/-- On `L_v`, `|z₁| * K.term (m + 1) (lineVec v z₁) = K.term (m + 1) (1, v) * z₁ ^ m`. -/
theorem abs_mul_term_lineVec (K : SingularKernelSeries) (hord : K.order = -1) (v : ℝ)
    {z₁ : ℝ} (hz₁ : z₁ ≠ 0) (m : ℕ) :
    |z₁| * K.term (m + 1) (lineVec v z₁) = K.term (m + 1) (mkVec2 1 v) * z₁ ^ m := by
  rw [SingularKernelSeries.term_def, SingularKernelSeries.term_def, lineVec_eq_smul,
    quadR_smul, mul_zpow, eval_isHomogeneous_smul (K.poly_isHomogeneous (by omega))]
  have hdeg : K.polyDeg (m + 1) = 2 * (m + K.m₁) + m := by
    have hz := K.term_zeta (ℓ := m + 1) (by omega); rw [hord] at hz; omega
  have habs : |z₁| * |z₁| ^ (-2 * (((m + 1 : ℕ) : ℤ) + (K.m₁ : ℤ)) + 1) =
      (z₁ ^ (2 * (m + K.m₁)))⁻¹ := by
    have h1 : |z₁| * |z₁| ^ (-2 * (((m + 1 : ℕ) : ℤ) + (K.m₁ : ℤ)) + 1) =
        |z₁| ^ (1 + (-2 * (((m + 1 : ℕ) : ℤ) + (K.m₁ : ℤ)) + 1)) := by
      conv_lhs => arg 1; rw [← zpow_one |z₁|]
      rw [← zpow_add₀ (abs_ne_zero.mpr hz₁)]
    have h2 : (1 + (-2 * (((m + 1 : ℕ) : ℤ) + (K.m₁ : ℤ)) + 1) : ℤ) =
        -((2 * (m + K.m₁) : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, zpow_neg, zpow_natCast, pow_mul, sq_abs, ← pow_mul]
  have hpow : (z₁ ^ (2 * (m + K.m₁)))⁻¹ * z₁ ^ K.polyDeg (m + 1) = z₁ ^ m := by
    rw [hdeg, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz₁), one_mul]
  calc _ = (|z₁| * |z₁| ^ (-2 * (((m + 1 : ℕ) : ℤ) + (K.m₁ : ℤ)) + 1)) * z₁ ^ K.polyDeg (m + 1) *
        (quadR K.Q (mkVec2 1 v) ^ (-2 * (((m + 1 : ℕ) : ℤ) + (K.m₁ : ℤ)) + 1) *
          MvPolynomial.eval (fun i ↦ mkVec2 1 v i) (K.poly (m + 1))) := by ring
    _ = _ := by rw [habs, hpow]; ring

end Papers.arxiv_2203_11538

end
