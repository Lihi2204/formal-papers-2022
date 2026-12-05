module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esra Erkan, Kazuhiko Takano, Mehmet
   Gülbahar, "Locally Product-like Statistical Manifolds and Their Hypersurfaces",
   arXiv:2212.02862v1, https://arxiv.org/abs/2212.02862v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02862.Defs

import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Ambient Coordinate Examples on `ℝ^4`

Faithful formalizations of `ex1` and `exx2` from `arXiv:2212.02862` (`main.tex:171–201` and
`226–247`) on `EuclideanSpace ℝ (Fin 4)` equipped with the standard smooth model `𝓡 4`:
the diagonal Riemannian metric `gEx1`, the dual almost product structures `FEx1` and `FStarEx1`,
the locally product-like statistical connection `covEx2`, and its conjugate connection `covEx2Dual`.

## Main declarations

- `coordField4`: standard coordinate basis vector fields `∂_i` (`i : Fin 4`) on `ℝ^4`.
- `gEx1`, `FEx1`, `FStarEx1`, `SEx1`: almost product-like Riemannian manifold of `ex1`.
- `SEx1_isNontrivial`, `isAlmostProductLike_ex1`, `isAlmostProductLike_ex1_dual`.
- `connFormEx2`, `covEx2`, `covEx2Dual`: statistical connection and dual connection of `exx2`,
  with all `16` Christoffel symbol evaluations, `isTorsionFree_covEx2`,
  `isStatisticalConnection_covEx2`, `isLocallyProductLike_exx2`, and
  `isLocallyProductLike_exx2_dual`.

## Source correspondence

- `main.tex` (`arXiv:2212.02862`):
  - `\label{ex1}` (`main.tex:171–201`): `gEx1`, `FEx1`, `FStarEx1`, `SEx1`, `SEx1_isNontrivial`,
    `isAlmostProductLike_ex1`, `isAlmostProductLike_ex1_dual`.
  - `\label{exx2}` (`main.tex:226–247`): `connFormEx2`, `covEx2`, `covEx2Dual`,
    Christoffel evaluations (`covEx2_coordField4_*`, `covEx2Dual_coordField4_*`),
    `isTorsionFree_covEx2`, `isStatisticalConnection_covEx2`, `isLocallyProductLike_exx2`,
    `isLocallyProductLike_exx2_dual`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### 1. Coordinate Basis Vector Fields on `EuclideanSpace ℝ (Fin 4)` -/

section CoordFields

/-- The `i`-th standard coordinate vector field `∂_i` on `EuclideanSpace ℝ (Fin 4)`. -/
def coordField4 (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) : TangentSpace (𝓡 4) x :=
  (tangentSpaceCastModel (𝓡 4) x).symm (EuclideanSpace.single i 1)

/-- Definitional unfolding of `coordField4`. -/
theorem coordField4_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordField4 i x = (tangentSpaceCastModel (𝓡 4) x).symm (EuclideanSpace.single i 1) := by
  rw [coordField4]

/-- Evaluation of `coordField4 i x` under `tangentSpaceCastModel`. -/
@[simp]
theorem tangentSpaceCastModel_coordField4 (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    tangentSpaceCastModel (𝓡 4) x (coordField4 i x) = EuclideanSpace.single i 1 := by
  rw [coordField4_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Coordinate component evaluation of `coordField4 i x`. -/
theorem coordField4_coord (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    tangentSpaceCastModel (𝓡 4) x (coordField4 i x) j = if j = i then 1 else 0 := by
  simp [EuclideanSpace.single]

/-- Smoothness of the coordinate basis vector field `coordField4 i`. -/
theorem contMDiff_coordField4 (i : Fin 4) : CMDiff ∞ (T% (coordField4 i)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

/-- Pointwise differentiability of the coordinate basis vector field `coordField4 i`. -/
theorem mdifferentiableAt_coordField4 (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    MDiffAt (T% (coordField4 i)) x :=
  (contMDiff_coordField4 i x).mdifferentiableAt (by simp)

/-- The flat Levi-Civita connection on `EuclideanSpace ℝ (Fin 4)` annihilates `coordField4`. -/
@[simp]
theorem leviCivitaConnection_coordField4 (j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (coordField4 j) x = 0 :=
  leviCivitaConnection_const_model_space (EuclideanSpace.single j (1 : ℝ)) x

private theorem single4_val (i j : Fin 4) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
  simp [EuclideanSpace.single]

end CoordFields

/-! ### 2. Example 1: Almost Product-like Riemannian Manifold on `ℝ^4` (`ex1`) -/

section Example1

private def diagTerm4 (i : Fin 4) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)

/-- Fiberwise bilinear form of the Riemannian metric `g~` from `ex1` (`main.tex:184–189`). -/
def metricFormEx1 (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ :=
  (1 + Real.exp (-x 0 + x 2)) • diagTerm4 0 +
    Real.exp (x 0 - x 2) • diagTerm4 1 +
    Real.exp (-x 0 + x 2) • diagTerm4 2 +
    Real.exp (x 0 - x 2) • diagTerm4 3

/-- Coordinate evaluation of `metricFormEx1` at `x`. -/
theorem metricFormEx1_apply (x : EuclideanSpace ℝ (Fin 4)) (u v : TangentSpace (𝓡 4) x) :
    metricFormEx1 x u v =
      (1 + Real.exp (-x 0 + x 2)) *
          tangentSpaceCastModel (𝓡 4) x u 0 * tangentSpaceCastModel (𝓡 4) x v 0 +
        Real.exp (x 0 - x 2) *
          tangentSpaceCastModel (𝓡 4) x u 1 * tangentSpaceCastModel (𝓡 4) x v 1 +
        Real.exp (-x 0 + x 2) *
          tangentSpaceCastModel (𝓡 4) x u 2 * tangentSpaceCastModel (𝓡 4) x v 2 +
        Real.exp (x 0 - x 2) *
          tangentSpaceCastModel (𝓡 4) x u 3 * tangentSpaceCastModel (𝓡 4) x v 3 := by
  change ((1 + Real.exp (-x 0 + x 2)) • diagTerm4 0 +
      Real.exp (x 0 - x 2) • diagTerm4 1 +
      Real.exp (-x 0 + x 2) • diagTerm4 2 +
      Real.exp (x 0 - x 2) • diagTerm4 3)
    (tangentSpaceCastModel (𝓡 4) x u) (tangentSpaceCastModel (𝓡 4) x v) = _
  simp only [diagTerm4, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  ring

private theorem contMDiff_metricFormEx1 :
    ContMDiff (𝓡 4)
      ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun x : EuclideanSpace ℝ (Fin 4) ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
          (E := fun y : EuclideanSpace ℝ (Fin 4) ↦
            TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) x (metricFormEx1 x)) := by
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have hx02 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ -x 0 + x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.neg.add
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hx02' : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 - x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have he1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 0 + x 2)) :=
    Real.contDiff_exp.comp hx02
  have he2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (x 0 - x 2)) :=
    Real.contDiff_exp.comp hx02'
  have hc : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (1 + Real.exp (-x 0 + x 2)) • diagTerm4 0 + Real.exp (x 0 - x 2) • diagTerm4 1 +
        Real.exp (-x 0 + x 2) • diagTerm4 2 + Real.exp (x 0 - x 2) • diagTerm4 3) :=
    ((((contDiff_const.add he1).smul contDiff_const).add
      (he2.smul contDiff_const)).add
      (he1.smul contDiff_const)).add
      (he2.smul contDiff_const)
  intro x; rw [contMDiffAt_section_iff]
  refine (contMDiff_iff_contDiff.mpr hc x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  ext u v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply, hom_trivializationAt_baseSet,
    TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
    Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Std.le_refl,
    inf_of_le_left, Set.mem_univ, Trivialization.coe_linearMapAt_of_mem,
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  rfl

/-- Riemannian metric `g~` on `ℝ^4` from `ex1` (`main.tex:184–189`). -/
def gEx1 :
    ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) x) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection ⟨metricFormEx1, contMDiff_metricFormEx1⟩
    ((mem_positiveDefiniteBilinearSections _).2
      ⟨(mem_symmetricBilinearSections _).2 fun x u v ↦ by
          change metricFormEx1 x u v = metricFormEx1 x v u
          rw [metricFormEx1_apply, metricFormEx1_apply]; ring,
        fun x u hu ↦ by
          change 0 < metricFormEx1 x u u
          rw [metricFormEx1_apply]
          set u' : EuclideanSpace ℝ (Fin 4) := tangentSpaceCastModel (𝓡 4) x u
          have hu' : u' ≠ 0 := by simpa [u'] using hu
          have hne : u' 0 ≠ 0 ∨ u' 1 ≠ 0 ∨ u' 2 ≠ 0 ∨ u' 3 ≠ 0 := by
            by_contra! h0; apply hu'; ext i; fin_cases i
            · exact h0.1
            · exact h0.2.1
            · exact h0.2.2.1
            · exact h0.2.2.2
          have t0 : 0 ≤ (1 + Real.exp (-x 0 + x 2)) * u' 0 * u' 0 := by
            nlinarith [Real.exp_pos (-x 0 + x 2), mul_self_nonneg (u' 0)]
          have t1 : 0 ≤ Real.exp (x 0 - x 2) * u' 1 * u' 1 := by
            nlinarith [Real.exp_pos (x 0 - x 2), mul_self_nonneg (u' 1)]
          have t2 : 0 ≤ Real.exp (-x 0 + x 2) * u' 2 * u' 2 := by
            nlinarith [Real.exp_pos (-x 0 + x 2), mul_self_nonneg (u' 2)]
          have t3 : 0 ≤ Real.exp (x 0 - x 2) * u' 3 * u' 3 := by
            nlinarith [Real.exp_pos (x 0 - x 2), mul_self_nonneg (u' 3)]
          rcases hne with h0 | h1 | h2 | h3
          · have hp : 0 < (1 + Real.exp (-x 0 + x 2)) * u' 0 * u' 0 := by
              rw [mul_assoc]; exact mul_pos (by linarith [Real.exp_pos (-x 0 + x 2)])
                (mul_self_pos.mpr h0)
            linarith
          · have hp : 0 < Real.exp (x 0 - x 2) * u' 1 * u' 1 := by
              rw [mul_assoc]; exact mul_pos (Real.exp_pos _) (mul_self_pos.mpr h1)
            linarith
          · have hp : 0 < Real.exp (-x 0 + x 2) * u' 2 * u' 2 := by
              rw [mul_assoc]; exact mul_pos (Real.exp_pos _) (mul_self_pos.mpr h2)
            linarith
          · have hp : 0 < Real.exp (x 0 - x 2) * u' 3 * u' 3 := by
              rw [mul_assoc]; exact mul_pos (Real.exp_pos _) (mul_self_pos.mpr h3)
            linarith⟩)

/-- Coordinate evaluation of `gEx1.inner` at `x`. -/
@[simp low]
theorem gEx1_inner (x : EuclideanSpace ℝ (Fin 4)) (u v : TangentSpace (𝓡 4) x) :
    gEx1.inner x u v =
      (1 + Real.exp (-x 0 + x 2)) *
          tangentSpaceCastModel (𝓡 4) x u 0 * tangentSpaceCastModel (𝓡 4) x v 0 +
        Real.exp (x 0 - x 2) *
          tangentSpaceCastModel (𝓡 4) x u 1 * tangentSpaceCastModel (𝓡 4) x v 1 +
        Real.exp (-x 0 + x 2) *
          tangentSpaceCastModel (𝓡 4) x u 2 * tangentSpaceCastModel (𝓡 4) x v 2 +
        Real.exp (x 0 - x 2) *
          tangentSpaceCastModel (𝓡 4) x u 3 * tangentSpaceCastModel (𝓡 4) x v 3 :=
  (ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x u v).trans
    (metricFormEx1_apply x u v)

/-- Off-diagonal inner products of coordinate basis vector fields vanish under `gEx1`. -/
@[simp]
theorem gEx1_inner_coordField4_ne {i j : Fin 4} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin 4)) :
    gEx1.inner x (coordField4 i x) (coordField4 j x) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [EuclideanSpace.single]

/-- `gEx1(∂_0, ∂_0) = 1 + exp(-x_0 + x_2)`. -/
@[simp]
theorem gEx1_inner_coordField4_zero (x : EuclideanSpace ℝ (Fin 4)) :
    gEx1.inner x (coordField4 0 x) (coordField4 0 x) = 1 + Real.exp (-x 0 + x 2) := by
  simp [EuclideanSpace.single]

/-- `gEx1(∂_1, ∂_1) = exp(x_0 - x_2)`. -/
@[simp]
theorem gEx1_inner_coordField4_one (x : EuclideanSpace ℝ (Fin 4)) :
    gEx1.inner x (coordField4 1 x) (coordField4 1 x) = Real.exp (x 0 - x 2) := by
  simp [EuclideanSpace.single]

/-- `gEx1(∂_2, ∂_2) = exp(-x_0 + x_2)`. -/
@[simp]
theorem gEx1_inner_coordField4_two (x : EuclideanSpace ℝ (Fin 4)) :
    gEx1.inner x (coordField4 2 x) (coordField4 2 x) = Real.exp (-x 0 + x 2) := by
  simp [EuclideanSpace.single]

/-- `gEx1(∂_3, ∂_3) = exp(x_0 - x_2)`. -/
@[simp]
theorem gEx1_inner_coordField4_three (x : EuclideanSpace ℝ (Fin 4)) :
    gEx1.inner x (coordField4 3 x) (coordField4 3 x) = Real.exp (x 0 - x 2) := by
  simp [EuclideanSpace.single]

/-- Almost product `(1, 1)`-tensor `F` on `ℝ^4` from `ex1` (`main.tex:175–180`). -/
def FEx1 (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp
      (tangentSpaceCastModel (𝓡 4) x).toContinuousLinearMap).smulRight (coordField4 0 x) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp
      (tangentSpaceCastModel (𝓡 4) x).toContinuousLinearMap).smulRight (coordField4 1 x) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp
      (tangentSpaceCastModel (𝓡 4) x).toContinuousLinearMap).smulRight (coordField4 2 x) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp
      (tangentSpaceCastModel (𝓡 4) x).toContinuousLinearMap).smulRight (coordField4 3 x)

/-- Coordinate evaluation of `FEx1 x u` under `tangentSpaceCastModel`. -/
@[simp]
theorem tangentSpaceCastModel_FEx1 (x : EuclideanSpace ℝ (Fin 4))
    (u : TangentSpace (𝓡 4) x) :
    tangentSpaceCastModel (𝓡 4) x (FEx1 x u) =
      tangentSpaceCastModel (𝓡 4) x u 2 • EuclideanSpace.single 0 1 +
        tangentSpaceCastModel (𝓡 4) x u 3 • EuclideanSpace.single 1 1 +
        tangentSpaceCastModel (𝓡 4) x u 0 • EuclideanSpace.single 2 1 +
        tangentSpaceCastModel (𝓡 4) x u 1 • EuclideanSpace.single 3 1 := by
  rw [FEx1]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, EuclideanSpace.coe_proj, map_add, map_smul,
    tangentSpaceCastModel_coordField4]

/-- Coordinate component evaluation of `FEx1` (`main.tex:175–180`). -/
theorem FEx1_apply_coords (x : EuclideanSpace ℝ (Fin 4)) (u : TangentSpace (𝓡 4) x) :
    tangentSpaceCastModel (𝓡 4) x (FEx1 x u) 0 = tangentSpaceCastModel (𝓡 4) x u 2 ∧
      tangentSpaceCastModel (𝓡 4) x (FEx1 x u) 1 = tangentSpaceCastModel (𝓡 4) x u 3 ∧
      tangentSpaceCastModel (𝓡 4) x (FEx1 x u) 2 = tangentSpaceCastModel (𝓡 4) x u 0 ∧
      tangentSpaceCastModel (𝓡 4) x (FEx1 x u) 3 = tangentSpaceCastModel (𝓡 4) x u 1 := by
  simp [EuclideanSpace.single]

/-- Column `1` of `FEx1`: `F(∂_0) = ∂_2`. -/
@[simp]
theorem FEx1_coordField4_zero (x : EuclideanSpace ℝ (Fin 4)) :
    FEx1 x (coordField4 0 x) = coordField4 2 x := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Column `2` of `FEx1`: `F(∂_1) = ∂_3`. -/
@[simp]
theorem FEx1_coordField4_one (x : EuclideanSpace ℝ (Fin 4)) :
    FEx1 x (coordField4 1 x) = coordField4 3 x := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Column `3` of `FEx1`: `F(∂_2) = ∂_0`. -/
@[simp]
theorem FEx1_coordField4_two (x : EuclideanSpace ℝ (Fin 4)) :
    FEx1 x (coordField4 2 x) = coordField4 0 x := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Column `4` of `FEx1`: `F(∂_3) = ∂_1`. -/
@[simp]
theorem FEx1_coordField4_three (x : EuclideanSpace ℝ (Fin 4)) :
    FEx1 x (coordField4 3 x) = coordField4 1 x := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Dual `(1, 1)`-tensor `F*` on `ℝ^4` from `ex1` (`main.tex:193–198`). -/
def FStarEx1 (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x :=
  ((1 + Real.exp (x 0 - x 2))⁻¹ •
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp
        (tangentSpaceCastModel (𝓡 4) x).toContinuousLinearMap)).smulRight (coordField4 0 x) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp
      (tangentSpaceCastModel (𝓡 4) x).toContinuousLinearMap).smulRight (coordField4 1 x) +
    ((1 + Real.exp (x 0 - x 2)) •
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp
        (tangentSpaceCastModel (𝓡 4) x).toContinuousLinearMap)).smulRight (coordField4 2 x) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp
      (tangentSpaceCastModel (𝓡 4) x).toContinuousLinearMap).smulRight (coordField4 3 x)

/-- Coordinate evaluation of `FStarEx1 x u` under `tangentSpaceCastModel`. -/
@[simp]
theorem tangentSpaceCastModel_FStarEx1 (x : EuclideanSpace ℝ (Fin 4))
    (u : TangentSpace (𝓡 4) x) :
    tangentSpaceCastModel (𝓡 4) x (FStarEx1 x u) =
      ((1 + Real.exp (x 0 - x 2))⁻¹ * tangentSpaceCastModel (𝓡 4) x u 2) •
          EuclideanSpace.single 0 1 +
        tangentSpaceCastModel (𝓡 4) x u 3 • EuclideanSpace.single 1 1 +
        ((1 + Real.exp (x 0 - x 2)) * tangentSpaceCastModel (𝓡 4) x u 0) •
          EuclideanSpace.single 2 1 +
        tangentSpaceCastModel (𝓡 4) x u 1 • EuclideanSpace.single 3 1 := by
  rw [FStarEx1]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, EuclideanSpace.coe_proj,
    smul_eq_mul, map_add, map_smul, tangentSpaceCastModel_coordField4]

/-- Coordinate component evaluation of `FStarEx1` (`main.tex:193–198`). -/
theorem FStarEx1_apply_coords (x : EuclideanSpace ℝ (Fin 4)) (u : TangentSpace (𝓡 4) x) :
    tangentSpaceCastModel (𝓡 4) x (FStarEx1 x u) 0 =
        (1 + Real.exp (x 0 - x 2))⁻¹ * tangentSpaceCastModel (𝓡 4) x u 2 ∧
      tangentSpaceCastModel (𝓡 4) x (FStarEx1 x u) 1 = tangentSpaceCastModel (𝓡 4) x u 3 ∧
      tangentSpaceCastModel (𝓡 4) x (FStarEx1 x u) 2 =
        (1 + Real.exp (x 0 - x 2)) * tangentSpaceCastModel (𝓡 4) x u 0 ∧
      tangentSpaceCastModel (𝓡 4) x (FStarEx1 x u) 3 = tangentSpaceCastModel (𝓡 4) x u 1 := by
  simp [EuclideanSpace.single]

/-- Column `1` of `FStarEx1`: `F*(∂_0) = (1 + exp(x_0 - x_2)) ∂_2`. -/
@[simp]
theorem FStarEx1_coordField4_zero (x : EuclideanSpace ℝ (Fin 4)) :
    FStarEx1 x (coordField4 0 x) = (1 + Real.exp (x 0 - x 2)) • coordField4 2 x := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Column `2` of `FStarEx1`: `F*(∂_1) = ∂_3`. -/
@[simp]
theorem FStarEx1_coordField4_one (x : EuclideanSpace ℝ (Fin 4)) :
    FStarEx1 x (coordField4 1 x) = coordField4 3 x := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Column `3` of `FStarEx1`: `F*(∂_2) = (1 + exp(x_0 - x_2))⁻¹ ∂_0`. -/
@[simp]
theorem FStarEx1_coordField4_two (x : EuclideanSpace ℝ (Fin 4)) :
    FStarEx1 x (coordField4 2 x) = (1 + Real.exp (x 0 - x 2))⁻¹ • coordField4 0 x := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Column `4` of `FStarEx1`: `F*(∂_3) = ∂_1`. -/
@[simp]
theorem FStarEx1_coordField4_three (x : EuclideanSpace ℝ (Fin 4)) :
    FStarEx1 x (coordField4 3 x) = coordField4 1 x := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private theorem contMDiff_FEx1 :
    ContMDiff (𝓡 4)
      ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (E := fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y)
        x (FEx1 x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 4) (F := EuclideanSpace ℝ (Fin 4))
    (V := TangentSpace (𝓡 4)) (G := EuclideanSpace ℝ (Fin 4)) (W := TangentSpace (𝓡 4))
    FEx1).2 fun X hX ↦ ?_
  rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
  have hXc (i : Fin 4) : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ tangentSpaceCastModel (𝓡 4) x (X x) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hX
  have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ FEx1 x (X x)) =
      fun x ↦ tangentSpaceCastModel (𝓡 4) x (X x) 2 • EuclideanSpace.single 0 1 +
        tangentSpaceCastModel (𝓡 4) x (X x) 3 • EuclideanSpace.single 1 1 +
        tangentSpaceCastModel (𝓡 4) x (X x) 0 • EuclideanSpace.single 2 1 +
        tangentSpaceCastModel (𝓡 4) x (X x) 1 • EuclideanSpace.single 3 1 := by
    funext x
    exact (tangentSpaceCastModel_FEx1 x (X x))
  rw [heq]
  exact (((hXc 2).smul contDiff_const).add ((hXc 3).smul contDiff_const)).add
    ((hXc 0).smul contDiff_const) |>.add ((hXc 1).smul contDiff_const)

private theorem contMDiff_FStarEx1 :
    ContMDiff (𝓡 4)
      ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (E := fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y)
        x (FStarEx1 x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 4) (F := EuclideanSpace ℝ (Fin 4))
    (V := TangentSpace (𝓡 4)) (G := EuclideanSpace ℝ (Fin 4)) (W := TangentSpace (𝓡 4))
    FStarEx1).2 fun X hX ↦ ?_
  rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
  have hXc (i : Fin 4) : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ tangentSpaceCastModel (𝓡 4) x (X x) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hX
  have hden : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 + Real.exp (x 0 - x 2)) :=
    contDiff_const.add (Real.contDiff_exp.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff))
  have hinv : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ (1 + Real.exp (x 0 - x 2))⁻¹) :=
    hden.inv fun x ↦ by positivity
  have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ FStarEx1 x (X x)) =
      fun x ↦ ((1 + Real.exp (x 0 - x 2))⁻¹ * tangentSpaceCastModel (𝓡 4) x (X x) 2) •
          EuclideanSpace.single 0 1 +
        tangentSpaceCastModel (𝓡 4) x (X x) 3 • EuclideanSpace.single 1 1 +
        ((1 + Real.exp (x 0 - x 2)) * tangentSpaceCastModel (𝓡 4) x (X x) 0) •
          EuclideanSpace.single 2 1 +
        tangentSpaceCastModel (𝓡 4) x (X x) 1 • EuclideanSpace.single 3 1 := by
    funext x
    exact (tangentSpaceCastModel_FStarEx1 x (X x))
  rw [heq]
  exact (((hinv.mul (hXc 2)).smul contDiff_const).add ((hXc 3).smul contDiff_const)).add
    ((hden.mul (hXc 0)).smul contDiff_const) |>.add ((hXc 1).smul contDiff_const)

/-- Involution `FEx1^2 = I` (`main.tex:182`). -/
theorem FEx1_sq (x : EuclideanSpace ℝ (Fin 4)) (v : TangentSpace (𝓡 4) x) :
    FEx1 x (FEx1 x v) = v := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Adjointness `gEx1(FEx1 u, v) = gEx1(u, FStarEx1 v)` (`main.tex:193–200`). -/
theorem gEx1_inner_FEx1_eq (x : EuclideanSpace ℝ (Fin 4)) (u v : TangentSpace (𝓡 4) x) :
    gEx1.inner x (FEx1 x u) v = gEx1.inner x u (FStarEx1 x v) := by
  have hinv : Real.exp (x 0 - x 2) = (Real.exp (-x 0 + x 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hexp : Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  have hpos : 1 + (Real.exp (-x 0 + x 2))⁻¹ ≠ 0 := by positivity
  simp only [gEx1_inner, tangentSpaceCastModel_FEx1, tangentSpaceCastModel_FStarEx1,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single4_val]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  rw [hinv]
  field_simp
  ring

/-- The almost product-like Riemannian structure `(ℝ^4, gEx1, FEx1, FStarEx1)` (`ex1`). -/
def SEx1 : AlmostProductLikeStructure (𝓡 4) (EuclideanSpace ℝ (Fin 4)) gEx1 where
  F := FEx1
  FStar := FStarEx1
  contMDiff_F := contMDiff_FEx1
  contMDiff_FStar := contMDiff_FStarEx1
  F_sq := FEx1_sq
  inner_F_eq := gEx1_inner_FEx1_eq

/-- Definitional equality for `SEx1.F`. -/
@[simp]
theorem SEx1_F (x : EuclideanSpace ℝ (Fin 4)) : SEx1.F x = FEx1 x := by
  rw [SEx1]

/-- Definitional equality for `SEx1.FStar`. -/
@[simp]
theorem SEx1_FStar (x : EuclideanSpace ℝ (Fin 4)) : SEx1.FStar x = FStarEx1 x := by
  rw [SEx1]

/-- Pointwise non-triviality `SEx1.F x ≠ ±I` at every `x : ℝ^4`. -/
theorem SEx1_isPointwiseNontrivial : SEx1.IsPointwiseNontrivial := by
  rw [AlmostProductLikeStructure.isPointwiseNontrivial_iff]
  intro x
  constructor <;> intro h
  · have h0 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 4) x w 0)
      (congr($h (coordField4 0 x)))
    simp [EuclideanSpace.single] at h0
  · have h0 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 4) x w 0)
      (congr($h (coordField4 0 x)))
    simp [EuclideanSpace.single] at h0

/-- Global non-triviality `SEx1.IsNontrivial` (`FEx1 ≠ ±I`). -/
theorem SEx1_isNontrivial : SEx1.IsNontrivial :=
  (AlmostProductLikeStructure.isNontrivial_iff SEx1).mpr
    ⟨⟨0, ((AlmostProductLikeStructure.isPointwiseNontrivial_iff SEx1).mp
        SEx1_isPointwiseNontrivial 0).1⟩,
      ⟨0, ((AlmostProductLikeStructure.isPointwiseNontrivial_iff SEx1).mp
        SEx1_isPointwiseNontrivial 0).2⟩⟩

/-- `(ℝ^4, gEx1, FEx1)` is an almost product-like Riemannian manifold (`main.tex:200`). -/
theorem isAlmostProductLike_ex1 : IsAlmostProductLike gEx1 SEx1.F SEx1.FStar := by
  rw [isAlmostProductLike_def]
  exact ⟨SEx1.contMDiff_F, SEx1.contMDiff_FStar, SEx1.F_sq, SEx1.inner_F_eq⟩

/-- `(ℝ^4, gEx1, FStarEx1)` is also an almost product-like Riemannian manifold (`main.tex:200`). -/
theorem isAlmostProductLike_ex1_dual : IsAlmostProductLike gEx1 SEx1.FStar SEx1.F :=
  (lemma_1_almostProductLike_iff_dual gEx1 SEx1.F SEx1.FStar).mp isAlmostProductLike_ex1

end Example1

/-! ### 3. Example 2: Locally Product-like Statistical Manifold on `ℝ^4` (`exx2`) -/

section Example2

private def connFormEx2Model (x u' v' : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let a := Real.exp (-x 0 + x 2)
  let b := Real.exp (x 0 - x 2)
  let sum02 := u' 0 + u' 2
  let sum02' := v' 0 + v' 2
  let sum13 := u' 1 + u' 3
  let sum13' := v' 1 + v' 3
  let diff13 := u' 1 - u' 3
  let diff13' := v' 1 - v' 3
  let p := u' 0 * v' 1 + u' 1 * v' 0 + u' 2 * v' 3 + u' 3 * v' 2
  let q := u' 0 * v' 3 + u' 3 * v' 0 + u' 1 * v' 2 + u' 2 * v' 1
  let c0 := a * sum02 * sum02' - b * sum13 * sum13'
  let c1 := -a * (sum02 * sum13' + sum13 * sum02') - q + diff13 * diff13'
  let c3 := -a * (sum02 * sum13' + sum13 * sum02') - p - diff13 * diff13'
  c0 • EuclideanSpace.single 0 1 + c1 • EuclideanSpace.single 1 1 +
    c0 • EuclideanSpace.single 2 1 + c3 • EuclideanSpace.single 3 1

/-- Connection difference `1`-form `Γ` defining `covEx2` on `ℝ^4` (`main.tex:229–233`). -/
def connFormEx2 (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ (tangentSpaceCastModel (𝓡 4) x).symm
      (connFormEx2Model x (tangentSpaceCastModel (𝓡 4) x u) (tangentSpaceCastModel (𝓡 4) x v)))
    (fun _ _ _ ↦ by
      rw [← map_add]; refine congrArg _ (by ext i; fin_cases i <;>
        simp [connFormEx2Model, EuclideanSpace.single] <;> ring))
    (fun _ _ _ ↦ by
      rw [← map_smul]; refine congrArg _ (by ext i; fin_cases i <;>
        simp [connFormEx2Model, EuclideanSpace.single] <;> ring))
    (fun _ _ _ ↦ by
      rw [← map_add]; refine congrArg _ (by ext i; fin_cases i <;>
        simp [connFormEx2Model, EuclideanSpace.single] <;> ring))
    (fun _ _ _ ↦ by
      rw [← map_smul]; refine congrArg _ (by ext i; fin_cases i <;>
        simp [connFormEx2Model, EuclideanSpace.single] <;> ring))

/-- Coordinate evaluation of `connFormEx2 x u v` under `tangentSpaceCastModel`. -/
@[simp]
theorem tangentSpaceCastModel_connFormEx2 (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace (𝓡 4) x) :
    let u' := tangentSpaceCastModel (𝓡 4) x u
    let v' := tangentSpaceCastModel (𝓡 4) x v
    let a := Real.exp (-x 0 + x 2)
    let b := Real.exp (x 0 - x 2)
    let sum02 := u' 0 + u' 2
    let sum02' := v' 0 + v' 2
    let sum13 := u' 1 + u' 3
    let sum13' := v' 1 + v' 3
    let diff13 := u' 1 - u' 3
    let diff13' := v' 1 - v' 3
    let p := u' 0 * v' 1 + u' 1 * v' 0 + u' 2 * v' 3 + u' 3 * v' 2
    let q := u' 0 * v' 3 + u' 3 * v' 0 + u' 1 * v' 2 + u' 2 * v' 1
    let c0 := a * sum02 * sum02' - b * sum13 * sum13'
    let c1 := -a * (sum02 * sum13' + sum13 * sum02') - q + diff13 * diff13'
    let c3 := -a * (sum02 * sum13' + sum13 * sum02') - p - diff13 * diff13'
    tangentSpaceCastModel (𝓡 4) x (connFormEx2 x u v) =
      c0 • EuclideanSpace.single 0 1 + c1 • EuclideanSpace.single 1 1 +
        c0 • EuclideanSpace.single 2 1 + c3 • EuclideanSpace.single 3 1 := by
  rw [connFormEx2, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply,
    ContinuousLinearEquiv.apply_symm_apply, connFormEx2Model]

/-- Symmetry `connFormEx2 x u v = connFormEx2 x v u`. -/
theorem connFormEx2_symm (x : EuclideanSpace ℝ (Fin 4)) (u v : TangentSpace (𝓡 4) x) :
    connFormEx2 x u v = connFormEx2 x v u := by
  apply (tangentSpaceCastModel (𝓡 4) x).injective
  ext i; fin_cases i <;>
    simp [tangentSpaceCastModel_connFormEx2, EuclideanSpace.single] <;> ring

/-- Smoothness of `connFormEx2` on pairs of smooth vector fields on `ℝ^4`. -/
theorem contMDiff_connFormEx2
    {X Y : Π x : EuclideanSpace ℝ (Fin 4), TangentSpace (𝓡 4) x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun x ↦ connFormEx2 x (X x) (Y x))) := by
  rw [contMDiff_vectorSpace_iff_contDiff] at hX hY ⊢
  have hXc (i : Fin 4) : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ tangentSpaceCastModel (𝓡 4) x (X x) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hX
  have hYc (i : Fin 4) : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ tangentSpaceCastModel (𝓡 4) x (Y x) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hY
  have ha : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 0 + x 2)) :=
    Real.contDiff_exp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.neg.add
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  have hb : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (x 0 - x 2)) :=
    Real.contDiff_exp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  have hsum02 : ContDiff ℝ ∞ (fun x ↦ tangentSpaceCastModel (𝓡 4) x (X x) 0 +
      tangentSpaceCastModel (𝓡 4) x (X x) 2) := (hXc 0).add (hXc 2)
  have hsum02' : ContDiff ℝ ∞ (fun x ↦ tangentSpaceCastModel (𝓡 4) x (Y x) 0 +
      tangentSpaceCastModel (𝓡 4) x (Y x) 2) := (hYc 0).add (hYc 2)
  have hsum13 : ContDiff ℝ ∞ (fun x ↦ tangentSpaceCastModel (𝓡 4) x (X x) 1 +
      tangentSpaceCastModel (𝓡 4) x (X x) 3) := (hXc 1).add (hXc 3)
  have hsum13' : ContDiff ℝ ∞ (fun x ↦ tangentSpaceCastModel (𝓡 4) x (Y x) 1 +
      tangentSpaceCastModel (𝓡 4) x (Y x) 3) := (hYc 1).add (hYc 3)
  have hdiff13 : ContDiff ℝ ∞ (fun x ↦ tangentSpaceCastModel (𝓡 4) x (X x) 1 -
      tangentSpaceCastModel (𝓡 4) x (X x) 3) := (hXc 1).sub (hXc 3)
  have hdiff13' : ContDiff ℝ ∞ (fun x ↦ tangentSpaceCastModel (𝓡 4) x (Y x) 1 -
      tangentSpaceCastModel (𝓡 4) x (Y x) 3) := (hYc 1).sub (hYc 3)
  have hp : ContDiff ℝ ∞ (fun x ↦
      tangentSpaceCastModel (𝓡 4) x (X x) 0 * tangentSpaceCastModel (𝓡 4) x (Y x) 1 +
        tangentSpaceCastModel (𝓡 4) x (X x) 1 * tangentSpaceCastModel (𝓡 4) x (Y x) 0 +
        tangentSpaceCastModel (𝓡 4) x (X x) 2 * tangentSpaceCastModel (𝓡 4) x (Y x) 3 +
        tangentSpaceCastModel (𝓡 4) x (X x) 3 * tangentSpaceCastModel (𝓡 4) x (Y x) 2) :=
    (((hXc 0).mul (hYc 1)).add ((hXc 1).mul (hYc 0))).add ((hXc 2).mul (hYc 3)) |>.add
      ((hXc 3).mul (hYc 2))
  have hq : ContDiff ℝ ∞ (fun x ↦
      tangentSpaceCastModel (𝓡 4) x (X x) 0 * tangentSpaceCastModel (𝓡 4) x (Y x) 3 +
        tangentSpaceCastModel (𝓡 4) x (X x) 3 * tangentSpaceCastModel (𝓡 4) x (Y x) 0 +
        tangentSpaceCastModel (𝓡 4) x (X x) 1 * tangentSpaceCastModel (𝓡 4) x (Y x) 2 +
        tangentSpaceCastModel (𝓡 4) x (X x) 2 * tangentSpaceCastModel (𝓡 4) x (Y x) 1) :=
    (((hXc 0).mul (hYc 3)).add ((hXc 3).mul (hYc 0))).add ((hXc 1).mul (hYc 2)) |>.add
      ((hXc 2).mul (hYc 1))
  have hc0 : ContDiff ℝ ∞ (fun x ↦
      Real.exp (-x 0 + x 2) * (tangentSpaceCastModel (𝓡 4) x (X x) 0 +
          tangentSpaceCastModel (𝓡 4) x (X x) 2) *
          (tangentSpaceCastModel (𝓡 4) x (Y x) 0 + tangentSpaceCastModel (𝓡 4) x (Y x) 2) -
        Real.exp (x 0 - x 2) * (tangentSpaceCastModel (𝓡 4) x (X x) 1 +
          tangentSpaceCastModel (𝓡 4) x (X x) 3) *
          (tangentSpaceCastModel (𝓡 4) x (Y x) 1 + tangentSpaceCastModel (𝓡 4) x (Y x) 3)) :=
    ((ha.mul hsum02).mul hsum02').sub ((hb.mul hsum13).mul hsum13')
  have hcross := ha.neg.mul ((hsum02.mul hsum13').add (hsum13.mul hsum02'))
  have hc1 := (hcross.sub hq).add (hdiff13.mul hdiff13')
  have hc3 := (hcross.sub hp).sub (hdiff13.mul hdiff13')
  have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ connFormEx2 x (X x) (Y x)) =
      fun x ↦ (Real.exp (-x 0 + x 2) * (tangentSpaceCastModel (𝓡 4) x (X x) 0 +
            tangentSpaceCastModel (𝓡 4) x (X x) 2) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 0 + tangentSpaceCastModel (𝓡 4) x (Y x) 2) -
          Real.exp (x 0 - x 2) * (tangentSpaceCastModel (𝓡 4) x (X x) 1 +
            tangentSpaceCastModel (𝓡 4) x (X x) 3) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 1 + tangentSpaceCastModel (𝓡 4) x (Y x) 3)) •
          EuclideanSpace.single 0 1 +
        (-Real.exp (-x 0 + x 2) * ((tangentSpaceCastModel (𝓡 4) x (X x) 0 +
            tangentSpaceCastModel (𝓡 4) x (X x) 2) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 1 + tangentSpaceCastModel (𝓡 4) x (Y x) 3) +
            (tangentSpaceCastModel (𝓡 4) x (X x) 1 + tangentSpaceCastModel (𝓡 4) x (X x) 3) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 0 + tangentSpaceCastModel (𝓡 4) x (Y x) 2)) -
          (tangentSpaceCastModel (𝓡 4) x (X x) 0 * tangentSpaceCastModel (𝓡 4) x (Y x) 3 +
            tangentSpaceCastModel (𝓡 4) x (X x) 3 * tangentSpaceCastModel (𝓡 4) x (Y x) 0 +
            tangentSpaceCastModel (𝓡 4) x (X x) 1 * tangentSpaceCastModel (𝓡 4) x (Y x) 2 +
            tangentSpaceCastModel (𝓡 4) x (X x) 2 * tangentSpaceCastModel (𝓡 4) x (Y x) 1) +
          (tangentSpaceCastModel (𝓡 4) x (X x) 1 - tangentSpaceCastModel (𝓡 4) x (X x) 3) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 1 - tangentSpaceCastModel (𝓡 4) x (Y x) 3)) •
          EuclideanSpace.single 1 1 +
        (Real.exp (-x 0 + x 2) * (tangentSpaceCastModel (𝓡 4) x (X x) 0 +
            tangentSpaceCastModel (𝓡 4) x (X x) 2) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 0 + tangentSpaceCastModel (𝓡 4) x (Y x) 2) -
          Real.exp (x 0 - x 2) * (tangentSpaceCastModel (𝓡 4) x (X x) 1 +
            tangentSpaceCastModel (𝓡 4) x (X x) 3) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 1 + tangentSpaceCastModel (𝓡 4) x (Y x) 3)) •
          EuclideanSpace.single 2 1 +
        (-Real.exp (-x 0 + x 2) * ((tangentSpaceCastModel (𝓡 4) x (X x) 0 +
            tangentSpaceCastModel (𝓡 4) x (X x) 2) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 1 + tangentSpaceCastModel (𝓡 4) x (Y x) 3) +
            (tangentSpaceCastModel (𝓡 4) x (X x) 1 + tangentSpaceCastModel (𝓡 4) x (X x) 3) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 0 + tangentSpaceCastModel (𝓡 4) x (Y x) 2)) -
          (tangentSpaceCastModel (𝓡 4) x (X x) 0 * tangentSpaceCastModel (𝓡 4) x (Y x) 1 +
            tangentSpaceCastModel (𝓡 4) x (X x) 1 * tangentSpaceCastModel (𝓡 4) x (Y x) 0 +
            tangentSpaceCastModel (𝓡 4) x (X x) 2 * tangentSpaceCastModel (𝓡 4) x (Y x) 3 +
            tangentSpaceCastModel (𝓡 4) x (X x) 3 * tangentSpaceCastModel (𝓡 4) x (Y x) 2) -
          (tangentSpaceCastModel (𝓡 4) x (X x) 1 - tangentSpaceCastModel (𝓡 4) x (X x) 3) *
            (tangentSpaceCastModel (𝓡 4) x (Y x) 1 - tangentSpaceCastModel (𝓡 4) x (Y x) 3)) •
          EuclideanSpace.single 3 1 := by
    funext x
    exact (tangentSpaceCastModel_connFormEx2 x (X x) (Y x))
  rw [heq]
  exact (((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).add
    (hc0.smul contDiff_const)).add (hc3.smul contDiff_const)

/-- The affine statistical connection `∇~` on `ℝ^4` from `exx2` (`main.tex:227–234`). -/
def covEx2 :
    CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) x) :=
  (CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))).addOneForm
    connFormEx2

/-- Definitional unfolding of `covEx2`. -/
theorem covEx2_def :
    covEx2 =
      (CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))).addOneForm
        connFormEx2 := by
  rw [covEx2]

/-- Pointwise evaluation of `covEx2` on a vector field `Z` at `x` along `v`. -/
@[simp]
theorem covEx2_apply (Z : Π x : EuclideanSpace ℝ (Fin 4), TangentSpace (𝓡 4) x)
    (x : EuclideanSpace ℝ (Fin 4)) (v : TangentSpace (𝓡 4) x) :
    covEx2 Z x v =
      CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4)) Z x v +
        connFormEx2 x (Z x) v := by
  rw [covEx2_def, CovariantDerivative.addOneForm_apply, add_apply]

/-- `covEx2` is a `C^∞` covariant derivative on `EuclideanSpace ℝ (Fin 4)`. -/
instance instContMDiffCovariantDerivativeCovEx2 :
    CovariantDerivative.ContMDiffCovariantDerivative covEx2 ∞ where
  contMDiff.contMDiff {Z} hZ := by
    let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
      ContinuousLinearMap.toNormedSpace
    rw [contMDiffOn_univ] at hZ ⊢
    have hZ' : CMDiff ∞ (T% Z) := by simpa using hZ
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 4) (F := EuclideanSpace ℝ (Fin 4))
      (V := TangentSpace (𝓡 4)) (G := EuclideanSpace ℝ (Fin 4)) (W := TangentSpace (𝓡 4))
      (fun y ↦ covEx2 Z y)).2 fun X hX ↦ ?_
    have hlc : CMDiff ∞ (T% (fun y ↦
        CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4)) Z y (X y))) :=
      (CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))).contMDiff_apply
        hX (by simpa using hZ')
    exact (hlc.add_section (contMDiff_connFormEx2 hZ' hX)).congr fun y ↦ by
      simp [covEx2_apply]

/-- Christoffel evaluations for `(∂_0, ∂_0), (∂_0, ∂_2), (∂_2, ∂_0), (∂_2, ∂_2)` (`main.tex:229`).
-/
theorem covEx2_coordField4_00_02_20_22 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2 (coordField4 0) x (coordField4 0 x) =
        Real.exp (-x 0 + x 2) • (coordField4 0 x + coordField4 2 x) ∧
      covEx2 (coordField4 2) x (coordField4 0 x) =
        Real.exp (-x 0 + x 2) • (coordField4 0 x + coordField4 2 x) ∧
      covEx2 (coordField4 0) x (coordField4 2 x) =
        Real.exp (-x 0 + x 2) • (coordField4 0 x + coordField4 2 x) ∧
      covEx2 (coordField4 2) x (coordField4 2 x) =
        Real.exp (-x 0 + x 2) • (coordField4 0 x + coordField4 2 x) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply (tangentSpaceCastModel (𝓡 4) x).injective
      ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Christoffel evaluations for `(∂_0, ∂_1), (∂_1, ∂_0), (∂_2, ∂_3), (∂_3, ∂_2)` (`main.tex:230`).
-/
theorem covEx2_coordField4_01_10_23_32 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2 (coordField4 1) x (coordField4 0 x) =
        -Real.exp (-x 0 + x 2) • coordField4 1 x -
          (1 + Real.exp (-x 0 + x 2)) • coordField4 3 x ∧
      covEx2 (coordField4 0) x (coordField4 1 x) =
        -Real.exp (-x 0 + x 2) • coordField4 1 x -
          (1 + Real.exp (-x 0 + x 2)) • coordField4 3 x ∧
      covEx2 (coordField4 3) x (coordField4 2 x) =
        -Real.exp (-x 0 + x 2) • coordField4 1 x -
          (1 + Real.exp (-x 0 + x 2)) • coordField4 3 x ∧
      covEx2 (coordField4 2) x (coordField4 3 x) =
        -Real.exp (-x 0 + x 2) • coordField4 1 x -
          (1 + Real.exp (-x 0 + x 2)) • coordField4 3 x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply (tangentSpaceCastModel (𝓡 4) x).injective
      ext i; fin_cases i <;> simp [EuclideanSpace.single]; ring

/-- Christoffel evaluations for `(∂_0, ∂_3), (∂_3, ∂_0), (∂_1, ∂_2), (∂_2, ∂_1)` (`main.tex:231`).
-/
theorem covEx2_coordField4_03_30_12_21 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2 (coordField4 3) x (coordField4 0 x) =
        -(1 + Real.exp (-x 0 + x 2)) • coordField4 1 x -
          Real.exp (-x 0 + x 2) • coordField4 3 x ∧
      covEx2 (coordField4 0) x (coordField4 3 x) =
        -(1 + Real.exp (-x 0 + x 2)) • coordField4 1 x -
          Real.exp (-x 0 + x 2) • coordField4 3 x ∧
      covEx2 (coordField4 2) x (coordField4 1 x) =
        -(1 + Real.exp (-x 0 + x 2)) • coordField4 1 x -
          Real.exp (-x 0 + x 2) • coordField4 3 x ∧
      covEx2 (coordField4 1) x (coordField4 2 x) =
        -(1 + Real.exp (-x 0 + x 2)) • coordField4 1 x -
          Real.exp (-x 0 + x 2) • coordField4 3 x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply (tangentSpaceCastModel (𝓡 4) x).injective
      ext i; fin_cases i <;> simp [EuclideanSpace.single]; ring

/-- Christoffel evaluations for `(∂_1, ∂_1), (∂_3, ∂_3)` (`main.tex:232`). -/
theorem covEx2_coordField4_11_33 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2 (coordField4 1) x (coordField4 1 x) =
        -Real.exp (x 0 - x 2) • coordField4 0 x + coordField4 1 x -
          Real.exp (x 0 - x 2) • coordField4 2 x - coordField4 3 x ∧
      covEx2 (coordField4 3) x (coordField4 3 x) =
        -Real.exp (x 0 - x 2) • coordField4 0 x + coordField4 1 x -
          Real.exp (x 0 - x 2) • coordField4 2 x - coordField4 3 x := by
  refine ⟨?_, ?_⟩ <;>
    · apply (tangentSpaceCastModel (𝓡 4) x).injective
      ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Christoffel evaluations for `(∂_1, ∂_3), (∂_3, ∂_1)` (`main.tex:233`). -/
theorem covEx2_coordField4_13_31 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2 (coordField4 3) x (coordField4 1 x) =
        -Real.exp (x 0 - x 2) • coordField4 0 x - coordField4 1 x -
          Real.exp (x 0 - x 2) • coordField4 2 x + coordField4 3 x ∧
      covEx2 (coordField4 1) x (coordField4 3 x) =
        -Real.exp (x 0 - x 2) • coordField4 0 x - coordField4 1 x -
          Real.exp (x 0 - x 2) • coordField4 2 x + coordField4 3 x := by
  refine ⟨?_, ?_⟩ <;>
    · apply (tangentSpaceCastModel (𝓡 4) x).injective
      ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- The connection `covEx2` is torsion-free. -/
theorem isTorsionFree_covEx2 : covEx2.IsTorsionFree := by
  rw [covEx2_def]
  have ht : (CovariantDerivative.leviCivitaConnection (𝓡 4)
      (EuclideanSpace ℝ (Fin 4))).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 4)).torsion
  exact CovariantDerivative.isTorsionFree_addOneForm ht connFormEx2_symm

private theorem mvfderiv_gEx1_inner_const (x : EuclideanSpace ℝ (Fin 4))
    (v w u : TangentSpace (𝓡 4) x) :
    let constField (a : TangentSpace (𝓡 4) x) (y : EuclideanSpace ℝ (Fin 4)) :
        TangentSpace (𝓡 4) y :=
      (tangentSpaceCastModel (𝓡 4) y).symm (tangentSpaceCastModel (𝓡 4) x a)
    mvfderiv (𝓡 4) (fun y ↦ gEx1.inner y (constField v y) (constField w y)) x u =
      (-tangentSpaceCastModel (𝓡 4) x u 0 + tangentSpaceCastModel (𝓡 4) x u 2) *
          Real.exp (-x 0 + x 2) *
          (tangentSpaceCastModel (𝓡 4) x v 0 * tangentSpaceCastModel (𝓡 4) x w 0 +
            tangentSpaceCastModel (𝓡 4) x v 2 * tangentSpaceCastModel (𝓡 4) x w 2) +
        (tangentSpaceCastModel (𝓡 4) x u 0 - tangentSpaceCastModel (𝓡 4) x u 2) *
          Real.exp (x 0 - x 2) *
          (tangentSpaceCastModel (𝓡 4) x v 1 * tangentSpaceCastModel (𝓡 4) x w 1 +
            tangentSpaceCastModel (𝓡 4) x v 3 * tangentSpaceCastModel (𝓡 4) x w 3) := by
  intro constField
  let u' := tangentSpaceCastModel (𝓡 4) x u
  let v' := tangentSpaceCastModel (𝓡 4) x v
  let w' := tangentSpaceCastModel (𝓡 4) x w
  let c0 := v' 0 * w' 0
  let c1 := v' 0 * w' 0 + v' 2 * w' 2
  let c2 := v' 1 * w' 1 + v' 3 * w' 3
  have hfun : (fun y ↦ gEx1.inner y (constField v y) (constField w y)) =
      (fun _ : EuclideanSpace ℝ (Fin 4) ↦ c0) +
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-y 0 + y 2) * c1) +
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (y 0 - y 2) * c2) := by
    funext y
    simp only [Pi.add_apply, gEx1_inner, constField, ContinuousLinearEquiv.apply_symm_apply]
    change _ = v' 0 * w' 0 + Real.exp (-y 0 + y 2) * (v' 0 * w' 0 + v' 2 * w' 2) +
      Real.exp (y 0 - y 2) * (v' 1 * w' 1 + v' 3 * w' 3)
    ring
  rw [hfun, mvfderiv_eq_fderiv]
  let L₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) + EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let L₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) - EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-y 0 + y 2) * c1)
      ((c1 * Real.exp (-x 0 + x 2)) • L₁) x := by
    have hL₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ -y 0 + y 2) L₁ x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.neg.add
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
    have hmul := (HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (-x 0 + x 2)) hL₁).mul_const
      c1
    rwa [smul_smul] at hmul
  have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (y 0 - y 2) * c2)
      ((c2 * Real.exp (x 0 - x 2)) • L₂) x := by
    have hL₂ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 - y 2) L₂ x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
    have hmul := (HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (x 0 - x 2)) hL₂).mul_const
      c2
    rwa [smul_smul] at hmul
  have htot := ((hasFDerivAt_const c0 x).add hd1).add hd2
  rw [htot.fderiv]
  change (0 + (c1 * Real.exp (-x 0 + x 2)) • L₁ + (c2 * Real.exp (x 0 - x 2)) • L₂) u' = _
  simp only [L₁, L₂, zero_add, add_apply, sub_apply, neg_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  change (c1 * Real.exp (-x 0 + x 2)) * (-u' 0 + u' 2) +
      (c2 * Real.exp (x 0 - x 2)) * (u' 0 - u' 2) =
    (-u' 0 + u' 2) * Real.exp (-x 0 + x 2) * c1 + (u' 0 - u' 2) * Real.exp (x 0 - x 2) * c2
  ring

private theorem cubicForm_covEx2_eq (x : EuclideanSpace ℝ (Fin 4))
    (u v w : TangentSpace (𝓡 4) x) :
    gEx1.toNondegenerateMetric.cubicForm covEx2 x u v w =
      (-tangentSpaceCastModel (𝓡 4) x u 0 + tangentSpaceCastModel (𝓡 4) x u 2) *
          Real.exp (-x 0 + x 2) *
          (tangentSpaceCastModel (𝓡 4) x v 0 * tangentSpaceCastModel (𝓡 4) x w 0 +
            tangentSpaceCastModel (𝓡 4) x v 2 * tangentSpaceCastModel (𝓡 4) x w 2) +
        (tangentSpaceCastModel (𝓡 4) x u 0 - tangentSpaceCastModel (𝓡 4) x u 2) *
          Real.exp (x 0 - x 2) *
          (tangentSpaceCastModel (𝓡 4) x v 1 * tangentSpaceCastModel (𝓡 4) x w 1 +
            tangentSpaceCastModel (𝓡 4) x v 3 * tangentSpaceCastModel (𝓡 4) x w 3) -
        gEx1.inner x (connFormEx2 x v u) w - gEx1.inner x v (connFormEx2 x w u) := by
  let constField (a : TangentSpace (𝓡 4) x) (y : EuclideanSpace ℝ (Fin 4)) :
      TangentSpace (𝓡 4) y :=
    (tangentSpaceCastModel (𝓡 4) y).symm (tangentSpaceCastModel (𝓡 4) x a)
  have hdiff (a : TangentSpace (𝓡 4) x) : MDiffAt (T% (constField a)) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const _)
  have hval (a : TangentSpace (𝓡 4) x) : constField a x = a := by
    simp [constField]
  have hpar (a : TangentSpace (𝓡 4) x) :
      covEx2 (constField a) x u = connFormEx2 x a u := by
    have hlc : CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))
        (constField a) x = 0 :=
      leviCivitaConnection_const_model_space (tangentSpaceCastModel (𝓡 4) x a) x
    rw [covEx2_apply, hlc, zero_apply, zero_add, hval]
  rw [ContMDiffNondegenerateMetric.cubicForm_apply]
  conv_lhs => rw [← hval v, ← hval w]
  rw [covEx2.derivBilinearTensor_apply
      (fun _ _ ↦ gEx1.toNondegenerateMetric.mdifferentiableAt_apply)
      (hdiff v) (hdiff w) u]
  simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hpar, hval]
  rw [mvfderiv_gEx1_inner_const x v w u]

/-- `covEx2` is a statistical connection on `(ℝ^4, gEx1)` (`main.tex:245`). -/
theorem isStatisticalConnection_covEx2 :
    gEx1.toNondegenerateMetric.IsStatisticalConnection covEx2 := by
  refine (gEx1.toNondegenerateMetric.isStatisticalConnection_iff covEx2).mpr
    ⟨isTorsionFree_covEx2, (gEx1.toNondegenerateMetric.isCodazziPair_def covEx2).mpr
      fun x u v w ↦ ?_⟩
  have hinv : Real.exp (x 0 - x 2) = (Real.exp (-x 0 + x 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hexp : Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  rw [cubicForm_covEx2_eq, cubicForm_covEx2_eq]
  simp only [gEx1_inner, tangentSpaceCastModel_connFormEx2, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, single4_val, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add]
  rw [hinv]
  field_simp
  ring

/-- Conjugate connection `∇~*` of `covEx2` with respect to `gEx1` (`main.tex:235–243`). -/
def covEx2Dual :
    CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) x) :=
  gEx1.toNondegenerateMetric.conjugateConnection covEx2

/-- Definitional unfolding of `covEx2Dual`. -/
theorem covEx2Dual_def :
    covEx2Dual = gEx1.toNondegenerateMetric.conjugateConnection covEx2 := by
  rw [covEx2Dual]

private theorem gEx1_inner_covEx2Dual_const (x : EuclideanSpace ℝ (Fin 4))
    (u v w : TangentSpace (𝓡 4) x) :
    let constField (a : TangentSpace (𝓡 4) x) (y : EuclideanSpace ℝ (Fin 4)) :
        TangentSpace (𝓡 4) y :=
      (tangentSpaceCastModel (𝓡 4) y).symm (tangentSpaceCastModel (𝓡 4) x a)
    gEx1.inner x w (covEx2Dual (constField v) x u) =
      (-tangentSpaceCastModel (𝓡 4) x u 0 + tangentSpaceCastModel (𝓡 4) x u 2) *
          Real.exp (-x 0 + x 2) *
          (tangentSpaceCastModel (𝓡 4) x w 0 * tangentSpaceCastModel (𝓡 4) x v 0 +
            tangentSpaceCastModel (𝓡 4) x w 2 * tangentSpaceCastModel (𝓡 4) x v 2) +
        (tangentSpaceCastModel (𝓡 4) x u 0 - tangentSpaceCastModel (𝓡 4) x u 2) *
          Real.exp (x 0 - x 2) *
          (tangentSpaceCastModel (𝓡 4) x w 1 * tangentSpaceCastModel (𝓡 4) x v 1 +
            tangentSpaceCastModel (𝓡 4) x w 3 * tangentSpaceCastModel (𝓡 4) x v 3) -
        gEx1.inner x (connFormEx2 x w u) v := by
  intro constField
  have hdiff (a : TangentSpace (𝓡 4) x) : MDiffAt (T% (constField a)) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const _)
  have hval (a : TangentSpace (𝓡 4) x) : constField a x = a := by simp [constField]
  have hconj := (gEx1.toNondegenerateMetric.areConjugateConnections_iff covEx2
    (gEx1.toNondegenerateMetric.conjugateConnection covEx2)).mp
    (gEx1.toNondegenerateMetric.areConjugateConnections_conjugateConnection covEx2)
    (hdiff w) (hdiff v) u
  have hpar : covEx2 (constField w) x u = connFormEx2 x w u := by
    have hlc : CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))
        (constField w) x = 0 :=
      leviCivitaConnection_const_model_space (tangentSpaceCastModel (𝓡 4) x w) x
    rw [covEx2_apply, hlc, zero_apply, zero_add, hval]
  simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hval, hpar] at hconj
  rw [← covEx2Dual_def] at hconj
  have hd := mvfderiv_gEx1_inner_const x w v u
  change mvfderiv (𝓡 4) (fun y ↦ gEx1.inner y (constField w y) (constField v y)) x u = _ at hd
  linarith

private theorem covEx2Dual_coordField4_eq {i j : Fin 4} {x : EuclideanSpace ℝ (Fin 4)}
    {rhs : TangentSpace (𝓡 4) x}
    (h : ∀ w : TangentSpace (𝓡 4) x,
      (-tangentSpaceCastModel (𝓡 4) x (coordField4 i x) 0 +
            tangentSpaceCastModel (𝓡 4) x (coordField4 i x) 2) *
          Real.exp (-x 0 + x 2) *
          (tangentSpaceCastModel (𝓡 4) x w 0 *
              tangentSpaceCastModel (𝓡 4) x (coordField4 j x) 0 +
            tangentSpaceCastModel (𝓡 4) x w 2 *
              tangentSpaceCastModel (𝓡 4) x (coordField4 j x) 2) +
        (tangentSpaceCastModel (𝓡 4) x (coordField4 i x) 0 -
            tangentSpaceCastModel (𝓡 4) x (coordField4 i x) 2) *
          Real.exp (x 0 - x 2) *
          (tangentSpaceCastModel (𝓡 4) x w 1 *
              tangentSpaceCastModel (𝓡 4) x (coordField4 j x) 1 +
            tangentSpaceCastModel (𝓡 4) x w 3 *
              tangentSpaceCastModel (𝓡 4) x (coordField4 j x) 3) -
        gEx1.inner x (connFormEx2 x w (coordField4 i x)) (coordField4 j x) =
      gEx1.inner x w rhs) :
    covEx2Dual (coordField4 j) x (coordField4 i x) = rhs := by
  rw [← sub_eq_zero]
  refine (gEx1.toNondegenerateMetric.nondegenerate x).2 _ fun w ↦ ?_
  change (gEx1.toNondegenerateMetric x) w (covEx2Dual (coordField4 j) x (coordField4 i x) - rhs) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub]
  have hcf : coordField4 j = fun y ↦ (tangentSpaceCastModel (𝓡 4) y).symm
      (tangentSpaceCastModel (𝓡 4) x (coordField4 j x)) := by
    funext y; simp [coordField4_def]
  have hin := gEx1_inner_covEx2Dual_const x (coordField4 i x) (coordField4 j x) w
  dsimp only at hin
  rw [← hcf] at hin
  linarith [h w]

/-- Dual Christoffel evaluation for `(∂_0, ∂_0)` (`main.tex:237`). -/
theorem covEx2Dual_coordField4_00 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2Dual (coordField4 0) x (coordField4 0 x) =
      (-(Real.exp (-x 0 + x 2) * (2 + Real.exp (-x 0 + x 2)) /
        (1 + Real.exp (-x 0 + x 2)))) • coordField4 0 x -
        (1 + Real.exp (-x 0 + x 2)) • coordField4 2 x := by
  refine covEx2Dual_coordField4_eq fun w ↦ ?_
  have hpos : 1 + Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  simp only [gEx1_inner, map_sub, map_smul, smul_eq_mul, tangentSpaceCastModel_connFormEx2,
    tangentSpaceCastModel_coordField4, PiLp.add_apply, PiLp.smul_apply, single4_val,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  field_simp
  ring

/-- Dual Christoffel evaluations for `(∂_0, ∂_1), (∂_1, ∂_0), (∂_0, ∂_3), (∂_3, ∂_0)`
(`main.tex:238`). -/
theorem covEx2Dual_coordField4_01_10_03_30 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2Dual (coordField4 1) x (coordField4 0 x) =
        (1 + Real.exp (-x 0 + x 2)) • (coordField4 1 x + coordField4 3 x) ∧
      covEx2Dual (coordField4 0) x (coordField4 1 x) =
        (1 + Real.exp (-x 0 + x 2)) • (coordField4 1 x + coordField4 3 x) ∧
      covEx2Dual (coordField4 3) x (coordField4 0 x) =
        (1 + Real.exp (-x 0 + x 2)) • (coordField4 1 x + coordField4 3 x) ∧
      covEx2Dual (coordField4 0) x (coordField4 3 x) =
        (1 + Real.exp (-x 0 + x 2)) • (coordField4 1 x + coordField4 3 x) := by
  have hinv : Real.exp (x 0 - x 2) = (Real.exp (-x 0 + x 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hexp : Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · refine covEx2Dual_coordField4_eq fun w ↦ ?_
      simp only [gEx1_inner, map_add, map_smul, smul_eq_mul, tangentSpaceCastModel_connFormEx2,
        tangentSpaceCastModel_coordField4, PiLp.add_apply, PiLp.smul_apply, single4_val,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      rw [hinv]
      field_simp
      ring

/-- Dual Christoffel evaluations for `(∂_0, ∂_2), (∂_2, ∂_0)` (`main.tex:239`). -/
theorem covEx2Dual_coordField4_02_20 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2Dual (coordField4 2) x (coordField4 0 x) =
        (-(Real.exp (-2 * (x 0 - x 2)) / (1 + Real.exp (-x 0 + x 2)))) • coordField4 0 x -
          (1 + Real.exp (-x 0 + x 2)) • coordField4 2 x ∧
      covEx2Dual (coordField4 0) x (coordField4 2 x) =
        (-(Real.exp (-2 * (x 0 - x 2)) / (1 + Real.exp (-x 0 + x 2)))) • coordField4 0 x -
          (1 + Real.exp (-x 0 + x 2)) • coordField4 2 x := by
  have hpos : 1 + Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  have hsq : Real.exp (-2 * (x 0 - x 2)) = Real.exp (-x 0 + x 2) * Real.exp (-x 0 + x 2) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩ <;>
    · refine covEx2Dual_coordField4_eq fun w ↦ ?_
      simp only [gEx1_inner, map_sub, map_smul, smul_eq_mul, tangentSpaceCastModel_connFormEx2,
        tangentSpaceCastModel_coordField4, PiLp.add_apply, PiLp.smul_apply, single4_val,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      rw [hsq]
      field_simp
      ring

/-- Dual Christoffel evaluations for `(∂_1, ∂_1), (∂_3, ∂_3)` (`main.tex:240`). -/
theorem covEx2Dual_coordField4_11_33 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2Dual (coordField4 1) x (coordField4 1 x) =
        (1 / (1 + Real.exp (-x 0 + x 2))) • coordField4 0 x - coordField4 1 x +
          ((1 + Real.exp (-x 0 + x 2)) / Real.exp (-2 * (x 0 - x 2))) • coordField4 2 x +
          coordField4 3 x ∧
      covEx2Dual (coordField4 3) x (coordField4 3 x) =
        (1 / (1 + Real.exp (-x 0 + x 2))) • coordField4 0 x - coordField4 1 x +
          ((1 + Real.exp (-x 0 + x 2)) / Real.exp (-2 * (x 0 - x 2))) • coordField4 2 x +
          coordField4 3 x := by
  have hinv : Real.exp (x 0 - x 2) = (Real.exp (-x 0 + x 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hexp : Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  have hpos1 : 1 + Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  have hsq : Real.exp (-2 * (x 0 - x 2)) = Real.exp (-x 0 + x 2) * Real.exp (-x 0 + x 2) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩ <;>
    · refine covEx2Dual_coordField4_eq fun w ↦ ?_
      simp only [gEx1_inner, map_add, map_sub, map_smul, smul_eq_mul,
        tangentSpaceCastModel_connFormEx2, tangentSpaceCastModel_coordField4, PiLp.add_apply,
        PiLp.smul_apply, single4_val, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
        zero_add]
      rw [hsq, hinv]
      field_simp
      ring

/-- Dual Christoffel evaluations for `(∂_1, ∂_2), (∂_2, ∂_1), (∂_2, ∂_3), (∂_3, ∂_2)`
(`main.tex:241`). -/
theorem covEx2Dual_coordField4_12_21_23_32 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2Dual (coordField4 2) x (coordField4 1 x) =
        Real.exp (-x 0 + x 2) • (coordField4 1 x + coordField4 3 x) ∧
      covEx2Dual (coordField4 1) x (coordField4 2 x) =
        Real.exp (-x 0 + x 2) • (coordField4 1 x + coordField4 3 x) ∧
      covEx2Dual (coordField4 3) x (coordField4 2 x) =
        Real.exp (-x 0 + x 2) • (coordField4 1 x + coordField4 3 x) ∧
      covEx2Dual (coordField4 2) x (coordField4 3 x) =
        Real.exp (-x 0 + x 2) • (coordField4 1 x + coordField4 3 x) := by
  have hinv : Real.exp (x 0 - x 2) = (Real.exp (-x 0 + x 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hexp : Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · refine covEx2Dual_coordField4_eq fun w ↦ ?_
      simp only [gEx1_inner, map_add, map_smul, smul_eq_mul, tangentSpaceCastModel_connFormEx2,
        tangentSpaceCastModel_coordField4, PiLp.add_apply, PiLp.smul_apply, single4_val,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      rw [hinv]
      field_simp
      ring

/-- Dual Christoffel evaluations for `(∂_1, ∂_3), (∂_3, ∂_1)` (`main.tex:242`). -/
theorem covEx2Dual_coordField4_13_31 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2Dual (coordField4 3) x (coordField4 1 x) =
        Real.exp (x 0 - x 2) • coordField4 0 x + coordField4 1 x +
          Real.exp (x 0 - x 2) • coordField4 2 x - coordField4 3 x ∧
      covEx2Dual (coordField4 1) x (coordField4 3 x) =
        Real.exp (x 0 - x 2) • coordField4 0 x + coordField4 1 x +
          Real.exp (x 0 - x 2) • coordField4 2 x - coordField4 3 x := by
  have hinv : Real.exp (x 0 - x 2) = (Real.exp (-x 0 + x 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hexp : Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩ <;>
    · refine covEx2Dual_coordField4_eq fun w ↦ ?_
      simp only [gEx1_inner, map_add, map_sub, map_smul, smul_eq_mul,
        tangentSpaceCastModel_connFormEx2, tangentSpaceCastModel_coordField4, PiLp.add_apply,
        PiLp.smul_apply, single4_val, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
        zero_add]
      rw [hinv]
      field_simp
      ring

/-- Dual Christoffel evaluation for `(∂_2, ∂_2)` (`main.tex:243`). -/
theorem covEx2Dual_coordField4_22 (x : EuclideanSpace ℝ (Fin 4)) :
    covEx2Dual (coordField4 2) x (coordField4 2 x) =
      (-(Real.exp (-2 * (x 0 - x 2)) / (1 + Real.exp (-x 0 + x 2)))) • coordField4 0 x +
        (1 - Real.exp (-x 0 + x 2)) • coordField4 2 x := by
  refine covEx2Dual_coordField4_eq fun w ↦ ?_
  have hpos : 1 + Real.exp (-x 0 + x 2) ≠ 0 := by positivity
  have hsq : Real.exp (-2 * (x 0 - x 2)) = Real.exp (-x 0 + x 2) * Real.exp (-x 0 + x 2) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [gEx1_inner, map_add, map_smul, smul_eq_mul, tangentSpaceCastModel_connFormEx2,
    tangentSpaceCastModel_coordField4, PiLp.add_apply, PiLp.smul_apply, single4_val,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  rw [hsq]
  field_simp
  ring

private theorem covEx2_FEx1_comm (Y : Π x : EuclideanSpace ℝ (Fin 4), TangentSpace (𝓡 4) x)
    (x : EuclideanSpace ℝ (Fin 4)) (v : TangentSpace (𝓡 4) x) (hY : MDiffAt (T% Y) x) :
    covEx2 (fun y ↦ SEx1.F y (Y y)) x v = SEx1.F x (covEx2 Y x v) := by
  let F₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.single 0 1)) +
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.single 1 1)) +
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.single 2 1)) +
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.single 3 1))
  have hFY : (fun y ↦ SEx1.F y (Y y)) = fun y ↦ F₀ (Y y) := by
    funext y
    apply (tangentSpaceCastModel (𝓡 4) y).injective
    simp only [SEx1_F, tangentSpaceCastModel_FEx1, F₀]
    rfl
  have hYd : DifferentiableAt ℝ Y x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
  have hFYd : DifferentiableAt ℝ (fun y ↦ SEx1.F y (Y y)) x := by
    rw [hFY]
    exact F₀.differentiableAt.comp x hYd
  have hlc : CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))
        (fun y ↦ SEx1.F y (Y y)) x v =
      SEx1.F x (CovariantDerivative.leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))
        Y x v) := by
    apply (tangentSpaceCastModel (𝓡 4) x).injective
    have h1 := leviCivitaConnection_eq_fderiv_model_space hFYd
      (tangentSpaceCastModel (𝓡 4) x v)
    have h2 := leviCivitaConnection_eq_fderiv_model_space hYd
      (tangentSpaceCastModel (𝓡 4) x v)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h1 h2
    have hfd : fderiv ℝ (fun y ↦ SEx1.F y (Y y)) x = F₀.comp (fderiv ℝ Y x) := by
      rw [hFY]
      exact (F₀.hasFDerivAt.comp x hYd.hasFDerivAt).fderiv
    rw [h1, hfd, ContinuousLinearMap.comp_apply, ← h2]
    simp only [SEx1_F, tangentSpaceCastModel_FEx1, F₀, add_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
  have hconn : connFormEx2 x (SEx1.F x (Y x)) v = SEx1.F x (connFormEx2 x (Y x) v) := by
    apply (tangentSpaceCastModel (𝓡 4) x).injective
    ext i; fin_cases i <;>
      simp [EuclideanSpace.single] <;> ring
  rw [covEx2_apply, covEx2_apply, map_add, hlc, hconn]

/-- `(ℝ^4, gEx1, FEx1, covEx2)` is a locally product-like statistical manifold
(`main.tex:245`). -/
theorem isLocallyProductLike_exx2 : IsLocallyProductLike SEx1 covEx2 :=
  (isLocallyProductLike_iff SEx1 covEx2).mpr
    ⟨isStatisticalConnection_covEx2, fun Y x v hY ↦ covEx2_FEx1_comm Y x v hY⟩

/-- `(ℝ^4, gEx1, FStarEx1, covEx2Dual)` is also a locally product-like statistical manifold
(`main.tex:245–246`). -/
theorem isLocallyProductLike_exx2_dual : IsLocallyProductLike SEx1.dual covEx2Dual := by
  rw [covEx2Dual_def]
  exact (lemma_2_locallyProductLike_iff_dual SEx1 covEx2).mp isLocallyProductLike_exx2

end Example2

end Papers.arxiv_2212_02862

end
