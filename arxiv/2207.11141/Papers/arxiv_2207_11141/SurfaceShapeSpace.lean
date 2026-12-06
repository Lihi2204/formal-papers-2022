module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.SurfaceImmersion
public import Papers.arxiv_2207_11141.CurveShapeSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Surface Shape Space, SRNF, and Surface $Q$-Transform Pseudometrics

Differential-geometric shape metrics for smooth embedded surfaces `[0, 1]² → ℝ³` modulo
orientation-preserving diffeomorphisms `SurfaceDiffPlus`:

* Exact surjectivity of every `φ : SurfaceDiffPlus` on both `frontier unitSquareSet` and
  `interior unitSquareSet`, together with the smooth product constructor
  `SurfaceDiffPlus.prod : CurveDiffPlus → CurveDiffPlus → SurfaceDiffPlus` and its Jacobian
  determinant formula $\varphi_1'(x) \varphi_2'(y) > 0$.
* Smooth square-root normal field `srnf` and surface `Q`-transform `surfaceQTransform` valued in
  `LocallyConvex.CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))`, right-action
  `√J_φ`-equivariance under `SurfaceImmersion.reparam`, translation invariance of `srnf`, and
  explicit non-injectivity `not_injective_srnf` on distinct unparametrized surfaces.
* 2D `L²` distance `surfaceL2Dist` on smooth maps `[0, 1]² → ℝ³`, Minkowski triangle inequality,
  2D Jacobian change-of-variables isometric reparametrization invariance, registration energies
  `surfaceSrnfEnergy` and `surfaceQEnergy`, quotient pseudometrics `surfaceSrnfShapeDist` and
  `surfaceQShapeDist` with `PseudoMetricSpace` instances on `SurfaceShapeSpace` and
  `SurfaceQShapeSpace`, squared-metric energy infimum identities, and concrete 3D paraboloid and
  bump-diffeomorphism witnesses.

## Main declarations

* `Papers.arxiv_2207_11141.SurfaceDiffPlus.image_frontier_extend`,
  `Papers.arxiv_2207_11141.SurfaceDiffPlus.image_interior_extend`,
  `Papers.arxiv_2207_11141.SurfaceDiffPlus.prod`,
  `Papers.arxiv_2207_11141.SurfaceDiffPlus.jacDet_prod_extend`.
* `Papers.arxiv_2207_11141.srnf`, `Papers.arxiv_2207_11141.srnf_eq_inv_sqrt_smul_cross3`,
  `Papers.arxiv_2207_11141.srnf_reparam`, `Papers.arxiv_2207_11141.SurfaceImmersion.translate`,
  `Papers.arxiv_2207_11141.srnf_translate`, `Papers.arxiv_2207_11141.not_injective_srnf`,
  `Papers.arxiv_2207_11141.surfaceQTransform`,
  `Papers.arxiv_2207_11141.surfaceQTransform_reparam`.
* `Papers.arxiv_2207_11141.surfaceL2DistSq`, `Papers.arxiv_2207_11141.surfaceL2Dist`,
  `Papers.arxiv_2207_11141.surfaceL2Dist_triangle`,
  `Papers.arxiv_2207_11141.surfaceL2DistSq_srnf_reparam`,
  `Papers.arxiv_2207_11141.surfaceL2DistSq_surfaceQTransform_reparam`,
  `Papers.arxiv_2207_11141.surfaceSrnfEnergy`, `Papers.arxiv_2207_11141.surfaceQEnergy`,
  `Papers.arxiv_2207_11141.surfaceSrnfShapeDist`, `Papers.arxiv_2207_11141.surfaceQShapeDist`,
  `Papers.arxiv_2207_11141.SurfaceQShapeSpace`,
  `Papers.arxiv_2207_11141.sInf_surfaceSrnfEnergy_eq_sq`,
  `Papers.arxiv_2207_11141.sInf_surfaceQEnergy_eq_sq`.
* `Papers.arxiv_2207_11141.paraboloidSurface`, `Papers.arxiv_2207_11141.bumpCurveDiff`,
  `Papers.arxiv_2207_11141.bumpSurfaceDiff`, `Papers.arxiv_2207_11141.bumpSurfaceDiff_ne_one`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`, Sections 2.1–2.2, SRNF, surface $Q$-transform,
  eqs. (2.5)–(2.6), lines 264–323).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex MeasureTheory Real Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2207_11141

/-! ### 1. Surface Diffeomorphism Geometry and Product Constructor -/

/-- First coordinate of any `x ∈ unitSquareSet` belongs to `unitIntervalSet`. -/
theorem coord_zero_mem_unitIntervalSet {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) : x 0 ∈ unitIntervalSet :=
  (unitSquareSet_def ▸ hx).1

/-- Second coordinate of any `x ∈ unitSquareSet` belongs to `unitIntervalSet`. -/
theorem coord_one_mem_unitIntervalSet {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) : x 1 ∈ unitIntervalSet :=
  (unitSquareSet_def ▸ hx).2

namespace SurfaceDiffPlus

private lemma extend_inv_extend (φ : SurfaceDiffPlus) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ unitSquareSet) : φ.extend (φ⁻¹.extend y) = y := by
  have h := diffeomorph_extend_inv_comp_eq_id (φ⁻¹).toCompactDiffeomorph hy
  rw [Function.comp_apply, id_eq, toCompactDiffeomorph_inv, inv_inv, ← φ.extend_def,
    ← toCompactDiffeomorph_inv φ, ← (φ⁻¹).extend_def] at h
  exact h

/-- Every `φ : SurfaceDiffPlus` maps `frontier unitSquareSet` bijectively onto itself. -/
theorem image_frontier_extend (φ : SurfaceDiffPlus) :
    φ.extend '' frontier unitSquareSet = frontier unitSquareSet := by
  refine Subset.antisymm φ.extend_mapsTo_frontier.image_subset fun y hy ↦ ?_
  have hy_sq : y ∈ unitSquareSet := by
    rw [frontier, isClosed_unitSquareSet.closure_eq] at hy
    exact hy.1
  exact ⟨φ⁻¹.extend y, (φ⁻¹).extend_mapsTo_frontier hy, φ.extend_inv_extend hy_sq⟩

/-- Every `φ : SurfaceDiffPlus` maps `interior unitSquareSet` bijectively onto itself. -/
theorem image_interior_extend (φ : SurfaceDiffPlus) :
    φ.extend '' interior unitSquareSet = interior unitSquareSet :=
  Subset.antisymm φ.extend_mapsTo_interior.image_subset fun y hy ↦
    ⟨φ⁻¹.extend y, (φ⁻¹).extend_mapsTo_interior hy, φ.extend_inv_extend (interior_subset hy)⟩

private def prodRaw (φ₁ φ₂ : CurveDiffPlus) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![φ₁.extend (x 0), φ₂.extend (x 1)]

private lemma contDiffOn_prodRaw (φ₁ φ₂ : CurveDiffPlus) :
    ContDiffOn ℝ ∞ (prodRaw φ₁ φ₂) unitSquareSet := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn ?_
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact φ₁.contDiffOn_extend.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
      fun _ hx ↦ coord_zero_mem_unitIntervalSet hx
  · exact φ₂.contDiffOn_extend.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
      fun _ hx ↦ coord_one_mem_unitIntervalSet hx

private def prodSubFun (φ₁ φ₂ : CurveDiffPlus) (x : unitSquareSet) : unitSquareSet :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![(φ₁.eval ⟨x.1 0, coord_zero_mem_unitIntervalSet x.2⟩).1,
        (φ₂.eval ⟨x.1 1, coord_one_mem_unitIntervalSet x.2⟩).1],
   mem_unitSquareSet_iff.mpr
     ⟨by simpa using mem_unitIntervalSet_iff.mp
           (φ₁.eval ⟨x.1 0, coord_zero_mem_unitIntervalSet x.2⟩).2,
      by simpa using mem_unitIntervalSet_iff.mp
           (φ₂.eval ⟨x.1 1, coord_one_mem_unitIntervalSet x.2⟩).2⟩⟩

private def prodDiffeomorph (φ₁ φ₂ : CurveDiffPlus) : CompactSmoothDiffeomorph unitSquareSet where
  toEquiv :=
    { toFun := prodSubFun φ₁ φ₂
      invFun := prodSubFun φ₁⁻¹ φ₂⁻¹
      left_inv := fun x ↦ by
        apply Subtype.ext; ext i; fin_cases i
        · change (φ₁⁻¹.eval ⟨(φ₁.eval ⟨x.1 0, coord_zero_mem_unitIntervalSet x.2⟩).1, _⟩).1 =
            x.1 0
          have heq : (⟨(φ₁.eval ⟨x.1 0, coord_zero_mem_unitIntervalSet x.2⟩).1, _⟩ :
              unitIntervalSet) = φ₁.eval ⟨x.1 0, coord_zero_mem_unitIntervalSet x.2⟩ :=
            Subtype.ext rfl
          rw [heq, CurveDiffPlus.inv_eval_eval]
        · change (φ₂⁻¹.eval ⟨(φ₂.eval ⟨x.1 1, coord_one_mem_unitIntervalSet x.2⟩).1, _⟩).1 =
            x.1 1
          have heq : (⟨(φ₂.eval ⟨x.1 1, coord_one_mem_unitIntervalSet x.2⟩).1, _⟩ :
              unitIntervalSet) = φ₂.eval ⟨x.1 1, coord_one_mem_unitIntervalSet x.2⟩ :=
            Subtype.ext rfl
          rw [heq, CurveDiffPlus.inv_eval_eval]
      right_inv := fun y ↦ by
        apply Subtype.ext; ext i; fin_cases i
        · change (φ₁.eval ⟨(φ₁⁻¹.eval ⟨y.1 0, coord_zero_mem_unitIntervalSet y.2⟩).1, _⟩).1 =
            y.1 0
          have heq : (⟨(φ₁⁻¹.eval ⟨y.1 0, coord_zero_mem_unitIntervalSet y.2⟩).1, _⟩ :
              unitIntervalSet) = φ₁⁻¹.eval ⟨y.1 0, coord_zero_mem_unitIntervalSet y.2⟩ :=
            Subtype.ext rfl
          rw [heq, CurveDiffPlus.eval_inv_eval]
        · change (φ₂.eval ⟨(φ₂⁻¹.eval ⟨y.1 1, coord_one_mem_unitIntervalSet y.2⟩).1, _⟩).1 =
            y.1 1
          have heq : (⟨(φ₂⁻¹.eval ⟨y.1 1, coord_one_mem_unitIntervalSet y.2⟩).1, _⟩ :
              unitIntervalSet) = φ₂⁻¹.eval ⟨y.1 1, coord_one_mem_unitIntervalSet y.2⟩ :=
            Subtype.ext rfl
          rw [heq, CurveDiffPlus.eval_inv_eval] }
  contDiffOn_toFun' :=
    CompactContDiffMap.contDiffOn_extend_of_eqOn (contDiffOn_prodRaw φ₁ φ₂) fun x ↦ by
      ext i; fin_cases i <;>
        simp [prodSubFun, prodRaw, φ₁.extend_of_mem (coord_zero_mem_unitIntervalSet x.2),
          φ₂.extend_of_mem (coord_one_mem_unitIntervalSet x.2)]
  contDiffOn_invFun' :=
    CompactContDiffMap.contDiffOn_extend_of_eqOn (contDiffOn_prodRaw φ₁⁻¹ φ₂⁻¹) fun y ↦ by
      ext i; fin_cases i <;>
        simp [prodSubFun, prodRaw, (φ₁⁻¹).extend_of_mem (coord_zero_mem_unitIntervalSet y.2),
          (φ₂⁻¹).extend_of_mem (coord_one_mem_unitIntervalSet y.2)]

private lemma jacDet_prodRaw_of_eqOn (φ₁ φ₂ : CurveDiffPlus)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hEq : EqOn g (prodRaw φ₁ φ₂) unitSquareSet) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) :
    jacDet g x =
      derivWithin φ₁.extend unitIntervalSet (x 0) *
        derivWithin φ₂.extend unitIntervalSet (x 1) := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then derivWithin φ₁.extend unitIntervalSet (x 0) • p 0
        else derivWithin φ₂.extend unitIntervalSet (x 1) • p 1)
  have hcoord : HasFDerivWithinAt (prodRaw φ₁ φ₂) L unitSquareSet x := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasFDerivWithinAt x ?_
    rw [hasFDerivWithinAt_pi]; intro i; fin_cases i
    · have h0 := (φ₁.hasDerivWithinAt_extend
        (coord_zero_mem_unitIntervalSet hx)).hasFDerivWithinAt.comp x
        ((p 0).hasFDerivWithinAt (s := unitSquareSet))
        fun _ hz ↦ coord_zero_mem_unitIntervalSet hz
      rwa [show (ContinuousLinearMap.toSpanSingleton ℝ
          (derivWithin φ₁.extend unitIntervalSet (x 0))).comp (p 0) =
          derivWithin φ₁.extend unitIntervalSet (x 0) • p 0 by
        ext v; simp [p, smul_eq_mul, mul_comm]] at h0
    · have h1 := (φ₂.hasDerivWithinAt_extend
        (coord_one_mem_unitIntervalSet hx)).hasFDerivWithinAt.comp x
        ((p 1).hasFDerivWithinAt (s := unitSquareSet))
        fun _ hz ↦ coord_one_mem_unitIntervalSet hz
      rwa [show (ContinuousLinearMap.toSpanSingleton ℝ
          (derivWithin φ₂.extend unitIntervalSet (x 1))).comp (p 1) =
          derivWithin φ₂.extend unitIntervalSet (x 1) • p 1 by
        ext v; simp [p, smul_eq_mul, mul_comm]] at h1
  rw [jacDet_eq_formula, partialX_def, partialY_def,
    (hcoord.congr hEq (hEq hx)).fderivWithin (uniqueDiffOn_unitSquareSet x hx),
    show L (EuclideanSpace.single 0 1) 0 = derivWithin φ₁.extend unitIntervalSet (x 0) by
      simp [L, p, EuclideanSpace.single],
    show L (EuclideanSpace.single 1 1) 1 = derivWithin φ₂.extend unitIntervalSet (x 1) by
      simp [L, p, EuclideanSpace.single],
    show L (EuclideanSpace.single 1 1) 0 = 0 by simp [L, p, EuclideanSpace.single],
    zero_mul, sub_zero]

/-- Smooth product orientation-preserving diffeomorphism `(x, y) ↦ (φ₁(x), φ₂(y))` on
`unitSquareSet` constructed from two 1D orientation-preserving diffeomorphisms. -/
def prod (φ₁ φ₂ : CurveDiffPlus) : SurfaceDiffPlus :=
  ofJacDetPos (prodDiffeomorph φ₁ φ₂) fun x hx ↦ by
    have hEq : EqOn (prodDiffeomorph φ₁ φ₂).toCompactContDiffMap.extend (prodRaw φ₁ φ₂)
        unitSquareSet := fun z hz ↦ by
      rw [CompactContDiffMap.extend_apply_of_mem _ hz,
        CompactDiffeomorph.toCompactContDiffMap_apply]
      change (prodSubFun φ₁ φ₂ ⟨z, hz⟩).1 = prodRaw φ₁ φ₂ z
      ext i; fin_cases i <;>
        simp [prodSubFun, prodRaw,
          φ₁.extend_of_mem (coord_zero_mem_unitIntervalSet hz),
          φ₂.extend_of_mem (coord_one_mem_unitIntervalSet hz)]
    rw [jacDet_prodRaw_of_eqOn φ₁ φ₂ hEq hx]
    exact mul_pos (φ₁.extend_deriv_pos (coord_zero_mem_unitIntervalSet hx))
      (φ₂.extend_deriv_pos (coord_one_mem_unitIntervalSet hx))

@[simp, grind =]
theorem prod_eval_coe (φ₁ φ₂ : CurveDiffPlus) (x : unitSquareSet) :
    ((prod φ₁ φ₂).eval x).1 =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![φ₁ ⟨x.1 0, coord_zero_mem_unitIntervalSet x.2⟩,
          φ₂ ⟨x.1 1, coord_one_mem_unitIntervalSet x.2⟩] := by
  rw [eval_def, prod, ofJacDetPos_toCompactDiffeomorph]
  change (prodSubFun φ₁ φ₂ x).1 = _
  simp [prodSubFun]

/-- First coordinate of `(SurfaceDiffPlus.prod φ₁ φ₂).eval x`. -/
@[grind =]
theorem prod_eval_zero (φ₁ φ₂ : CurveDiffPlus) (x : unitSquareSet) :
    ((prod φ₁ φ₂).eval x).1 0 = φ₁ ⟨x.1 0, coord_zero_mem_unitIntervalSet x.2⟩ := by
  simp [prod_eval_coe]

/-- Second coordinate of `(SurfaceDiffPlus.prod φ₁ φ₂).eval x`. -/
@[grind =]
theorem prod_eval_one (φ₁ φ₂ : CurveDiffPlus) (x : unitSquareSet) :
    ((prod φ₁ φ₂).eval x).1 1 = φ₂ ⟨x.1 1, coord_one_mem_unitIntervalSet x.2⟩ := by
  simp [prod_eval_coe]

/-- Pointwise evaluation of `(SurfaceDiffPlus.prod φ₁ φ₂).extend` on `unitSquareSet`. -/
theorem prod_extend_of_mem (φ₁ φ₂ : CurveDiffPlus) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) :
    (prod φ₁ φ₂).extend x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![φ₁.extend (x 0), φ₂.extend (x 1)] := by
  rw [(prod φ₁ φ₂).extend_of_mem hx, prod_eval_coe,
    φ₁.extend_of_mem (coord_zero_mem_unitIntervalSet hx),
    φ₂.extend_of_mem (coord_one_mem_unitIntervalSet hx)]

/-- Exact Jacobian determinant formula `J_{φ₁ × φ₂}(x, y) = φ₁'(x) · φ₂'(y)` on `unitSquareSet`. -/
theorem jacDet_prod_extend (φ₁ φ₂ : CurveDiffPlus) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) :
    jacDet (prod φ₁ φ₂).extend x =
      derivWithin φ₁.extend unitIntervalSet (x 0) *
        derivWithin φ₂.extend unitIntervalSet (x 1) :=
  jacDet_prodRaw_of_eqOn φ₁ φ₂ (fun _ hz ↦ prod_extend_of_mem φ₁ φ₂ hz) hx

end SurfaceDiffPlus

/-! ### 2. Smooth SRNF, Translation Non-Injectivity, and Surface `Q`-Transform -/

namespace SurfaceImmersion

private lemma reparam_extend_eqOn (f : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    EqOn (f.reparam φ).extend (f.extend ∘ φ.extend) unitSquareSet := fun z hz ↦ by
  rw [(f.reparam φ).extend_of_mem hz, f.reparam_apply, Function.comp_apply, φ.extend_of_mem hz,
    f.extend_coe (φ.eval ⟨z, hz⟩)]

/-- Transformation law `a_{f ∘ φ}(x) = J_φ(x) · a_f(φ(x))` for the surface area scaling factor. -/
theorem areaFactor_reparam (f : SurfaceImmersion) (φ : SurfaceDiffPlus)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareSet) :
    areaFactor (f.reparam φ).extend x = jacDet φ.extend x * areaFactor f.extend (φ.extend x) := by
  have hJ : 0 < jacDet φ.extend x := φ.extend_jacDet_pos hx
  rw [areaFactor_def, f.cross3_partial_comp φ (f.reparam_extend_eqOn φ) hx, norm_smul,
    Real.norm_eq_abs, abs_of_pos hJ, ← areaFactor_def]

/-- Invariance `n_{f ∘ φ}(x) = n_f(φ(x))` of the unit surface normal under `SurfaceDiffPlus`. -/
theorem unitNormal_reparam (f : SurfaceImmersion) (φ : SurfaceDiffPlus)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareSet) :
    unitNormal (f.reparam φ).extend x = unitNormal f.extend (φ.extend x) := by
  have hJ : 0 < jacDet φ.extend x := φ.extend_jacDet_pos hx
  rw [unitNormal_def, f.areaFactor_reparam φ hx,
    f.cross3_partial_comp φ (f.reparam_extend_eqOn φ) hx, mul_inv, smul_smul, unitNormal_def]
  congr 1; field_simp [hJ.ne']

/-- Rigid spatial translation `x ↦ f(x) + v` of a smooth surface immersion by `v ∈ ℝ³`. -/
def translate (f : SurfaceImmersion) (v : EuclideanSpace ℝ (Fin 3)) : SurfaceImmersion where
  toCompactContDiffMap := f.toCompactContDiffMap + CompactContDiffMap.const v
  areaFactor_pos x hx := by
    have hEq : EqOn (f.toCompactContDiffMap + CompactContDiffMap.const v).extend
        (fun z ↦ f.extend z + v) unitSquareSet := fun z hz ↦ by
      rw [CompactContDiffMap.extend_apply_of_mem _ hz, add_apply, CompactContDiffMap.const_apply]
      change f ⟨z, hz⟩ + v = f.extend z + v
      rw [f.extend_of_mem hz]
    have hfd : fderivWithin ℝ (f.toCompactContDiffMap + CompactContDiffMap.const v).extend
        unitSquareSet x = fderivWithin ℝ f.extend unitSquareSet x := by
      have hhas := ((f.hasFDerivWithinAt_extend hx).add_const v).congr hEq (hEq hx)
      exact hhas.fderivWithin (uniqueDiffOn_unitSquareSet x hx)
    rw [areaFactor_def, partialX_def, partialY_def, hfd, ← partialX_def, ← partialY_def,
      ← areaFactor_def]
    exact f.extend_areaFactor_pos hx

@[simp, grind =]
theorem translate_apply (f : SurfaceImmersion) (v : EuclideanSpace ℝ (Fin 3))
    (x : unitSquareSet) : f.translate v x = f x + v := by
  rfl

/-- Partial derivatives, area factor, and unit normal are invariant under spatial translation. -/
theorem fderivWithin_translate_extend (f : SurfaceImmersion) (v : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareSet) :
    fderivWithin ℝ (f.translate v).extend unitSquareSet x =
      fderivWithin ℝ f.extend unitSquareSet x := by
  have hEq : EqOn (f.translate v).extend (fun z ↦ f.extend z + v) unitSquareSet := fun z hz ↦ by
    rw [(f.translate v).extend_of_mem hz, translate_apply, ← f.extend_of_mem hz]
  exact (((f.hasFDerivWithinAt_extend hx).add_const v).congr hEq (hEq hx)).fderivWithin
    (uniqueDiffOn_unitSquareSet x hx)

end SurfaceImmersion

section SurfaceTransforms

private lemma contDiffOn_cross3_partial (f : SurfaceImmersion) :
    ContDiffOn ℝ ∞
      (fun x ↦ cross3 (partialX f.extend x) (partialY f.extend x)) unitSquareSet := by
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ f.extend unitSquareSet) unitSquareSet :=
    f.contDiffOn_extend.fderivWithin uniqueDiffOn_unitSquareSet (by simp)
  have hpX : ContDiffOn ℝ ∞ (partialX f.extend) unitSquareSet :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 0 1)).contDiff).comp_contDiffOn hfd).congr
      fun x _ ↦ by simp [partialX_def]
  have hpY : ContDiffOn ℝ ∞ (partialY f.extend) unitSquareSet :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 1 1)).contDiff).comp_contDiffOn hfd).congr
      fun x _ ↦ by simp [partialY_def]
  have cX : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun x ↦ partialX f.extend x j) unitSquareSet :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hpX
  have cY : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun x ↦ partialY f.extend x j) unitSquareSet :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hpY
  let raw : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ :=
    fun x ↦ crossProduct (WithLp.ofLp (partialX f.extend x)) (WithLp.ofLp (partialY f.extend x))
  have hraw : ContDiffOn ℝ ∞ raw unitSquareSet := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · simpa [raw, cross_apply] using ((cX 1).mul (cY 2)).sub ((cX 2).mul (cY 1))
    · simpa [raw, cross_apply] using ((cX 2).mul (cY 0)).sub ((cX 0).mul (cY 2))
    · simpa [raw, cross_apply] using ((cX 0).mul (cY 1)).sub ((cX 1).mul (cY 0))
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn hraw).congr
    fun x _ ↦ cross3_def (partialX f.extend x) (partialY f.extend x)

private lemma contDiffOn_areaFactor (f : SurfaceImmersion) :
    ContDiffOn ℝ ∞ (areaFactor f.extend) unitSquareSet :=
  ((contDiffOn_cross3_partial f).norm ℝ fun x hx ↦
    norm_ne_zero_iff.mp (by rw [← areaFactor_def]; exact (f.extend_areaFactor_pos hx).ne')).congr
    fun x _ ↦ areaFactor_def f.extend x

private lemma contDiffOn_srnfRaw (f : SurfaceImmersion) :
    ContDiffOn ℝ ∞
      (fun x ↦ Real.sqrt (areaFactor f.extend x) • unitNormal f.extend x) unitSquareSet := by
  have ha := contDiffOn_areaFactor f
  have hne : ∀ x ∈ unitSquareSet, areaFactor f.extend x ≠ 0 :=
    fun _ hx ↦ (f.extend_areaFactor_pos hx).ne'
  exact ((ha.sqrt hne).smul ((ha.inv hne).smul (contDiffOn_cross3_partial f))).congr
    fun x _ ↦ by rw [unitNormal_def]; rfl

/-- Square-root normal field `N(f)(x) = √(a_f(x)) • n_f(x)` of a smooth surface immersion,
bundled in `CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))`. -/
def srnf (f : SurfaceImmersion) :
    CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)) :=
  CompactContDiffMap.ofContDiffOn
    (fun x ↦ Real.sqrt (areaFactor f.extend x) • unitNormal f.extend x)
    (contDiffOn_srnfRaw f)

@[simp, grind =]
theorem srnf_apply (f : SurfaceImmersion) (x : unitSquareSet) :
    srnf f x = Real.sqrt (areaFactor f.extend x.1) • unitNormal f.extend x.1 := by rfl

/-- Equivalent cross-product representation `N(f)(x) = (√(a_f(x)))⁻¹ • (f_x(x) × f_y(x))` on
`unitSquareSet`. -/
theorem srnf_eq_inv_sqrt_smul_cross3 (f : SurfaceImmersion) (x : unitSquareSet) :
    srnf f x =
      (Real.sqrt (areaFactor f.extend x.1))⁻¹ •
        cross3 (partialX f.extend x.1) (partialY f.extend x.1) := by
  have ha : 0 < areaFactor f.extend x.1 := f.extend_areaFactor_pos x.2
  have hsa : 0 < Real.sqrt (areaFactor f.extend x.1) := Real.sqrt_pos.mpr ha
  rw [srnf_apply, unitNormal_def, smul_smul]
  congr 1
  field_simp [ha.ne', hsa.ne']
  rw [Real.sq_sqrt ha.le]

/-- Right-action equivariance of the SRNF under orientation-preserving reparametrization:
`N(f ∘ φ)(x) = √(J_φ(x)) • N(f)(φ(x))`. -/
theorem srnf_reparam (f : SurfaceImmersion) (φ : SurfaceDiffPlus) (x : unitSquareSet) :
    srnf (f.reparam φ) x = Real.sqrt (jacDet φ.extend x.1) • srnf f (φ.eval x) := by
  have hJ : 0 < jacDet φ.extend x.1 := φ.extend_jacDet_pos x.2
  rw [srnf_apply, srnf_apply, f.areaFactor_reparam φ x.2, f.unitNormal_reparam φ x.2,
    φ.extend_coe x, Real.sqrt_mul hJ.le, smul_smul]

/-- Translation invariance `N(f + v) = N(f)` of the square-root normal field. -/
theorem srnf_translate (f : SurfaceImmersion) (v : EuclideanSpace ℝ (Fin 3)) :
    srnf (f.translate v) = srnf f := by
  ext x
  have hfd := f.fderivWithin_translate_extend v x.2
  simp only [srnf_apply, areaFactor_def, unitNormal_def, partialX_def, partialY_def, hfd]

private lemma contDiffOn_surfaceQTransformRaw (f : SurfaceImmersion) :
    ContDiffOn ℝ ∞
      (fun x ↦ Real.sqrt (areaFactor f.extend x) • f.extend x) unitSquareSet :=
  ((contDiffOn_areaFactor f).sqrt fun _ hx ↦ (f.extend_areaFactor_pos hx).ne').smul
    f.contDiffOn_extend

/-- Surface `Q`-transform `Q(f)(x) = √(a_f(x)) • f(x)` of a smooth surface immersion, bundled in
`CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))`. -/
def surfaceQTransform (f : SurfaceImmersion) :
    CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)) :=
  CompactContDiffMap.ofContDiffOn
    (fun x ↦ Real.sqrt (areaFactor f.extend x) • f.extend x)
    (contDiffOn_surfaceQTransformRaw f)

@[simp, grind =]
theorem surfaceQTransform_apply (f : SurfaceImmersion) (x : unitSquareSet) :
    surfaceQTransform f x = Real.sqrt (areaFactor f.extend x.1) • f x := by
  change Real.sqrt (areaFactor f.extend x.1) • f.extend x.1 = _
  rw [f.extend_coe]

/-- Right-action equivariance of `surfaceQTransform` under `SurfaceDiffPlus`:
`Q(f ∘ φ)(x) = √(J_φ(x)) • Q(f)(φ(x))`. -/
theorem surfaceQTransform_reparam (f : SurfaceImmersion) (φ : SurfaceDiffPlus)
    (x : unitSquareSet) :
    surfaceQTransform (f.reparam φ) x =
      Real.sqrt (jacDet φ.extend x.1) • surfaceQTransform f (φ.eval x) := by
  have hJ : 0 < jacDet φ.extend x.1 := φ.extend_jacDet_pos x.2
  rw [surfaceQTransform_apply, surfaceQTransform_apply, f.areaFactor_reparam φ x.2,
    f.reparam_apply, φ.extend_coe x, Real.sqrt_mul hJ.le, smul_smul]

end SurfaceTransforms

/-! ### 3. 2D `L²` Distance, Isometric Invariance, Registration Energy, and Pseudometrics -/

section SurfaceMetrics

private lemma measurableSet_unitSquareSet : MeasurableSet unitSquareSet :=
  isClosed_unitSquareSet.measurableSet

/-- The boundary `frontier unitSquareSet` has 2D Lebesgue measure zero. -/
theorem volume_frontier_unitSquareSet : volume (frontier unitSquareSet) = 0 :=
  convex_unitSquareSet.addHaar_frontier volume

/-- Squared 2D `L²` distance on `CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))`. -/
def surfaceL2DistSq (f g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∫ x in unitSquareSet, ‖f.extend x - g.extend x‖ ^ 2

theorem surfaceL2DistSq_def (f g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) :
    surfaceL2DistSq f g = ∫ x in unitSquareSet, ‖f.extend x - g.extend x‖ ^ 2 := by rfl

/-- 2D `L²` distance on `CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))`. -/
def surfaceL2Dist (f g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  Real.sqrt (surfaceL2DistSq f g)

theorem surfaceL2Dist_def (f g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) :
    surfaceL2Dist f g = Real.sqrt (surfaceL2DistSq f g) := by rfl

/-- Nonnegativity of `surfaceL2DistSq`. -/
theorem surfaceL2DistSq_nonneg
    (f g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ surfaceL2DistSq f g :=
  setIntegral_nonneg measurableSet_unitSquareSet fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `surfaceL2Dist`. -/
theorem surfaceL2Dist_nonneg
    (f g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ surfaceL2Dist f g :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem surfaceL2DistSq_self (f : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) :
    surfaceL2DistSq f f = 0 := by
  simp [surfaceL2DistSq_def]

@[simp, grind =]
theorem surfaceL2Dist_self (f : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) :
    surfaceL2Dist f f = 0 := by
  simp [surfaceL2Dist_def]

/-- Symmetry of `surfaceL2DistSq`. -/
theorem surfaceL2DistSq_comm
    (f g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) :
    surfaceL2DistSq f g = surfaceL2DistSq g f := by
  simp only [surfaceL2DistSq_def, norm_sub_rev]

/-- Symmetry of `surfaceL2Dist`. -/
theorem surfaceL2Dist_comm
    (f g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) :
    surfaceL2Dist f g = surfaceL2Dist g f := by
  rw [surfaceL2Dist_def, surfaceL2Dist_def, surfaceL2DistSq_comm]

private lemma setIntegral_sq_mul_le {a b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ha : ContinuousOn a unitSquareSet) (hb : ContinuousOn b unitSquareSet) :
    (∫ x in unitSquareSet, a x * b x) ≤
      Real.sqrt (∫ x in unitSquareSet, a x ^ 2) *
        Real.sqrt (∫ x in unitSquareSet, b x ^ 2) := by
  have ha2 : IntegrableOn (fun x ↦ a x ^ 2) unitSquareSet volume :=
    (ha.pow 2).integrableOn_compact isCompact_unitSquareSet
  have hb2 : IntegrableOn (fun x ↦ b x ^ 2) unitSquareSet volume :=
    (hb.pow 2).integrableOn_compact isCompact_unitSquareSet
  have hab : IntegrableOn (fun x ↦ a x * b x) unitSquareSet volume :=
    (ha.mul hb).integrableOn_compact isCompact_unitSquareSet
  set A := ∫ x in unitSquareSet, a x ^ 2
  set B := ∫ x in unitSquareSet, a x * b x
  set C := ∫ x in unitSquareSet, b x ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_unitSquareSet fun _ _ ↦ sq_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ A * r ^ 2 + 2 * B * r + C := fun r ↦ by
    have hnn : 0 ≤ ∫ x in unitSquareSet, (r * a x + b x) ^ 2 :=
      setIntegral_nonneg measurableSet_unitSquareSet fun _ _ ↦ sq_nonneg _
    have h12 : IntegrableOn (fun x ↦ r ^ 2 * a x ^ 2 + (2 * r) * (a x * b x))
        unitSquareSet volume := (ha2.const_mul (r ^ 2)).add (hab.const_mul (2 * r))
    have hcongr : (∫ x in unitSquareSet, (r * a x + b x) ^ 2) =
        ∫ x in unitSquareSet, (r ^ 2 * a x ^ 2 + (2 * r) * (a x * b x)) + b x ^ 2 :=
      setIntegral_congr_fun measurableSet_unitSquareSet fun _ _ ↦ by ring
    rw [hcongr, integral_add h12 hb2,
      integral_add (ha2.const_mul (r ^ 2)) (hab.const_mul (2 * r)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    dsimp only [A, B, C]; linarith
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hlt; push Not at hlt; rw [hA0, zero_mul] at hlt
      have hBne : B ≠ 0 := fun h0 ↦ by rw [h0] at hlt; norm_num at hlt
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hA0, zero_mul, zero_add, show 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) by
        field_simp [hBne]] at h1
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hquad (-B / A)
      rw [show A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A by
        field_simp [hApos.ne']; ring] at h1
      linarith [(div_nonneg_iff.mp h1).elim (fun h ↦ h.1)
        (fun h ↦ absurd h.2 (not_le_of_gt hApos))]
  calc B ≤ |B| := le_abs_self B
    _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Minkowski triangle inequality for `surfaceL2Dist`. -/
theorem surfaceL2Dist_triangle
    (f g h : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3))) :
    surfaceL2Dist f h ≤ surfaceL2Dist f g + surfaceL2Dist g h := by
  let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖f.extend x - g.extend x‖
  let b : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖g.extend x - h.extend x‖
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖f.extend x - h.extend x‖
  have ha : ContinuousOn a unitSquareSet :=
    (f.contDiffOn_extend.continuousOn.sub g.contDiffOn_extend.continuousOn).norm
  have hb : ContinuousOn b unitSquareSet :=
    (g.contDiffOn_extend.continuousOn.sub h.contDiffOn_extend.continuousOn).norm
  have hc : ContinuousOn c unitSquareSet :=
    (f.contDiffOn_extend.continuousOn.sub h.contDiffOn_extend.continuousOn).norm
  have ha2 : IntegrableOn (fun x ↦ a x ^ 2) unitSquareSet volume :=
    (ha.pow 2).integrableOn_compact isCompact_unitSquareSet
  have hb2 : IntegrableOn (fun x ↦ b x ^ 2) unitSquareSet volume :=
    (hb.pow 2).integrableOn_compact isCompact_unitSquareSet
  have hab : IntegrableOn (fun x ↦ a x * b x) unitSquareSet volume :=
    (ha.mul hb).integrableOn_compact isCompact_unitSquareSet
  have hle : ∫ x in unitSquareSet, c x ^ 2 ≤ ∫ x in unitSquareSet, (a x + b x) ^ 2 :=
    setIntegral_mono_on ((hc.pow 2).integrableOn_compact isCompact_unitSquareSet)
      (((ha.add hb).pow 2).integrableOn_compact isCompact_unitSquareSet)
      measurableSet_unitSquareSet fun _ _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) 2
  have hexp : (∫ x in unitSquareSet, (a x + b x) ^ 2) =
      (∫ x in unitSquareSet, a x ^ 2) + 2 * (∫ x in unitSquareSet, a x * b x) +
        (∫ x in unitSquareSet, b x ^ 2) := by
    have ha2_ab : IntegrableOn (fun x ↦ a x ^ 2 + 2 * (a x * b x)) unitSquareSet volume :=
      ha2.add (hab.const_mul 2)
    have hcongr : (∫ x in unitSquareSet, (a x + b x) ^ 2) =
        ∫ x in unitSquareSet, (a x ^ 2 + 2 * (a x * b x)) + b x ^ 2 :=
      setIntegral_congr_fun measurableSet_unitSquareSet fun _ _ ↦ by ring
    rw [hcongr, MeasureTheory.integral_add ha2_ab hb2,
      MeasureTheory.integral_add ha2 (hab.const_mul 2), MeasureTheory.integral_const_mul]
  have hcs := setIntegral_sq_mul_le ha hb
  have hA : 0 ≤ surfaceL2DistSq f g := surfaceL2DistSq_nonneg f g
  have hB : 0 ≤ surfaceL2DistSq g h := surfaceL2DistSq_nonneg g h
  rw [surfaceL2Dist_def, surfaceL2Dist_def, surfaceL2Dist_def]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB, surfaceL2DistSq_def, surfaceL2DistSq_def,
    surfaceL2DistSq_def]
  change ∫ x in unitSquareSet, c x ^ 2 ≤
    (∫ x in unitSquareSet, a x ^ 2) +
      2 * Real.sqrt (∫ x in unitSquareSet, a x ^ 2) *
        Real.sqrt (∫ x in unitSquareSet, b x ^ 2) +
      ∫ x in unitSquareSet, b x ^ 2
  linarith

private lemma surfaceL2DistSq_equivariant_reparam
    (T : SurfaceImmersion → CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)))
    (hT : ∀ (f : SurfaceImmersion) (φ : SurfaceDiffPlus) (x : unitSquareSet),
      T (f.reparam φ) x = Real.sqrt (jacDet φ.extend x.1) • T f (φ.eval x))
    (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    surfaceL2DistSq (T (f₁.reparam φ)) (T (f₂.reparam φ)) =
      surfaceL2DistSq (T f₁) (T f₂) := by
  rw [surfaceL2DistSq_def, surfaceL2DistSq_def]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖(T f₁).extend y - (T f₂).extend y‖ ^ 2
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) measurableSet_unitSquareSet (fun _ hx ↦ φ.hasFDerivWithinAt_extend hx)
    φ.injOn_extend g
  rw [φ.image_extend] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_unitSquareSet fun x hx ↦ ?_
  have hJ : 0 < jacDet φ.extend x := φ.extend_jacDet_pos hx
  have hEq : ∀ f : SurfaceImmersion, (T f).extend (φ.extend x) = T f (φ.eval ⟨x, hx⟩) :=
    fun f ↦ by rw [φ.extend_of_mem hx, (T f).extend_coe]
  simp only [(T (f₁.reparam φ)).extend_apply_of_mem hx,
    (T (f₂.reparam φ)).extend_apply_of_mem hx, hT, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hJ.le, smul_eq_mul, g, hEq]
  rw [← jacDet_def, abs_of_pos hJ]

/-- Isometric invariance of the squared SRNF `L²` distance under simultaneous reparametrization. -/
theorem surfaceL2DistSq_srnf_reparam (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    surfaceL2DistSq (srnf (f₁.reparam φ)) (srnf (f₂.reparam φ)) =
      surfaceL2DistSq (srnf f₁) (srnf f₂) :=
  surfaceL2DistSq_equivariant_reparam srnf srnf_reparam f₁ f₂ φ

/-- Isometric invariance of the SRNF `L²` distance under simultaneous reparametrization. -/
theorem surfaceL2Dist_srnf_reparam (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    surfaceL2Dist (srnf (f₁.reparam φ)) (srnf (f₂.reparam φ)) =
      surfaceL2Dist (srnf f₁) (srnf f₂) := by
  rw [surfaceL2Dist_def, surfaceL2Dist_def, surfaceL2DistSq_srnf_reparam]

/-- Isometric invariance of the squared surface `Q`-transform `L²` distance under simultaneous
reparametrization. -/
theorem surfaceL2DistSq_surfaceQTransform_reparam (f₁ f₂ : SurfaceImmersion)
    (φ : SurfaceDiffPlus) :
    surfaceL2DistSq (surfaceQTransform (f₁.reparam φ)) (surfaceQTransform (f₂.reparam φ)) =
      surfaceL2DistSq (surfaceQTransform f₁) (surfaceQTransform f₂) :=
  surfaceL2DistSq_equivariant_reparam surfaceQTransform surfaceQTransform_reparam f₁ f₂ φ

/-- Isometric invariance of the surface `Q`-transform `L²` distance under simultaneous
reparametrization. -/
theorem surfaceL2Dist_surfaceQTransform_reparam (f₁ f₂ : SurfaceImmersion)
    (φ : SurfaceDiffPlus) :
    surfaceL2Dist (surfaceQTransform (f₁.reparam φ)) (surfaceQTransform (f₂.reparam φ)) =
      surfaceL2Dist (surfaceQTransform f₁) (surfaceQTransform f₂) := by
  rw [surfaceL2Dist_def, surfaceL2Dist_def, surfaceL2DistSq_surfaceQTransform_reparam]

/-- Squared `L²` SRNF registration energy `E(φ) = ‖N(f₁) - N(f₂ ∘ φ)‖²_{L²}` on `SurfaceDiffPlus`.
-/
def surfaceSrnfEnergy (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) : ℝ :=
  surfaceL2DistSq (srnf f₁) (srnf (f₂.reparam φ))

theorem surfaceSrnfEnergy_def (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    surfaceSrnfEnergy f₁ f₂ φ = surfaceL2DistSq (srnf f₁) (srnf (f₂.reparam φ)) := by rfl

/-- Explicit equivariant integral formula `∫_{[0, 1]²} ‖q₁(x) - √(J_φ(x)) • q₂(φ(x))‖² dx` for
`surfaceSrnfEnergy`. -/
theorem surfaceSrnfEnergy_eq_integral (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    surfaceSrnfEnergy f₁ f₂ φ =
      ∫ x in unitSquareSet,
        ‖(srnf f₁).extend x -
          Real.sqrt (jacDet φ.extend x) • (srnf f₂).extend (φ.extend x)‖ ^ 2 := by
  rw [surfaceSrnfEnergy_def, surfaceL2DistSq_def]
  refine setIntegral_congr_fun measurableSet_unitSquareSet fun x hx ↦ ?_
  rw [(srnf (f₂.reparam φ)).extend_apply_of_mem hx, srnf_reparam, φ.extend_of_mem hx,
    (srnf f₂).extend_coe]

/-- Squared `L²` surface `Q`-transform registration energy `E_Q(φ) = ‖Q(f₁) - Q(f₂ ∘ φ)‖²_{L²}`. -/
def surfaceQEnergy (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) : ℝ :=
  surfaceL2DistSq (surfaceQTransform f₁) (surfaceQTransform (f₂.reparam φ))

theorem surfaceQEnergy_def (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    surfaceQEnergy f₁ f₂ φ =
      surfaceL2DistSq (surfaceQTransform f₁) (surfaceQTransform (f₂.reparam φ)) := by rfl

/-- Explicit equivariant integral formula `∫_{[0, 1]²} ‖q₁(x) - √(J_φ(x)) • q₂(φ(x))‖² dx` for
`surfaceQEnergy`. -/
theorem surfaceQEnergy_eq_integral (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    surfaceQEnergy f₁ f₂ φ =
      ∫ x in unitSquareSet,
        ‖(surfaceQTransform f₁).extend x -
          Real.sqrt (jacDet φ.extend x) •
            (surfaceQTransform f₂).extend (φ.extend x)‖ ^ 2 := by
  rw [surfaceQEnergy_def, surfaceL2DistSq_def]
  refine setIntegral_congr_fun measurableSet_unitSquareSet fun x hx ↦ ?_
  rw [(surfaceQTransform (f₂.reparam φ)).extend_apply_of_mem hx, surfaceQTransform_reparam,
    φ.extend_of_mem hx, (surfaceQTransform f₂).extend_coe]

private lemma surfaceOrbitInf_congr {distFn : SurfaceImmersion → SurfaceImmersion → ℝ}
    (hinv : ∀ x y φ, distFn (x.reparam φ) (y.reparam φ) = distFn x y)
    {f₁ f₂ f₁' f₂' : SurfaceImmersion}
    (h₁ : @HasEquiv.Equiv SurfaceImmersion
      (@instHasEquivOfSetoid _ surfaceShapeSetoid) f₁ f₁')
    (h₂ : @HasEquiv.Equiv SurfaceImmersion
      (@instHasEquivOfSetoid _ surfaceShapeSetoid) f₂ f₂') :
    sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f₁ (f₂.reparam φ)) =
      sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f₁' (f₂'.reparam φ)) := by
  rcases h₁ with ⟨ψ₁, rfl⟩; rcases h₂ with ⟨ψ₂, rfl⟩
  congr 1; ext r; constructor
  · rintro ⟨φ, rfl⟩; refine ⟨ψ₂⁻¹ * φ * ψ₁, ?_⟩; dsimp only
    rw [SurfaceImmersion.reparam_mul (f₂.reparam ψ₂) (ψ₂⁻¹ * φ) ψ₁, ← hinv f₁ _ ψ₁,
      ← SurfaceImmersion.reparam_mul f₂ ψ₂ (ψ₂⁻¹ * φ)]
    congr 2; group
  · rintro ⟨φ, rfl⟩; refine ⟨ψ₂ * φ * ψ₁⁻¹, ?_⟩; dsimp only
    rw [← hinv (f₁.reparam ψ₁) _ ψ₁⁻¹, ← SurfaceImmersion.reparam_mul f₁ ψ₁ ψ₁⁻¹, mul_inv_cancel,
      SurfaceImmersion.reparam_one, ← SurfaceImmersion.reparam_mul f₂ ψ₂ φ,
      ← SurfaceImmersion.reparam_mul f₂ (ψ₂ * φ) ψ₁⁻¹]

private lemma surfaceOrbitInf_self {distFn : SurfaceImmersion → SurfaceImmersion → ℝ}
    (hnn : ∀ x y, 0 ≤ distFn x y) (hself : ∀ x, distFn x x = 0) (f : SurfaceImmersion) :
    sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f (f.reparam φ)) = 0 := by
  have hbdd : BddBelow (Set.range fun φ : SurfaceDiffPlus ↦ distFn f (f.reparam φ)) :=
    ⟨0, fun _ ⟨φ, hφ⟩ ↦ hφ ▸ hnn _ _⟩
  have hle := csInf_le hbdd ⟨1, rfl⟩
  dsimp only at hle
  rw [SurfaceImmersion.reparam_one, hself] at hle
  exact le_antisymm hle (le_csInf (Set.range_nonempty _) fun _ ⟨φ, hφ⟩ ↦ hφ ▸ hnn _ _)

private lemma surfaceOrbitInf_comm {distFn : SurfaceImmersion → SurfaceImmersion → ℝ}
    (hcomm : ∀ x y, distFn x y = distFn y x)
    (hinv : ∀ x y φ, distFn (x.reparam φ) (y.reparam φ) = distFn x y)
    (f₁ f₂ : SurfaceImmersion) :
    sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f₁ (f₂.reparam φ)) =
      sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f₂ (f₁.reparam φ)) := by
  congr 1; ext r; constructor <;>
    (rintro ⟨φ, rfl⟩; refine ⟨φ⁻¹, ?_⟩; dsimp only
     rw [hcomm, ← hinv _ _ φ, ← SurfaceImmersion.reparam_mul, inv_mul_cancel,
       SurfaceImmersion.reparam_one])

private lemma surfaceOrbitInf_triangle {distFn : SurfaceImmersion → SurfaceImmersion → ℝ}
    (hnn : ∀ x y, 0 ≤ distFn x y) (htri : ∀ x y z, distFn x z ≤ distFn x y + distFn y z)
    (hinv : ∀ x y φ, distFn (x.reparam φ) (y.reparam φ) = distFn x y)
    (f₁ f₂ f₃ : SurfaceImmersion) :
    sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f₁ (f₃.reparam φ)) ≤
      sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f₁ (f₂.reparam φ)) +
        sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f₂ (f₃.reparam φ)) := by
  have hbdd : BddBelow (Set.range fun χ : SurfaceDiffPlus ↦ distFn f₁ (f₃.reparam χ)) :=
    ⟨0, fun _ ⟨χ, hχ⟩ ↦ hχ ▸ hnn _ _⟩
  have hstep : ∀ φ ψ : SurfaceDiffPlus,
      sInf (Set.range fun χ : SurfaceDiffPlus ↦ distFn f₁ (f₃.reparam χ)) ≤
        distFn f₁ (f₂.reparam φ) + distFn f₂ (f₃.reparam ψ) := fun φ ψ ↦
    calc sInf (Set.range fun χ : SurfaceDiffPlus ↦ distFn f₁ (f₃.reparam χ))
        ≤ distFn f₁ (f₃.reparam (ψ * φ)) := csInf_le hbdd ⟨ψ * φ, rfl⟩
      _ = distFn f₁ ((f₃.reparam ψ).reparam φ) := by rw [SurfaceImmersion.reparam_mul]
      _ ≤ distFn f₁ (f₂.reparam φ) + distFn (f₂.reparam φ) ((f₃.reparam ψ).reparam φ) :=
          htri _ _ _
      _ = distFn f₁ (f₂.reparam φ) + distFn f₂ (f₃.reparam ψ) := by rw [hinv]
  have h1 : ∀ ψ : SurfaceDiffPlus,
      sInf (Set.range fun χ : SurfaceDiffPlus ↦ distFn f₁ (f₃.reparam χ)) -
        distFn f₂ (f₃.reparam ψ) ≤
        sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f₁ (f₂.reparam φ)) := fun ψ ↦
    le_csInf (Set.range_nonempty _) fun _ ⟨φ, hφ⟩ ↦ by subst hφ; linarith [hstep φ ψ]
  have h2 : sInf (Set.range fun χ : SurfaceDiffPlus ↦ distFn f₁ (f₃.reparam χ)) -
      sInf (Set.range fun φ : SurfaceDiffPlus ↦ distFn f₁ (f₂.reparam φ)) ≤
      sInf (Set.range fun ψ : SurfaceDiffPlus ↦ distFn f₂ (f₃.reparam ψ)) :=
    le_csInf (Set.range_nonempty _) fun _ ⟨ψ, hψ⟩ ↦ by subst hψ; linarith [h1 ψ]
  linarith

private lemma sInf_surfaceEnergy_eq_sq {E : SurfaceDiffPlus → ℝ} (hE_nn : ∀ φ, 0 ≤ E φ) :
    sInf (Set.range E) = (sInf (Set.range fun φ : SurfaceDiffPlus ↦ Real.sqrt (E φ))) ^ 2 := by
  set S : Set ℝ := Set.range fun φ : SurfaceDiffPlus ↦ Real.sqrt (E φ)
  set T : Set ℝ := Set.range E
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨φ, hφ⟩ ↦ hφ ▸ Real.sqrt_nonneg _⟩
  have hT_nn : ∀ r ∈ T, 0 ≤ r := fun _ ⟨φ, hφ⟩ ↦ hφ ▸ hE_nn φ
  have hsS : 0 ≤ sInf S :=
    le_csInf (Set.range_nonempty _) fun _ ⟨φ, hφ⟩ ↦ hφ ▸ Real.sqrt_nonneg _
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    rcases (csInf_lt_iff hS_bdd (Set.range_nonempty _)).mp ((Real.lt_sqrt hsS).mpr hlt) with
      ⟨r, ⟨φ, rfl⟩, hr⟩
    have hT_le : sInf T ≤ (Real.sqrt (E φ)) ^ 2 := by
      rw [Real.sq_sqrt (hE_nn φ)]; exact csInf_le ⟨0, hT_nn⟩ ⟨φ, rfl⟩
    linarith [(Real.lt_sqrt (Real.sqrt_nonneg _)).mp hr]
  · refine le_csInf (Set.range_nonempty _) fun _ ⟨φ, hφ⟩ ↦ ?_
    subst hφ
    calc (sInf S) ^ 2 ≤ (Real.sqrt (E φ)) ^ 2 :=
          pow_le_pow_left₀ hsS (csInf_le hS_bdd ⟨φ, rfl⟩) 2
      _ = E φ := Real.sq_sqrt (hE_nn φ)

/-- Quotient SRNF shape distance `d_S([f₁], [f₂]) = inf_{φ ∈ Diff⁺([0, 1]²)} ‖N(f₁) - N(f₂ ∘ φ)‖`.
-/
def surfaceSrnfShapeDist : SurfaceShapeSpace → SurfaceShapeSpace → ℝ :=
  Quotient.lift₂
    (fun f₁ f₂ ↦ sInf (Set.range fun φ : SurfaceDiffPlus ↦
      surfaceL2Dist (srnf f₁) (srnf (f₂.reparam φ))))
    fun _ _ _ _ ↦ surfaceOrbitInf_congr (distFn := fun x y ↦ surfaceL2Dist (srnf x) (srnf y))
      surfaceL2Dist_srnf_reparam

@[simp, grind =]
theorem surfaceSrnfShapeDist_mk (f₁ f₂ : SurfaceImmersion) :
    surfaceSrnfShapeDist (Quotient.mk surfaceShapeSetoid f₁)
      (Quotient.mk surfaceShapeSetoid f₂) =
      sInf (Set.range fun φ : SurfaceDiffPlus ↦
        surfaceL2Dist (srnf f₁) (srnf (f₂.reparam φ))) := by
  rfl

/-- Nonnegativity of `surfaceSrnfShapeDist`. -/
theorem surfaceSrnfShapeDist_nonneg (x y : SurfaceShapeSpace) :
    0 ≤ surfaceSrnfShapeDist x y := by
  refine Quotient.inductionOn₂ x y fun f₁ f₂ ↦ ?_
  rw [surfaceSrnfShapeDist_mk]
  exact le_csInf (Set.range_nonempty _) fun _ ⟨_, h⟩ ↦ h ▸ surfaceL2Dist_nonneg _ _

@[simp, grind =]
theorem surfaceSrnfShapeDist_self (x : SurfaceShapeSpace) :
    surfaceSrnfShapeDist x x = 0 := by
  refine Quotient.inductionOn x fun f ↦ ?_
  rw [surfaceSrnfShapeDist_mk]
  exact surfaceOrbitInf_self (distFn := fun a b ↦ surfaceL2Dist (srnf a) (srnf b))
    (fun _ _ ↦ surfaceL2Dist_nonneg _ _) (fun _ ↦ surfaceL2Dist_self _) f

/-- Symmetry of `surfaceSrnfShapeDist`. -/
theorem surfaceSrnfShapeDist_comm (x y : SurfaceShapeSpace) :
    surfaceSrnfShapeDist x y = surfaceSrnfShapeDist y x := by
  refine Quotient.inductionOn₂ x y fun f₁ f₂ ↦ ?_
  rw [surfaceSrnfShapeDist_mk, surfaceSrnfShapeDist_mk]
  exact surfaceOrbitInf_comm (distFn := fun a b ↦ surfaceL2Dist (srnf a) (srnf b))
    (fun _ _ ↦ surfaceL2Dist_comm _ _) surfaceL2Dist_srnf_reparam f₁ f₂

/-- Triangle inequality for `surfaceSrnfShapeDist` on `SurfaceShapeSpace`. -/
theorem surfaceSrnfShapeDist_triangle (x y z : SurfaceShapeSpace) :
    surfaceSrnfShapeDist x z ≤ surfaceSrnfShapeDist x y + surfaceSrnfShapeDist y z := by
  refine Quotient.inductionOn₃ x y z fun f₁ f₂ f₃ ↦ ?_
  rw [surfaceSrnfShapeDist_mk, surfaceSrnfShapeDist_mk, surfaceSrnfShapeDist_mk]
  exact surfaceOrbitInf_triangle (distFn := fun a b ↦ surfaceL2Dist (srnf a) (srnf b))
    (fun _ _ ↦ surfaceL2Dist_nonneg _ _) (fun _ _ _ ↦ surfaceL2Dist_triangle _ _ _)
    surfaceL2Dist_srnf_reparam f₁ f₂ f₃

/-- Canonical SRNF quotient `PseudoMetricSpace` structure on `SurfaceShapeSpace`. -/
instance instPseudoMetricSpaceSurfaceShapeSpace : PseudoMetricSpace SurfaceShapeSpace where
  dist := surfaceSrnfShapeDist
  dist_self := surfaceSrnfShapeDist_self
  dist_comm := surfaceSrnfShapeDist_comm
  dist_triangle := surfaceSrnfShapeDist_triangle

/-- Quotient surface `Q`-transform shape distance
`d_Q([f₁], [f₂]) = inf_{φ ∈ Diff⁺([0, 1]²)} ‖Q(f₁) - Q(f₂ ∘ φ)‖`. -/
def surfaceQShapeDist : SurfaceShapeSpace → SurfaceShapeSpace → ℝ :=
  Quotient.lift₂
    (fun f₁ f₂ ↦ sInf (Set.range fun φ : SurfaceDiffPlus ↦
      surfaceL2Dist (surfaceQTransform f₁) (surfaceQTransform (f₂.reparam φ))))
    fun _ _ _ _ ↦ surfaceOrbitInf_congr
      (distFn := fun x y ↦ surfaceL2Dist (surfaceQTransform x) (surfaceQTransform y))
      surfaceL2Dist_surfaceQTransform_reparam

@[simp, grind =]
theorem surfaceQShapeDist_mk (f₁ f₂ : SurfaceImmersion) :
    surfaceQShapeDist (Quotient.mk surfaceShapeSetoid f₁)
      (Quotient.mk surfaceShapeSetoid f₂) =
      sInf (Set.range fun φ : SurfaceDiffPlus ↦
        surfaceL2Dist (surfaceQTransform f₁) (surfaceQTransform (f₂.reparam φ))) := by
  rfl

/-- Nonnegativity of `surfaceQShapeDist`. -/
theorem surfaceQShapeDist_nonneg (x y : SurfaceShapeSpace) :
    0 ≤ surfaceQShapeDist x y := by
  refine Quotient.inductionOn₂ x y fun f₁ f₂ ↦ ?_
  rw [surfaceQShapeDist_mk]
  exact le_csInf (Set.range_nonempty _) fun _ ⟨_, h⟩ ↦ h ▸ surfaceL2Dist_nonneg _ _

@[simp, grind =]
theorem surfaceQShapeDist_self (x : SurfaceShapeSpace) :
    surfaceQShapeDist x x = 0 := by
  refine Quotient.inductionOn x fun f ↦ ?_
  rw [surfaceQShapeDist_mk]
  exact surfaceOrbitInf_self
    (distFn := fun a b ↦ surfaceL2Dist (surfaceQTransform a) (surfaceQTransform b))
    (fun _ _ ↦ surfaceL2Dist_nonneg _ _) (fun _ ↦ surfaceL2Dist_self _) f

/-- Symmetry of `surfaceQShapeDist`. -/
theorem surfaceQShapeDist_comm (x y : SurfaceShapeSpace) :
    surfaceQShapeDist x y = surfaceQShapeDist y x := by
  refine Quotient.inductionOn₂ x y fun f₁ f₂ ↦ ?_
  rw [surfaceQShapeDist_mk, surfaceQShapeDist_mk]
  exact surfaceOrbitInf_comm
    (distFn := fun a b ↦ surfaceL2Dist (surfaceQTransform a) (surfaceQTransform b))
    (fun _ _ ↦ surfaceL2Dist_comm _ _) surfaceL2Dist_surfaceQTransform_reparam f₁ f₂

/-- Triangle inequality for `surfaceQShapeDist` on `SurfaceShapeSpace`. -/
theorem surfaceQShapeDist_triangle (x y z : SurfaceShapeSpace) :
    surfaceQShapeDist x z ≤ surfaceQShapeDist x y + surfaceQShapeDist y z := by
  refine Quotient.inductionOn₃ x y z fun f₁ f₂ f₃ ↦ ?_
  rw [surfaceQShapeDist_mk, surfaceQShapeDist_mk, surfaceQShapeDist_mk]
  exact surfaceOrbitInf_triangle
    (distFn := fun a b ↦ surfaceL2Dist (surfaceQTransform a) (surfaceQTransform b))
    (fun _ _ ↦ surfaceL2Dist_nonneg _ _) (fun _ _ _ ↦ surfaceL2Dist_triangle _ _ _)
    surfaceL2Dist_surfaceQTransform_reparam f₁ f₂ f₃

/-- Type wrapper around `SurfaceShapeSpace` carrying the quotient `Q`-transform pseudometric. -/
structure SurfaceQShapeSpace where
  /-- Construct an element of `SurfaceQShapeSpace` from an unparametrized surface shape class. -/
  ofQuotient ::
  /-- Underlying element of `SurfaceShapeSpace`. -/
  toQuotient : SurfaceShapeSpace

/-- `PseudoMetricSpace` structure on `SurfaceQShapeSpace` induced by `surfaceQShapeDist`. -/
instance instPseudoMetricSpaceSurfaceQShapeSpace : PseudoMetricSpace SurfaceQShapeSpace where
  dist x y := surfaceQShapeDist x.toQuotient y.toQuotient
  dist_self x := surfaceQShapeDist_self x.toQuotient
  dist_comm x y := surfaceQShapeDist_comm x.toQuotient y.toQuotient
  dist_triangle x y z := surfaceQShapeDist_triangle x.toQuotient y.toQuotient z.toQuotient

/-- Infimum of the SRNF registration energy `surfaceSrnfEnergy f₁ f₂` equals the squared quotient
SRNF shape distance. -/
theorem sInf_surfaceSrnfEnergy_eq_sq (f₁ f₂ : SurfaceImmersion) :
    sInf (Set.range (surfaceSrnfEnergy f₁ f₂)) =
      (surfaceSrnfShapeDist (Quotient.mk surfaceShapeSetoid f₁)
        (Quotient.mk surfaceShapeSetoid f₂)) ^ 2 := by
  rw [surfaceSrnfShapeDist_mk]
  have h1 : surfaceSrnfEnergy f₁ f₂ =
      fun φ : SurfaceDiffPlus ↦ surfaceL2DistSq (srnf f₁) (srnf (f₂.reparam φ)) :=
    funext (surfaceSrnfEnergy_def f₁ f₂)
  have h2 : (fun φ : SurfaceDiffPlus ↦ surfaceL2Dist (srnf f₁) (srnf (f₂.reparam φ))) =
      fun φ ↦ Real.sqrt (surfaceL2DistSq (srnf f₁) (srnf (f₂.reparam φ))) :=
    funext fun _ ↦ surfaceL2Dist_def _ _
  rw [h1, h2]
  exact sInf_surfaceEnergy_eq_sq fun φ ↦ surfaceL2DistSq_nonneg (srnf f₁) (srnf (f₂.reparam φ))

/-- Infimum of the surface `Q`-transform registration energy `surfaceQEnergy f₁ f₂` equals the
squared quotient `Q`-transform shape distance. -/
theorem sInf_surfaceQEnergy_eq_sq (f₁ f₂ : SurfaceImmersion) :
    sInf (Set.range (surfaceQEnergy f₁ f₂)) =
      (surfaceQShapeDist (Quotient.mk surfaceShapeSetoid f₁)
        (Quotient.mk surfaceShapeSetoid f₂)) ^ 2 := by
  rw [surfaceQShapeDist_mk]
  have h1 : surfaceQEnergy f₁ f₂ =
      fun φ : SurfaceDiffPlus ↦
        surfaceL2DistSq (surfaceQTransform f₁) (surfaceQTransform (f₂.reparam φ)) :=
    funext (surfaceQEnergy_def f₁ f₂)
  have h2 : (fun φ : SurfaceDiffPlus ↦
        surfaceL2Dist (surfaceQTransform f₁) (surfaceQTransform (f₂.reparam φ))) =
      fun φ ↦ Real.sqrt
        (surfaceL2DistSq (surfaceQTransform f₁) (surfaceQTransform (f₂.reparam φ))) :=
    funext fun _ ↦ surfaceL2Dist_def _ _
  rw [h1, h2]
  exact sInf_surfaceEnergy_eq_sq fun φ ↦
    surfaceL2DistSq_nonneg (surfaceQTransform f₁) (surfaceQTransform (f₂.reparam φ))

end SurfaceMetrics

/-! ### 4. Concrete 3D Intended-Domain Witnesses -/

section ConcreteWitnesses

private def paraboloidRaw (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![p 0, p 1, p 0 ^ 2 + p 1 ^ 2]

private lemma contDiff_paraboloidRaw : ContDiff ℝ ∞ paraboloidRaw := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

/-- Smooth embedded 3D paraboloid surface `(x, y) ↦ (x, y, x² + y²)` on `unitSquareSet`,
satisfying `f_x × f_y = (-2x, -2y, 1)` and `a_f(x, y) = √(4x² + 4y² + 1) ≥ 1 > 0`. -/
def paraboloidSurface : SurfaceImmersion where
  toCompactContDiffMap := CompactContDiffMap.ofContDiff paraboloidRaw contDiff_paraboloidRaw
  areaFactor_pos p hp := by
    let sm : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)) :=
      CompactContDiffMap.ofContDiff paraboloidRaw contDiff_paraboloidRaw
    change 0 < areaFactor sm.extend p
    have hEq : EqOn sm.extend paraboloidRaw unitSquareSet :=
      fun z hz ↦ sm.extend_apply_of_mem hz
    have hcoord : ∀ j : Fin 2, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) p :=
      fun j ↦ by simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := p)
    have hfderiv : HasFDerivAt paraboloidRaw
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 3 ↦
            match i with
            | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
            | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
            | ⟨2, _⟩ => (2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
                (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp p ?_
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact hcoord 0
      · exact hcoord 1
      · have hsq : ∀ j : Fin 2, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q j ^ 2)
            ((2 * p j) • EuclideanSpace.proj (𝕜 := ℝ) j) p := fun j ↦ by
          have h := (hasDerivAt_pow 2 (p j)).hasFDerivAt.comp p (hcoord j)
          rwa [show (ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℕ) * p j ^ (2 - 1))).comp
              (EuclideanSpace.proj (𝕜 := ℝ) j) =
              (2 * p j) • EuclideanSpace.proj (𝕜 := ℝ) j by
            ext v; simp [smul_eq_mul]; ring] at h
        exact (hsq 0).add (hsq 1)
    have hfd := (hfderiv.hasFDerivWithinAt.congr hEq (hEq hp)).fderivWithin
      (uniqueDiffOn_unitSquareSet p hp)
    have hcross2 : cross3 (partialX sm.extend p) (partialY sm.extend p) 2 = 1 := by
      rw [cross3_def, partialX_def, partialY_def, hfd]
      simp [cross_apply, EuclideanSpace.single]
    rw [areaFactor_def, norm_pos_iff]
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hzero
    simp [hcross2] at h0

@[simp, grind =]
theorem paraboloidSurface_apply (x : unitSquareSet) :
    paraboloidSurface x =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x.1 0, x.1 1, x.1 0 ^ 2 + x.1 1 ^ 2] := by
  rfl

/-- The SRNF is not injective on `SurfaceImmersion` (witnessed on `paraboloidSurface` and a
nonzero translation). -/
theorem not_injective_srnf : ¬ Function.Injective srnf := by
  intro hinj
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have heq : paraboloidSurface.translate v = paraboloidSurface :=
    hinj (srnf_translate paraboloidSurface v)
  let p0 : EuclideanSpace ℝ (Fin 2) := 0
  have hp0 : p0 ∈ unitSquareSet := by
    rw [mem_unitSquareSet_iff]
    simp [p0]
  have hval := congrArg (fun f : SurfaceImmersion ↦ (f ⟨p0, hp0⟩) 0) heq
  simp [v, p0, EuclideanSpace.single] at hval

/-- Nontrivial smooth 1D orientation-preserving diffeomorphism `t ↦ t + (1 / 4) * t * (1 - t)`
of `unitIntervalSet`. -/
def bumpCurveDiff : CurveDiffPlus where
  toCompactContDiffMap :=
    CompactContDiffMap.ofContDiff (fun t : ℝ ↦ t + (1 / 4 : ℝ) * t * (1 - t)) (by fun_prop)
  map_zero := by norm_num
  map_one := by norm_num
  deriv_pos t ht := by
    let sm : CompactSmoothMap unitIntervalSet ℝ :=
      CompactContDiffMap.ofContDiff (fun s : ℝ ↦ s + (1 / 4 : ℝ) * s * (1 - s)) (by fun_prop)
    have hEq : EqOn sm.extend (fun s : ℝ ↦ s + (1 / 4 : ℝ) * s * (1 - s)) unitIntervalSet :=
      fun s hs ↦ sm.extend_apply_of_mem hs
    have hderiv : HasDerivAt (fun s : ℝ ↦ s + (1 / 4 : ℝ) * s * (1 - s))
        (5 / 4 - t / 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s + (1 / 4 : ℝ) * s * (1 - s))
          (1 + ((1 / 4 : ℝ) * 1 * (1 - t) + (1 / 4 : ℝ) * t * (0 - 1))) t :=
        (hasDerivAt_id t).add (((hasDerivAt_id t).const_mul (1 / 4 : ℝ)).mul
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)))
      rwa [show (1 + ((1 / 4 : ℝ) * 1 * (1 - t) + (1 / 4 : ℝ) * t * (0 - 1)) : ℝ) =
        5 / 4 - t / 2 by ring] at h1
    rw [((hderiv.hasDerivWithinAt).congr hEq (hEq ht)).derivWithin
      (uniqueDiffOn_unitIntervalSet t ht)]
    linarith [(mem_unitIntervalSet_iff.mp ht).2]

/-- Nontrivial smooth 2D product diffeomorphism `(x, y) ↦ (φ(x), φ(y))` in `SurfaceDiffPlus`. -/
def bumpSurfaceDiff : SurfaceDiffPlus :=
  SurfaceDiffPlus.prod bumpCurveDiff bumpCurveDiff

/-- `bumpSurfaceDiff` is distinct from the identity diffeomorphism `1 : SurfaceDiffPlus`. -/
theorem bumpSurfaceDiff_ne_one : bumpSurfaceDiff ≠ 1 := by
  intro h
  let mid : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 1 / 2]
  have hmid : mid ∈ unitSquareSet := by
    rw [mem_unitSquareSet_iff]
    simp [mid]; norm_num
  have hval := congrArg (fun φ : SurfaceDiffPlus ↦ (φ.eval ⟨mid, hmid⟩).1 0) h
  have h1 : (bumpSurfaceDiff.eval ⟨mid, hmid⟩).1 0 = 9 / 16 := by
    rw [bumpSurfaceDiff, SurfaceDiffPlus.prod_eval_zero]
    change mid 0 + (1 / 4 : ℝ) * mid 0 * (1 - mid 0) = 9 / 16
    simp [mid]; norm_num
  have h2 : ((1 : SurfaceDiffPlus).eval ⟨mid, hmid⟩).1 0 = 1 / 2 := by
    simp [mid]
  rw [h1, h2] at hval; norm_num at hval

/-- Reparametrizing `paraboloidSurface` by the non-identity `bumpSurfaceDiff` preserves its
quotient SRNF shape class at zero distance. -/
theorem surfaceSrnfShapeDist_paraboloid_reparam_bump :
    surfaceSrnfShapeDist (Quotient.mk surfaceShapeSetoid paraboloidSurface)
      (Quotient.mk surfaceShapeSetoid (paraboloidSurface.reparam bumpSurfaceDiff)) = 0 := by
  have heq : Quotient.mk surfaceShapeSetoid (paraboloidSurface.reparam bumpSurfaceDiff) =
      Quotient.mk surfaceShapeSetoid paraboloidSurface :=
    Quotient.sound ⟨bumpSurfaceDiff⁻¹, by
      rw [← SurfaceImmersion.reparam_mul, mul_inv_cancel, SurfaceImmersion.reparam_one]⟩
  rw [heq, surfaceSrnfShapeDist_self]

end ConcreteWitnesses

end Papers.arxiv_2207_11141
