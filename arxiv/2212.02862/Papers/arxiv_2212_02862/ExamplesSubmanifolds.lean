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

public import Papers.arxiv_2212_02862.ExamplesAmbient
public import Papers.arxiv_2212_02862.HypersurfaceDecomp

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2212_02862.SubmanifoldProductIdentities
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Submanifold and Hypersurface Coordinate Examples in `ℝ^4`

Faithful formalizations of `exx3`, `exx4`, `exx5`, `exx6`, and the Section 5 tangential
hypersurface example (`main.tex:327–381, 439–504, 759–822, 894–914`) for `arXiv:2212.02862`.

## Source correspondence

- `main.tex:327–381` (`exx3`): 2D invariant submanifold in `ℝ^4`.
- `main.tex:439–464` (`exx4`): `exx3` inside `exx2` (totally
  geodesic, parallel `f`/`f*`, locally product-like).
- `main.tex:465–504` (`exx5`): 3D hypersurface in `ℝ^4`, with
  `exx5_L482_disproof` and sharp repair for `D_{∂_0} ∂_3`.
- `main.tex:759–822` (`exx6`): tangential hypersurface structure on
  `exx5`.
- `main.tex:894–914`: Section 5 example on `exx6` inside `exx2`,
  with literal disproofs and sharp repairs at `L899` (`∇_{∂_1} ξ`) and `L911` (`κ(∂_2)`), plus
  instantiations of `prop:5a` and `prop:8a`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### 1. Coordinate Vector Fields on `ℝ^2` and `ℝ^3` -/

section SubmanifoldCoordFields

/-- The `i`-th standard coordinate vector field `∂_i` on `EuclideanSpace ℝ (Fin 2)`. -/
def coordField2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) x :=
  (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single i 1)

/-- Definitional unfolding of `coordField2`. -/
theorem coordField2_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordField2 i x = (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single i 1) := by
  rw [coordField2]

/-- Evaluation of `coordField2 i x` under `tangentSpaceCastModel`. -/
@[simp]
theorem tangentSpaceCastModel_coordField2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentSpaceCastModel (𝓡 2) x (coordField2 i x) = EuclideanSpace.single i 1 := by
  rw [coordField2_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Smoothness of `coordField2 i`. -/
theorem contMDiff_coordField2 (i : Fin 2) : CMDiff ∞ (T% (coordField2 i)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

/-- Pointwise differentiability of `coordField2 i`. -/
theorem mdifferentiableAt_coordField2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    MDiffAt (T% (coordField2 i)) x := (contMDiff_coordField2 i x).mdifferentiableAt (by simp)

/-- The `i`-th standard coordinate vector field `∂_i` on `EuclideanSpace ℝ (Fin 3)`. -/
def coordField3 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : TangentSpace (𝓡 3) x :=
  (tangentSpaceCastModel (𝓡 3) x).symm (EuclideanSpace.single i 1)

/-- Definitional unfolding of `coordField3`. -/
theorem coordField3_def (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordField3 i x = (tangentSpaceCastModel (𝓡 3) x).symm (EuclideanSpace.single i 1) := by
  rw [coordField3]

/-- Evaluation of `coordField3 i x` under `tangentSpaceCastModel`. -/
@[simp]
theorem tangentSpaceCastModel_coordField3 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    tangentSpaceCastModel (𝓡 3) x (coordField3 i x) = EuclideanSpace.single i 1 := by
  rw [coordField3_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Smoothness of `coordField3 i`. -/
theorem contMDiff_coordField3 (i : Fin 3) : CMDiff ∞ (T% (coordField3 i)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

/-- Pointwise differentiability of `coordField3 i`. -/
theorem mdifferentiableAt_coordField3 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    MDiffAt (T% (coordField3 i)) x := (contMDiff_coordField3 i x).mdifferentiableAt (by simp)

private theorem single_val {n : ℕ} (i j : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
  simp [EuclideanSpace.single]

end SubmanifoldCoordFields

/-! ### 2. Example 3: 2D Invariant Submanifold in `ℝ^4` (`exx3`) -/

section Example3

private def immEx3Lin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 2 1)

private def immEx3Const (c₂ c₄ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  c₂ • EuclideanSpace.single 1 1 + c₄ • EuclideanSpace.single 3 1

/-- Smooth immersion `ι₃(u₀, u₁) = (u₀, c₂, u₁, c₄)` from `ℝ^2` into `ℝ^4` (`exx3`,
`main.tex:329`). -/
def immEx3 (c₂ c₄ : ℝ) : C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); 𝓡 4, EuclideanSpace ℝ (Fin 4)⟯ :=
  ⟨fun u ↦ immEx3Lin u + immEx3Const c₂ c₄, (immEx3Lin.contDiff.add contDiff_const).contMDiff⟩

/-- Coordinate evaluation of `immEx3`. -/
@[simp]
theorem immEx3_coord (c₂ c₄ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    immEx3 c₂ c₄ u 0 = u 0 ∧ immEx3 c₂ c₄ u 1 = c₂ ∧
      immEx3 c₂ c₄ u 2 = u 1 ∧ immEx3 c₂ c₄ u 3 = c₄ := by
  simp [immEx3, immEx3Lin, immEx3Const, EuclideanSpace.single]

/-- Differential of `immEx3` in coordinates. -/
@[simp]
theorem mfderiv_immEx3 (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : TangentSpace (𝓡 2) x) :
    tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x)
        (mfderiv (𝓡 2) (𝓡 4) (immEx3 c₂ c₄) x u) =
      tangentSpaceCastModel (𝓡 2) x u 0 • EuclideanSpace.single 0 1 +
        tangentSpaceCastModel (𝓡 2) x u 1 • EuclideanSpace.single 2 1 := by
  have hfd : fderiv ℝ (immEx3 c₂ c₄) x = immEx3Lin :=
    (immEx3Lin.hasFDerivAt.add_const (immEx3Const c₂ c₄)).fderiv
  rw [mfderiv_eq_fderiv, hfd]
  change (tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x))
      ((tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x)).symm
        (immEx3Lin (tangentSpaceCastModel (𝓡 2) x u))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]; simp [immEx3Lin]

/-- Pushforward of `coordField2 0` under `immEx3` is `coordField4 0`. -/
@[simp]
theorem mfderiv_immEx3_coordField2_zero (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 4) (immEx3 c₂ c₄) x (coordField2 0 x) =
      coordField4 0 (immEx3 c₂ c₄ x) := by
  apply (tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x)).injective; simp [EuclideanSpace.single]

/-- Pushforward of `coordField2 1` under `immEx3` is `coordField4 2`. -/
@[simp]
theorem mfderiv_immEx3_coordField2_one (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 4) (immEx3 c₂ c₄) x (coordField2 1 x) =
      coordField4 2 (immEx3 c₂ c₄ x) := by
  apply (tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x)).injective; simp [EuclideanSpace.single]

/-- `immEx3 c₂ c₄` has injective differential at every point. -/
theorem hinj_immEx3 (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 4) (immEx3 c₂ c₄) x) := by
  intro u v huv
  have h := congrArg (tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x)) huv
  rw [mfderiv_immEx3, mfderiv_immEx3] at h
  apply (tangentSpaceCastModel (𝓡 2) x).injective
  ext i; fin_cases i
  · simpa [EuclideanSpace.single] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h
  · simpa [EuclideanSpace.single] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) h

/-- Induced Riemannian metric `g` on `ℝ^2` along `immEx3` (`main.tex:332–337`). -/
def gEx3 (c₂ c₄ : ℝ) :
    ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
  inducedMetric gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄)

/-- Matrix entries of `gEx3`: `diag(1 + exp(-u₀ + u₁), exp(-u₀ + u₁))` (`main.tex:332–337`). -/
theorem gEx3_coord_entries (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (gEx3 c₂ c₄).inner x (coordField2 0 x) (coordField2 0 x) = 1 + Real.exp (-x 0 + x 1) ∧
      (gEx3 c₂ c₄).inner x (coordField2 0 x) (coordField2 1 x) = 0 ∧
      (gEx3 c₂ c₄).inner x (coordField2 1 x) (coordField2 0 x) = 0 ∧
      (gEx3 c₂ c₄).inner x (coordField2 1 x) (coordField2 1 x) = Real.exp (-x 0 + x 1) := by
  simp only [gEx3, inducedMetric_inner, mfderiv_immEx3_coordField2_zero,
    mfderiv_immEx3_coordField2_one]
  refine ⟨by rw [gEx1_inner_coordField4_zero]; simp, gEx1_inner_coordField4_ne (by decide) _,
    gEx1_inner_coordField4_ne (by decide) _, by rw [gEx1_inner_coordField4_two]; simp⟩

private theorem tanProj_immEx3 (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (w : TangentSpace (𝓡 4) (immEx3 c₂ c₄ x)) :
    tanProj gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) x w =
      tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x) w 0 • coordField2 0 x +
        tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x) w 2 • coordField2 1 x := by
  let w' := tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x) w
  let rhs : TangentSpace (𝓡 2) x := w' 0 • coordField2 0 x + w' 2 • coordField2 1 x
  rw [← sub_eq_zero]
  refine ((inducedMetric gEx1 (immEx3 c₂ c₄)
    (hinj_immEx3 c₂ c₄)).toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
  change ((inducedMetric gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄)).toNondegenerateMetric x) u
    (tanProj gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) x w - rhs) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub,
    inner_inducedMetric_tanProj_right, inducedMetric_inner]
  simp only [rhs, gEx1_inner, mfderiv_immEx3, map_add, map_smul, tangentSpaceCastModel_coordField2,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_val, Fin.reduceEq,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- `coordField4 1` and `coordField4 3` are normal to `immEx3` (`main.tex:441`). -/
theorem isNormalVector_immEx3_one_three (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsNormalVector gEx1 (immEx3 c₂ c₄) x (coordField4 1 (immEx3 c₂ c₄ x)) ∧
      IsNormalVector gEx1 (immEx3 c₂ c₄) x (coordField4 3 (immEx3 c₂ c₄ x)) := by
  rw [isNormalVector_iff_tanProj_eq_zero _ _ (hinj_immEx3 c₂ c₄),
    isNormalVector_iff_tanProj_eq_zero _ _ (hinj_immEx3 c₂ c₄)]
  simp [tanProj_immEx3]

private theorem normalProj_immEx3 (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (w : TangentSpace (𝓡 4) (immEx3 c₂ c₄ x)) :
    normalProj gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) x w =
      tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x) w 1 • coordField4 1 (immEx3 c₂ c₄ x) +
        tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x) w 3 • coordField4 3 (immEx3 c₂ c₄ x) := by
  rw [normalProj_apply, tanProj_immEx3, map_add, map_smul, map_smul,
    mfderiv_immEx3_coordField2_zero, mfderiv_immEx3_coordField2_one]
  apply (tangentSpaceCastModel (𝓡 4) (immEx3 c₂ c₄ x)).injective
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Values of `submF`, `submH`, `submT`, and `submS` for `exx3` (`main.tex:341–356`). -/
theorem exx3_decomp (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    submF gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1 x (coordField2 0 x) = coordField2 1 x ∧
      submF gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1 x (coordField2 1 x) =
        coordField2 0 x ∧
      submH gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1 x = 0 ∧
      submT gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1 x (coordField4 1 (immEx3 c₂ c₄ x)) =
        0 ∧
      submT gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1 x (coordField4 3 (immEx3 c₂ c₄ x)) =
        0 ∧
      submS gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1 x (coordField4 1 (immEx3 c₂ c₄ x)) =
        coordField4 3 (immEx3 c₂ c₄ x) ∧
      submS gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1 x (coordField4 3 (immEx3 c₂ c₄ x)) =
        coordField4 1 (immEx3 c₂ c₄ x) := by
  have hH : submH gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1 x = 0 := by
    ext u; rw [zero_apply, submH_apply, normalProj_immEx3]; simp [EuclideanSpace.single]
  refine ⟨?_, ?_, hH, ?_, ?_, ?_, ?_⟩ <;>
    simp [submF_apply, submT_apply, submS_apply, tanProj_immEx3, normalProj_immEx3,
      EuclideanSpace.single]

/-- Dual values `submF*`, `submH*`, `submT*`, and `submS*` for `exx3` (`main.tex:361–378`). -/
theorem exx3_decomp_dual (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    submF gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual x (coordField2 0 x) =
        (1 + Real.exp (x 0 - x 1)) • coordField2 1 x ∧
      submF gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual x (coordField2 1 x) =
        (1 + Real.exp (x 0 - x 1))⁻¹ • coordField2 0 x ∧
      submH gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual x = 0 ∧
      submT gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual x
        (coordField4 1 (immEx3 c₂ c₄ x)) = 0 ∧
      submT gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual x
        (coordField4 3 (immEx3 c₂ c₄ x)) = 0 ∧
      submS gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual x
        (coordField4 1 (immEx3 c₂ c₄ x)) = coordField4 3 (immEx3 c₂ c₄ x) ∧
      submS gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual x
        (coordField4 3 (immEx3 c₂ c₄ x)) = coordField4 1 (immEx3 c₂ c₄ x) := by
  have hH : submH gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual x = 0 := by
    ext u; rw [zero_apply, submH_apply, normalProj_immEx3]; simp [EuclideanSpace.single]
  refine ⟨?_, ?_, hH, ?_, ?_, ?_, ?_⟩ <;>
    simp [submF_apply, submT_apply, submS_apply, tanProj_immEx3, normalProj_immEx3,
      EuclideanSpace.single]

/-- `exx3` is `F`-invariant in `(ℝ^4, gEx1, SEx1)` (`main.tex:380`). -/
theorem isFInvariant_exx3 (c₂ c₄ : ℝ) : IsFInvariant gEx1 (immEx3 c₂ c₄) SEx1 :=
  (isFInvariant_iff_submH_eq_zero gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1).mpr fun x ↦
    (exx3_decomp c₂ c₄ x).2.2.1

/-- `exx3` is `F*`-invariant in `(ℝ^4, gEx1, SEx1.dual)` (`main.tex:380`). -/
theorem isFInvariant_exx3_dual (c₂ c₄ : ℝ) : IsFInvariant gEx1 (immEx3 c₂ c₄) SEx1.dual :=
  (isFInvariant_iff_submH_eq_zero gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual).mpr fun x ↦
    (exx3_decomp_dual c₂ c₄ x).2.2.1

/-- Induced almost product-like Riemannian structure `(ℝ^2, gEx3, f, f*)` of `exx3`
(`main.tex:380`). -/
def SEx3 (c₂ c₄ : ℝ) : AlmostProductLikeStructure (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (gEx3 c₂ c₄) :=
  submF_almostProductLikeStructure gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1
    (Or.inl (isFInvariant_exx3 c₂ c₄))

/-- Definitional evaluation of `(SEx3 c₂ c₄).F`. -/
@[simp]
theorem SEx3_F (c₂ c₄ : ℝ) :
    (SEx3 c₂ c₄).F = submF gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1 :=
  submF_almostProductLikeStructure_F gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1
    (Or.inl (isFInvariant_exx3 c₂ c₄))

/-- Definitional evaluation of `(SEx3 c₂ c₄).FStar`. -/
@[simp]
theorem SEx3_FStar (c₂ c₄ : ℝ) :
    (SEx3 c₂ c₄).FStar = submF gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1.dual :=
  submF_almostProductLikeStructure_FStar gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1
    (Or.inl (isFInvariant_exx3 c₂ c₄))

/-- `(ℝ^2, gEx3, f)` is an almost product-like Riemannian manifold (`main.tex:380`). -/
theorem isAlmostProductLike_exx3 (c₂ c₄ : ℝ) :
    IsAlmostProductLike (gEx3 c₂ c₄) (SEx3 c₂ c₄).F (SEx3 c₂ c₄).FStar := by
  rw [SEx3_F, SEx3_FStar]
  exact thm_1_forward gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) SEx1
    (Or.inl (isFInvariant_exx3 c₂ c₄))

/-- Non-triviality `f ≠ ±I` of `(ℝ^2, gEx3, f)`. -/
theorem SEx3_isPointwiseNontrivial (c₂ c₄ : ℝ) : (SEx3 c₂ c₄).IsPointwiseNontrivial := by
  rw [AlmostProductLikeStructure.isPointwiseNontrivial_iff]
  intro x
  constructor <;> intro h <;>
    have h0 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 2) x w 0)
      (congr($h (coordField2 0 x))) <;>
    simp [(exx3_decomp c₂ c₄ x).1, EuclideanSpace.single] at h0

/-- Global non-triviality `SEx3.IsNontrivial`. -/
theorem SEx3_isNontrivial (c₂ c₄ : ℝ) : (SEx3 c₂ c₄).IsNontrivial := by
  have h := (AlmostProductLikeStructure.isPointwiseNontrivial_iff (SEx3 c₂ c₄)).mp
    (SEx3_isPointwiseNontrivial c₂ c₄) 0
  exact (AlmostProductLikeStructure.isNontrivial_iff (SEx3 c₂ c₄)).mpr ⟨⟨0, h.1⟩, ⟨0, h.2⟩⟩

end Example3

/-! ### 3. Example 4: `exx3` as a Statistical Submanifold of `exx2` (`exx4`) -/

section Example4

private theorem mdifferentiableAt_pullback_coordField4
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ModelWithCorners ℝ E E} (ι : C^∞⟮I, E; 𝓡 4, EuclideanSpace ℝ (Fin 4)⟯)
    (m : Fin 4) (x : E) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (fun y : E ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4))
        (E := (ι : _ → _) *ᵖ (TangentSpace (𝓡 4) : _ → Type _)) y
        (coordField4 m (ι y))) x :=
  (mdifferentiableAt_section (IB := I) (F := EuclideanSpace ℝ (Fin 4))
    (E := (ι : _ → _) *ᵖ (TangentSpace (𝓡 4) : _ → Type _)) (s := fun y ↦ coordField4 m (ι y))).2
    (((mdifferentiableAt_section (IB := 𝓡 4) (F := EuclideanSpace ℝ (Fin 4))
      (s := coordField4 m)).mp (mdifferentiableAt_coordField4 m (ι x))).comp
      x (ι.contMDiff.mdifferentiable (by simp) x))

private theorem coordField2_decomp (x : EuclideanSpace ℝ (Fin 2)) (u : TangentSpace (𝓡 2) x) :
    u = tangentSpaceCastModel (𝓡 2) x u 0 • coordField2 0 x +
      tangentSpaceCastModel (𝓡 2) x u 1 • coordField2 1 x := by
  apply (tangentSpaceCastModel (𝓡 2) x).injective
  ext k; fin_cases k <;> simp [EuclideanSpace.single]

private theorem tanProj_immEx3_coordField4 (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (k : Fin 4) :
    tanProj gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) x (coordField4 k (immEx3 c₂ c₄ x)) =
      match k with | 0 => coordField2 0 x | 1 => 0 | 2 => coordField2 1 x | 3 => 0 := by
  fin_cases k <;> simp [tanProj_immEx3, EuclideanSpace.single]

private theorem normalProj_immEx3_coordField4 (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (k : Fin 4) :
    normalProj gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) x (coordField4 k (immEx3 c₂ c₄ x)) =
      match k with
      | 0 | 2 => 0 | 1 => coordField4 1 (immEx3 c₂ c₄ x)
      | 3 => coordField4 3 (immEx3 c₂ c₄ x) := by
  fin_cases k <;> simp [normalProj_immEx3, EuclideanSpace.single]

private def immEx3Idx : Fin 2 → Fin 4 | 0 => 0 | 1 => 2

private theorem mfderiv_immEx3_coordField2 (c₂ c₄ : ℝ) (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 4) (immEx3 c₂ c₄) x (coordField2 j x) =
      coordField4 (immEx3Idx j) (immEx3 c₂ c₄ x) := by
  fin_cases j <;> simp [immEx3Idx]

private theorem pullback_immEx3_coordField2 (c₂ c₄ : ℝ) (j : Fin 2) :
    (fun y ↦ (mfderiv (𝓡 2) (𝓡 4) (immEx3 c₂ c₄) y (coordField2 j y) :
      ((immEx3 c₂ c₄ : _ → _) *ᵖ (TangentSpace (𝓡 4) : _ → Type _)) y)) =
      fun y ↦ coordField4 (immEx3Idx j) (immEx3 c₂ c₄ y) :=
  funext fun y ↦ mfderiv_immEx3_coordField2 c₂ c₄ j y

private theorem inducedCov_immEx3_coordField2 (c₂ c₄ : ℝ)
    (covN : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y))
    (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covN (coordField2 j) x (coordField2 i x) =
      tanProj gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) x
        (covN (coordField4 (immEx3Idx j)) (immEx3 c₂ c₄ x)
          (coordField4 (immEx3Idx i) (immEx3 c₂ c₄ x))) := by
  rw [inducedCov_apply, pullback_immEx3_coordField2,
    CovariantDerivative.pullback_comp_apply covN (immEx3 c₂ c₄)
      ((immEx3 c₂ c₄).contMDiff.mdifferentiable (by simp) x)
      (mdifferentiableAt_coordField4 (immEx3Idx j) _) (coordField2 i x),
    mfderiv_immEx3_coordField2]

private theorem secondFundForm_immEx3_coordField2 (c₂ c₄ : ℝ)
    (covN : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y))
    (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    secondFundForm gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covN x (coordField2 i x)
        (coordField2 j x) =
      normalProj gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) x
        (covN (coordField4 (immEx3Idx j)) (immEx3 c₂ c₄ x)
          (coordField4 (immEx3Idx i) (immEx3 c₂ c₄ x))) := by
  rw [secondFundForm_apply_eq gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covN
      (mdifferentiableAt_coordField2 j x) (coordField2 i x), pullback_immEx3_coordField2,
    CovariantDerivative.pullback_comp_apply covN (immEx3 c₂ c₄)
      ((immEx3 c₂ c₄).contMDiff.mdifferentiable (by simp) x)
      (mdifferentiableAt_coordField4 (immEx3Idx j) _) (coordField2 i x),
    mfderiv_immEx3_coordField2]

private theorem shapeOp_immEx3_normal (c₂ c₄ : ℝ)
    (covN : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y)) {m : Fin 4}
    (hm : ∀ y, IsNormalVector gEx1 (immEx3 c₂ c₄) y (coordField4 m (immEx3 c₂ c₄ y)))
    (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeOp gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covN x
        (coordField4 m (immEx3 c₂ c₄ x)) (coordField2 i x) =
      -tanProj gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) x
        (covN (coordField4 m) (immEx3 c₂ c₄ x) (coordField4 (immEx3Idx i) (immEx3 c₂ c₄ x))) := by
  have h := tanProj_pullback_normal_eq_neg_shapeOp gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covN
    (mdifferentiableAt_pullback_coordField4 (immEx3 c₂ c₄) m x) (.of_forall hm) (coordField2 i x)
  rw [CovariantDerivative.pullback_comp_apply covN (immEx3 c₂ c₄)
      ((immEx3 c₂ c₄).contMDiff.mdifferentiable (by simp) x)
      (mdifferentiableAt_coordField4 m _) (coordField2 i x),
    mfderiv_immEx3_coordField2] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private theorem normalCov_immEx3_normal (c₂ c₄ : ℝ)
    (covN : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y))
    (m : Fin 4) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    normalCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covN
        (fun y ↦ coordField4 m (immEx3 c₂ c₄ y)) x (coordField2 i x) =
      normalProj gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) x
        (covN (coordField4 m) (immEx3 c₂ c₄ x) (coordField4 (immEx3Idx i) (immEx3 c₂ c₄ x))) := by
  rw [normalCov_apply, CovariantDerivative.pullback_comp_apply covN (immEx3 c₂ c₄)
    ((immEx3 c₂ c₄).contMDiff.mdifferentiable (by simp) x)
    (mdifferentiableAt_coordField4 m _) (coordField2 i x), mfderiv_immEx3_coordField2]

/-- Induced connection `∇` and vanishing second fundamental form `σ = 0` on `exx4`
(`main.tex:443`). -/
theorem exx4_inducedCov_and_secondFundForm (c₂ c₄ : ℝ) (i j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2 (coordField2 j) x (coordField2 i x) =
        Real.exp (-x 0 + x 1) • (coordField2 0 x + coordField2 1 x) ∧
      secondFundForm gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2 x
        (coordField2 i x) (coordField2 j x) = 0 := by
  have hc := covEx2_coordField4_00_02_20_22 (immEx3 c₂ c₄ x)
  rw [inducedCov_immEx3_coordField2, secondFundForm_immEx3_coordField2]
  fin_cases i <;> fin_cases j <;>
    simp [immEx3Idx, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
      tanProj_immEx3_coordField4, normalProj_immEx3_coordField4]

/-- Shape operator `A = 0` and normal connection `D` on `exx4` (`main.tex:444–447`). -/
theorem exx4_shapeOp_and_normalCov (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeOp gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2 x
        (coordField4 1 (immEx3 c₂ c₄ x)) = 0 ∧
      shapeOp gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2 x
        (coordField4 3 (immEx3 c₂ c₄ x)) = 0 ∧
      normalCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2
          (fun y ↦ coordField4 1 (immEx3 c₂ c₄ y)) x (coordField2 0 x) =
        -Real.exp (-x 0 + x 1) • coordField4 1 (immEx3 c₂ c₄ x) -
          (1 + Real.exp (-x 0 + x 1)) • coordField4 3 (immEx3 c₂ c₄ x) ∧
      normalCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2
          (fun y ↦ coordField4 3 (immEx3 c₂ c₄ y)) x (coordField2 1 x) =
        -Real.exp (-x 0 + x 1) • coordField4 1 (immEx3 c₂ c₄ x) -
          (1 + Real.exp (-x 0 + x 1)) • coordField4 3 (immEx3 c₂ c₄ x) ∧
      normalCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2
          (fun y ↦ coordField4 3 (immEx3 c₂ c₄ y)) x (coordField2 0 x) =
        -(1 + Real.exp (-x 0 + x 1)) • coordField4 1 (immEx3 c₂ c₄ x) -
          Real.exp (-x 0 + x 1) • coordField4 3 (immEx3 c₂ c₄ x) ∧
      normalCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2
          (fun y ↦ coordField4 1 (immEx3 c₂ c₄ y)) x (coordField2 1 x) =
        -(1 + Real.exp (-x 0 + x 1)) • coordField4 1 (immEx3 c₂ c₄ x) -
          Real.exp (-x 0 + x 1) • coordField4 3 (immEx3 c₂ c₄ x) := by
  have hn1 (y) := (isNormalVector_immEx3_one_three c₂ c₄ y).1
  have hn3 (y) := (isNormalVector_immEx3_one_three c₂ c₄ y).2
  have h1 := covEx2_coordField4_01_10_23_32 (immEx3 c₂ c₄ x)
  have h2 := covEx2_coordField4_03_30_12_21 (immEx3 c₂ c₄ x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext u; rw [coordField2_decomp x u, map_add, map_smul, map_smul,
      shapeOp_immEx3_normal c₂ c₄ covEx2 hn1 0 x, shapeOp_immEx3_normal c₂ c₄ covEx2 hn1 1 x]
    simp [immEx3Idx, h1.1, h2.2.2.2, tanProj_immEx3_coordField4]
  · ext u; rw [coordField2_decomp x u, map_add, map_smul, map_smul,
      shapeOp_immEx3_normal c₂ c₄ covEx2 hn3 0 x, shapeOp_immEx3_normal c₂ c₄ covEx2 hn3 1 x]
    simp [immEx3Idx, h2.1, h1.2.2.1, tanProj_immEx3_coordField4]
  all_goals
    rw [normalCov_immEx3_normal]
    simp only [immEx3Idx, h1.1, h1.2.2.1, h2.1, h2.2.2.2, normalProj_immEx3_coordField4,
      map_sub, map_smul, immEx3_coord]

/-- Dual induced connection `∇*` and vanishing `σ* = 0` on `exx4` (`main.tex:451–456`). -/
theorem exx4_inducedCov_dual_and_secondFundForm_dual (c₂ c₄ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual (coordField2 0) x
        (coordField2 0 x) =
        (-(Real.exp (-x 0 + x 1) * (2 + Real.exp (-x 0 + x 1)) /
          (1 + Real.exp (-x 0 + x 1)))) • coordField2 0 x -
          (1 + Real.exp (-x 0 + x 1)) • coordField2 1 x ∧
      inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual (coordField2 1) x
        (coordField2 0 x) =
        (-(Real.exp (-2 * (x 0 - x 1)) / (1 + Real.exp (-x 0 + x 1)))) • coordField2 0 x -
          (1 + Real.exp (-x 0 + x 1)) • coordField2 1 x ∧
      inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual (coordField2 0) x
        (coordField2 1 x) =
        (-(Real.exp (-2 * (x 0 - x 1)) / (1 + Real.exp (-x 0 + x 1)))) • coordField2 0 x -
          (1 + Real.exp (-x 0 + x 1)) • coordField2 1 x ∧
      inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual (coordField2 1) x
        (coordField2 1 x) =
        (-(Real.exp (-2 * (x 0 - x 1)) / (1 + Real.exp (-x 0 + x 1)))) • coordField2 0 x +
          (1 - Real.exp (-x 0 + x 1)) • coordField2 1 x ∧
      (∀ i j : Fin 2, secondFundForm gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual x
        (coordField2 i x) (coordField2 j x) = 0) := by
  have h00 := covEx2Dual_coordField4_00 (immEx3 c₂ c₄ x)
  have h02 := covEx2Dual_coordField4_02_20 (immEx3 c₂ c₄ x)
  have h22 := covEx2Dual_coordField4_22 (immEx3 c₂ c₄ x)
  refine ⟨?_, ?_, ?_, ?_, fun i j ↦ ?_⟩
  · rw [inducedCov_immEx3_coordField2]; simp [immEx3Idx, h00, tanProj_immEx3_coordField4]
  · rw [inducedCov_immEx3_coordField2]; simp [immEx3Idx, h02.1, tanProj_immEx3_coordField4]
  · rw [inducedCov_immEx3_coordField2]; simp [immEx3Idx, h02.2, tanProj_immEx3_coordField4]
  · rw [inducedCov_immEx3_coordField2]; simp [immEx3Idx, h22, tanProj_immEx3_coordField4]
  · rw [secondFundForm_immEx3_coordField2]
    fin_cases i <;> fin_cases j <;>
      simp [immEx3Idx, h00, h02.1, h02.2, h22, normalProj_immEx3_coordField4]

/-- Dual shape operator `A* = 0` and dual normal connection `D*` on `exx4` (`main.tex:457–460`).
-/
theorem exx4_shapeOp_dual_and_normalCov_dual (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeOp gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual x
        (coordField4 1 (immEx3 c₂ c₄ x)) = 0 ∧
      shapeOp gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual x
        (coordField4 3 (immEx3 c₂ c₄ x)) = 0 ∧
      normalCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual
          (fun y ↦ coordField4 1 (immEx3 c₂ c₄ y)) x (coordField2 0 x) =
        (1 + Real.exp (-x 0 + x 1)) •
          (coordField4 1 (immEx3 c₂ c₄ x) + coordField4 3 (immEx3 c₂ c₄ x)) ∧
      normalCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual
          (fun y ↦ coordField4 3 (immEx3 c₂ c₄ y)) x (coordField2 0 x) =
        (1 + Real.exp (-x 0 + x 1)) •
          (coordField4 1 (immEx3 c₂ c₄ x) + coordField4 3 (immEx3 c₂ c₄ x)) ∧
      normalCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual
          (fun y ↦ coordField4 1 (immEx3 c₂ c₄ y)) x (coordField2 1 x) =
        Real.exp (-x 0 + x 1) •
          (coordField4 1 (immEx3 c₂ c₄ x) + coordField4 3 (immEx3 c₂ c₄ x)) ∧
      normalCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual
          (fun y ↦ coordField4 3 (immEx3 c₂ c₄ y)) x (coordField2 1 x) =
        Real.exp (-x 0 + x 1) •
          (coordField4 1 (immEx3 c₂ c₄ x) + coordField4 3 (immEx3 c₂ c₄ x)) := by
  have hn1 (y) := (isNormalVector_immEx3_one_three c₂ c₄ y).1
  have hn3 (y) := (isNormalVector_immEx3_one_three c₂ c₄ y).2
  have h1 := covEx2Dual_coordField4_01_10_03_30 (immEx3 c₂ c₄ x)
  have h2 := covEx2Dual_coordField4_12_21_23_32 (immEx3 c₂ c₄ x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext u; rw [coordField2_decomp x u, map_add, map_smul, map_smul,
      shapeOp_immEx3_normal c₂ c₄ covEx2Dual hn1 0 x,
      shapeOp_immEx3_normal c₂ c₄ covEx2Dual hn1 1 x]
    simp [immEx3Idx, h1.1, h2.2.1, tanProj_immEx3_coordField4]
  · ext u; rw [coordField2_decomp x u, map_add, map_smul, map_smul,
      shapeOp_immEx3_normal c₂ c₄ covEx2Dual hn3 0 x,
      shapeOp_immEx3_normal c₂ c₄ covEx2Dual hn3 1 x]
    simp [immEx3Idx, h1.2.2.1, h2.2.2.1, tanProj_immEx3_coordField4]
  all_goals
    rw [normalCov_immEx3_normal]
    simp only [immEx3Idx, h1.1, h1.2.2.1, h2.2.1, h2.2.2.1, normalProj_immEx3_coordField4,
      map_add, map_smul, immEx3_coord]

/-- `exx4` is totally geodesic with respect to both `covEx2` and `covEx2Dual` (`main.tex:461`).
-/
theorem exx4_isTotallyGeodesic (c₂ c₄ : ℝ) :
    IsTotallyGeodesic gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2 ∧
      IsTotallyGeodesic gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual := by
  rw [isTotallyGeodesic_iff, isTotallyGeodesic_iff]
  constructor <;> intro x <;> ext u v <;> rw [coordField2_decomp x u, coordField2_decomp x v]
  · have h1 (i j : Fin 2) := (exx4_inducedCov_and_secondFundForm c₂ c₄ i j x).2; simp [h1]
  · simp [(exx4_inducedCov_dual_and_secondFundForm_dual c₂ c₄ x).2.2.2.2]

/-- Parallelism `∇ f = 0` and `∇* f* = 0` on `exx4` (`main.tex:462`). -/
theorem exx4_covDerivF_eq_zero (c₂ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    covDerivF gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2 SEx1 x = 0 ∧
      covDerivF gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual SEx1.dual x = 0 := by
  have hpar : covDerivF gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2 SEx1 x = 0 := by
    ext u v
    have h7 := lemma_7_1 gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2 SEx1
      isLocallyProductLike_exx2 x u v
    rw [(exx3_decomp c₂ c₄ x).2.2.1, zero_apply, map_zero, zero_apply,
      ((isTotallyGeodesic_iff _ _ _ _).mp (exx4_isTotallyGeodesic c₂ c₄).1 x),
      zero_apply, zero_apply, map_zero, sub_zero, sub_zero] at h7
    exact h7
  refine ⟨hpar, ?_⟩
  rw [covEx2Dual_def, ← lemma_6_covDerivF_eq_zero_at_iff_dual]; exact hpar

/-- `(ℝ^2, gEx3, f, ∇)` and `(ℝ^2, gEx3, f*, ∇*)` are locally product-like statistical manifolds
(`main.tex:462–463`). -/
theorem exx4_isLocallyProductLike (c₂ c₄ : ℝ) :
    IsLocallyProductLike (SEx3 c₂ c₄)
        (inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2) ∧
      IsLocallyProductLike (SEx3 c₂ c₄).dual
        (inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual) := by
  have hloc : IsLocallyProductLike (SEx3 c₂ c₄)
      (inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2) := by
    rw [isLocallyProductLike_iff]
    refine ⟨isStatisticalConnection_inducedCov _ _ _ isStatisticalConnection_covEx2,
      fun Y x v hY ↦ ?_⟩
    rw [SEx3_F]
    have h0 := congr($((exx4_covDerivF_eq_zero c₂ c₄ x).1) v (Y x))
    rw [covDerivF_apply gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2 SEx1 hY v,
      zero_apply, zero_apply] at h0
    exact sub_eq_zero.mp h0
  refine ⟨hloc, ?_⟩
  have hd := (lemma_2_locallyProductLike_iff_dual (SEx3 c₂ c₄)
    (inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2)).mp hloc
  have hconv : (gEx3 c₂ c₄).toNondegenerateMetric.conjugateConnection
      (inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2) =
      inducedCov gEx1 (immEx3 c₂ c₄) (hinj_immEx3 c₂ c₄) covEx2Dual := by
    rw [covEx2Dual_def, inducedCov_conjugateConnection]; rfl
  rwa [hconv] at hd

end Example4

/-! ### 4. Example 5: 3D Statistical Hypersurface in `ℝ^4` (`exx5`) -/

section Example5

private def immEx5Lin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 2 1)

private def immEx5Const (c₄ : ℝ) : EuclideanSpace ℝ (Fin 4) := c₄ • EuclideanSpace.single 3 1

/-- Smooth immersion `ι₅(u₀, u₁, u₂) = (u₀, u₁, u₂, c₄)` from `ℝ^3` into `ℝ^4` (`exx5`,
`main.tex:467`). -/
def immEx5 (c₄ : ℝ) : C^∞⟮𝓡 3, EuclideanSpace ℝ (Fin 3); 𝓡 4, EuclideanSpace ℝ (Fin 4)⟯ :=
  ⟨fun u ↦ immEx5Lin u + immEx5Const c₄, (immEx5Lin.contDiff.add contDiff_const).contMDiff⟩

/-- Coordinate evaluation of `immEx5`. -/
@[simp]
theorem immEx5_coord (c₄ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    immEx5 c₄ u 0 = u 0 ∧ immEx5 c₄ u 1 = u 1 ∧
      immEx5 c₄ u 2 = u 2 ∧ immEx5 c₄ u 3 = c₄ := by
  simp [immEx5, immEx5Lin, immEx5Const, EuclideanSpace.single]

/-- Differential of `immEx5` in coordinates. -/
@[simp]
theorem mfderiv_immEx5 (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace (𝓡 3) x) :
    tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x)
        (mfderiv (𝓡 3) (𝓡 4) (immEx5 c₄) x u) =
      tangentSpaceCastModel (𝓡 3) x u 0 • EuclideanSpace.single 0 1 +
        tangentSpaceCastModel (𝓡 3) x u 1 • EuclideanSpace.single 1 1 +
        tangentSpaceCastModel (𝓡 3) x u 2 • EuclideanSpace.single 2 1 := by
  have hfd : fderiv ℝ (immEx5 c₄) x = immEx5Lin :=
    (immEx5Lin.hasFDerivAt.add_const (immEx5Const c₄)).fderiv
  rw [mfderiv_eq_fderiv, hfd]
  change (tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x))
      ((tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x)).symm
        (immEx5Lin (tangentSpaceCastModel (𝓡 3) x u))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]; simp [immEx5Lin]

/-- Pushforward of `coordField3 0` under `immEx5` is `coordField4 0`. -/
@[simp]
theorem mfderiv_immEx5_coordField3_zero (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 4) (immEx5 c₄) x (coordField3 0 x) =
      coordField4 0 (immEx5 c₄ x) := by
  apply (tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x)).injective; simp [EuclideanSpace.single]

/-- Pushforward of `coordField3 1` under `immEx5` is `coordField4 1`. -/
@[simp]
theorem mfderiv_immEx5_coordField3_one (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 4) (immEx5 c₄) x (coordField3 1 x) =
      coordField4 1 (immEx5 c₄ x) := by
  apply (tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x)).injective; simp [EuclideanSpace.single]

/-- Pushforward of `coordField3 2` under `immEx5` is `coordField4 2`. -/
@[simp]
theorem mfderiv_immEx5_coordField3_two (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 4) (immEx5 c₄) x (coordField3 2 x) =
      coordField4 2 (immEx5 c₄ x) := by
  apply (tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x)).injective; simp [EuclideanSpace.single]

private def immEx5Idx : Fin 3 → Fin 4 | 0 => 0 | 1 => 1 | 2 => 2

private theorem mfderiv_immEx5_coordField3 (c₄ : ℝ) (j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 4) (immEx5 c₄) x (coordField3 j x) =
      coordField4 (immEx5Idx j) (immEx5 c₄ x) := by
  fin_cases j <;> simp [immEx5Idx]

/-- `immEx5 c₄` has injective differential at every point. -/
theorem hinj_immEx5 (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 4) (immEx5 c₄) x) := by
  intro u v huv
  have h := congrArg (tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x)) huv
  rw [mfderiv_immEx5, mfderiv_immEx5] at h
  apply (tangentSpaceCastModel (𝓡 3) x).injective
  ext i; fin_cases i
  · simpa [EuclideanSpace.single] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h
  · simpa [EuclideanSpace.single] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) h
  · simpa [EuclideanSpace.single] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) h

/-- Induced Riemannian metric `g` on `ℝ^3` along `immEx5` (`main.tex:470–474`). -/
def gEx5 (c₄ : ℝ) :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) :=
  inducedMetric gEx1 (immEx5 c₄) (hinj_immEx5 c₄)

/-- Matrix entries of `gEx5`: `diag(1 + exp(-x₀ + x₂), exp(x₀ - x₂), exp(-x₀ + x₂))`
(`main.tex:470–474`). -/
theorem gEx5_coord_entries (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (gEx5 c₄).inner x (coordField3 0 x) (coordField3 0 x) = 1 + Real.exp (-x 0 + x 2) ∧
      (gEx5 c₄).inner x (coordField3 1 x) (coordField3 1 x) = Real.exp (x 0 - x 2) ∧
      (gEx5 c₄).inner x (coordField3 2 x) (coordField3 2 x) = Real.exp (-x 0 + x 2) ∧
      ∀ i j : Fin 3, i ≠ j →
        (gEx5 c₄).inner x (coordField3 i x) (coordField3 j x) = 0 := by
  simp only [gEx5, inducedMetric_inner, mfderiv_immEx5_coordField3_zero,
    mfderiv_immEx5_coordField3_one, mfderiv_immEx5_coordField3_two]
  refine ⟨by rw [gEx1_inner_coordField4_zero]; simp, by rw [gEx1_inner_coordField4_one]; simp,
    by rw [gEx1_inner_coordField4_two]; simp, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | simp [gEx1_inner_coordField4_ne]

private theorem coordField3_decomp (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x) :
    u = tangentSpaceCastModel (𝓡 3) x u 0 • coordField3 0 x +
      tangentSpaceCastModel (𝓡 3) x u 1 • coordField3 1 x +
      tangentSpaceCastModel (𝓡 3) x u 2 • coordField3 2 x := by
  apply (tangentSpaceCastModel (𝓡 3) x).injective
  ext k; fin_cases k <;> simp [EuclideanSpace.single]

private theorem tanProj_immEx5 (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (w : TangentSpace (𝓡 4) (immEx5 c₄ x)) :
    tanProj gEx1 (immEx5 c₄) (hinj_immEx5 c₄) x w =
      tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x) w 0 • coordField3 0 x +
        tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x) w 1 • coordField3 1 x +
        tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x) w 2 • coordField3 2 x := by
  let w' := tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x) w
  let rhs : TangentSpace (𝓡 3) x :=
    w' 0 • coordField3 0 x + w' 1 • coordField3 1 x + w' 2 • coordField3 2 x
  rw [← sub_eq_zero]
  refine ((inducedMetric gEx1 (immEx5 c₄)
    (hinj_immEx5 c₄)).toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
  change ((inducedMetric gEx1 (immEx5 c₄) (hinj_immEx5 c₄)).toNondegenerateMetric x) u
    (tanProj gEx1 (immEx5 c₄) (hinj_immEx5 c₄) x w - rhs) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub,
    inner_inducedMetric_tanProj_right, inducedMetric_inner]
  simp only [rhs, gEx1_inner, mfderiv_immEx5, map_add, map_smul, tangentSpaceCastModel_coordField3,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_val, Fin.reduceEq,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  ring

private theorem tanProj_immEx5_coordField4 (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (k : Fin 4) :
    tanProj gEx1 (immEx5 c₄) (hinj_immEx5 c₄) x (coordField4 k (immEx5 c₄ x)) =
      match k with
      | 0 => coordField3 0 x | 1 => coordField3 1 x | 2 => coordField3 2 x | 3 => 0 := by
  fin_cases k <;> simp [tanProj_immEx5, EuclideanSpace.single]

/-- `coordField4 3` is normal to `immEx5` (`main.tex:476`). -/
theorem isNormalVector_immEx5_three (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    IsNormalVector gEx1 (immEx5 c₄) x (coordField4 3 (immEx5 c₄ x)) := by
  rw [isNormalVector_iff_tanProj_eq_zero _ _ (hinj_immEx5 c₄)]
  exact tanProj_immEx5_coordField4 c₄ x 3

private theorem normalProj_immEx5 (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (w : TangentSpace (𝓡 4) (immEx5 c₄ x)) :
    normalProj gEx1 (immEx5 c₄) (hinj_immEx5 c₄) x w =
      tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x) w 3 • coordField4 3 (immEx5 c₄ x) := by
  rw [normalProj_apply, tanProj_immEx5, map_add, map_add, map_smul, map_smul, map_smul,
    mfderiv_immEx5_coordField3 c₄ 0, mfderiv_immEx5_coordField3 c₄ 1,
    mfderiv_immEx5_coordField3 c₄ 2]
  apply (tangentSpaceCastModel (𝓡 4) (immEx5 c₄ x)).injective
  ext i; fin_cases i <;> simp [immEx5Idx, EuclideanSpace.single]

private theorem normalProj_immEx5_coordField4 (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (k : Fin 4) :
    normalProj gEx1 (immEx5 c₄) (hinj_immEx5 c₄) x (coordField4 k (immEx5 c₄ x)) =
      match k with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => coordField4 3 (immEx5 c₄ x) := by
  fin_cases k <;> simp [normalProj_immEx5, EuclideanSpace.single]

private theorem pullback_immEx5_coordField3 (c₄ : ℝ) (j : Fin 3) :
    (fun y ↦ (mfderiv (𝓡 3) (𝓡 4) (immEx5 c₄) y (coordField3 j y) :
      ((immEx5 c₄ : _ → _) *ᵖ (TangentSpace (𝓡 4) : _ → Type _)) y)) =
      fun y ↦ coordField4 (immEx5Idx j) (immEx5 c₄ y) :=
  funext fun y ↦ mfderiv_immEx5_coordField3 c₄ j y

private theorem inducedCov_immEx5_coordField3 (c₄ : ℝ)
    (covN : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y))
    (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covN (coordField3 j) x (coordField3 i x) =
      tanProj gEx1 (immEx5 c₄) (hinj_immEx5 c₄) x
        (covN (coordField4 (immEx5Idx j)) (immEx5 c₄ x)
          (coordField4 (immEx5Idx i) (immEx5 c₄ x))) := by
  rw [inducedCov_apply, pullback_immEx5_coordField3,
    CovariantDerivative.pullback_comp_apply covN (immEx5 c₄)
      ((immEx5 c₄).contMDiff.mdifferentiable (by simp) x)
      (mdifferentiableAt_coordField4 (immEx5Idx j) _) (coordField3 i x),
    mfderiv_immEx5_coordField3]

private theorem secondFundForm_immEx5_coordField3 (c₄ : ℝ)
    (covN : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y))
    (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    secondFundForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covN x (coordField3 i x) (coordField3 j x) =
      normalProj gEx1 (immEx5 c₄) (hinj_immEx5 c₄) x
        (covN (coordField4 (immEx5Idx j)) (immEx5 c₄ x)
          (coordField4 (immEx5Idx i) (immEx5 c₄ x))) := by
  rw [secondFundForm_apply_eq gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covN
      (mdifferentiableAt_coordField3 j x) (coordField3 i x), pullback_immEx5_coordField3,
    CovariantDerivative.pullback_comp_apply covN (immEx5 c₄)
      ((immEx5 c₄).contMDiff.mdifferentiable (by simp) x)
      (mdifferentiableAt_coordField4 (immEx5Idx j) _) (coordField3 i x),
    mfderiv_immEx5_coordField3]

private theorem shapeOp_immEx5_coordField4_three (c₄ : ℝ)
    (covN : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y))
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covN x (coordField4 3 (immEx5 c₄ x))
        (coordField3 i x) =
      -tanProj gEx1 (immEx5 c₄) (hinj_immEx5 c₄) x
        (covN (coordField4 3) (immEx5 c₄ x) (coordField4 (immEx5Idx i) (immEx5 c₄ x))) := by
  have h := tanProj_pullback_normal_eq_neg_shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covN
    (mdifferentiableAt_pullback_coordField4 (immEx5 c₄) 3 x)
    (.of_forall (isNormalVector_immEx5_three c₄)) (coordField3 i x)
  rw [CovariantDerivative.pullback_comp_apply covN (immEx5 c₄)
      ((immEx5 c₄).contMDiff.mdifferentiable (by simp) x)
      (mdifferentiableAt_coordField4 3 _) (coordField3 i x), mfderiv_immEx5_coordField3] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private theorem normalCov_immEx5_coordField4_three (c₄ : ℝ)
    (covN : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y))
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    normalCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covN
        (fun y ↦ coordField4 3 (immEx5 c₄ y)) x (coordField3 i x) =
      normalProj gEx1 (immEx5 c₄) (hinj_immEx5 c₄) x
        (covN (coordField4 3) (immEx5 c₄ x) (coordField4 (immEx5Idx i) (immEx5 c₄ x))) := by
  rw [normalCov_apply, CovariantDerivative.pullback_comp_apply covN (immEx5 c₄)
    ((immEx5 c₄).contMDiff.mdifferentiable (by simp) x)
    (mdifferentiableAt_coordField4 3 _) (coordField3 i x), mfderiv_immEx5_coordField3]

/-- Induced connection `∇` and second fundamental form `σ` on `exx5` (`main.tex:478–481`). -/
theorem exx5_inducedCov_and_secondFundForm (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∀ i j : Fin 3, (i = 0 ∨ i = 2) → (j = 0 ∨ j = 2) →
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (coordField3 j) x (coordField3 i x) =
          Real.exp (-x 0 + x 2) • (coordField3 0 x + coordField3 2 x) ∧
        secondFundForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x
          (coordField3 i x) (coordField3 j x) = 0) ∧
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (coordField3 1) x (coordField3 0 x) =
        -Real.exp (-x 0 + x 2) • coordField3 1 x ∧
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (coordField3 0) x (coordField3 1 x) =
        -Real.exp (-x 0 + x 2) • coordField3 1 x ∧
      secondFundForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (coordField3 0 x)
          (coordField3 1 x) =
        -(1 + Real.exp (-x 0 + x 2)) • coordField4 3 (immEx5 c₄ x) ∧
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (coordField3 1) x (coordField3 1 x) =
        -Real.exp (x 0 - x 2) • coordField3 0 x + coordField3 1 x -
          Real.exp (x 0 - x 2) • coordField3 2 x ∧
      secondFundForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (coordField3 1 x)
          (coordField3 1 x) =
        -coordField4 3 (immEx5 c₄ x) ∧
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (coordField3 2) x (coordField3 1 x) =
        -(1 + Real.exp (-x 0 + x 2)) • coordField3 1 x ∧
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (coordField3 1) x (coordField3 2 x) =
        -(1 + Real.exp (-x 0 + x 2)) • coordField3 1 x ∧
      secondFundForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (coordField3 1 x)
          (coordField3 2 x) =
        -Real.exp (-x 0 + x 2) • coordField4 3 (immEx5 c₄ x) := by
  have h02 := covEx2_coordField4_00_02_20_22 (immEx5 c₄ x)
  have h01 := covEx2_coordField4_01_10_23_32 (immEx5 c₄ x)
  have h12 := covEx2_coordField4_03_30_12_21 (immEx5 c₄ x)
  have h11 := covEx2_coordField4_11_33 (immEx5 c₄ x)
  refine ⟨fun i j hi hj ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inducedCov_immEx5_coordField3, secondFundForm_immEx5_coordField3]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [immEx5Idx, h02.1, h02.2.1, h02.2.2.1, h02.2.2.2,
        tanProj_immEx5_coordField4, normalProj_immEx5_coordField4]
  all_goals
    first | rw [inducedCov_immEx5_coordField3] | rw [secondFundForm_immEx5_coordField3]
    simp only [immEx5Idx, h01.1, h01.2.1, h12.2.2.1, h12.2.2.2, h11.1,
      tanProj_immEx5_coordField4, normalProj_immEx5_coordField4, map_add, map_sub, map_smul,
      immEx5_coord]
    module

/-- Shape operator `A_{∂_3}` and sharp repaired normal connection `D_{∂_j} ∂_3` on `exx5`
(`main.tex:482–484`; repairs missing minus sign in `D_{∂_0} ∂_3` at `L482`). -/
theorem exx5_shapeOp_and_normalCov (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (coordField4 3 (immEx5 c₄ x))
          (coordField3 0 x) =
        (1 + Real.exp (-x 0 + x 2)) • coordField3 1 x ∧
      normalCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
          (fun y ↦ coordField4 3 (immEx5 c₄ y)) x (coordField3 0 x) =
        -Real.exp (-x 0 + x 2) • coordField4 3 (immEx5 c₄ x) ∧
      shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (coordField4 3 (immEx5 c₄ x))
          (coordField3 1 x) =
        Real.exp (x 0 - x 2) • coordField3 0 x + coordField3 1 x +
          Real.exp (x 0 - x 2) • coordField3 2 x ∧
      normalCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
          (fun y ↦ coordField4 3 (immEx5 c₄ y)) x (coordField3 1 x) =
        coordField4 3 (immEx5 c₄ x) ∧
      shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (coordField4 3 (immEx5 c₄ x))
          (coordField3 2 x) =
        Real.exp (-x 0 + x 2) • coordField3 1 x ∧
      normalCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
          (fun y ↦ coordField4 3 (immEx5 c₄ y)) x (coordField3 2 x) =
        -(1 + Real.exp (-x 0 + x 2)) • coordField4 3 (immEx5 c₄ x) := by
  have h1 := covEx2_coordField4_03_30_12_21 (immEx5 c₄ x)
  have h2 := covEx2_coordField4_13_31 (immEx5 c₄ x)
  have h3 := covEx2_coordField4_01_10_23_32 (immEx5 c₄ x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · first | rw [shapeOp_immEx5_coordField4_three] | rw [normalCov_immEx5_coordField4_three]
      simp only [immEx5Idx, h1.1, h2.1, h3.2.2.1, tanProj_immEx5_coordField4,
        normalProj_immEx5_coordField4, map_add, map_sub, map_smul, immEx5_coord]
      module

/-- Literal disproof of `main.tex:482`: `D_{∂_0} ∂_3 = -exp(-x₀ + x₂) ∂_3`, not
`+exp(-x₀ + x₂) ∂_3`. -/
theorem exx5_L482_disproof (c₄ : ℝ) :
    normalCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
        (fun y ↦ coordField4 3 (immEx5 c₄ y)) 0 (coordField3 0 0) ≠
      Real.exp (-(0 : EuclideanSpace ℝ (Fin 3)) 0 + (0 : EuclideanSpace ℝ (Fin 3)) 2) •
        coordField4 3 (immEx5 c₄ 0) := by
  rw [(exx5_shapeOp_and_normalCov c₄ 0).2.1]
  intro h
  have h3 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 4) (immEx5 c₄ 0) w 3) h
  simp [EuclideanSpace.single] at h3
  linarith

/-- Dual induced connection `∇*` and dual second fundamental form `σ*` on `exx5`
(`main.tex:489–497`). -/
theorem exx5_inducedCov_dual_and_secondFundForm_dual (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let ι := immEx5 c₄
    let hinj := hinj_immEx5 c₄
    inducedCov gEx1 ι hinj covEx2Dual (coordField3 0) x (coordField3 0 x) =
        (-(Real.exp (-x 0 + x 2) * (2 + Real.exp (-x 0 + x 2)) /
          (1 + Real.exp (-x 0 + x 2)))) • coordField3 0 x -
          (1 + Real.exp (-x 0 + x 2)) • coordField3 2 x ∧
      secondFundForm gEx1 ι hinj covEx2Dual x (coordField3 0 x) (coordField3 0 x) = 0 ∧
      inducedCov gEx1 ι hinj covEx2Dual (coordField3 1) x (coordField3 0 x) =
        (1 + Real.exp (-x 0 + x 2)) • coordField3 1 x ∧
      inducedCov gEx1 ι hinj covEx2Dual (coordField3 0) x (coordField3 1 x) =
        (1 + Real.exp (-x 0 + x 2)) • coordField3 1 x ∧
      secondFundForm gEx1 ι hinj covEx2Dual x (coordField3 0 x) (coordField3 1 x) =
        (1 + Real.exp (-x 0 + x 2)) • coordField4 3 (ι x) ∧
      inducedCov gEx1 ι hinj covEx2Dual (coordField3 2) x (coordField3 0 x) =
        (-(Real.exp (-2 * (x 0 - x 2)) / (1 + Real.exp (-x 0 + x 2)))) • coordField3 0 x -
          (1 + Real.exp (-x 0 + x 2)) • coordField3 2 x ∧
      inducedCov gEx1 ι hinj covEx2Dual (coordField3 0) x (coordField3 2 x) =
        (-(Real.exp (-2 * (x 0 - x 2)) / (1 + Real.exp (-x 0 + x 2)))) • coordField3 0 x -
          (1 + Real.exp (-x 0 + x 2)) • coordField3 2 x ∧
      secondFundForm gEx1 ι hinj covEx2Dual x (coordField3 0 x) (coordField3 2 x) = 0 ∧
      inducedCov gEx1 ι hinj covEx2Dual (coordField3 1) x (coordField3 1 x) =
        (1 / (1 + Real.exp (-x 0 + x 2))) • coordField3 0 x - coordField3 1 x +
          ((1 + Real.exp (-x 0 + x 2)) / Real.exp (-2 * (x 0 - x 2))) • coordField3 2 x ∧
      secondFundForm gEx1 ι hinj covEx2Dual x (coordField3 1 x) (coordField3 1 x) =
        coordField4 3 (ι x) ∧
      inducedCov gEx1 ι hinj covEx2Dual (coordField3 2) x (coordField3 1 x) =
        Real.exp (-x 0 + x 2) • coordField3 1 x ∧
      inducedCov gEx1 ι hinj covEx2Dual (coordField3 1) x (coordField3 2 x) =
        Real.exp (-x 0 + x 2) • coordField3 1 x ∧
      secondFundForm gEx1 ι hinj covEx2Dual x (coordField3 1 x) (coordField3 2 x) =
        Real.exp (-x 0 + x 2) • coordField4 3 (ι x) ∧
      inducedCov gEx1 ι hinj covEx2Dual (coordField3 2) x (coordField3 2 x) =
        (-(Real.exp (-2 * (x 0 - x 2)) / (1 + Real.exp (-x 0 + x 2)))) • coordField3 0 x +
          (1 - Real.exp (-x 0 + x 2)) • coordField3 2 x ∧
      secondFundForm gEx1 ι hinj covEx2Dual x (coordField3 2 x) (coordField3 2 x) = 0 := by
  intro ι hinj; dsimp only [ι, hinj]
  have h00 := covEx2Dual_coordField4_00 (immEx5 c₄ x)
  have h01 := covEx2Dual_coordField4_01_10_03_30 (immEx5 c₄ x)
  have h02 := covEx2Dual_coordField4_02_20 (immEx5 c₄ x)
  have h11 := covEx2Dual_coordField4_11_33 (immEx5 c₄ x)
  have h12 := covEx2Dual_coordField4_12_21_23_32 (immEx5 c₄ x)
  have h22 := covEx2Dual_coordField4_22 (immEx5 c₄ x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · first | rw [inducedCov_immEx5_coordField3] | rw [secondFundForm_immEx5_coordField3]
      simp [immEx5Idx, h00, h01.1, h01.2.1, h02.1, h02.2, h11.1, h12.1, h12.2.1, h22,
        tanProj_immEx5_coordField4, normalProj_immEx5_coordField4]

/-- Dual shape operator `A*_{∂_3}` and dual normal connection `D*_{∂_j} ∂_3` on `exx5`
(`main.tex:498–500`). -/
theorem exx5_shapeOp_dual_and_normalCov_dual (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual x (coordField4 3 (immEx5 c₄ x))
          (coordField3 0 x) =
        -(1 + Real.exp (-x 0 + x 2)) • coordField3 1 x ∧
      normalCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual
          (fun y ↦ coordField4 3 (immEx5 c₄ y)) x (coordField3 0 x) =
        (1 + Real.exp (-x 0 + x 2)) • coordField4 3 (immEx5 c₄ x) ∧
      shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual x (coordField4 3 (immEx5 c₄ x))
          (coordField3 1 x) =
        -Real.exp (x 0 - x 2) • coordField3 0 x - coordField3 1 x -
          Real.exp (x 0 - x 2) • coordField3 2 x ∧
      normalCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual
          (fun y ↦ coordField4 3 (immEx5 c₄ y)) x (coordField3 1 x) =
        -coordField4 3 (immEx5 c₄ x) ∧
      shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual x (coordField4 3 (immEx5 c₄ x))
          (coordField3 2 x) =
        -Real.exp (-x 0 + x 2) • coordField3 1 x ∧
      normalCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual
          (fun y ↦ coordField4 3 (immEx5 c₄ y)) x (coordField3 2 x) =
        Real.exp (-x 0 + x 2) • coordField4 3 (immEx5 c₄ x) := by
  have h1 := covEx2Dual_coordField4_01_10_03_30 (immEx5 c₄ x)
  have h2 := covEx2Dual_coordField4_13_31 (immEx5 c₄ x)
  have h3 := covEx2Dual_coordField4_12_21_23_32 (immEx5 c₄ x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · first | rw [shapeOp_immEx5_coordField4_three] | rw [normalCov_immEx5_coordField4_three]
      simp only [immEx5Idx, h1.2.2.1, h2.1, h3.2.2.1, tanProj_immEx5_coordField4,
        normalProj_immEx5_coordField4, map_add, map_sub, map_smul, immEx5_coord]
      module

/-- `(ℝ^3, gEx5, ∇)` and `(ℝ^3, gEx5, ∇*)` are statistical hypersurfaces of `ℝ^4`
(`main.tex:503`). -/
theorem exx5_isStatisticalConnection (c₄ : ℝ) :
    (gEx5 c₄).toNondegenerateMetric.IsStatisticalConnection
        (inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2) ∧
      (gEx5 c₄).toNondegenerateMetric.IsStatisticalConnection
        (inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual) := by
  have h1 := isStatisticalConnection_inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄)
    isStatisticalConnection_covEx2
  refine ⟨h1, ?_⟩
  rw [covEx2Dual_def, inducedCov_conjugateConnection]
  exact ((gEx5 c₄).toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff _).mpr h1

end Example5

/-! ### 5. Example 6: Tangential Hypersurface Structure on `exx5` (`exx6`) -/

section Example6

/-- Smooth unit normal field `N = exp(-(x₀ - x₂) / 2) ∂_3` on `exx5` (`exx6`,
`main.tex:763`). -/
def unitNormalEx6 (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace (𝓡 4) (immEx5 c₄ x) :=
  Real.exp (-((x 0 - x 2) / 2)) • coordField4 3 (immEx5 c₄ x)

/-- Definitional unfolding of `unitNormalEx6`. -/
theorem unitNormalEx6_def (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    unitNormalEx6 c₄ x = Real.exp (-((x 0 - x 2) / 2)) • coordField4 3 (immEx5 c₄ x) := by
  rw [unitNormalEx6]

private theorem contDiff_expScaleEx6 :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((y 0 - y 2) / 2))) :=
  Real.contDiff_exp.comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).div_const 2).neg)

/-- Smoothness of `unitNormalEx6` as a pullback section along `immEx5`. -/
theorem contMDiff_unitNormalEx6 (c₄ : ℝ) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4))
        (E := (immEx5 c₄ : _ → _) *ᵖ (TangentSpace (𝓡 4) : _ → Type _)) x
        (unitNormalEx6 c₄ x)) :=
  contDiff_expScaleEx6.contMDiff.smul_section <|
    (Bundle.Pullback.contMDiff_iff (immEx5 c₄) (immEx5 c₄).contMDiff).2
      ⟨contMDiff_id, (contMDiff_coordField4 3).comp (immEx5 c₄).contMDiff⟩

/-- `unitNormalEx6 c₄ x` is normal to `immEx5 c₄` everywhere (`main.tex:765`). -/
theorem isNormalVector_unitNormalEx6 (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    IsNormalVector gEx1 (immEx5 c₄) x (unitNormalEx6 c₄ x) := by
  rw [unitNormalEx6_def]; exact (isNormalVector_immEx5_three c₄ x).smul _

/-- `unitNormalEx6 c₄ x` has unit `gEx1`-length (`main.tex:765`). -/
theorem gEx1_inner_unitNormalEx6 (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gEx1.inner (immEx5 c₄ x) (unitNormalEx6 c₄ x) (unitNormalEx6 c₄ x) = 1 := by
  rw [unitNormalEx6_def]
  simp only [map_smul, smul_apply, smul_eq_mul, gEx1_inner_coordField4_three, immEx5_coord]
  rw [← Real.exp_add, ← Real.exp_add,
    show -((x 0 - x 2) / 2) + (-((x 0 - x 2) / 2) + (x 0 - x 2)) = 0 by ring, Real.exp_zero]

/-- Characteristic vector fields `ξ = ξ* = exp(-(x₀ - x₂) / 2) ∂_1` (`main.tex:765`). -/
theorem exx6_hypXi (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x =
        Real.exp (-((x 0 - x 2) / 2)) • coordField3 1 x ∧
      hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1.dual (unitNormalEx6 c₄) x =
        Real.exp (-((x 0 - x 2) / 2)) • coordField3 1 x := by
  simp [hypXi_apply, submT_apply, unitNormalEx6_def, tanProj_immEx5_coordField4]

/-- `exx6` is a tangential hypersurface of `(ℝ^4, gEx1, SEx1)` (`main.tex:820–821`). -/
theorem isTangentialHypersurface_exx6 (c₄ : ℝ) :
    IsTangentialHypersurface gEx1 (immEx5 c₄) SEx1 (unitNormalEx6 c₄) := by
  rw [isTangentialHypersurface_iff]; intro x
  refine ⟨⟨Real.exp (-((x 0 - x 2) / 2)) • coordField3 1 x, ?_⟩,
    ⟨Real.exp (-((x 0 - x 2) / 2)) • coordField3 1 x, ?_⟩⟩ <;> simp [unitNormalEx6_def, map_smul]

/-- Explicit `(f, h, t, s)` and dual `(f*, h*, t*, s*)` values for `exx6` (`main.tex:766–820`). -/
theorem exx6_decomp (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 x (coordField3 0 x) = coordField3 2 x ∧
      submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 x (coordField3 1 x) = 0 ∧
      submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 x (coordField3 2 x) = coordField3 0 x ∧
      submH gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 x (coordField3 0 x) = 0 ∧
      submH gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 x (coordField3 1 x) =
        coordField4 3 (immEx5 c₄ x) ∧
      submH gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 x (coordField3 2 x) = 0 ∧
      submT gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 x (coordField4 3 (immEx5 c₄ x)) =
        coordField3 1 x ∧
      (∀ v, IsNormalVector gEx1 (immEx5 c₄) x v →
        submS gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 x v = 0) ∧
      submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1.dual x (coordField3 0 x) =
        (1 + Real.exp (x 0 - x 2)) • coordField3 2 x ∧
      submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1.dual x (coordField3 1 x) = 0 ∧
      submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1.dual x (coordField3 2 x) =
        (1 + Real.exp (x 0 - x 2))⁻¹ • coordField3 0 x ∧
      submH gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1.dual x (coordField3 0 x) = 0 ∧
      submH gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1.dual x (coordField3 1 x) =
        coordField4 3 (immEx5 c₄ x) ∧
      submH gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1.dual x (coordField3 2 x) = 0 ∧
      submT gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1.dual x (coordField4 3 (immEx5 c₄ x)) =
        coordField3 1 x ∧
      (∀ v, IsNormalVector gEx1 (immEx5 c₄) x v →
        submS gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1.dual x v = 0) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 := by simp
  have hN := isNormalVector_unitNormalEx6 c₄
  have hu := gEx1_inner_unitNormalEx6 c₄
  have ht := isTangentialHypersurface_exx6 c₄
  have hs := (isTangentialHypersurface_iff_submS_eq_zero gEx1 (immEx5 c₄) (hinj_immEx5 c₄) hdim
    SEx1 (unitNormalEx6 c₄) hN hu).mp ht x
  have hsd := (isTangentialHypersurface_iff_submS_eq_zero gEx1 (immEx5 c₄) (hinj_immEx5 c₄) hdim
    SEx1.dual (unitNormalEx6 c₄) hN hu).mp
    ((isTangentialHypersurface_iff_dual gEx1 (immEx5 c₄) SEx1 (unitNormalEx6 c₄)).mp ht) x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsd⟩ <;>
    simp [submF_apply, submH_apply, submT_apply, tanProj_immEx5_coordField4,
      normalProj_immEx5_coordField4]

/-- Verification of `φ = f` and `η*(∂_0) = 0`, `η*(∂_1) = exp((x₀ - x₂)/2)`, `η*(∂_2) = 0` on
`exx6` (`main.tex:821`). -/
theorem exx6_phi_and_etaStar (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hypPhi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 =
        submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 ∧
      hypEtaStar gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x (coordField3 0 x) =
        0 ∧
      hypEtaStar gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x (coordField3 1 x) =
        Real.exp ((x 0 - x 2) / 2) ∧
      hypEtaStar gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x (coordField3 2 x) =
        0 := by
  have hg := gEx5_coord_entries c₄ x
  have h02 (i : Fin 3) (hi : i ≠ 1) :
      hypEtaStar gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x
        (coordField3 i x) = 0 := by
    rw [hypEtaStar_apply, (exx6_hypXi c₄ x).2, map_smul, smul_eq_mul]
    change _ * (gEx5 c₄).inner x (coordField3 i x) (coordField3 1 x) = 0
    rw [hg.2.2.2 i 1 hi, mul_zero]
  refine ⟨hypPhi_def gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1, h02 0 (by decide), ?_,
    h02 2 (by decide)⟩
  rw [hypEtaStar_apply, (exx6_hypXi c₄ x).2, map_smul, smul_eq_mul]
  change _ * (gEx5 c₄).inner x (coordField3 1 x) (coordField3 1 x) = _
  rw [hg.2.1, ← Real.exp_add]; congr 1; ring

end Example6

/-! ### 6. Section 5 Tangential Hypersurface Example (`main.tex:894–914`) -/

section ExampleSection5

private theorem mvfderiv_expScaleEx6 (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((y 0 - y 2) / 2))) x
        (coordField3 j x) =
      match j with
      | 0 => -(1 / 2 : ℝ) * Real.exp (-((x 0 - x 2) / 2))
      | 1 => 0
      | 2 => (1 / 2 : ℝ) * Real.exp (-((x 0 - x 2) / 2)) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    -(1 / 2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) -
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -((y 0 - y 2) / 2)) L x := by
    have ha : (fun y : EuclideanSpace ℝ (Fin 3) ↦ -((y 0 - y 2) / 2)) = fun y ↦ L y := by
      ext y; simp only [L, smul_apply, sub_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
    rw [ha]; exact L.hasFDerivAt
  have hd := HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (-((x 0 - x 2) / 2))) hL
  have hdf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((y 0 - y 2) / 2))) x =
      Real.exp (-((x 0 - x 2) / 2)) • L := hd.fderiv
  rw [mvfderiv_eq_fderiv, hdf]
  change (Real.exp (-((x 0 - x 2) / 2)) • L) (tangentSpaceCastModel (𝓡 3) x (coordField3 j x)) = _
  fin_cases j <;> simp [L, EuclideanSpace.single] <;> ring

/-- Covariant derivatives `∇_{∂_j} ξ` on `exx6` inside `exx2` (`main.tex:898–899`; sharp repair
for `∇_{∂_1} ξ` replacing `∂_1 + ∂_2` with `∂_0 + ∂_2`). -/
theorem exx6_inducedCov_hypXi (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
          (hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄)) x
          (coordField3 0 x) =
        (-(1 / 2 : ℝ) * (1 + 2 * Real.exp (-x 0 + x 2))) •
          hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x ∧
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
          (hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄)) x
          (coordField3 2 x) =
        (-(1 / 2 : ℝ) * (1 + 2 * Real.exp (-x 0 + x 2))) •
          hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x ∧
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
          (hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄)) x
          (coordField3 1 x) =
        -Real.exp ((x 0 - x 2) / 2) • (coordField3 0 x + coordField3 2 x) +
          hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x := by
  have hxi : hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) =
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((y 0 - y 2) / 2))) • coordField3 1 :=
    funext fun y ↦ (exx6_hypXi c₄ y).1
  have hf : MDiffAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((y 0 - y 2) / 2))) x :=
    (contDiff_expScaleEx6.contMDiff x).mdifferentiableAt (by simp)
  have hev := exx5_inducedCov_and_secondFundForm c₄ x
  have hmul : Real.exp (-((x 0 - x 2) / 2)) * Real.exp (x 0 - x 2) =
      Real.exp ((x 0 - x 2) / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hcomp (j : Fin 3) :
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
          (hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄)) x
          (coordField3 j x) =
        Real.exp (-((x 0 - x 2) / 2)) •
            inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (coordField3 1) x
              (coordField3 j x) +
          mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((y 0 - y 2) / 2))) x
              (coordField3 j x) • coordField3 1 x := by
    rw [hxi]
    have hleb := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x ↦
        L (coordField3 j x))
      ((inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2).isCovariantDerivativeOnUniv.leibniz
        (mdifferentiableAt_coordField3 1 x) hf (Set.mem_univ x))
    simpa [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using hleb
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp 0, hev.2.1, mvfderiv_expScaleEx6, (exx6_hypXi c₄ x).1]; module
  · rw [hcomp 2, hev.2.2.2.2.2.2.2.1, mvfderiv_expScaleEx6, (exx6_hypXi c₄ x).1]; module
  · rw [hcomp 1, hev.2.2.2.2.1, mvfderiv_expScaleEx6, (exx6_hypXi c₄ x).1, zero_smul, add_zero]
    simp only [smul_add, smul_sub, mul_neg, smul_smul, hmul]; module

/-- Literal disproof of `main.tex:899`: `∇_{∂_1} ξ = -exp((x₀-x₂)/2)(∂_0 + ∂_2) + ξ`, not
`-exp((x₀-x₂)/2)(∂_1 + ∂_2) + ξ`. -/
theorem exx6_L899_disproof (c₄ : ℝ) :
    inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
        (hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄)) 0 (coordField3 1 0) ≠
      -Real.exp (((0 : EuclideanSpace ℝ (Fin 3)) 0 - (0 : EuclideanSpace ℝ (Fin 3)) 2) / 2) •
          (coordField3 1 0 + coordField3 2 0) +
        hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) 0 := by
  rw [(exx6_inducedCov_hypXi c₄ 0).2.2]
  intro h
  have h0 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 3) 0 w 0) h
  simp [(exx6_hypXi c₄ 0).1, EuclideanSpace.single] at h0

/-- All `9` basis values `(∇_{∂_i} φ) ∂_j` on `exx6` (`main.tex:903–905`). -/
theorem exx6_covDerivF (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let ι := immEx5 c₄
    let hinj := hinj_immEx5 c₄
    covDerivF gEx1 ι hinj covEx2 SEx1 x (coordField3 0 x) (coordField3 0 x) = 0 ∧
      covDerivF gEx1 ι hinj covEx2 SEx1 x (coordField3 0 x) (coordField3 1 x) = 0 ∧
      covDerivF gEx1 ι hinj covEx2 SEx1 x (coordField3 0 x) (coordField3 2 x) = 0 ∧
      covDerivF gEx1 ι hinj covEx2 SEx1 x (coordField3 2 x) (coordField3 0 x) = 0 ∧
      covDerivF gEx1 ι hinj covEx2 SEx1 x (coordField3 2 x) (coordField3 1 x) = 0 ∧
      covDerivF gEx1 ι hinj covEx2 SEx1 x (coordField3 2 x) (coordField3 2 x) = 0 ∧
      covDerivF gEx1 ι hinj covEx2 SEx1 x (coordField3 1 x) (coordField3 0 x) =
        (-2 * Real.cosh ((x 0 - x 2) / 2)) • hypXi gEx1 ι hinj SEx1 (unitNormalEx6 c₄) x ∧
      covDerivF gEx1 ι hinj covEx2 SEx1 x (coordField3 1 x) (coordField3 1 x) =
        Real.exp (x 0 - x 2) • (coordField3 0 x + coordField3 2 x) ∧
      covDerivF gEx1 ι hinj covEx2 SEx1 x (coordField3 1 x) (coordField3 2 x) =
        -Real.exp (-((x 0 - x 2) / 2)) • hypXi gEx1 ι hinj SEx1 (unitNormalEx6 c₄) x := by
  intro ι hinj; dsimp only [ι, hinj]
  have hev := exx5_inducedCov_and_secondFundForm c₄ x
  have hdec (y : EuclideanSpace ℝ (Fin 3)) := exx6_decomp c₄ y
  have h0cov (u : TangentSpace (𝓡 3) x) :
      inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
          (fun y ↦ submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 y (coordField3 1 y)) x u = 0 := by
    rw [show (fun y ↦ submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 y (coordField3 1 y)) =
        (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) • coordField3 0 from
      funext fun y ↦ by simp [(hdec y).2.1]]
    have hleb := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x ↦ L u)
      ((inducedCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2).isCovariantDerivativeOnUniv.leibniz
        (mdifferentiableAt_coordField3 0 x) (mdifferentiableAt_const (c := (0 : ℝ)))
        (Set.mem_univ x))
    simpa [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using hleb
  have hsubmF (i : Fin 3) :
      (fun y ↦ submF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 y (coordField3 i y)) = match i with
        | 0 => coordField3 2
        | 1 => (0 : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y)
        | 2 => coordField3 0 := by
    fin_cases i <;> funext y <;> simp [(hdec y).1, (hdec y).2.1, (hdec y).2.2.1]
  have hexp2 : Real.exp (-((x 0 - x 2) / 2)) * Real.exp (-((x 0 - x 2) / 2)) =
      Real.exp (-x 0 + x 2) := by rw [← Real.exp_add]; congr 1; ring
  have hcosh : (-2 * Real.cosh ((x 0 - x 2) / 2)) * Real.exp (-((x 0 - x 2) / 2)) =
      -(1 + Real.exp (-x 0 + x 2)) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp ((x 0 - x 2) / 2) * Real.exp (-((x 0 - x 2) / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination -h1 - hexp2
  have hdiag (i j : Fin 3) (hi : i = 0 ∨ i = 2) (hj : j = 0 ∨ j = 2) :
      covDerivF gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 SEx1 x
        (coordField3 i x) (coordField3 j x) = 0 := by
    rw [covDerivF_apply _ _ _ _ _ (mdifferentiableAt_coordField3 j x)]
    rcases hj with rfl | rfl <;>
      · simp only [hsubmF]
        rw [(hev.1 i _ hi (by simp)).1, (hev.1 i _ hi (by simp)).1,
          map_smul, map_add, (hdec x).1, (hdec x).2.2.1]; module
  refine ⟨hdiag 0 0 (.inl rfl) (.inl rfl), ?_, hdiag 0 2 (.inl rfl) (.inr rfl),
    hdiag 2 0 (.inr rfl) (.inl rfl), ?_, hdiag 2 2 (.inr rfl) (.inr rfl), ?_, ?_, ?_⟩
  · rw [covDerivF_apply _ _ _ _ _ (mdifferentiableAt_coordField3 1 x), h0cov,
      hev.2.1, map_smul, (hdec x).2.1, smul_zero, sub_self]
  · rw [covDerivF_apply _ _ _ _ _ (mdifferentiableAt_coordField3 1 x), h0cov,
      hev.2.2.2.2.2.2.2.1, map_smul, (hdec x).2.1, smul_zero, sub_self]
  · rw [covDerivF_apply _ _ _ _ _ (mdifferentiableAt_coordField3 0 x), hsubmF 0]; dsimp only
    rw [hev.2.2.2.2.2.2.1, hev.2.2.1, map_smul, (hdec x).2.1, smul_zero, sub_zero,
      (exx6_hypXi c₄ x).1, smul_smul, hcosh]
  · rw [covDerivF_apply _ _ _ _ _ (mdifferentiableAt_coordField3 1 x), h0cov, hev.2.2.2.2.1,
      zero_sub, map_sub, map_add, map_smul, map_smul, (hdec x).1, (hdec x).2.1, (hdec x).2.2.1]
    module
  · rw [covDerivF_apply _ _ _ _ _ (mdifferentiableAt_coordField3 2 x), hsubmF 2]; dsimp only
    rw [hev.2.2.1, hev.2.2.2.2.2.2.1, map_smul, (hdec x).2.1, smul_zero, sub_zero,
      (exx6_hypXi c₄ x).1, smul_smul, neg_mul, hexp2, neg_smul]

/-- Shape operators `A_N`, `A*_N` and sharp repaired Weingarten `1`-form `κ` on `exx6`
(`main.tex:909–911`; repairs `κ(∂_2)` exponent from `x₀ - x₂` to `-x₀ + x₂` at `L911`). -/
theorem exx6_shapeOp_and_kappaForm (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (unitNormalEx6 c₄ x) (coordField3 0 x) =
        (1 + Real.exp (-x 0 + x 2)) •
          hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x ∧
      shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual x (unitNormalEx6 c₄ x)
          (coordField3 0 x) =
        -(shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (unitNormalEx6 c₄ x)
          (coordField3 0 x)) ∧
      kappaForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (unitNormalEx6 c₄) x (coordField3 0 x) =
        -(1 / 2 : ℝ) * (1 + 2 * Real.exp (-x 0 + x 2)) ∧
      shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (unitNormalEx6 c₄ x) (coordField3 1 x) =
        Real.exp ((x 0 - x 2) / 2) • (coordField3 0 x + coordField3 2 x) +
          hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x ∧
      shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual x (unitNormalEx6 c₄ x)
          (coordField3 1 x) =
        -(shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (unitNormalEx6 c₄ x)
          (coordField3 1 x)) ∧
      kappaForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (unitNormalEx6 c₄) x (coordField3 1 x) =
        1 ∧
      shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (unitNormalEx6 c₄ x) (coordField3 2 x) =
        Real.exp (-x 0 + x 2) •
          hypXi gEx1 (immEx5 c₄) (hinj_immEx5 c₄) SEx1 (unitNormalEx6 c₄) x ∧
      shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2Dual x (unitNormalEx6 c₄ x)
          (coordField3 2 x) =
        -(shapeOp gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 x (unitNormalEx6 c₄ x)
          (coordField3 2 x)) ∧
      kappaForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (unitNormalEx6 c₄) x (coordField3 2 x) =
        -(1 / 2 : ℝ) * (1 + 2 * Real.exp (-x 0 + x 2)) := by
  have hA := exx5_shapeOp_and_normalCov c₄ x
  have hAd := exx5_shapeOp_dual_and_normalCov_dual c₄ x
  have hxi := (exx6_hypXi c₄ x).1
  have hmul : Real.exp (-((x 0 - x 2) / 2)) * Real.exp (x 0 - x 2) =
      Real.exp ((x 0 - x 2) / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hk (j : Fin 3) :
      kappaForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (unitNormalEx6 c₄) x (coordField3 j x) =
        gEx1.inner (immEx5 c₄ x)
          (Real.exp (-((x 0 - x 2) / 2)) •
              normalCov gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
                (fun y ↦ coordField4 3 (immEx5 c₄ y)) x (coordField3 j x) +
            mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((y 0 - y 2) / 2))) x
                (coordField3 j x) • coordField4 3 (immEx5 c₄ x))
          (Real.exp (-((x 0 - x 2) / 2)) • coordField4 3 (immEx5 c₄ x)) := by
    rw [kappaForm_apply, show unitNormalEx6 c₄ =
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((y 0 - y 2) / 2))) •
          (fun y ↦ coordField4 3 (immEx5 c₄ y)) from funext fun y ↦ unitNormalEx6_def c₄ y,
      normalCov_smul gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2
        (mdifferentiableAt_pullback_coordField4 (immEx5 c₄) 3 x)
        ((contDiff_expScaleEx6.contMDiff x).mdifferentiableAt (by simp))
        (isNormalVector_immEx5_three c₄ x) (coordField3 j x)]; rfl
  have hlen : Real.exp (-((x 0 - x 2) / 2)) * Real.exp (-((x 0 - x 2) / 2)) *
      Real.exp (x 0 - x 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add,
      show -((x 0 - x 2) / 2) + -((x 0 - x 2) / 2) + (x 0 - x 2) = 0 by ring, Real.exp_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [unitNormalEx6_def, map_smul, smul_apply, hA.1, hxi]; module
  · rw [unitNormalEx6_def, map_smul, smul_apply, hAd.1, map_smul, smul_apply, hA.1]; module
  · rw [hk 0, hA.2.1, mvfderiv_expScaleEx6]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      gEx1_inner_coordField4_three, immEx5_coord]
    linear_combination (-(1 / 2 : ℝ) - Real.exp (-x 0 + x 2)) * hlen
  · rw [unitNormalEx6_def, map_smul, smul_apply, hA.2.2.1, hxi,
      smul_add, smul_add, smul_smul, smul_smul, hmul]; module
  · rw [unitNormalEx6_def, map_smul, smul_apply, hAd.2.2.1, map_smul, smul_apply, hA.2.2.1]; module
  · rw [hk 1, hA.2.2.2.1, mvfderiv_expScaleEx6]
    simp only [zero_smul, add_zero, map_smul, smul_apply, smul_eq_mul,
      gEx1_inner_coordField4_three, immEx5_coord]
    simpa only [mul_assoc] using hlen
  · rw [unitNormalEx6_def, map_smul, smul_apply, hA.2.2.2.2.1, hxi]; module
  · rw [unitNormalEx6_def, map_smul, smul_apply, hAd.2.2.2.2.1, map_smul,
      smul_apply, hA.2.2.2.2.1]; module
  · rw [hk 2, hA.2.2.2.2.2, mvfderiv_expScaleEx6]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      gEx1_inner_coordField4_three, immEx5_coord]
    linear_combination (-(1 / 2 : ℝ) - Real.exp (-x 0 + x 2)) * hlen

/-- Literal disproof of `main.tex:911`: at `p₀ = ![1, 0, 0]`, `κ(∂_2)` evaluates to
`-(1/2)(1 + 2 exp(-1))`, not `-(1/2)(1 + 2 exp 1)`. -/
theorem exx6_L911_disproof (c₄ : ℝ) :
    let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    kappaForm gEx1 (immEx5 c₄) (hinj_immEx5 c₄) covEx2 (unitNormalEx6 c₄) p₀ (coordField3 2 p₀) ≠
      -(1 / 2 : ℝ) * (1 + 2 * Real.exp (p₀ 0 - p₀ 2)) := by
  intro p₀
  have hp : p₀ 0 = 1 ∧ p₀ 2 = 0 := by simp [p₀, EuclideanSpace.single]
  rw [(exx6_shapeOp_and_kappaForm c₄ p₀).2.2.2.2.2.2.2.2, hp.1, hp.2]
  intro h
  have hexp : Real.exp (-1 : ℝ) < Real.exp (1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Explicit verification that `prop:5a` (`eq32`, `eq34`, `eq33ab_1`, `eq33ab_2`, `eq33`) and
`prop:8a` (`eq40`, `eq42`) hold on `exx6` inside `exx2` (`main.tex:913`). -/
theorem exx6_prop5a_and_prop8a (c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace (𝓡 3) x) :
    let ι := immEx5 c₄
    let hinj := hinj_immEx5 c₄
    let Nvec := unitNormalEx6 c₄
    inducedCov gEx1 ι hinj covEx2 (hypXi gEx1 ι hinj SEx1 Nvec) x u =
        -hypPhi gEx1 ι hinj SEx1 x (shapeOp gEx1 ι hinj covEx2 x (Nvec x) u) +
          kappaForm gEx1 ι hinj covEx2 Nvec x u • hypXi gEx1 ι hinj SEx1 Nvec x ∧
      inducedCov gEx1 ι hinj covEx2Dual (hypXi gEx1 ι hinj SEx1.dual Nvec) x u =
        -hypPhi gEx1 ι hinj SEx1.dual x (shapeOp gEx1 ι hinj covEx2Dual x (Nvec x) u) -
          kappaForm gEx1 ι hinj covEx2 Nvec x u • hypXi gEx1 ι hinj SEx1.dual Nvec x ∧
      hypEta gEx1 ι hinj SEx1 Nvec x (shapeOp gEx1 ι hinj covEx2Dual x (Nvec x) u) +
          hypEtaStar gEx1 ι hinj SEx1 Nvec x (shapeOp gEx1 ι hinj covEx2 x (Nvec x) u) = 0 ∧
      shapeOp gEx1 ι hinj covEx2 x (Nvec x) (hypXi gEx1 ι hinj SEx1.dual Nvec x) +
          shapeOp gEx1 ι hinj covEx2Dual x (Nvec x) (hypXi gEx1 ι hinj SEx1 Nvec x) = 0 ∧
      kappaForm gEx1 ι hinj covEx2 Nvec x u =
          hypEtaStar gEx1 ι hinj SEx1 Nvec x
            (inducedCov gEx1 ι hinj covEx2 (hypXi gEx1 ι hinj SEx1 Nvec) x u) ∧
      kappaForm gEx1 ι hinj covEx2 Nvec x u =
          -hypEta gEx1 ι hinj SEx1 Nvec x
            (inducedCov gEx1 ι hinj covEx2Dual (hypXi gEx1 ι hinj SEx1.dual Nvec) x u) ∧
      covDerivF gEx1 ι hinj covEx2 SEx1 x u v =
        (gEx5 c₄).inner x (shapeOp gEx1 ι hinj covEx2Dual x (Nvec x) u) v •
            hypXi gEx1 ι hinj SEx1 Nvec x +
          hypEtaStar gEx1 ι hinj SEx1 Nvec x v • shapeOp gEx1 ι hinj covEx2 x (Nvec x) u ∧
      covDerivF gEx1 ι hinj covEx2Dual SEx1.dual x u v =
        (gEx5 c₄).inner x (shapeOp gEx1 ι hinj covEx2 x (Nvec x) u) v •
            hypXi gEx1 ι hinj SEx1.dual Nvec x +
          hypEta gEx1 ι hinj SEx1 Nvec x v •
            shapeOp gEx1 ι hinj covEx2Dual x (Nvec x) u := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 := by simp
  have hNdiff := contMDiff_unitNormalEx6 c₄
  have hNn := isNormalVector_unitNormalEx6 c₄
  have hNunit := gEx1_inner_unitNormalEx6 c₄
  have htan := isTangentialHypersurface_exx6 c₄
  have hloc := isLocallyProductLike_exx2
  refine ⟨
    eq32 gEx1 _ _ hdim covEx2 SEx1 hloc hNdiff hNn hNunit htan x u,
    by simpa only [← covEx2Dual_def] using
      eq34 gEx1 _ _ hdim covEx2 SEx1 hloc hNdiff hNn hNunit htan x u,
    by simpa only [← covEx2Dual_def] using
      eq33ab_1 gEx1 _ _ hdim covEx2 SEx1 hloc hNdiff hNn hNunit htan x u,
    by simpa only [← covEx2Dual_def] using
      eq33ab_2 gEx1 _ _ hdim covEx2 SEx1 hloc hNdiff hNn hNunit htan x,
    (eq33 gEx1 _ _ hdim covEx2 SEx1 hloc hNdiff hNn hNunit htan x u).1,
    by simpa only [← covEx2Dual_def] using
      (eq33 gEx1 _ _ hdim covEx2 SEx1 hloc hNdiff hNn hNunit htan x u).2,
    by simpa only [← covEx2Dual_def, gEx5] using
      eq40 gEx1 _ _ hdim covEx2 SEx1 hloc hNdiff hNn hNunit htan x u v,
    by simpa only [← covEx2Dual_def, gEx5] using
      eq42 gEx1 _ _ hdim covEx2 SEx1 hloc hNdiff hNn hNunit htan x u v⟩

end ExampleSection5

end Papers.arxiv_2212_02862

end
