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

public import Papers.arxiv_2207_11141.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Surface Diffeomorphism, Immersion, and Shape-Space Carriers

Core geometric carriers for parametric surfaces on `[0, 1]²` built on
`LocallyConvex.CompactSmoothMap` and `LocallyConvex.CompactSmoothDiffeomorph`:

* `Papers.arxiv_2207_11141.SurfaceDiffPlus`: orientation-preserving boundary-preserving smooth
  diffeomorphisms of `[0, 1]²`, with automatic interior and boundary invariance for every smooth
  self-diffeomorphism of `[0, 1]²`.
* `Papers.arxiv_2207_11141.SurfaceImmersion`, `Papers.arxiv_2207_11141.SurfaceShapeSpace`:
  smooth embedded surfaces `[0, 1]² → ℝ³` with positive area scaling factor, cross-product Jacobian
  chain rule, right reparametrization action, and orbit-quotient surface shape space.

## Main declarations

* `Papers.arxiv_2207_11141.unitSquareSet`, `Papers.arxiv_2207_11141.partialX`,
  `Papers.arxiv_2207_11141.partialY`, `Papers.arxiv_2207_11141.cross3`,
  `Papers.arxiv_2207_11141.areaFactor`, `Papers.arxiv_2207_11141.unitNormal`,
  `Papers.arxiv_2207_11141.jacDet`, `Papers.arxiv_2207_11141.jacDet_eq_formula`.
* `Papers.arxiv_2207_11141.mapsTo_interior_of_diffeomorph_unitSquareSet`,
  `Papers.arxiv_2207_11141.mapsTo_frontier_of_diffeomorph_unitSquareSet`,
  `Papers.arxiv_2207_11141.SurfaceDiffPlus`.
* `Papers.arxiv_2207_11141.SurfaceImmersion`, `Papers.arxiv_2207_11141.surfaceShapeSetoid`,
  `Papers.arxiv_2207_11141.SurfaceShapeSpace`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`, ,
  , eq. (2.5), lines 264–288).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2207_11141

/-! ### 1. Unit Square, Surface Differential Operators, and `SurfaceDiffPlus` -/

/-- The closed unit square `[0, 1]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ unitIntervalSet ∧ x 1 ∈ unitIntervalSet}

theorem unitSquareSet_def :
    unitSquareSet =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ unitIntervalSet ∧ x 1 ∈ unitIntervalSet} := by
  rfl

@[simp, grind =]
theorem mem_unitSquareSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareSet ↔ (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
  simp [unitSquareSet_def]

/-- `unitSquareSet` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_unitSquareSet : IsClosed unitSquareSet :=
  (isCompact_unitIntervalSet.isClosed.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isCompact_unitIntervalSet.isClosed.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- `unitSquareSet` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSquareSet : IsCompact unitSquareSet := by
  have heq : unitSquareSet = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      Set.pi Set.univ (fun _ : Fin 2 ↦ unitIntervalSet) := by
    ext x; simp only [mem_unitSquareSet_iff, Set.mem_image, Set.mem_univ_pi, Fin.forall_fin_two,
      mem_unitIntervalSet_iff]
    exact ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin 2) ℝ x, hx,
      (EuclideanSpace.equiv (Fin 2) ℝ).symm_apply_apply x⟩,
      by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_unitIntervalSet).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

/-- `unitSquareSet` is convex over `ℝ`. -/
theorem convex_unitSquareSet : Convex ℝ unitSquareSet :=
  fun _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_unitIntervalSet hx.1 hy.1 ha hb hab, convex_unitIntervalSet hx.2 hy.2 ha hb hab⟩

/-- `unitSquareSet` has nonempty interior. -/
theorem interior_unitSquareSet_nonempty : (interior unitSquareSet).Nonempty := by
  let openSq : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}
  have hopen : IsOpen openSq :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hsub : openSq ⊆ unitSquareSet := fun _ hx ↦
    ⟨mem_unitIntervalSet_iff.mpr ⟨hx.1.1.le, hx.1.2.le⟩,
      mem_unitIntervalSet_iff.mpr ⟨hx.2.1.le, hx.2.2.le⟩⟩
  refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ ↦ 1 / 2), interior_maximal hsub hopen ?_⟩
  refine ⟨?_, ?_⟩ <;> change (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 <;> constructor <;> norm_num

/-- `unitSquareSet` satisfies `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_unitSquareSet : UniqueDiffOn ℝ unitSquareSet :=
  uniqueDiffOn_convex convex_unitSquareSet interior_unitSquareSet_nonempty

/-- First partial derivative `∂_x f` within `unitSquareSet`. -/
def partialX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) : E :=
  fderivWithin ℝ f unitSquareSet x (EuclideanSpace.single 0 1)

theorem partialX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) :
    partialX f x = fderivWithin ℝ f unitSquareSet x (EuclideanSpace.single 0 1) := by rfl

/-- Second partial derivative `∂_y f` within `unitSquareSet`. -/
def partialY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) : E :=
  fderivWithin ℝ f unitSquareSet x (EuclideanSpace.single 1 1)

theorem partialY_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) :
    partialY f x = fderivWithin ℝ f unitSquareSet x (EuclideanSpace.single 1 1) := by rfl

/-- Cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by
  rfl

/-- Surface area scaling factor `a_f(x) = ‖f_x(x) × f_y(x)‖`. -/
def areaFactor (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖cross3 (partialX f x) (partialY f x)‖

theorem areaFactor_def (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    areaFactor f x = ‖cross3 (partialX f x) (partialY f x)‖ := by rfl

/-- Unit surface normal vector `n_f(x) = a_f(x)⁻¹ • (f_x(x) × f_y(x))`. -/
def unitNormal (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (areaFactor f x)⁻¹ • cross3 (partialX f x) (partialY f x)

theorem unitNormal_def (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    unitNormal f x = (areaFactor f x)⁻¹ • cross3 (partialX f x) (partialY f x) := by rfl

/-- Jacobian determinant of `φ : ℝ² → ℝ²` within `unitSquareSet`. -/
def jacDet (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (fderivWithin ℝ φ unitSquareSet x).det

theorem jacDet_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    jacDet φ x = (fderivWithin ℝ φ unitSquareSet x).det := by rfl

private lemma vec2_decomp (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Explicit `2 × 2` Jacobian determinant formula in terms of `partialX` and `partialY`. -/
theorem jacDet_eq_formula (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    jacDet φ x = partialX φ x 0 * partialY φ x 1 - partialY φ x 0 * partialX φ x 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [jacDet, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, partialX, partialY, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

private lemma cross3_linear_comb (a b c d : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (a • u + b • v) (c • u + d • v) = (a * d - b * c) • cross3 u v := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  simp only [cross3, ContinuousLinearEquiv.apply_symm_apply, map_smul]
  change (a • WithLp.ofLp u + b • WithLp.ofLp v) ⨯₃ (c • WithLp.ofLp u + d • WithLp.ofLp v) =
    (a * d - b * c) • (WithLp.ofLp u ⨯₃ WithLp.ofLp v)
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self,
    smul_zero, add_zero, zero_add, ← cross_anticomm (WithLp.ofLp u) (WithLp.ofLp v),
    smul_neg, sub_smul, smul_smul]
  rw [sub_eq_add_neg, mul_comm c b, mul_comm d a, add_comm]

/-- Left-inverse identity on `unitSquareSet` for the zero-extensions of a smooth square
diffeomorphism and its inverse. -/
theorem diffeomorph_extend_inv_comp_eq_id
    (φ : CompactSmoothDiffeomorph unitSquareSet) :
    EqOn (φ⁻¹.toCompactContDiffMap.extend ∘ φ.toCompactContDiffMap.extend) id unitSquareSet :=
  fun x hx ↦ by
    simp only [Function.comp_apply, id_eq,
      φ.toCompactContDiffMap.extend_apply_of_mem hx, CompactDiffeomorph.toCompactContDiffMap_apply,
      φ⁻¹.toCompactContDiffMap.extend_coe, CompactDiffeomorph.inv_apply, φ.symm_apply_apply]

private lemma diffeomorph_fderivWithin_inv_comp
    (φ : CompactSmoothDiffeomorph unitSquareSet) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) :
    (fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend unitSquareSet
      (φ.toCompactContDiffMap.extend x)).comp
      (fderivWithin ℝ φ.toCompactContDiffMap.extend unitSquareSet x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hmaps : MapsTo φ.toCompactContDiffMap.extend unitSquareSet unitSquareSet := fun z hz ↦ by
    rw [φ.toCompactContDiffMap.extend_apply_of_mem hz]; exact (φ ⟨z, hz⟩).2
  have h1 := (φ⁻¹.contDiffOn_extend_toFun.differentiableOn (by simp) _
    (hmaps hx)).hasFDerivWithinAt
  have h2 := (φ.contDiffOn_extend_toFun.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hcomp := h1.comp x h2 hmaps
  have hid := (hasFDerivWithinAt_id (𝕜 := ℝ) x unitSquareSet).congr
    (diffeomorph_extend_inv_comp_eq_id φ) (diffeomorph_extend_inv_comp_eq_id φ hx)
  rw [← hcomp.fderivWithin (uniqueDiffOn_unitSquareSet x hx),
    hid.fderivWithin (uniqueDiffOn_unitSquareSet x hx)]

/-- Every smooth self-diffeomorphism of `[0, 1]²` maps `interior unitSquareSet` into itself. -/
theorem mapsTo_interior_of_diffeomorph_unitSquareSet
    (φ : CompactSmoothDiffeomorph unitSquareSet) :
    MapsTo φ.toCompactContDiffMap.extend (interior unitSquareSet) (interior unitSquareSet) := by
  intro x hx
  have hx_sq : x ∈ unitSquareSet := interior_subset hx
  have hx_nhds : unitSquareSet ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hmaps : MapsTo φ.toCompactContDiffMap.extend unitSquareSet unitSquareSet := fun z hz ↦ by
    rw [φ.toCompactContDiffMap.extend_apply_of_mem hz]; exact (φ ⟨z, hz⟩).2
  set A := fderivWithin ℝ φ.toCompactContDiffMap.extend unitSquareSet x
  set B := fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend unitSquareSet
    (φ.toCompactContDiffMap.extend x)
  have hBA := diffeomorph_fderivWithin_inv_comp φ hx_sq
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    have h := diffeomorph_fderivWithin_inv_comp φ⁻¹ (hmaps hx_sq)
    have hx_inv : φ⁻¹.toCompactContDiffMap.extend (φ.toCompactContDiffMap.extend x) = x :=
      diffeomorph_extend_inv_comp_eq_id φ hx_sq
    rwa [inv_inv, hx_inv] at h
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.equivOfInverse A B
      (fun v ↦ congrArg (· v) hBA) (fun v ↦ congrArg (· v) hAB)
  have hA_eq : (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      fderiv ℝ φ.toCompactContDiffMap.extend x := fderivWithin_of_mem_nhds hx_nhds
  have hstrict : HasStrictFDerivAt φ.toCompactContDiffMap.extend
      (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x := by
    rw [hA_eq]
    exact (φ.contDiffOn_extend_toFun.contDiffAt hx_nhds).hasStrictFDerivAt_fderiv (by simp)
  rw [mem_interior_iff_mem_nhds, ← hstrict.map_nhds_eq_of_equiv]
  exact Filter.mem_map.mpr (Filter.mem_of_superset hx_nhds hmaps)

/-- Every smooth self-diffeomorphism of `[0, 1]²` preserves `frontier unitSquareSet`. -/
theorem mapsTo_frontier_of_diffeomorph_unitSquareSet
    (φ : CompactSmoothDiffeomorph unitSquareSet) :
    MapsTo φ.toCompactContDiffMap.extend (frontier unitSquareSet) (frontier unitSquareSet) := by
  intro x hx
  have hmaps : MapsTo φ.toCompactContDiffMap.extend unitSquareSet unitSquareSet := fun z hz ↦ by
    rw [φ.toCompactContDiffMap.extend_apply_of_mem hz]; exact (φ ⟨z, hz⟩).2
  have hfr : frontier unitSquareSet = unitSquareSet \ interior unitSquareSet := by
    rw [frontier, isClosed_unitSquareSet.closure_eq]
  rw [hfr] at hx ⊢
  refine ⟨hmaps hx.1, fun hint ↦ hx.2 ?_⟩
  have hmem := mapsTo_interior_of_diffeomorph_unitSquareSet φ⁻¹ hint
  have hx_inv : φ⁻¹.toCompactContDiffMap.extend (φ.toCompactContDiffMap.extend x) = x :=
    diffeomorph_extend_inv_comp_eq_id φ hx.1
  rwa [hx_inv] at hmem

/-- Orientation-preserving `C^∞` diffeomorphisms of `[0, 1]²`, with positive Jacobian determinant
everywhere on `[0, 1]²` and boundary preservation `φ(∂Ω) ⊆ ∂Ω`. -/
structure SurfaceDiffPlus extends CompactSmoothDiffeomorph unitSquareSet where
  /-- Positive Jacobian determinant everywhere on `[0, 1]²`. -/
  jacDet_pos : ∀ x ∈ unitSquareSet,
    0 < jacDet toCompactDiffeomorph.toCompactContDiffMap.extend x
  /-- Boundary preservation `φ(s) ∈ ∂Ω` for all `s ∈ ∂Ω`. -/
  mapsTo_frontier : MapsTo toCompactDiffeomorph.toCompactContDiffMap.extend
    (frontier unitSquareSet) (frontier unitSquareSet)

namespace SurfaceDiffPlus

/-- Constructor building `SurfaceDiffPlus` from a smooth diffeomorphism of `[0, 1]²` with positive
Jacobian determinant (using automatic boundary preservation). -/
def ofJacDetPos (φ : CompactSmoothDiffeomorph unitSquareSet)
    (hpos : ∀ x ∈ unitSquareSet, 0 < jacDet φ.toCompactContDiffMap.extend x) : SurfaceDiffPlus :=
  ⟨φ, hpos, mapsTo_frontier_of_diffeomorph_unitSquareSet φ⟩

@[simp, grind =]
theorem ofJacDetPos_toCompactDiffeomorph (φ : CompactSmoothDiffeomorph unitSquareSet)
    (hpos : ∀ x ∈ unitSquareSet, 0 < jacDet φ.toCompactContDiffMap.extend x) :
    (ofJacDetPos φ hpos).toCompactDiffeomorph = φ := by rfl

@[ext]
theorem ext {φ ψ : SurfaceDiffPlus} (h : ∀ x : unitSquareSet, φ.toCompactDiffeomorph x =
    ψ.toCompactDiffeomorph x) : φ = ψ := by
  cases φ; cases ψ; simp only [mk.injEq]
  exact CompactDiffeomorph.ext h

/-- Canonical zero-extension of `φ : SurfaceDiffPlus` to `ℝ²`. -/
def extend (φ : SurfaceDiffPlus) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  φ.toCompactDiffeomorph.toCompactContDiffMap.extend

theorem extend_def (φ : SurfaceDiffPlus) :
    φ.extend = φ.toCompactDiffeomorph.toCompactContDiffMap.extend := by rfl

/-- Self-map evaluation of `φ : SurfaceDiffPlus` on `unitSquareSet`. -/
def eval (φ : SurfaceDiffPlus) (x : unitSquareSet) : unitSquareSet := φ.toCompactDiffeomorph x

theorem eval_def (φ : SurfaceDiffPlus) (x : unitSquareSet) :
    φ.eval x = φ.toCompactDiffeomorph x := by rfl

@[simp, grind =]
theorem extend_of_mem (φ : SurfaceDiffPlus) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) : φ.extend x = (φ.eval ⟨x, hx⟩).1 := by
  rw [extend_def, CompactContDiffMap.extend_apply_of_mem _ hx,
    CompactDiffeomorph.toCompactContDiffMap_apply, eval_def]

theorem extend_coe (φ : SurfaceDiffPlus) (x : unitSquareSet) : φ.extend x.1 = (φ.eval x).1 :=
  φ.extend_of_mem x.2

/-- Smoothness (`C^∞`) of `φ.extend` on `unitSquareSet`. -/
theorem contDiffOn_extend (φ : SurfaceDiffPlus) : ContDiffOn ℝ ∞ φ.extend unitSquareSet :=
  φ.toCompactDiffeomorph.contDiffOn_extend_toFun

/-- `φ.extend` maps `unitSquareSet` into `unitSquareSet`. -/
theorem mapsTo_extend (φ : SurfaceDiffPlus) : MapsTo φ.extend unitSquareSet unitSquareSet :=
  fun x hx ↦ by rw [φ.extend_of_mem hx]; exact (φ.eval ⟨x, hx⟩).2

/-- Within-set Fréchet differentiability of `φ.extend` at every `x ∈ unitSquareSet`. -/
theorem hasFDerivWithinAt_extend (φ : SurfaceDiffPlus) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) :
    HasFDerivWithinAt φ.extend (fderivWithin ℝ φ.extend unitSquareSet x) unitSquareSet x :=
  (φ.contDiffOn_extend.differentiableOn (by simp) x hx).hasFDerivWithinAt

/-- Injectivity of `φ.extend` on `unitSquareSet`. -/
theorem injOn_extend (φ : SurfaceDiffPlus) : InjOn φ.extend unitSquareSet := by
  intro x hx y hy hxy
  rw [φ.extend_of_mem hx, φ.extend_of_mem hy] at hxy
  exact congrArg Subtype.val (φ.toCompactDiffeomorph.injective (Subtype.ext hxy))

/-- Surjectivity of `φ.extend` onto `unitSquareSet`. -/
theorem image_extend (φ : SurfaceDiffPlus) : φ.extend '' unitSquareSet = unitSquareSet :=
  Subset.antisymm φ.mapsTo_extend.image_subset fun y hy ↦
    ⟨(φ.toCompactDiffeomorph.symm ⟨y, hy⟩).1, (φ.toCompactDiffeomorph.symm ⟨y, hy⟩).2, by
      rw [φ.extend_coe, eval_def, φ.toCompactDiffeomorph.apply_symm_apply]⟩

/-- Positive Jacobian determinant of `φ.extend` at every `x ∈ unitSquareSet`. -/
theorem extend_jacDet_pos (φ : SurfaceDiffPlus) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) : 0 < jacDet φ.extend x :=
  φ.jacDet_pos x hx

/-- `φ.extend` preserves `frontier unitSquareSet`. -/
theorem extend_mapsTo_frontier (φ : SurfaceDiffPlus) :
    MapsTo φ.extend (frontier unitSquareSet) (frontier unitSquareSet) :=
  φ.mapsTo_frontier

/-- `φ.extend` preserves `interior unitSquareSet`. -/
theorem extend_mapsTo_interior (φ : SurfaceDiffPlus) :
    MapsTo φ.extend (interior unitSquareSet) (interior unitSquareSet) :=
  mapsTo_interior_of_diffeomorph_unitSquareSet φ.toCompactDiffeomorph

/-- Identity orientation-preserving diffeomorphism of `[0, 1]²`. -/
def one : SurfaceDiffPlus :=
  ofJacDetPos 1 fun x hx ↦ by
    have hEq : EqOn (1 : CompactSmoothDiffeomorph unitSquareSet).toCompactContDiffMap.extend
        id unitSquareSet := fun z hz ↦ by
      rw [CompactContDiffMap.extend_apply_of_mem _ hz,
        CompactDiffeomorph.toCompactContDiffMap_apply, CompactDiffeomorph.one_apply, id_eq]
    rw [jacDet, ((hasFDerivWithinAt_id (𝕜 := ℝ) x unitSquareSet).congr hEq (hEq hx)).fderivWithin
      (uniqueDiffOn_unitSquareSet x hx), ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id]
    exact zero_lt_one

/-- Composition of orientation-preserving diffeomorphisms of `[0, 1]²`. -/
def mul (φ ψ : SurfaceDiffPlus) : SurfaceDiffPlus :=
  ofJacDetPos (φ.toCompactDiffeomorph * ψ.toCompactDiffeomorph) fun x hx ↦ by
    have hEq : EqOn
        (φ.toCompactDiffeomorph * ψ.toCompactDiffeomorph).toCompactContDiffMap.extend
        (φ.extend ∘ ψ.extend) unitSquareSet := fun z hz ↦ by
      rw [CompactContDiffMap.extend_apply_of_mem _ hz,
        CompactDiffeomorph.toCompactContDiffMap_apply, CompactDiffeomorph.mul_apply,
        Function.comp_apply, ψ.extend_of_mem hz, φ.extend_coe (ψ.eval ⟨z, hz⟩), eval_def, eval_def]
    have hcomp := (φ.hasFDerivWithinAt_extend (ψ.mapsTo_extend hx)).comp x
      (ψ.hasFDerivWithinAt_extend hx) ψ.mapsTo_extend
    rw [jacDet, (hcomp.congr hEq (hEq hx)).fderivWithin (uniqueDiffOn_unitSquareSet x hx),
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (φ.jacDet_pos (ψ.extend x) (ψ.mapsTo_extend hx)) (ψ.jacDet_pos x hx)

/-- Smooth inverse of an orientation-preserving diffeomorphism of `[0, 1]²`. -/
def inv (φ : SurfaceDiffPlus) : SurfaceDiffPlus :=
  ofJacDetPos φ.toCompactDiffeomorph⁻¹ fun y hy ↦ by
    have hfd := diffeomorph_fderivWithin_inv_comp φ.toCompactDiffeomorph⁻¹ hy
    rw [inv_inv] at hfd
    have hdet : jacDet φ.extend (φ.toCompactDiffeomorph⁻¹.toCompactContDiffMap.extend y) *
        jacDet φ.toCompactDiffeomorph⁻¹.toCompactContDiffMap.extend y = 1 := by
      simpa [jacDet, extend_def, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] using
        congrArg ContinuousLinearMap.det hfd
    have hmaps : φ.toCompactDiffeomorph⁻¹.toCompactContDiffMap.extend y ∈ unitSquareSet := by
      rw [CompactContDiffMap.extend_apply_of_mem _ hy]
      exact (φ.toCompactDiffeomorph⁻¹ ⟨y, hy⟩).2
    have hpos : 0 < jacDet φ.extend (φ.toCompactDiffeomorph⁻¹.toCompactContDiffMap.extend y) :=
      φ.jacDet_pos _ hmaps
    nlinarith

/-- Group structure on `SurfaceDiffPlus` under composition. -/
instance instGroup : Group SurfaceDiffPlus where
  one := one
  mul := mul
  inv := inv
  mul_assoc φ ψ χ := ext fun x ↦ by
    change ((φ.toCompactDiffeomorph * ψ.toCompactDiffeomorph * χ.toCompactDiffeomorph) x) = _
    rw [mul_assoc]; rfl
  one_mul φ := ext fun x ↦ by
    change ((1 * φ.toCompactDiffeomorph) x) = φ.toCompactDiffeomorph x
    simp
  mul_one φ := ext fun x ↦ by
    change ((φ.toCompactDiffeomorph * 1) x) = φ.toCompactDiffeomorph x
    simp
  inv_mul_cancel φ := ext fun x ↦ by
    change ((φ.toCompactDiffeomorph⁻¹ * φ.toCompactDiffeomorph) x) =
      (1 : CompactSmoothDiffeomorph unitSquareSet) x
    simp

@[simp, grind =]
theorem toCompactDiffeomorph_one :
    (1 : SurfaceDiffPlus).toCompactDiffeomorph = 1 := by rfl

@[simp, grind =]
theorem toCompactDiffeomorph_mul (φ ψ : SurfaceDiffPlus) :
    (φ * ψ).toCompactDiffeomorph = φ.toCompactDiffeomorph * ψ.toCompactDiffeomorph := by rfl

@[simp, grind =]
theorem toCompactDiffeomorph_inv (φ : SurfaceDiffPlus) :
    φ⁻¹.toCompactDiffeomorph = φ.toCompactDiffeomorph⁻¹ := by rfl

@[simp, grind =]
theorem one_eval (x : unitSquareSet) : (1 : SurfaceDiffPlus).eval x = x := by
  simp [eval_def]

@[simp, grind =]
theorem mul_eval (φ ψ : SurfaceDiffPlus) (x : unitSquareSet) :
    (φ * ψ).eval x = φ.eval (ψ.eval x) := by
  simp [eval_def]

@[simp, grind =]
theorem inv_eval_eval (φ : SurfaceDiffPlus) (x : unitSquareSet) :
    φ⁻¹.eval (φ.eval x) = x := by
  simp [eval_def]

@[simp, grind =]
theorem eval_inv_eval (φ : SurfaceDiffPlus) (x : unitSquareSet) :
    φ.eval (φ⁻¹.eval x) = x := by
  simp [eval_def]

end SurfaceDiffPlus

/-! ### 2. Surface Immersions, Right Reparametrization Action, and Surface Shape Space -/

/-- Pre-shape space of smooth embedded surfaces `[0, 1]² → ℝ³` with positive area scaling factor. -/
structure SurfaceImmersion extends
    CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)) where
  /-- Immersion condition `a_f(x) = ‖f_x(x) × f_y(x)‖ > 0` everywhere on `[0, 1]²`. -/
  areaFactor_pos : ∀ x ∈ unitSquareSet, 0 < areaFactor toCompactContDiffMap.extend x

namespace SurfaceImmersion

/-- `FunLike` coercion viewing `f : SurfaceImmersion` as
`unitSquareSet → EuclideanSpace ℝ (Fin 3)`. -/
instance instFunLike : FunLike SurfaceImmersion unitSquareSet (EuclideanSpace ℝ (Fin 3)) where
  coe f := f.toCompactContDiffMap
  coe_injective f₁ f₂ h := by
    cases f₁; cases f₂; simp only [mk.injEq]
    exact DFunLike.coe_injective h

@[ext]
theorem ext {f₁ f₂ : SurfaceImmersion} (h : ∀ x : unitSquareSet, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Canonical zero-extension of `f : SurfaceImmersion` to `ℝ²`. -/
def extend (f : SurfaceImmersion) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  f.toCompactContDiffMap.extend

theorem extend_def (f : SurfaceImmersion) : f.extend = f.toCompactContDiffMap.extend := by rfl

@[simp, grind =]
theorem extend_of_mem (f : SurfaceImmersion) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) : f.extend x = f ⟨x, hx⟩ :=
  f.toCompactContDiffMap.extend_apply_of_mem hx

theorem extend_coe (f : SurfaceImmersion) (x : unitSquareSet) : f.extend x.1 = f x :=
  f.extend_of_mem x.2

/-- Smoothness (`C^∞`) of `f.extend` on `unitSquareSet`. -/
theorem contDiffOn_extend (f : SurfaceImmersion) : ContDiffOn ℝ ∞ f.extend unitSquareSet :=
  f.toCompactContDiffMap.contDiffOn_extend

/-- Positive area scaling factor of `f.extend` at every `x ∈ unitSquareSet`. -/
theorem extend_areaFactor_pos (f : SurfaceImmersion) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) : 0 < areaFactor f.extend x :=
  f.areaFactor_pos x hx

/-- Within-set Fréchet differentiability of `f.extend` at every `x ∈ unitSquareSet`. -/
theorem hasFDerivWithinAt_extend (f : SurfaceImmersion) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareSet) :
    HasFDerivWithinAt f.extend (fderivWithin ℝ f.extend unitSquareSet x) unitSquareSet x :=
  (f.contDiffOn_extend.differentiableOn (by simp) x hx).hasFDerivWithinAt

/-- Exact chain rule for the cross product of partial derivatives under reparametrization:
`(f ∘ φ)_x × (f ∘ φ)_y = J_φ · ((f_x × f_y) ∘ φ)`. -/
theorem cross3_partial_comp (f : SurfaceImmersion) (φ : SurfaceDiffPlus)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hEq : EqOn g (f.extend ∘ φ.extend) unitSquareSet)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareSet) :
    cross3 (partialX g x) (partialY g x) =
      jacDet φ.extend x •
        cross3 (partialX f.extend (φ.extend x)) (partialY f.extend (φ.extend x)) := by
  have hcomp := (f.hasFDerivWithinAt_extend (φ.mapsTo_extend hx)).comp x
    (φ.hasFDerivWithinAt_extend hx) φ.mapsTo_extend
  have hfd := (hcomp.congr hEq (hEq hx)).fderivWithin (uniqueDiffOn_unitSquareSet x hx)
  set Dφ := fderivWithin ℝ φ.extend unitSquareSet x
  set Df := fderivWithin ℝ f.extend unitSquareSet (φ.extend x)
  have hX : partialX g x =
      Dφ (EuclideanSpace.single 0 1) 0 • partialX f.extend (φ.extend x) +
        Dφ (EuclideanSpace.single 0 1) 1 • partialY f.extend (φ.extend x) := by
    rw [partialX, hfd, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [vec2_decomp (Dφ (EuclideanSpace.single 0 1))]
    simp [partialX, partialY, Df]
  have hY : partialY g x =
      Dφ (EuclideanSpace.single 1 1) 0 • partialX f.extend (φ.extend x) +
        Dφ (EuclideanSpace.single 1 1) 1 • partialY f.extend (φ.extend x) := by
    rw [partialY, hfd, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [vec2_decomp (Dφ (EuclideanSpace.single 1 1))]
    simp [partialX, partialY, Df]
  rw [hX, hY, cross3_linear_comb, jacDet_eq_formula]
  simp only [partialX, partialY, Dφ]; ring_nf

/-- Right reparametrization `(f, φ) ↦ f ∘ φ` of a smooth surface immersion. -/
def reparam (f : SurfaceImmersion) (φ : SurfaceDiffPlus) : SurfaceImmersion where
  toCompactContDiffMap := CompactContDiffMap.ofContDiffOn (f.extend ∘ φ.extend)
    (f.contDiffOn_extend.comp φ.contDiffOn_extend φ.mapsTo_extend)
  areaFactor_pos x hx := by
    have hEq := CompactContDiffMap.extend_ofContDiffOn_eqOn (m := ⊤) (Ω := unitSquareSet)
      (f.extend ∘ φ.extend) (f.contDiffOn_extend.comp φ.contDiffOn_extend φ.mapsTo_extend)
    have hJ : 0 < jacDet φ.extend x := φ.jacDet_pos x hx
    rw [areaFactor, cross3_partial_comp f φ hEq hx, norm_smul, Real.norm_eq_abs, abs_of_pos hJ]
    exact mul_pos hJ (f.areaFactor_pos (φ.extend x) (φ.mapsTo_extend hx))

@[simp, grind =]
theorem reparam_apply (f : SurfaceImmersion) (φ : SurfaceDiffPlus) (x : unitSquareSet) :
    f.reparam φ x = f (φ.eval x) := by
  change (f.reparam φ).toCompactContDiffMap x = f (φ.eval x)
  simp [reparam, Function.comp_apply]

@[simp, grind =]
theorem reparam_one (f : SurfaceImmersion) : f.reparam 1 = f := by
  ext x; simp

@[simp, grind =]
theorem reparam_mul (f : SurfaceImmersion) (φ ψ : SurfaceDiffPlus) :
    f.reparam (φ * ψ) = (f.reparam φ).reparam ψ := by
  ext x; simp

/-- Right group action of `SurfaceDiffPlus` on `SurfaceImmersion` via `MulOpposite`. -/
instance instMulActionOp : MulAction SurfaceDiffPlusᵐᵒᵖ SurfaceImmersion where
  smul φ f := f.reparam φ.unop
  one_smul f := f.reparam_one
  mul_smul φ ψ f := f.reparam_mul ψ.unop φ.unop

end SurfaceImmersion

/-- Orbit equivalence relation on `SurfaceImmersion` under `SurfaceDiffPlus`. -/
@[expose] def surfaceShapeSetoid : Setoid SurfaceImmersion where
  r f₁ f₂ := ∃ φ : SurfaceDiffPlus, f₁.reparam φ = f₂
  iseqv :=
    ⟨fun f ↦ ⟨1, f.reparam_one⟩,
     fun ⟨φ, h⟩ ↦ ⟨φ⁻¹, by rw [← h, ← SurfaceImmersion.reparam_mul, mul_inv_cancel,
       SurfaceImmersion.reparam_one]⟩,
     fun ⟨φ, h₁⟩ ⟨ψ, h₂⟩ ↦ ⟨φ * ψ, by rw [SurfaceImmersion.reparam_mul, h₁, h₂]⟩⟩

@[simp, grind =]
theorem surfaceShapeSetoid_r_iff {f₁ f₂ : SurfaceImmersion} :
    surfaceShapeSetoid.r f₁ f₂ ↔ ∃ φ : SurfaceDiffPlus, f₁.reparam φ = f₂ := Iff.rfl

/-- Surface shape space `Imm([0, 1]², ℝ³) / Diff⁺([0, 1]²)` as the orbit quotient. -/
abbrev SurfaceShapeSpace : Type := Quotient surfaceShapeSetoid

end Papers.arxiv_2207_11141
