module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2211_10323.Minkowski3

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.LinearAlgebra.Reflection

/-!
# Möbius Inversion in Minkowski 3-Space and Compactness Theorem

This module formalizes the Möbius inversion $i_M$ on $\mathbb{R}^3_1$ from Section 3 of
Marco Antônio do Couto Fernandes, "Möbius inversion of surfaces in the Minkowski 3-space"
(`arXiv:2211.10323`), including its involution and fixed-point/antipodal properties on
`deSitterSphere` and `hyperbolicPlane`, Lorentz reflection differential, smooth diffeomorphisms on
`lightConeᶜ`, `regionR1`, and `regionR2`–`regionR3`, and Theorem `\ref{prop:inv_compac}` on
compact surfaces.

## Main declarations

- `Papers.arxiv_2211_10323.mobiusInv`, `Papers.arxiv_2211_10323.mobiusInvSet`,
  `Papers.arxiv_2211_10323.mobiusInv_mobiusInv`,
  `Papers.arxiv_2211_10323.mobiusInv_eq_self_of_mem_deSitterSphere`,
  `Papers.arxiv_2211_10323.mobiusInv_eq_neg_of_mem_hyperbolicPlane`,
  `Papers.arxiv_2211_10323.contDiffAt_mobiusInv`, `Papers.arxiv_2211_10323.lorentzRefl`,
  `Papers.arxiv_2211_10323.det_lorentzRefl`, `Papers.arxiv_2211_10323.hasFDerivAt_mobiusInv`
- `Papers.arxiv_2211_10323.mobiusInvComplDiffeomorph`,
  `Papers.arxiv_2211_10323.mobiusInvR1Diffeomorph`,
  `Papers.arxiv_2211_10323.mobiusInvR23Diffeomorph`
- `Papers.arxiv_2211_10323.mobiusInvSet_eq_image_of_isCompact`,
  `Papers.arxiv_2211_10323.disjoint_mobiusInvSet_lightCone_of_isCompact`,
  `Papers.arxiv_2211_10323.isBounded_mobiusInvSet_iff_disjoint_lightCone`
- `Papers.arxiv_2211_10323.mobiusInv_e2_ne_e2` (counterexample to $\mathbb{H}^2$ fixed-point
  remark)

## Source correspondence

- `arXiv:2211.10323`, Section 3: `mobiusInv`, `mobiusInvSet`,
  `mobiusInvComplDiffeomorph`, `mobiusInvR1Diffeomorph`, `mobiusInvR23Diffeomorph`.
- `arXiv:2211.10323`, Section 3:
  `mobiusInvSet_eq_image_of_isCompact`, `disjoint_mobiusInvSet_lightCone_of_isCompact`,
  `isBounded_mobiusInvSet_iff_disjoint_lightCone`.

## Formalization notes

- In `arXiv:2211.10323v1`, Section 3 (`M_bius_Inversion.tex:325`, following equation `\ref{eq:Ri}`),
  the paper states that points on the hyperbolic plane $\mathbb{H}^2$ are fixed points of $i_M$
  (and swaps the quadric labels in the prose relative to Figure `\ref{fig:mobius_inv_R31}`).
  Because $\langle q, q \rangle = -1$ on $\mathbb{H}^2$, we instead have $i_M(q) = -q \neq q$ for
  every $q \in \mathbb{H}^2$, so $i_M$ exchanges the two sheets $\mathbb{H}^2 \cap R_2$ and
  $\mathbb{H}^2 \cap R_3$ (`mobiusInv_eq_neg_of_mem_hyperbolicPlane`, witnessed by
  `mobiusInv_e2_ne_e2` and `not_forall_mobiusInv_eq_self_hyperbolicPlane`), while
  $\mathbb{S}^2_1 \subset R_1$ is fixed pointwise (`mobiusInv_eq_self_of_mem_deSitterSphere`).
-/

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

/-! ### 3. Möbius Inversion, Reflection Differential, and Diffeomorphisms -/

section MobiusInversion

/-- Möbius inversion $i_M(p) = p / \langle p, p \rangle$ on $\mathbb{R}^3_1 \setminus LC$,
extended by `0` on `lightCone` via Mathlib's totalized `0⁻¹ = 0`. -/
noncomputable def mobiusInv (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (minkowskiInner p p)⁻¹ • p

/-- Definitional unfolding of `mobiusInv`. -/
theorem mobiusInv_def (p : EuclideanSpace ℝ (Fin 3)) :
    mobiusInv p = (minkowskiInner p p)⁻¹ • p := rfl

/-- Coordinate-scalar evaluation formula for `mobiusInv`. -/
@[simp, grind =] theorem mobiusInv_apply (p : EuclideanSpace ℝ (Fin 3)) :
    mobiusInv p = (minkowskiInner p p)⁻¹ • p := rfl

/-- Möbius inversion of a set $F \subseteq \mathbb{R}^3_1$:
`mobiusInvSet F = closure (mobiusInv '' (F \ lightCone))`. -/
noncomputable def mobiusInvSet (F : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  closure (mobiusInv '' (F \ lightCone))

/-- Definitional unfolding of `mobiusInvSet`. -/
theorem mobiusInvSet_def (F : Set (EuclideanSpace ℝ (Fin 3))) :
    mobiusInvSet F = closure (mobiusInv '' (F \ lightCone)) := rfl

/-- Quadratic scaling of `minkowskiInner` under `mobiusInv`:
`minkowskiInner (mobiusInv p) (mobiusInv p) = (minkowskiInner p p)⁻¹`. -/
theorem minkowskiInner_mobiusInv (p : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (mobiusInv p) (mobiusInv p) = (minkowskiInner p p)⁻¹ := by
  rw [mobiusInv_def, minkowskiInner_smul_left, minkowskiInner_smul_right]
  by_cases h : minkowskiInner p p = 0
  · rw [h]; simp
  · field_simp [h]

/-- Reciprocal identity for the Minkowski norm under `mobiusInv`. -/
theorem minkowskiNorm_mobiusInv (p : EuclideanSpace ℝ (Fin 3)) :
    minkowskiNorm (mobiusInv p) = (minkowskiNorm p)⁻¹ := by
  rw [minkowskiNorm_def, minkowskiNorm_def, PseudoEuclidean.signedNorm_def,
    PseudoEuclidean.signedNorm_def, ← minkowskiInner_def, ← minkowskiInner_def,
    minkowskiInner_mobiusInv, abs_inv, Real.sqrt_inv]

/-- `mobiusInv` maps `lightConeᶜ` into `lightConeᶜ`. -/
theorem mobiusInv_mem_compl_lightCone {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ lightCone) :
    mobiusInv p ∉ lightCone := by
  rw [mem_lightCone_iff, minkowskiInner_mobiusInv, inv_eq_zero]
  exact hp

/-- Involution identity `mobiusInv (mobiusInv p) = p` off the light cone. -/
theorem mobiusInv_mobiusInv {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ lightCone) :
    mobiusInv (mobiusInv p) = p := by
  have hne : minkowskiInner p p ≠ 0 := hp
  rw [mobiusInv_def, minkowskiInner_mobiusInv, inv_inv, mobiusInv_def, smul_smul,
    mul_inv_cancel₀ hne, one_smul]

/-- Points on the de Sitter sphere are fixed points of `mobiusInv`. -/
theorem mobiusInv_eq_self_of_mem_deSitterSphere {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ deSitterSphere) : mobiusInv q = q := by
  rw [mobiusInv_def, mem_deSitterSphere_iff.mp hq, inv_one, one_smul]

/-- Points on the hyperbolic plane are mapped to their antipodes (`mobiusInv q = -q`). -/
theorem mobiusInv_eq_neg_of_mem_hyperbolicPlane {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ hyperbolicPlane) : mobiusInv q = -q := by
  rw [mobiusInv_def, mem_hyperbolicPlane_iff.mp hq, inv_neg, inv_one, neg_one_smul]

/-- `mobiusInv` maps `regionR1` into `regionR1`. -/
theorem mobiusInv_mem_regionR1 {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ regionR1) :
    mobiusInv p ∈ regionR1 := by
  rw [mem_regionR1_iff, minkowskiInner_mobiusInv]
  exact inv_pos.mpr (mem_regionR1_iff.mp hp)

/-- `mobiusInv` maps `regionR2` into `regionR3`. -/
theorem mobiusInv_mem_regionR3_of_regionR2 {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ regionR2) :
    mobiusInv p ∈ regionR3 := by
  obtain ⟨hneg, hpos⟩ := mem_regionR2_iff.mp hp
  rw [mem_regionR3_iff, minkowskiInner_mobiusInv]
  refine ⟨inv_lt_zero.mpr hneg, ?_⟩
  rw [mobiusInv_def, PiLp.smul_apply, smul_eq_mul]
  exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr hneg) hpos

/-- `mobiusInv` maps `regionR3` into `regionR2`. -/
theorem mobiusInv_mem_regionR2_of_regionR3 {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ regionR3) :
    mobiusInv p ∈ regionR2 := by
  obtain ⟨hneg, hp2⟩ := mem_regionR3_iff.mp hp
  rw [mem_regionR2_iff, minkowskiInner_mobiusInv]
  refine ⟨inv_lt_zero.mpr hneg, ?_⟩
  rw [mobiusInv_def, PiLp.smul_apply, smul_eq_mul]
  exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hneg) hp2

/-- Analytic smoothness (`ContDiffAt ℝ ⊤`) of `mobiusInv` at every point off `lightCone`. -/
theorem contDiffAt_mobiusInv {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ lightCone) :
    ContDiffAt ℝ ⊤ mobiusInv p :=
  (((contDiff_minkowskiInner_self ⊤).contDiffAt).inv hp).smul contDiffAt_id

/-- Lorentz reflection across the Minkowski orthogonal complement `pᗮ`, given by
`v ↦ v - (2 * minkowskiInner p v / minkowskiInner p p) • p`. -/
noncomputable def lorentzRefl (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    ((2 / minkowskiInner p p) • minkowskiBilinCLM p).smulRight p

/-- Definitional unfolding of `lorentzRefl`. -/
theorem lorentzRefl_def (p : EuclideanSpace ℝ (Fin 3)) :
    lorentzRefl p = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      ((2 / minkowskiInner p p) • minkowskiBilinCLM p).smulRight p := rfl

/-- Evaluation formula `lorentzRefl p v = v - (2 * minkowskiInner p v / minkowskiInner p p) • p`. -/
@[simp, grind =] theorem lorentzRefl_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    lorentzRefl p v = v - (2 * minkowskiInner p v / minkowskiInner p p) • p := by
  rw [lorentzRefl_def]
  simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply, smul_apply, minkowskiBilinCLM_apply, smul_eq_mul]
  ring_nf

/-- Involution identity `lorentzRefl p (lorentzRefl p v) = v` for `p ∉ lightCone`. -/
theorem lorentzRefl_lorentzRefl {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ lightCone)
    (v : EuclideanSpace ℝ (Fin 3)) :
    lorentzRefl p (lorentzRefl p v) = v := by
  have hne : minkowskiInner p p ≠ 0 := hp
  have hinn : minkowskiInner p (lorentzRefl p v) = -minkowskiInner p v := by
    rw [lorentzRefl_apply, minkowskiInner_sub_right, minkowskiInner_smul_right]
    field_simp [hne]; ring
  have hcoeff : 2 * minkowskiInner p v / minkowskiInner p p +
      2 * -minkowskiInner p v / minkowskiInner p p = 0 := by ring
  rw [lorentzRefl_apply, hinn, lorentzRefl_apply, sub_sub, ← add_smul, hcoeff, zero_smul, sub_zero]

/-- `lorentzRefl p` preserves `minkowskiInner` for every `p ∉ lightCone`. -/
theorem minkowskiInner_lorentzRefl {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ lightCone)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (lorentzRefl p u) (lorentzRefl p v) = minkowskiInner u v := by
  have hne : minkowskiInner p p ≠ 0 := hp
  rw [lorentzRefl_apply, lorentzRefl_apply, minkowskiInner_sub_left, minkowskiInner_sub_right,
    minkowskiInner_sub_right, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_comm u p]
  field_simp [hne]; ring

/-- The determinant of `lorentzRefl p` equals `-1` for every `p ∉ lightCone`. -/
theorem det_lorentzRefl {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ lightCone) :
    LinearMap.det (lorentzRefl p).toLinearMap = -1 := by
  have hne : minkowskiInner p p ≠ 0 := hp
  let f : Module.Dual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (2 / minkowskiInner p p) • minkowskiBilin p
  have hf : f p = 2 := by
    change (2 / minkowskiInner p p) * minkowskiBilin p p = 2
    rw [← minkowskiInner_eq_minkowskiBilin, div_mul_cancel₀ _ hne]
  have heq : (lorentzRefl p).toLinearMap = (Module.reflection hf : _ ≃ₗ[ℝ] _).toLinearMap := by
    ext1 v
    rw [ContinuousLinearMap.coe_coe, lorentzRefl_apply]
    change _ = Module.preReflection p f v
    rw [Module.preReflection_apply]
    have hfv : f v = 2 * minkowskiInner p v / minkowskiInner p p := by
      change (2 / minkowskiInner p p) * minkowskiBilin p v = _
      rw [← minkowskiInner_eq_minkowskiBilin]; ring
    rw [hfv]
  rw [heq, ← LinearEquiv.coe_det, Module.det_reflection hf]
  rfl

/-- Exact Fréchet derivative of `mobiusInv` off `lightCone`:
`HasFDerivAt mobiusInv ((minkowskiInner p p)⁻¹ • lorentzRefl p) p`. -/
theorem hasFDerivAt_mobiusInv {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ lightCone) :
    HasFDerivAt mobiusInv ((minkowskiInner p p)⁻¹ • lorentzRefl p) p := by
  have hne : minkowskiInner p p ≠ 0 := hp
  have hinv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ (minkowskiInner q q)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (minkowskiInner p p)⁻¹
        (minkowskiInner p p)⁻¹).comp ((2 : ℝ) • minkowskiBilinCLM p)) p :=
    HasFDerivAt.comp (f := fun q : EuclideanSpace ℝ (Fin 3) ↦ minkowskiInner q q) p
      (hasFDerivAt_inv' hne) (hasFDerivAt_minkowskiInner_self p)
  have hsmul := hinv.smul (hasFDerivAt_id p)
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have h1 : (((-ContinuousLinearMap.mulLeftRight ℝ ℝ (minkowskiInner p p)⁻¹
      (minkowskiInner p p)⁻¹).comp ((2 : ℝ) • minkowskiBilinCLM p)).smulRight (id p)) v =
      -((minkowskiInner p p)⁻¹ * (2 * minkowskiInner p v) * (minkowskiInner p p)⁻¹) • p := by
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.mulLeftRight_apply, smul_apply, id_eq,
      minkowskiBilinCLM_apply, smul_eq_mul, neg_smul]
  have h2 : (minkowskiInner p p)⁻¹ * (2 * minkowskiInner p v) * (minkowskiInner p p)⁻¹ =
      (minkowskiInner p p)⁻¹ * (2 * minkowskiInner p v / minkowskiInner p p) := by
    field_simp [hne]
  rw [add_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq, h1, smul_apply,
    lorentzRefl_apply, smul_sub, smul_smul, sub_eq_add_neg, h2, neg_smul]

/-- Charted space instance on the open subset `lightConeᶜ` induced from `Opens`. -/
noncomputable instance instChartedSpaceLightConeCompl :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(lightConeᶜ) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3))
    (⟨lightConeᶜ, isClosed_lightCone.isOpen_compl⟩ : TopologicalSpace.Opens _))

/-- Smooth manifold instance on `lightConeᶜ`. -/
instance instIsManifoldLightConeCompl :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ↥(lightConeᶜ) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    (⟨lightConeᶜ, isClosed_lightCone.isOpen_compl⟩ : TopologicalSpace.Opens _))

/-- Charted space instance on `regionR1` induced from `Opens`. -/
noncomputable instance instChartedSpaceRegionR1 :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥regionR1 :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3))
    (⟨regionR1, isOpen_regionR1⟩ : TopologicalSpace.Opens _))

/-- Smooth manifold instance on `regionR1`. -/
instance instIsManifoldRegionR1 :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ↥regionR1 :=
  inferInstanceAs (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    (⟨regionR1, isOpen_regionR1⟩ : TopologicalSpace.Opens _))

/-- Charted space instance on `regionR2` induced from `Opens`. -/
noncomputable instance instChartedSpaceRegionR2 :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥regionR2 :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3))
    (⟨regionR2, isOpen_regionR2⟩ : TopologicalSpace.Opens _))

/-- Smooth manifold instance on `regionR2`. -/
instance instIsManifoldRegionR2 :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ↥regionR2 :=
  inferInstanceAs (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    (⟨regionR2, isOpen_regionR2⟩ : TopologicalSpace.Opens _))

/-- Charted space instance on `regionR3` induced from `Opens`. -/
noncomputable instance instChartedSpaceRegionR3 :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥regionR3 :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3))
    (⟨regionR3, isOpen_regionR3⟩ : TopologicalSpace.Opens _))

/-- Smooth manifold instance on `regionR3`. -/
instance instIsManifoldRegionR3 :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ↥regionR3 :=
  inferInstanceAs (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    (⟨regionR3, isOpen_regionR3⟩ : TopologicalSpace.Opens _))

private lemma contMDiff_open_mobiusInv
    (U V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (f : U → V) (hf : ∀ p : U, (f p : EuclideanSpace ℝ (Fin 3)) = mobiusInv p.1)
    (hcU : ∀ p ∈ U, p ∉ lightCone) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff V]
  intro p
  have hcomp : (Subtype.val ∘ f : U → EuclideanSpace ℝ (Fin 3)) = mobiusInv ∘ Subtype.val :=
    funext fun q ↦ hf q
  rw [hcomp]
  exact (((contDiffAt_mobiusInv (hcU p.1 p.2)).of_le le_top).contMDiffAt).comp p
    (contMDiff_subtype_val (U := U) p)

/-- Möbius inversion as a smooth diffeomorphism on `lightConeᶜ`. -/
noncomputable def mobiusInvComplDiffeomorph :
    (lightConeᶜ : Set (EuclideanSpace ℝ (Fin 3)))
      ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
    (lightConeᶜ : Set (EuclideanSpace ℝ (Fin 3))) where
  toFun p := ⟨mobiusInv p.1, mobiusInv_mem_compl_lightCone p.2⟩
  invFun p := ⟨mobiusInv p.1, mobiusInv_mem_compl_lightCone p.2⟩
  left_inv p := Subtype.ext (mobiusInv_mobiusInv p.2)
  right_inv p := Subtype.ext (mobiusInv_mobiusInv p.2)
  contMDiff_toFun := by
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨lightConeᶜ, isClosed_lightCone.isOpen_compl⟩
    exact contMDiff_open_mobiusInv U U _ (fun _ ↦ rfl) (fun _ hp ↦ hp)
  contMDiff_invFun := by
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨lightConeᶜ, isClosed_lightCone.isOpen_compl⟩
    exact contMDiff_open_mobiusInv U U _ (fun _ ↦ rfl) (fun _ hp ↦ hp)

/-- Underlying vector evaluation of `mobiusInvComplDiffeomorph`. -/
@[simp] theorem mobiusInvComplDiffeomorph_apply
    (p : (lightConeᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :
    (mobiusInvComplDiffeomorph p : EuclideanSpace ℝ (Fin 3)) = mobiusInv p := rfl

/-- `mobiusInvComplDiffeomorph` is its own inverse diffeomorphism. -/
@[simp] theorem mobiusInvComplDiffeomorph_symm :
    mobiusInvComplDiffeomorph.symm = mobiusInvComplDiffeomorph :=
  Diffeomorph.ext fun _ ↦ rfl

/-- Evaluation formula for `mobiusInvComplDiffeomorph.symm`. -/
@[simp] theorem mobiusInvComplDiffeomorph_symm_apply
    (p : (lightConeᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :
    (mobiusInvComplDiffeomorph.symm p : EuclideanSpace ℝ (Fin 3)) = mobiusInv p := rfl

/-- Involution law for `mobiusInvComplDiffeomorph`. -/
@[simp] theorem mobiusInvComplDiffeomorph_involutive
    (p : (lightConeᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :
    mobiusInvComplDiffeomorph (mobiusInvComplDiffeomorph p) = p :=
  mobiusInvComplDiffeomorph.symm_apply_apply p

/-- Möbius inversion as a smooth diffeomorphism `regionR1 ≃ₘ^∞ regionR1`. -/
noncomputable def mobiusInvR1Diffeomorph :
    regionR1 ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ regionR1 where
  toFun p := ⟨mobiusInv p.1, mobiusInv_mem_regionR1 p.2⟩
  invFun p := ⟨mobiusInv p.1, mobiusInv_mem_regionR1 p.2⟩
  left_inv p := Subtype.ext (mobiusInv_mobiusInv fun hlc ↦ by
    linarith [mem_regionR1_iff.mp p.2, mem_lightCone_iff.mp hlc])
  right_inv p := Subtype.ext (mobiusInv_mobiusInv fun hlc ↦ by
    linarith [mem_regionR1_iff.mp p.2, mem_lightCone_iff.mp hlc])
  contMDiff_toFun := by
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨regionR1, isOpen_regionR1⟩
    exact contMDiff_open_mobiusInv U U _ (fun _ ↦ rfl) fun _ hp hlc ↦ by
      linarith [mem_regionR1_iff.mp hp, mem_lightCone_iff.mp hlc]
  contMDiff_invFun := by
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨regionR1, isOpen_regionR1⟩
    exact contMDiff_open_mobiusInv U U _ (fun _ ↦ rfl) fun _ hp hlc ↦ by
      linarith [mem_regionR1_iff.mp hp, mem_lightCone_iff.mp hlc]

/-- Underlying vector evaluation of `mobiusInvR1Diffeomorph`. -/
@[simp] theorem mobiusInvR1Diffeomorph_apply (p : regionR1) :
    (mobiusInvR1Diffeomorph p : EuclideanSpace ℝ (Fin 3)) = mobiusInv p := rfl

/-- `mobiusInvR1Diffeomorph` is its own inverse diffeomorphism. -/
@[simp] theorem mobiusInvR1Diffeomorph_symm :
    mobiusInvR1Diffeomorph.symm = mobiusInvR1Diffeomorph :=
  Diffeomorph.ext fun _ ↦ rfl

/-- Evaluation formula for `mobiusInvR1Diffeomorph.symm`. -/
@[simp] theorem mobiusInvR1Diffeomorph_symm_apply (p : regionR1) :
    (mobiusInvR1Diffeomorph.symm p : EuclideanSpace ℝ (Fin 3)) = mobiusInv p := rfl

/-- Involution law for `mobiusInvR1Diffeomorph`. -/
@[simp] theorem mobiusInvR1Diffeomorph_involutive (p : regionR1) :
    mobiusInvR1Diffeomorph (mobiusInvR1Diffeomorph p) = p :=
  mobiusInvR1Diffeomorph.symm_apply_apply p

/-- Möbius inversion as a smooth diffeomorphism `regionR2 ≃ₘ^∞ regionR3`. -/
noncomputable def mobiusInvR23Diffeomorph :
    regionR2 ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ regionR3 where
  toFun p := ⟨mobiusInv p.1, mobiusInv_mem_regionR3_of_regionR2 p.2⟩
  invFun q := ⟨mobiusInv q.1, mobiusInv_mem_regionR2_of_regionR3 q.2⟩
  left_inv p := Subtype.ext (mobiusInv_mobiusInv fun hlc ↦ by
    linarith [(mem_regionR2_iff.mp p.2).1, mem_lightCone_iff.mp hlc])
  right_inv q := Subtype.ext (mobiusInv_mobiusInv fun hlc ↦ by
    linarith [(mem_regionR3_iff.mp q.2).1, mem_lightCone_iff.mp hlc])
  contMDiff_toFun := by
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨regionR2, isOpen_regionR2⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨regionR3, isOpen_regionR3⟩
    exact contMDiff_open_mobiusInv U V _ (fun _ ↦ rfl) fun _ hp hlc ↦ by
      linarith [(mem_regionR2_iff.mp hp).1, mem_lightCone_iff.mp hlc]
  contMDiff_invFun := by
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨regionR2, isOpen_regionR2⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨regionR3, isOpen_regionR3⟩
    exact contMDiff_open_mobiusInv V U _ (fun _ ↦ rfl) fun _ hq hlc ↦ by
      linarith [(mem_regionR3_iff.mp hq).1, mem_lightCone_iff.mp hlc]

/-- Underlying vector evaluation of `mobiusInvR23Diffeomorph`. -/
@[simp] theorem mobiusInvR23Diffeomorph_apply (p : regionR2) :
    (mobiusInvR23Diffeomorph p : EuclideanSpace ℝ (Fin 3)) = mobiusInv p := rfl

/-- Evaluation formula for `mobiusInvR23Diffeomorph.symm : regionR3 → regionR2`. -/
@[simp] theorem mobiusInvR23Diffeomorph_symm_apply (q : regionR3) :
    (mobiusInvR23Diffeomorph.symm q : EuclideanSpace ℝ (Fin 3)) = mobiusInv q := rfl

end MobiusInversion

/-! ### 4. Compactness and Boundedness Theorem (`\ref{prop:inv_compac}`) -/

section CompactnessTheorem

private lemma abs_minkowskiInner_ge_of_norm_mobiusInv_le {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ lightCone) {R : ℝ} (hR : 0 < R) (hle : ‖mobiusInv q‖ ≤ R) :
    1 / R ^ 2 ≤ |minkowskiInner q q| := by
  have hnorm_inv : (minkowskiNorm q)⁻¹ ≤ R := by
    rw [← minkowskiNorm_mobiusInv]
    exact (minkowskiNorm_le_norm (mobiusInv q)).trans hle
  have hpos : 0 < minkowskiNorm q := by
    rw [minkowskiNorm_def, PseudoEuclidean.signedNorm_pos_iff, ← minkowskiInner_def]
    exact hq
  have hge : 1 / R ≤ minkowskiNorm q := by
    rw [div_le_iff₀ hR]
    calc (1 : ℝ) = minkowskiNorm q * (minkowskiNorm q)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ minkowskiNorm q * R := mul_le_mul_of_nonneg_left hnorm_inv hpos.le
  have hsq : (1 / R) ^ 2 ≤ minkowskiNorm q ^ 2 :=
    pow_le_pow_left₀ (div_nonneg zero_le_one hR.le) hge 2
  rwa [sq_minkowskiNorm, div_pow, one_pow] at hsq

private lemma notMem_lightCone_of_inv_sq_le {q : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 < R) (hq : 1 / R ^ 2 ≤ |minkowskiInner q q|) : q ∉ lightCone := fun h0 ↦ by
  rw [mem_lightCone_iff.mp h0, abs_zero] at hq
  have hpos : (0 : ℝ) < 1 / R ^ 2 := by positivity
  linarith

/-- **Theorem `\ref{prop:inv_compac}` (1)**: If `S ⊆ ℝ^3_1` is compact, then `mobiusInv '' (S \ LC)`
is already closed, so `mobiusInvSet S = mobiusInv '' (S \ lightCone)`. -/
theorem mobiusInvSet_eq_image_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCompact S) : mobiusInvSet S = mobiusInv '' (S \ lightCone) := by
  refine Set.Subset.antisymm ?_ subset_closure
  intro y hy
  let R : ℝ := ‖y‖ + 1
  have hR : 0 < R := by positivity
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    S ∩ {q | 1 / R ^ 2 ≤ |minkowskiInner q q|}
  have hK_closed : IsClosed {q : EuclideanSpace ℝ (Fin 3) | 1 / R ^ 2 ≤ |minkowskiInner q q|} :=
    isClosed_le continuous_const continuous_minkowskiInner_self.abs
  have hK_compact : IsCompact K := hS.inter_right hK_closed
  have hK_cont : ContinuousOn mobiusInv K := fun q hq ↦
    (contDiffAt_mobiusInv (notMem_lightCone_of_inv_sq_le hR hq.2)).continuousAt.continuousWithinAt
  have himg_closed : IsClosed (mobiusInv '' K) :=
    (hK_compact.image_of_continuousOn hK_cont).isClosed
  have hy_mem_cl : y ∈ closure (mobiusInv '' K) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨q, hqS, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hy (min ε 1) (lt_min hε one_pos)
    have hz_ball : ‖mobiusInv q‖ ≤ R := by
      have hd : dist (mobiusInv q) y < 1 := by
        rw [dist_comm]
        exact hz.trans_le (min_le_right ε 1)
      have htri : ‖mobiusInv q‖ ≤ ‖mobiusInv q - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (mobiusInv q - y) y
      rw [← dist_eq_norm] at htri
      linarith
    have hqK : q ∈ K := ⟨hqS.1, abs_minkowskiInner_ge_of_norm_mobiusInv_le hqS.2 hR hz_ball⟩
    exact ⟨mobiusInv q, ⟨q, hqK, rfl⟩, hz.trans_le (min_le_left ε 1)⟩
  rw [himg_closed.closure_eq] at hy_mem_cl
  obtain ⟨q, hqK, rfl⟩ := hy_mem_cl
  exact ⟨q, ⟨hqK.1, notMem_lightCone_of_inv_sq_le hR hqK.2⟩, rfl⟩

/-- **Theorem `\ref{prop:inv_compac}` (2)**: For any compact set `S ⊆ ℝ^3_1`, `mobiusInvSet S` is
disjoint from the light cone. -/
theorem disjoint_mobiusInvSet_lightCone_of_isCompact {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCompact S) : Disjoint (mobiusInvSet S) lightCone := by
  rw [mobiusInvSet_eq_image_of_isCompact hS, Set.disjoint_left]
  rintro _ ⟨p, ⟨_, hpc⟩, rfl⟩
  exact mobiusInv_mem_compl_lightCone hpc

private lemma false_of_isMaxOn_lightCone_slice
    {S U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hSU : S ∩ U = S ∩ lightCone)
    (hS_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 2 S)
    {p : EuclideanSpace ℝ (Fin 3)} (hpS : p ∈ S) (hpLC : p ∈ lightCone)
    (hpmax : IsMaxOn (fun q ↦ ‖q‖ ^ 2) (S ∩ lightCone) p) : False := by
  obtain ⟨_, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_iff
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 2 S).mp hS_sub
  obtain ⟨e, hpsrc, hslice, he, hesymm⟩ := hcharts p hpS
  let F2 := Fin 2 → ℝ
  let F1 := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 2) → ℝ
  have hep2 : (e p).2 = 0 := (hslice p hpsrc).1 hpS
  let a : F2 := (e p).1
  let g : F2 → EuclideanSpace ℝ (Fin 3) := fun x ↦ e.symm (x, 0)
  have hep : (a, (0 : F1)) = e p := Prod.ext rfl hep2.symm
  have ha_tgt : (a, (0 : F1)) ∈ e.target := hep ▸ e.map_source hpsrc
  have hga : g a = p := by change e.symm (a, (0 : F1)) = p; rw [hep, e.left_inv hpsrc]
  have hpair_cont : Continuous (fun x : F2 ↦ (x, (0 : F1))) :=
    continuous_id.prodMk continuous_const
  have hg_diff : DifferentiableAt ℝ g a :=
    ((contMDiffAt_iff_contDiffAt.1 (hesymm.contMDiffAt (e.open_target.mem_nhds ha_tgt))).comp a
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt one_ne_zero
  have hcont_g : ContinuousAt g a := hg_diff.continuousAt
  let W : Set F2 := {x | (x, (0 : F1)) ∈ e.target ∧ g x ∈ U}
  have haU : g a ∈ U := by
    have hpU : p ∈ S ∩ U := hSU.symm ▸ ⟨hpS, hpLC⟩
    rw [hga]
    exact hpU.2
  have hW_mem : W ∈ 𝓝 a := Filter.inter_mem
    ((e.open_target.preimage hpair_cont).mem_nhds ha_tgt)
    (hcont_g.preimage_mem_nhds (hU.mem_nhds haU))
  let L : F2 →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ g a
  have hL_inj : Function.Injective L := by
    have he_cd : ContDiffAt ℝ 1 e p :=
      contMDiffAt_iff_contDiffAt.1 (he.contMDiffAt (e.open_source.mem_nhds hpsrc))
    have he_fst_diff : DifferentiableAt ℝ (fun q ↦ (e q).1) p :=
      (contDiffAt_fst.comp p he_cd).differentiableAt one_ne_zero
    have hcomp_deriv :
        HasFDerivAt (fun x ↦ (e (g x)).1) ((fderiv ℝ (fun q ↦ (e q).1) p).comp L) a := by
      have h1 : HasFDerivAt (fun q ↦ (e q).1) (fderiv ℝ (fun q ↦ (e q).1) p) (g a) := by
        rw [hga]; exact he_fst_diff.hasFDerivAt
      exact h1.comp a hg_diff.hasFDerivAt
    have hid_deriv : HasFDerivAt (fun x ↦ (e (g x)).1) (ContinuousLinearMap.id ℝ F2) a := by
      refine (hasFDerivAt_id a).congr_of_eventuallyEq (Filter.eventually_of_mem hW_mem ?_)
      intro x hx; change (e (e.symm (x, (0 : F1)))).1 = x; rw [e.right_inv hx.1]
    have hcomp_eq := hcomp_deriv.unique hid_deriv
    intro v₁ v₂ hv
    have h2 : (fderiv ℝ (fun q ↦ (e q).1) p).comp L v₁ =
        (fderiv ℝ (fun q ↦ (e q).1) p).comp L v₂ := congrArg (fderiv ℝ (fun q ↦ (e q).1) p) hv
    simpa [hcomp_eq] using h2
  have hg_mem_SLC : ∀ x ∈ W, g x ∈ S ∩ lightCone := fun x hx ↦ by
    rw [← hSU]
    refine ⟨(hslice (g x) (e.map_target hx.1)).2 ?_, hx.2⟩
    change (e (e.symm (x, (0 : F1)))).2 = 0
    rw [e.right_inv hx.1]
  by_cases hp0 : p = 0
  · have hg_zero : g =ᶠ[𝓝 a] 0 := Filter.eventually_of_mem hW_mem fun x hx ↦ by
      have hle_norm : ‖g x‖ ^ 2 ≤ ‖p‖ ^ 2 := hpmax (hg_mem_SLC x hx)
      rw [hp0, norm_zero, zero_pow two_ne_zero] at hle_norm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle_norm (sq_nonneg _)))
    have hL0 : L = 0 := hg_diff.hasFDerivAt.unique
      ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) a).congr_of_eventuallyEq hg_zero)
    exact (fun h ↦ by have h0 := congrFun h 0; norm_num at h0 : (![1, 0] : F2) ≠ 0)
      (hL_inj (by simp [L, hL0]))
  · have hnorm_max : IsLocalMax (fun x ↦ ‖g x‖ ^ 2) a :=
      Filter.eventually_of_mem hW_mem fun x hx ↦
        show ‖g x‖ ^ 2 ≤ ‖g a‖ ^ 2 by rw [hga]; exact hpmax (hg_mem_SLC x hx)
    have hinner_euc : ∀ v : F2, p 0 * L v 0 + p 1 * L v 1 + p 2 * L v 2 = 0 := by
      have hd : HasFDerivAt (fun x ↦ ‖g x‖ ^ 2) ((2 : ℕ) • (innerSL ℝ (g a)).comp L) a :=
        HasFDerivAt.norm_sq hg_diff.hasFDerivAt
      rw [hga] at hd
      have hzeq := hnorm_max.hasFDerivAt_eq_zero hd
      intro v
      have hz := congrArg (fun φ : F2 →L[ℝ] ℝ ↦ φ v) hzeq
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hz
      have hv0 : ⟪p, L v⟫_ℝ = 0 := by linarith
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hv0
      simp only [RCLike.inner_apply, conj_trivial] at hv0
      linarith
    have hinner_mink : ∀ v : F2, p 0 * L v 0 + p 1 * L v 1 - p 2 * L v 2 = 0 := by
      have hd : HasFDerivAt (fun x ↦ minkowskiInner (g x) (g x))
          ((2 : ℝ) • (minkowskiBilinCLM p).comp L) a := by
        have h1 := hasFDerivAt_minkowskiInner hg_diff.hasFDerivAt hg_diff.hasFDerivAt
        rw [hga] at h1
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        change minkowskiInner p (L v) + minkowskiInner p (L v) =
          (2 : ℝ) * minkowskiInner p (L v)
        ring
      have hd0 : HasFDerivAt (fun x ↦ minkowskiInner (g x) (g x)) 0 a :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) a).congr_of_eventuallyEq
          (Filter.eventually_of_mem hW_mem fun x hx ↦ mem_lightCone_iff.mp (hg_mem_SLC x hx).2)
      have heq := hd.unique hd0
      intro v
      have hv0 := congrArg (fun φ : F2 →L[ℝ] ℝ ↦ φ v) heq
      simp only [smul_apply, ContinuousLinearMap.comp_apply, minkowskiBilinCLM_apply,
        zero_apply, smul_eq_mul] at hv0
      have hmv : minkowskiInner p (L v) = 0 := by linarith
      rwa [minkowskiInner_apply] at hmv
    have hp2_ne : p 2 ≠ 0 := fun h2 ↦ by
      have hlc := mem_lightCone_iff.mp hpLC
      rw [minkowskiInner_apply, h2] at hlc
      have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      exact hp0 (by ext i; fin_cases i <;> simp [h0, h1, h2])
    have hp01_pos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
      have hlc := mem_lightCone_iff.mp hpLC
      rw [minkowskiInner_apply] at hlc
      linarith [sq_pos_of_ne_zero hp2_ne]
    let α : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ p 1 * w 0 - p 0 * w 1
    let e0 : F2 := ![1, 0]
    let e1 : F2 := ![0, 1]
    let v : F2 := if α (L e0) = 0 ∧ α (L e1) = 0 then e0 else α (L e1) • e0 - α (L e0) • e1
    have hv_ne : v ≠ 0 := by
      by_cases hα : α (L e0) = 0 ∧ α (L e1) = 0
      · simp only [v, hα, and_self, ↓reduceIte]
        intro h0
        have h00 : (1 : ℝ) = 0 := congrFun h0 0
        norm_num at h00
      · intro h0
        have hv0 : α (L e1) = 0 := by
          have h : (v 0 : ℝ) = 0 := congrFun h0 0
          simpa [v, F2, hα, e0, e1] using h
        have hv1 : -α (L e0) = 0 := by
          have h : (v 1 : ℝ) = 0 := congrFun h0 1
          simpa [v, F2, hα, e0, e1] using h
        exact hα ⟨neg_eq_zero.mp hv1, hv0⟩
    have hα_v : α (L v) = 0 := by
      by_cases hα : α (L e0) = 0 ∧ α (L e1) = 0
      · simp only [v, hα, and_self, ↓reduceIte]
      · simp only [v, hα, ↓reduceIte, map_sub, map_smul, α, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
    have hLv2 : L v 2 = 0 :=
      (mul_eq_zero.mp (by linarith [hinner_euc v, hinner_mink v] : p 2 * L v 2 = 0)).resolve_left
        hp2_ne
    have hLv01 : p 0 * L v 0 + p 1 * L v 1 = 0 := by linarith [hinner_euc v, hinner_mink v]
    have hLv0 : L v 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination p 0 * hLv01 + p 1 * hα_v :
        (p 0 ^ 2 + p 1 ^ 2) * L v 0 = 0)).resolve_left hp01_pos.ne'
    have hLv1 : L v 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination p 1 * hLv01 - p 0 * hα_v :
        (p 0 ^ 2 + p 1 ^ 2) * L v 1 = 0)).resolve_left hp01_pos.ne'
    have hLv : L v = 0 := by ext i; fin_cases i <;> simp [hLv0, hLv1, hLv2]
    exact hv_ne (hL_inj (by rw [hLv, map_zero]))

/-- **Theorem `\ref{prop:inv_compac}` (3)**: For a compact $C^1$ 2-dimensional embedded submanifold
`S ⊆ ℝ^3_1`, `mobiusInvSet S` is bounded if and only if `S` is disjoint from the light cone. -/
theorem isBounded_mobiusInvSet_iff_disjoint_lightCone
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsCompact S)
    (hS_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 2 S) :
    Bornology.IsBounded (mobiusInvSet S) ↔ Disjoint S lightCone := by
  constructor
  · intro hbdd
    by_contra hnot
    rw [Set.not_disjoint_iff] at hnot
    obtain ⟨p₀, hp₀S, hp₀LC⟩ := hnot
    obtain ⟨R, hRpos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ y ∈ mobiusInvSet S, ‖y‖ ≤ R := by
      obtain ⟨r, hr⟩ := hbdd.subset_closedBall 0
      refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), fun y hy ↦ ?_⟩
      have hdist : dist y 0 ≤ r := hr hy
      rw [dist_zero_right] at hdist
      exact hdist.trans (le_max_left r 1)
    have hlower : ∀ q ∈ S \ lightCone, 1 / R ^ 2 ≤ |minkowskiInner q q| := fun q ⟨hqS, hqLC⟩ ↦
      abs_minkowskiInner_ge_of_norm_mobiusInv_le hqLC hRpos
        (hR _ (subset_closure ⟨q, ⟨hqS, hqLC⟩, rfl⟩))
    have hcl_lower : ∀ q ∈ closure (S \ lightCone), 1 / R ^ 2 ≤ |minkowskiInner q q| :=
      fun q hq ↦ closure_minimal (fun z hz ↦ hlower z hz)
        (isClosed_le continuous_const continuous_minkowskiInner_self.abs) hq
    let U : Set (EuclideanSpace ℝ (Fin 3)) := (closure (S \ lightCone))ᶜ
    have hSU : S ∩ U = S ∩ lightCone := by
      ext q
      refine ⟨fun ⟨hqS, hqU⟩ ↦ ⟨hqS, ?_⟩, fun ⟨hqS, hqLC⟩ ↦ ⟨hqS, ?_⟩⟩
      · by_contra hqLC; exact hqU (subset_closure ⟨hqS, hqLC⟩)
      · intro hqcl
        exact notMem_lightCone_of_inv_sq_le hRpos (hcl_lower q hqcl) hqLC
    obtain ⟨p, hpSLC, hpmax⟩ := (hS.inter_right isClosed_lightCone).exists_isMaxOn
      ⟨p₀, hp₀S, hp₀LC⟩ (continuous_norm.pow 2).continuousOn
    exact false_of_isMaxOn_lightCone_slice isClosed_closure.isOpen_compl hSU hS_sub
      hpSLC.1 hpSLC.2 hpmax
  · intro hdisj
    rw [mobiusInvSet_eq_image_of_isCompact hS, hdisj.sdiff_eq_left]
    have hcont : ContinuousOn mobiusInv S := fun p hp ↦
      (contDiffAt_mobiusInv (Set.disjoint_left.mp hdisj hp)).continuousAt.continuousWithinAt
    exact (hS.image_of_continuousOn hcont).isBounded

end CompactnessTheorem

/-! ### 5. Concrete Quadric and Causal Separation Witnesses -/

section Witnesses

/-- Standard spacelike unit witness `(1, 0, 0)` on `deSitterSphere`, fixed by `mobiusInv`. -/
theorem e0_mem_deSitterSphere : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ deSitterSphere := by
  rw [mem_deSitterSphere_iff, minkowskiInner_apply]; norm_num

/-- `mobiusInv` fixes the witness `(1, 0, 0) ∈ deSitterSphere`. -/
theorem mobiusInv_e0 :
    mobiusInv (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[1, 0, 0] :=
  mobiusInv_eq_self_of_mem_deSitterSphere e0_mem_deSitterSphere

/-- `(1, 0, 0)` is spacelike. -/
theorem isSpacelike_e0 : IsSpacelike (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨fun h ↦ ?_, by rw [minkowskiInner_apply]; norm_num⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  norm_num at h0

/-- Standard timelike unit witness `(0, 0, 1)` on `hyperbolicPlane` (in `regionR2`). -/
theorem e2_mem_hyperbolicPlane : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ hyperbolicPlane := by
  rw [mem_hyperbolicPlane_iff, minkowskiInner_apply]; norm_num

/-- `(0, 0, 1)` belongs to `regionR2`, while `mobiusInv (0, 0, 1) = (0, 0, -1) ∈ regionR3`,
giving an explicit counterexample to the paper's remark that `mobiusInv` fixes `hyperbolicPlane`. -/
theorem mobiusInv_e2_ne_e2 :
    mobiusInv (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[0, 0, 1] := by
  rw [mobiusInv_eq_neg_of_mem_hyperbolicPlane e2_mem_hyperbolicPlane]
  intro h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  norm_num at h2

/-- Disproof of the remark in Section 3 (`M_bius_Inversion.tex:325`) claiming that points on
`hyperbolicPlane` are fixed by `mobiusInv`. -/
theorem not_forall_mobiusInv_eq_self_hyperbolicPlane :
    ¬ ∀ q ∈ hyperbolicPlane, mobiusInv q = q :=
  fun h ↦ mobiusInv_e2_ne_e2 (h _ e2_mem_hyperbolicPlane)

/-- `(0, 0, 1) ∈ regionR2` and `mobiusInv (0, 0, 1) ∈ regionR3`. -/
theorem e2_mem_regionR2 : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ regionR2 := by
  rw [mem_regionR2_iff, minkowskiInner_apply]
  norm_num

/-- `(0, 0, 1)` is timelike. -/
theorem isTimelike_e2 : IsTimelike (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨fun h ↦ ?_, by rw [minkowskiInner_apply]; norm_num⟩
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  norm_num at h2

/-- Standard lightlike witness `(1, 0, 1)` on `lightCone`. -/
theorem isLightlike_e0_add_e2 :
    IsLightlike (!₂[1, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨fun h ↦ ?_, by rw [minkowskiInner_apply]; norm_num⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  norm_num at h0

end Witnesses


end Papers.arxiv_2211_10323
