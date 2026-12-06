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

public import PaperLib.Analysis.Calculus.CompactSmoothMap.Diffeomorph
public import Papers.arxiv_2207_11141.CompositionOperators
public import Papers.arxiv_2207_11141.Defs
public import Papers.arxiv_2207_11141.SurfaceImmersion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Unit Cube Geometry, Stratified Vector Fields, and Identity Perturbations

Geometry of the $d$-dimensional unit cube $\Omega = [0, 1]^d$, the closed vector subspace
$C^m_{\mathrm{str}}(\Omega, E)$ of stratified (boundary-tangent) vector fields, the open
unit-Lipschitz neighborhood $\mathcal{V}_1$, and perturbation-of-identity cube diffeomorphisms
in any real normed space `E` equipped with `e : E ≃L[ℝ] (Fin d → ℝ)`:

* Cube geometry and facets: `cubeSet`, `unitCubePi`, `unitCubeEuclid`, `cubeSet_realFinOneEquiv`,
  `unitCubeEuclid_two_eq_unitSquareSet`, `completeSpace_of_equiv_fin`, `isClosed_cubeSet`,
  `isCompact_cubeSet`, `convex_cubeSet`, `interior_cubeSet`, `interior_cubeSet_nonempty`,
  `uniqueDiffOn_cubeSet`, `cubeFacet`, `openCubeFacet`, `closure_openCubeFacet`,
  `isConnected_openCubeFacet`, and `frontier_cubeSet`.
* Stratified vector fields: `cubeStratifiedSubmodule`, `cubeStratifiedSmooth`,
  `isClosed_cubeStratifiedSubmodule`, explicit 1D/2D characterizations
  (`mem_cubeStratifiedSubmodule_one_iff`, `mem_cubeStratifiedSubmodule_two_iff`), and comparison
  with `boundaryVanishingSubmodule` (`boundaryVanishing_le_cubeStratifiedSubmodule`,
  `boundaryVanishing_eq_cubeStratifiedSubmodule_of_one`,
  `boundaryVanishing_lt_cubeStratifiedSubmodule`).
* Unit-Lipschitz ball $\mathcal{V}_1$ and identity perturbations: `cubeUnitLip`,
  `cubeUnitLipSmooth`, `derivNorm_one_lt_one_iff_lipConst_lt_one_cube`, `isOpen_cubeUnitLip`,
  `cubeUnitLip_mem_nhds_zero`, `isOpen_image_interior_of_isUnit_fderivWithin`,
  `id_add_cube_bijective`, `ofCubeStratifiedDerivNormLtOne`, and `ofCubeUnitLipSmooth`.

## Source correspondence
* `main.tex` (`arXiv:2207.11141v2`, Section 3.2,
  lines 549–593, including Proposition 3.4 on lines 568–593).

## Formalization notes
None.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2207_11141

/-! ### 1. Unit Cube Geometry, Specializations, and Boundary Strata -/

section CubeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed unit cube `{x : E | ∀ j, e x j ∈ [0, 1]}` with respect to `e : E ≃L[ℝ] (Fin d → ℝ)`. -/
def cubeSet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) : Set E :=
  {x : E | ∀ j : Fin d, e x j ∈ Icc (0 : ℝ) 1}
theorem cubeSet_def {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeSet e = {x : E | ∀ j : Fin d, e x j ∈ Icc (0 : ℝ) 1} := by rfl
@[simp, grind =] theorem mem_cubeSet_iff {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {x : E} :
    x ∈ cubeSet e ↔ ∀ j : Fin d, e x j ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Standard closed unit cube `[0, 1]^d` in `Fin d → ℝ`. -/
abbrev unitCubePi (d : ℕ) : Set (Fin d → ℝ) := cubeSet (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))
/-- Standard closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
abbrev unitCubeEuclid (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  cubeSet (EuclideanSpace.equiv (Fin d) ℝ)
/-- Canonical continuous linear equivalence `ℝ ≃L[ℝ] (Fin 1 → ℝ)`. -/
abbrev realFinOneEquiv : ℝ ≃L[ℝ] (Fin 1 → ℝ) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
@[simp, grind =] theorem realFinOneEquiv_apply (x : ℝ) (j : Fin 1) :
    realFinOneEquiv x j = x := by rfl
@[simp, grind =] theorem realFinOneEquiv_symm_apply (v : Fin 1 → ℝ) :
    realFinOneEquiv.symm v = v 0 := by rfl

/-- Under `realFinOneEquiv`, `cubeSet realFinOneEquiv` coincides with `unitIntervalSet`. -/
theorem cubeSet_realFinOneEquiv : cubeSet realFinOneEquiv = unitIntervalSet := by
  ext x; rw [mem_cubeSet_iff, unitIntervalSet_def]
  exact ⟨fun h ↦ h 0, fun hx j ↦ by simpa [Subsingleton.elim j 0] using hx⟩
/-- In dimension `2`, `unitCubeEuclid 2` coincides with `unitSquareSet`. -/
theorem unitCubeEuclid_two_eq_unitSquareSet : unitCubeEuclid 2 = unitSquareSet := by
  ext p; rw [mem_cubeSet_iff, Fin.forall_fin_two, mem_unitSquareSet_iff]; rfl
/-- The origin `0` belongs to `cubeSet e`. -/
theorem zero_mem_cubeSet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) : (0 : E) ∈ cubeSet e :=
  fun _ ↦ by simp [zero_le_one]
/-- The all-ones vertex `e.symm 1` belongs to `cubeSet e`. -/
theorem symm_one_mem_cubeSet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) : e.symm 1 ∈ cubeSet e :=
  fun _ ↦ by simp [zero_le_one]
/-- Membership of `e.symm ![x, y]` in `cubeSet e` for `e : E ≃L[ℝ] (Fin 2 → ℝ)`. -/
theorem symm_pair_mem_cubeSet_two (e : E ≃L[ℝ] (Fin 2 → ℝ)) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : e.symm ![x, y] ∈ cubeSet e := by
  rw [mem_cubeSet_iff, ContinuousLinearEquiv.apply_symm_apply, Fin.forall_fin_two]; exact ⟨hx, hy⟩

private theorem cubeSet_eq_preimage_pi {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeSet e = e ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
  ext x; exact ⟨fun h j _ ↦ h j, fun h j ↦ h j trivial⟩

/-- Every space `E` admitting `e : E ≃L[ℝ] (Fin d → ℝ)` is complete. -/
theorem completeSpace_of_equiv_fin {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) : CompleteSpace E :=
  let _ : FiniteDimensional ℝ E := Module.Finite.equiv e.symm.toLinearEquiv
  FiniteDimensional.completeSpace ℝ E
/-- Every coordinate cube `cubeSet e` is compact. -/
theorem isCompact_cubeSet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) : IsCompact (cubeSet e) :=
  cubeSet_eq_preimage_pi e ▸
    e.toHomeomorph.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)
/-- Every coordinate cube `cubeSet e` is closed. -/
theorem isClosed_cubeSet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) : IsClosed (cubeSet e) :=
  (isCompact_cubeSet e).isClosed
/-- Every coordinate cube `cubeSet e` is convex over `ℝ`. -/
theorem convex_cubeSet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) : Convex ℝ (cubeSet e) :=
  cubeSet_eq_preimage_pi e ▸
    (convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1).linear_preimage e.toLinearMap
/-- The interior of `cubeSet e` consists of all points with coordinates strictly in `(0, 1)`. -/
theorem interior_cubeSet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    interior (cubeSet e) = {x : E | ∀ j : Fin d, e x j ∈ Ioo (0 : ℝ) 1} := by
  rw [show cubeSet e = ⇑e.toHomeomorph ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) from
    cubeSet_eq_preimage_pi e, ← e.toHomeomorph.preimage_interior, interior_pi_set Set.finite_univ]
  ext x; simp [interior_Icc, Set.mem_pi]
/-- The interior of `cubeSet e` is nonempty. -/
theorem interior_cubeSet_nonempty {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    (interior (cubeSet e)).Nonempty := by
  rw [interior_cubeSet]; refine ⟨e.symm (fun _ ↦ (1 / 2 : ℝ)), fun j ↦ ?_⟩
  simp only [ContinuousLinearEquiv.apply_symm_apply]; constructor <;> norm_num
/-- Every coordinate cube `cubeSet e` satisfies `UniqueDiffOn ℝ (cubeSet e)`. -/
theorem uniqueDiffOn_cubeSet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) : UniqueDiffOn ℝ (cubeSet e) :=
  uniqueDiffOn_convex (convex_cubeSet e) (interior_cubeSet_nonempty e)

/-- Closed codimension-one facet `{x ∈ cubeSet e | e x j = if b then 1 else 0}`. -/
def cubeFacet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) : Set E :=
  {x ∈ cubeSet e | e x j = if b then 1 else 0}
theorem cubeFacet_def {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) :
    cubeFacet e j b = {x ∈ cubeSet e | e x j = if b then 1 else 0} := by rfl
@[simp, grind =] theorem mem_cubeFacet_iff {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d)
    (b : Bool) {x : E} :
    x ∈ cubeFacet e j b ↔ x ∈ cubeSet e ∧ e x j = if b then 1 else 0 := Iff.rfl

/-- Open codimension-one facet where `e x j ∈ {0, 1}` and other coordinates lie in `(0, 1)`. -/
def openCubeFacet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) : Set E :=
  {x ∈ cubeSet e | e x j = (if b then 1 else 0) ∧ ∀ i : Fin d, i ≠ j → e x i ∈ Ioo (0 : ℝ) 1}
theorem openCubeFacet_def {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) :
    openCubeFacet e j b = {x ∈ cubeSet e |
      e x j = (if b then 1 else 0) ∧ ∀ i : Fin d, i ≠ j → e x i ∈ Ioo (0 : ℝ) 1} := by rfl
@[simp, grind =] theorem mem_openCubeFacet_iff {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d)
    (b : Bool) {x : E} : x ∈ openCubeFacet e j b ↔
      x ∈ cubeSet e ∧ e x j = (if b then 1 else 0) ∧ ∀ i : Fin d, i ≠ j → e x i ∈ Ioo (0 : ℝ) 1 :=
  Iff.rfl

/-- Center point of `cubeFacet e j b`, with `j`-th coordinate `0` or `1` and others `1 / 2`. -/
def cubeFacetCenter {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) : E :=
  e.symm (Function.update (fun _ : Fin d ↦ (1 / 2 : ℝ)) j (if b then 1 else 0))
theorem cubeFacetCenter_def {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) :
    cubeFacetCenter e j b =
      e.symm (Function.update (fun _ : Fin d ↦ (1 / 2 : ℝ)) j (if b then 1 else 0)) := by rfl
@[simp, grind =] theorem e_cubeFacetCenter {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d)
    (b : Bool) : e (cubeFacetCenter e j b) =
      Function.update (fun _ : Fin d ↦ (1 / 2 : ℝ)) j (if b then 1 else 0) := by
  rw [cubeFacetCenter_def, ContinuousLinearEquiv.apply_symm_apply]
/-- Every facet center `cubeFacetCenter e j b` lies in `openCubeFacet e j b`. -/
theorem cubeFacetCenter_mem_openCubeFacet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d)
    (b : Bool) : cubeFacetCenter e j b ∈ openCubeFacet e j b := by
  refine ⟨fun i ↦ ?_, by simp [cubeFacetCenter], fun i hij ↦ ?_⟩
  · simp only [cubeFacetCenter, ContinuousLinearEquiv.apply_symm_apply]
    by_cases hi : i = j <;> [subst hi; (rw [Function.update_of_ne hi]; norm_num)]
    rw [Function.update_self]; cases b <;> norm_num
  · simp only [cubeFacetCenter, ContinuousLinearEquiv.apply_symm_apply, Function.update_of_ne hij]
    constructor <;> norm_num

/-- Every open facet `openCubeFacet e j b` is contained in `cubeFacet e j b`. -/
theorem openCubeFacet_subset_cubeFacet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) :
    openCubeFacet e j b ⊆ cubeFacet e j b := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
/-- Every closed facet `cubeFacet e j b` is closed in `E`. -/
theorem isClosed_cubeFacet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) :
    IsClosed (cubeFacet e j b) :=
  (isClosed_cubeSet e).inter <| isClosed_eq
    ((ContinuousLinearMap.proj (R := ℝ) j).continuous.comp e.continuous) continuous_const
/-- The closure of `openCubeFacet e j b` equals `cubeFacet e j b`. -/
theorem closure_openCubeFacet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) :
    closure (openCubeFacet e j b) = cubeFacet e j b := by
  refine Subset.antisymm (closure_minimal (openCubeFacet_subset_cubeFacet e j b)
    (isClosed_cubeFacet e j b)) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  let c := cubeFacetCenter e j b; have hc := cubeFacetCenter_mem_openCubeFacet e j b
  by_cases hcx : c = x
  · exact ⟨c, hc, by simpa [c, hcx] using hε⟩
  · have hpos : 0 < ‖c - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcx)
    set t : ℝ := min (1 / 2) (ε / (2 * ‖c - x‖))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - t) • x + t • c, ⟨fun i ↦ ?_, ?_, fun i hij ↦ ?_⟩, ?_⟩
    · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith [(hx.1 i).1, (hx.1 i).2, (hc.1 i).1, (hc.1 i).2]
    · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcj : e c j = if b then 1 else 0 := hc.2.1; rw [hx.2, hcj]; ring
    · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith [(hx.1 i).1, (hx.1 i).2, (hc.2.2 i hij).1, (hc.2.2 i hij).2]
    · rw [dist_eq_norm, show x - ((1 - t) • x + t • c) = (-t) • (c - x) by module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
      linarith [(mul_le_mul_of_nonneg_right (min_le_right (1 / 2) _) (le_of_lt hpos)).trans_eq
        (by field_simp [ne_of_gt hpos] : ε / (2 * ‖c - x‖) * ‖c - x‖ = ε / 2)]
/-- Every open facet `openCubeFacet e j b` is connected. -/
theorem isConnected_openCubeFacet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (b : Bool) :
    IsConnected (openCubeFacet e j b) := by
  refine (?_ : Convex ℝ (openCubeFacet e j b)).isConnected
    ⟨_, cubeFacetCenter_mem_openCubeFacet e j b⟩
  intro x hx y hy a b' ha hb hab
  refine ⟨convex_cubeSet e hx.1 hy.1 ha hb hab, ?_, fun i hij ↦ ?_⟩
  · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.1, hy.2.1]
    rw [← add_mul, hab, one_mul]
  · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa [smul_eq_mul] using convex_Ioo (0 : ℝ) 1 (hx.2.2 i hij) (hy.2.2 i hij) ha hb hab

/-- The topological frontier of `cubeSet e` is the union of its `2 d` coordinate faces. -/
theorem frontier_cubeSet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    frontier (cubeSet e) =
      ⋃ j : Fin d, ({x ∈ cubeSet e | e x j = 0} ∪ {x ∈ cubeSet e | e x j = 1}) := by
  rw [frontier, (isClosed_cubeSet e).closure_eq, interior_cubeSet]; ext x; constructor
  · rintro ⟨hxc, hxni⟩
    have hex : ∃ j : Fin d, e x j ∉ Ioo (0 : ℝ) 1 := by
      by_contra hall; push Not at hall; exact hxni hall
    obtain ⟨j, hj⟩ := hex
    have hj_eq : e x j = 0 ∨ e x j = 1 := by
      by_contra hne; push Not at hne
      exact hj ⟨lt_of_le_of_ne (hxc j).1 (Ne.symm hne.1), lt_of_le_of_ne (hxc j).2 hne.2⟩
    exact mem_iUnion.mpr ⟨j, hj_eq.imp (fun h0 ↦ ⟨hxc, h0⟩) (fun h1 ↦ ⟨hxc, h1⟩)⟩
  · intro hx; obtain ⟨j, ⟨hxc, h0⟩ | ⟨hxc, h1⟩⟩ := mem_iUnion.mp hx <;>
      exact ⟨hxc, fun hi ↦ by linarith [(hi j).1, (hi j).2]⟩
/-- Equivalent description of `frontier (cubeSet e)` as `⋃ j b, cubeFacet e j b`. -/
theorem frontier_cubeSet_eq_iUnion_cubeFacet {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    frontier (cubeSet e) = ⋃ (j : Fin d) (b : Bool), cubeFacet e j b := by
  rw [frontier_cubeSet]; ext x
  simp only [mem_iUnion, mem_union, mem_ofPred_eq, mem_cubeFacet_iff, Bool.exists_bool]
  exact exists_congr fun _ ↦ by simp
/-- The frontier of `cubeSet e` is contained in `cubeSet e`. -/
theorem frontier_cubeSet_subset {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    frontier (cubeSet e) ⊆ cubeSet e := by
  rw [frontier, (isClosed_cubeSet e).closure_eq]; exact sdiff_subset

end CubeGeometry

/-! ### 2. Stratified (Boundary-Tangent) Vector Fields -/

section StratifiedVectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real vector subspace `C^m_str(Ω, E)` of stratified (boundary-tangent) `C^m` vector fields on
`cubeSet e`: maps `f` whose `j`-th coordinate vanishes whenever `e x j = 0` or `e x j = 1`. -/
def cubeStratifiedSubmodule (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Submodule ℝ (CompactContDiffMap m (cubeSet e) E) where
  carrier := {f | ∀ (x : cubeSet e) (j : Fin d), (e x.1 j = 0 ∨ e x.1 j = 1) → e (f x) j = 0}
  add_mem' hf hg x j hj := by simp [hf x j hj, hg x j hj]
  zero_mem' _ _ _ := by simp
  smul_mem' c f hf x j hj := by simp [hf x j hj]
theorem cubeStratifiedSubmodule_def (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    (cubeStratifiedSubmodule m e : Set (CompactContDiffMap m (cubeSet e) E)) =
      {f | ∀ (x : cubeSet e) (j : Fin d), (e x.1 j = 0 ∨ e x.1 j = 1) → e (f x) j = 0} := by rfl
@[simp, grind =] theorem mem_cubeStratifiedSubmodule_iff {m : ℕ∞} {d : ℕ}
    {e : E ≃L[ℝ] (Fin d → ℝ)} {f : CompactContDiffMap m (cubeSet e) E} :
    f ∈ cubeStratifiedSubmodule m e ↔
      ∀ (x : cubeSet e) (j : Fin d), (e x.1 j = 0 ∨ e x.1 j = 1) → e (f x) j = 0 := Iff.rfl
/-- Smooth stratified vector fields `C^∞_str(Ω, E)` on `cubeSet e`. -/
abbrev cubeStratifiedSmooth {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Submodule ℝ (CompactSmoothMap (cubeSet e) E) := cubeStratifiedSubmodule (⊤ : ℕ∞) e

/-- `cubeStratifiedSubmodule m e` is closed in `CompactContDiffMap.topology`. -/
theorem isClosed_cubeStratifiedSubmodule (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    @IsClosed (CompactContDiffMap m (cubeSet e) E)
      (CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e))
      (cubeStratifiedSubmodule m e : Set (CompactContDiffMap m (cubeSet e) E)) := by
  have hΩc := isCompact_cubeSet e; have hΩu := uniqueDiffOn_cubeSet e
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩc hΩu
  rw [show (cubeStratifiedSubmodule m e : Set (CompactContDiffMap m (cubeSet e) E)) =
      ⋂ p : {p : cubeSet e × Fin d // e p.1.1 p.2 = 0 ∨ e p.1.1 p.2 = 1},
        {f | e (f p.1.1) p.1.2 = 0} by ext f; simp [mem_cubeStratifiedSubmodule_iff, Prod.forall]]
  exact isClosed_iInter fun p ↦ isClosed_eq
    (((ContinuousLinearMap.proj (R := ℝ) p.1.2).continuous.comp e.continuous).comp
      (CompactContDiffMap.continuous_eval hΩc hΩu p.1.1)) continuous_const

/-- Every boundary-vanishing vector field on `cubeSet e` is stratified. -/
theorem boundaryVanishing_le_cubeStratifiedSubmodule (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    CompactContDiffMap.boundaryVanishingSubmodule m (cubeSet e) E ≤ cubeStratifiedSubmodule m e :=
  fun f hf x j hj ↦ by
    have hx_fr : x.1 ∈ frontier (cubeSet e) := by
      rw [frontier_cubeSet]; exact mem_iUnion.mpr ⟨j, hj.imp (⟨x.2, ·⟩) (⟨x.2, ·⟩)⟩
    rw [hf x hx_fr, map_zero, Pi.zero_apply]
/-- In dimension `d = 1`, boundary-vanishing and stratified vector fields coincide. -/
theorem boundaryVanishing_eq_cubeStratifiedSubmodule_of_one (m : ℕ∞) (e : E ≃L[ℝ] (Fin 1 → ℝ)) :
    CompactContDiffMap.boundaryVanishingSubmodule m (cubeSet e) E = cubeStratifiedSubmodule m e :=
  le_antisymm (boundaryVanishing_le_cubeStratifiedSubmodule m e) fun f hf x hx_fr ↦ by
    rw [frontier_cubeSet] at hx_fr; obtain ⟨j, hjb⟩ := mem_iUnion.mp hx_fr
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact e.injective <| funext fun i ↦ by
      simpa [Subsingleton.elim i 0] using hf x 0 (hjb.imp And.right And.right)

/-- Explicit 1D characterization: `f` is stratified iff it vanishes at `0` and `e.symm 1`. -/
theorem mem_cubeStratifiedSubmodule_one_iff {m : ℕ∞} (e : E ≃L[ℝ] (Fin 1 → ℝ))
    (f : CompactContDiffMap m (cubeSet e) E) :
    f ∈ cubeStratifiedSubmodule m e ↔
      f ⟨0, zero_mem_cubeSet e⟩ = 0 ∧ f ⟨e.symm 1, symm_one_mem_cubeSet e⟩ = 0 := by
  rw [mem_cubeStratifiedSubmodule_iff]
  refine ⟨fun hf ↦ ⟨e.injective ?_, e.injective ?_⟩, fun ⟨h0, h1⟩ x j hj ↦ ?_⟩
  · ext j; simpa [Subsingleton.elim j 0] using hf ⟨0, zero_mem_cubeSet e⟩ 0 (Or.inl (by simp))
  · ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
    simpa using hf ⟨e.symm 1, symm_one_mem_cubeSet e⟩ 0 (Or.inr (by simp))
  · obtain rfl : j = 0 := Subsingleton.elim j 0; rcases hj with hx0 | hx1
    · rw [show x = ⟨0, zero_mem_cubeSet e⟩ from Subtype.ext <| e.injective <| by
        ext i; simpa [Subsingleton.elim i 0] using hx0, h0, map_zero, Pi.zero_apply]
    · rw [show x = ⟨e.symm 1, symm_one_mem_cubeSet e⟩ from Subtype.ext <| e.injective <| by
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simpa using hx1,
        h1, map_zero, Pi.zero_apply]
/-- Explicit 1D characterization on `[0, 1] ⊆ ℝ`: `f` vanishes at `0` and `1`. -/
theorem mem_cubeStratifiedSmooth_real_iff (f : CompactSmoothMap (cubeSet realFinOneEquiv) ℝ) :
    f ∈ cubeStratifiedSmooth realFinOneEquiv ↔ f ⟨0, zero_mem_cubeSet realFinOneEquiv⟩ = 0 ∧
      f ⟨1, symm_one_mem_cubeSet realFinOneEquiv⟩ = 0 :=
  mem_cubeStratifiedSubmodule_one_iff realFinOneEquiv f

/-- Explicit 2D characterization of stratified vector fields for `e : E ≃L[ℝ] (Fin 2 → ℝ)`:
first component vanishes on `{0, 1} × [0, 1]` and second vanishes on `[0, 1] × {0, 1}`. -/
theorem mem_cubeStratifiedSubmodule_two_iff {m : ℕ∞} (e : E ≃L[ℝ] (Fin 2 → ℝ))
    (f : CompactContDiffMap m (cubeSet e) E) :
    f ∈ cubeStratifiedSubmodule m e ↔
      (∀ (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1),
        e (f ⟨e.symm ![0, y], symm_pair_mem_cubeSet_two e ⟨le_rfl, zero_le_one⟩ hy⟩) 0 = 0 ∧
        e (f ⟨e.symm ![1, y], symm_pair_mem_cubeSet_two e ⟨zero_le_one, le_rfl⟩ hy⟩) 0 = 0) ∧
      (∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1),
        e (f ⟨e.symm ![x, 0], symm_pair_mem_cubeSet_two e hx ⟨le_rfl, zero_le_one⟩⟩) 1 = 0 ∧
        e (f ⟨e.symm ![x, 1], symm_pair_mem_cubeSet_two e hx ⟨zero_le_one, le_rfl⟩⟩) 1 = 0) := by
  rw [mem_cubeStratifiedSubmodule_iff]
  refine ⟨fun hf ↦ ⟨fun y hy ↦ ⟨hf _ 0 (Or.inl (by simp)), hf _ 0 (Or.inr (by simp))⟩,
    fun x hx ↦ ⟨hf _ 1 (Or.inl (by simp)), hf _ 1 (Or.inr (by simp))⟩⟩, fun ⟨h0, h1⟩ p ↦ ?_⟩
  have hp : ∀ (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1), e p.1 0 = a →
      e p.1 1 = b → p = ⟨e.symm ![a, b], symm_pair_mem_cubeSet_two e ha hb⟩ :=
    fun _ _ _ _ ha hb ↦ Subtype.ext <| e.injective <| funext <|
      Fin.forall_fin_two.mpr ⟨by simp [ha], by simp [hb]⟩
  rw [Fin.forall_fin_two]; refine ⟨fun hj0 ↦ ?_, fun hj1 ↦ ?_⟩
  · rcases hj0 with hp0 | hp0
    · rw [hp 0 _ ⟨le_rfl, zero_le_one⟩ (p.2 1) hp0 rfl]; exact (h0 _ (p.2 1)).1
    · rw [hp 1 _ ⟨zero_le_one, le_rfl⟩ (p.2 1) hp0 rfl]; exact (h0 _ (p.2 1)).2
  · rcases hj1 with hp1 | hp1
    · rw [hp _ 0 (p.2 0) ⟨le_rfl, zero_le_one⟩ rfl hp1]; exact (h1 _ (p.2 0)).1
    · rw [hp _ 1 (p.2 0) ⟨zero_le_one, le_rfl⟩ rfl hp1]; exact (h1 _ (p.2 0)).2

/-- Concrete witness separating `cubeStratifiedSubmodule m e` from `boundaryVanishingSubmodule` in
dimension `2 ≤ d`, with `derivNorm 1 f < 1`. -/
theorem exists_cubeStratified_not_boundaryVanishing_derivNorm_lt_one (m : ℕ∞) {d : ℕ} (hd : 2 ≤ d)
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    ∃ f : CompactContDiffMap m (cubeSet e) E, f ∈ cubeStratifiedSubmodule m e ∧
      f ∉ CompactContDiffMap.boundaryVanishingSubmodule m (cubeSet e) E ∧
      CompactContDiffMap.derivNorm 1 f < 1 := by
  let j0 : Fin d := ⟨0, lt_of_lt_of_le (by norm_num) hd⟩
  let j1 : Fin d := ⟨1, lt_of_lt_of_le (by norm_num) hd⟩
  let L0 : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) j0).comp e.toContinuousLinearMap
  let v0 : E := e.symm (Pi.single j0 1)
  set c : ℝ := 1 / (2 * (‖L0‖ * ‖v0‖ + 1)); have hc_pos : 0 < c := by positivity
  let f : CompactContDiffMap m (cubeSet e) E := CompactContDiffMap.ofContDiff
    (fun x ↦ (c * L0 x * (1 - L0 x)) • v0)
    (((contDiff_const.mul L0.contDiff).mul (contDiff_const.sub L0.contDiff)).smul contDiff_const)
  refine ⟨f, fun x j hj ↦ ?_, fun hf_bdry ↦ ?_, ?_⟩
  · simp only [f, CompactContDiffMap.ofContDiff_apply, map_smul, Pi.smul_apply, smul_eq_mul, v0,
      ContinuousLinearEquiv.apply_symm_apply]
    by_cases h0 : j = j0 <;> [subst h0; simp [Pi.single_eq_of_ne h0]]
    rcases hj with h | h <;> simp [L0, h]
  · let x0 : E := e.symm (Pi.single j0 (1 / 2 : ℝ))
    have hx0 : x0 ∈ cubeSet e := fun i ↦ by
      simp only [x0, ContinuousLinearEquiv.apply_symm_apply]
      by_cases hi : i = j0 <;> [subst hi; skip] <;> [norm_num; simp [Pi.single_eq_of_ne hi]]
    have hfr : x0 ∈ frontier (cubeSet e) := by
      rw [frontier_cubeSet]; refine mem_iUnion.mpr ⟨j1, Or.inl ⟨hx0, ?_⟩⟩
      simp [x0, Pi.single_eq_of_ne (show j1 ≠ j0 by intro h; simp [j0, j1] at h)]
    have hcoord := congrArg (fun u : E ↦ e u j0) (hf_bdry ⟨x0, hx0⟩ hfr)
    simp only [f, CompactContDiffMap.ofContDiff_apply, map_smul, map_zero, Pi.zero_apply, v0, L0,
      ContinuousLinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, x0, j0,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearEquiv.coe_coe, Pi.single_eq_same, mul_one] at hcoord
    exact (by positivity : c * (1 / 2 : ℝ) * (1 - 1 / 2) ≠ 0) hcoord
  · have hΩu := uniqueDiffOn_cubeSet e
    have hle : CompactContDiffMap.derivNorm 1 f ≤ c * (‖L0‖ * ‖v0‖) := by
      refine CompactContDiffMap.derivNorm_le_of_forall_le _ (by positivity) fun x hx ↦ ?_
      rw [norm_iteratedFDerivWithin_one _ (hΩu x hx),
        CompactContDiffMap.fderivWithin_extend_eq_of_eqOn
          (g := fun y ↦ (c * L0 y * (1 - L0 y)) • v0) f (fun _ ↦ rfl) hx]
      have hL : HasFDerivAt (fun y : E ↦ L0 y) L0 x := L0.hasFDerivAt
      have hmul : HasFDerivAt (fun y : E ↦ c * L0 y * (1 - L0 y))
          ((c * L0 x) • (0 - L0) + (1 - L0 x) • (c • L0)) x :=
        (hL.const_mul c).mul ((hasFDerivAt_const (1 : ℝ) x).sub hL)
      have hsmul : ((c * L0 x) • (0 - L0) + (1 - L0 x) • (c • L0)) =
          (c * (1 - 2 * L0 x)) • L0 := by
        ext u; simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul]; ring
      rw [hsmul] at hmul; rw [(hmul.smul_const v0).hasFDerivWithinAt.fderivWithin (hΩu x hx)]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
      have habs : |1 - 2 * L0 x| ≤ 1 := by
        rw [show L0 x = e x j0 from rfl, abs_le]; constructor <;> linarith [(hx j0).1, (hx j0).2]
      have hLu : |L0 u| ≤ ‖L0‖ * ‖u‖ := by simpa [Real.norm_eq_abs] using L0.le_opNorm u
      calc c * |1 - 2 * L0 x| * |L0 u| * ‖v0‖ ≤ c * 1 * (‖L0‖ * ‖u‖) * ‖v0‖ := by gcongr
        _ = c * (‖L0‖ * ‖v0‖) * ‖u‖ := by ring
    refine lt_of_le_of_lt hle ?_; simp only [c]; rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg L0) (norm_nonneg v0)]
/-- For `2 ≤ d`, `boundaryVanishingSubmodule` is strictly below `cubeStratifiedSubmodule`. -/
theorem boundaryVanishing_lt_cubeStratifiedSubmodule (m : ℕ∞) {d : ℕ} (hd : 2 ≤ d)
    (e : E ≃L[ℝ] (Fin d → ℝ)) : CompactContDiffMap.boundaryVanishingSubmodule m (cubeSet e) E <
      cubeStratifiedSubmodule m e := by
  refine lt_of_le_of_ne (boundaryVanishing_le_cubeStratifiedSubmodule m e) fun hEq ↦ ?_
  obtain ⟨f, hf_str, hf_nbdry, _⟩ :=
    exists_cubeStratified_not_boundaryVanishing_derivNorm_lt_one m hd e
  exact hf_nbdry (hEq ▸ hf_str)

end StratifiedVectorFields

/-! ### 3. Open Unit-Lipschitz Ball $\mathcal{V}_1$ and Cube Identity Perturbations -/

section CubePerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open unit-Lipschitz ball `V₁ = {f ∈ C^m_str(Ω, E) | derivNorm 1 f < 1}` on `cubeSet e`. -/
def cubeUnitLip (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Set (CompactContDiffMap m (cubeSet e) E) :=
  {f | f ∈ cubeStratifiedSubmodule m e ∧ CompactContDiffMap.derivNorm 1 f < 1}
theorem cubeUnitLip_def (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeUnitLip m e =
      {f | f ∈ cubeStratifiedSubmodule m e ∧ CompactContDiffMap.derivNorm 1 f < 1} := by rfl
@[simp, grind =] theorem mem_cubeUnitLip_iff {m : ℕ∞} {d : ℕ} {e : E ≃L[ℝ] (Fin d → ℝ)}
    {f : CompactContDiffMap m (cubeSet e) E} :
    f ∈ cubeUnitLip m e ↔
      f ∈ cubeStratifiedSubmodule m e ∧ CompactContDiffMap.derivNorm 1 f < 1 := Iff.rfl
/-- Smooth open unit-Lipschitz ball `V₁` in `C^∞_str(Ω, E)`. -/
abbrev cubeUnitLipSmooth {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    Set (CompactSmoothMap (cubeSet e) E) := cubeUnitLip (⊤ : ℕ∞) e
/-- The zero vector field lies in `cubeUnitLip m e`. -/
theorem zero_mem_cubeUnitLip (m : ℕ∞) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    (0 : CompactContDiffMap m (cubeSet e) E) ∈ cubeUnitLip m e := by simp [cubeUnitLip_def]
/-- On `cubeSet e` for `1 ≤ m`, `lipConst f` coincides with `derivNorm 1 f`. -/
theorem lipConst_eq_derivNorm_one_cube {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) (f : CompactContDiffMap m (cubeSet e) E) :
    lipConst f = CompactContDiffMap.derivNorm 1 f :=
  lipConst_eq_derivNorm_one (isCompact_cubeSet e) (convex_cubeSet e)
    (interior_cubeSet_nonempty e) h1m f
/-- Equivalence `derivNorm 1 f < 1 ↔ lipConst f < 1` on `cubeSet e` for `1 ≤ m`. -/
theorem derivNorm_one_lt_one_iff_lipConst_lt_one_cube {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) (f : CompactContDiffMap m (cubeSet e) E) :
    CompactContDiffMap.derivNorm 1 f < 1 ↔ lipConst f < 1 := by
  rw [lipConst_eq_derivNorm_one_cube e h1m f]
/-- Characterization of `cubeUnitLip m e` via `lipConst f < 1` for `1 ≤ m`. -/
theorem mem_cubeUnitLip_iff_lipConst {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m (cubeSet e) E} :
    f ∈ cubeUnitLip m e ↔ f ∈ cubeStratifiedSubmodule m e ∧ lipConst f < 1 := by
  rw [mem_cubeUnitLip_iff, derivNorm_one_lt_one_iff_lipConst_lt_one_cube e h1m f]

/-- `cubeUnitLip m e` is open in `cubeStratifiedSubmodule m e` for `1 ≤ m`. -/
theorem isOpen_cubeUnitLip {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) :
    let _ : TopologicalSpace (CompactContDiffMap m (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    IsOpen ((Subtype.val : cubeStratifiedSubmodule m e → _) ⁻¹' cubeUnitLip m e) := by
  let _ : TopologicalSpace (CompactContDiffMap m (cubeSet e) E) :=
    CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
  rw [show (Subtype.val : cubeStratifiedSubmodule m e → _) ⁻¹' cubeUnitLip m e =
      {f : cubeStratifiedSubmodule m e | CompactContDiffMap.derivNorm 1 f.1 < 1} by
    ext ⟨f, hf⟩; simp [mem_cubeUnitLip_iff, hf]]
  exact isOpen_Iio.preimage ((CompactContDiffMap.continuous_derivNorm (isCompact_cubeSet e)
    (uniqueDiffOn_cubeSet e) (by simpa using h1m : ((1 : ℕ) : ℕ∞) ≤ m)).comp
    continuous_subtype_val)
/-- `cubeUnitLip m e` is a neighborhood of `0` in `cubeStratifiedSubmodule m e` for `1 ≤ m`. -/
theorem cubeUnitLip_mem_nhds_zero {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) :
    let _ : TopologicalSpace (CompactContDiffMap m (cubeSet e) E) :=
      CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    ((Subtype.val : cubeStratifiedSubmodule m e → _) ⁻¹' cubeUnitLip m e) ∈
      𝓝 (0 : cubeStratifiedSubmodule m e) :=
  let _ : TopologicalSpace (CompactContDiffMap m (cubeSet e) E) :=
    CompactContDiffMap.topology (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
  (isOpen_cubeUnitLip e h1m).mem_nhds (zero_mem_cubeUnitLip m e)

/-- Openness of `F '' interior Ω` for a `C^1` map `F : E → E` on a Banach space `E` with
invertible within-set Fréchet derivative at every interior point of `Ω`. -/
theorem isOpen_image_interior_of_isUnit_fderivWithin [CompleteSpace E] {Ω : Set E}
    {F : E → E} (hcd : ContDiffOn ℝ 1 F Ω)
    (hunit : ∀ x ∈ interior Ω, IsUnit (fderivWithin ℝ F Ω x)) : IsOpen (F '' interior Ω) := by
  rw [isOpen_iff_mem_nhds]; rintro y ⟨x, hx, rfl⟩
  have hnhds : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx; obtain ⟨u, hu⟩ := hunit x hx
  have hstrict : HasStrictFDerivAt F (ContinuousLinearEquiv.unitsEquiv ℝ E u : E →L[ℝ] E) x := by
    rw [show (ContinuousLinearEquiv.unitsEquiv ℝ E u : E →L[ℝ] E) = fderiv ℝ F x by
      rw [← fderivWithin_of_mem_nhds hnhds]; exact hu]
    exact (hcd.contDiffAt hnhds).hasStrictFDerivAt_fderiv one_ne_zero
  rw [← hstrict.map_nhds_eq_of_equiv]; exact Filter.image_mem_map (isOpen_interior.mem_nhds hx)

private theorem exists_facetEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}
    (e : F ≃L[ℝ] (Fin (d + 1) → ℝ)) (j : Fin (d + 1)) :
    let F' : Submodule ℝ F := LinearMap.ker
      ((ContinuousLinearMap.proj (R := ℝ) j).comp e.toContinuousLinearMap).toLinearMap
    ∃ e' : F' ≃L[ℝ] (Fin d → ℝ), ∀ (u : F') (i : Fin d), e' u i = e u.1 (j.succAbove i) := by
  intro F'; have _ : FiniteDimensional ℝ F := Module.Finite.equiv e.symm.toLinearEquiv
  let toLin : F' →ₗ[ℝ] (Fin d → ℝ) := LinearMap.pi fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (j.succAbove i)).comp
      e.toContinuousLinearMap).toLinearMap.comp F'.subtype
  let invLin : (Fin d → ℝ) →ₗ[ℝ] F' :=
    { toFun := fun v ↦ ⟨e.symm (j.insertNth 0 v), by change e (e.symm _) j = 0; simp⟩
      map_add' := fun v w ↦ Subtype.ext <| e.injective <| funext fun k ↦
        Fin.succAboveCases (α := fun k ↦ e (e.symm (j.insertNth 0 (v + w))) k =
          e (e.symm (j.insertNth 0 v) + e.symm (j.insertNth 0 w)) k)
          j (by simp) (fun _ ↦ by simp) k
      map_smul' := fun c v ↦ Subtype.ext <| e.injective <| funext fun k ↦
        Fin.succAboveCases (α := fun k ↦ e (e.symm (j.insertNth 0 (c • v))) k =
          e (c • e.symm (j.insertNth 0 v)) k) j (by simp) (fun _ ↦ by simp) k }
  refine ⟨(LinearEquiv.ofLinearMap toLin invLin (by ext; simp [toLin, invLin]) ?_
    ).toContinuousLinearEquiv, fun _ _ ↦ rfl⟩
  ext u; change (e.symm (j.insertNth 0 (fun i ↦ e u.1 (j.succAbove i))) : F) = u.1
  apply e.injective; ext k
  refine Fin.succAboveCases (α := fun k ↦
    e (e.symm (j.insertNth 0 (fun i ↦ e u.1 (j.succAbove i)))) k = e u.1 k)
    j ?_ (fun _ ↦ by simp) k
  have huj : e u.1 j = 0 := u.2; simp [huj]

private theorem mem_frontier_of_extr_on_cube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} (e : F ≃L[ℝ] (Fin d → ℝ)) {G : F → F} (hopen : IsOpen (G '' interior (cubeSet e)))
    {y₀ : F} (hy₀ : y₀ ∈ cubeSet e) (j : Fin d)
    (hextr : (∀ z ∈ interior (cubeSet e), e (G y₀) j ≤ e (G z) j) ∨
      (∀ z ∈ interior (cubeSet e), e (G z) j ≤ e (G y₀) j)) : y₀ ∈ frontier (cubeSet e) := by
  refine ⟨subset_closure hy₀, fun hy_int ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨y₀, hy_int, rfl⟩)
  let w : F := e.symm (Pi.single j 1)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h := congrArg (fun u : F ↦ e u j) h0; simp [w] at h
  set t : ℝ := δ / (2 * ‖w‖); have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
  have hcalc : t * ‖w‖ = δ / 2 := by simp only [t]; field_simp [ne_of_gt hw_pos]
  have hstep : ∀ s : ℝ, |s| = 1 → ∃ z ∈ interior (cubeSet e), e (G z) j = e (G y₀) j + s * t :=
    fun s hs ↦ by
      obtain ⟨z, hz, hGz⟩ := hball (by
        rw [Metric.mem_ball, dist_eq_norm, show G y₀ + (s * t) • w - G y₀ = (s * t) • w by abel,
          norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos ht_pos]; linarith)
      exact ⟨z, hz, by rw [hGz]; simp [w]⟩
  rcases hextr with hmin | hmax
  · obtain ⟨z, hz, hGz⟩ := hstep (-1) (by norm_num); linarith [hmin z hz]
  · obtain ⟨z, hz, hGz⟩ := hstep 1 (by norm_num); linarith [hmax z hz]
/-- Bijectivity and stratum invariance for stratified sub-unit Lipschitz perturbations on the
cube: for `1 ≤ m` and `f ∈ cubeUnitLip m e`, `G(x) = x + f.extend x` is injective on `cubeSet e`,
maps every closed facet `cubeFacet e j b`, `interior (cubeSet e)`, and `cubeSet e` onto
themselves, and has invertible `fderivWithin` everywhere on `cubeSet e`. -/
theorem id_add_cube_bijective {m : ℕ∞} (h1m : (1 : ℕ∞) ≤ m) :
    ∀ {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (e : F ≃L[ℝ] (Fin d → ℝ)) {f : CompactContDiffMap m (cubeSet e) F}, f ∈ cubeUnitLip m e →
      let G : F → F := fun x ↦ x + f.extend x
      InjOn G (cubeSet e) ∧ (∀ (j : Fin d) (b : Bool), G '' cubeFacet e j b = cubeFacet e j b) ∧
        G '' interior (cubeSet e) = interior (cubeSet e) ∧ G '' cubeSet e = cubeSet e ∧
        (∀ x ∈ cubeSet e, IsUnit (fderivWithin ℝ G (cubeSet e) x)) := by
  intro d; induction d with
  | zero =>
    intro F _ _ e f _ G; have _ : Subsingleton F := e.injective.subsingleton
    have hG_id : G = id := funext fun _ ↦ Subsingleton.elim _ _
    refine ⟨by rw [hG_id]; exact injOn_id _, fun j ↦ Fin.elim0 j,
      by rw [hG_id]; simp, by rw [hG_id]; simp, fun x hx ↦ ?_⟩
    rw [hG_id, fderivWithin_id (uniqueDiffOn_cubeSet e x hx)]; exact isUnit_one
  | succ d ih =>
    intro F _ _ e f hf G; have hΩc := isCompact_cubeSet e; have hΩv := convex_cubeSet e
    have hΩi := interior_cubeSet_nonempty e; have hΩu := uniqueDiffOn_cubeSet e
    have _ := completeSpace_of_equiv_fin e
    obtain ⟨K, hK_lt, hlip⟩ :=
      (CompactContDiffMap.derivNorm_one_lt_one_iff_exists_lipschitzOnWith
        hΩc hΩv hΩi h1m f).mp hf.2
    have hK_lt' : (K : ℝ) < 1 := by exact_mod_cast hK_lt
    have hG_inj : InjOn G (cubeSet e) := fun x hx y hy hxy ↦ by
      have hdiff : f.extend x - f.extend y = -(x - y) := by
        have h0 : (x + f.extend x) - (y + f.extend y) = 0 := sub_eq_zero.mpr hxy
        calc f.extend x - f.extend y = (x + f.extend x) - (y + f.extend y) - (x - y) := by abel
          _ = -(x - y) := by rw [h0, zero_sub]
      have h1 := hlip.norm_sub_le hx hy; rw [hdiff, norm_neg] at h1
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))
    have hG_unit : ∀ x ∈ cubeSet e, IsUnit (fderivWithin ℝ G (cubeSet e) x) := fun x hx ↦ by
      rw [fderivWithin_id_add_eq hΩu h1m f hx]
      have hlt : ‖-(fderivWithin ℝ f.extend (cubeSet e) x)‖ < 1 := by
        rw [norm_neg]
        exact (CompactContDiffMap.norm_fderivWithin_le_derivNorm_one hΩc hΩu h1m f hx).trans_lt
          hf.2
      have hu := (Units.oneSub (-(fderivWithin ℝ f.extend (cubeSet e) x)) hlt).isUnit
      rwa [Units.val_oneSub, sub_neg_eq_add] at hu
    have hG_facet : ∀ (j : Fin (d + 1)) (b : Bool), G '' cubeFacet e j b = cubeFacet e j b := by
      intro j b; obtain ⟨e', he'_apply⟩ := exists_facetEquiv e j
      let F' : Submodule ℝ F := LinearMap.ker
        ((ContinuousLinearMap.proj (R := ℝ) j).comp e.toContinuousLinearMap).toLinearMap
      set ε : ℝ := if b then 1 else 0; have hε_eq : ε = 0 ∨ ε = 1 := by cases b <;> simp [ε]
      let p : F := ε • e.symm (Pi.single j 1)
      have hp_coord : ∀ k : Fin (d + 1), e p k = if k = j then ε else 0 := fun k ↦ by
        by_cases hk : k = j <;> [subst hk; skip] <;> simp [p, *]
      have hp_succ : ∀ i : Fin d, e p (j.succAbove i) = 0 := fun i ↦ by
        rw [hp_coord, ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.succAbove_ne j i h)]
      have htrans_mem : ∀ u : F', u ∈ cubeSet e' ↔ (u : F) + p ∈ cubeFacet e j b := fun u ↦ by
        have huj : e u.1 j = 0 := u.2; constructor
        · intro hu; refine ⟨fun k ↦ ?_, by simp [map_add, huj, hp_coord j, ε]⟩
          refine Fin.succAboveCases (α := fun k ↦ e ((u : F) + p) k ∈ Icc (0 : ℝ) 1) j ?_ ?_ k
          · simp only [map_add, Pi.add_apply, huj, hp_coord j, ↓reduceIte, zero_add]
            cases b <;> norm_num [ε]
          · intro i; rw [map_add, Pi.add_apply, hp_succ i, add_zero, ← he'_apply u i]; exact hu i
        · rintro ⟨hup_cube, _⟩ i; have h := hup_cube (j.succAbove i)
          rwa [map_add, Pi.add_apply, hp_succ i, add_zero, ← he'_apply u i] at h
      have hfacet_surj : ∀ x ∈ cubeFacet e j b, ∃ u ∈ cubeSet e', (u : F) + p = x := fun x hx ↦
        ⟨⟨x - p, by change e (x - p) j = 0; simp [map_sub, hx.2, hp_coord j, ε]⟩,
          (htrans_mem _).mpr (by simpa [sub_add_cancel] using hx), sub_add_cancel x p⟩
      let projF' : F →L[ℝ] F' := e'.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
        fun i : Fin d ↦ (ContinuousLinearMap.proj (R := ℝ) (j.succAbove i)).comp
          e.toContinuousLinearMap)
      have hproj_val : ∀ y ∈ F', (projF' y : F) = y := fun y hy ↦ congrArg Subtype.val <|
        e'.symm_apply_eq.mpr <| funext fun i ↦ (he'_apply ⟨y, hy⟩ i).symm
      let f' : CompactContDiffMap m (cubeSet e') F' := CompactContDiffMap.ofContDiffOn
        (fun u ↦ projF' (f.extend (F'.subtypeL u + p))) (projF'.contDiff.comp_contDiffOn
          (f.contDiffOn_extend.comp (F'.subtypeL.contDiff.add contDiff_const).contDiffOn
            fun u hu ↦ ((htrans_mem u).mp hu).1))
      have hf'_val : ∀ u : cubeSet e', (f' u : F) =
          f ⟨(u.1 : F) + p, ((htrans_mem u.1).mp u.2).1⟩ := fun u ↦ by
        have hfac := (htrans_mem u.1).mp u.2
        change (projF' (f.extend ((u.1 : F) + p)) : F) = _; rw [f.extend_apply_of_mem hfac.1]
        exact hproj_val _ (hf.1 ⟨(u.1 : F) + p, hfac.1⟩ j (by rw [hfac.2]; exact hε_eq))
      have hf'_str : f' ∈ cubeStratifiedSubmodule m e' := fun u i hi ↦ by
        have hfac := (htrans_mem u.1).mp u.2
        have hce : e ((u.1 : F) + p) (j.succAbove i) = e' u.1 i := by
          rw [map_add, Pi.add_apply, hp_succ i, add_zero, he'_apply]
        rw [he'_apply (f' u) i, hf'_val u]
        exact hf.1 ⟨(u.1 : F) + p, hfac.1⟩ (j.succAbove i) (hce.symm ▸ hi)
      have hf'_lip : LipschitzOnWith K f'.extend (cubeSet e') :=
        LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
          rw [f'.extend_apply_of_mem hu, f'.extend_apply_of_mem hv, dist_eq_norm, dist_eq_norm]
          change ‖(f' ⟨u, hu⟩ : F) - (f' ⟨v, hv⟩ : F)‖ ≤ (K : ℝ) * ‖(u : F) - (v : F)‖
          rw [hf'_val ⟨u, hu⟩, hf'_val ⟨v, hv⟩]
          have h := hlip.norm_sub_le ((htrans_mem u).mp hu).1 ((htrans_mem v).mp hv).1
          rwa [f.extend_apply_of_mem ((htrans_mem u).mp hu).1,
            f.extend_apply_of_mem ((htrans_mem v).mp hv).1,
            show ((u : F) + p) - ((v : F) + p) = (u : F) - (v : F) by abel] at h
      have hih : (fun u : F' ↦ u + f'.extend u) '' cubeSet e' = cubeSet e' :=
        (ih e' ⟨hf'_str, (CompactContDiffMap.derivNorm_one_lt_one_iff_exists_lipschitzOnWith
          (isCompact_cubeSet e') (convex_cubeSet e') (interior_cubeSet_nonempty e') h1m f').mpr
          ⟨K, hK_lt, hf'_lip⟩⟩).2.2.2.1
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; obtain ⟨u, hu, rfl⟩ := hfacet_surj x hx
        have hGu : u + f'.extend u ∈ (fun w : F' ↦ w + f'.extend w) '' cubeSet e' := ⟨u, hu, rfl⟩
        rw [hih] at hGu; have hfac := (htrans_mem u).mp hu
        rw [show G ((u : F) + p) = ((u + f'.extend u : F') : F) + p by
          simp only [G, f.extend_apply_of_mem hfac.1, f'.extend_apply_of_mem hu,
            Submodule.coe_add, hf'_val ⟨u, hu⟩]; abel]
        exact (htrans_mem _).mp hGu
      · intro hy; obtain ⟨v, hv, rfl⟩ := hfacet_surj y hy
        rw [← hih] at hv; obtain ⟨u, hu, huv⟩ := hv
        refine ⟨(u : F) + p, (htrans_mem u).mp hu, ?_⟩
        have hfac := (htrans_mem u).mp hu; have huvF := congrArg Subtype.val huv
        simp only [Submodule.coe_add, f'.extend_apply_of_mem hu, hf'_val ⟨u, hu⟩] at huvF
        simp only [G, f.extend_apply_of_mem hfac.1, ← huvF]; abel
    have hG_fr : G '' frontier (cubeSet e) = frontier (cubeSet e) := by
      rw [frontier_cubeSet_eq_iUnion_cubeFacet, image_iUnion]
      refine iUnion_congr fun j ↦ ?_; rw [image_iUnion]; exact iUnion_congr fun b ↦ hG_facet j b
    have hG_cd : ContDiffOn ℝ (m : ℕ∞ω) G (cubeSet e) :=
      contDiff_id.contDiffOn.add f.contDiffOn_extend
    have hG_int_open : IsOpen (G '' interior (cubeSet e)) :=
      isOpen_image_interior_of_isUnit_fderivWithin (hG_cd.of_le (mod_cast h1m))
        fun x hx ↦ hG_unit x (interior_subset hx)
    have hG_cont : ContinuousOn G (cubeSet e) := hG_cd.continuousOn
    have hfr_sub := frontier_cubeSet_subset e
    have hG_maps : MapsTo G (cubeSet e) (cubeSet e) := fun x hx j ↦ by
      have hne : (cubeSet e).Nonempty := hΩi.mono interior_subset
      have hcoord_cont : ContinuousOn (fun y : F ↦ e (G y) j) (cubeSet e) :=
        ((ContinuousLinearMap.proj (R := ℝ) j).continuous.comp e.continuous).comp_continuousOn
          hG_cont
      obtain ⟨y_min, hy_min_mem, hy_min⟩ := hΩc.exists_isMinOn hne hcoord_cont
      have hGy_min_fr : G y_min ∈ frontier (cubeSet e) := hG_fr ▸ ⟨y_min,
        mem_frontier_of_extr_on_cube e hG_int_open hy_min_mem j
          (Or.inl fun z hz ↦ hy_min (interior_subset hz)), rfl⟩
      obtain ⟨y_max, hy_max_mem, hy_max⟩ := hΩc.exists_isMaxOn hne hcoord_cont
      have hGy_max_fr : G y_max ∈ frontier (cubeSet e) := hG_fr ▸ ⟨y_max,
        mem_frontier_of_extr_on_cube e hG_int_open hy_max_mem j
          (Or.inr fun z hz ↦ hy_max (interior_subset hz)), rfl⟩
      exact ⟨le_trans (hfr_sub hGy_min_fr j).1 (hy_min hx),
        le_trans (hy_max hx) (hfr_sub hGy_max_fr j).2⟩
    have hG_int_maps : MapsTo G (interior (cubeSet e)) (interior (cubeSet e)) := fun x hx ↦ by
      by_contra hGx_ni
      have hGx_fr : G x ∈ frontier (cubeSet e) :=
        ⟨subset_closure (hG_maps (interior_subset hx)), hGx_ni⟩
      rw [← hG_fr] at hGx_fr; obtain ⟨y, hy_fr, hGy⟩ := hGx_fr
      exact hy_fr.2 (hG_inj (hfr_sub hy_fr) (interior_subset hx) hGy ▸ hx)
    have hG_int_surj : G '' interior (cubeSet e) = interior (cubeSet e) := by
      refine Subset.antisymm (image_subset_iff.mpr hG_int_maps) ?_
      refine (Set.isConnected_interior_of_convex hΩv
        hΩi).isPreconnected.subset_left_of_subset_union hG_int_open
        (hΩc.image_of_continuousOn hG_cont).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono interior_subset)) ?_ ?_
      · intro z hz; by_cases hzm : z ∈ G '' cubeSet e
        · obtain ⟨x, hx, rfl⟩ := hzm; refine Or.inl ⟨x, ?_, rfl⟩; by_contra hxi
          have hGx_fr : G x ∈ frontier (cubeSet e) := hG_fr ▸ ⟨x, ⟨subset_closure hx, hxi⟩, rfl⟩
          exact hGx_fr.2 hz
        · exact Or.inr hzm
      · obtain ⟨x₀, hx₀⟩ := hΩi; exact ⟨G x₀, hG_int_maps hx₀, ⟨x₀, hx₀, rfl⟩⟩
    have hG_Ω_surj : G '' cubeSet e = cubeSet e := by
      refine Subset.antisymm (image_subset_iff.mpr hG_maps) fun y hy ↦ ?_
      by_cases hyi : y ∈ interior (cubeSet e)
      · rw [← hG_int_surj] at hyi; exact image_mono interior_subset hyi
      · exact image_mono hfr_sub (hG_fr.symm ▸ (⟨subset_closure hy, hyi⟩ : y ∈ frontier _))
    exact ⟨hG_inj, hG_facet, hG_int_surj, hG_Ω_surj, hG_unit⟩
/-- Every `f ∈ cubeUnitLip m e` (`1 ≤ m`) preserves each closed facet `cubeFacet e j b`. -/
theorem image_id_add_cubeFacet {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m)
    {f : CompactContDiffMap m (cubeSet e) E} (hf : f ∈ cubeUnitLip m e) (j : Fin d) (b : Bool) :
    (fun x ↦ x + f.extend x) '' cubeFacet e j b = cubeFacet e j b :=
  (id_add_cube_bijective h1m e hf).2.1 j b
/-- Every `f ∈ cubeUnitLip m e` (`1 ≤ m`) preserves `frontier (cubeSet e)`. -/
theorem image_id_add_frontier_cubeSet {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m (cubeSet e) E} (hf : f ∈ cubeUnitLip m e) :
    (fun x ↦ x + f.extend x) '' frontier (cubeSet e) = frontier (cubeSet e) := by
  rw [frontier_cubeSet_eq_iUnion_cubeFacet, image_iUnion]; refine iUnion_congr fun j ↦ ?_
  rw [image_iUnion]; exact iUnion_congr (image_id_add_cubeFacet e h1m hf j)
/-- Every `f ∈ cubeUnitLip m e` (`1 ≤ m`) preserves `interior (cubeSet e)`. -/
theorem image_id_add_interior_cubeSet {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m (cubeSet e) E} (hf : f ∈ cubeUnitLip m e) :
    (fun x ↦ x + f.extend x) '' interior (cubeSet e) = interior (cubeSet e) :=
  (id_add_cube_bijective h1m e hf).2.2.1
/-- Bundled `C^m` cube diffeomorphism `x ↦ x + f x` associated with `f ∈ cubeUnitLip m e`
(`1 ≤ m`). -/
def ofCubeStratifiedDerivNormLtOne {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m (cubeSet e) E}
    (hf : f ∈ cubeUnitLip m e) : CompactDiffeomorph m (cubeSet e) := by
  have _ := completeSpace_of_equiv_fin e; have hdata := id_add_cube_bijective h1m e hf
  set F : E → E := fun x ↦ x + f.extend x
  have hmaps : MapsTo F (cubeSet e) (cubeSet e) := fun x hx ↦ hdata.2.2.2.1 ▸ ⟨x, hx, rfl⟩
  have hsurj : ∀ y : cubeSet e, y.1 ∈ F '' cubeSet e := fun y ↦ hdata.2.2.2.1.symm ▸ y.2
  let e0 : cubeSet e ≃ cubeSet e := Equiv.ofBijective (fun x ↦ ⟨F x.1, hmaps x.2⟩)
    ⟨fun x y hxy ↦ Subtype.ext (hdata.1 x.2 y.2 (congrArg Subtype.val hxy)),
      fun y ↦ let ⟨x, hx, hFx⟩ := hsurj y; ⟨⟨x, hx⟩, Subtype.ext hFx⟩⟩
  have _ : CompactSpace (cubeSet e) := isCompact_iff_compactSpace.mp (isCompact_cubeSet e)
  have he0_cont : Continuous e0 := Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
    (continuous_subtype_val.add f.continuous).congr fun x ↦ by simp [e0, F]
  refine CompactDiffeomorph.ofHomeomorphFDerivWithinIsUnit (uniqueDiffOn_cubeSet e) h1m
    he0_cont.homeoOfEquivCompactToT2 (CompactContDiffMap.contDiffOn_extend_of_eqOn
      (contDiff_id.contDiffOn.add f.contDiffOn_extend) fun _ ↦ rfl) fun x hx ↦ ?_
  rw [fderivWithin_congr (f := F)
    (fun y hy ↦ by rw [Subtype.val_injective.extend_apply _ (0 : E → E) ⟨y, hy⟩]; rfl)
    (by rw [Subtype.val_injective.extend_apply _ (0 : E → E) ⟨x, hx⟩]; rfl)]
  exact hdata.2.2.2.2 x hx
@[simp, grind =] theorem ofCubeStratifiedDerivNormLtOne_apply {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m (cubeSet e) E}
    (hf : f ∈ cubeUnitLip m e) (x : cubeSet e) :
    (ofCubeStratifiedDerivNormLtOne e h1m hf x : E) = x.1 + f x := by
  change x.1 + f.extend x.1 = x.1 + f x; rw [f.extend_coe]
@[simp, grind =] theorem kappa_ofCubeStratifiedDerivNormLtOne {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m (cubeSet e) E}
    (hf : f ∈ cubeUnitLip m e) :
    CompactDiffeomorph.kappa (ofCubeStratifiedDerivNormLtOne e h1m hf) = f := by
  ext x; simp [CompactDiffeomorph.kappa_apply, ofCubeStratifiedDerivNormLtOne_apply]
/-- Smooth cube self-diffeomorphism `id_Ω + f` for `f ∈ cubeUnitLipSmooth e`. -/
abbrev ofCubeUnitLipSmooth {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {f : CompactSmoothMap (cubeSet e) E}
    (hf : f ∈ cubeUnitLipSmooth e) : CompactSmoothDiffeomorph (cubeSet e) :=
  ofCubeStratifiedDerivNormLtOne e le_top hf
/-- Every smooth vector field `f ∈ cubeUnitLipSmooth e` lies in `Set.range κ`. -/
theorem cubeUnitLipSmooth_subset_range_kappa {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) :
    cubeUnitLipSmooth e ⊆ Set.range (CompactDiffeomorph.kappa (m := ⊤) (Ω := cubeSet e)) :=
  fun _ hf ↦ ⟨ofCubeUnitLipSmooth e hf, kappa_ofCubeStratifiedDerivNormLtOne e le_top hf⟩
end CubePerturbation
end Papers.arxiv_2207_11141
