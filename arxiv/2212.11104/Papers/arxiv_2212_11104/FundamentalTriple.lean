module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PolyhedralFan.Basic
public import PaperLib.Geometry.Convex.PolyhedralFan.SimplicialCoordinates
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2212_11104.Quasilattice

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Convex.Cone.Basic

/-!
# Simplicial Fans, Quasirationality, and Fundamental Triples

Section 2.1 foundations for Battaglia–Prato (`arXiv:2212.11104`):

- **Maximal cones and generating rays** of a polyhedral fan `Convex.PolyhedralFan E`, together with
  active-ray bases and the face-to-subset bijection `J ⊆ I_σ ↔ τ ≤ σ` for simplicial fans.
- **Convex full-dimensional support** (`HasConvexFullSupport`): every fan with convex support of
  full dimension is the union of its maximal cones, has at least one maximal cone, and has every
  cone contained in a maximal cone.
- **Rational and quasirational fans** (`IsRationalFan`, `IsQuasirationalFan`), the cross-ratio
  irrationality criterion for proving nonrationality of fans, and the **fundamental triple**
  `FundamentalTriple n d` packaging `(Σ, Q, {X_1, ..., X_d})`.

## Main declarations

- `Papers.arxiv_2212_11104.coneDim`, `maximalCones`, `generatingRays`,
  `generatingRays_eq_range`, `coneDim_eq_card_activeRays`, `basisOfMaximalCone`,
  `faceEquivPowersetActiveRays`.
- `Papers.arxiv_2212_11104.HasConvexFullSupport`, `isComplete_hasConvexFullSupport`,
  `HasConvexFullSupport.support_eq_biUnion_maximalCones`,
  `HasConvexFullSupport.exists_le_maximalCone`.
- `Papers.arxiv_2212_11104.IsRationalFan`, `IsQuasirationalFan`,
  `IsRationalFan.exists_isQuasirationalFan`, `not_isRationalFan_of_irrational_crossRatio`.
- `Papers.arxiv_2212_11104.FundamentalTriple`, `FundamentalTriple.indexSet`,
  `FundamentalTriple.isQuasirationalFan`, `FundamentalTriple.exists_maximalCone`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`).
- Section 2.1 (lines 386–428): fans, maximal cones, generating rays, simplicial fans, face-index
  bijection, fans with convex full-dimensional support, rational and quasirational fans.
- Section 2.2 (lines 434–449): fundamental triple `(Σ, Q, {X_1, ..., X_d})`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan

/-! ### 1. Cone Dimension, Maximal Cones, and Generating Rays -/

section ConeDimensions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The dimension of a pointed cone `σ` is the `ℝ`-vector space dimension of its linear span. -/
noncomputable def coneDim (σ : PointedCone ℝ E) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (σ : Set E))

/-- Definitional unfolding of `coneDim`. -/
theorem coneDim_def (σ : PointedCone ℝ E) :
    coneDim σ = Module.finrank ℝ (Submodule.span ℝ (σ : Set E)) := by rfl

/-- The set of maximal (`n`-dimensional) cones of a polyhedral fan `Δ`. -/
def maximalCones (Δ : PolyhedralFan E) : Set (PointedCone ℝ E) :=
  {σ ∈ Δ.cones | coneDim σ = Module.finrank ℝ E}

/-- Definitional unfolding of `maximalCones`. -/
theorem maximalCones_def (Δ : PolyhedralFan E) :
    maximalCones Δ = {σ ∈ Δ.cones | coneDim σ = Module.finrank ℝ E} := by rfl

/-- Membership in `maximalCones Δ`. -/
@[simp]
theorem mem_maximalCones_iff {Δ : PolyhedralFan E} {σ : PointedCone ℝ E} :
    σ ∈ maximalCones Δ ↔ σ ∈ Δ.cones ∧ coneDim σ = Module.finrank ℝ E := by rfl

/-- The set of generating rays (`1`-dimensional cones) of a polyhedral fan `Δ`. -/
def generatingRays (Δ : PolyhedralFan E) : Set (PointedCone ℝ E) :=
  {ρ ∈ Δ.cones | coneDim ρ = 1}

/-- Definitional unfolding of `generatingRays`. -/
theorem generatingRays_def (Δ : PolyhedralFan E) :
    generatingRays Δ = {ρ ∈ Δ.cones | coneDim ρ = 1} := by rfl

/-- Membership in `generatingRays Δ`. -/
@[simp]
theorem mem_generatingRays_iff {Δ : PolyhedralFan E} {ρ : PointedCone ℝ E} :
    ρ ∈ generatingRays Δ ↔ ρ ∈ Δ.cones ∧ coneDim ρ = 1 := by rfl

/-- The zero cone `⊥` has dimension `0`. -/
@[simp]
theorem coneDim_bot : coneDim (⊥ : PointedCone ℝ E) = 0 := by
  rw [coneDim_def]
  have hspan : Submodule.span ℝ ((⊥ : PointedCone ℝ E) : Set E) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro x hx
    exact hx
  rw [hspan]
  exact finrank_bot ℝ E

/-- A single nonzero ray `ℝ ∙₊ v` has dimension `1`. -/
theorem coneDim_hull_singleton {v : E} (hv : v ≠ 0) :
    coneDim (PointedCone.hull ℝ ({v} : Set E)) = 1 :=
  PointedCone.finrank_span_coe_hull_singleton hv

/-- The `ℝ`-linear span of a conic hull `PointedCone.hull ℝ s` equals `Submodule.span ℝ s`. -/
theorem span_coe_hull (s : Set E) :
    Submodule.span ℝ ((PointedCone.hull ℝ s : PointedCone ℝ E) : Set E) = Submodule.span ℝ s := by
  refine le_antisymm ?_ (Submodule.span_mono PointedCone.subset_hull)
  rw [Submodule.span_le]
  intro x hx
  rw [SetLike.mem_coe, PointedCone.mem_hull_set] at hx
  obtain ⟨f, hf_supp, _, rfl⟩ := hx
  exact Submodule.sum_mem _ fun v hv ↦
    Submodule.smul_mem _ (f v) (Submodule.subset_span (hf_supp hv))

/-- For a ray-generated simplicial fan, the dimension of a cone equals the number of its active
ray generators. -/
theorem coneDim_eq_card_activeRays {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E} {X : ι → E}
    (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) :
    coneDim σ = (activeRays X σ).card := by
  have hli := hX.linearIndependent_activeRays hSimp hσ
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : activeRays X σ ↦ X i.1)) =
      (activeRays X σ).card := by
    simpa using finrank_span_eq_card hli
  have hset : X '' {i | X i ∈ σ} = Set.range (fun i : activeRays X σ ↦ X i.1) := by
    ext x
    simp [mem_activeRays_iff]
  conv_lhs => rw [coneDim_def, hX.cone_eq_hull hσ, span_coe_hull, hset]
  exact hcard

/-- A ray-generated simplicial cone is maximal if and only if it has `finrank ℝ E` active rays. -/
theorem mem_maximalCones_iff_card_activeRays {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E}
    {X : ι → E} (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X) {σ : PointedCone ℝ E} :
    σ ∈ maximalCones Δ ↔ σ ∈ Δ.cones ∧ (activeRays X σ).card = Module.finrank ℝ E := by
  constructor
  · rintro ⟨hσ, hdim⟩
    exact ⟨hσ, by rwa [← coneDim_eq_card_activeRays hSimp hX hσ]⟩
  · rintro ⟨hσ, hcard⟩
    exact ⟨hσ, by rw [coneDim_eq_card_activeRays hSimp hX hσ, hcard]⟩

/-- For a ray-generated simplicial fan, the generating rays are precisely the rays
`PointedCone.hull ℝ {X i}` for `i : ι`. -/
theorem generatingRays_eq_range {ι : Type*} [Finite ι] {Δ : PolyhedralFan E} {X : ι → E}
    (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X) :
    generatingRays Δ = Set.range (fun i : ι ↦ PointedCone.hull ℝ ({X i} : Set E)) := by
  cases nonempty_fintype ι
  ext ρ
  constructor
  · rintro ⟨hρ, hdim⟩
    rw [coneDim_eq_card_activeRays hSimp hX hρ, Finset.card_eq_one] at hdim
    obtain ⟨i, hi⟩ := hdim
    refine ⟨i, ?_⟩
    have hset : {j : ι | X j ∈ ρ} = {i} := by
      ext j
      change X j ∈ ρ ↔ j = i
      rw [← mem_activeRays_iff (v := X), hi, Finset.mem_singleton]
    rw [hX.cone_eq_hull hρ, hset, Set.image_singleton]
  · rintro ⟨i, rfl⟩
    exact ⟨hX.ray_mem_cones i, coneDim_hull_singleton (hX.ne_zero i)⟩

/-- Active rays of a maximal cone in a simplicial fan form an `ℝ`-basis of `E`. -/
noncomputable def basisOfMaximalCone [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {Δ : PolyhedralFan E} {X : ι → E} (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X)
    {σ : PointedCone ℝ E} (hσ : σ ∈ maximalCones Δ) :
    Module.Basis (activeRays X σ) ℝ E :=
  Module.Basis.mk (hX.linearIndependent_activeRays hSimp hσ.1) (by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : activeRays X σ ↦ X i.1)) =
        Module.finrank ℝ E := by
      have hli := hX.linearIndependent_activeRays hSimp hσ.1
      have hcard := (mem_maximalCones_iff_card_activeRays hSimp hX).mp hσ |>.2
      simpa [hcard] using finrank_span_eq_card hli
    exact (Submodule.eq_top_of_finrank_eq hfin).ge)

/-- Evaluation of `basisOfMaximalCone` on an active ray index. -/
@[simp]
theorem basisOfMaximalCone_apply [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {Δ : PolyhedralFan E} {X : ι → E} (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X)
    {σ : PointedCone ℝ E} (hσ : σ ∈ maximalCones Δ) (i : activeRays X σ) :
    basisOfMaximalCone hSimp hX hσ i = X i.1 := by
  simp [basisOfMaximalCone]

/-- For a simplicial cone `σ ∈ Δ.cones` and any subset `J ⊆ activeRays X σ`, the subcone
`PointedCone.hull ℝ (X '' J)` is a face of `σ`. -/
theorem hull_subset_isFaceOf {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E} {X : ι → E}
    (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) {J : Finset ι} (hJ : J ⊆ activeRays X σ) :
    (PointedCone.hull ℝ (X '' (J : Set ι))).IsFaceOf σ := by
  classical
  have hle : PointedCone.hull ℝ (X '' (J : Set ι)) ≤ σ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact mem_activeRays_iff.mp (hJ hj)
  refine ⟨hle, ?_⟩
  intro x y a hx hy ha hxy
  obtain ⟨cx, hcx_nn, hcx_out, hcx_sum⟩ := hX.exists_nonneg_sum_eq hσ hx
  obtain ⟨cy, hcy_nn, hcy_out, hcy_sum⟩ := hX.exists_nonneg_sum_eq hσ hy
  have hxy_sub : a • x + y ∈ PointedCone.hull ℝ (X '' (J : Set ι)) := hxy
  rw [PointedCone.mem_hull_set] at hxy_sub
  obtain ⟨f, hf_supp, hf_nn, hf_sum⟩ := hxy_sub
  have hmem_J : ∀ i : ι, i ∉ J → cx i = 0 := by
    have hcoeff : ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ J → c i = 0) ∧
        ∑ i, c i • X i = a • x + y := by
      refine ⟨fun i ↦ if i ∈ J then f (X i) else 0,
        fun i ↦ by dsimp only; split_ifs <;> [exact hf_nn (X i); exact le_rfl],
        fun i hi ↦ by simp [hi], ?_⟩
      rw [← hf_sum]
      calc ∑ i : ι, (if i ∈ J then f (X i) else 0) • X i
          = ∑ i ∈ J, f (X i) • X i := by
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
            · intro i _ hi
              simp [hi]
        _ = ∑ v ∈ J.image X, f v • v := by
            rw [Finset.sum_image]
            intro u _ v _ huv
            exact hX.injective huv
        _ = ∑ v ∈ f.support, f v • v := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro v hv
              have hv' : v ∈ X '' (J : Set ι) := hf_supp hv
              simpa [Finset.mem_image] using hv'
            · intro v _ hv
              have hzero : f v = 0 := Finsupp.notMem_support_iff.mp hv
              simp [hzero]
        _ = f.sum fun v c ↦ c • v := rfl
    obtain ⟨c, _, hc_out, hc_sum⟩ := hcoeff
    have hax_sum : ∑ i, (a * cx i + cy i) • X i = a • x + y := by
      simp_rw [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, hcx_sum, hcy_sum]
    have heq := hX.eq_of_sum_smul_eq hSimp hσ
      (c₁ := fun i ↦ a * cx i + cy i) (c₂ := c)
      (fun i hi ↦ by simp [hcx_out i hi, hcy_out i hi])
      (fun i hi ↦ hc_out i fun hij ↦ hi (mem_activeRays_iff.mp (hJ hij)))
      (hax_sum.trans hc_sum.symm)
    intro i hi
    have hsum0 : a * cx i + cy i = 0 := by rw [congrFun heq i, hc_out i hi]
    have hacx : a * cx i = 0 := by
      have h1 : 0 ≤ a * cx i := mul_nonneg ha.le (hcx_nn i)
      linarith [hcy_nn i]
    exact (mul_eq_zero.mp hacx).resolve_left ha.ne'
  rw [← hcx_sum]
  have hx_eq : ∑ i, cx i • X i = ∑ i ∈ J, cx i • X i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ ?_
    simp [hmem_J i hi]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun i hi ↦
    PointedCone.smul_mem _ (hcx_nn i) (PointedCone.subset_hull ⟨i, hi, rfl⟩)

/-- For a simplicial cone `σ ∈ Δ.cones` and `J ⊆ activeRays X σ`, the active rays of
`PointedCone.hull ℝ (X '' J)` are precisely `J`. -/
theorem activeRays_hull_eq {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E} {X : ι → E}
    (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) {J : Finset ι} (hJ : J ⊆ activeRays X σ) :
    activeRays X (PointedCone.hull ℝ (X '' (J : Set ι))) = J := by
  classical
  ext i
  rw [mem_activeRays_iff]
  constructor
  · intro hi
    by_contra hiJ
    have hface := hull_subset_isFaceOf hSimp hX hσ hJ
    have hX_mem_σ : X i ∈ σ := hface.1 hi
    rw [PointedCone.mem_hull_set] at hi
    obtain ⟨f, hf_supp, _, hf_sum⟩ := hi
    let c : ι → ℝ := fun k ↦ if k ∈ J then f (X k) else 0
    have hc_sum : ∑ k, c k • X k = X i := by
      rw [← hf_sum]
      calc ∑ k : ι, c k • X k
          = ∑ k ∈ J, f (X k) • X k := by
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            · refine Finset.sum_congr rfl fun k hk ↦ by simp [c, hk]
            · intro k _ hk; simp [c, hk]
        _ = ∑ v ∈ J.image X, f v • v := by
            rw [Finset.sum_image]
            intro u _ v _ huv; exact hX.injective huv
        _ = ∑ v ∈ f.support, f v • v := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro v hv
              have hv' : v ∈ X '' (J : Set ι) := hf_supp hv
              simpa [Finset.mem_image] using hv'
            · intro v _ hv
              simp [Finsupp.notMem_support_iff.mp hv]
        _ = f.sum fun v r ↦ r • v := rfl
    have heq := hX.eq_of_sum_smul_eq hSimp hσ
      (c₁ := c) (c₂ := fun k ↦ if k = i then 1 else 0)
      (fun k hk ↦ by
        have hkJ : k ∉ J := fun h ↦ hk (mem_activeRays_iff.mp (hJ h))
        simp [c, hkJ])
      (fun k hk ↦ by
        split_ifs with hki
        · exact absurd (hki ▸ hX_mem_σ) hk
        · rfl)
      (by simp [hc_sum])
    have hi0 := congrFun heq i
    simp [c, hiJ] at hi0
  · intro hi
    exact PointedCone.subset_hull ⟨i, hi, rfl⟩

/-- Bijective correspondence between the faces of a simplicial cone `σ ∈ Δ.cones` and the subsets
of its active ray index set `activeRays X σ`. -/
noncomputable def faceEquivPowersetActiveRays {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E}
    {X : ι → E} (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) :
    {τ : PointedCone ℝ E // τ.IsFaceOf σ} ≃ {J : Finset ι // J ⊆ activeRays X σ} where
  toFun τ :=
    ⟨activeRays X τ.1, fun i hi ↦ mem_activeRays_iff.mpr (τ.2.1 (mem_activeRays_iff.mp hi))⟩
  invFun J := ⟨PointedCone.hull ℝ (X '' (J.1 : Set ι)), hull_subset_isFaceOf hSimp hX hσ J.2⟩
  left_inv τ := by
    ext x
    have hτ_mem : τ.1 ∈ Δ.cones := Δ.mem_of_isFaceOf hσ τ.2
    have hset : X '' ((activeRays X τ.1 : Finset ι) : Set ι) = X '' {i | X i ∈ τ.1} := by
      congr 1; ext i; simp [mem_activeRays_iff]
    change x ∈ PointedCone.hull ℝ (X '' ((activeRays X τ.1 : Finset ι) : Set ι)) ↔ x ∈ τ.1
    rw [hset, ← hX.cone_eq_hull hτ_mem]
  right_inv J := by
    ext i
    simp [activeRays_hull_eq hSimp hX hσ J.2]

/-- Under `faceEquivPowersetActiveRays`, the zero cone `⊥` corresponds to the empty subset `∅`. -/
theorem faceEquivPowersetActiveRays_bot {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E}
    {X : ι → E} (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) :
    ((faceEquivPowersetActiveRays hSimp hX hσ).symm ⟨∅, Finset.empty_subset _⟩).1 = ⊥ := by
  change PointedCone.hull ℝ (X '' ((∅ : Finset ι) : Set ι)) = ⊥
  simp

end ConeDimensions

/-! ### 2. Fans with Convex Full-Dimensional Support -/

section ConvexFullSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fan `Δ` has **convex support of full dimension** if `Δ.support` is convex and has nonempty
interior. -/
def HasConvexFullSupport (Δ : PolyhedralFan E) : Prop :=
  Convex ℝ Δ.support ∧ (interior Δ.support).Nonempty

/-- Definitional unfolding of `HasConvexFullSupport`. -/
theorem hasConvexFullSupport_def (Δ : PolyhedralFan E) :
    HasConvexFullSupport Δ = (Convex ℝ Δ.support ∧ (interior Δ.support).Nonempty) := by rfl

/-- Characterization of `HasConvexFullSupport`. -/
@[simp]
theorem hasConvexFullSupport_iff {Δ : PolyhedralFan E} :
    HasConvexFullSupport Δ ↔ Convex ℝ Δ.support ∧ (interior Δ.support).Nonempty := by rfl

/-- Every complete fan has convex support of full dimension. -/
theorem isComplete_hasConvexFullSupport {Δ : PolyhedralFan E} (hComp : Δ.IsComplete) :
    HasConvexFullSupport Δ := by
  have huniv : Δ.support = Set.univ := by
    rwa [PolyhedralFan.isComplete_def] at hComp
  rw [hasConvexFullSupport_iff, huniv]
  exact ⟨convex_univ, by rw [interior_univ]; exact Set.univ_nonempty⟩

/-- A finite union of closed sets with empty interior has empty interior. -/
private theorem interior_biUnion_eq_empty {S : Set (PointedCone ℝ E)} (hS_fin : S.Finite)
    (hS_closed : ∀ σ ∈ S, IsClosed (σ : Set E))
    (hS_int : ∀ σ ∈ S, interior (σ : Set E) = ∅) :
    interior (⋃ σ ∈ S, (σ : Set E)) = ∅ := by
  induction S, hS_fin using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    rw [Set.biUnion_insert]
    have ha_closed : IsClosed (a : Set E) := hS_closed a (Set.mem_insert a s)
    have ha_int : interior (a : Set E) = ∅ := hS_int a (Set.mem_insert a s)
    have hs_int : interior (⋃ σ ∈ s, (σ : Set E)) = ∅ :=
      ih (fun σ hσ ↦ hS_closed σ (Set.mem_insert_of_mem a hσ))
         (fun σ hσ ↦ hS_int σ (Set.mem_insert_of_mem a hσ))
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let U := interior ((a : Set E) ∪ ⋃ σ ∈ s, (σ : Set E))
    have hU_open : IsOpen U := isOpen_interior
    have hU_sub : U ⊆ (a : Set E) ∪ ⋃ σ ∈ s, (σ : Set E) := interior_subset
    have hU_not_sub_a : ¬ U ⊆ (a : Set E) := by
      intro hsub
      have hxa : x ∈ interior (a : Set E) := interior_maximal hsub hU_open hx
      rw [ha_int] at hxa
      exact hxa
    obtain ⟨y, hyU, hya⟩ := Set.not_subset.mp hU_not_sub_a
    have hV_open : IsOpen (U ∩ (a : Set E)ᶜ) := hU_open.inter ha_closed.isOpen_compl
    have hV_sub : U ∩ (a : Set E)ᶜ ⊆ ⋃ σ ∈ s, (σ : Set E) := by
      rintro z ⟨hzU, hza⟩
      exact (hU_sub hzU).resolve_left hza
    have hyv : y ∈ interior (⋃ σ ∈ s, (σ : Set E)) :=
      interior_maximal hV_sub hV_open ⟨hyU, hya⟩
    rw [hs_int] at hyv
    exact hyv

/-- If `S` is convex, `y₀ ∈ interior S`, `x ∈ S`, and `0 < t < 1`, then
`t • y₀ + (1 - t) • x ∈ interior S`. -/
private theorem convex_smul_add_mem_interior {S : Set E} (hS : Convex ℝ S) {y₀ x : E}
    (hy₀ : y₀ ∈ interior S) (hx : x ∈ S) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t • y₀ + (1 - t) • x ∈ interior S := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨t * ε, mul_pos ht0 hε, fun z hz ↦ ?_⟩
  let y : E := y₀ + t⁻¹ • (z - (t • y₀ + (1 - t) • x))
  have hy_ball : y ∈ Metric.ball y₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hsub : y - y₀ = t⁻¹ • (z - (t • y₀ + (1 - t) • x)) := by
      dsimp [y]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht0).le]
    calc t⁻¹ * ‖z - (t • y₀ + (1 - t) • x)‖ < t⁻¹ * (t * ε) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = ε := by field_simp [ht0.ne']
  have hz_eq : z = t • y + (1 - t) • x := by
    dsimp [y]
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hz_eq]
  exact hS (hball hy_ball) hx ht0.le (by linarith) (by ring)

/-- A closed convex cone of dimension strictly less than `finrank ℝ E` has empty interior. -/
private theorem interior_eq_empty_of_coneDim_lt {σ : PointedCone ℝ E}
    (hlt : coneDim σ < Module.finrank ℝ E) :
    interior (σ : Set E) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hspan : Submodule.span ℝ (σ : Set E) = ⊤ := by
    have hnbhd : (Submodule.span ℝ (σ : Set E) : Set E) ∈ nhds x :=
      mem_interior_iff_mem_nhds.mp (interior_mono Submodule.subset_span hx)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
    have hx_mem : x ∈ Submodule.span ℝ (σ : Set E) := Submodule.subset_span (interior_subset hx)
    refine top_unique fun v _ ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let t : ℝ := ε / (2 * ‖v‖)
      have ht : 0 < t := div_pos hε (by positivity)
      have hxtv : x + t • v ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]
        dsimp [t]
        have hcalc : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hnv.ne']
        rw [hcalc]
        linarith
      have hmem : t • v ∈ Submodule.span ℝ (σ : Set E) := by
        have hsum : x + t • v ∈ Submodule.span ℝ (σ : Set E) := hball hxtv
        simpa using Submodule.sub_mem _ hsum hx_mem
      simpa [inv_smul_smul₀ ht.ne'] using Submodule.smul_mem _ t⁻¹ hmem
  rw [coneDim_def, hspan, finrank_top] at hlt
  exact lt_irrefl _ hlt

/-- If `Δ` has convex support of full dimension, then `Δ.support` equals the union of its maximal
cones. -/
theorem HasConvexFullSupport.support_eq_biUnion_maximalCones [FiniteDimensional ℝ E]
    {Δ : PolyhedralFan E} (h : HasConvexFullSupport Δ) :
    Δ.support = ⋃ σ ∈ maximalCones Δ, (σ : Set E) := by
  refine Set.Subset.antisymm ?_ ?_
  · let M := ⋃ σ ∈ maximalCones Δ, (σ : Set E)
    let L := ⋃ σ ∈ {σ ∈ Δ.cones | coneDim σ < Module.finrank ℝ E}, (σ : Set E)
    have hM_closed : IsClosed M :=
      (Δ.finite_cones.subset (t := maximalCones Δ) fun _ hσ ↦ hσ.1).isClosed_biUnion fun σ hσ ↦
        PointedCone.FG.isClosed (Δ.isFG hσ.1)
    have hL_int : interior L = ∅ := by
      refine interior_biUnion_eq_empty
        (Δ.finite_cones.subset fun _ hσ ↦ hσ.1)
        (fun σ hσ ↦ PointedCone.FG.isClosed (Δ.isFG hσ.1))
        (fun σ hσ ↦ interior_eq_empty_of_coneDim_lt hσ.2)
    have hsupp_sub : Δ.support ⊆ M ∪ L := by
      intro x hx
      rw [PolyhedralFan.mem_support] at hx
      obtain ⟨σ, hσ, hxσ⟩ := hx
      have hle : coneDim σ ≤ Module.finrank ℝ E := Submodule.finrank_le _
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr (Set.mem_biUnion ⟨hσ, hlt⟩ hxσ)
      · exact Or.inl (Set.mem_biUnion ⟨hσ, heq⟩ hxσ)
    have hint_sub : interior Δ.support ⊆ M := by
      intro y hy
      by_contra hyM
      have hV_open : IsOpen (interior Δ.support ∩ Mᶜ) :=
        isOpen_interior.inter hM_closed.isOpen_compl
      have hV_sub : interior Δ.support ∩ Mᶜ ⊆ L := by
        rintro z ⟨hz_int, hzM⟩
        exact (hsupp_sub (interior_subset hz_int)).resolve_left hzM
      have hyL : y ∈ interior L := interior_maximal hV_sub hV_open ⟨hy, hyM⟩
      rw [hL_int] at hyL
      exact hyL
    obtain ⟨y₀, hy₀⟩ := h.2
    intro x hx
    have hseq : ∀ n : ℕ, (1 / ((n : ℝ) + 2)) • y₀ + (1 - 1 / ((n : ℝ) + 2)) • x ∈ M := by
      intro n
      have ht0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have ht1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      exact hint_sub (convex_smul_add_mem_interior h.1 hy₀ hx ht0 ht1)
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) • y₀ + (1 - 1 / ((n : ℝ) + 2)) • x)
        Filter.atTop (nhds x) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hcomp :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine hcomp.congr fun n ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring_nf
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub h0
      simpa using (h0.smul_const y₀).add (h1.smul_const x)
    exact hM_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq)
  · intro x hx
    obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
    rw [PolyhedralFan.mem_support]
    exact ⟨σ, (mem_maximalCones_iff.mp hσ).1, hxσ⟩

/-- Every fan with convex full-dimensional support has at least one maximal cone. -/
theorem HasConvexFullSupport.nonempty_maximalCones [FiniteDimensional ℝ E] {Δ : PolyhedralFan E}
    (h : HasConvexFullSupport Δ) : (maximalCones Δ).Nonempty := by
  obtain ⟨y, hy⟩ := h.2
  have hys : y ∈ Δ.support := interior_subset hy
  rw [h.support_eq_biUnion_maximalCones] at hys
  obtain ⟨σ, hσ, _⟩ := Set.mem_iUnion₂.mp hys
  exact ⟨σ, hσ⟩

/-- In a fan with convex full-dimensional support, every cone is contained in a maximal cone. -/
theorem HasConvexFullSupport.exists_le_maximalCone [FiniteDimensional ℝ E] {Δ : PolyhedralFan E}
    (h : HasConvexFullSupport Δ) {τ : PointedCone ℝ E} (hτ : τ ∈ Δ.cones) :
    ∃ σ ∈ maximalCones Δ, τ ≤ σ := by
  have hne : (intrinsicInterior ℝ (τ : Set E)).Nonempty :=
    Set.Nonempty.intrinsicInterior (PointedCone.convex τ) ⟨0, τ.zero_mem⟩
  obtain ⟨x, hx⟩ := hne
  have hx_supp : x ∈ Δ.support := by
    rw [PolyhedralFan.mem_support]
    exact ⟨τ, hτ, intrinsicInterior_subset hx⟩
  rw [h.support_eq_biUnion_maximalCones] at hx_supp
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx_supp
  refine ⟨σ, hσ, ?_⟩
  have hface : (τ ⊓ σ).IsFaceOf τ := Δ.inf_isFaceOf_left hτ hσ.1
  have heq : τ ⊓ σ = τ :=
    hface.eq_of_mem_intrinsicInterior hx ⟨intrinsicInterior_subset hx, hxσ⟩
  exact inf_eq_left.mp heq

end ConvexFullSupport

/-! ### 3. Rational Fans, Quasirational Fans, and Nonrationality Criterion -/

section Rationality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fan `Δ` is **rational** if there exists a `ℤ`-lattice `L ⊆ E` (discrete with full `ℝ`-span,
i.e. `IsZLattice ℝ L`) that intersects every generating ray of `Δ` in a nonzero vector. -/
def IsRationalFan (Δ : PolyhedralFan E) : Prop :=
  ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L),
    IsZLattice ℝ L ∧ ∀ ρ ∈ generatingRays Δ, ∃ v ∈ L, v ∈ ρ ∧ v ≠ 0

/-- Definitional unfolding of `IsRationalFan`. -/
theorem isRationalFan_def (Δ : PolyhedralFan E) :
    IsRationalFan Δ =
      (∃ (L : Submodule ℤ E) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧ ∀ ρ ∈ generatingRays Δ, ∃ v ∈ L, v ∈ ρ ∧ v ≠ 0) := by rfl

/-- Characterization of `IsRationalFan`. -/
@[simp]
theorem isRationalFan_iff {Δ : PolyhedralFan E} :
    IsRationalFan Δ ↔
      ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L),
        IsZLattice ℝ L ∧ ∀ ρ ∈ generatingRays Δ, ∃ v ∈ L, v ∈ ρ ∧ v ≠ 0 := by rfl

/-- A fan `Δ` is **quasirational** with respect to a quasilattice `Q ⊆ E` if `Q` is a quasilattice
that intersects every generating ray of `Δ` in a nonzero vector. -/
def IsQuasirationalFan (Δ : PolyhedralFan E) (Q : Submodule ℤ E) : Prop :=
  IsQuasilattice Q ∧ ∀ ρ ∈ generatingRays Δ, ∃ v ∈ Q, v ∈ ρ ∧ v ≠ 0

/-- Definitional unfolding of `IsQuasirationalFan`. -/
theorem isQuasirationalFan_def (Δ : PolyhedralFan E) (Q : Submodule ℤ E) :
    IsQuasirationalFan Δ Q =
      (IsQuasilattice Q ∧ ∀ ρ ∈ generatingRays Δ, ∃ v ∈ Q, v ∈ ρ ∧ v ≠ 0) := by rfl

/-- Characterization of `IsQuasirationalFan`. -/
@[simp]
theorem isQuasirationalFan_iff {Δ : PolyhedralFan E} {Q : Submodule ℤ E} :
    IsQuasirationalFan Δ Q ↔
      IsQuasilattice Q ∧ ∀ ρ ∈ generatingRays Δ, ∃ v ∈ Q, v ∈ ρ ∧ v ≠ 0 := by rfl

/-- Every rational fan is quasirational with respect to its defining lattice. -/
theorem IsRationalFan.exists_isQuasirationalFan [FiniteDimensional ℝ E] {Δ : PolyhedralFan E}
    (h : IsRationalFan Δ) :
    ∃ Q : Submodule ℤ E, IsQuasirationalFan Δ Q := by
  obtain ⟨L, hdisc, hL, hmeet⟩ := h
  have : DiscreteTopology L := hdisc
  have : IsZLattice ℝ L := hL
  refine ⟨L, isQuasirationalFan_iff.mpr ⟨?_, hmeet⟩⟩
  exact isQuasilattice_iff.mpr ⟨Module.Finite.iff_fg.mp inferInstance, hL.span_top⟩

/-- If `L` is a `ℤ`-lattice in `E` and `B` is an `ℝ`-basis of `E` consisting of vectors in `L`,
then every vector `v ∈ L` has rational coordinates in the basis `B`. -/
private theorem zLattice_basis_repr_rat [FiniteDimensional ℝ E] {n : ℕ} {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] (B : Module.Basis (Fin n) ℝ E) (hB : ∀ i, B i ∈ L)
    {v : E} (hv : v ∈ L) (i : Fin n) :
    ∃ q : ℚ, (q : ℝ) = B.repr v i := by
  have hrank : Module.finrank ℤ L = n := by
    rw [ZLattice.rank ℝ L, Module.finrank_eq_card_basis B, Fintype.card_fin]
  let bL : Module.Basis (Fin n) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex
      ((Fintype.equivFin _).trans
        (finCongr (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrank])))
  let bLR : Module.Basis (Fin n) ℝ E := bL.ofZLatticeBasis ℝ L
  have hbL_sum : ∀ (u : L), (u : E) = ∑ k : Fin n, (bL.repr u k : ℝ) • bLR k := by
    intro u
    have h1 : ∑ k : Fin n, bL.repr u k • bL k = u := bL.sum_repr u
    have h2 := congrArg (fun w : L ↦ (w : E)) h1
    rw [Submodule.coe_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
    simp [bLR]
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r j ↦ bL.repr ⟨B j, hB j⟩ r
  have hA_mul : ∀ x : Fin n → ℝ,
      ((A.map (Int.castRingHom ℝ)).mulVec x) = fun r ↦ bLR.repr (∑ j, x j • B j) r := by
    intro x
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, A, map_sum, map_smul]
    change _ = Finsupp.applyAddHom r (∑ j : Fin n, x j • bLR.repr (B j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrepr : bLR.repr (B j) r = (bL.repr ⟨B j, hB j⟩ r : ℝ) := by
      have hj : B j = ∑ k : Fin n, (bL.repr ⟨B j, hB j⟩ k : ℝ) • bLR k := hbL_sum ⟨B j, hB j⟩
      conv_lhs => rw [hj]
      simp [Finsupp.single_apply]
    simp [hrepr, mul_comm]
  have hdet_ne : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    intro hdet0
    obtain ⟨x, hx_ne, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum0 : ∑ j, x j • B j = 0 := by
      apply bLR.repr.injective
      ext r
      have hr := congrFun (hA_mul x) r
      rw [hAx] at hr
      simpa using hr.symm
    have hx0 := Fintype.linearIndependent_iff.mp B.linearIndependent x hsum0
    exact hx_ne (funext hx0)
  have hdetQ_ne : (A.map (Int.castRingHom ℚ)).det ≠ 0 := by
    intro h0
    have hcast : ((A.map (Int.castRingHom ℚ)).det : ℝ) = (A.map (Int.castRingHom ℝ)).det := by
      have hdet := RingHom.map_det (Rat.castHom ℝ) (A.map (Int.castRingHom ℚ))
      change (Rat.castHom ℝ) (A.map (Int.castRingHom ℚ)).det = _
      rw [hdet]
      congr 1
    rw [h0, Rat.cast_zero] at hcast
    exact hdet_ne hcast.symm
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
  let cQ : Fin n → ℚ := AQ⁻¹.mulVec (fun r ↦ (bL.repr ⟨v, hv⟩ r : ℚ))
  refine ⟨cQ i, ?_⟩
  have hAQ_mul : AQ.mulVec cQ = fun r ↦ (bL.repr ⟨v, hv⟩ r : ℚ) := by
    dsimp [cQ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv AQ (isUnit_iff_ne_zero.mpr hdetQ_ne),
      Matrix.one_mulVec]
  have hv_eq : ∑ j, (cQ j : ℝ) • B j = v := by
    apply bLR.repr.injective
    ext r
    have hr := congrFun (hA_mul (fun j ↦ (cQ j : ℝ))) r
    rw [← hr]
    have hcast_mv :
        (A.map (Int.castRingHom ℝ)).mulVec (fun j ↦ (cQ j : ℝ)) r =
          ((AQ.mulVec cQ r : ℚ) : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, AQ]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hcast_mv, hAQ_mul]
    have hveq : v = ∑ k : Fin n, (bL.repr ⟨v, hv⟩ k : ℝ) • bLR k := hbL_sum ⟨v, hv⟩
    conv_rhs => rw [hveq]
    simp [Finsupp.single_apply]
  conv_rhs => rw [← hv_eq]
  simp [Finsupp.single_apply]

/-- Cross-ratio irrationality criterion for nonrational fans: if a ray-generated simplicial fan
has a basis of `n` ray generators `X ∘ b` and two additional ray generators `X j₁, X j₂` whose
expansion coefficients `c₁, c₂` in that basis have irrational cross-ratio
`(c₁ k₁ / c₁ k₂) * (c₂ k₂ / c₂ k₁)`, then the fan is not rational. -/
theorem not_isRationalFan_of_irrational_crossRatio [FiniteDimensional ℝ E] {n d : ℕ}
    {Δ : PolyhedralFan E} {X : Fin d → E} (hSimp : Δ.IsSimplicial) (hX : Δ.HasRayGenerators X)
    (b : Fin n → Fin d) (hb : LinearIndependent ℝ (fun i ↦ X (b i)))
    (hn : n = Module.finrank ℝ E)
    (j₁ j₂ : Fin d) (k₁ k₂ : Fin n) (c₁ c₂ : Fin n → ℝ)
    (h1 : X j₁ = ∑ i, c₁ i • X (b i))
    (h2 : X j₂ = ∑ i, c₂ i • X (b i))
    (hc₁ : c₁ k₂ ≠ 0) (hc₂ : c₂ k₁ ≠ 0)
    (hirr : Irrational ((c₁ k₁ / c₁ k₂) * (c₂ k₂ / c₂ k₁))) :
    ¬ IsRationalFan Δ := by
  rintro ⟨L, hdisc, hL, hmeet⟩
  have : DiscreteTopology L := hdisc
  have : IsZLattice ℝ L := hL
  have : Nonempty (Fin n) := ⟨k₁⟩
  have hpos : ∀ j : Fin d, ∃ r : ℝ, 0 < r ∧ r • X j ∈ L := by
    intro j
    have hρ : PointedCone.hull ℝ ({X j} : Set E) ∈ generatingRays Δ := by
      rw [generatingRays_eq_range hSimp hX]
      exact ⟨j, rfl⟩
    obtain ⟨v, hvL, hvρ, hvne⟩ := hmeet _ hρ
    rw [PointedCone.mem_hull_singleton] at hvρ
    obtain ⟨r, hr_nn, rfl⟩ := hvρ
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (by
      rintro rfl
      exact hvne (zero_smul ℝ _))
    exact ⟨r, hr_pos, hvL⟩
  choose lam hlam_pos hlam_mem using hpos
  let B₀ : Module.Basis (Fin n) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hb (by rw [Fintype.card_fin, hn])
  let B : Module.Basis (Fin n) ℝ E :=
    B₀.unitsSMul (fun i ↦ Units.mk0 (lam (b i)) (hlam_pos (b i)).ne')
  have hB_apply : ∀ i, B i = lam (b i) • X (b i) := by
    intro i
    simp [B, B₀, Module.Basis.unitsSMul_apply, Units.smul_def]
  have hB_mem : ∀ i, B i ∈ L := fun i ↦ by rw [hB_apply]; exact hlam_mem (b i)
  have hrepr_lin : ∀ (μ : ℝ) (c : Fin n → ℝ) (i : Fin n),
      B.repr (μ • ∑ k, c k • X (b k)) i = μ * c i / lam (b i) := by
    intro μ c i
    have hrew : μ • ∑ k, c k • X (b k) = ∑ k, (μ * c k / lam (b k)) • B k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hB_apply, smul_smul, smul_smul]
      congr 1
      field_simp [(hlam_pos (b k)).ne']
    rw [hrew]
    simp [Finsupp.single_apply]
  obtain ⟨q₁₁, hq₁₁⟩ := zLattice_basis_repr_rat B hB_mem (hlam_mem j₁) k₁
  obtain ⟨q₁₂, hq₁₂⟩ := zLattice_basis_repr_rat B hB_mem (hlam_mem j₁) k₂
  obtain ⟨q₂₁, hq₂₁⟩ := zLattice_basis_repr_rat B hB_mem (hlam_mem j₂) k₁
  obtain ⟨q₂₂, hq₂₂⟩ := zLattice_basis_repr_rat B hB_mem (hlam_mem j₂) k₂
  rw [h1, hrepr_lin] at hq₁₁ hq₁₂
  rw [h2, hrepr_lin] at hq₂₁ hq₂₂
  have hrat : ((((q₁₁ / q₁₂) * (q₂₂ / q₂₁) : ℚ) : ℝ)) = (c₁ k₁ / c₁ k₂) * (c₂ k₂ / c₂ k₁) := by
    push_cast
    rw [hq₁₁, hq₁₂, hq₂₁, hq₂₂]
    have hμ₁ : lam j₁ ≠ 0 := (hlam_pos j₁).ne'
    have hμ₂ : lam j₂ ≠ 0 := (hlam_pos j₂).ne'
    have hlam1 : lam (b k₁) ≠ 0 := (hlam_pos (b k₁)).ne'
    have hlam2 : lam (b k₂) ≠ 0 := (hlam_pos (b k₂)).ne'
    field_simp [hμ₁, hμ₂, hlam1, hlam2, hc₁, hc₂]
  exact hirr ⟨(q₁₁ / q₁₂) * (q₂₂ / q₂₁), hrat⟩

end Rationality

/-! ### 4. Fundamental Triples -/

section FundamentalTripleDef

/-- A **fundamental triple** `(Σ, Q, {X_1, ..., X_d})` for an `n`-dimensional complex toric
quasifold consists of a simplicial fan `Σ` in `ℝ^n` with convex full-dimensional support, a
quasilattice `Q ⊆ ℝ^n`, and ray generators `X_1, ..., X_d ∈ Q` for the `d` generating rays of `Σ`.
-/
structure FundamentalTriple (n d : ℕ) where
  /-- The underlying polyhedral fan `Σ` in `ℝ^n`. -/
  fan : PolyhedralFan (EuclideanSpace ℝ (Fin n))
  /-- `Σ` is simplicial. -/
  isSimplicial : fan.IsSimplicial
  /-- `Σ` has convex support of full dimension. -/
  hasConvexFullSupport : HasConvexFullSupport fan
  /-- The ambient quasilattice `Q ⊆ ℝ^n`. -/
  quasilattice : Submodule ℤ (EuclideanSpace ℝ (Fin n))
  /-- `Q` is a quasilattice. -/
  isQuasilattice : IsQuasilattice quasilattice
  /-- Chosen generators `X_1, ..., X_d` for the generating rays of `Σ`. -/
  rays : Fin d → EuclideanSpace ℝ (Fin n)
  /-- `rays` generates the rays and cones of `Σ`. -/
  hasRayGenerators : fan.HasRayGenerators rays
  /-- Every chosen ray generator lies in `Q`. -/
  rays_mem_quasilattice : ∀ j : Fin d, rays j ∈ quasilattice

namespace FundamentalTriple

variable {n d : ℕ} (T : FundamentalTriple n d)

/-- The index set `I_σ ⊆ Fin d` of active ray generators of a cone `σ`. -/
noncomputable def indexSet (σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) : Finset (Fin d) :=
  activeRays T.rays σ

/-- Definitional unfolding of `FundamentalTriple.indexSet`. -/
theorem indexSet_def (σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) :
    T.indexSet σ = activeRays T.rays σ := by rfl

/-- Membership in `T.indexSet σ`. -/
@[simp]
theorem mem_indexSet_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} {j : Fin d} :
    j ∈ T.indexSet σ ↔ T.rays j ∈ σ :=
  mem_activeRays_iff

/-- The fan of a fundamental triple is quasirational with respect to its quasilattice. -/
theorem isQuasirationalFan : IsQuasirationalFan T.fan T.quasilattice := by
  refine ⟨T.isQuasilattice, ?_⟩
  intro ρ hρ
  rw [generatingRays_eq_range T.isSimplicial T.hasRayGenerators] at hρ
  obtain ⟨j, rfl⟩ := hρ
  exact ⟨T.rays j, T.rays_mem_quasilattice j,
    PointedCone.subset_hull (Set.mem_singleton _), T.hasRayGenerators.ne_zero j⟩

/-- A fundamental triple always admits at least one maximal cone. -/
theorem exists_maximalCone : (maximalCones T.fan).Nonempty :=
  T.hasConvexFullSupport.nonempty_maximalCones

/-- Every maximal cone of `T` has exactly `n` active ray generators. -/
theorem card_indexSet_of_mem_maximalCones {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    (T.indexSet σ).card = n := by
  have h := (mem_maximalCones_iff_card_activeRays T.isSimplicial T.hasRayGenerators).mp hσ |>.2
  simpa [indexSet_def, finrank_euclideanSpace_fin] using h

/-- For a maximal cone `σ` of `T`, the active ray generators `{X_i | i ∈ I_σ}` form a basis of
`ℝ^n`. -/
noncomputable def basisOfMaximalCone {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    Module.Basis (T.indexSet σ) ℝ (EuclideanSpace ℝ (Fin n)) :=
  Papers.arxiv_2212_11104.basisOfMaximalCone T.isSimplicial T.hasRayGenerators hσ

/-- Evaluation of `T.basisOfMaximalCone hσ` on an active index. -/
@[simp]
theorem basisOfMaximalCone_apply {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (i : T.indexSet σ) :
    T.basisOfMaximalCone hσ i = T.rays i.1 :=
  Papers.arxiv_2212_11104.basisOfMaximalCone_apply T.isSimplicial T.hasRayGenerators hσ i

/-- Every cone of `T.fan` is contained in a maximal cone of `T.fan`. -/
theorem exists_le_maximalCone {τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ T.fan.cones) :
    ∃ σ ∈ maximalCones T.fan, τ ≤ σ :=
  T.hasConvexFullSupport.exists_le_maximalCone hτ

/-- The number of rays `d` of a fundamental triple is at least the ambient dimension `n`. -/
theorem dim_le_numRays (T : FundamentalTriple n d) : n ≤ d := by
  obtain ⟨σ, hσ⟩ := T.exists_maximalCone
  have hcard := T.card_indexSet_of_mem_maximalCones hσ
  calc n = (T.indexSet σ).card := hcard.symm
    _ ≤ Fintype.card (Fin d) := Finset.card_le_univ _
    _ = d := Fintype.card_fin d

end FundamentalTriple

end FundamentalTripleDef

end Papers.arxiv_2212_11104
