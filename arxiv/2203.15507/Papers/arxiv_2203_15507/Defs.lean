module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhagyashri Telsang, Seddik M Djouadi,
   "Computation of Centroidal Voronoi Tessellations in High Dimensional spaces",
   arXiv:2203.15507v1, https://arxiv.org/abs/2203.15507. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Centroidal Voronoi Tessellations: Core Definitions and Product Index Bijection

Core definitions and basic structural properties from Sections 2 and 3 of Telsang and Djouadi,
*Computation of Centroidal Voronoi Tessellations in High Dimensional spaces* (`arXiv:2203.15507`),
formalized under standard Lean axioms.

## Main definitions

- `IsTessellation`: pairwise-disjoint covering family of a domain `Ω` (Section 2, Item 1).
- `openVoronoiRegion`, `closedVoronoiRegion`, `lexVoronoiRegion`: strict (`<`), non-strict (`≤`),
  and lexicographically tie-broken Voronoi regions in `Ω` (Section 2, Item 2; Section 3).
- `massCentroid`, `IsMassCentroid`: density-weighted mass centroid of a region (Eq. (1),
  `eq:MassCentroidDefn`) and well-posed centroid predicate guarding nonzero finite mass.
- `IsCVT`, `IsClosedCVT`, `IsLexCVT`: centroidal Voronoi tessellation predicates for strict,
  closed, and lexicographic Voronoi regions (Section 2).
- `energyF`, `energyK`: quantization energy functionals $\mathcal{F}$ and $\mathcal{K}$
  (Eqs. (2)–(3), `eq:functionalF_QiangDu`, `eq:functionalK_QiangDu`).
- `lloydStep`: one iteration of Lloyd's alternating Voronoi–centroid update (Section 2.2).
- `productRegion`, `multiIndexEquiv`, `indexMatrix`, `productGeneratorPi`, `productGenerator`:
  Cartesian product region, lexicographic index matrix $I_{n \times N}$ (Eq. (5)), and product
  generator construction in `EuclideanSpace ℝ (Fin n)` (Section 3).

## Main results

- `isTessellation_lexVoronoiRegion`: lexicographic Voronoi regions form a tessellation of `Ω`.
- `openVoronoiRegion_ae_eq_closedVoronoiRegion`, `openVoronoiRegion_ae_eq_lexVoronoiRegion`:
  for injective generators in a finite-dimensional real inner product space, open, closed, and
  lexicographic Voronoi regions agree Lebesgue-almost everywhere.
- `IsCVT.injective`, `isCVT_iff_isClosedCVT_of_injective`, `isCVT_iff_isLexCVT_of_injective`:
  every CVT has injective generators and all three CVT variants coincide for injective generators.
- `multiIndexEquiv_lt_iff_lex`, `indexMatrix_two_three`: order-preservation of `multiIndexEquiv`
  and exact verification of the $2 \times 6$ index matrix in Eq. (5).
-/

public section

open Function MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2203_15507

/-! ### Tessellations and Voronoi Regions (Section 2) -/

section MetricDefs

variable {X ι : Type*}

/-- A family `V : ι → Set X` is a *tessellation* of `Ω` (Section 2, Item 1) if its members are
pairwise disjoint and cover `Ω`. Note that `⋃ i, V i = Ω` implies `V i ⊆ Ω` for every `i`. -/
def IsTessellation (Ω : Set X) (V : ι → Set X) : Prop :=
  Pairwise (Disjoint on V) ∧ ⋃ i, V i = Ω

/-- Characterization of `IsTessellation`. -/
lemma isTessellation_iff {Ω : Set X} {V : ι → Set X} :
    IsTessellation Ω V ↔ Pairwise (Disjoint on V) ∧ ⋃ i, V i = Ω := by rfl

/-- Every cell of a tessellation of `Ω` is contained in `Ω`. -/
lemma IsTessellation.subset {Ω : Set X} {V : ι → Set X} (hV : IsTessellation Ω V) (i : ι) :
    V i ⊆ Ω := by
  exact hV.2 ▸ subset_iUnion V i

/-- Cells of distinct indices in a tessellation are pairwise disjoint. -/
lemma IsTessellation.pairwise_disjoint {Ω : Set X} {V : ι → Set X} (hV : IsTessellation Ω V) :
    Pairwise (Disjoint on V) := by
  exact hV.1

/-- Cells of distinct indices in a tessellation are disjoint. -/
lemma IsTessellation.disjoint {Ω : Set X} {V : ι → Set X} (hV : IsTessellation Ω V) {i j : ι}
    (hij : i ≠ j) : Disjoint (V i) (V j) := by
  exact hV.1 hij

/-- The union of all cells of a tessellation equals `Ω`. -/
lemma IsTessellation.iUnion_eq {Ω : Set X} {V : ι → Set X} (hV : IsTessellation Ω V) :
    ⋃ i, V i = Ω := by
  exact hV.2

variable [PseudoMetricSpace X]

/-- The strict (open) Voronoi region $V_{z_i} = \{x \in \Omega : \forall j \ne i,\,
\|x - z_i\| < \|x - z_j\|\}$ of generator `z i` in domain `Ω` (Section 2, Item 2). -/
def openVoronoiRegion (Ω : Set X) (z : ι → X) (i : ι) : Set X :=
  {x ∈ Ω | ∀ j, j ≠ i → dist x (z i) < dist x (z j)}

/-- Membership characterization of `openVoronoiRegion`. -/
lemma mem_openVoronoiRegion_iff {Ω : Set X} {z : ι → X} {i : ι} {x : X} :
    x ∈ openVoronoiRegion Ω z i ↔ x ∈ Ω ∧ ∀ j, j ≠ i → dist x (z i) < dist x (z j) := by rfl

/-- Every open Voronoi region lies in `Ω`. -/
lemma openVoronoiRegion_subset (Ω : Set X) (z : ι → X) (i : ι) :
    openVoronoiRegion Ω z i ⊆ Ω := by
  intro _ hx; exact hx.1

/-- Open Voronoi regions of distinct indices are pairwise disjoint. -/
theorem pairwise_disjoint_openVoronoiRegion (Ω : Set X) (z : ι → X) :
    Pairwise (Disjoint on openVoronoiRegion Ω z) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun _ hxi hxj ↦ ?_
  exact lt_asymm (hxi.2 j hij.symm) (hxj.2 i hij)

/-- The closed (non-strict) Voronoi region $\{x \in \Omega : \forall j,\,
\|x - z_i\| \le \|x - z_j\|\}$ of generator `z i` in domain `Ω` (Section 3 proof). -/
def closedVoronoiRegion (Ω : Set X) (z : ι → X) (i : ι) : Set X :=
  {x ∈ Ω | ∀ j, dist x (z i) ≤ dist x (z j)}

/-- Membership characterization of `closedVoronoiRegion`. -/
lemma mem_closedVoronoiRegion_iff {Ω : Set X} {z : ι → X} {i : ι} {x : X} :
    x ∈ closedVoronoiRegion Ω z i ↔ x ∈ Ω ∧ ∀ j, dist x (z i) ≤ dist x (z j) := by rfl

/-- Every closed Voronoi region lies in `Ω`. -/
lemma closedVoronoiRegion_subset (Ω : Set X) (z : ι → X) (i : ι) :
    closedVoronoiRegion Ω z i ⊆ Ω := by
  intro _ hx; exact hx.1

/-- Every open Voronoi region is contained in the corresponding closed Voronoi region. -/
lemma openVoronoiRegion_subset_closedVoronoiRegion (Ω : Set X) (z : ι → X) (i : ι) :
    openVoronoiRegion Ω z i ⊆ closedVoronoiRegion Ω z i := by
  intro _ hx
  exact ⟨hx.1, fun j ↦ (eq_or_ne j i).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hx.2 j h).le⟩

/-- The lexicographic Voronoi region of generator `z i` in `Ω`, breaking distance ties in favor of
the smallest index in `[LinearOrder ι]`. -/
def lexVoronoiRegion (Ω : Set X) [LinearOrder ι] (z : ι → X) (i : ι) : Set X :=
  {x ∈ Ω | (∀ j, dist x (z i) ≤ dist x (z j)) ∧ ∀ j, j < i → dist x (z i) < dist x (z j)}

/-- Membership characterization of `lexVoronoiRegion`. -/
lemma mem_lexVoronoiRegion_iff [LinearOrder ι] {Ω : Set X} {z : ι → X} {i : ι} {x : X} :
    x ∈ lexVoronoiRegion Ω z i ↔
      x ∈ Ω ∧ (∀ j, dist x (z i) ≤ dist x (z j)) ∧ ∀ j, j < i → dist x (z i) < dist x (z j) := by
  rfl

/-- Every lexicographic Voronoi region lies in `Ω`. -/
lemma lexVoronoiRegion_subset [LinearOrder ι] (Ω : Set X) (z : ι → X) (i : ι) :
    lexVoronoiRegion Ω z i ⊆ Ω := by
  intro _ hx; exact hx.1

/-- Every open Voronoi region is contained in the corresponding lexicographic Voronoi region. -/
lemma openVoronoiRegion_subset_lexVoronoiRegion [LinearOrder ι] (Ω : Set X) (z : ι → X) (i : ι) :
    openVoronoiRegion Ω z i ⊆ lexVoronoiRegion Ω z i := by
  intro _ hx
  exact ⟨hx.1, fun j ↦ (eq_or_ne j i).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hx.2 j h).le,
    fun j hj ↦ hx.2 j hj.ne⟩

/-- Every lexicographic Voronoi region is contained in the corresponding closed Voronoi region. -/
lemma lexVoronoiRegion_subset_closedVoronoiRegion [LinearOrder ι] (Ω : Set X) (z : ι → X) (i : ι) :
    lexVoronoiRegion Ω z i ⊆ closedVoronoiRegion Ω z i := by
  intro _ hx; exact ⟨hx.1, hx.2.1⟩

/-- Lexicographic Voronoi regions of distinct indices are pairwise disjoint. -/
theorem pairwise_disjoint_lexVoronoiRegion [LinearOrder ι] (Ω : Set X) (z : ι → X) :
    Pairwise (Disjoint on lexVoronoiRegion Ω z) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun _ hxi hxj ↦ ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_lt_of_ge (hxi.2.1 j) (hxj.2.2 i hlt)
  · exact not_lt_of_ge (hxj.2.1 i) (hxi.2.2 j hgt)

/-- Over a finite nonempty linearly ordered index type, the lexicographic Voronoi regions cover
`Ω`. -/
theorem iUnion_lexVoronoiRegion [Finite ι] [Nonempty ι] [LinearOrder ι] (Ω : Set X)
    (z : ι → X) : ⋃ i, lexVoronoiRegion Ω z i = Ω := by
  classical
  cases nonempty_fintype ι
  ext x
  simp only [mem_iUnion, mem_lexVoronoiRegion_iff]
  refine ⟨fun ⟨_, hxΩ, _⟩ ↦ hxΩ, fun hxΩ ↦ ?_⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ dist x (z j))
    Finset.univ_nonempty
  let S : Finset ι := Finset.univ.filter fun j ↦ ∀ k, dist x (z j) ≤ dist x (z k)
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun k ↦
    hi₀ k (Finset.mem_univ k)⟩⟩
  let m := S.min' hSne
  have hm : ∀ k, dist x (z m) ≤ dist x (z k) := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  refine ⟨m, hxΩ, hm, fun j hj ↦ lt_of_le_of_ne (hm j) fun heq ↦ ?_⟩
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun k ↦ heq ▸ hm k⟩
  exact not_le_of_gt hj (Finset.min'_le S j hjS)

/-- Over a finite nonempty linearly ordered index type, the lexicographic Voronoi regions form a
tessellation of `Ω` (Section 2, Item 1). -/
theorem isTessellation_lexVoronoiRegion [Finite ι] [Nonempty ι] [LinearOrder ι] (Ω : Set X)
    (z : ι → X) : IsTessellation Ω (lexVoronoiRegion Ω z) :=
  ⟨pairwise_disjoint_lexVoronoiRegion Ω z, iUnion_lexVoronoiRegion Ω z⟩

/-- Closed Voronoi regions over a finite index type are measurable whenever `Ω` is measurable. -/
@[measurability]
theorem measurableSet_closedVoronoiRegion [MeasurableSpace X] [OpensMeasurableSpace X] [Finite ι]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (z : ι → X) (i : ι) :
    MeasurableSet (closedVoronoiRegion Ω z i) := by
  have heq : closedVoronoiRegion Ω z i =
      Ω ∩ ⋂ j : ι, {x : X | dist x (z i) ≤ dist x (z j)} := by
    ext x; simp [mem_closedVoronoiRegion_iff]
  rw [heq]
  exact hΩ.inter (MeasurableSet.iInter fun j ↦
    (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet)

/-- Open Voronoi regions over a finite index type are measurable whenever `Ω` is measurable. -/
@[measurability]
theorem measurableSet_openVoronoiRegion [MeasurableSpace X] [OpensMeasurableSpace X] [Finite ι]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (z : ι → X) (i : ι) :
    MeasurableSet (openVoronoiRegion Ω z i) := by
  have heq : openVoronoiRegion Ω z i =
      Ω ∩ ⋂ (j : ι) (_ : j ≠ i), {x : X | dist x (z i) < dist x (z j)} := by
    ext x; simp [mem_openVoronoiRegion_iff]
  rw [heq]
  exact hΩ.inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet)

/-- Lexicographic Voronoi regions over a finite index type are measurable whenever `Ω` is
measurable. -/
@[measurability]
theorem measurableSet_lexVoronoiRegion [MeasurableSpace X] [OpensMeasurableSpace X] [Finite ι]
    [LinearOrder ι] {Ω : Set X} (hΩ : MeasurableSet Ω) (z : ι → X) (i : ι) :
    MeasurableSet (lexVoronoiRegion Ω z i) := by
  have heq : lexVoronoiRegion Ω z i =
      closedVoronoiRegion Ω z i ∩
        ⋂ (j : ι) (_ : j < i), {x : X | dist x (z i) < dist x (z j)} := by
    ext x; simp [mem_lexVoronoiRegion_iff, mem_closedVoronoiRegion_iff, and_assoc]
  rw [heq]
  exact (measurableSet_closedVoronoiRegion hΩ z i).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet)

end MetricDefs

/-! ### Bisector Nullity and A.E. Equivalence of Voronoi Variants -/

section BisectorNullity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- In a finite-dimensional real inner product space with an additive Haar measure, the equidistant
bisector hyperplane `{x | dist x p = dist x q}` of two distinct points `p ≠ q` has measure zero. -/
theorem volume_bisector_eq_zero {p q : E} (hpq : p ≠ q) :
    volume {x : E | dist x p = dist x q} = 0 := by
  let φ : E →ₗ[ℝ] ℝ := (innerSL ℝ (q - p)).toLinearMap
  let x₀ : E := (1 / 2 : ℝ) • (p + q)
  let H : AffineSubspace ℝ E := AffineSubspace.mk' x₀ (LinearMap.ker φ)
  have hsub : {x : E | dist x p = dist x q} ⊆ (H : Set E) := by
    intro x hx
    change x -ᵥ x₀ ∈ LinearMap.ker φ
    rw [LinearMap.mem_ker, vsub_eq_sub]
    have hsq : ‖x - p‖ ^ 2 = ‖x - q‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, hx]
    rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
    change ⟪q - p, x - (1 / 2 : ℝ) • (p + q)⟫ = 0
    rw [inner_sub_right, inner_smul_right, inner_add_right, inner_sub_left, inner_sub_left,
      inner_sub_left, real_inner_comm q p, real_inner_comm x p, real_inner_comm x q,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at *
    linarith
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hmem : x₀ + (q - p) ∈ (H : Set E) := by rw [htop]; trivial
    change (x₀ + (q - p)) -ᵥ x₀ ∈ LinearMap.ker φ at hmem
    rw [LinearMap.mem_ker, vsub_eq_sub, add_sub_cancel_left] at hmem
    have hzero : ‖q - p‖ ^ 2 = 0 := by
      simpa only [φ, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_self_eq_norm_sq] using hmem
    exact hpq (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne)

/-- For an injective finite generator family in a finite-dimensional real inner product space,
the open and closed Voronoi regions agree almost everywhere with respect to `volume`. -/
theorem openVoronoiRegion_ae_eq_closedVoronoiRegion {ι : Type*} [Finite ι] (Ω : Set E)
    {z : ι → E} (hz : Function.Injective z) (i : ι) :
    openVoronoiRegion Ω z i =ᵐ[volume] closedVoronoiRegion Ω z i := by
  have hdiff : closedVoronoiRegion Ω z i \ openVoronoiRegion Ω z i ⊆
      ⋃ (j : ι) (_ : j ≠ i), {x : E | dist x (z i) = dist x (z j)} := by
    intro x ⟨hxcl, hxnot⟩
    rw [mem_openVoronoiRegion_iff] at hxnot
    push Not at hxnot
    obtain ⟨j, hji, hle⟩ := hxnot hxcl.1
    exact mem_iUnion₂.mpr ⟨j, hji, le_antisymm (hxcl.2 j) hle⟩
  have hnull : volume (closedVoronoiRegion Ω z i \ openVoronoiRegion Ω z i) = 0 := by
    refine measure_mono_null hdiff ?_
    refine measure_iUnion_null fun j ↦ measure_iUnion_null fun hji ↦ ?_
    exact volume_bisector_eq_zero (hz.ne hji.symm)
  exact (ae_subset.mpr (by
    rw [Set.sdiff_eq_empty.mpr (openVoronoiRegion_subset_closedVoronoiRegion Ω z i),
      measure_empty])).antisymm (ae_subset.mpr hnull)

/-- For an injective finite generator family in a finite-dimensional real inner product space,
the open and lexicographic Voronoi regions agree almost everywhere with respect to `volume`. -/
theorem openVoronoiRegion_ae_eq_lexVoronoiRegion {ι : Type*} [Finite ι] [LinearOrder ι]
    (Ω : Set E) {z : ι → E} (hz : Function.Injective z) (i : ι) :
    openVoronoiRegion Ω z i =ᵐ[volume] lexVoronoiRegion Ω z i := by
  have h1 : openVoronoiRegion Ω z i ≤ᵐ[volume] lexVoronoiRegion Ω z i :=
    ae_subset.mpr (by
      rw [Set.sdiff_eq_empty.mpr (openVoronoiRegion_subset_lexVoronoiRegion Ω z i), measure_empty])
  have h2 : lexVoronoiRegion Ω z i ≤ᵐ[volume] closedVoronoiRegion Ω z i :=
    ae_subset.mpr (by
      rw [Set.sdiff_eq_empty.mpr (lexVoronoiRegion_subset_closedVoronoiRegion Ω z i),
        measure_empty])
  exact h1.antisymm (h2.trans (openVoronoiRegion_ae_eq_closedVoronoiRegion Ω hz i).symm.subset)

/-- For an injective finite generator family in a finite-dimensional real inner product space,
the lexicographic and closed Voronoi regions agree almost everywhere with respect to `volume`. -/
theorem lexVoronoiRegion_ae_eq_closedVoronoiRegion {ι : Type*} [Finite ι] [LinearOrder ι]
    (Ω : Set E) {z : ι → E} (hz : Function.Injective z) (i : ι) :
    lexVoronoiRegion Ω z i =ᵐ[volume] closedVoronoiRegion Ω z i :=
  (openVoronoiRegion_ae_eq_lexVoronoiRegion Ω hz i).symm.trans
    (openVoronoiRegion_ae_eq_closedVoronoiRegion Ω hz i)

end BisectorNullity

/-! ### Mass Centroid, CVT Predicates, Energy Functionals, and Lloyd Map (Section 2) -/

section CentroidAndEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- The density-weighted mass centroid
$z_{V, \rho}^c = (\int_V \rho(x)\,dx)^{-1} \int_V \rho(x)\,x\,dx$ of a region `V` under density
`ρ` (Eq. (1), `eq:MassCentroidDefn`). -/
noncomputable def massCentroid (V : Set E) (ρ : E → ℝ) : E :=
  (∫ x in V, ρ x)⁻¹ • ∫ x in V, ρ x • x

/-- Formula for `massCentroid` as the mass-normalized first moment integral. -/
lemma massCentroid_eq_inv_smul (V : Set E) (ρ : E → ℝ) :
    massCentroid V ρ = (∫ x in V, ρ x)⁻¹ • ∫ x in V, ρ x • x := by rfl

/-- Multiplying `massCentroid V ρ` by the nonzero mass `∫ x in V, ρ x` recovers the first moment
`∫ x in V, ρ x • x`. -/
theorem mass_smul_massCentroid {V : Set E} {ρ : E → ℝ} (hmass : (∫ x in V, ρ x) ≠ 0) :
    (∫ x in V, ρ x) • massCentroid V ρ = ∫ x in V, ρ x • x := by
  rw [massCentroid_eq_inv_smul, smul_inv_smul₀ hmass]

/-- On `ℝ`, `massCentroid V ρ` equals `(∫ x in V, x * ρ x) / (∫ x in V, ρ x)`. -/
theorem massCentroid_real_eq_div (V : Set ℝ) (ρ : ℝ → ℝ) :
    massCentroid V ρ = (∫ x in V, x * ρ x) / (∫ x in V, ρ x) := by
  rw [massCentroid, smul_eq_mul, div_eq_inv_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- Predicate stating that `z` is the well-defined mass centroid of `V` under density `ρ`:
both `ρ` and `x ↦ ρ x • x` are integrable on `V`, the mass `∫ x in V, ρ x` is nonzero, and
`z = massCentroid V ρ`. -/
def IsMassCentroid (V : Set E) (ρ : E → ℝ) (z : E) : Prop :=
  IntegrableOn ρ V volume ∧
    IntegrableOn (fun x ↦ ρ x • x) V volume ∧
    (∫ x in V, ρ x) ≠ 0 ∧
    z = massCentroid V ρ

/-- Characterization of `IsMassCentroid`. -/
lemma isMassCentroid_iff {V : Set E} {ρ : E → ℝ} {z : E} :
    IsMassCentroid V ρ z ↔
      IntegrableOn ρ V volume ∧
      IntegrableOn (fun x ↦ ρ x • x) V volume ∧
      (∫ x in V, ρ x) ≠ 0 ∧
      z = massCentroid V ρ := by rfl

/-- `IsMassCentroid` is invariant under replacing `V` by a `volume`-a.e. equal set. -/
theorem isMassCentroid_congr_set {V W : Set E} {ρ : E → ℝ} {z : E} (hVW : V =ᵐ[volume] W) :
    IsMassCentroid V ρ z ↔ IsMassCentroid W ρ z := by
  have h1 : IntegrableOn ρ V volume ↔ IntegrableOn ρ W volume := integrableOn_congr_set_ae hVW
  have h2 : IntegrableOn (fun x ↦ ρ x • x) V volume ↔ IntegrableOn (fun x ↦ ρ x • x) W volume :=
    integrableOn_congr_set_ae hVW
  have h3 : (∫ x in V, ρ x) = ∫ x in W, ρ x := setIntegral_congr_set hVW
  have h4 : (∫ x in V, ρ x • x) = ∫ x in W, ρ x • x := setIntegral_congr_set hVW
  simp only [IsMassCentroid, massCentroid, h1, h2, h3, h4]

/-- A generator family `z : ι → E` forms a *Centroidal Voronoi Tessellation* (CVT) of `Ω` under
density `ρ` (Section 2) if every generator `z i` is the well-defined mass centroid of its open
Voronoi region `openVoronoiRegion Ω z i`. -/
def IsCVT (Ω : Set E) (ρ : E → ℝ) (z : ι → E) : Prop :=
  ∀ i, IsMassCentroid (openVoronoiRegion Ω z i) ρ (z i)

/-- Characterization of `IsCVT`. -/
lemma isCVT_iff {Ω : Set E} {ρ : E → ℝ} {z : ι → E} :
    IsCVT Ω ρ z ↔ ∀ i, IsMassCentroid (openVoronoiRegion Ω z i) ρ (z i) := by rfl

/-- Every CVT generator family is automatically injective (coinciding generators yield empty open
Voronoi regions with zero mass). -/
theorem IsCVT.injective {Ω : Set E} {ρ : E → ℝ} {z : ι → E} (hz : IsCVT Ω ρ z) :
    Function.Injective z := by
  intro i j hij
  by_contra hne
  have hempty : openVoronoiRegion Ω z i = ∅ := by
    ext x
    simp only [mem_openVoronoiRegion_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hlt
    exact lt_irrefl _ (hij ▸ hlt j (Ne.symm hne))
  have hmass := (hz i).2.2.1
  rw [hempty, setIntegral_empty] at hmass
  exact hmass rfl

/-- Closed-cell variant of a Centroidal Voronoi Tessellation, using `closedVoronoiRegion`
(matching the non-strict inequalities in Section 3). -/
def IsClosedCVT (Ω : Set E) (ρ : E → ℝ) (z : ι → E) : Prop :=
  ∀ i, IsMassCentroid (closedVoronoiRegion Ω z i) ρ (z i)

/-- Characterization of `IsClosedCVT`. -/
lemma isClosedCVT_iff {Ω : Set E} {ρ : E → ℝ} {z : ι → E} :
    IsClosedCVT Ω ρ z ↔ ∀ i, IsMassCentroid (closedVoronoiRegion Ω z i) ρ (z i) := by rfl

/-- Lexicographic-tessellation variant of a Centroidal Voronoi Tessellation, using
`lexVoronoiRegion` (a literal tessellation in the sense of Section 2, Item 1). -/
def IsLexCVT [LinearOrder ι] (Ω : Set E) (ρ : E → ℝ) (z : ι → E) : Prop :=
  ∀ i, IsMassCentroid (lexVoronoiRegion Ω z i) ρ (z i)

/-- Characterization of `IsLexCVT`. -/
lemma isLexCVT_iff [LinearOrder ι] {Ω : Set E} {ρ : E → ℝ} {z : ι → E} :
    IsLexCVT Ω ρ z ↔ ∀ i, IsMassCentroid (lexVoronoiRegion Ω z i) ρ (z i) := by rfl

/-- One step of Lloyd's alternating Voronoi–centroid algorithm (Section 2.2): each generator `z i`
is replaced by the mass centroid of its lexicographic Voronoi cell (retaining `z i` if the cell
has zero mass). -/
noncomputable def lloydStep [LinearOrder ι] (Ω : Set E) (ρ : E → ℝ) (z : ι → E) (i : ι) : E :=
  if (∫ x in lexVoronoiRegion Ω z i, ρ x) = 0 then z i
  else massCentroid (lexVoronoiRegion Ω z i) ρ

/-- On a cell of nonzero mass, `lloydStep` returns `massCentroid`. -/
lemma lloydStep_of_mass_ne_zero [LinearOrder ι] {Ω : Set E} {ρ : E → ℝ} {z : ι → E} {i : ι}
    (hm : (∫ x in lexVoronoiRegion Ω z i, ρ x) ≠ 0) :
    lloydStep Ω ρ z i = massCentroid (lexVoronoiRegion Ω z i) ρ := by
  simp [lloydStep, hm]

/-- On a cell of zero mass, `lloydStep` retains the generator `z i`. -/
lemma lloydStep_of_mass_eq_zero [LinearOrder ι] {Ω : Set E} {ρ : E → ℝ} {z : ι → E} {i : ι}
    (hm : (∫ x in lexVoronoiRegion Ω z i, ρ x) = 0) :
    lloydStep Ω ρ z i = z i := by
  simp [lloydStep, hm]

end CentroidAndEnergy

section EnergyDefs

variable {E ι : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- The quantization energy functional
$\mathcal{F}((z_i, V_i), i \in I_N) = \sum_i \int_{V_i} \rho(x) \|x - z_i\|^2\,dx$
(Eq. (2), `eq:functionalF_QiangDu`). -/
noncomputable def energyF [Fintype ι] (ρ : E → ℝ) (z : ι → E) (V : ι → Set E) : ℝ :=
  ∑ i : ι, ∫ x in V i, ρ x * ‖x - z i‖ ^ 2

/-- Sum-of-integrals formula for `energyF`. -/
lemma energyF_eq_sum [Fintype ι] (ρ : E → ℝ) (z : ι → E) (V : ι → Set E) :
    energyF ρ z V = ∑ i : ι, ∫ x in V i, ρ x * ‖x - z i‖ ^ 2 := by rfl

/-- The Voronoi quantization energy functional
$\mathcal{K}((z_i), i \in I_N) = \sum_i \int_{V_{z_i}} \rho(x) \|x - z_i\|^2\,dx$
(Eq. (3), `eq:functionalK_QiangDu`). -/
noncomputable def energyK [Fintype ι] (Ω : Set E) (ρ : E → ℝ) (z : ι → E) : ℝ :=
  energyF ρ z (openVoronoiRegion Ω z)

/-- Formula relating `energyK` to `energyF` on `openVoronoiRegion`. -/
lemma energyK_eq_energyF [Fintype ι] (Ω : Set E) (ρ : E → ℝ) (z : ι → E) :
    energyK Ω ρ z = energyF ρ z (openVoronoiRegion Ω z) := by rfl

end EnergyDefs

section CentroidAndEnergyInner

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- For an injective finite generator family in a finite-dimensional real inner product space,
`IsCVT` and `IsClosedCVT` are equivalent. -/
theorem isCVT_iff_isClosedCVT_of_injective [Finite ι] {Ω : Set E} {ρ : E → ℝ} {z : ι → E}
    (hz : Function.Injective z) : IsCVT Ω ρ z ↔ IsClosedCVT Ω ρ z :=
  forall_congr' fun i ↦ isMassCentroid_congr_set
    (openVoronoiRegion_ae_eq_closedVoronoiRegion Ω hz i)

/-- For an injective finite generator family in a finite-dimensional real inner product space,
`IsCVT` and `IsLexCVT` are equivalent. -/
theorem isCVT_iff_isLexCVT_of_injective [Finite ι] [LinearOrder ι] {Ω : Set E} {ρ : E → ℝ}
    {z : ι → E} (hz : Function.Injective z) : IsCVT Ω ρ z ↔ IsLexCVT Ω ρ z :=
  forall_congr' fun i ↦ isMassCentroid_congr_set
    (openVoronoiRegion_ae_eq_lexVoronoiRegion Ω hz i)

/-- For an injective generator family in a finite-dimensional real inner product space, `energyK`
coincides with `energyF` evaluated on closed Voronoi regions. -/
theorem energyK_eq_energyF_closedVoronoiRegion [Fintype ι] {Ω : Set E} {ρ : E → ℝ} {z : ι → E}
    (hz : Function.Injective z) :
    energyK Ω ρ z = energyF ρ z (closedVoronoiRegion Ω z) :=
  Finset.sum_congr rfl fun i _ ↦
    setIntegral_congr_set (openVoronoiRegion_ae_eq_closedVoronoiRegion Ω hz i)

/-- For an injective generator family in a finite-dimensional real inner product space, `energyK`
coincides with `energyF` evaluated on lexicographic Voronoi regions. -/
theorem energyK_eq_energyF_lexVoronoiRegion [Fintype ι] [LinearOrder ι] {Ω : Set E} {ρ : E → ℝ}
    {z : ι → E} (hz : Function.Injective z) :
    energyK Ω ρ z = energyF ρ z (lexVoronoiRegion Ω z) :=
  Finset.sum_congr rfl fun i _ ↦
    setIntegral_congr_set (openVoronoiRegion_ae_eq_lexVoronoiRegion Ω hz i)

end CentroidAndEnergyInner

/-! ### Product Regions, Lexicographic Index Matrix $I_{n \times N}$, and Product Generators -/

section ProductConstruction

/-- The Cartesian product region $\Omega_1 \times \dots \times \Omega_n \subseteq
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ (Section 3). -/
def productRegion {n : ℕ} (Ω : Fin n → Set ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Ω i}

/-- Membership characterization of `productRegion`. -/
lemma mem_productRegion_iff {n : ℕ} {Ω : Fin n → Set ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ productRegion Ω ↔ ∀ i, x i ∈ Ω i := by rfl

/-- `productRegion Ω` is the preimage of `Set.univ.pi Ω` under `WithLp.ofLp 2`. -/
lemma productRegion_eq_preimage_univ_pi {n : ℕ} (Ω : Fin n → Set ℝ) :
    productRegion Ω = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' (Set.univ.pi Ω) := by
  ext x
  simp [productRegion, Set.mem_pi]

/-- `productRegion Ω` is measurable whenever each coordinate region `Ω i` is measurable. -/
@[measurability]
theorem measurableSet_productRegion {n : ℕ} {Ω : Fin n → Set ℝ}
    (hΩ : ∀ i, MeasurableSet (Ω i)) : MeasurableSet (productRegion Ω) := by
  rw [productRegion_eq_preimage_univ_pi]
  exact (MeasurableSet.univ_pi hΩ).preimage (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable

/-- Lexicographic (big-endian) bijection between linear indices `Fin (∏ i, N i)` and multi-indices
`∀ i : Fin n, Fin (N i)`, matching the column enumeration of the index matrix $I_{n \times N}$ in
Section 3, Eq. (5). -/
def multiIndexEquiv : ∀ {n : ℕ} (N : Fin n → ℕ),
    Fin (∏ i : Fin n, N i) ≃ (∀ i : Fin n, Fin (N i))
  | 0, _ =>
    { toFun := fun _ i ↦ i.elim0
      invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun k ↦ by
        apply Fin.ext
        have hk : k.1 < 1 := by simpa using k.2
        change 0 = k.1
        omega
      right_inv := fun f ↦ funext fun i ↦ i.elim0 }
  | n + 1, N =>
    (finCongr (Fin.prod_univ_succ N)).trans <|
      finProdFinEquiv.symm.trans <|
        (Equiv.prodCongr (Equiv.refl (Fin (N 0)))
            (multiIndexEquiv (fun i : Fin n ↦ N i.succ))).trans
          (Fin.consEquiv (fun i : Fin (n + 1) ↦ Fin (N i)))

/-- The $(i, k)$ entry $I_{n \times N}(i, k) \in \mathrm{Fin}(N_i)$ of the index matrix
$I_{n \times N}$ (Section 3, Eq. (5)). -/
def indexMatrix {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (k : Fin (∏ r : Fin n, N r)) : Fin (N i) :=
  multiIndexEquiv N k i

/-- Evaluation of `indexMatrix` in terms of `multiIndexEquiv`. -/
lemma indexMatrix_eq {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (k : Fin (∏ r : Fin n, N r)) :
    indexMatrix N i k = multiIndexEquiv N k i := by rfl

/-- Order characterization of `finProdFinEquiv.symm`: smaller linear index corresponds to
lexicographically smaller pair. -/
private lemma finProdFinEquiv_symm_lt_iff {m k : ℕ} {a b : Fin (m * k)} :
    a < b ↔
      (finProdFinEquiv.symm a).1 < (finProdFinEquiv.symm b).1 ∨
        ((finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 ∧
          (finProdFinEquiv.symm a).2 < (finProdFinEquiv.symm b).2) := by
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [Equiv.symm_apply_apply, Fin.lt_def, Fin.ext_iff]
  change a₂.1 + k * a₁.1 < b₂.1 + k * b₁.1 ↔ a₁.1 < b₁.1 ∨ (a₁.1 = b₁.1 ∧ a₂.1 < b₂.1)
  have ha2 : a₂.1 < k := a₂.2
  have hb2 : b₂.1 < k := b₂.2
  constructor
  · intro h
    by_cases h1 : a₁.1 = b₁.1
    · right
      refine ⟨h1, ?_⟩
      rw [h1] at h
      omega
    · left
      by_contra hge
      have hgt : b₁.1 < a₁.1 := by omega
      have hmul : k * b₁.1 + k ≤ k * a₁.1 := by
        have := Nat.mul_le_mul_left k hgt
        omega
      omega
  · rintro (h1 | ⟨h1, h2⟩)
    · have hmul : k * a₁.1 + k ≤ k * b₁.1 := by
        have := Nat.mul_le_mul_left k h1
        omega
      omega
    · rw [h1]
      omega

/-- `multiIndexEquiv` is strictly order-preserving from `Fin (∏ i, N i)` to the lexicographic
order on `∀ i : Fin n, Fin (N i)`: `k₁ < k₂` iff at the first differing coordinate `i`,
`multiIndexEquiv N k₁ i < multiIndexEquiv N k₂ i`. -/
theorem multiIndexEquiv_lt_iff_lex : ∀ {n : ℕ} (N : Fin n → ℕ)
    (k₁ k₂ : Fin (∏ i : Fin n, N i)),
    k₁ < k₂ ↔
      ∃ i : Fin n,
        (∀ j : Fin n, j < i → multiIndexEquiv N k₁ j = multiIndexEquiv N k₂ j) ∧
        multiIndexEquiv N k₁ i < multiIndexEquiv N k₂ i
  | 0, N, k₁, k₂ => by
    constructor
    · intro h
      have h1 : k₁.1 < 1 := by simpa using k₁.2
      have h2 : k₂.1 < 1 := by simpa using k₂.2
      exact absurd h (by omega)
    · rintro ⟨i, _⟩
      exact i.elim0
  | n + 1, N, k₁, k₂ => by
    let p₁ := finProdFinEquiv.symm (finCongr (Fin.prod_univ_succ N) k₁)
    let p₂ := finProdFinEquiv.symm (finCongr (Fin.prod_univ_succ N) k₂)
    have hlt_iff : k₁ < k₂ ↔ p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2 < p₂.2) := by
      have hc : k₁ < k₂ ↔
          finCongr (Fin.prod_univ_succ N) k₁ < finCongr (Fin.prod_univ_succ N) k₂ := Iff.rfl
      rw [hc]
      exact finProdFinEquiv_symm_lt_iff
    rw [hlt_iff, multiIndexEquiv_lt_iff_lex (fun j : Fin n ↦ N j.succ) p₁.2 p₂.2]
    constructor
    · rintro (h0 | ⟨h0, i, hprev, hi⟩)
      · exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), h0⟩
      · refine ⟨i.succ, fun j hj ↦ ?_, hi⟩
        cases j using Fin.cases with
        | zero => exact h0
        | succ j' => exact hprev j' (Fin.succ_lt_succ_iff.mp hj)
    · rintro ⟨i, hprev, hi⟩
      cases i using Fin.cases with
      | zero => exact Or.inl hi
      | succ i' =>
        right
        refine ⟨hprev 0 (Fin.succ_pos i'), i', fun j hj ↦ ?_, hi⟩
        exact hprev j.succ (Fin.succ_lt_succ_iff.mpr hj)

/-- Concrete check of Eq. (5) (`main.tex:229-234`): for $n = 2$, $N_1 = 2$, $N_2 = 3$, the 6
columns of `indexMatrix ![2, 3]` are `(0,0), (0,1), (0,2), (1,0), (1,1), (1,2)` (1-based:
`[[1,1,1,2,2,2], [1,2,3,1,2,3]]`). -/
theorem indexMatrix_two_three :
    (fun k : Fin (∏ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i) ↦
        ((indexMatrix ![2, 3] 0 k).1, (indexMatrix ![2, 3] 1 k).1)) =
      ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] := by
  funext k
  fin_cases k <;> rfl

/-- Multi-indexed product generator $\hat{z}^*_{(k_1, \dots, k_n)} =
(z^*_{1, k_1}, \dots, z^*_{n, k_n}) \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$
(Section 3, Eq. (6)). -/
def productGeneratorPi {n : ℕ} {N : Fin n → ℕ} (z : ∀ i : Fin n, Fin (N i) → ℝ)
    (k : ∀ i : Fin n, Fin (N i)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z i (k i))

/-- Identification of `productGeneratorPi` as `WithLp.toLp 2`. -/
lemma productGeneratorPi_eq_toLp {n : ℕ} {N : Fin n → ℕ} (z : ∀ i : Fin n, Fin (N i) → ℝ)
    (k : ∀ i : Fin n, Fin (N i)) :
    productGeneratorPi z k = WithLp.toLp 2 (fun i ↦ z i (k i)) := by rfl

/-- Coordinate evaluation of `productGeneratorPi`. -/
@[simp]
lemma productGeneratorPi_apply {n : ℕ} {N : Fin n → ℕ} (z : ∀ i : Fin n, Fin (N i) → ℝ)
    (k : ∀ i : Fin n, Fin (N i)) (i : Fin n) :
    productGeneratorPi z k i = z i (k i) := by rfl

/-- Linearly indexed product generator
$z^*_k \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ for
$k \in \mathrm{Fin}(\prod_i N_i)$ obtained via the index matrix $I_{n \times N}$
(Section 3, boxed construction and Eq. (6)). -/
def productGenerator {n : ℕ} {N : Fin n → ℕ} (z : ∀ i : Fin n, Fin (N i) → ℝ)
    (k : Fin (∏ i : Fin n, N i)) : EuclideanSpace ℝ (Fin n) :=
  productGeneratorPi z (multiIndexEquiv N k)

/-- Identification of `productGenerator` with `productGeneratorPi` via `multiIndexEquiv`. -/
lemma productGenerator_eq_productGeneratorPi {n : ℕ} {N : Fin n → ℕ}
    (z : ∀ i : Fin n, Fin (N i) → ℝ) (k : Fin (∏ i : Fin n, N i)) :
    productGenerator z k = productGeneratorPi z (multiIndexEquiv N k) := by rfl

/-- Identification of `productGenerator` as `WithLp.toLp 2`. -/
lemma productGenerator_eq_toLp {n : ℕ} {N : Fin n → ℕ} (z : ∀ i : Fin n, Fin (N i) → ℝ)
    (k : Fin (∏ i : Fin n, N i)) :
    productGenerator z k = WithLp.toLp 2 (fun i ↦ z i (indexMatrix N i k)) := by rfl

/-- Coordinate evaluation of `productGenerator` in terms of `indexMatrix`. -/
@[simp]
lemma productGenerator_apply {n : ℕ} {N : Fin n → ℕ} (z : ∀ i : Fin n, Fin (N i) → ℝ)
    (k : Fin (∏ i : Fin n, N i)) (i : Fin n) :
    productGenerator z k i = z i (indexMatrix N i k) := by rfl

/-- `productGenerator z` is injective whenever every 1D generator family `z i` is injective. -/
theorem productGenerator_injective {n : ℕ} {N : Fin n → ℕ} {z : ∀ i : Fin n, Fin (N i) → ℝ}
    (hz : ∀ i, Function.Injective (z i)) : Function.Injective (productGenerator z) := by
  intro k₁ k₂ h
  apply (multiIndexEquiv N).injective
  funext i
  have hi : productGenerator z k₁ i = productGenerator z k₂ i :=
    congrFun (congrArg WithLp.ofLp h) i
  exact hz i hi

end ProductConstruction

end Papers.arxiv_2203_15507

end
