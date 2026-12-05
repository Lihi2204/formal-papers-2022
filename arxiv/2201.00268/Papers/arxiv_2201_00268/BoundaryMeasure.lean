module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Konidas, "Double algebraic genericity
   of universal harmonic functions on trees", arXiv:2201.00268,
   https://arxiv.org/abs/2201.00268. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Bases

/-!
# Boundary Measure, Null Completion, and Level Approximation on Rooted Trees

This module formalizes the boundary measure space $(\partial T, \mathcal{M}, \mathbb{P})$ and
level-measurable approximation on a locally finite rooted tree $(T, x_0)$ with positive transition
weights $q(x, y) > 0$ ($\sum_{y \in S(x)} q(x, y) = 1$) from Konidas's paper on double algebraic
genericity of universal harmonic functions on trees:

1. **Tree level and geodesic downray lemmas**: child and parent transitions across
   `SimpleGraph.IsTree.levelFinset`, unique intersection of rooted geodesic rays with each level,
   and existence of downrays under branching.
2. **Boundary sectors and level $\sigma$-algebras**: boundary sectors `boundarySector` ($B_x$),
   finite-partition level $\sigma$-algebras `levelSigma` ($\mathcal{M}_n$), monotonicity
   `levelSigma_mono`, characterization of $\mathcal{M}_n$-measurable functions as sector-constant
   functions, and the cylinder $\sigma$-algebra `cylinderSigma`.
3. **Ionescu–Tulcea probability measure and null completion**: construction of `boundaryPreProb` via
   `ProbabilityTheory.Kernel.trajMeasure` on level vertices, cylinder measure formulas, positivity
   on all sectors, and the complete probability space `(CompletedBoundary, boundaryProb)`.
4. **Approximation by level-constant functions**: $\varepsilon$-approximation of completed
   $\mathcal{M}$-measurable sets by finite unions of level sectors, approximation of
   `AEStronglyMeasurable` functions into separable metrizable complex topological vector spaces by
   level-constant functions taking values in a countable dense set plus `0`, and extraction of a
   countable dense sequence of level-constant functions.

## Main declarations

- Level and downray lemmas: `mem_levelFinset_of_isChild`,
  `isChild_treeParent_of_mem_levelFinset_succ`, `eq_of_mem_range_of_mem_levelFinset`,
  `existsUnique_mem_range_inter_levelFinset`, `exists_isDownrayFrom_of_branch`,
  `exists_isDownray_of_branch`.
- Boundary sectors and $\sigma$-algebras: `boundarySector`, `mem_boundarySector_iff`,
  `boundarySector_root`, `boundarySector_nonempty`, `boundarySector_subset_of_isAncestor`,
  `disjoint_boundarySector_of_dist_eq_of_ne`, `pairwise_disjoint_boundarySector_levelFinset`,
  `biUnion_boundarySector_levelFinset`, `boundarySector_eq_biUnion_children`, `levelSigma`,
  `measurableSet_boundarySector_levelSigma`, `levelSigma_mono`,
  `measurable_top_levelSigma_of_const_on_sector`, `measurable_levelSigma_of_const_on_sector`,
  `stronglyMeasurable_levelSigma_of_const_on_sector`,
  `measurable_levelSigma_iff_const_on_sector`, `cylinderSigma`, `instMeasurableSpaceBoundary`,
  `levelSigma_le_cylinderSigma`, `measurableSet_boundarySector`,
  `cylinderSigma_eq_generateFrom_sectors`.
- Boundary probability measure and completion: `boundaryPreProb`,
  `instIsProbabilityMeasure_boundaryPreProb`, `boundaryPreProb_boundarySector_succ`,
  `boundaryPreProb_boundarySector`, `boundaryPreProb_boundarySector_pos`, `CompletedBoundary`,
  `boundaryProb`, `instIsProbabilityMeasure_boundaryProb`, `instIsComplete_boundaryProb`,
  `completedSector`, `mem_completedSector_iff`, `measurableSet_completedSector`,
  `boundaryProb_completedSector`, `boundaryProb_completedSector_pos`,
  `biUnion_completedSector_levelFinset`, `pairwise_disjoint_completedSector_levelFinset`,
  `IsLevelConstant`, `IsLevelConstant.mono`, `IsLevelConstant.stronglyMeasurable`,
  `IsLevelConstant.aestronglyMeasurable`.
- Approximation theorems: `exists_levelSet_measure_symmDiff_lt`,
  `exists_isLevelConstant_aestronglyMeasurable_close`, `exists_countable_dense_levelConstant`.

## Source correspondence

Corresponds to `article.tex`:
- Section 1 (Introduction, boundary $\partial T$, sectors $B_x$, level $\sigma$-algebras
  $\mathcal{M}_n$, consistency and completed probability space
  $(\partial T, \mathcal{M}, \mathbb{P})$).
- Section 2 (A more general setting: approximation of $\mathcal{M}$-measurable functions into
  separable metrizable complex topological vector spaces $E$ by a countable sequence of
  $\mathcal{M}_{k(n)}$-measurable functions).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2201_00268

/-! ### Tree Level and Geodesic Downray Lemmas -/

section TreeLevels

/-- If `x` lies at level `n` and `y` is a child of `x`, then `y` lies at level `n + 1`. -/
theorem mem_levelFinset_of_isChild {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ x y : V} {n : ℕ}
    (hx : x ∈ hT.levelFinset x₀ n) (hxy : hT.IsChild x₀ x y) :
    y ∈ hT.levelFinset x₀ (n + 1) := by
  rw [hT.mem_levelFinset_iff] at hx ⊢
  rw [(hT.isChild_iff_adj_and_dist_eq.mp hxy).2, hx]

/-- Every vertex `y` at level `n + 1` has parent at level `n` and is a child of its parent. -/
theorem isChild_treeParent_of_mem_levelFinset_succ {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ y : V} {n : ℕ}
    (hy : y ∈ hT.levelFinset x₀ (n + 1)) :
    hT.treeParent x₀ y ∈ hT.levelFinset x₀ n ∧ hT.IsChild x₀ (hT.treeParent x₀ y) y := by
  have hdist : T.dist x₀ y = n + 1 := hT.mem_levelFinset_iff.mp hy
  have hne : y ≠ x₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hdist; omega
  have hchild := hT.isChild_treeParent hne
  refine ⟨hT.mem_levelFinset_iff.mpr ?_, hchild⟩
  have hcd := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
  omega

/-- Any vertex on a rooted geodesic downray `e` that belongs to level `n` equals `e.1 n`. -/
theorem eq_of_mem_range_of_mem_levelFinset {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ z : V} {n : ℕ} (e : hT.Boundary x₀)
    (hz_range : z ∈ Set.range e.1) (hz_level : z ∈ hT.levelFinset x₀ n) :
    z = e.1 n := by
  obtain ⟨m, rfl⟩ := hz_range
  have hm : T.dist x₀ (e.1 m) = m := by simpa using e.2.dist_root m
  have hn : T.dist x₀ (e.1 m) = n := hT.mem_levelFinset_iff.mp hz_level
  rw [hm.symm.trans hn]

/-- A rooted geodesic downray intersects each level `n` in a unique vertex. -/
theorem existsUnique_mem_range_inter_levelFinset {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ : V} (e : hT.Boundary x₀) (n : ℕ) :
    ∃! z : V, z ∈ Set.range e.1 ∧ z ∈ hT.levelFinset x₀ n := by
  refine ⟨e.1 n, ⟨⟨n, rfl⟩, hT.mem_levelFinset_iff.mpr (by simpa using e.2.dist_root n)⟩, ?_⟩
  rintro z ⟨hz_range, hz_level⟩
  exact eq_of_mem_range_of_mem_levelFinset e hz_range hz_level

private theorem exists_isDownrayFrom_of_children_nonempty {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ : V}
    (hNonempty : ∀ u : V, (hT.childrenFinset x₀ u).Nonempty) (x : V) :
    ∃ r : ℕ → V, hT.IsDownrayFrom x₀ x r := by
  choose next hnext using hNonempty
  refine ⟨fun n ↦ next^[n] x, rfl, fun n ↦ ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hT.mem_childrenFinset_iff.mp (hnext (next^[n] x))

/-- Under uniform branching of at least `2` children per vertex, every vertex starts an infinite
geodesic downray. -/
theorem exists_isDownrayFrom_of_branch {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ : V}
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card) (x : V) :
    ∃ r : ℕ → V, hT.IsDownrayFrom x₀ x r :=
  exists_isDownrayFrom_of_children_nonempty
    (fun u ↦ Finset.card_pos.mp (by have := hBranch u; omega)) x

/-- Under uniform branching of at least `2` children per vertex, the tree boundary is nonempty. -/
theorem exists_isDownray_of_branch {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ : V}
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card) :
    Nonempty (hT.Boundary x₀) :=
  ⟨⟨_, (exists_isDownrayFrom_of_branch hBranch x₀).choose_spec⟩⟩

end TreeLevels

/-! ### Boundary Sectors and Level Sigma-Algebras -/

section BoundarySectors

/-- The boundary sector `B_x` of vertex `x`: the set of rooted downrays passing through `x`. -/
def boundarySector {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ x : V) :
    Set (hT.Boundary x₀) :=
  {e | e.1 (T.dist x₀ x) = x}

theorem boundarySector_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ x : V) :
    boundarySector T hT x₀ x = {e | e.1 (T.dist x₀ x) = x} := rfl

@[simp, grind =]
theorem mem_boundarySector_iff {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {x₀ x : V}
    (e : hT.Boundary x₀) : e ∈ boundarySector T hT x₀ x ↔ e.1 (T.dist x₀ x) = x := Iff.rfl

@[simp]
theorem boundarySector_root {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V) :
    boundarySector T hT x₀ x₀ = Set.univ := by ext e; simp [e.2.1]

private theorem boundarySector_nonempty_of_children_nonempty {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ : V}
    (hNonempty : ∀ u : V, (hT.childrenFinset x₀ u).Nonempty) (x : V) :
    (boundarySector T hT x₀ x).Nonempty := by
  obtain ⟨r, hr⟩ := exists_isDownrayFrom_of_children_nonempty hNonempty x
  refine ⟨⟨_, hr.prepend_uniquePath⟩, ?_⟩
  rw [mem_boundarySector_iff]
  simp only [le_refl, ↓reduceIte]
  rw [← hT.uniquePath_length_eq_dist x₀ x, SimpleGraph.Walk.getVert_length]

/-- Under uniform branching, every boundary sector `B_x` is nonempty. -/
theorem boundarySector_nonempty {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ : V}
    (hBranch : ∀ u : V, 2 ≤ (hT.childrenFinset x₀ u).card) (x : V) :
    (boundarySector T hT x₀ x).Nonempty :=
  boundarySector_nonempty_of_children_nonempty
    (fun u ↦ Finset.card_pos.mp (by have := hBranch u; omega)) x

/-- If `x` is an ancestor of `y`, then `B_y ⊆ B_x`. -/
theorem boundarySector_subset_of_isAncestor {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    {x₀ x y : V} (hxy : hT.IsAncestor x₀ x y) :
    boundarySector T hT x₀ y ⊆ boundarySector T hT x₀ x := by
  intro e hy
  rw [mem_boundarySector_iff] at hy ⊢
  have hle : T.dist x₀ x ≤ T.dist x₀ y := hT.vertexLength_le_of_isAncestor hxy
  exact (e.2.unique_at_dist hle (by rwa [hy]) (by simp)).symm

/-- Distinct vertices at equal distance from the root have disjoint boundary sectors. -/
theorem disjoint_boundarySector_of_dist_eq_of_ne {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} {x₀ x y : V} (hdist : T.dist x₀ x = T.dist x₀ y) (hne : x ≠ y) :
    Disjoint (boundarySector T hT x₀ x) (boundarySector T hT x₀ y) := by
  rw [Set.disjoint_left]
  intro e hx hy
  rw [mem_boundarySector_iff] at hx hy
  exact hne (hx.symm.trans (hdist ▸ hy))

/-- The boundary sectors of vertices at level `n` are pairwise disjoint. -/
theorem pairwise_disjoint_boundarySector_levelFinset {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V) (n : ℕ) :
    (hT.levelFinset x₀ n : Set V).PairwiseDisjoint (boundarySector T hT x₀) := by
  intro x hx y hy hne
  exact disjoint_boundarySector_of_dist_eq_of_ne
    ((hT.mem_levelFinset_iff.mp hx).trans (hT.mem_levelFinset_iff.mp hy).symm) hne

/-- The boundary sectors of vertices at level `n` cover the entire tree boundary. -/
theorem biUnion_boundarySector_levelFinset {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (n : ℕ) :
    (⋃ x ∈ hT.levelFinset x₀ n, boundarySector T hT x₀ x) = Set.univ := by
  ext e
  simp only [Set.mem_iUnion, mem_boundarySector_iff, Set.mem_univ, iff_true]
  have hdist : T.dist x₀ (e.1 n) = n := by simpa using e.2.dist_root n
  exact ⟨e.1 n, hT.mem_levelFinset_iff.mpr hdist, by rw [hdist]⟩

/-- The boundary sector of `x` decomposes as the union of the boundary sectors of its children. -/
theorem boundarySector_eq_biUnion_children {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ x : V) :
    boundarySector T hT x₀ x =
      ⋃ y ∈ hT.childrenFinset x₀ x, boundarySector T hT x₀ y := by
  ext e
  simp only [Set.mem_iUnion, hT.mem_childrenFinset_iff, mem_boundarySector_iff]
  constructor
  · intro hx
    have hchild : hT.IsChild x₀ x (e.1 (T.dist x₀ x + 1)) := by
      simpa [hx] using e.2.2 (T.dist x₀ x)
    refine ⟨e.1 (T.dist x₀ x + 1), hchild, ?_⟩
    rw [(hT.isChild_iff_adj_and_dist_eq.mp hchild).2]
  · rintro ⟨y, hxy, hy⟩
    exact boundarySector_subset_of_isAncestor hxy.isAncestor hy

private theorem boundarySector_eq_biUnion_levelFinset_of_le {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V) {m n : ℕ} (hmn : m ≤ n)
    {x : V} (hx : x ∈ hT.levelFinset x₀ m) [DecidablePred fun y ↦ hT.IsAncestor x₀ x y] :
    boundarySector T hT x₀ x =
      ⋃ y ∈ (hT.levelFinset x₀ n).filter (fun y ↦ hT.IsAncestor x₀ x y),
        boundarySector T hT x₀ y := by
  ext e
  simp only [Set.mem_iUnion, mem_boundarySector_iff]
  constructor
  · intro he
    have hn : T.dist x₀ (e.1 n) = n := by simpa using e.2.dist_root n
    have hm : T.dist x₀ x = m := hT.mem_levelFinset_iff.mp hx
    have hanc : hT.IsAncestor x₀ x (e.1 n) := by
      rw [← he, hm]; exact e.2.isAncestor_of_le hmn
    exact ⟨e.1 n, Finset.mem_filter.mpr ⟨hT.mem_levelFinset_iff.mpr hn, hanc⟩, by rw [hn]⟩
  · rintro ⟨y, hy, hy_mem⟩
    exact boundarySector_subset_of_isAncestor (Finset.mem_filter.mp hy).2 hy_mem

/-- The level-`n` $\sigma$-algebra $\mathcal{M}_n$ generated by the level-`n` boundary sectors. -/
@[instance_reducible]
def levelSigma {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (n : ℕ) : MeasurableSpace (hT.Boundary x₀) :=
  MeasurableSpace.generateFrom {S | ∃ x ∈ hT.levelFinset x₀ n, S = boundarySector T hT x₀ x}

theorem levelSigma_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (n : ℕ) :
    levelSigma T hT x₀ n = MeasurableSpace.generateFrom
      {S | ∃ x ∈ hT.levelFinset x₀ n, S = boundarySector T hT x₀ x} := rfl

/-- Every level-`n` boundary sector is measurable with respect to `levelSigma T hT x₀ n`. -/
theorem measurableSet_boundarySector_levelSigma {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ x : V} {n : ℕ} (hx : x ∈ hT.levelFinset x₀ n) :
    @MeasurableSet (hT.Boundary x₀) (levelSigma T hT x₀ n) (boundarySector T hT x₀ x) :=
  MeasurableSpace.measurableSet_generateFrom ⟨x, hx, rfl⟩

/-- The level $\sigma$-algebras form an increasing filtration:
`m ≤ n → levelSigma m ≤ levelSigma n`. -/
theorem levelSigma_mono {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) {m n : ℕ} (hmn : m ≤ n) : levelSigma T hT x₀ m ≤ levelSigma T hT x₀ n := by
  classical
  refine MeasurableSpace.generateFrom_le ?_
  rintro S ⟨x, hx, rfl⟩
  rw [boundarySector_eq_biUnion_levelFinset_of_le T hT x₀ hmn hx]
  exact @Finset.measurableSet_biUnion _ _ (levelSigma T hT x₀ n) _ _ fun y hy ↦
    measurableSet_boundarySector_levelSigma (Finset.mem_filter.mp hy).1

private theorem preimage_eq_biUnion_of_const_on_finset_cover {α ι E : Type*} (S : Finset ι)
    (P : ι → Set α) (hcov : (⋃ i ∈ S, P i) = Set.univ) (h : α → E)
    (hconst : ∀ i ∈ S, ∃ c : E, ∀ a ∈ P i, h a = c) (T : Set E)
    [DecidablePred fun i ↦ ∃ a ∈ P i, h a ∈ T] :
    h ⁻¹' T = ⋃ i ∈ S.filter (fun i ↦ ∃ a ∈ P i, h a ∈ T), P i := by
  ext a
  simp only [Set.mem_preimage, Set.mem_iUnion]
  constructor
  · intro ha
    have huniv : a ∈ ⋃ i ∈ S, P i := hcov.symm ▸ Set.mem_univ a
    simp only [Set.mem_iUnion] at huniv
    obtain ⟨i, hi, hai⟩ := huniv
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, a, hai, ha⟩, hai⟩
  · rintro ⟨i, hi, hai⟩
    obtain ⟨hiS, a', ha'i, ha'⟩ := Finset.mem_filter.mp hi
    obtain ⟨c, hc⟩ := hconst i hiS
    rw [hc a hai, ← hc a' ha'i]
    exact ha'

private theorem stronglyMeasurable_of_const_on_finset_cover {α ι E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] (S : Finset ι) (P : ι → Set α)
    (hmeas : ∀ i ∈ S, MeasurableSet (P i)) (hcov : (⋃ i ∈ S, P i) = Set.univ)
    (h : α → E) (hconst : ∀ i ∈ S, ∃ c : E, ∀ a ∈ P i, h a = c) :
    StronglyMeasurable h := by
  classical
  let sf : SimpleFunc α E :=
    { toFun := h
      measurableSet_fiber' := fun b ↦ by
        rw [preimage_eq_biUnion_of_const_on_finset_cover S P hcov h hconst {b}]
        exact Finset.measurableSet_biUnion _ fun i hi ↦ hmeas i (Finset.mem_filter.mp hi).1
      finite_range' := by
        have hsub : Set.range h ⊆ ⋃ i ∈ S, h '' P i := by
          rintro _ ⟨a, rfl⟩
          have huniv : a ∈ ⋃ i ∈ S, P i := hcov.symm ▸ Set.mem_univ a
          simp only [Set.mem_iUnion] at huniv ⊢
          obtain ⟨i, hi, hai⟩ := huniv
          exact ⟨i, hi, a, hai, rfl⟩
        refine (S.finite_toSet.biUnion fun i hi ↦ ?_).subset hsub
        obtain ⟨c, hc⟩ := hconst i hi
        exact (Set.finite_singleton c).subset (by rintro _ ⟨a, ha, rfl⟩; exact hc a ha) }
  exact sf.stronglyMeasurable

/-- Any function constant on each level-`n` boundary sector is measurable into the discrete
$\sigma$-algebra `⊤` on `E` with respect to `levelSigma T hT x₀ n`. -/
theorem measurable_top_levelSigma_of_const_on_sector {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ : V} {n : ℕ} {E : Type*} {h : hT.Boundary x₀ → E}
    (hconst : ∀ x ∈ hT.levelFinset x₀ n, ∃ c : E, ∀ e ∈ boundarySector T hT x₀ x, h e = c) :
    @Measurable (hT.Boundary x₀) E (levelSigma T hT x₀ n) ⊤ h := by
  classical
  intro U _
  rw [preimage_eq_biUnion_of_const_on_finset_cover (hT.levelFinset x₀ n)
    (boundarySector T hT x₀) (biUnion_boundarySector_levelFinset T hT x₀ n) h hconst U]
  exact @Finset.measurableSet_biUnion _ _ (levelSigma T hT x₀ n) _ _ fun x hx ↦
    measurableSet_boundarySector_levelSigma (Finset.mem_filter.mp hx).1

/-- Any function constant on each level-`n` boundary sector is measurable for any measurable space
structure on `E` with respect to `levelSigma T hT x₀ n`. -/
theorem measurable_levelSigma_of_const_on_sector {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ : V} {n : ℕ} {E : Type*} [MeasurableSpace E]
    {h : hT.Boundary x₀ → E}
    (hconst : ∀ x ∈ hT.levelFinset x₀ n, ∃ c : E, ∀ e ∈ boundarySector T hT x₀ x, h e = c) :
    @Measurable (hT.Boundary x₀) E (levelSigma T hT x₀ n) _ h :=
  (measurable_top_levelSigma_of_const_on_sector hconst).mono le_rfl le_top

/-- Any function constant on each level-`n` boundary sector is strongly measurable with respect to
`levelSigma T hT x₀ n` for any topological space `E`. -/
theorem stronglyMeasurable_levelSigma_of_const_on_sector {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ : V} {n : ℕ} {E : Type*} [TopologicalSpace E]
    {h : hT.Boundary x₀ → E}
    (hconst : ∀ x ∈ hT.levelFinset x₀ n, ∃ c : E, ∀ e ∈ boundarySector T hT x₀ x, h e = c) :
    @StronglyMeasurable (hT.Boundary x₀) E _ (levelSigma T hT x₀ n) h :=
  @stronglyMeasurable_of_const_on_finset_cover _ _ _ (levelSigma T hT x₀ n) _
    (hT.levelFinset x₀ n) (boundarySector T hT x₀)
    (fun _ hx ↦ measurableSet_boundarySector_levelSigma hx)
    (biUnion_boundarySector_levelFinset T hT x₀ n) h hconst

private theorem exists_finset_eq_of_measurableSet_levelSigma {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ : V} {n : ℕ} {A : Set (hT.Boundary x₀)}
    (hA : @MeasurableSet (hT.Boundary x₀) (levelSigma T hT x₀ n) A) :
    ∃ S ⊆ hT.levelFinset x₀ n, A = ⋃ x ∈ S, boundarySector T hT x₀ x := by
  classical
  let mFin : MeasurableSpace (hT.Boundary x₀) :=
    { MeasurableSet' := fun B ↦
        ∃ S ⊆ hT.levelFinset x₀ n, B = ⋃ x ∈ S, boundarySector T hT x₀ x
      measurableSet_empty := ⟨∅, Finset.empty_subset _, by simp⟩
      measurableSet_compl := by
        rintro B ⟨S, hS, rfl⟩
        refine ⟨hT.levelFinset x₀ n \ S, Finset.sdiff_subset, ?_⟩
        ext e
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_sdiff, not_exists]
        constructor
        · intro he
          have huniv : e ∈ ⋃ x ∈ hT.levelFinset x₀ n, boundarySector T hT x₀ x :=
            (biUnion_boundarySector_levelFinset T hT x₀ n).symm ▸ Set.mem_univ e
          simp only [Set.mem_iUnion] at huniv
          obtain ⟨x, hx, hex⟩ := huniv
          exact ⟨x, ⟨hx, fun hxS ↦ he x hxS hex⟩, hex⟩
        · rintro ⟨x, ⟨hx, hxS⟩, hex⟩ y hyS hey
          exact Set.disjoint_left.mp
            (pairwise_disjoint_boundarySector_levelFinset T hT x₀ n hx (hS hyS)
              (fun h ↦ hxS (h ▸ hyS))) hex hey
      measurableSet_iUnion := by
        intro f hf
        choose S hS hfS using hf
        refine ⟨(hT.levelFinset x₀ n).filter (fun x ↦ ∃ i : ℕ, x ∈ S i),
          Finset.filter_subset _ _, ?_⟩
        ext e
        simp only [Set.mem_iUnion, Finset.mem_filter, hfS]
        exact ⟨fun ⟨i, x, hx, hex⟩ ↦ ⟨x, ⟨hS i hx, i, hx⟩, hex⟩,
          fun ⟨x, ⟨_, i, hx⟩, hex⟩ ↦ ⟨i, x, hx, hex⟩⟩ }
  have hle : levelSigma T hT x₀ n ≤ mFin := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro B ⟨x, hx, rfl⟩
    exact ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp⟩
  exact hle A hA

/-- Any function measurable into a space with measurable singletons with respect to
`levelSigma T hT x₀ n` is constant on each nonempty level-`n` boundary sector. -/
theorem eq_on_boundarySector_of_measurable_levelSigma {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ x : V} {n : ℕ} {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {h : hT.Boundary x₀ → E}
    (hm : @Measurable (hT.Boundary x₀) E (levelSigma T hT x₀ n) _ h)
    (hx : x ∈ hT.levelFinset x₀ n) {e₁ e₂ : hT.Boundary x₀}
    (he₁ : e₁ ∈ boundarySector T hT x₀ x) (he₂ : e₂ ∈ boundarySector T hT x₀ x) :
    h e₁ = h e₂ := by
  obtain ⟨S, hS, hpre⟩ :=
    exists_finset_eq_of_measurableSet_levelSigma (hm (measurableSet_singleton (h e₁)))
  have he₁_pre : e₁ ∈ h ⁻¹' {h e₁} := rfl
  rw [hpre] at he₁_pre
  simp only [Set.mem_iUnion] at he₁_pre
  obtain ⟨y, hyS, he₁y⟩ := he₁_pre
  have hxy : x = y := by
    by_contra hne
    exact Set.disjoint_left.mp
      (pairwise_disjoint_boundarySector_levelFinset T hT x₀ n hx (hS hyS) hne) he₁ he₁y
  have he₂_pre : e₂ ∈ h ⁻¹' {h e₁} := by
    rw [hpre]; simp only [Set.mem_iUnion]; exact ⟨y, hyS, hxy ▸ he₂⟩
  exact (Set.mem_singleton_iff.mp he₂_pre).symm

/-- A function into a nonempty space with measurable singletons is measurable with respect to
`levelSigma T hT x₀ n` if and only if it is constant on every level-`n` boundary sector. -/
theorem measurable_levelSigma_iff_const_on_sector {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} [T.LocallyFinite] {x₀ : V} {n : ℕ} {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Nonempty E] {h : hT.Boundary x₀ → E} :
    @Measurable (hT.Boundary x₀) E (levelSigma T hT x₀ n) _ h ↔
      ∀ x ∈ hT.levelFinset x₀ n, ∃ c : E, ∀ e ∈ boundarySector T hT x₀ x, h e = c := by
  refine ⟨fun hm x hx ↦ ?_, measurable_levelSigma_of_const_on_sector⟩
  by_cases hne : (boundarySector T hT x₀ x).Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    exact ⟨h e₀, fun e he ↦ eq_on_boundarySector_of_measurable_levelSigma hm hx he he₀⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨Classical.arbitrary E, fun e he ↦ (hne ▸ he).elim⟩

/-- The cylinder $\sigma$-algebra on `hT.Boundary x₀` generated by all level $\sigma$-algebras. -/
@[instance_reducible]
def cylinderSigma {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) : MeasurableSpace (hT.Boundary x₀) :=
  ⨆ n : ℕ, levelSigma T hT x₀ n

theorem cylinderSigma_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) : cylinderSigma T hT x₀ = ⨆ n : ℕ, levelSigma T hT x₀ n := rfl

/-- Scoped `MeasurableSpace` instance on `hT.Boundary x₀` induced by `cylinderSigma`. -/
scoped instance instMeasurableSpaceBoundary {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) : MeasurableSpace (hT.Boundary x₀) :=
  cylinderSigma T hT x₀

/-- Each level $\sigma$-algebra `levelSigma T hT x₀ n` is contained in `cylinderSigma T hT x₀`. -/
theorem levelSigma_le_cylinderSigma {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (n : ℕ) : levelSigma T hT x₀ n ≤ cylinderSigma T hT x₀ :=
  le_iSup (levelSigma T hT x₀) n

/-- Every boundary sector `boundarySector T hT x₀ x` is measurable in `cylinderSigma T hT x₀`. -/
theorem measurableSet_boundarySector {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ x : V) : MeasurableSet (boundarySector T hT x₀ x) :=
  levelSigma_le_cylinderSigma T hT x₀ (T.dist x₀ x) _
    (measurableSet_boundarySector_levelSigma (hT.mem_levelFinset_iff.mpr rfl))

/-- The cylinder $\sigma$-algebra equals the $\sigma$-algebra generated by all boundary sectors. -/
theorem cylinderSigma_eq_generateFrom_sectors {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) :
    cylinderSigma T hT x₀ =
      MeasurableSpace.generateFrom {S | ∃ x : V, S = boundarySector T hT x₀ x} := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun n ↦ MeasurableSpace.generateFrom_mono fun S ⟨x, _, hS⟩ ↦ ⟨x, hS⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨x, rfl⟩
    exact measurableSet_boundarySector T hT x₀ x

end BoundarySectors

/-! ### Kolmogorov / Ionescu-Tulcea Boundary Probability Measure and Null Completion -/

section BoundaryMeasure

@[ext]
private structure LevelVert {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (n : ℕ) where
  val : V
  prop : val ∈ hT.levelFinset x₀ n

private noncomputable instance {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (n : ℕ) : Fintype (LevelVert T hT x₀ n) :=
  Fintype.ofEquiv ↥(hT.levelFinset x₀ n)
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.val, x.prop⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private noncomputable instance {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (n : ℕ) : DecidableEq (LevelVert T hT x₀ n) := Classical.decEq _

private instance {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (n : ℕ) : MeasurableSpace (LevelVert T hT x₀ n) := ⊤

private instance {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (n : ℕ) : MeasurableSingletonClass (LevelVert T hT x₀ n) := ⟨fun _ ↦ trivial⟩

private instance {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (n : ℕ) : MeasurableSingletonClass (Π i : Finset.Iic n, LevelVert T hT x₀ i) := by
  refine ⟨fun u ↦ ?_⟩
  have hsingleton : ({u} : Set (Π i : Finset.Iic n, LevelVert T hT x₀ i)) =
      ⋂ i : Finset.Iic n, (fun v : Π i : Finset.Iic n, LevelVert T hT x₀ i ↦ v i) ⁻¹' {u i} := by
    ext v; simp [funext_iff]
  rw [hsingleton]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton (u i))

private noncomputable def stepWeight {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ) (n : ℕ)
    (x : LevelVert T hT x₀ n) (y : LevelVert T hT x₀ (n + 1)) : ℝ≥0∞ :=
  @ite _ (y.val ∈ hT.childrenFinset x₀ x.val) (Classical.propDecidable _)
    (ENNReal.ofReal (q x.val y.val)) 0

private lemma stepWeight_of_mem {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ : V} {q : V → V → ℝ} {n : ℕ}
    {x : LevelVert T hT x₀ n} {y : LevelVert T hT x₀ (n + 1)}
    (hy : y.val ∈ hT.childrenFinset x₀ x.val) :
    stepWeight T hT x₀ q n x y = ENNReal.ofReal (q x.val y.val) :=
  @ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hy)

private lemma stepWeight_of_notMem {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ : V} {q : V → V → ℝ} {n : ℕ}
    {x : LevelVert T hT x₀ n} {y : LevelVert T hT x₀ (n + 1)}
    (hy : y.val ∉ hT.childrenFinset x₀ x.val) :
    stepWeight T hT x₀ q n x y = 0 :=
  @ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hy)

private noncomputable def initialMeasure {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) : Measure (LevelVert T hT x₀ 0) :=
  (PMF.pure ⟨x₀, hT.mem_levelFinset_iff.mpr (by simp)⟩).toMeasure

private instance instIsProbabilityMeasure_initialMeasure {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V) :
    IsProbabilityMeasure (initialMeasure T hT x₀) := by
  change IsProbabilityMeasure (PMF.pure _).toMeasure; infer_instance

private theorem childrenFinset_nonempty_of_sum {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) (x : V) :
    (hT.childrenFinset x₀ x).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 := hq_sum x; rw [hemp, Finset.sum_empty] at h0; norm_num at h0

private noncomputable def trajToBoundary {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (ω : Π n, LevelVert T hT x₀ n) : hT.Boundary x₀ := by
  classical
  exact if h : hT.IsDownray x₀ (fun n ↦ (ω n).val) then ⟨fun n ↦ (ω n).val, h⟩
    else (boundarySector_nonempty_of_children_nonempty
      (childrenFinset_nonempty_of_sum T hT x₀ q hq_sum) x₀).some

private def isDownrayTrajSet {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) : Set (Π n, LevelVert T hT x₀ n) :=
  {ω | ∀ n : ℕ, hT.IsChild x₀ (ω n).val (ω (n + 1)).val}

private theorem mem_isDownrayTrajSet_iff {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (ω : Π n, LevelVert T hT x₀ n) :
    ω ∈ isDownrayTrajSet T hT x₀ ↔ hT.IsDownray x₀ (fun n ↦ (ω n).val) :=
  ⟨fun h ↦ ⟨(hT.connected.dist_eq_zero_iff.mp (hT.mem_levelFinset_iff.mp (ω 0).prop)).symm, h⟩,
   fun h ↦ h.2⟩

private theorem measurableSet_isDownrayTrajSet {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) : MeasurableSet (isDownrayTrajSet T hT x₀) := by
  have heq : isDownrayTrajSet T hT x₀ =
      ⋂ n : ℕ, (fun ω : Π k, LevelVert T hT x₀ k ↦ (ω n, ω (n + 1))) ⁻¹'
        {p : LevelVert T hT x₀ n × LevelVert T hT x₀ (n + 1) | hT.IsChild x₀ p.1.val p.2.val} := by
    ext ω; simp [isDownrayTrajSet]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
    (Set.Finite.measurableSet (Set.toFinite _))

private theorem measurable_trajToBoundary {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) :
    @Measurable (Π n, LevelVert T hT x₀ n) (hT.Boundary x₀) _ (cylinderSigma T hT x₀)
      (trajToBoundary T hT x₀ q hq_sum) := by
  classical
  rw [cylinderSigma_eq_generateFrom_sectors]
  refine measurable_generateFrom ?_
  rintro S ⟨x, rfl⟩
  let n := T.dist x₀ x
  set dflt : hT.Boundary x₀ :=
    (boundarySector_nonempty_of_children_nonempty
      (childrenFinset_nonempty_of_sum T hT x₀ q hq_sum) x₀).some
  have hcoord : MeasurableSet
      ((fun ω : Π k, LevelVert T hT x₀ k ↦ ω n) ⁻¹' {v : LevelVert T hT x₀ n | v.val = x}) :=
    (measurable_pi_apply n) (Set.Finite.measurableSet (Set.toFinite _))
  have hmem : ∀ ω, trajToBoundary T hT x₀ q hq_sum ω ∈ boundarySector T hT x₀ x ↔
      (hT.IsDownray x₀ (fun k ↦ (ω k).val) ∧ (ω n).val = x) ∨
        (¬ hT.IsDownray x₀ (fun k ↦ (ω k).val) ∧ dflt ∈ boundarySector T hT x₀ x) := by
    intro ω
    by_cases h : hT.IsDownray x₀ (fun k ↦ (ω k).val)
    · have hval : trajToBoundary T hT x₀ q hq_sum ω = ⟨fun k ↦ (ω k).val, h⟩ := by
        simp [trajToBoundary, h]
      rw [hval, mem_boundarySector_iff]; simp [h, n]
    · have hval : trajToBoundary T hT x₀ q hq_sum ω = dflt := by simp [trajToBoundary, h, dflt]
      rw [hval]; simp [h]
  by_cases hd : dflt ∈ boundarySector T hT x₀ x
  · have hpre : trajToBoundary T hT x₀ q hq_sum ⁻¹' boundarySector T hT x₀ x =
        (isDownrayTrajSet T hT x₀ ∩
          (fun ω : Π k, LevelVert T hT x₀ k ↦ ω n) ⁻¹' {v : LevelVert T hT x₀ n | v.val = x}) ∪
          (isDownrayTrajSet T hT x₀)ᶜ := by
      ext ω; simp [hmem ω, mem_isDownrayTrajSet_iff, hd]
    rw [hpre]
    exact ((measurableSet_isDownrayTrajSet T hT x₀).inter hcoord).union
      (measurableSet_isDownrayTrajSet T hT x₀).compl
  · have hpre : trajToBoundary T hT x₀ q hq_sum ⁻¹' boundarySector T hT x₀ x =
        isDownrayTrajSet T hT x₀ ∩
          (fun ω : Π k, LevelVert T hT x₀ k ↦ ω n) ⁻¹' {v : LevelVert T hT x₀ n | v.val = x} := by
      ext ω; simp [hmem ω, mem_isDownrayTrajSet_iff, hd]
    rw [hpre]
    exact (measurableSet_isDownrayTrajSet T hT x₀).inter hcoord

private def walkPrefixAux {W : Type*} {G : SimpleGraph W} {u v : W} :
    ∀ (p : G.Walk u v) (k : ℕ), G.Walk u (p.getVert k)
  | .nil, _ => .nil
  | .cons _ _, 0 => .nil
  | .cons h q, k + 1 => .cons h (walkPrefixAux q k)

private lemma dist_start_getVert_le_aux {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) (k : ℕ) : G.dist u (p.getVert k) ≤ k := by
  refine (G.dist_le (walkPrefixAux p k)).trans ?_
  induction p generalizing k with
  | nil => simp [walkPrefixAux]
  | cons _ _ ih => cases k with
    | zero => exact Nat.zero_le 0
    | succ k => exact Nat.add_le_add_right (ih k) 1

private theorem dist_uniquePath_getVert_eq {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (x₀ x : V) {k : ℕ} (hk : k ≤ T.dist x₀ x) :
    T.dist x₀ ((hT.uniquePath x₀ x).getVert k) = k := by
  let p := hT.uniquePath x₀ x
  have hlen : p.length = T.dist x₀ x := hT.uniquePath_length_eq_dist x₀ x
  have hle1 := dist_start_getVert_le_aux p k
  have hle2 : T.dist (p.getVert k) x ≤ p.length - k := by
    have hrev := dist_start_getVert_le_aux p.reverse (p.length - k)
    rwa [SimpleGraph.Walk.getVert_reverse, Nat.sub_sub_self (hlen ▸ hk),
      SimpleGraph.dist_comm] at hrev
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support k)
  change T.dist x₀ (p.getVert k) = k
  omega

private theorem getVert_uniquePath_isChild {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ x : V) (j : Fin (T.dist x₀ x)) :
    (hT.uniquePath x₀ x).getVert (j.1 + 1) ∈
      hT.childrenFinset x₀ ((hT.uniquePath x₀ x).getVert j.1) := by
  have hlen : (hT.uniquePath x₀ x).length = T.dist x₀ x := hT.uniquePath_length_eq_dist x₀ x
  have hlt : j.1 < (hT.uniquePath x₀ x).length := by omega
  have hadj := (hT.uniquePath x₀ x).adj_getVert_succ hlt
  have hd1 := dist_uniquePath_getVert_eq T hT x₀ x j.2.le
  have hd2 := dist_uniquePath_getVert_eq T hT x₀ x j.2
  exact hT.mem_childrenFinset_iff.mpr (hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by rw [hd1, hd2]⟩)

private theorem getVert_uniquePath_concat_of_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {x₀ y x : V} (hyx : hT.IsChild x₀ y x) {k : ℕ} (hk : k ≤ T.dist x₀ y) :
    (hT.uniquePath x₀ x).getVert k = (hT.uniquePath x₀ y).getVert k := by
  have hconcat : hT.uniquePath x₀ x = (hT.uniquePath x₀ y).concat hyx.adj :=
    hT.isAcyclic.path_concat (hT.uniquePath_isPath x₀ y) (hT.uniquePath_isPath x₀ x)
      hyx.adj hyx.isAncestor
  have hlen : (hT.uniquePath x₀ y).length = T.dist x₀ y := hT.uniquePath_length_eq_dist x₀ y
  rw [hconcat, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
  split_ifs with hlt
  · rfl
  · have heq : k = (hT.uniquePath x₀ y).length := by omega
    subst heq; simp

section WeightedMeasure

variable {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
  (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
  (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
include q hq_pos hq_sum

private theorem sum_stepWeight (n : ℕ) (x : LevelVert T hT x₀ n) :
    ∑ y : LevelVert T hT x₀ (n + 1), stepWeight T hT x₀ q n x y = 1 := by
  have hsub : hT.childrenFinset x₀ x.val ⊆ hT.levelFinset x₀ (n + 1) :=
    fun y hy ↦ mem_levelFinset_of_isChild x.prop (hT.mem_childrenFinset_iff.mp hy)
  let g : V → ℝ≥0∞ := fun y ↦ @ite _ (y ∈ hT.childrenFinset x₀ x.val) (Classical.propDecidable _)
    (ENNReal.ofReal (q x.val y)) 0
  have hbij : ∑ y : LevelVert T hT x₀ (n + 1), g y.val =
      ∑ y ∈ hT.levelFinset x₀ (n + 1), g y := by
    rw [← Finset.sum_coe_sort (hT.levelFinset x₀ (n + 1)) g]
    refine Finset.sum_bij (fun y _ ↦ ⟨y.val, y.prop⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ LevelVert.ext (congrArg Subtype.val h))
      (fun y _ ↦ ⟨⟨y.1, y.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  calc
    ∑ y : LevelVert T hT x₀ (n + 1), stepWeight T hT x₀ q n x y
      = ∑ y : LevelVert T hT x₀ (n + 1), g y.val := rfl
    _ = ∑ y ∈ hT.levelFinset x₀ (n + 1), g y := hbij
    _ = ∑ y ∈ hT.childrenFinset x₀ x.val, g y := (Finset.sum_subset hsub fun y _ hy ↦
          @ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hy)).symm
    _ = ∑ y ∈ hT.childrenFinset x₀ x.val, ENNReal.ofReal (q x.val y) := Finset.sum_congr rfl
          fun y hy ↦ @ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hy)
    _ = ENNReal.ofReal (∑ y ∈ hT.childrenFinset x₀ x.val, q x.val y) :=
          (ENNReal.ofReal_sum_of_nonneg fun y hy ↦ (hq_pos x.val y hy).le).symm
    _ = 1 := by rw [hq_sum x.val, ENNReal.ofReal_one]

private noncomputable def stepPMF (n : ℕ) (x : LevelVert T hT x₀ n) :
    PMF (LevelVert T hT x₀ (n + 1)) :=
  PMF.ofFintype (stepWeight T hT x₀ q n x) (sum_stepWeight T hT x₀ q hq_pos hq_sum n x)

private noncomputable def stepKernel (n : ℕ) :
    Kernel (Π i : Finset.Iic n, LevelVert T hT x₀ i) (LevelVert T hT x₀ (n + 1)) :=
  Kernel.ofFunOfCountable fun u ↦
    (stepPMF T hT x₀ q hq_pos hq_sum n (u ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toMeasure

private instance instIsMarkovKernel_stepKernel (n : ℕ) :
    IsMarkovKernel (stepKernel T hT x₀ q hq_pos hq_sum n) :=
  ⟨fun _ ↦ by
    change IsProbabilityMeasure ((stepPMF T hT x₀ q hq_pos hq_sum n _).toMeasure)
    infer_instance⟩

private theorem trajMeasure_isDownrayTrajSet :
    Kernel.trajMeasure (initialMeasure T hT x₀) (stepKernel T hT x₀ q hq_pos hq_sum)
      (isDownrayTrajSet T hT x₀) = 1 := by
  let μ₀ := initialMeasure T hT x₀
  let κ := stepKernel T hT x₀ q hq_pos hq_sum
  let P := Kernel.trajMeasure μ₀ κ
  have hstep : ∀ n : ℕ,
      P {ω : Π k, LevelVert T hT x₀ k | hT.IsChild x₀ (ω n).val (ω (n + 1)).val} = 1 := by
    intro n
    let S : Set ((Π i : Finset.Iic n, LevelVert T hT x₀ i) × LevelVert T hT x₀ (n + 1)) :=
      {p | hT.IsChild x₀ (p.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩).val p.2.val}
    have hS : MeasurableSet S := Set.Finite.measurableSet (Set.toFinite _)
    have hpre : {ω : Π k, LevelVert T hT x₀ k | hT.IsChild x₀ (ω n).val (ω (n + 1)).val} =
        (fun ω ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' S := rfl
    rw [hpre,
      ← Measure.map_apply ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))) hS,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply hS]
    have hint : ∀ u : Π i : Finset.Iic n, LevelVert T hT x₀ i,
        κ n u (Prod.mk u ⁻¹' S) = 1 := by
      intro u
      let x := u ⟨n, Finset.mem_Iic.2 le_rfl⟩
      have hmeas_fiber : MeasurableSet (Prod.mk u ⁻¹' S) := measurable_prodMk_left hS
      change (stepPMF T hT x₀ q hq_pos hq_sum n x).toMeasure (Prod.mk u ⁻¹' S) = 1
      rw [PMF.toMeasure_apply _ hmeas_fiber, tsum_eq_sum (s := Finset.univ)
        (fun y hy ↦ (hy (Finset.mem_univ y)).elim), ← sum_stepWeight T hT x₀ q hq_pos hq_sum n x]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ Prod.mk u ⁻¹' S
      · rw [Set.indicator_of_mem hy, stepPMF, PMF.ofFintype_apply]
      · have hnchild : y.val ∉ hT.childrenFinset x₀ x.val :=
          fun h ↦ hy (hT.mem_childrenFinset_iff.mp h)
        rw [Set.indicator_of_notMem hy, stepWeight_of_notMem hnchild]
    simp_rw [hint, lintegral_one, measure_univ]
  have heq : isDownrayTrajSet T hT x₀ =
      ⋂ n : ℕ, {ω : Π k, LevelVert T hT x₀ k | hT.IsChild x₀ (ω n).val (ω (n + 1)).val} := by
    ext ω; simp [isDownrayTrajSet]
  have hcompl : P (isDownrayTrajSet T hT x₀)ᶜ = 0 := by
    rw [heq, Set.compl_iInter]
    refine le_antisymm ((measure_iUnion_le _).trans ?_) bot_le
    have h0 : ∀ n : ℕ,
        P {ω : Π k, LevelVert T hT x₀ k | hT.IsChild x₀ (ω n).val (ω (n + 1)).val}ᶜ = 0 := by
      intro n
      have hm : MeasurableSet
          {ω : Π k, LevelVert T hT x₀ k | hT.IsChild x₀ (ω n).val (ω (n + 1)).val} := by
        change MeasurableSet ((fun ω : Π k, LevelVert T hT x₀ k ↦ (ω n, ω (n + 1))) ⁻¹'
          {p : LevelVert T hT x₀ n × LevelVert T hT x₀ (n + 1) | hT.IsChild x₀ p.1.val p.2.val})
        exact ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
          (Set.Finite.measurableSet (Set.toFinite _))
      rw [measure_compl hm (measure_ne_top P _), hstep n, measure_univ, tsub_self]
    simp [h0]
  have h1 := measure_compl (measurableSet_isDownrayTrajSet T hT x₀) (measure_ne_top P _)
  rw [hcompl, measure_univ] at h1
  have hle1 : P (isDownrayTrajSet T hT x₀) ≤ 1 := by
    rw [heq]; exact (measure_mono (Set.iInter_subset _ 0)).trans (hstep 0).le
  exact le_antisymm hle1 (tsub_eq_zero_iff_le.mp h1.symm)

private theorem isDownrayTrajSet_ae :
    isDownrayTrajSet T hT x₀ ∈
      ae (Kernel.trajMeasure (initialMeasure T hT x₀) (stepKernel T hT x₀ q hq_pos hq_sum)) := by
  let P := Kernel.trajMeasure (initialMeasure T hT x₀) (stepKernel T hT x₀ q hq_pos hq_sum)
  refine mem_ae_iff.mpr ?_
  rw [measure_compl (measurableSet_isDownrayTrajSet T hT x₀) (measure_ne_top P _),
    trajMeasure_isDownrayTrajSet T hT x₀ q hq_pos hq_sum, measure_univ, tsub_self]

/-- The Kolmogorov / Ionescu–Tulcea probability measure on `hT.Boundary x₀` induced by transition
weights `q`. -/
@[no_expose]
noncomputable def boundaryPreProb : Measure (hT.Boundary x₀) :=
  (Kernel.trajMeasure (initialMeasure T hT x₀) (stepKernel T hT x₀ q hq_pos hq_sum)).map
    (trajToBoundary T hT x₀ q hq_sum)

instance instIsProbabilityMeasure_boundaryPreProb :
    IsProbabilityMeasure (boundaryPreProb T hT x₀ q hq_pos hq_sum) where
  measure_univ := by
    rw [boundaryPreProb,
      Measure.map_apply (measurable_trajToBoundary T hT x₀ q hq_sum) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

private theorem boundaryPreProb_boundarySector_eq_trajMeasure (n : ℕ) (x : V)
    (hx : x ∈ hT.levelFinset x₀ n) :
    boundaryPreProb T hT x₀ q hq_pos hq_sum (boundarySector T hT x₀ x) =
      Kernel.trajMeasure (initialMeasure T hT x₀) (stepKernel T hT x₀ q hq_pos hq_sum)
        {ω : Π k, LevelVert T hT x₀ k | (ω n).val = x} := by
  classical
  obtain rfl : n = T.dist x₀ x := (hT.mem_levelFinset_iff.mp hx).symm
  rw [boundaryPreProb,
    Measure.map_apply (measurable_trajToBoundary T hT x₀ q hq_sum)
      (measurableSet_boundarySector T hT x₀ x)]
  refine measure_congr ?_
  filter_upwards [isDownrayTrajSet_ae T hT x₀ q hq_pos hq_sum] with ω hω
  have hdown : hT.IsDownray x₀ (fun k ↦ (ω k).val) := (mem_isDownrayTrajSet_iff T hT x₀ ω).mp hω
  simp only [Set.mem_preimage, mem_boundarySector_iff, trajToBoundary, hdown, ↓reduceDIte]

/-- One-step Markov product rule for `boundaryPreProb` on child sectors. -/
theorem boundaryPreProb_boundarySector_succ {x y : V} (hy : y ∈ hT.childrenFinset x₀ x) :
    boundaryPreProb T hT x₀ q hq_pos hq_sum (boundarySector T hT x₀ y) =
      boundaryPreProb T hT x₀ q hq_pos hq_sum (boundarySector T hT x₀ x) *
        ENNReal.ofReal (q x y) := by
  classical
  let n := T.dist x₀ x
  have hx_mem : x ∈ hT.levelFinset x₀ n := hT.mem_levelFinset_iff.mpr rfl
  have hchild : hT.IsChild x₀ x y := hT.mem_childrenFinset_iff.mp hy
  have hy_mem : y ∈ hT.levelFinset x₀ (n + 1) := mem_levelFinset_of_isChild hx_mem hchild
  let P := Kernel.trajMeasure (initialMeasure T hT x₀) (stepKernel T hT x₀ q hq_pos hq_sum)
  let κ := stepKernel T hT x₀ q hq_pos hq_sum
  rw [boundaryPreProb_boundarySector_eq_trajMeasure T hT x₀ q hq_pos hq_sum (n + 1) y hy_mem,
    boundaryPreProb_boundarySector_eq_trajMeasure T hT x₀ q hq_pos hq_sum n x hx_mem]
  let A : Set ((Π i : Finset.Iic n, LevelVert T hT x₀ i) × LevelVert T hT x₀ (n + 1)) :=
    {p | (p.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩).val = x ∧ p.2.val = y}
  have hA : MeasurableSet A := Set.Finite.measurableSet (Set.toFinite _)
  have hset_ae : {ω : Π k, LevelVert T hT x₀ k | (ω (n + 1)).val = y} =ᵐ[P]
      (fun ω ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' A := by
    filter_upwards [isDownrayTrajSet_ae T hT x₀ q hq_pos hq_sum] with ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, frestrictLe_apply, A]
    exact ⟨fun hyω ↦ ⟨(hω n).unique_parent (hyω ▸ hchild), hyω⟩, fun h ↦ h.2⟩
  rw [measure_congr hset_ae,
    ← Measure.map_apply ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))) hA,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.compProd_apply hA]
  let B : Set (Π i : Finset.Iic n, LevelVert T hT x₀ i) :=
    {u | (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).val = x}
  have hB : MeasurableSet B := Set.Finite.measurableSet (Set.toFinite _)
  have hint : ∀ u : Π i : Finset.Iic n, LevelVert T hT x₀ i,
      κ n u (Prod.mk u ⁻¹' A) = B.indicator (fun _ ↦ ENNReal.ofReal (q x y)) u := by
    intro u
    let z := u ⟨n, Finset.mem_Iic.2 le_rfl⟩
    by_cases hz : z.val = x
    · have huB : u ∈ B := hz
      have hfib : Prod.mk u ⁻¹' A = {(⟨y, hy_mem⟩ : LevelVert T hT x₀ (n + 1))} := by
        ext ⟨v, hv⟩; simp [A, z, hz]
      rw [Set.indicator_of_mem huB, hfib]
      change (stepPMF T hT x₀ q hq_pos hq_sum n z).toMeasure {⟨y, hy_mem⟩} =
        ENNReal.ofReal (q x y)
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        stepPMF, PMF.ofFintype_apply, stepWeight_of_mem (by simpa [z, hz] using hy), hz]
    · have huB : u ∉ B := hz
      have hfib : Prod.mk u ⁻¹' A = ∅ := by ext ⟨v, hv⟩; simp [A, z, hz]
      rw [Set.indicator_of_notMem huB, hfib, measure_empty]
  rw [lintegral_congr hint, lintegral_indicator_const hB, mul_comm]
  congr 1
  rw [Measure.map_apply (measurable_frestrictLe n) hB]
  rfl

/-- Product formula for the pre-measure `boundaryPreProb` of any boundary sector `B_x`. -/
theorem boundaryPreProb_boundarySector (x : V) :
    boundaryPreProb T hT x₀ q hq_pos hq_sum (boundarySector T hT x₀ x) =
      ENNReal.ofReal (∏ j : Fin (T.dist x₀ x),
        q ((hT.uniquePath x₀ x).getVert j.1) ((hT.uniquePath x₀ x).getVert (j.1 + 1))) := by
  suffices h : ∀ n : ℕ, ∀ x : V, T.dist x₀ x = n →
      boundaryPreProb T hT x₀ q hq_pos hq_sum (boundarySector T hT x₀ x) =
        ENNReal.ofReal (∏ j : Fin n,
          q ((hT.uniquePath x₀ x).getVert j.1) ((hT.uniquePath x₀ x).getVert (j.1 + 1))) from
    h (T.dist x₀ x) x rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain rfl : x = x₀ := (hT.connected.dist_eq_zero_iff.mp hx).symm
    rw [boundarySector_root, measure_univ, Fin.prod_univ_zero, ENNReal.ofReal_one]
  | succ n ih =>
    intro x hx
    obtain ⟨hy_mem, hyx⟩ :=
      isChild_treeParent_of_mem_levelFinset_succ (hT.mem_levelFinset_iff.mpr hx)
    set y := hT.treeParent x₀ x
    have hy_dist : T.dist x₀ y = n := hT.mem_levelFinset_iff.mp hy_mem
    have hy_child : x ∈ hT.childrenFinset x₀ y := hT.mem_childrenFinset_iff.mpr hyx
    rw [boundaryPreProb_boundarySector_succ T hT x₀ q hq_pos hq_sum hy_child, ih y hy_dist]
    have hprod_pos : 0 ≤ ∏ j : Fin n,
        q ((hT.uniquePath x₀ y).getVert j.1) ((hT.uniquePath x₀ y).getVert (j.1 + 1)) :=
      Finset.prod_nonneg fun j _ ↦
        (hq_pos _ _ (getVert_uniquePath_isChild T hT x₀ y ⟨j.1, hy_dist ▸ j.2⟩)).le
    rw [← ENNReal.ofReal_mul hprod_pos, Fin.prod_univ_castSucc]
    congr 1
    have hlast : (hT.uniquePath x₀ x).getVert (n + 1) = x := by
      have hlen : (hT.uniquePath x₀ x).length = n + 1 :=
        (hT.uniquePath_length_eq_dist x₀ x).trans hx
      rw [← hlen, SimpleGraph.Walk.getVert_length]
    have hprev : (hT.uniquePath x₀ x).getVert n = y := by
      rw [getVert_uniquePath_concat_of_le T hT hyx (hy_dist ▸ le_rfl)]
      have hlen : (hT.uniquePath x₀ y).length = n :=
        (hT.uniquePath_length_eq_dist x₀ y).trans hy_dist
      rw [← hlen, SimpleGraph.Walk.getVert_length]
    have hcast : ∀ i : Fin n,
        q ((hT.uniquePath x₀ y).getVert i.1) ((hT.uniquePath x₀ y).getVert (i.1 + 1)) =
          q ((hT.uniquePath x₀ x).getVert i.castSucc.1)
            ((hT.uniquePath x₀ x).getVert (i.castSucc.1 + 1)) := by
      intro i
      rw [Fin.val_castSucc,
        getVert_uniquePath_concat_of_le T hT hyx (hy_dist ▸ i.2.le),
        getVert_uniquePath_concat_of_le T hT hyx (hy_dist ▸ i.2)]
    rw [Finset.prod_congr rfl fun i _ ↦ hcast i, Fin.val_last, hprev, hlast]

/-- Every boundary sector has strictly positive measure under `boundaryPreProb`. -/
theorem boundaryPreProb_boundarySector_pos (x : V) :
    0 < boundaryPreProb T hT x₀ q hq_pos hq_sum (boundarySector T hT x₀ x) := by
  rw [boundaryPreProb_boundarySector T hT x₀ q hq_pos hq_sum, ENNReal.ofReal_pos]
  exact Finset.prod_pos fun j _ ↦ hq_pos _ _ (getVert_uniquePath_isChild T hT x₀ x j)

end WeightedMeasure

section CompletedSpace

variable {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
  (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
  (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
include q hq_pos hq_sum

/-- The null completion of `(hT.Boundary x₀, cylinderSigma T hT x₀)` with respect to
`boundaryPreProb`. -/
abbrev CompletedBoundary :=
  NullMeasurableSpace (hT.Boundary x₀) (boundaryPreProb T hT x₀ q hq_pos hq_sum)

/-- The completed probability measure $\mathbb{P}$ on `CompletedBoundary`. -/
noncomputable def boundaryProb : Measure (CompletedBoundary T hT x₀ q hq_pos hq_sum) :=
  (boundaryPreProb T hT x₀ q hq_pos hq_sum).completion

instance instIsProbabilityMeasure_boundaryProb :
    IsProbabilityMeasure (boundaryProb T hT x₀ q hq_pos hq_sum) where
  measure_univ := by
    rw [boundaryProb, Measure.coe_completion]
    exact measure_univ (μ := boundaryPreProb T hT x₀ q hq_pos hq_sum)

instance instIsComplete_boundaryProb :
    (boundaryProb T hT x₀ q hq_pos hq_sum).IsComplete :=
  Measure.completion.isComplete _

/-- A boundary sector viewed as a subset of the completed boundary space `CompletedBoundary`. -/
def completedSector (x : V) : Set (CompletedBoundary T hT x₀ q hq_pos hq_sum) :=
  boundarySector T hT x₀ x

theorem completedSector_def (x : V) :
    completedSector T hT x₀ q hq_pos hq_sum x = boundarySector T hT x₀ x := rfl

/-- Every completed boundary sector is measurable in `CompletedBoundary`. -/
theorem measurableSet_completedSector (x : V) :
    MeasurableSet (completedSector T hT x₀ q hq_pos hq_sum x) :=
  (measurableSet_boundarySector T hT x₀ x).nullMeasurableSet

/-- Product formula for the completed probability `boundaryProb` of any sector `B_x`. -/
theorem boundaryProb_completedSector (x : V) :
    boundaryProb T hT x₀ q hq_pos hq_sum (completedSector T hT x₀ q hq_pos hq_sum x) =
      ENNReal.ofReal (∏ j : Fin (T.dist x₀ x),
        q ((hT.uniquePath x₀ x).getVert j.1) ((hT.uniquePath x₀ x).getVert (j.1 + 1))) := by
  rw [boundaryProb, Measure.coe_completion]
  exact boundaryPreProb_boundarySector T hT x₀ q hq_pos hq_sum x

/-- Every completed boundary sector has strictly positive probability under `boundaryProb`. -/
theorem boundaryProb_completedSector_pos (x : V) :
    0 < boundaryProb T hT x₀ q hq_pos hq_sum (completedSector T hT x₀ q hq_pos hq_sum x) := by
  rw [boundaryProb, Measure.coe_completion]
  exact boundaryPreProb_boundarySector_pos T hT x₀ q hq_pos hq_sum x

/-- The completed boundary sectors at level `n` cover `CompletedBoundary`. -/
theorem biUnion_completedSector_levelFinset (n : ℕ) :
    (⋃ x ∈ hT.levelFinset x₀ n, completedSector T hT x₀ q hq_pos hq_sum x) = Set.univ :=
  biUnion_boundarySector_levelFinset T hT x₀ n

/-- The completed boundary sectors at level `n` are pairwise disjoint. -/
theorem pairwise_disjoint_completedSector_levelFinset (n : ℕ) :
    (hT.levelFinset x₀ n : Set V).PairwiseDisjoint (completedSector T hT x₀ q hq_pos hq_sum) :=
  pairwise_disjoint_boundarySector_levelFinset T hT x₀ n

/-- A function on `CompletedBoundary` is level-`n` constant if it is constant on each level-`n`
boundary sector `B_x` (`x ∈ T_n`). -/
def IsLevelConstant (n : ℕ) {E : Type*}
    (h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E) : Prop :=
  ∀ x ∈ hT.levelFinset x₀ n, ∃ c : E, ∀ e ∈ completedSector T hT x₀ q hq_pos hq_sum x, h e = c

theorem isLevelConstant_def (n : ℕ) {E : Type*}
    (h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E) :
    IsLevelConstant T hT x₀ q hq_pos hq_sum n h ↔
      ∀ x ∈ hT.levelFinset x₀ n,
        ∃ c : E, ∀ e ∈ completedSector T hT x₀ q hq_pos hq_sum x, h e = c := Iff.rfl

end CompletedSpace

@[simp]
theorem mem_completedSector_iff {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ : V} {q : V → V → ℝ}
    {hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y}
    {hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1} {x : V}
    (e : CompletedBoundary T hT x₀ q hq_pos hq_sum) :
    e ∈ completedSector T hT x₀ q hq_pos hq_sum x ↔
      (e : hT.Boundary x₀).1 (T.dist x₀ x) = x := Iff.rfl

/-- If `h` is constant on level-`m` sectors and `m ≤ n`, then `h` is constant on level-`n`
sectors. -/
theorem IsLevelConstant.mono {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} [T.LocallyFinite]
    {x₀ : V} {q : V → V → ℝ} {hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y}
    {hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1}
    {m n : ℕ} (hmn : m ≤ n) {E : Type*} {h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hm : IsLevelConstant T hT x₀ q hq_pos hq_sum m h) :
    IsLevelConstant T hT x₀ q hq_pos hq_sum n h := by
  intro y hy
  obtain ⟨e₀, he₀⟩ := boundarySector_nonempty_of_children_nonempty
    (childrenFinset_nonempty_of_sum T hT x₀ q hq_sum) y
  obtain ⟨c, hc⟩ := hm (e₀.1 m) (hT.mem_levelFinset_iff.mpr (by simpa using e₀.2.dist_root m))
  have hanc : hT.IsAncestor x₀ (e₀.1 m) y := by
    have he₀n : e₀.1 n = y := (hT.mem_levelFinset_iff.mp hy) ▸ (mem_boundarySector_iff e₀).mp he₀
    rw [← he₀n]; exact e₀.2.isAncestor_of_le hmn
  exact ⟨c, fun e he ↦ hc e (boundarySector_subset_of_isAncestor hanc he)⟩

/-- Any level-constant function into a topological space is strongly measurable on
`CompletedBoundary`. -/
theorem IsLevelConstant.stronglyMeasurable {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ : V} {q : V → V → ℝ}
    {hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y}
    {hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1} {n : ℕ} {E : Type*}
    [TopologicalSpace E] {h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hlc : IsLevelConstant T hT x₀ q hq_pos hq_sum n h) : StronglyMeasurable h :=
  stronglyMeasurable_of_const_on_finset_cover (hT.levelFinset x₀ n)
    (completedSector T hT x₀ q hq_pos hq_sum)
    (fun _ _ ↦ measurableSet_completedSector T hT x₀ q hq_pos hq_sum _)
    (biUnion_completedSector_levelFinset T hT x₀ q hq_pos hq_sum n) h hlc

/-- Any level-constant function into a topological space is a.e. strongly measurable with respect
to `boundaryProb`. -/
theorem IsLevelConstant.aestronglyMeasurable {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {x₀ : V} {q : V → V → ℝ}
    {hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y}
    {hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1} {n : ℕ} {E : Type*}
    [TopologicalSpace E] {h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hlc : IsLevelConstant T hT x₀ q hq_pos hq_sum n h) :
    AEStronglyMeasurable h (boundaryProb T hT x₀ q hq_pos hq_sum) :=
  hlc.stronglyMeasurable.aestronglyMeasurable

end BoundaryMeasure

/-! ### Level-Measurable Set and Function Approximation -/

section LevelApproximation

private theorem measure_symmDiff_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (I : Finset ι) (B C : ι → Set α) :
    μ (symmDiff (⋃ i ∈ I, B i) (⋃ i ∈ I, C i)) ≤ ∑ i ∈ I, μ (symmDiff (B i) (C i)) := by
  refine (measure_mono ?_).trans (measure_biUnion_finset_le I _)
  intro x hx; simp only [Set.mem_symmDiff, Set.mem_iUnion] at hx ⊢
  rcases hx with ⟨⟨i, hi, hBi⟩, hnot⟩ | ⟨⟨i, hi, hCi⟩, hnot⟩
  · exact ⟨i, hi, Or.inl ⟨hBi, fun hCi ↦ hnot ⟨i, hi, hCi⟩⟩⟩
  · exact ⟨i, hi, Or.inr ⟨hCi, fun hBi ↦ hnot ⟨i, hi, hBi⟩⟩⟩

private theorem sum_ennreal_lt_ofReal_of_nonempty {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    (hf : ∀ i ∈ I, f i < ENNReal.ofReal (r / (I.card : ℝ))) :
    (∑ i ∈ I, f i) < ENNReal.ofReal r := by
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hne_top : ∀ i ∈ I, f i ≠ ⊤ := fun i hi ↦ ne_top_of_lt (hf i hi)
  have hlt_real : (∑ i ∈ I, f i).toReal < r := by
    rw [ENNReal.toReal_sum hne_top]
    calc
      ∑ i ∈ I, (f i).toReal
        < ∑ _i ∈ I, (r / (I.card : ℝ)) := Finset.sum_lt_sum_of_nonempty hI fun i hi ↦
            (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hf i hi)).trans_eq
              (ENNReal.toReal_ofReal (div_pos hr hI_pos).le)
      _ = r := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hI_pos.ne']
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 hne_top)]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hlt_real

private theorem refine_levelSet_filter {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) {M N : ℕ} (hMN : M ≤ N) (S : Finset V)
    (hS : S ⊆ hT.levelFinset x₀ M) :
    ∃ S' ⊆ hT.levelFinset x₀ N,
      (⋃ x ∈ S, boundarySector T hT x₀ x) = ⋃ y ∈ S', boundarySector T hT x₀ y := by
  classical
  refine ⟨(hT.levelFinset x₀ N).filter (fun y ↦ ∃ x ∈ S, hT.IsAncestor x₀ x y),
    Finset.filter_subset _ _, ?_⟩
  ext e; simp only [Set.mem_iUnion, Finset.mem_filter]
  constructor
  · rintro ⟨x, hxS, hex⟩
    rw [boundarySector_eq_biUnion_levelFinset_of_le T hT x₀ hMN (hS hxS)] at hex
    simp only [Set.mem_iUnion, Finset.mem_filter] at hex
    obtain ⟨y, ⟨hyN, hxy⟩, hey⟩ := hex
    exact ⟨y, ⟨hyN, x, hxS, hxy⟩, hey⟩
  · rintro ⟨y, ⟨_, x, hxS, hxy⟩, hey⟩
    exact ⟨x, hxS, boundarySector_subset_of_isAncestor hxy hey⟩

private def IsFinCyl {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (C : Set (hT.Boundary x₀)) : Prop :=
  ∃ (N : ℕ) (S : Finset V), S ⊆ hT.levelFinset x₀ N ∧ C = ⋃ x ∈ S, boundarySector T hT x₀ x

private theorem isFinCyl_compl {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) {C : Set (hT.Boundary x₀)} (hC : IsFinCyl T hT x₀ C) :
    IsFinCyl T hT x₀ Cᶜ := by
  classical
  obtain ⟨N, S, hS, rfl⟩ := hC
  refine ⟨N, hT.levelFinset x₀ N \ S, Finset.sdiff_subset, ?_⟩
  ext e; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_sdiff, not_exists]
  constructor
  · intro he
    have huniv : e ∈ ⋃ x ∈ hT.levelFinset x₀ N, boundarySector T hT x₀ x :=
      (biUnion_boundarySector_levelFinset T hT x₀ N).symm ▸ Set.mem_univ e
    simp only [Set.mem_iUnion] at huniv
    obtain ⟨x, hx, hex⟩ := huniv
    exact ⟨x, ⟨hx, fun hxS ↦ he x hxS hex⟩, hex⟩
  · rintro ⟨x, ⟨hx, hxS⟩, hex⟩ y hyS hey
    exact Set.disjoint_left.mp (pairwise_disjoint_boundarySector_levelFinset T hT x₀ N hx (hS hyS)
      (fun h ↦ hxS (h ▸ hyS))) hex hey

private theorem isFinCyl_union {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) {C₁ C₂ : Set (hT.Boundary x₀)}
    (hC₁ : IsFinCyl T hT x₀ C₁) (hC₂ : IsFinCyl T hT x₀ C₂) :
    IsFinCyl T hT x₀ (C₁ ∪ C₂) := by
  classical
  obtain ⟨N₁, S₁, hS₁, rfl⟩ := hC₁; obtain ⟨N₂, S₂, hS₂, rfl⟩ := hC₂
  obtain ⟨T₁, hT₁, hEq₁⟩ := refine_levelSet_filter T hT x₀ (le_max_left N₁ N₂) S₁ hS₁
  obtain ⟨T₂, hT₂, hEq₂⟩ := refine_levelSet_filter T hT x₀ (le_max_right N₁ N₂) S₂ hS₂
  refine ⟨max N₁ N₂, T₁ ∪ T₂, Finset.union_subset hT₁ hT₂, ?_⟩
  rw [hEq₁, hEq₂]; ext e; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union]; aesop

private theorem exists_pre_levelSet_measure_symmDiff_lt {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {B : Set (hT.Boundary x₀)} (hB : MeasurableSet B) {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (S : Finset V), S ⊆ hT.levelFinset x₀ N ∧
      boundaryPreProb T hT x₀ q hq_pos hq_sum
        (symmDiff B (⋃ x ∈ S, boundarySector T hT x₀ x)) < ENNReal.ofReal r := by
  classical
  let μ := boundaryPreProb T hT x₀ q hq_pos hq_sum
  have hFinCyl_empty : IsFinCyl T hT x₀ ∅ := ⟨0, ∅, Finset.empty_subset _, by simp⟩
  have hFinCyl_biUnion : ∀ (I : Finset ℕ) (C : ℕ → Set (hT.Boundary x₀)),
      (∀ i ∈ I, IsFinCyl T hT x₀ (C i)) → IsFinCyl T hT x₀ (⋃ i ∈ I, C i) := by
    intro I C hC
    induction I using Finset.induction_on with
    | empty => simpa using hFinCyl_empty
    | @insert a I _ ih =>
      rw [Finset.set_biUnion_insert]
      exact isFinCyl_union T hT x₀ (hC a (Finset.mem_insert_self a I))
        (ih fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))
  let mApprox : MeasurableSpace (hT.Boundary x₀) :=
    { MeasurableSet' := fun A ↦ MeasurableSet A ∧
        ∀ ε : ℝ, 0 < ε → ∃ C, IsFinCyl T hT x₀ C ∧ μ (symmDiff A C) < ENNReal.ofReal ε
      measurableSet_empty := ⟨MeasurableSet.empty, fun ε hε ↦
        ⟨∅, hFinCyl_empty, by simpa using ENNReal.ofReal_pos.mpr hε⟩⟩
      measurableSet_compl := by
        rintro A ⟨hAm, hA⟩
        refine ⟨hAm.compl, fun ε hε ↦ ?_⟩
        obtain ⟨C, hC, hlt⟩ := hA ε hε
        refine ⟨Cᶜ, isFinCyl_compl T hT x₀ hC, ?_⟩
        have hsym : symmDiff Aᶜ Cᶜ = symmDiff A C := by
          ext e; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
        rwa [hsym]
      measurableSet_iUnion := by
        intro f hf
        have hfm : ∀ n, MeasurableSet (f n) := fun n ↦ (hf n).1
        refine ⟨MeasurableSet.iUnion hfm, fun ε hε ↦ ?_⟩
        let D : ℕ → Set (hT.Boundary x₀) := fun n ↦ (⋃ k, f k) \ f n
        have hD_inter : (⋂ n, D n) = ∅ := by
          ext e; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion,
            Set.mem_empty_iff_false, iff_false, D]
          rintro h; obtain ⟨k, hk⟩ := (h 0).1; exact (h k).2 hk
        obtain ⟨M, hM⟩ := exists_measure_iInter_lt (μ := μ)
          (fun n ↦ ((MeasurableSet.iUnion hfm).diff (hfm n)).nullMeasurableSet)
          (ENNReal.ofReal_pos.mpr (half_pos hε)) ⟨0, measure_ne_top μ _⟩ hD_inter
        let I : Finset ℕ := Finset.Iic M
        have hI_nonempty : I.Nonempty := ⟨M, Finset.mem_Iic.mpr le_rfl⟩
        choose C hC_cyl hC_lt using fun n ↦ (hf n).2 ((ε / 2) / (I.card : ℝ))
          (div_pos (half_pos hε) (Nat.cast_pos.mpr hI_nonempty.card_pos))
        refine ⟨⋃ n ∈ I, C n, hFinCyl_biUnion I C fun n _ ↦ hC_cyl n, ?_⟩
        have hsym1 : symmDiff (⋃ k, f k) (⋃ n ∈ I, f n) = ⋂ n ≤ M, D n := by
          ext e; simp only [Set.mem_symmDiff, Set.mem_iUnion, Set.mem_iInter, Finset.mem_Iic,
            Set.mem_sdiff, D, I]
          constructor
          · rintro (⟨hex, hnot⟩ | ⟨⟨n, hn, hfn⟩, hnot⟩)
            · exact fun n hn ↦ ⟨hex, fun hfn ↦ hnot ⟨n, hn, hfn⟩⟩
            · exact False.elim (hnot ⟨n, hfn⟩)
          · intro h; obtain ⟨hex, _⟩ := h 0 (Nat.zero_le M)
            exact Or.inl ⟨hex, fun ⟨n, hn, hfn⟩ ↦ (h n hn).2 hfn⟩
        have hsum_lt : (∑ n ∈ I, μ (symmDiff (f n) (C n))) < ENNReal.ofReal (ε / 2) :=
          sum_ennreal_lt_ofReal_of_nonempty I hI_nonempty _ (half_pos hε) fun n _ ↦ hC_lt n
        calc
          μ (symmDiff (⋃ k, f k) (⋃ n ∈ I, C n))
            ≤ μ (symmDiff (⋃ k, f k) (⋃ n ∈ I, f n) ∪
                symmDiff (⋃ n ∈ I, f n) (⋃ n ∈ I, C n)) := measure_mono (symmDiff_triangle _ _ _)
          _ ≤ μ (⋂ n ≤ M, D n) + ∑ n ∈ I, μ (symmDiff (f n) (C n)) :=
                (measure_union_le _ _).trans
                  (add_le_add (le_of_eq (congrArg μ hsym1))
                    (measure_symmDiff_biUnion_finset_le μ I f C))
          _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hM hsum_lt
          _ = ENNReal.ofReal ε := by
                rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves] }
  have hle : cylinderSigma T hT x₀ ≤ mApprox := by
    rw [cylinderSigma_eq_generateFrom_sectors]
    refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨x, rfl⟩
    refine ⟨measurableSet_boundarySector T hT x₀ x, fun ε hε ↦ ⟨boundarySector T hT x₀ x,
      ⟨T.dist x₀ x, {x}, Finset.singleton_subset_iff.mpr (hT.mem_levelFinset_iff.mpr rfl),
        by simp⟩, by simpa using ENNReal.ofReal_pos.mpr hε⟩⟩
  obtain ⟨C, ⟨N, S, hS, rfl⟩, hlt⟩ := (hle B hB).2 r hr
  exact ⟨N, S, hS, hlt⟩

private theorem indicator_completedSector_const_of_le {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {M N : ℕ} (hMN : M ≤ N) (S : Finset V) (hS : S ⊆ hT.levelFinset x₀ M)
    {x : V} (hx : x ∈ hT.levelFinset x₀ N)
    {e₁ e₂ : CompletedBoundary T hT x₀ q hq_pos hq_sum}
    (he₁ : e₁ ∈ completedSector T hT x₀ q hq_pos hq_sum x)
    (he₂ : e₂ ∈ completedSector T hT x₀ q hq_pos hq_sum x) :
    (e₁ ∈ ⋃ y ∈ S, completedSector T hT x₀ q hq_pos hq_sum y) ↔
      (e₂ ∈ ⋃ y ∈ S, completedSector T hT x₀ q hq_pos hq_sum y) := by
  have heq : ∀ {a b : CompletedBoundary T hT x₀ q hq_pos hq_sum},
      a ∈ completedSector T hT x₀ q hq_pos hq_sum x →
      b ∈ completedSector T hT x₀ q hq_pos hq_sum x →
      (a ∈ ⋃ y ∈ S, completedSector T hT x₀ q hq_pos hq_sum y) →
      (b ∈ ⋃ y ∈ S, completedSector T hT x₀ q hq_pos hq_sum y) := by
    intro a b ha hb haU; simp only [Set.mem_iUnion] at haU ⊢
    obtain ⟨y, hyS, hay⟩ := haU
    have hyM : T.dist x₀ y = M := hT.mem_levelFinset_iff.mp (hS hyS)
    have hxN : T.dist x₀ x = N := hT.mem_levelFinset_iff.mp hx
    have hanc : hT.IsAncestor x₀ y x := by
      have ha_eq : (a : hT.Boundary x₀).1 M = y := hyM ▸ (mem_completedSector_iff a).mp hay
      have ha_eqN : (a : hT.Boundary x₀).1 N = x := hxN ▸ (mem_completedSector_iff a).mp ha
      rw [← ha_eq, ← ha_eqN]; exact (a : hT.Boundary x₀).2.isAncestor_of_le hMN
    exact ⟨y, hyS, boundarySector_subset_of_isAncestor hanc hb⟩
  exact ⟨heq he₁ he₂, heq he₂ he₁⟩

section PublicApprox

variable {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
  (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
  (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)

/-- Every measurable set `A` in `CompletedBoundary` can be approximated within `ε > 0` in
symmetric-difference measure by a finite union of level-`N` completed boundary sectors. -/
theorem exists_levelSet_measure_symmDiff_lt
    {A : Set (CompletedBoundary T hT x₀ q hq_pos hq_sum)}
    (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (S : Finset V), S ⊆ hT.levelFinset x₀ N ∧
      boundaryProb T hT x₀ q hq_pos hq_sum
        (symmDiff A (⋃ x ∈ S, completedSector T hT x₀ q hq_pos hq_sum x)) <
        ENNReal.ofReal ε := by
  let A₀ : Set (hT.Boundary x₀) := A
  have hA_null : NullMeasurableSet A₀ (boundaryPreProb T hT x₀ q hq_pos hq_sum) := hA
  obtain ⟨B, _, hBm, hBA⟩ := hA_null.exists_measurable_subset_ae_eq
  obtain ⟨N, S, hS, hlt⟩ :=
    exists_pre_levelSet_measure_symmDiff_lt T hT x₀ q hq_pos hq_sum hBm hε
  refine ⟨N, S, hS, ?_⟩
  let C : Set (hT.Boundary x₀) := ⋃ x ∈ S, boundarySector T hT x₀ x
  have hsym_ae : symmDiff A₀ C =ᵐ[boundaryPreProb T hT x₀ q hq_pos hq_sum] symmDiff B C :=
    EventuallyEqSet.symmDiff hBA.symm EventuallyEqSet.rfl
  rw [boundaryProb, Measure.coe_completion]
  change boundaryPreProb T hT x₀ q hq_pos hq_sum (symmDiff A₀ C) < ENNReal.ofReal ε
  rwa [measure_congr hsym_ae]

/-- Every `AEStronglyMeasurable` function `f` into a separable metric space `E` with `Zero E`
can be approximated in measure and in the `P`-metric by a level-`N` constant function `h`
taking values in `insert 0 (Set.range (TopologicalSpace.denseSeq E))`. -/
theorem exists_isLevelConstant_aestronglyMeasurable_close
    {E : Type*} [MetricSpace E] [Zero E] [SeparableSpace E]
    {f : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hf : AEStronglyMeasurable f (boundaryProb T hT x₀ q hq_pos hq_sum))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E),
      IsLevelConstant T hT x₀ q hq_pos hq_sum N h ∧
      (∀ e, h e ∈ insert (0 : E) (Set.range (TopologicalSpace.denseSeq E))) ∧
      boundaryProb T hT x₀ q hq_pos hq_sum {e | δ ≤ dist (f e) (h e)} < ENNReal.ofReal δ ∧
      ∫ e, dist (f e) (h e) / (1 + dist (f e) (h e)) ∂
        (boundaryProb T hT x₀ q hq_pos hq_sum) < 3 * δ := by
  classical
  let μ := boundaryProb T hT x₀ q hq_pos hq_sum
  let dseq : ℕ → E := TopologicalSpace.denseSeq E
  let f' := hf.mk f
  have hf'_sm : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hff' : f =ᵐ[μ] f' := hf.ae_eq_mk
  let A : ℕ → Set (CompletedBoundary T hT x₀ q hq_pos hq_sum) :=
    fun k ↦ {e | dist (f e) (dseq k) < δ / 3}
  have hAm : ∀ k, MeasurableSet (A k) := by
    intro k
    have hA'm : MeasurableSet {e | dist (f' e) (dseq k) < δ / 3} :=
      (hf'_sm.dist stronglyMeasurable_const).measurableSet_lt stronglyMeasurable_const
    exact (hA'm.nullMeasurableSet.congr
      (by filter_upwards [hff'] with e he; simp [A, he])).measurable_of_complete
  have hA_cov : (⋃ k, A k) = Set.univ := by
    ext e; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A]
    exact Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E) (f e) (δ / 3)
      (by positivity)
  let D : ℕ → Set (CompletedBoundary T hT x₀ q hq_pos hq_sum) := fun k ↦ (A k)ᶜ
  obtain ⟨M, hM⟩ := exists_measure_iInter_lt (μ := μ)
    (fun k ↦ (hAm k).compl.nullMeasurableSet) (ENNReal.ofReal_pos.mpr (half_pos hδ))
    ⟨0, measure_ne_top μ _⟩ (by rw [← Set.compl_iUnion, hA_cov, Set.compl_univ])
  let I : Finset ℕ := Finset.Iic M
  have hI_nonempty : I.Nonempty := ⟨M, Finset.mem_Iic.mpr le_rfl⟩
  choose Nk Sk hSk_sub hSk_lt using fun k : ℕ ↦
    exists_levelSet_measure_symmDiff_lt T hT x₀ q hq_pos hq_sum (hAm k)
      (div_pos (half_pos hδ) (Nat.cast_pos.mpr hI_nonempty.card_pos))
  let N : ℕ := I.sup Nk
  let C : ℕ → Set (CompletedBoundary T hT x₀ q hq_pos hq_sum) :=
    fun k ↦ ⋃ x ∈ Sk k, completedSector T hT x₀ q hq_pos hq_sum x
  let h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E := fun e ↦
    if hk : ∃ k ∈ I, e ∈ C k then dseq (Nat.find hk) else 0
  have hN_lc : IsLevelConstant T hT x₀ q hq_pos hq_sum N h := by
    intro x hx
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : CompletedBoundary T hT x₀ q hq_pos hq_sum,
        e₀ ∈ completedSector T hT x₀ q hq_pos hq_sum x :=
      boundarySector_nonempty_of_children_nonempty
        (childrenFinset_nonempty_of_sum T hT x₀ q hq_sum) x
    refine ⟨h e₀, fun e he ↦ ?_⟩
    have hiff : ∀ k ∈ I, e ∈ C k ↔ e₀ ∈ C k := fun k hkI ↦
      indicator_completedSector_const_of_le T hT x₀ q hq_pos hq_sum
        (Finset.le_sup hkI) (Sk k) (hSk_sub k) hx he he₀
    by_cases hex : ∃ k ∈ I, e ∈ C k
    · have hex₀ : ∃ k ∈ I, e₀ ∈ C k :=
        let ⟨k, hkI, hkC⟩ := hex; ⟨k, hkI, (hiff k hkI).mp hkC⟩
      simp only [h, hex, hex₀, ↓reduceDIte]
      exact congrArg dseq (le_antisymm
        (Nat.find_le ⟨(Nat.find_spec hex₀).1, (hiff _ (Nat.find_spec hex₀).1).mpr
          (Nat.find_spec hex₀).2⟩)
        (Nat.find_le ⟨(Nat.find_spec hex).1, (hiff _ (Nat.find_spec hex).1).mp
          (Nat.find_spec hex).2⟩))
    · have hex₀ : ¬ ∃ k ∈ I, e₀ ∈ C k :=
        fun ⟨k, hkI, hkC⟩ ↦ hex ⟨k, hkI, (hiff k hkI).mpr hkC⟩
      simp [h, hex, hex₀]
  have hbad_lt : μ {e | δ ≤ dist (f e) (h e)} < ENNReal.ofReal δ := by
    have hsub : {e | δ ≤ dist (f e) (h e)} ⊆
        (⋂ k ≤ M, D k) ∪ ⋃ k ∈ I, symmDiff (A k) (C k) := by
      intro e he; simp only [Set.mem_ofPred_eq] at he
      by_cases hD : e ∈ ⋂ k ≤ M, D k
      · exact Set.mem_union_left _ hD
      · refine Set.mem_union_right _ ?_; by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_symmDiff, not_exists] at hnot
        have hAC : ∀ k ∈ I, e ∈ A k ↔ e ∈ C k := fun k hk ↦
          ⟨fun ha ↦ by_contra fun hc ↦ hnot k hk (Or.inl ⟨ha, hc⟩),
           fun hc ↦ by_contra fun ha ↦ hnot k hk (Or.inr ⟨hc, ha⟩)⟩
        have hexA : ∃ k ∈ I, e ∈ A k := by
          by_contra hnoA; push Not at hnoA
          exact hD (Set.mem_iInter₂.mpr fun k hk ↦ hnoA k (Finset.mem_Iic.mpr hk))
        obtain ⟨k, hkI, hkA⟩ := hexA
        have hexC : ∃ k ∈ I, e ∈ C k := ⟨k, hkI, (hAC k hkI).mp hkA⟩
        have hk₀_A : e ∈ A (Nat.find hexC) :=
          (hAC _ (Nat.find_spec hexC).1).mpr (Nat.find_spec hexC).2
        have hhe : h e = dseq (Nat.find hexC) := by simp [h, hexC]
        have hdist_lt : dist (f e) (h e) < δ / 3 := by rw [hhe]; exact hk₀_A
        linarith
    have hsum_lt : (∑ k ∈ I, μ (symmDiff (A k) (C k))) < ENNReal.ofReal (δ / 2) :=
      sum_ennreal_lt_ofReal_of_nonempty I hI_nonempty _ (half_pos hδ) fun k _ ↦ hSk_lt k
    calc
      μ {e | δ ≤ dist (f e) (h e)}
        ≤ μ ((⋂ k ≤ M, D k) ∪ ⋃ k ∈ I, symmDiff (A k) (C k)) := measure_mono hsub
      _ ≤ μ (⋂ k ≤ M, D k) + ∑ k ∈ I, μ (symmDiff (A k) (C k)) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le I _))
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hM hsum_lt
      _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
  refine ⟨N, h, hN_lc, ?_, hbad_lt, ?_⟩
  · intro e
    by_cases hk : ∃ k ∈ I, e ∈ C k
    · simp only [h, hk, ↓reduceDIte]; exact Set.mem_insert_of_mem 0 ⟨Nat.find hk, rfl⟩
    · simp only [h, hk, ↓reduceDIte]; exact Set.mem_insert 0 _
  · have hh_sm : StronglyMeasurable h := hN_lc.stronglyMeasurable
    have hbad_meas : MeasurableSet {e | δ ≤ dist (f e) (h e)} := by
      have hBm : MeasurableSet {e | δ ≤ dist (f' e) (h e)} :=
        stronglyMeasurable_const.measurableSet_le (hf'_sm.dist hh_sm)
      exact (hBm.nullMeasurableSet.congr
        (by filter_upwards [hff'] with e he; simp [he])).measurable_of_complete
    let φ : ℝ → ℝ := fun t ↦ t / (1 + max t 0)
    have hg_eq : (fun e ↦ dist (f e) (h e) / (1 + dist (f e) (h e))) =
        fun e ↦ φ (dist (f e) (h e)) := by ext e; simp [φ]
    have hg_int : Integrable (fun e ↦ dist (f e) (h e) / (1 + dist (f e) (h e))) μ := by
      refine Integrable.of_bound (hg_eq ▸ (continuous_id.div (continuous_const.add
        (continuous_id.max continuous_const)) (fun t : ℝ ↦ by
          simp only [Pi.add_apply, id_eq]; linarith [le_max_right t 0])).comp_aestronglyMeasurable
        (continuous_dist.comp_aestronglyMeasurable (hf.prodMk hh_sm.aestronglyMeasurable)))
        1 (ae_of_all _ fun e ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    let badSet : Set (CompletedBoundary T hT x₀ q hq_pos hq_sum) := {e | δ ≤ dist (f e) (h e)}
    let rhs : CompletedBoundary T hT x₀ q hq_pos hq_sum → ℝ :=
      fun e ↦ δ + badSet.indicator (fun _ ↦ (1 : ℝ)) e
    have hrhs_int : Integrable rhs μ :=
      (integrable_const δ).add ((integrable_const (1 : ℝ)).indicator hbad_meas)
    have hle_pw : ∀ e, dist (f e) (h e) / (1 + dist (f e) (h e)) ≤ rhs e := by
      intro e; by_cases he : e ∈ badSet
      · have hle1 : dist (f e) (h e) / (1 + dist (f e) (h e)) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        simp only [rhs, Set.indicator_of_mem he]; linarith
      · have hlt : dist (f e) (h e) < δ := not_le.mp he
        have hle_d : dist (f e) (h e) / (1 + dist (f e) (h e)) ≤ dist (f e) (h e) :=
          div_le_self dist_nonneg (by linarith [dist_nonneg (x := f e) (y := h e)])
        simp only [rhs, Set.indicator_of_notMem he]; linarith
    have hint_le : ∫ e, dist (f e) (h e) / (1 + dist (f e) (h e)) ∂μ ≤ ∫ e, rhs e ∂μ :=
      integral_mono hg_int hrhs_int hle_pw
    have hrhs_eq : ∫ e, rhs e ∂μ = δ + (μ badSet).toReal := by
      rw [integral_add (integrable_const δ) ((integrable_const (1 : ℝ)).indicator hbad_meas),
        integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_indicator hbad_meas, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have htoReal_lt : (μ badSet).toReal < δ :=
      (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hbad_lt).trans_eq
        (ENNReal.toReal_ofReal hδ.le)
    linarith

/-- There exists a countable sequence of level-constant functions `(h m)` (each constant on
`K m`-level sectors) that is dense in probability among all `AEStronglyMeasurable` functions into
`E`. -/
theorem exists_countable_dense_levelConstant
    (E : Type*) [MetricSpace E] [Zero E] [SeparableSpace E] :
    ∃ (K : ℕ → ℕ)
      (h : ℕ → CompletedBoundary T hT x₀ q hq_pos hq_sum → E),
      (∀ m : ℕ, IsLevelConstant T hT x₀ q hq_pos hq_sum (K m) (h m)) ∧
      ∀ (f : CompletedBoundary T hT x₀ q hq_pos hq_sum → E),
        AEStronglyMeasurable f (boundaryProb T hT x₀ q hq_pos hq_sum) →
        ∀ {ε : ℝ}, 0 < ε →
        ∃ m : ℕ,
          ∫ e, dist (f e) (h m e) / (1 + dist (f e) (h m e)) ∂
            (boundaryProb T hT x₀ q hq_pos hq_sum) < ε := by
  classical
  let D : Set E := insert (0 : E) (Set.range (TopologicalSpace.denseSeq E))
  have hD_count : Countable D :=
    ((Set.countable_range (TopologicalSpace.denseSeq E)).insert 0).to_subtype
  let Idx := Σ N : ℕ, (↥(hT.levelFinset x₀ N) → D)
  have hIdx_ne : Nonempty Idx := ⟨⟨0, fun _ ↦ ⟨0, Set.mem_insert 0 _⟩⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Idx
  let eval : Idx → CompletedBoundary T hT x₀ q hq_pos hq_sum → E := fun ⟨N, φ⟩ e ↦
    (φ ⟨(e : hT.Boundary x₀).1 N,
      hT.mem_levelFinset_iff.mpr (by simpa using (e : hT.Boundary x₀).2.dist_root N)⟩).1
  have heval_lc : ∀ p : Idx, IsLevelConstant T hT x₀ q hq_pos hq_sum p.1 (eval p) := by
    rintro ⟨N, φ⟩ x hx
    refine ⟨(φ ⟨x, hx⟩).1, fun e he ↦ ?_⟩
    have hdist : T.dist x₀ x = N := hT.mem_levelFinset_iff.mp hx
    exact congrArg (fun z ↦ (φ z).1) (Subtype.ext (hdist ▸ (mem_completedSector_iff e).mp he))
  refine ⟨fun m ↦ (enum m).1, fun m ↦ eval (enum m), fun m ↦ heval_lc (enum m), ?_⟩
  intro f hf ε hε
  obtain ⟨N, g, hg_lc, hg_range, _, hg_int⟩ :=
    exists_isLevelConstant_aestronglyMeasurable_close T hT x₀ q hq_pos hq_sum hf
      (by positivity : 0 < ε / 3)
  choose ex hex using fun x : hT.levelFinset x₀ N ↦
    boundarySector_nonempty_of_children_nonempty
      (childrenFinset_nonempty_of_sum T hT x₀ q hq_sum) x.1
  obtain ⟨m, hm⟩ := henum ⟨N, fun x ↦ ⟨g (ex x), hg_range (ex x)⟩⟩
  have hgm : eval (enum m) = g := by
    rw [hm]; ext e
    let x : hT.levelFinset x₀ N := ⟨(e : hT.Boundary x₀).1 N,
      hT.mem_levelFinset_iff.mpr (by simpa using (e : hT.Boundary x₀).2.dist_root N)⟩
    obtain ⟨c, hc⟩ := hg_lc x.1 x.2
    have he_mem : e ∈ completedSector T hT x₀ q hq_pos hq_sum x.1 := by
      rw [mem_completedSector_iff, hT.mem_levelFinset_iff.mp x.2]
    change g (ex x) = g e
    rw [hc (ex x) (hex x), hc e he_mem]
  refine ⟨m, ?_⟩
  simpa [hgm, show 3 * (ε / 3) = ε by ring] using hg_int

end PublicApprox

end LevelApproximation

end Papers.arxiv_2201_00268
