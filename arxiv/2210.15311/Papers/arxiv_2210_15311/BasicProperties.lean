module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, "Round and sleek
   topological spaces", arXiv:2210.15311, https://arxiv.org/abs/2210.15311. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15311.Defs
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Basic Properties of Round and Sleek Topological Spaces

This module formalizes the basic topological properties, obstructions, bounded-map reductions,
invariance results, open-subset restrictions, and dense-subspace preservation for round and sleek
maps and spaces from Section 2 of Jitender Singh's *Round and sleek topological spaces*
(`arXiv:2210.15311`).

## Main declarations

- Obstructions and basic spaces:
  - Isolated points: `not_isRoundMap_of_isOpen_singleton`, `not_isSleekMap_of_isOpen_singleton`,
    `not_isRoundSpace_of_isOpen_singleton`, `not_isSleekSpace_of_isOpen_singleton`.
  - Disjoint closed-compact decompositions and compactness:
    `not_isRoundMap_of_disjoint_isClosed_isCompact`,
    `not_isRoundSpace_of_disjoint_isClosed_isCompact`,
    `not_isSleekMap_of_compactSpace`, `not_isSleekSpace_of_compactSpace`.
  - Constant maps and indiscrete spaces: `exists_continuous_not_isRoundMap_of_exists_open`,
    `exists_continuous_not_isSleekMap`, `isRoundSpace_of_indiscreteTopology`,
    `not_isSleekSpace_of_indiscreteTopology`.
  - Finite topologies: `not_isSleekSpace_of_finite_topology`,
    `not_isRoundSpace_of_finite_topology_of_not_indiscrete`.
- Bounded round/sleek maps: `boundedRoundMap`, `boundedRoundMap_lt_one`,
  `isRoundMap_boundedRoundMap_iff`, `isSleekMap_boundedRoundMap_iff`,
  `exists_bounded_isRoundMap_of_isRoundSpace`, `exists_bounded_isSleekMap_of_isSleekSpace`.
- Functoriality and homeomorphism invariance:
  `isRoundMap_of_continuous_bijective_strictMono`,
  `isSleekMap_of_continuous_bijective_strictMono`,
  `isRoundMap_iff_of_homeomorph_smul`, `isSleekMap_iff_of_homeomorph_smul`,
  `Homeomorph.isRoundSpace_iff`, `Homeomorph.isSleekSpace_iff`.
- Open subsets and dense subspaces: `IsRoundMap.restrict_isOpen`, `isRoundSpace_isOpen`,
  `bool_discrete_counterexample_prop_p2a`, `isRoundMap_of_forall_proper_nonempty_isOpen`,
  `IsSleekMap.restrict_isOpen`, `isSleekMap_iff_forall_proper_nonempty_isOpen`,
  `IsRoundMap.restrict_dense`, `IsSleekMap.restrict_dense`, `isRoundSpace_of_dense`,
  `isSleekSpace_of_dense`.

## Source correspondence

- `main.tex`, Section 2 (lines 106–210):
  - Isolated points, compact/closed decompositions, compactness, non-round/non-sleek maps, and
    indiscrete spaces (`not_isRoundSpace_of_isOpen_singleton` through
    `not_isSleekSpace_of_indiscreteTopology`).
  - Finite topologies (`not_isSleekSpace_of_finite_topology`,
    `not_isRoundSpace_of_finite_topology_of_not_indiscrete`).
  - Bounded round and sleek maps (`boundedRoundMap`, `isRoundMap_boundedRoundMap_iff`,
    `isSleekMap_boundedRoundMap_iff`, `exists_bounded_isRoundMap_of_isRoundSpace`,
    `exists_bounded_isSleekMap_of_isSleekSpace`).
  - Order-preserving continuous bijections and scaled homeomorphisms
    (`isRoundMap_of_continuous_bijective_strictMono` through `Homeomorph.isSleekSpace_iff`).
  - Open subsets (`IsRoundMap.restrict_isOpen`, `isRoundMap_of_forall_proper_nonempty_isOpen`,
    `IsSleekMap.restrict_isOpen`, `isSleekMap_iff_forall_proper_nonempty_isOpen`).
  - Dense subspaces (`IsRoundMap.restrict_dense`, `IsSleekMap.restrict_dense`,
    `isRoundSpace_of_dense`, `isSleekSpace_of_dense`).

## Formalization Notes

- For the open-subset characterization of round maps (lines 169–184), the stated Hausdorff converse
  is false on a two-point discrete space: every proper nonempty open subset is a singleton, so the
  restriction condition holds vacuously even though no discrete nontrivial space is round
  (`bool_discrete_counterexample_prop_p2a`). Moreover, the proof in the source assumes a point
  `x ∉ U` can be separated from an open set `U` by disjoint open sets in any Hausdorff space.
  A valid converse holds for any `T₁` space with at least three points
  (`isRoundMap_of_forall_proper_nonempty_isOpen`).
-/

@[expose] public section

open Set
open scoped NNReal

namespace Papers.arxiv_2210_15311

/-! ### Obstructions, compactness, constant maps, and indiscrete spaces -/

/-- If `X` has at least two points and an isolated point `y`, then no map `f : X × X → ℝ≥0`
is a round map for `X`. -/
lemma not_isRoundMap_of_isOpen_singleton {X : Type*} [TopologicalSpace X] [Nontrivial X]
    {y : X} (hy : IsOpen ({y} : Set X)) (f : X × X → ℝ≥0) : ¬ IsRoundMap f := by
  intro hf
  obtain ⟨x, hx⟩ := exists_ne y
  obtain ⟨u, hu, hlt⟩ := hf.exists_lt hy (mem_singleton_iff.not.2 hx) (mem_singleton y)
  rw [mem_singleton_iff.1 hu] at hlt
  exact lt_irrefl _ hlt

/-- If `X` has an isolated point `y`, then no map `f : X × X → ℝ≥0` is a sleek map for `X`. -/
lemma not_isSleekMap_of_isOpen_singleton {X : Type*} [TopologicalSpace X]
    {y : X} (hy : IsOpen ({y} : Set X)) (f : X × X → ℝ≥0) : ¬ IsSleekMap f := by
  intro hf
  obtain ⟨u, hu, hlt⟩ := hf.exists_gt hy (mem_singleton y) (mem_singleton y)
  rw [mem_singleton_iff.1 hu] at hlt
  exact lt_irrefl _ hlt

/-- A space with at least two points and an isolated point is not a round space. -/
lemma not_isRoundSpace_of_isOpen_singleton {X : Type*} [TopologicalSpace X] [Nontrivial X]
    {y : X} (hy : IsOpen ({y} : Set X)) : ¬ IsRoundSpace X :=
  fun ⟨f, hf⟩ ↦ not_isRoundMap_of_isOpen_singleton hy f hf

/-- A space with an isolated point is not a sleek space. -/
lemma not_isSleekSpace_of_isOpen_singleton {X : Type*} [TopologicalSpace X]
    {y : X} (hy : IsOpen ({y} : Set X)) : ¬ IsSleekSpace X :=
  fun ⟨f, hf⟩ ↦ not_isSleekMap_of_isOpen_singleton hy f hf

/-- If `X` is a disjoint union of nonempty sets `A` and `B` with `A` closed and `B` compact,
then no map `f : X × X → ℝ≥0` is a round map for `X`. -/
lemma not_isRoundMap_of_disjoint_isClosed_isCompact {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hU : A ∪ B = Set.univ) (hAc : IsClosed A) (hBc : IsCompact B)
    (f : X × X → ℝ≥0) : ¬ IsRoundMap f := by
  intro hf
  have hB_eq : B = Aᶜ := by
    ext z
    constructor
    · exact fun hzB hzA ↦ hAB.notMem_of_mem_left hzA hzB
    · intro hzA
      have hmem : z ∈ A ∪ B := hU ▸ Set.mem_univ z
      exact hmem.resolve_left hzA
  have hBo : IsOpen B := hB_eq ▸ hAc.isOpen_compl
  obtain ⟨x, hxA⟩ := hA
  have hxB : x ∉ B := hAB.notMem_of_mem_left hxA
  have hcont : Continuous (fun y : X ↦ f (x, y)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y, hyB, hymin⟩ := hBc.exists_isMinOn hB hcont.continuousOn
  obtain ⟨u, huB, hlt⟩ := hf.exists_lt hBo hxB hyB
  exact (hymin huB).not_gt hlt

/-- If `X` is a disjoint union of nonempty sets `A` and `B` with `A` closed and `B` compact,
then `X` is not a round space. -/
lemma not_isRoundSpace_of_disjoint_isClosed_isCompact {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hU : A ∪ B = Set.univ) (hAc : IsClosed A) (hBc : IsCompact B) :
    ¬ IsRoundSpace X :=
  fun ⟨f, hf⟩ ↦ not_isRoundMap_of_disjoint_isClosed_isCompact hA hB hAB hU hAc hBc f hf

/-- No map `f : X × X → ℝ≥0` on a nonempty compact space `X` is a sleek map. -/
lemma not_isSleekMap_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (f : X × X → ℝ≥0) : ¬ IsSleekMap f := by
  intro hf
  obtain ⟨x⟩ := ‹Nonempty X›
  have hcont : Continuous (fun y : X ↦ f (x, y)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y, -, hymax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  obtain ⟨u, -, hlt⟩ := hf.exists_gt isOpen_univ (Set.mem_univ x) (Set.mem_univ y)
  exact (hymax (Set.mem_univ u)).not_gt hlt

/-- A nonempty compact space is not a sleek space. -/
lemma not_isSleekSpace_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] : ¬ IsSleekSpace X :=
  fun ⟨f, hf⟩ ↦ not_isSleekMap_of_compactSpace f hf

/-- A constant map `X × X → ℝ≥0` is not round whenever `X` admits a proper nonempty open
subset. -/
lemma not_isRoundMap_const {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) (hUuniv : U ≠ Set.univ) (c : ℝ≥0) :
    ¬ IsRoundMap (fun _ : X × X ↦ c) := by
  intro hf
  obtain ⟨y, hyU⟩ := hUne
  have hxU : ∃ x : X, x ∉ U := by
    by_contra h
    push Not at h
    exact hUuniv (Set.eq_univ_iff_forall.2 h)
  obtain ⟨x, hx⟩ := hxU
  obtain ⟨u, -, hlt⟩ := hf.exists_lt hU hx hyU
  exact lt_irrefl c hlt

/-- A constant map `X × X → ℝ≥0` on a nonempty space `X` is never sleek. -/
lemma not_isSleekMap_const {X : Type*} [TopologicalSpace X] [Nonempty X] (c : ℝ≥0) :
    ¬ IsSleekMap (fun _ : X × X ↦ c) := by
  intro hf
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨u, -, hlt⟩ := hf.exists_gt isOpen_univ (Set.mem_univ x) (Set.mem_univ x)
  exact lt_irrefl c hlt

/-- If `X` has a proper nonempty open subset, then there exists a continuous non-round map
`X × X → ℝ≥0`. -/
lemma exists_continuous_not_isRoundMap_of_exists_open {X : Type*} [TopologicalSpace X]
    (h : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ≠ Set.univ) :
    ∃ f : X × X → ℝ≥0, Continuous f ∧ ¬ IsRoundMap f := by
  obtain ⟨U, hU, hUne, hUuniv⟩ := h
  exact ⟨fun _ ↦ 0, continuous_const, not_isRoundMap_const hU hUne hUuniv 0⟩

/-- On any nonempty topological space `X`, there exists a continuous non-sleek map
`X × X → ℝ≥0`. -/
lemma exists_continuous_not_isSleekMap {X : Type*} [TopologicalSpace X] [Nonempty X] :
    ∃ f : X × X → ℝ≥0, Continuous f ∧ ¬ IsSleekMap f :=
  ⟨fun _ ↦ 0, continuous_const, not_isSleekMap_const 0⟩

/-- On an indiscrete topological space, every continuous map `X × X → ℝ≥0` is a round map. -/
lemma isRoundMap_of_indiscreteTopology {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] {f : X × X → ℝ≥0} (hf : Continuous f) : IsRoundMap f := by
  refine isRoundMap_iff.2 ⟨hf, fun U hU hUne hUuniv _ _ _ _ ↦ ?_⟩
  rcases (IndiscreteTopology.isOpen_iff U).1 hU with rfl | rfl
  · exact False.elim (hUne.ne_empty rfl)
  · exact False.elim (hUuniv rfl)

/-- Every indiscrete topological space is a round space. -/
lemma isRoundSpace_of_indiscreteTopology {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] : IsRoundSpace X :=
  ⟨fun _ ↦ 0, isRoundMap_of_indiscreteTopology continuous_const⟩

/-- No nonempty indiscrete topological space is a sleek space. -/
lemma not_isSleekSpace_of_indiscreteTopology {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] [Nonempty X] : ¬ IsSleekSpace X :=
  not_isSleekSpace_of_compactSpace

/-! ### Finite-cardinality topologies -/

/-- If a topological space `X` has only finitely many open sets, then every subset of `X` is
compact. -/
lemma isCompact_of_finite_topology {X : Type*} [TopologicalSpace X]
    (hfin : {U : Set X | IsOpen U}.Finite) (s : Set X) : IsCompact s := by
  classical
  refine isCompact_iff_finite_subcover.2 fun {ι} U hUo hs ↦ ?_
  have hrng : (Set.range U).Finite :=
    hfin.subset fun V ⟨i, hi⟩ ↦ hi ▸ hUo i
  let _ : Fintype (Set.range U) := hrng.fintype
  choose g hg using fun V : Set.range U ↦ V.2
  refine ⟨Finset.univ.image g, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hs hx)
  refine Set.mem_iUnion₂.2 ⟨g ⟨U i, i, rfl⟩, Finset.mem_image_of_mem g (Finset.mem_univ _), ?_⟩
  rwa [hg ⟨U i, i, rfl⟩]

/-- A topological space is not indiscrete if and only if it admits a proper nonempty open
subset. -/
lemma not_indiscreteTopology_iff_exists_open {X : Type*} [TopologicalSpace X] :
    ¬ IndiscreteTopology X ↔ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ≠ Set.univ := by
  constructor
  · intro hnot
    by_contra h
    push Not at h
    apply hnot
    refine ⟨TopologicalSpace.ext ?_⟩
    ext U
    rw [TopologicalSpace.isOpen_top_iff]
    constructor
    · intro hUo
      by_cases hne : U.Nonempty
      · exact Or.inr (h U hUo hne)
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)
    · rintro (rfl | rfl)
      · exact isOpen_empty
      · exact isOpen_univ
  · rintro ⟨U, hU, hUne, hUuniv⟩ ⟨htop⟩
    have htop' : IndiscreteTopology X := ⟨htop⟩
    rcases (IndiscreteTopology.isOpen_iff U).1 hU with rfl | rfl
    · exact hUne.ne_empty rfl
    · exact hUuniv rfl

/-- A nonempty space whose topology has finitely many open sets is never a sleek space. -/
lemma not_isSleekSpace_of_finite_topology {X : Type*} [TopologicalSpace X] [Nonempty X]
    (hfin : {U : Set X | IsOpen U}.Finite) : ¬ IsSleekSpace X := by
  have hc : CompactSpace X := ⟨isCompact_of_finite_topology hfin Set.univ⟩
  exact not_isSleekSpace_of_compactSpace

/-- A space whose topology has finitely many open sets and is not indiscrete is never a round
space. -/
lemma not_isRoundSpace_of_finite_topology_of_not_indiscrete {X : Type*} [TopologicalSpace X]
    (hfin : {U : Set X | IsOpen U}.Finite) (hnot : ¬ IndiscreteTopology X) :
    ¬ IsRoundSpace X := by
  obtain ⟨B, hBo, hBne, hBuniv⟩ := not_indiscreteTopology_iff_exists_open.1 hnot
  have hAne : (Bᶜ).Nonempty := Set.nonempty_compl.2 hBuniv
  exact not_isRoundSpace_of_disjoint_isClosed_isCompact hAne hBne disjoint_compl_left
    (Set.compl_union_self B) hBo.isClosed_compl (isCompact_of_finite_topology hfin B)

/-! ### Bounded round and sleek maps -/

/-- The bounded rescaling `p ↦ f p / (1 + f p)` of a map `f : X × X → ℝ≥0`. -/
noncomputable def boundedRoundMap {X : Type*} (f : X × X → ℝ≥0) : X × X → ℝ≥0 :=
  fun p ↦ f p / (1 + f p)

/-- Definitional unfolding of `boundedRoundMap`. -/
lemma boundedRoundMap_def {X : Type*} (f : X × X → ℝ≥0) :
    boundedRoundMap f = fun p ↦ f p / (1 + f p) := rfl

/-- Pointwise evaluation of `boundedRoundMap`. -/
@[simp, grind =]
lemma boundedRoundMap_apply {X : Type*} (f : X × X → ℝ≥0) (p : X × X) :
    boundedRoundMap f p = f p / (1 + f p) := rfl

/-- The rescaled map `boundedRoundMap f` takes values strictly less than `1`. -/
lemma boundedRoundMap_lt_one {X : Type*} (f : X × X → ℝ≥0) (p : X × X) :
    (boundedRoundMap f p : ℝ) < 1 := by
  rw [boundedRoundMap_apply, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
    div_lt_one (by positivity)]
  linarith

/-- If `f : X × X → ℝ≥0` is continuous, then so is `boundedRoundMap f`. -/
lemma continuous_boundedRoundMap {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : Continuous f) : Continuous (boundedRoundMap f) :=
  hf.div (continuous_const.add hf) fun p ↦ ne_of_gt (by positivity)

private lemma boundedRoundMap_lt_iff {X : Type*} (f : X × X → ℝ≥0) (p q : X × X) :
    boundedRoundMap f p < boundedRoundMap f q ↔ f p < f q := by
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, boundedRoundMap_apply, boundedRoundMap_apply,
    NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one]
  have hp : 0 < 1 + (f p : ℝ) := by positivity
  have hq : 0 < 1 + (f q : ℝ) := by positivity
  rw [div_lt_div_iff₀ hp hq]
  constructor <;> intro h <;> nlinarith

/-- For continuous `f`, `boundedRoundMap f` is a round map if and only if `f` is. -/
lemma isRoundMap_boundedRoundMap_iff {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : Continuous f) : IsRoundMap (boundedRoundMap f) ↔ IsRoundMap f := by
  simp only [isRoundMap_iff, boundedRoundMap_lt_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hf, h⟩, fun ⟨_, h⟩ ↦ ⟨continuous_boundedRoundMap hf, h⟩⟩

/-- For continuous `f`, `boundedRoundMap f` is a sleek map if and only if `f` is. -/
lemma isSleekMap_boundedRoundMap_iff {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : Continuous f) : IsSleekMap (boundedRoundMap f) ↔ IsSleekMap f := by
  simp only [isSleekMap_iff, boundedRoundMap_lt_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hf, h⟩, fun ⟨_, h⟩ ↦ ⟨continuous_boundedRoundMap hf, h⟩⟩

/-- Every round space admits a round map bounded strictly above by `1`. -/
lemma exists_bounded_isRoundMap_of_isRoundSpace {X : Type*} [TopologicalSpace X]
    (h : IsRoundSpace X) :
    ∃ f : X × X → ℝ≥0, IsRoundMap f ∧ ∀ p : X × X, (f p : ℝ) < 1 := by
  obtain ⟨f, hf⟩ := isRoundSpace_iff.1 h
  exact ⟨boundedRoundMap f, (isRoundMap_boundedRoundMap_iff hf.continuous).2 hf,
    boundedRoundMap_lt_one f⟩

/-- Every sleek space admits a sleek map bounded strictly above by `1`. -/
lemma exists_bounded_isSleekMap_of_isSleekSpace {X : Type*} [TopologicalSpace X]
    (h : IsSleekSpace X) :
    ∃ f : X × X → ℝ≥0, IsSleekMap f ∧ ∀ p : X × X, (f p : ℝ) < 1 := by
  obtain ⟨f, hf⟩ := isSleekSpace_iff.1 h
  exact ⟨boundedRoundMap f, (isSleekMap_boundedRoundMap_iff hf.continuous).2 hf,
    boundedRoundMap_lt_one f⟩

/-! ### Functoriality and homeomorphism invariance -/

/-- A round map pushes forward along a continuous bijection `F` to any continuous map `f₂`
preserving strict inequalities in the second coordinate. -/
lemma isRoundMap_of_continuous_bijective_strictMono
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {f₁ : X₁ × X₁ → ℝ≥0} {f₂ : X₂ × X₂ → ℝ≥0} {F : X₁ → X₂}
    (hf₂ : Continuous f₂) (hFc : Continuous F) (hFb : Function.Bijective F)
    (hmono : ∀ x y z : X₁, f₁ (x, y) < f₁ (x, z) → f₂ (F x, F y) < f₂ (F x, F z))
    (hf₁ : IsRoundMap f₁) : IsRoundMap f₂ := by
  refine isRoundMap_iff'.2 ⟨hf₂, fun V hV x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := hFb.surjective x₂
  obtain ⟨y₁, rfl⟩ := hFb.surjective y₂
  obtain ⟨u₁, hu₁, hlt⟩ := hf₁.exists_lt (hV.preimage hFc) hx₂ hy₂
  exact ⟨F u₁, hu₁, hmono x₁ u₁ y₁ hlt⟩

/-- A sleek map pushes forward along a continuous bijection `F` to any continuous map `f₂`
preserving strict inequalities in the second coordinate. -/
lemma isSleekMap_of_continuous_bijective_strictMono
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {f₁ : X₁ × X₁ → ℝ≥0} {f₂ : X₂ × X₂ → ℝ≥0} {F : X₁ → X₂}
    (hf₂ : Continuous f₂) (hFc : Continuous F) (hFb : Function.Bijective F)
    (hmono : ∀ x y z : X₁, f₁ (x, y) < f₁ (x, z) → f₂ (F x, F y) < f₂ (F x, F z))
    (hf₁ : IsSleekMap f₁) : IsSleekMap f₂ := by
  refine isSleekMap_iff'.2 ⟨hf₂, fun V hV x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := hFb.surjective x₂
  obtain ⟨y₁, rfl⟩ := hFb.surjective y₂
  obtain ⟨u₁, hu₁, hlt⟩ := hf₁.exists_gt (hV.preimage hFc) hx₂ hy₂
  exact ⟨F u₁, hu₁, hmono x₁ y₁ u₁ hlt⟩

/-- Roundness is invariant under a homeomorphism `F` coupled with positive scalar
multiplication. -/
lemma isRoundMap_iff_of_homeomorph_smul
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {f₁ : X₁ × X₁ → ℝ≥0} {f₂ : X₂ × X₂ → ℝ≥0}
    (F : X₁ ≃ₜ X₂) {κ : ℝ≥0} (hκ : 0 < κ)
    (hf : ∀ x y : X₁, f₂ (F x, F y) = κ * f₁ (x, y)) :
    IsRoundMap f₁ ↔ IsRoundMap f₂ := by
  have hf₂_eq : f₂ = fun p : X₂ × X₂ ↦ κ * f₁ (F.symm p.1, F.symm p.2) := by
    funext ⟨u, v⟩
    simpa only [F.apply_symm_apply] using hf (F.symm u) (F.symm v)
  have hf₁_eq : f₁ = fun p : X₁ × X₁ ↦ κ⁻¹ * f₂ (F p.1, F p.2) := by
    funext ⟨x, y⟩
    simp [hf x y, hκ.ne']
  constructor
  · intro hf₁
    have hcont₂ : Continuous f₂ := by
      rw [hf₂_eq]
      exact continuous_const.mul
        (hf₁.continuous.comp ((F.symm.continuous.comp continuous_fst).prodMk
          (F.symm.continuous.comp continuous_snd)))
    refine isRoundMap_of_continuous_bijective_strictMono hcont₂ F.continuous F.bijective
      (fun x y z hlt ↦ ?_) hf₁
    rw [hf x y, hf x z]
    exact mul_lt_mul_of_pos_left hlt hκ
  · intro hf₂
    have hcont₁ : Continuous f₁ := by
      rw [hf₁_eq]
      exact continuous_const.mul
        (hf₂.continuous.comp ((F.continuous.comp continuous_fst).prodMk
          (F.continuous.comp continuous_snd)))
    refine isRoundMap_of_continuous_bijective_strictMono hcont₁ F.symm.continuous F.symm.bijective
      (fun u v w hlt ↦ ?_) hf₂
    have hlt' : κ * f₁ (F.symm u, F.symm v) < κ * f₁ (F.symm u, F.symm w) := by
      simpa only [← hf, F.apply_symm_apply] using hlt
    exact (mul_lt_mul_iff_right₀ hκ).1 hlt'

/-- Sleekness is invariant under a homeomorphism `F` coupled with positive scalar
multiplication. -/
lemma isSleekMap_iff_of_homeomorph_smul
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {f₁ : X₁ × X₁ → ℝ≥0} {f₂ : X₂ × X₂ → ℝ≥0}
    (F : X₁ ≃ₜ X₂) {κ : ℝ≥0} (hκ : 0 < κ)
    (hf : ∀ x y : X₁, f₂ (F x, F y) = κ * f₁ (x, y)) :
    IsSleekMap f₁ ↔ IsSleekMap f₂ := by
  have hf₂_eq : f₂ = fun p : X₂ × X₂ ↦ κ * f₁ (F.symm p.1, F.symm p.2) := by
    funext ⟨u, v⟩
    simpa only [F.apply_symm_apply] using hf (F.symm u) (F.symm v)
  have hf₁_eq : f₁ = fun p : X₁ × X₁ ↦ κ⁻¹ * f₂ (F p.1, F p.2) := by
    funext ⟨x, y⟩
    simp [hf x y, hκ.ne']
  constructor
  · intro hf₁
    have hcont₂ : Continuous f₂ := by
      rw [hf₂_eq]
      exact continuous_const.mul
        (hf₁.continuous.comp ((F.symm.continuous.comp continuous_fst).prodMk
          (F.symm.continuous.comp continuous_snd)))
    refine isSleekMap_of_continuous_bijective_strictMono hcont₂ F.continuous F.bijective
      (fun x y z hlt ↦ ?_) hf₁
    rw [hf x y, hf x z]
    exact mul_lt_mul_of_pos_left hlt hκ
  · intro hf₂
    have hcont₁ : Continuous f₁ := by
      rw [hf₁_eq]
      exact continuous_const.mul
        (hf₂.continuous.comp ((F.continuous.comp continuous_fst).prodMk
          (F.continuous.comp continuous_snd)))
    refine isSleekMap_of_continuous_bijective_strictMono hcont₁ F.symm.continuous F.symm.bijective
      (fun u v w hlt ↦ ?_) hf₂
    have hlt' : κ * f₁ (F.symm u, F.symm v) < κ * f₁ (F.symm u, F.symm w) := by
      simpa only [← hf, F.apply_symm_apply] using hlt
    exact (mul_lt_mul_iff_right₀ hκ).1 hlt'

/-- Homeomorphic topological spaces are simultaneously round or non-round. -/
lemma Homeomorph.isRoundSpace_iff {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (F : X₁ ≃ₜ X₂) : IsRoundSpace X₁ ↔ IsRoundSpace X₂ := by
  constructor
  · rintro ⟨f₁, hf₁⟩
    refine ⟨fun p ↦ f₁ (F.symm p.1, F.symm p.2), ?_⟩
    exact (isRoundMap_iff_of_homeomorph_smul F one_pos fun x y ↦ by simp).1 hf₁
  · rintro ⟨f₂, hf₂⟩
    refine ⟨fun p ↦ f₂ (F p.1, F p.2), ?_⟩
    exact (isRoundMap_iff_of_homeomorph_smul F one_pos fun x y ↦ by simp).2 hf₂

/-- Homeomorphic topological spaces are simultaneously sleek or non-sleek. -/
lemma Homeomorph.isSleekSpace_iff {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (F : X₁ ≃ₜ X₂) : IsSleekSpace X₁ ↔ IsSleekSpace X₂ := by
  constructor
  · rintro ⟨f₁, hf₁⟩
    refine ⟨fun p ↦ f₁ (F.symm p.1, F.symm p.2), ?_⟩
    exact (isSleekMap_iff_of_homeomorph_smul F one_pos fun x y ↦ by simp).1 hf₁
  · rintro ⟨f₂, hf₂⟩
    refine ⟨fun p ↦ f₂ (F p.1, F p.2), ?_⟩
    exact (isSleekMap_iff_of_homeomorph_smul F one_pos fun x y ↦ by simp).2 hf₂

/-! ### Open subsets and dense subspaces -/

/-- The restriction of a round map on `X` to any open subset `P ⊆ X` is a round map on `P`. -/
lemma IsRoundMap.restrict_isOpen {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : IsRoundMap f) {P : Set X} (hP : IsOpen P) :
    IsRoundMap (fun p : P × P ↦ f (p.1, p.2)) := by
  refine isRoundMap_iff'.2
    ⟨hf.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val),
      fun U' hU' x hx y hy ↦ ?_⟩
  rcases isOpen_induced_iff.1 hU' with ⟨Q, hQ, rfl⟩
  have hx' : (x : X) ∉ P ∩ Q := fun h ↦ hx h.2
  obtain ⟨u, ⟨huP, huQ⟩, hlt⟩ := hf.exists_lt (hP.inter hQ) hx' ⟨y.2, hy⟩
  exact ⟨⟨u, huP⟩, huQ, hlt⟩

/-- Every open subset of a round space is a round space. -/
lemma isRoundSpace_isOpen {X : Type*} [TopologicalSpace X]
    (hX : IsRoundSpace X) {P : Set X} (hP : IsOpen P) : IsRoundSpace P := by
  obtain ⟨f, hf⟩ := isRoundSpace_iff.1 hX
  exact ⟨_, hf.restrict_isOpen hP⟩

/-- Counterexample to the stated Hausdorff converse for open subsets: on the two-point discrete
Hausdorff space `WithTopology Bool ⊥`, every proper nonempty open subset is a singleton and hence
vacuously admits `f` as a round map, even though `f` is not round and the space is not round. -/
lemma bool_discrete_counterexample_prop_p2a :
    let X := WithTopology Bool ⊥
    let f : X × X → ℝ≥0 := fun _ ↦ 0
    Nontrivial X ∧ T2Space X ∧ Continuous f ∧
      (∀ P : Set X, IsOpen P → P.Nonempty → P ≠ Set.univ →
        IsRoundMap (fun p : P × P ↦ f (p.1, p.2))) ∧
      ¬ IsRoundMap f ∧ ¬ IsRoundSpace X := by
  dsimp only
  have hnt : Nontrivial (WithTopology Bool ⊥) :=
    ⟨⟨WithTopology.toTopology ⊥ false, WithTopology.toTopology ⊥ true, fun h ↦ by
      have h' := congrArg WithTopology.ofTopology h
      simp at h'⟩⟩
  refine ⟨hnt, inferInstance, continuous_const, ?_, ?_, ?_⟩
  · intro P _ hPne hPuniv
    have hq : ∃ q : WithTopology Bool ⊥, q ∉ P := by
      by_contra h
      push Not at h
      exact hPuniv (Set.eq_univ_iff_forall.2 h)
    obtain ⟨q, hq⟩ := hq
    have hsub : Subsingleton P := by
      refine ⟨fun p₁ p₂ ↦ Subtype.ext ?_⟩
      apply (WithTopology.equiv Bool ⊥).injective
      have hp₁ : WithTopology.ofTopology p₁.1 ≠ WithTopology.ofTopology q :=
        fun h ↦ hq ((WithTopology.equiv Bool ⊥).injective h ▸ p₁.2)
      have hp₂ : WithTopology.ofTopology p₂.1 ≠ WithTopology.ofTopology q :=
        fun h ↦ hq ((WithTopology.equiv Bool ⊥).injective h ▸ p₂.2)
      change WithTopology.ofTopology p₁.1 = WithTopology.ofTopology p₂.1
      cases hb₁ : WithTopology.ofTopology p₁.1 <;>
        cases hb₂ : WithTopology.ofTopology p₂.1 <;>
        cases hbq : WithTopology.ofTopology q <;>
        simp_all
    refine isRoundMap_iff.2 ⟨continuous_const, fun U _ hUne hUuniv _ _ _ _ ↦ ?_⟩
    obtain ⟨u, hu⟩ := hUne
    exact False.elim (hUuniv (Set.eq_univ_iff_forall.2 fun z ↦ Subsingleton.elim z u ▸ hu))
  · have hopen : IsOpen ({WithTopology.toTopology ⊥ false} : Set (WithTopology Bool ⊥)) :=
      isOpen_discrete _
    exact not_isRoundMap_of_isOpen_singleton hopen _
  · have hopen : IsOpen ({WithTopology.toTopology ⊥ false} : Set (WithTopology Bool ⊥)) :=
      isOpen_discrete _
    exact not_isRoundSpace_of_isOpen_singleton hopen

/-- If `X` is a `T₁` space with at least three points and `f : X × X → ℝ≥0` is continuous such
that its restriction to every proper nonempty open subset `P ⊆ X` is round, then `f` is round
on `X`. -/
lemma isRoundMap_of_forall_proper_nonempty_isOpen
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (h3 : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {f : X × X → ℝ≥0} (hf : Continuous f)
    (hP : ∀ P : Set X, IsOpen P → P.Nonempty → P ≠ Set.univ →
      IsRoundMap (fun p : P × P ↦ f (p.1, p.2))) :
    IsRoundMap f := by
  refine isRoundMap_iff'.2 ⟨hf, fun U hU x hx y hy ↦ ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
  have hz_ex : ∃ z : X, z ≠ x ∧ z ≠ y := by
    by_cases hax : a = x
    · by_cases hby : b = y
      · exact ⟨c, hax ▸ hac.symm, hby ▸ hbc.symm⟩
      · exact ⟨b, hax ▸ hab.symm, hby⟩
    · by_cases hay : a = y
      · by_cases hbx : b = x
        · exact ⟨c, hbx ▸ hbc.symm, hay ▸ hac.symm⟩
        · exact ⟨b, hbx, hay ▸ hab.symm⟩
      · exact ⟨a, hax, hay⟩
  obtain ⟨z, hzx, hzy⟩ := hz_ex
  let P : Set X := ({z} : Set X)ᶜ
  have hPo : IsOpen P := isClosed_singleton.isOpen_compl
  have hPne : P.Nonempty := ⟨x, fun h ↦ hzx (mem_singleton_iff.1 h).symm⟩
  have hPuniv : P ≠ Set.univ := fun h ↦
    (Set.eq_univ_iff_forall.1 h z) (mem_singleton z)
  have hroundP := hP P hPo hPne hPuniv
  let U' : Set P := (Subtype.val : P → X) ⁻¹' U
  have hU'o : IsOpen U' := hU.preimage continuous_subtype_val
  have hxP : x ∈ P := fun h ↦ hzx (mem_singleton_iff.1 h).symm
  have hyP : y ∈ P := fun h ↦ hzy (mem_singleton_iff.1 h).symm
  obtain ⟨u', hu', hlt⟩ := hroundP.exists_lt hU'o (x := ⟨x, hxP⟩) (y := ⟨y, hyP⟩) hx hy
  exact ⟨u'.1, hu', hlt⟩

/-- On a `T₁` space with at least three points, a continuous map `f : X × X → ℝ≥0` is round if
and only if its restriction to every proper nonempty open subset is round. -/
lemma isRoundMap_iff_forall_proper_nonempty_isOpen
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (h3 : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {f : X × X → ℝ≥0} (hf : Continuous f) :
    IsRoundMap f ↔
      ∀ P : Set X, IsOpen P → P.Nonempty → P ≠ Set.univ →
        IsRoundMap (fun p : P × P ↦ f (p.1, p.2)) :=
  ⟨fun h _ hP _ _ ↦ h.restrict_isOpen hP, isRoundMap_of_forall_proper_nonempty_isOpen h3 hf⟩

/-- The restriction of a sleek map on `X` to any open subset `P ⊆ X` is a sleek map on `P`. -/
lemma IsSleekMap.restrict_isOpen {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : IsSleekMap f) {P : Set X} (hP : IsOpen P) :
    IsSleekMap (fun p : P × P ↦ f (p.1, p.2)) := by
  refine isSleekMap_iff'.2
    ⟨hf.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val),
      fun U' hU' x hx y hy ↦ ?_⟩
  rcases isOpen_induced_iff.1 hU' with ⟨Q, hQ, rfl⟩
  obtain ⟨u, ⟨huP, huQ⟩, hlt⟩ := hf.exists_gt (hP.inter hQ) ⟨x.2, hx⟩ ⟨y.2, hy⟩
  exact ⟨⟨u, huP⟩, huQ, hlt⟩

/-- Every open subset of a sleek space is a sleek space. -/
lemma isSleekSpace_isOpen {X : Type*} [TopologicalSpace X]
    (hX : IsSleekSpace X) {P : Set X} (hP : IsOpen P) : IsSleekSpace P := by
  obtain ⟨f, hf⟩ := isSleekSpace_iff.1 hX
  exact ⟨_, hf.restrict_isOpen hP⟩

/-- If `X` is a `T₁` space with at least two points and `f : X × X → ℝ≥0` is continuous such that
its restriction to every proper nonempty open subset `P ⊆ X` is sleek, then `f` is sleek on
`X`. -/
lemma isSleekMap_of_forall_proper_nonempty_isOpen
    {X : Type*} [TopologicalSpace X] [Nontrivial X] [T1Space X]
    {f : X × X → ℝ≥0} (hf : Continuous f)
    (hP : ∀ P : Set X, IsOpen P → P.Nonempty → P ≠ Set.univ →
      IsSleekMap (fun p : P × P ↦ f (p.1, p.2))) :
    IsSleekMap f := by
  refine isSleekMap_iff'.2 ⟨hf, fun U hU x hx y hy ↦ ?_⟩
  by_cases hz_ex : ∃ z : X, z ≠ x ∧ z ≠ y
  · obtain ⟨z, hzx, hzy⟩ := hz_ex
    let P : Set X := ({z} : Set X)ᶜ
    have hPo : IsOpen P := isClosed_singleton.isOpen_compl
    have hPne : P.Nonempty := ⟨x, fun h ↦ hzx (mem_singleton_iff.1 h).symm⟩
    have hPuniv : P ≠ Set.univ := fun h ↦
      (Set.eq_univ_iff_forall.1 h z) (mem_singleton z)
    have hsleekP := hP P hPo hPne hPuniv
    let U' : Set P := (Subtype.val : P → X) ⁻¹' U
    have hU'o : IsOpen U' := hU.preimage continuous_subtype_val
    have hxP : x ∈ P := fun h ↦ hzx (mem_singleton_iff.1 h).symm
    have hyP : y ∈ P := fun h ↦ hzy (mem_singleton_iff.1 h).symm
    obtain ⟨u', hu', hlt⟩ := hsleekP.exists_gt hU'o (x := ⟨x, hxP⟩) (y := ⟨y, hyP⟩) hx hy
    exact ⟨u'.1, hu', hlt⟩
  · push Not at hz_ex
    obtain ⟨z, hzx⟩ := exists_ne x
    let P : Set X := ({z} : Set X)ᶜ
    have hPo : IsOpen P := isClosed_singleton.isOpen_compl
    have hPne : P.Nonempty := ⟨x, fun h ↦ hzx (mem_singleton_iff.1 h).symm⟩
    have hPuniv : P ≠ Set.univ := fun h ↦
      (Set.eq_univ_iff_forall.1 h z) (mem_singleton z)
    have hsleekP := hP P hPo hPne hPuniv
    have hxP : x ∈ P := fun h ↦ hzx (mem_singleton_iff.1 h).symm
    obtain ⟨u', -, hlt⟩ :=
      hsleekP.exists_gt isOpen_univ (Set.mem_univ (⟨x, hxP⟩ : P)) (Set.mem_univ ⟨x, hxP⟩)
    have hu'x : u'.1 = x := by
      by_contra hux
      exact u'.2 (mem_singleton_iff.2 ((hz_ex u'.1 hux).trans (hz_ex z hzx).symm))
    rw [hu'x] at hlt
    exact False.elim (lt_irrefl _ hlt)

/-- On a `T₁` space with at least two points, a continuous map `f : X × X → ℝ≥0` is sleek if and
only if its restriction to every proper nonempty open subset is sleek. -/
lemma isSleekMap_iff_forall_proper_nonempty_isOpen
    {X : Type*} [TopologicalSpace X] [Nontrivial X] [T1Space X]
    {f : X × X → ℝ≥0} (hf : Continuous f) :
    IsSleekMap f ↔
      ∀ P : Set X, IsOpen P → P.Nonempty → P ≠ Set.univ →
        IsSleekMap (fun p : P × P ↦ f (p.1, p.2)) :=
  ⟨fun h _ hP _ _ ↦ h.restrict_isOpen hP, isSleekMap_of_forall_proper_nonempty_isOpen hf⟩

/-- The restriction of a round map on `X` to a dense subset `Y ⊆ X` is a round map on `Y`. -/
lemma IsRoundMap.restrict_dense {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : IsRoundMap f) {Y : Set X} (hY : Dense Y) :
    IsRoundMap (fun p : Y × Y ↦ f (p.1, p.2)) := by
  refine isRoundMap_iff'.2
    ⟨hf.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val),
      fun U' hU' x hx y hy ↦ ?_⟩
  rcases isOpen_induced_iff.1 hU' with ⟨O, hO, rfl⟩
  obtain ⟨z, hzO, hfz⟩ := hf.exists_lt hO hx hy
  have hcont : Continuous (fun w : X ↦ f (x, w)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hVo : IsOpen (O ∩ (fun w : X ↦ f (x, w)) ⁻¹' Set.Iio (f (x, y))) :=
    hO.inter (isOpen_Iio.preimage hcont)
  obtain ⟨u, huY, huO, hfu⟩ := hY.exists_mem_open hVo ⟨z, hzO, hfz⟩
  exact ⟨⟨u, huY⟩, huO, hfu⟩

/-- The restriction of a sleek map on `X` to a dense subset `Y ⊆ X` is a sleek map on `Y`. -/
lemma IsSleekMap.restrict_dense {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : IsSleekMap f) {Y : Set X} (hY : Dense Y) :
    IsSleekMap (fun p : Y × Y ↦ f (p.1, p.2)) := by
  refine isSleekMap_iff'.2
    ⟨hf.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val),
      fun U' hU' x hx y hy ↦ ?_⟩
  rcases isOpen_induced_iff.1 hU' with ⟨O, hO, rfl⟩
  obtain ⟨z, hzO, hfz⟩ := hf.exists_gt hO hx hy
  have hcont : Continuous (fun w : X ↦ f (x, w)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hVo : IsOpen (O ∩ (fun w : X ↦ f (x, w)) ⁻¹' Set.Ioi (f (x, y))) :=
    hO.inter (isOpen_Ioi.preimage hcont)
  obtain ⟨u, huY, huO, hfu⟩ := hY.exists_mem_open hVo ⟨z, hzO, hfz⟩
  exact ⟨⟨u, huY⟩, huO, hfu⟩

/-- Every dense subspace of a round space is a round space. -/
lemma isRoundSpace_of_dense {X : Type*} [TopologicalSpace X]
    (hX : IsRoundSpace X) {Y : Set X} (hY : Dense Y) : IsRoundSpace Y := by
  obtain ⟨f, hf⟩ := isRoundSpace_iff.1 hX
  exact ⟨_, hf.restrict_dense hY⟩

/-- Every dense subspace of a sleek space is a sleek space. -/
lemma isSleekSpace_of_dense {X : Type*} [TopologicalSpace X]
    (hX : IsSleekSpace X) {Y : Set X} (hY : Dense Y) : IsSleekSpace Y := by
  obtain ⟨f, hf⟩ := isSleekSpace_iff.1 hX
  exact ⟨_, hf.restrict_dense hY⟩

end Papers.arxiv_2210_15311
