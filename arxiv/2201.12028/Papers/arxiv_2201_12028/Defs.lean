module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028v1, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DpColoring.Basic

/-!
# Core Definitions and Reusable API for Strongly Extendable DP-Colorings

Core definitions and algebraic API for cut separations, partial DP-colorings, augmentations,
strongly extendable partial colorings, subcover cross-neighbor deletion, cut-reduction sizes, and
reducible configurations, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.IsCutSeparation`: vertex cut separation of `G` into `V₁` and `V₂`
  along `X`.
* `Papers.arxiv_2201_12028.IsPartialColoring`, `Papers.arxiv_2201_12028.IsAugmentation`,
  `Papers.arxiv_2201_12028.IsStronglyExtendableColoring`,
  `Papers.arxiv_2201_12028.StronglyExtendable`: partial colorings, augmentations, and strongly
  extendable partial colorings along with `induce`, `mapEquiv`, and `comapIso` transfer APIs.
* `Papers.arxiv_2201_12028.crossBlockSet`,
  `Papers.arxiv_2201_12028.card_subcover_crossBlockSet_ge`,
  `Papers.arxiv_2201_12028.not_adj_of_mem_subcover_crossBlockSet`,
  `Papers.arxiv_2201_12028.isVertexColoring_of_subcover_crossBlockSet_induce`: subcover
  cross-neighbor deletion API.
* `Papers.arxiv_2201_12028.cutReducedListSize`,
  `Papers.arxiv_2201_12028.cutReducedTargetSize`,
  `Papers.arxiv_2201_12028.reducedListSize`, `Papers.arxiv_2201_12028.IsReducible`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_of_isReducible`: cut-reduction functions and
  reducible configurations.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Cut separations: Section 2, lines 229–230.
* Augmentations and strongly extendable partial colorings: Definitions 2.1 and 2.2.
* Cut-reduction size functions for Lemma 2.3 (`lem-BB`).
* Reducible configurations: Definition 4.1 and the reduction step of Lemma 4.2 (`reducibility`).

## Formalization Notes

None.
-/

universe u v w

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### Cut Separations -/

section CutSeparation

variable {V : Type*} {G : SimpleGraph V} {X V₁ V₂ : Set V}

/-- A vertex cut separation of `G` into `V₁` and `V₂` along `X`: `V₁ ∪ V₂ = univ`,
`V₁ ∩ V₂ = X`, and every edge of `G` has both endpoints in `V₁` or both in `V₂`. -/
def IsCutSeparation (G : SimpleGraph V) (X V₁ V₂ : Set V) : Prop :=
  V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = X ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂)

@[simp] theorem isCutSeparation_iff :
    IsCutSeparation G X V₁ V₂ ↔
      V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = X ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂) := Iff.rfl

theorem isCutSeparation_def (G : SimpleGraph V) (X V₁ V₂ : Set V) :
    IsCutSeparation G X V₁ V₂ =
      (V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = X ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂)) :=
  propext isCutSeparation_iff

theorem IsCutSeparation.union_eq (h : IsCutSeparation G X V₁ V₂) : V₁ ∪ V₂ = Set.univ := h.1
theorem IsCutSeparation.inter_eq (h : IsCutSeparation G X V₁ V₂) : V₁ ∩ V₂ = X := h.2.1
theorem IsCutSeparation.adj_mem_or_mem (h : IsCutSeparation G X V₁ V₂) {u v : V}
    (huv : G.Adj u v) : (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂) := h.2.2 huv
theorem IsCutSeparation.subset_left (h : IsCutSeparation G X V₁ V₂) : X ⊆ V₁ :=
  h.inter_eq ▸ Set.inter_subset_left
theorem IsCutSeparation.subset_right (h : IsCutSeparation G X V₁ V₂) : X ⊆ V₂ :=
  h.inter_eq ▸ Set.inter_subset_right
theorem IsCutSeparation.mem_or_mem (h : IsCutSeparation G X V₁ V₂) (v : V) :
    v ∈ V₁ ∨ v ∈ V₂ := by rw [← Set.mem_union, h.1]; trivial
theorem IsCutSeparation.mem_left_of_notMem_right (h : IsCutSeparation G X V₁ V₂) {v : V}
    (hv : v ∉ V₂) : v ∈ V₁ := (h.mem_or_mem v).resolve_right hv
theorem IsCutSeparation.mem_right_of_notMem_left (h : IsCutSeparation G X V₁ V₂) {v : V}
    (hv : v ∉ V₁) : v ∈ V₂ := (h.mem_or_mem v).resolve_left hv
theorem IsCutSeparation.mem_inter_of_mem (h : IsCutSeparation G X V₁ V₂) {v : V}
    (hv₁ : v ∈ V₁) (hv₂ : v ∈ V₂) : v ∈ X := h.2.1 ▸ ⟨hv₁, hv₂⟩

/-- Symmetry of a cut separation in its two sides `V₁` and `V₂`. -/
theorem IsCutSeparation.symm (h : IsCutSeparation G X V₁ V₂) : IsCutSeparation G X V₂ V₁ :=
  ⟨Set.union_comm V₁ V₂ ▸ h.1, Set.inter_comm V₁ V₂ ▸ h.2.1, fun _ _ huv ↦ (h.2.2 huv).symm⟩

theorem IsCutSeparation.symm_iff :
    IsCutSeparation G X V₁ V₂ ↔ IsCutSeparation G X V₂ V₁ :=
  ⟨IsCutSeparation.symm, IsCutSeparation.symm⟩

theorem IsCutSeparation.sdiff_left_eq (h : IsCutSeparation G X V₁ V₂) : V₁ \ X = V₁ \ V₂ := by
  ext v
  exact ⟨fun ⟨hv₁, hvX⟩ ↦ ⟨hv₁, fun hv₂ ↦ hvX (h.mem_inter_of_mem hv₁ hv₂)⟩,
    fun ⟨hv₁, hv₂⟩ ↦ ⟨hv₁, fun hvX ↦ hv₂ (h.subset_right hvX)⟩⟩

theorem IsCutSeparation.sdiff_right_eq (h : IsCutSeparation G X V₁ V₂) : V₂ \ X = V₂ \ V₁ :=
  h.symm.sdiff_left_eq

theorem IsCutSeparation.compl_left_eq (h : IsCutSeparation G X V₁ V₂) : V₁ᶜ = V₂ \ X := by
  ext v
  exact ⟨fun hv₁ ↦ ⟨h.mem_right_of_notMem_left hv₁, fun hvX ↦ hv₁ (h.subset_left hvX)⟩,
    fun ⟨hv₂, hvX⟩ hv₁ ↦ hvX (h.mem_inter_of_mem hv₁ hv₂)⟩

theorem IsCutSeparation.compl_right_eq (h : IsCutSeparation G X V₁ V₂) : V₂ᶜ = V₁ \ X :=
  h.symm.compl_left_eq

/-- No edge of `G` connects `V₁ \ X` to `V₂ \ X`. -/
theorem IsCutSeparation.not_adj_sdiff (h : IsCutSeparation G X V₁ V₂) {u v : V}
    (hu : u ∈ V₁ \ X) (hv : v ∈ V₂ \ X) : ¬ G.Adj u v := by
  intro huv
  rcases h.2.2 huv with ⟨_, hv₁⟩ | ⟨hu₂, _⟩
  · exact hv.2 (h.mem_inter_of_mem hv₁ hv.1)
  · exact hu.2 (h.mem_inter_of_mem hu.1 hu₂)

/-- Construct a cut separation from union, intersection, and absence of edges between
`V₁ \ X` and `V₂ \ X`. -/
theorem IsCutSeparation.of_not_adj_sdiff (hU : V₁ ∪ V₂ = Set.univ) (hI : V₁ ∩ V₂ = X)
    (hadj : ∀ ⦃u v : V⦄, u ∈ V₁ \ X → v ∈ V₂ \ X → ¬ G.Adj u v) :
    IsCutSeparation G X V₁ V₂ := by
  refine ⟨hU, hI, fun u v huv ↦ ?_⟩
  have hu : u ∈ V₁ ∪ V₂ := hU ▸ Set.mem_univ u
  have hv : v ∈ V₁ ∪ V₂ := hU ▸ Set.mem_univ v
  rcases hu with hu₁ | hu₂ <;> rcases hv with hv₁ | hv₂
  · exact Or.inl ⟨hu₁, hv₁⟩
  · by_cases hu₂ : u ∈ V₂
    · exact Or.inr ⟨hu₂, hv₂⟩
    · by_cases hv₁ : v ∈ V₁
      · exact Or.inl ⟨hu₁, hv₁⟩
      · exact absurd huv (hadj ⟨hu₁, fun hX ↦ hu₂ (hI ▸ hX).2⟩ ⟨hv₂, fun hX ↦ hv₁ (hI ▸ hX).1⟩)
  · by_cases hu₁ : u ∈ V₁
    · exact Or.inl ⟨hu₁, hv₁⟩
    · by_cases hv₂ : v ∈ V₂
      · exact Or.inr ⟨hu₂, hv₂⟩
      · exact absurd huv.symm
          (hadj ⟨hv₁, fun hX ↦ hv₂ (hI ▸ hX).2⟩ ⟨hu₂, fun hX ↦ hu₁ (hI ▸ hX).1⟩)
  · exact Or.inr ⟨hu₂, hv₂⟩

end CutSeparation

/-! ### Partial Colorings, Induced Transfers, and Augmentations -/

section PartialColoring

variable {V V' C D : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A partial `(ℋ, g)`-coloring on a vertex subset `X : Set V`, assigning a `g v`-subset of
`ℋ.list v` to each `v ∈ X` with no cross-edges over edges of `G` inside `X`, and `∅` outside
`X`. -/
def IsPartialColoring (ℋ : DpCover G C) (X : Set V) (g : V → ℕ) (φ : V → Finset C) : Prop :=
  (∀ v, φ v ⊆ ℋ.list v) ∧ (∀ v ∈ X, (φ v).card = g v) ∧ (∀ v ∉ X, φ v = ∅) ∧
    ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.Adj u v → ∀ x ∈ φ u, ∀ y ∈ φ v, ¬ ℋ.graph.Adj x y

@[simp] theorem isPartialColoring_iff {ℋ : DpCover G C} {X : Set V} {g : V → ℕ}
    {φ : V → Finset C} :
    IsPartialColoring ℋ X g φ ↔
      (∀ v, φ v ⊆ ℋ.list v) ∧ (∀ v ∈ X, (φ v).card = g v) ∧ (∀ v ∉ X, φ v = ∅) ∧
        ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.Adj u v →
          ∀ x ∈ φ u, ∀ y ∈ φ v, ¬ ℋ.graph.Adj x y := Iff.rfl

theorem isPartialColoring_def (ℋ : DpCover G C) (X : Set V) (g : V → ℕ) (φ : V → Finset C) :
    IsPartialColoring ℋ X g φ =
      ((∀ v, φ v ⊆ ℋ.list v) ∧ (∀ v ∈ X, (φ v).card = g v) ∧ (∀ v ∉ X, φ v = ∅) ∧
        ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.Adj u v →
          ∀ x ∈ φ u, ∀ y ∈ φ v, ¬ ℋ.graph.Adj x y) :=
  propext isPartialColoring_iff

theorem IsPartialColoring.subset {ℋ : DpCover G C} {X : Set V} {g : V → ℕ} {φ : V → Finset C}
    (h : IsPartialColoring ℋ X g φ) (v : V) : φ v ⊆ ℋ.list v := h.1 v
theorem IsPartialColoring.card_eq {ℋ : DpCover G C} {X : Set V} {g : V → ℕ} {φ : V → Finset C}
    (h : IsPartialColoring ℋ X g φ) {v : V} (hv : v ∈ X) : (φ v).card = g v := h.2.1 v hv
theorem IsPartialColoring.eq_empty_of_notMem {ℋ : DpCover G C} {X : Set V} {g : V → ℕ}
    {φ : V → Finset C} (h : IsPartialColoring ℋ X g φ) {v : V} (hv : v ∉ X) : φ v = ∅ :=
  h.2.2.1 v hv
theorem IsPartialColoring.not_adj {ℋ : DpCover G C} {X : Set V} {g : V → ℕ} {φ : V → Finset C}
    (h : IsPartialColoring ℋ X g φ) {u v : V} (hu : u ∈ X) (hv : v ∈ X) (huv : G.Adj u v)
    {x y : C} (hx : x ∈ φ u) (hy : y ∈ φ v) : ¬ ℋ.graph.Adj x y :=
  h.2.2.2 hu hv huv x hx y hy

/-- Any two adjacent vertices of `G` receive non-adjacent colors in a partial coloring. -/
theorem IsPartialColoring.not_adj_all {ℋ : DpCover G C} {X : Set V} {g : V → ℕ} {φ : V → Finset C}
    (h : IsPartialColoring ℋ X g φ) {u v : V} (huv : G.Adj u v) {x y : C}
    (hx : x ∈ φ u) (hy : y ∈ φ v) : ¬ ℋ.graph.Adj x y := by
  by_cases hu : u ∈ X
  · by_cases hv : v ∈ X
    · exact h.not_adj hu hv huv hx hy
    · simp [h.eq_empty_of_notMem hv] at hy
  · simp [h.eq_empty_of_notMem hu] at hx

theorem isPartialColoring_univ_iff {ℋ : DpCover G C} {g : V → ℕ} {φ : V → Finset C} :
    IsPartialColoring ℋ Set.univ g φ ↔ ℋ.IsVertexColoring g φ := by
  simp [DpCover.isVertexColoring_iff]
theorem IsPartialColoring.toIsVertexColoring {ℋ : DpCover G C} {g : V → ℕ} {φ : V → Finset C}
    (h : IsPartialColoring ℋ Set.univ g φ) : ℋ.IsVertexColoring g φ :=
  isPartialColoring_univ_iff.mp h

/-- Restrict a vertex coloring `ψ` of `ℋ` to a partial coloring on `X`. -/
theorem IsPartialColoring.of_isVertexColoring {ℋ : DpCover G C} (X : Set V)
    [DecidablePred (· ∈ X)] {g : V → ℕ} {ψ : V → Finset C} (hψ : ℋ.IsVertexColoring g ψ) :
    IsPartialColoring ℋ X g (fun v ↦ if v ∈ X then ψ v else ∅) := by
  refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun u v hu hv huv x hx y hy ↦ ?_⟩
  · dsimp only; split_ifs <;> [exact hψ.1 v; exact Finset.empty_subset _]
  · simp [hv, hψ.2.1 v]
  · simp [hv]
  · simp only [hu, hv, ↓reduceIte] at hx hy; exact hψ.2.2 huv x hx y hy

theorem IsPartialColoring.empty (ℋ : DpCover G C) (g : V → ℕ) :
    IsPartialColoring ℋ ∅ g (fun _ ↦ ∅) := by simp

/-- Restrict a partial coloring on `X` to a subset `X' ⊆ X`. -/
theorem IsPartialColoring.mono_subset {ℋ : DpCover G C} {X X' : Set V}
    [DecidablePred (· ∈ X')] {g : V → ℕ} {φ : V → Finset C} (hXX' : X' ⊆ X)
    (hφ : IsPartialColoring ℋ X g φ) :
    IsPartialColoring ℋ X' g (fun v ↦ if v ∈ X' then φ v else ∅) := by
  refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun u v hu hv huv x hx y hy ↦ ?_⟩
  · dsimp only; split_ifs <;> [exact hφ.subset v; exact Finset.empty_subset _]
  · simp [hv, hφ.card_eq (hXX' hv)]
  · simp [hv]
  · simp only [hu, hv, ↓reduceIte] at hx hy; exact hφ.not_adj (hXX' hu) (hXX' hv) huv hx hy

/-- Combine partial colorings on the two sides of a cut separation that agree on `X`. -/
theorem IsCutSeparation.isVertexColoring_of_partial {X V₁ V₂ : Set V}
    [DecidablePred (· ∈ V₁)] (hsep : IsCutSeparation G X V₁ V₂) {ℋ : DpCover G C}
    {g : V → ℕ} {ψ₁ ψ₂ : V → Finset C} (h₁ : IsPartialColoring ℋ V₁ g ψ₁)
    (h₂ : IsPartialColoring ℋ V₂ g ψ₂) (hagree : ∀ v ∈ X, ψ₁ v = ψ₂ v) :
    ℋ.IsVertexColoring g (fun v ↦ if v ∈ V₁ then ψ₁ v else ψ₂ v) := by
  refine DpCover.isVertexColoring_iff.mpr ⟨fun v ↦ ?_, fun v ↦ ?_, fun u v huv x hx y hy ↦ ?_⟩
  · split_ifs <;> [exact h₁.subset v; exact h₂.subset v]
  · by_cases hv₁ : v ∈ V₁
    · simp [hv₁, h₁.card_eq hv₁]
    · simp [hv₁, h₂.card_eq (hsep.mem_right_of_notMem_left hv₁)]
  · rcases hsep.adj_mem_or_mem huv with ⟨hu₁, hv₁⟩ | ⟨hu₂, hv₂⟩
    · simp only [hu₁, hv₁, ↓reduceIte] at hx hy; exact h₁.not_adj hu₁ hv₁ huv hx hy
    · have hx' : x ∈ ψ₂ u := by
        by_cases hu₁ : u ∈ V₁
        · simp only [hu₁, ↓reduceIte] at hx
          rwa [← hagree u (hsep.mem_inter_of_mem hu₁ hu₂)]
        · simpa [hu₁] using hx
      have hy' : y ∈ ψ₂ v := by
        by_cases hv₁ : v ∈ V₁
        · simp only [hv₁, ↓reduceIte] at hy
          rwa [← hagree v (hsep.mem_inter_of_mem hv₁ hv₂)]
        · simpa [hv₁] using hy
      exact h₂.not_adj hu₂ hv₂ huv hx' hy'

private lemma mapEquiv_symm_eq (ℋ : DpCover G C) (e : C ≃ D) :
    (ℋ.mapEquiv e).mapEquiv e.symm = ℋ := by
  ext x y <;> simp [DpCover.mapEquiv_graph, DpCover.mapEquiv_list]

private lemma comapIso_symm_eq (e : G' ≃g G) (ℋ : DpCover G C) :
    (ℋ.comapIso e).comapIso e.symm = ℋ := by
  ext x y <;> simp [DpCover.comapIso_graph, DpCover.comapIso_list]

private lemma comapIso_symm_symm_eq (e : G' ≃g G) (ℋ : DpCover G' C) :
    (ℋ.comapIso e.symm).comapIso e = ℋ := by
  ext x y <;> simp [DpCover.comapIso_graph, DpCover.comapIso_list]

/-- Transport a partial coloring along a color-set equivalence `e : C ≃ D`. -/
theorem IsPartialColoring.mapEquiv {ℋ : DpCover G C} {X : Set V} {g : V → ℕ}
    {φ : V → Finset C} (e : C ≃ D) (hφ : IsPartialColoring ℋ X g φ) :
    IsPartialColoring (ℋ.mapEquiv e) X g (fun v ↦ (φ v).map e.toEmbedding) := by
  refine ⟨fun v y hy ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun u v hu hv huv x hx y hy ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hy
    exact DpCover.mem_mapEquiv_list_iff.mpr (by simpa using hφ.subset v hc)
  · rw [Finset.card_map, hφ.card_eq hv]
  · simp [hφ.eq_empty_of_notMem hv]
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    simpa only [DpCover.mapEquiv_adj, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
      hφ.not_adj hu hv huv hx' hy'

theorem isPartialColoring_mapEquiv_iff {ℋ : DpCover G C} {X : Set V} {g : V → ℕ}
    {φ : V → Finset C} (e : C ≃ D) :
    IsPartialColoring (ℋ.mapEquiv e) X g (fun v ↦ (φ v).map e.toEmbedding) ↔
      IsPartialColoring ℋ X g φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  have hφ' : (fun v ↦ ((φ v).map e.toEmbedding).map e.symm.toEmbedding) = φ := by ext v c; simp
  simpa only [mapEquiv_symm_eq, hφ'] using h.mapEquiv e.symm

/-- Pull back a partial coloring along a graph isomorphism `e : G' ≃g G`. -/
theorem IsPartialColoring.comapIso (e : G' ≃g G) {ℋ : DpCover G C} {X : Set V} {g : V → ℕ}
    {φ : V → Finset C} (hφ : IsPartialColoring ℋ X g φ) :
    IsPartialColoring (ℋ.comapIso e) (e ⁻¹' X) (g ∘ e) (φ ∘ e) :=
  ⟨fun v' ↦ hφ.subset (e v'), fun _ hv' ↦ hφ.card_eq hv', fun _ hv' ↦ hφ.eq_empty_of_notMem hv',
    fun _ _ hu' hv' huv _ hx _ hy ↦ hφ.not_adj hu' hv' (e.map_adj_iff.mpr huv) hx hy⟩

theorem isPartialColoring_comapIso_iff (e : G' ≃g G) {ℋ : DpCover G C} {X : Set V} {g : V → ℕ}
    {φ : V → Finset C} :
    IsPartialColoring (ℋ.comapIso e) (e ⁻¹' X) (g ∘ e) (φ ∘ e) ↔
      IsPartialColoring ℋ X g φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comapIso e⟩
  have hpre : e.symm ⁻¹' (e ⁻¹' X) = X := by ext v; simp
  have hg : (g ∘ e) ∘ e.symm = g := by ext v; simp
  have hφ : (φ ∘ e) ∘ e.symm = φ := by ext v; simp
  simpa only [comapIso_symm_eq, hpre, hg, hφ] using h.comapIso e.symm

/-- Restrict a color assignment `φ : V → Finset C` to `S : Set V` for `ℋ.induce S`. -/
noncomputable def toInduceColoring (ℋ : DpCover G C) (S : Set V) (φ : V → Finset C)
    (u : S) : Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w} := by
  classical exact (φ u.1).subtype (fun c ↦ ∃ w ∈ S, c ∈ ℋ.list w)

@[simp] theorem mem_toInduceColoring_iff {ℋ : DpCover G C} {S : Set V} {φ : V → Finset C}
    {u : S} {x : {c : C // ∃ w ∈ S, c ∈ ℋ.list w}} :
    x ∈ toInduceColoring ℋ S φ u ↔ x.1 ∈ φ u.1 := by
  classical
  change x ∈ (φ u.1).subtype (fun c ↦ ∃ w ∈ S, c ∈ ℋ.list w) ↔ x.1 ∈ φ u.1
  exact Finset.mem_subtype

theorem toInduceColoring_def (ℋ : DpCover G C) (S : Set V)
    [DecidablePred (fun c : C ↦ ∃ w ∈ S, c ∈ ℋ.list w)] (φ : V → Finset C) (u : S) :
    toInduceColoring ℋ S φ u = (φ u.1).subtype (fun c ↦ ∃ w ∈ S, c ∈ ℋ.list w) := by
  ext x; simp [Finset.mem_subtype]

/-- Lift a color assignment on `S` for `ℋ.induce S` to `V → Finset C`, assigning `∅` outside
`S`. -/
noncomputable def ofInduceColoring (ℋ : DpCover G C) (S : Set V)
    (ψ : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}) (v : V) : Finset C := by
  classical exact if hv : v ∈ S then (ψ ⟨v, hv⟩).map ⟨Subtype.val, Subtype.val_injective⟩ else ∅

@[simp] theorem ofInduceColoring_of_mem {ℋ : DpCover G C} {S : Set V}
    {ψ : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}} {v : V} (hv : v ∈ S) :
    ofInduceColoring ℋ S ψ v = (ψ ⟨v, hv⟩).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical simp [ofInduceColoring, hv]

@[simp] theorem ofInduceColoring_of_notMem {ℋ : DpCover G C} {S : Set V}
    {ψ : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}} {v : V} (hv : v ∉ S) :
    ofInduceColoring ℋ S ψ v = ∅ := by
  classical simp [ofInduceColoring, hv]

theorem ofInduceColoring_def (ℋ : DpCover G C) (S : Set V) [DecidablePred (· ∈ S)]
    (ψ : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}) (v : V) :
    ofInduceColoring ℋ S ψ v =
      if hv : v ∈ S then (ψ ⟨v, hv⟩).map ⟨Subtype.val, Subtype.val_injective⟩ else ∅ := by
  by_cases hv : v ∈ S <;> simp [hv]

@[simp] theorem toInduceColoring_ofInduceColoring (ℋ : DpCover G C) (S : Set V)
    (ψ : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}) :
    toInduceColoring ℋ S (ofInduceColoring ℋ S ψ) = ψ := by ext u x; simp [u.2]

theorem ofInduceColoring_toInduceColoring_of_mem {ℋ : DpCover G C} {S : Set V}
    {φ : V → Finset C} {v : V} (hv : v ∈ S) (hsub : φ v ⊆ ℋ.list v) :
    ofInduceColoring ℋ S (toInduceColoring ℋ S φ) v = φ v := by
  ext c
  simp only [ofInduceColoring_of_mem hv, Finset.mem_map, Function.Embedding.coeFn_mk,
    mem_toInduceColoring_iff]
  exact ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha, fun hc ↦ ⟨⟨c, v, hv, hsub hc⟩, hc, rfl⟩⟩

theorem card_toInduceColoring {ℋ : DpCover G C} {S : Set V} {φ : V → Finset C} {u : S}
    (hsub : φ u.1 ⊆ ℋ.list u.1) : (toInduceColoring ℋ S φ u).card = (φ u.1).card :=
  Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ mem_toInduceColoring_iff.mp hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ⟨⟨c, u.1, u.2, hsub hc⟩, mem_toInduceColoring_iff.mpr hc, rfl⟩)

theorem card_ofInduceColoring_of_mem {ℋ : DpCover G C} {S : Set V}
    {ψ : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}} {v : V} (hv : v ∈ S) :
    (ofInduceColoring ℋ S ψ v).card = (ψ ⟨v, hv⟩).card := by simp [hv]

/-- Transfer a partial coloring on `X` from `ℋ` to `ℋ.induce S`. -/
theorem IsPartialColoring.toInduce {ℋ : DpCover G C} {X S : Set V} {g : V → ℕ}
    {φ : V → Finset C} (hφ : IsPartialColoring ℋ X g φ) :
    IsPartialColoring (ℋ.induce S) (Subtype.val ⁻¹' X) (fun u : S ↦ g u.1)
      (toInduceColoring ℋ S φ) := by
  refine ⟨fun u x hx ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u v hu hv huv x hx y hy ↦ ?_⟩
  · exact DpCover.mem_induce_list_iff.mpr (hφ.subset u.1 (mem_toInduceColoring_iff.mp hx))
  · rw [card_toInduceColoring (hφ.subset u.1), hφ.card_eq hu]
  · ext x; simp [hφ.eq_empty_of_notMem hu]
  · exact hφ.not_adj hu hv huv (mem_toInduceColoring_iff.mp hx) (mem_toInduceColoring_iff.mp hy)

/-- Lift a partial coloring on `Subtype.val ⁻¹' X` for `ℋ.induce S` back to `ℋ` on `X ⊆ S`. -/
theorem IsPartialColoring.ofInduce {ℋ : DpCover G C} {X S : Set V} {g : V → ℕ}
    {ψ : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}} (hXS : X ⊆ S)
    (hψ : IsPartialColoring (ℋ.induce S) (Subtype.val ⁻¹' X) (fun u : S ↦ g u.1) ψ) :
    IsPartialColoring ℋ X g (ofInduceColoring ℋ S ψ) := by
  refine ⟨fun v c hc ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun u v hu hv huv x hx y hy ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simp only [ofInduceColoring_of_mem hv, Finset.mem_map, Function.Embedding.coeFn_mk] at hc
      obtain ⟨y, hy, rfl⟩ := hc
      exact DpCover.mem_induce_list_iff.mp (hψ.subset ⟨v, hv⟩ hy)
    · simp [hv] at hc
  · rw [card_ofInduceColoring_of_mem (hXS hv), hψ.card_eq hv]
  · by_cases hvS : v ∈ S
    · rw [ofInduceColoring_of_mem hvS, hψ.eq_empty_of_notMem (v := ⟨v, hvS⟩) hv, Finset.map_empty]
    · simp [hvS]
  · simp only [ofInduceColoring_of_mem (hXS hu), ofInduceColoring_of_mem (hXS hv), Finset.mem_map,
      Function.Embedding.coeFn_mk] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    exact hψ.not_adj (u := ⟨u, hXS hu⟩) (v := ⟨v, hXS hv⟩) hu hv huv hx' hy'

/-- Lift a vertex coloring of `ℋ.induce S` to a partial coloring of `ℋ` on `S`. -/
theorem IsPartialColoring.of_induce_isVertexColoring {ℋ : DpCover G C} {S : Set V}
    {g : V → ℕ} {ψ : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}}
    (hψ : (ℋ.induce S).IsVertexColoring (fun u : S ↦ g u.1) ψ) :
    IsPartialColoring ℋ S g (ofInduceColoring ℋ S ψ) :=
  IsPartialColoring.ofInduce Set.Subset.rfl (by
    have hpre : (Subtype.val ⁻¹' S : Set S) = Set.univ := by ext u; simp
    rw [hpre, isPartialColoring_univ_iff]; exact hψ)

/-- Restrict a partial coloring of `ℋ` on `S` to a vertex coloring of `ℋ.induce S`. -/
theorem IsPartialColoring.to_induce_isVertexColoring {ℋ : DpCover G C} {S : Set V}
    {g : V → ℕ} {φ : V → Finset C} (hφ : IsPartialColoring ℋ S g φ) :
    (ℋ.induce S).IsVertexColoring (fun u : S ↦ g u.1) (toInduceColoring ℋ S φ) := by
  have hpre : (Subtype.val ⁻¹' S : Set S) = Set.univ := by ext u; simp
  exact isPartialColoring_univ_iff.mp (hpre ▸ hφ.toInduce)

/-- `φ'` is an `h'`-augmentation of `φ` on `X` if `φ'` is a partial `(ℋ, h')`-coloring on `X`
containing `φ v` at every `v ∈ X`. -/
def IsAugmentation (ℋ : DpCover G C) (X : Set V) (h' : V → ℕ) (φ φ' : V → Finset C) : Prop :=
  IsPartialColoring ℋ X h' φ' ∧ ∀ v ∈ X, φ v ⊆ φ' v

@[simp] theorem isAugmentation_iff {ℋ : DpCover G C} {X : Set V} {h' : V → ℕ}
    {φ φ' : V → Finset C} :
    IsAugmentation ℋ X h' φ φ' ↔ IsPartialColoring ℋ X h' φ' ∧ ∀ v ∈ X, φ v ⊆ φ' v := Iff.rfl

theorem isAugmentation_def (ℋ : DpCover G C) (X : Set V) (h' : V → ℕ) (φ φ' : V → Finset C) :
    IsAugmentation ℋ X h' φ φ' = (IsPartialColoring ℋ X h' φ' ∧ ∀ v ∈ X, φ v ⊆ φ' v) :=
  propext isAugmentation_iff

theorem IsAugmentation.partialColoring {ℋ : DpCover G C} {X : Set V} {h' : V → ℕ}
    {φ φ' : V → Finset C} (h : IsAugmentation ℋ X h' φ φ') : IsPartialColoring ℋ X h' φ' := h.1
theorem IsAugmentation.subset {ℋ : DpCover G C} {X : Set V} {h' : V → ℕ}
    {φ φ' : V → Finset C} (h : IsAugmentation ℋ X h' φ φ') {v : V} (hv : v ∈ X) :
    φ v ⊆ φ' v := h.2 v hv
theorem IsAugmentation.refl {ℋ : DpCover G C} {X : Set V} {h : V → ℕ} {φ : V → Finset C}
    (hφ : IsPartialColoring ℋ X h φ) : IsAugmentation ℋ X h φ φ :=
  ⟨hφ, fun _ _ ↦ Finset.Subset.rfl⟩
theorem IsAugmentation.trans {ℋ : DpCover G C} {X : Set V} {h₁ h₂ : V → ℕ}
    {φ φ₁ φ₂ : V → Finset C} (h₁₂ : IsAugmentation ℋ X h₁ φ φ₁)
    (h₂₃ : IsAugmentation ℋ X h₂ φ₁ φ₂) : IsAugmentation ℋ X h₂ φ φ₂ :=
  ⟨h₂₃.1, fun _ hv ↦ (h₁₂.subset hv).trans (h₂₃.subset hv)⟩

/-- A `g`-augmentation of a partial `g`-coloring agrees with it on `X`. -/
theorem IsAugmentation.eq_on_of_partialColoring {ℋ : DpCover G C} {X : Set V} {g : V → ℕ}
    {φ φ' : V → Finset C} (hφ : IsPartialColoring ℋ X g φ) (haug : IsAugmentation ℋ X g φ φ')
    {v : V} (hv : v ∈ X) : φ v = φ' v :=
  Finset.eq_of_subset_of_card_le (haug.subset hv)
    (by rw [hφ.card_eq hv, haug.partialColoring.card_eq hv])

theorem IsAugmentation.eq_of_partialColoring {ℋ : DpCover G C} {X : Set V} {g : V → ℕ}
    {φ φ' : V → Finset C} (hφ : IsPartialColoring ℋ X g φ)
    (haug : IsAugmentation ℋ X g φ φ') : φ = φ' := by
  funext v; by_cases hv : v ∈ X
  · exact haug.eq_on_of_partialColoring hφ hv
  · simp [hφ.eq_empty_of_notMem hv, haug.partialColoring.eq_empty_of_notMem hv]

theorem IsAugmentation.mapEquiv {ℋ : DpCover G C} {X : Set V} {h' : V → ℕ}
    {φ φ' : V → Finset C} (e : C ≃ D) (h : IsAugmentation ℋ X h' φ φ') :
    IsAugmentation (ℋ.mapEquiv e) X h' (fun v ↦ (φ v).map e.toEmbedding)
      (fun v ↦ (φ' v).map e.toEmbedding) :=
  ⟨h.1.mapEquiv e, fun v hv ↦ Finset.map_subset_map.mpr (h.2 v hv)⟩

theorem isAugmentation_mapEquiv_iff {ℋ : DpCover G C} {X : Set V} {h' : V → ℕ}
    {φ φ' : V → Finset C} (e : C ≃ D) :
    IsAugmentation (ℋ.mapEquiv e) X h' (fun v ↦ (φ v).map e.toEmbedding)
      (fun v ↦ (φ' v).map e.toEmbedding) ↔ IsAugmentation ℋ X h' φ φ' :=
  ⟨fun h ↦ ⟨(isPartialColoring_mapEquiv_iff e).mp h.1,
      fun v hv ↦ Finset.map_subset_map.mp (h.2 v hv)⟩, fun h ↦ h.mapEquiv e⟩

theorem IsAugmentation.comapIso (e : G' ≃g G) {ℋ : DpCover G C} {X : Set V} {h' : V → ℕ}
    {φ φ' : V → Finset C} (h : IsAugmentation ℋ X h' φ φ') :
    IsAugmentation (ℋ.comapIso e) (e ⁻¹' X) (h' ∘ e) (φ ∘ e) (φ' ∘ e) :=
  ⟨h.1.comapIso e, fun v' hv' ↦ h.2 (e v') hv'⟩

theorem isAugmentation_comapIso_iff (e : G' ≃g G) {ℋ : DpCover G C} {X : Set V} {h' : V → ℕ}
    {φ φ' : V → Finset C} :
    IsAugmentation (ℋ.comapIso e) (e ⁻¹' X) (h' ∘ e) (φ ∘ e) (φ' ∘ e) ↔
      IsAugmentation ℋ X h' φ φ' := by
  refine ⟨fun h ↦ ⟨(isPartialColoring_comapIso_iff e).mp h.1, fun v hv ↦ ?_⟩,
    fun h ↦ h.comapIso e⟩
  simpa using h.2 (e.symm v) (by simpa using hv)

theorem IsAugmentation.toInduce {ℋ : DpCover G C} {X S : Set V} {h' : V → ℕ}
    {φ φ' : V → Finset C} (h : IsAugmentation ℋ X h' φ φ') :
    IsAugmentation (ℋ.induce S) (Subtype.val ⁻¹' X) (fun u : S ↦ h' u.1)
      (toInduceColoring ℋ S φ) (toInduceColoring ℋ S φ') :=
  ⟨h.1.toInduce, fun u hu ↦ Finset.subset_iff.mpr fun _ hx ↦
    mem_toInduceColoring_iff.mpr (h.2 u.1 hu (mem_toInduceColoring_iff.mp hx))⟩

theorem IsAugmentation.ofInduce {ℋ : DpCover G C} {X S : Set V} {h' : V → ℕ}
    {φ φ' : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}} (hXS : X ⊆ S)
    (h : IsAugmentation (ℋ.induce S) (Subtype.val ⁻¹' X) (fun u : S ↦ h' u.1) φ φ') :
    IsAugmentation ℋ X h' (ofInduceColoring ℋ S φ) (ofInduceColoring ℋ S φ') := by
  refine ⟨h.1.ofInduce hXS, fun v hv ↦ ?_⟩
  simp only [ofInduceColoring_of_mem (hXS hv)]
  exact Finset.map_subset_map.mpr (h.2 ⟨v, hXS hv⟩ hv)

end PartialColoring

/-! ### Strongly Extendable Colorings -/

section StronglyExtendable

variable {V V' C D : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A partial `(ℋ, h)`-coloring `φ` on `X` is strongly `(ℋ, g)`-extendable if it admits at
least one `g`-augmentation on `X` and every `g`-augmentation of `φ` on `X` extends to a vertex
`(ℋ, g)`-coloring of `G`. -/
def IsStronglyExtendableColoring (ℋ : DpCover G C) (X : Set V) (g h : V → ℕ)
    (φ : V → Finset C) : Prop :=
  IsPartialColoring ℋ X h φ ∧ (∃ φ', IsAugmentation ℋ X g φ φ') ∧
    ∀ φ', IsAugmentation ℋ X g φ φ' →
      ∃ ψ : V → Finset C, ℋ.IsVertexColoring g ψ ∧ ∀ v ∈ X, ψ v = φ' v

@[simp] theorem isStronglyExtendableColoring_iff {ℋ : DpCover G C} {X : Set V}
    {g h : V → ℕ} {φ : V → Finset C} :
    IsStronglyExtendableColoring ℋ X g h φ ↔
      IsPartialColoring ℋ X h φ ∧ (∃ φ', IsAugmentation ℋ X g φ φ') ∧
        ∀ φ', IsAugmentation ℋ X g φ φ' →
          ∃ ψ : V → Finset C, ℋ.IsVertexColoring g ψ ∧ ∀ v ∈ X, ψ v = φ' v := Iff.rfl

theorem isStronglyExtendableColoring_def (ℋ : DpCover G C) (X : Set V) (g h : V → ℕ)
    (φ : V → Finset C) :
    IsStronglyExtendableColoring ℋ X g h φ =
      (IsPartialColoring ℋ X h φ ∧ (∃ φ', IsAugmentation ℋ X g φ φ') ∧
        ∀ φ', IsAugmentation ℋ X g φ φ' →
          ∃ ψ : V → Finset C, ℋ.IsVertexColoring g ψ ∧ ∀ v ∈ X, ψ v = φ' v) :=
  propext isStronglyExtendableColoring_iff

theorem IsStronglyExtendableColoring.partialColoring {ℋ : DpCover G C} {X : Set V}
    {g h : V → ℕ} {φ : V → Finset C} (hφ : IsStronglyExtendableColoring ℋ X g h φ) :
    IsPartialColoring ℋ X h φ := hφ.1
theorem IsStronglyExtendableColoring.exists_augmentation {ℋ : DpCover G C} {X : Set V}
    {g h : V → ℕ} {φ : V → Finset C} (hφ : IsStronglyExtendableColoring ℋ X g h φ) :
    ∃ φ', IsAugmentation ℋ X g φ φ' := hφ.2.1
theorem IsStronglyExtendableColoring.extend {ℋ : DpCover G C} {X : Set V} {g h : V → ℕ}
    {φ : V → Finset C} (hφ : IsStronglyExtendableColoring ℋ X g h φ) {φ' : V → Finset C}
    (haug : IsAugmentation ℋ X g φ φ') :
    ∃ ψ : V → Finset C, ℋ.IsVertexColoring g ψ ∧ ∀ v ∈ X, ψ v = φ' v := hφ.2.2 φ' haug

/-- Over a finite vertex type, a strongly extendable coloring yields a `g`-coloring of `ℋ`. -/
theorem IsStronglyExtendableColoring.isColorable [Finite V] {ℋ : DpCover G C} {X : Set V}
    {g h : V → ℕ} {φ : V → Finset C} (hφ : IsStronglyExtendableColoring ℋ X g h φ) :
    ℋ.IsColorable g := by
  obtain ⟨φ', haug⟩ := hφ.exists_augmentation
  obtain ⟨ψ, hψ, _⟩ := hφ.extend haug
  exact hψ.toIsColorable

/-- A vertex `(ℋ, g)`-coloring restricts to a strongly `(ℋ, g)`-extendable partial
`(ℋ, g)`-coloring on `X`. -/
theorem IsStronglyExtendableColoring.of_isVertexColoring {ℋ : DpCover G C} (X : Set V)
    [DecidablePred (· ∈ X)] {g : V → ℕ} {ψ : V → Finset C} (hψ : ℋ.IsVertexColoring g ψ) :
    IsStronglyExtendableColoring ℋ X g g (fun v ↦ if v ∈ X then ψ v else ∅) := by
  have hpart := IsPartialColoring.of_isVertexColoring X hψ
  refine ⟨hpart, ⟨_, IsAugmentation.refl hpart⟩, fun φ' haug ↦ ⟨ψ, hψ, fun v hv ↦ ?_⟩⟩
  have hEq := haug.eq_on_of_partialColoring hpart hv
  change (if v ∈ X then ψ v else ∅) = φ' v at hEq
  simp only [hv, ↓reduceIte] at hEq; exact hEq

/-- Transport a strongly extendable coloring along a color-set equivalence `e : C ≃ D`. -/
theorem IsStronglyExtendableColoring.mapEquiv {ℋ : DpCover G C} {X : Set V} {g h : V → ℕ}
    {φ : V → Finset C} (e : C ≃ D) (hφ : IsStronglyExtendableColoring ℋ X g h φ) :
    IsStronglyExtendableColoring (ℋ.mapEquiv e) X g h (fun v ↦ (φ v).map e.toEmbedding) := by
  refine ⟨hφ.partialColoring.mapEquiv e, ?_, fun φ' haug ↦ ?_⟩
  · obtain ⟨φ', haug⟩ := hφ.exists_augmentation
    exact ⟨fun v ↦ (φ' v).map e.toEmbedding, haug.mapEquiv e⟩
  · have hφ' : (fun v ↦ ((φ v).map e.toEmbedding).map e.symm.toEmbedding) = φ := by ext v c; simp
    let φ₀ : V → Finset C := fun v ↦ (φ' v).map e.symm.toEmbedding
    have haug₀ : IsAugmentation ℋ X g φ φ₀ := by
      simpa only [mapEquiv_symm_eq, hφ'] using haug.mapEquiv e.symm
    obtain ⟨ψ, hψ, hagree⟩ := hφ.extend haug₀
    refine ⟨fun v ↦ (ψ v).map e.toEmbedding,
      ((isPartialColoring_univ_iff.mpr hψ).mapEquiv e).toIsVertexColoring, fun v hv ↦ ?_⟩
    dsimp only; rw [hagree v hv]; ext y; simp [φ₀]

theorem isStronglyExtendableColoring_mapEquiv_iff {ℋ : DpCover G C} {X : Set V}
    {g h : V → ℕ} {φ : V → Finset C} (e : C ≃ D) :
    IsStronglyExtendableColoring (ℋ.mapEquiv e) X g h (fun v ↦ (φ v).map e.toEmbedding) ↔
      IsStronglyExtendableColoring ℋ X g h φ := by
  refine ⟨fun hSE ↦ ?_, fun hSE ↦ hSE.mapEquiv e⟩
  have hφ' : (fun v ↦ ((φ v).map e.toEmbedding).map e.symm.toEmbedding) = φ := by ext v c; simp
  simpa only [mapEquiv_symm_eq, hφ'] using hSE.mapEquiv e.symm

/-- Pull back a strongly extendable coloring along a graph isomorphism `e : G' ≃g G`. -/
theorem IsStronglyExtendableColoring.comapIso (e : G' ≃g G) {ℋ : DpCover G C} {X : Set V}
    {g h : V → ℕ} {φ : V → Finset C} (hφ : IsStronglyExtendableColoring ℋ X g h φ) :
    IsStronglyExtendableColoring (ℋ.comapIso e) (e ⁻¹' X) (g ∘ e) (h ∘ e) (φ ∘ e) := by
  refine ⟨hφ.partialColoring.comapIso e, ?_, fun φ' haug ↦ ?_⟩
  · obtain ⟨φ', haug⟩ := hφ.exists_augmentation
    exact ⟨φ' ∘ e, haug.comapIso e⟩
  · have hpre : e.symm ⁻¹' (e ⁻¹' X) = X := by ext v; simp
    have hge : (g ∘ e) ∘ e.symm = g := by ext v; simp
    have hφe : (φ ∘ e) ∘ e.symm = φ := by ext v; simp
    have haug₀ : IsAugmentation ℋ X g φ (φ' ∘ e.symm) := by
      simpa only [comapIso_symm_eq, hpre, hge, hφe] using haug.comapIso e.symm
    obtain ⟨ψ, hψ, hagree⟩ := hφ.extend haug₀
    refine ⟨ψ ∘ e, ?_, fun v' hv' ↦ by simpa using hagree (e v') hv'⟩
    have hpart : IsPartialColoring (ℋ.comapIso e) (e ⁻¹' Set.univ) (g ∘ e) (ψ ∘ e) :=
      (isPartialColoring_univ_iff.mpr hψ).comapIso e
    rw [Set.preimage_univ] at hpart; exact hpart.toIsVertexColoring

theorem isStronglyExtendableColoring_comapIso_iff (e : G' ≃g G) {ℋ : DpCover G C} {X : Set V}
    {g h : V → ℕ} {φ : V → Finset C} :
    IsStronglyExtendableColoring (ℋ.comapIso e) (e ⁻¹' X) (g ∘ e) (h ∘ e) (φ ∘ e) ↔
      IsStronglyExtendableColoring ℋ X g h φ := by
  refine ⟨fun hSE ↦ ?_, fun hSE ↦ hSE.comapIso e⟩
  have hpre : e.symm ⁻¹' (e ⁻¹' X) = X := by ext v; simp
  have hge : (g ∘ e) ∘ e.symm = g := by ext v; simp
  have hhe : (h ∘ e) ∘ e.symm = h := by ext v; simp
  have hφe : (φ ∘ e) ∘ e.symm = φ := by ext v; simp
  simpa only [comapIso_symm_eq, hpre, hge, hhe, hφe] using hSE.comapIso e.symm

/-- Lift a strongly extendable coloring of `ℋ.induce S` on `X ⊆ S` to `ℋ`: every
`g`-augmentation on `X` extends to a partial `(ℋ, g)`-coloring on `S`. -/
theorem IsStronglyExtendableColoring.extend_ofInduce {ℋ : DpCover G C} {X S : Set V}
    {g h : V → ℕ} {φ₁ : S → Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w}} (hXS : X ⊆ S)
    (hφ₁ : IsStronglyExtendableColoring (ℋ.induce S) (Subtype.val ⁻¹' X)
      (fun u : S ↦ g u.1) (fun u : S ↦ h u.1) φ₁) :
    IsPartialColoring ℋ X h (ofInduceColoring ℋ S φ₁) ∧
      (∃ φ', IsAugmentation ℋ X g (ofInduceColoring ℋ S φ₁) φ') ∧
      ∀ φ', IsAugmentation ℋ X g (ofInduceColoring ℋ S φ₁) φ' →
        ∃ ψ : V → Finset C, IsPartialColoring ℋ S g ψ ∧ ∀ v ∈ X, ψ v = φ' v := by
  refine ⟨hφ₁.partialColoring.ofInduce hXS, ?_, fun φ' haug ↦ ?_⟩
  · obtain ⟨φ₁', haug₁⟩ := hφ₁.exists_augmentation
    exact ⟨ofInduceColoring ℋ S φ₁', haug₁.ofInduce hXS⟩
  · have haug₁ : IsAugmentation (ℋ.induce S) (Subtype.val ⁻¹' X) (fun u : S ↦ g u.1)
        φ₁ (toInduceColoring ℋ S φ') := by
      simpa only [toInduceColoring_ofInduceColoring] using haug.toInduce (S := S)
    obtain ⟨ψ₁, hψ₁, hagree⟩ := hφ₁.extend haug₁
    refine ⟨ofInduceColoring ℋ S ψ₁, IsPartialColoring.of_induce_isVertexColoring hψ₁,
      fun v hv ↦ ?_⟩
    have hvS : v ∈ S := hXS hv
    have hEq := congrArg (fun s : Finset {c : C // ∃ w ∈ S, c ∈ ℋ.list w} ↦
      s.map ⟨Subtype.val, Subtype.val_injective⟩) (hagree ⟨v, hvS⟩ hv)
    rw [← ofInduceColoring_of_mem hvS, ← ofInduceColoring_of_mem hvS,
      ofInduceColoring_toInduceColoring_of_mem hvS (haug.partialColoring.subset v)] at hEq
    exact hEq

/-- `(f, h)` is strongly `(f, g)`-extendable from `X` to `G` if every `f`-cover `ℋ` of `G`
admits a strongly `(ℋ, g)`-extendable partial `(ℋ, h)`-coloring on `X`. -/
def StronglyExtendable {V : Type u} (G : SimpleGraph V) (X : Set V) (f g h : V → ℕ) : Prop :=
  ∀ {C : Type u} (ℋ : DpCover G C), ℋ.IsCoverSize f →
    ∃ φ : V → Finset C, IsStronglyExtendableColoring ℋ X g h φ

theorem stronglyExtendable_iff {V : Type u} {G : SimpleGraph V} {X : Set V} {f g h : V → ℕ} :
    StronglyExtendable G X f g h ↔
      ∀ {C : Type u} (ℋ : DpCover G C), ℋ.IsCoverSize f →
        ∃ φ : V → Finset C, IsStronglyExtendableColoring ℋ X g h φ := Iff.rfl

theorem stronglyExtendable_def {V : Type u} (G : SimpleGraph V) (X : Set V) (f g h : V → ℕ) :
    StronglyExtendable G X f g h =
      (∀ {C : Type u} (ℋ : DpCover G C), ℋ.IsCoverSize f →
        ∃ φ : V → Finset C, IsStronglyExtendableColoring ℋ X g h φ) :=
  propext stronglyExtendable_iff

/-- For a finite vertex type, strong extendability extends from covers in `Type u` to covers over
an arbitrary universe `Type w`. -/
theorem stronglyExtendable_iff_forall_type {V : Type u} [Finite V]
    {G : SimpleGraph V} {X : Set V} {f g h : V → ℕ} :
    StronglyExtendable G X f g h ↔
      ∀ {C : Type w} (ℋ : DpCover G C), ℋ.IsCoverSize f →
        ∃ φ : V → Finset C, IsStronglyExtendableColoring ℋ X g h φ := by
  rw [stronglyExtendable_iff]
  constructor
  · intro hSE C ℋ hf
    obtain ⟨φ, hφ⟩ := hSE (ℋ.mapEquiv ℋ.equivSigma) (DpCover.isCoverSize_mapEquiv_iff.mpr hf)
    exact ⟨fun v ↦ (φ v).map ℋ.equivSigma.symm.toEmbedding,
      by simpa only [mapEquiv_symm_eq] using hφ.mapEquiv ℋ.equivSigma.symm⟩
  · intro hSE C ℋ hf
    have : Finite C := ℋ.finite_of_finite
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin C
    let e' : C ≃ ULift.{w, 0} (Fin n) := e.trans Equiv.ulift.symm
    obtain ⟨φ, hφ⟩ := hSE (ℋ.mapEquiv e') (DpCover.isCoverSize_mapEquiv_iff.mpr hf)
    exact ⟨fun v ↦ (φ v).map e'.symm.toEmbedding,
      by simpa only [mapEquiv_symm_eq] using hφ.mapEquiv e'.symm⟩

/-- Graph isomorphisms preserve strong extendability. -/
theorem Iso.stronglyExtendable_iff {V : Type u} {V' : Type v}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G' ≃g G) {X : Set V} {f g h : V → ℕ} :
    StronglyExtendable G' (e ⁻¹' X) (f ∘ e) (g ∘ e) (h ∘ e) ↔
      StronglyExtendable G X f g h := by
  simp only [Papers.arxiv_2201_12028.stronglyExtendable_iff]
  constructor
  · intro hSE C ℋ hf
    let ℋ₁ := ℋ.comapIso e
    have hf₁ : (ℋ₁.mapEquiv ℋ₁.equivSigma).IsCoverSize (f ∘ e) :=
      DpCover.isCoverSize_mapEquiv_iff.mpr (DpCover.isCoverSize_comapIso_iff.mpr hf)
    obtain ⟨φ', hφ'⟩ := hSE (ℋ₁.mapEquiv ℋ₁.equivSigma) hf₁
    have hφ₁ : IsStronglyExtendableColoring ℋ₁ (e ⁻¹' X) (g ∘ e) (h ∘ e)
        (fun v' ↦ (φ' v').map ℋ₁.equivSigma.symm.toEmbedding) := by
      simpa only [mapEquiv_symm_eq] using hφ'.mapEquiv ℋ₁.equivSigma.symm
    have hpre : e.symm ⁻¹' (e ⁻¹' X) = X := by ext w; simp
    have hge : (g ∘ e) ∘ e.symm = g := by ext w; simp
    have hhe : (h ∘ e) ∘ e.symm = h := by ext w; simp
    exact ⟨(fun v' ↦ (φ' v').map ℋ₁.equivSigma.symm.toEmbedding) ∘ e.symm,
      by simpa only [ℋ₁, comapIso_symm_eq, hpre, hge, hhe] using hφ₁.comapIso e.symm⟩
  · intro hSE C' ℋ' hf'
    let ℋ₂ := ℋ'.comapIso e.symm
    have hcov : (ℋ₂.mapEquiv ℋ₂.equivSigma).IsCoverSize f :=
      DpCover.isCoverSize_mapEquiv_iff.mpr fun w ↦ by simpa [ℋ₂] using hf' (e.symm w)
    obtain ⟨φ, hφ⟩ := hSE (ℋ₂.mapEquiv ℋ₂.equivSigma) hcov
    have hφ₂ : IsStronglyExtendableColoring ℋ₂ X g h
        (fun w ↦ (φ w).map ℋ₂.equivSigma.symm.toEmbedding) := by
      simpa only [mapEquiv_symm_eq] using hφ.mapEquiv ℋ₂.equivSigma.symm
    exact ⟨(fun w ↦ (φ w).map ℋ₂.equivSigma.symm.toEmbedding) ∘ e,
      by simpa only [ℋ₂, comapIso_symm_symm_eq] using hφ₂.comapIso e⟩

/-- Strong extendability from any subset implies `(f, g)`-DP-colorability. -/
theorem StronglyExtendable.isMultiDpColorable {V : Type u} [Finite V] {G : SimpleGraph V}
    {X : Set V} {f g h : V → ℕ} (hSE : StronglyExtendable G X f g h) :
    G.IsMultiDpColorable f g := by
  intro C ℋ hf; obtain ⟨_, hφ⟩ := hSE ℋ hf; exact hφ.isColorable

/-- Strong `(f, g)`-extendability from `(f, g)` on `X` is equivalent to
`(f, g)`-DP-colorability. -/
theorem stronglyExtendable_self_iff_isMultiDpColorable {V : Type u} [Finite V]
    {G : SimpleGraph V} {X : Set V} {f g : V → ℕ} :
    StronglyExtendable G X f g g ↔ G.IsMultiDpColorable f g := by
  refine ⟨StronglyExtendable.isMultiDpColorable, fun hG C ℋ hf ↦ ?_⟩
  classical
  obtain ⟨ψ, hψ⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp (hG ℋ hf)
  exact ⟨_, IsStronglyExtendableColoring.of_isVertexColoring X hψ⟩

/-- Apply strong extendability on `G.induce S` (with `X ⊆ S`) to an `f`-cover `ℋ` of `G`,
obtaining a partial `(ℋ, h)`-coloring on `X` whose `g`-augmentations extend to `S`. -/
theorem StronglyExtendable.induce_exists_partial {V : Type u} {G : SimpleGraph V}
    {X S : Set V} {f g h : V → ℕ} (hXS : X ⊆ S)
    (hSE : StronglyExtendable (G.induce S) (Subtype.val ⁻¹' X)
      (fun u : S ↦ f u.1) (fun u : S ↦ g u.1) (fun u : S ↦ h u.1))
    {C : Type u} (ℋ : DpCover G C) (hf : ℋ.IsCoverSize f) :
    ∃ φ : V → Finset C, IsPartialColoring ℋ X h φ ∧
      (∃ φ', IsAugmentation ℋ X g φ φ') ∧
      ∀ φ', IsAugmentation ℋ X g φ φ' →
        ∃ ψ : V → Finset C, IsPartialColoring ℋ S g ψ ∧ ∀ v ∈ X, ψ v = φ' v := by
  obtain ⟨φ₁, hφ₁⟩ := hSE (ℋ.induce S) (hf.induce S)
  exact ⟨ofInduceColoring ℋ S φ₁, hφ₁.extend_ofInduce hXS⟩

end StronglyExtendable

/-! ### Subcover Cross-Neighbor Deletion -/

section CrossBlockSet

variable {V C : Type*} {G : SimpleGraph V}

/-- Colors blocked by `A : V → Finset C`: colors in `A (ℋ.partOf y)` or adjacent in `ℋ` to
some color in `A u` at a distinct vertex `u ≠ ℋ.partOf y`. -/
def crossBlockSet (ℋ : DpCover G C) (A : V → Finset C) : Set C :=
  {y : C | y ∈ A (ℋ.partOf y) ∨ ∃ u : V, ℋ.partOf y ≠ u ∧ ∃ x ∈ A u, ℋ.graph.Adj x y}

theorem crossBlockSet_def (ℋ : DpCover G C) (A : V → Finset C) :
    crossBlockSet ℋ A =
      {y : C | y ∈ A (ℋ.partOf y) ∨ ∃ u : V, ℋ.partOf y ≠ u ∧ ∃ x ∈ A u, ℋ.graph.Adj x y} := by
  ext y; exact Iff.rfl

@[simp] theorem mem_crossBlockSet_iff {ℋ : DpCover G C} {A : V → Finset C} {y : C} :
    y ∈ crossBlockSet ℋ A ↔
      y ∈ A (ℋ.partOf y) ∨ ∃ u : V, ℋ.partOf y ≠ u ∧ ∃ x ∈ A u, ℋ.graph.Adj x y := Iff.rfl

private lemma card_matched_cross_le (ℋ : DpCover G C) {u v : V} (huv : G.Adj u v)
    {A : Finset C} (hA : A ⊆ ℋ.list u) :
    (by classical exact ((ℋ.list v).filter fun y ↦ ∃ x ∈ A, ℋ.graph.Adj x y).card) ≤ A.card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun y ↦ if hy : ∃ x ∈ A, ℋ.graph.Adj x y then hy.choose else y) ?_ ?_
  · intro y hy
    have hex : ∃ x ∈ A, ℋ.graph.Adj x y := (Finset.mem_filter.mp hy).2
    simpa [hex] using hex.choose_spec.1
  · intro y₁ hy₁ y₂ hy₂ heq
    have h₁ := Finset.mem_filter.mp hy₁
    have h₂ := Finset.mem_filter.mp hy₂
    simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
    exact ℋ.matching_between huv (hA h₁.2.choose_spec.1) h₁.1 h₂.1
      h₁.2.choose_spec.2 (heq ▸ h₂.2.choose_spec.2)

/-- Lower bound on the list size at `v` in `ℋ.subcover (crossBlockSet ℋ A)`. -/
theorem card_subcover_crossBlockSet_ge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Type*} (ℋ : DpCover G C) (A : V → Finset C) (hA : ∀ v, A v ⊆ ℋ.list v) (v : V) :
    (ℋ.list v).card - ((A v).card + ∑ u ∈ G.neighborFinset v, (A u).card) ≤
      ((ℋ.subcover (crossBlockSet ℋ A)).list v).card := by
  classical
  let K := crossBlockSet ℋ A
  have hbij : ((ℋ.subcover K).list v).card = ((ℋ.list v).filter (· ∉ K)).card :=
    Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨DpCover.mem_subcover_list_iff.mp hy, y.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun c hc ↦ let hc' := Finset.mem_filter.mp hc
        ⟨⟨c, hc'.2⟩, DpCover.mem_subcover_list_iff.mpr hc'.1, rfl⟩)
  have hsum : ((ℋ.list v).filter (· ∉ K)).card + ((ℋ.list v).filter (· ∈ K)).card =
      (ℋ.list v).card := by
    simpa [add_comm] using Finset.card_filter_add_card_filter_not (s := ℋ.list v) (p := (· ∈ K))
  let cover : Finset C := A v ∪ (G.neighborFinset v).biUnion
    (fun u ↦ (ℋ.list v).filter fun y ↦ ∃ x ∈ A u, ℋ.graph.Adj x y)
  have hsub : (ℋ.list v).filter (· ∈ K) ⊆ cover := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyv, hyK⟩
    have hpart : ℋ.partOf y = v := DpCover.partOf_eq_iff.mpr hyv
    rcases hyK with hyA | ⟨u, hne, x, hx, hxy⟩
    · exact Finset.mem_union_left _ (hpart ▸ hyA)
    · have huv : G.Adj v u :=
        ((ℋ.adj_imp hxy (hA u hx) hyv).resolve_left fun h ↦ hne (hpart ▸ h.symm)).symm
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u, (mem_neighborFinset G v u).mpr huv, Finset.mem_filter.mpr ⟨hyv, x, hx, hxy⟩⟩)
  have hcover_le : cover.card ≤ (A v).card + ∑ u ∈ G.neighborFinset v, (A u).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun u hu ↦
        card_matched_cross_le ℋ ((mem_neighborFinset G v u).mp hu).symm (hA u))) _)
  have hblocked_le := (Finset.card_le_card hsub).trans hcover_le
  rw [hbij]; omega

/-- Sharper lower bound on `((ℋ.subcover (crossBlockSet ℋ A)).list v).card` when `A` vanishes
outside `S : Set V`. -/
theorem card_subcover_crossBlockSet_on_ge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Type*} (ℋ : DpCover G C) (A : V → Finset C) (hA : ∀ v, A v ⊆ ℋ.list v)
    (S : Set V) [DecidablePred (· ∈ S)] (hAS : ∀ u ∉ S, A u = ∅) (v : V) :
    (ℋ.list v).card - ((if v ∈ S then (A v).card else 0) +
        ∑ u ∈ (G.neighborFinset v).filter (· ∈ S), (A u).card) ≤
      ((ℋ.subcover (crossBlockSet ℋ A)).list v).card := by
  have hAv : (A v).card = if v ∈ S then (A v).card else 0 := by
    split_ifs with hv <;> [rfl; simp [hAS v hv]]
  have hsum : ∑ u ∈ G.neighborFinset v, (A u).card =
      ∑ u ∈ (G.neighborFinset v).filter (· ∈ S), (A u).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hu <;> [rfl; simp [hAS u hu]]
  rw [← hAv, ← hsum]
  exact card_subcover_crossBlockSet_ge ℋ A hA v

/-- Any color surviving in `(ℋ.subcover (crossBlockSet ℋ A)).list v` lies outside `A v` and
has no cover-graph neighbor in `A u` for any `u ≠ v`. -/
theorem not_adj_of_mem_subcover_crossBlockSet {ℋ : DpCover G C} {A : V → Finset C} {v : V}
    {y : {c : C // c ∉ crossBlockSet ℋ A}}
    (hy : y ∈ (ℋ.subcover (crossBlockSet ℋ A)).list v) :
    y.1 ∉ A v ∧ ∀ ⦃u : V⦄, u ≠ v → ∀ x ∈ A u, ¬ ℋ.graph.Adj x y.1 := by
  have hpart : ℋ.partOf y.1 = v := DpCover.partOf_eq_iff.mpr (DpCover.mem_subcover_list_iff.mp hy)
  exact ⟨fun hyA ↦ y.2 (Or.inl (hpart ▸ hyA)),
    fun u huv x hx hxy ↦ y.2 (Or.inr ⟨u, hpart ▸ huv.symm, x, hx, hxy⟩)⟩

theorem not_adj_of_mem_subcover_crossBlockSet_induce {ℋ : DpCover G C} {A : V → Finset C}
    {T : Set V} {u : T}
    {y : {y : {c : C // c ∉ crossBlockSet ℋ A} //
      ∃ w ∈ T, y ∈ (ℋ.subcover (crossBlockSet ℋ A)).list w}}
    (hy : y ∈ ((ℋ.subcover (crossBlockSet ℋ A)).induce T).list u) :
    y.1.1 ∉ A u.1 ∧ ∀ ⦃w : V⦄, w ≠ u.1 → ∀ x ∈ A w, ¬ ℋ.graph.Adj x y.1.1 :=
  not_adj_of_mem_subcover_crossBlockSet (DpCover.mem_induce_list_iff.mp hy)

/-- Lift a vertex color assignment on `(ℋ.subcover K).induce T` to `V → Finset C`, assigning
`∅` outside `T`. -/
noncomputable def liftSubcoverInduce (ℋ : DpCover G C) (K : Set C) (T : Set V)
    (ψ : T → Finset {y : {c : C // c ∉ K} // ∃ w ∈ T, y ∈ (ℋ.subcover K).list w})
    (v : V) : Finset C := by
  classical
  exact if hv : v ∈ T then
    (ψ ⟨v, hv⟩).map ⟨fun y ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
  else ∅

@[simp] theorem liftSubcoverInduce_of_mem {ℋ : DpCover G C} {K : Set C} {T : Set V}
    {ψ : T → Finset {y : {c : C // c ∉ K} // ∃ w ∈ T, y ∈ (ℋ.subcover K).list w}}
    {v : V} (hv : v ∈ T) :
    liftSubcoverInduce ℋ K T ψ v =
      (ψ ⟨v, hv⟩).map ⟨fun y ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩ := by
  classical simp [liftSubcoverInduce, hv]

@[simp] theorem liftSubcoverInduce_of_notMem {ℋ : DpCover G C} {K : Set C} {T : Set V}
    {ψ : T → Finset {y : {c : C // c ∉ K} // ∃ w ∈ T, y ∈ (ℋ.subcover K).list w}}
    {v : V} (hv : v ∉ T) :
    liftSubcoverInduce ℋ K T ψ v = ∅ := by
  classical simp [liftSubcoverInduce, hv]

theorem liftSubcoverInduce_def (ℋ : DpCover G C) (K : Set C) (T : Set V)
    [DecidablePred (· ∈ T)]
    (ψ : T → Finset {y : {c : C // c ∉ K} // ∃ w ∈ T, y ∈ (ℋ.subcover K).list w})
    (v : V) :
    liftSubcoverInduce ℋ K T ψ v =
      if hv : v ∈ T then
        (ψ ⟨v, hv⟩).map ⟨fun y ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
      else ∅ := by
  by_cases hv : v ∈ T <;> simp [hv]

theorem card_liftSubcoverInduce_of_mem {ℋ : DpCover G C} {K : Set C} {T : Set V}
    {ψ : T → Finset {y : {c : C // c ∉ K} // ∃ w ∈ T, y ∈ (ℋ.subcover K).list w}}
    {v : V} (hv : v ∈ T) :
    (liftSubcoverInduce ℋ K T ψ v).card = (ψ ⟨v, hv⟩).card := by simp [hv]

/-- Lift a vertex coloring of `(ℋ.subcover (crossBlockSet ℋ A)).induce T` to a partial
coloring on `T`, keeping disjointness from `A v` and non-adjacency to `A u` for `u ≠ v`. -/
theorem isPartialColoring_of_subcover_crossBlockSet_induce {ℋ : DpCover G C}
    {A : V → Finset C} {T : Set V} {g : V → ℕ}
    {ψ : T → Finset {y : {c : C // c ∉ crossBlockSet ℋ A} //
      ∃ w ∈ T, y ∈ (ℋ.subcover (crossBlockSet ℋ A)).list w}}
    (hψ : ((ℋ.subcover (crossBlockSet ℋ A)).induce T).IsVertexColoring (fun u : T ↦ g u.1) ψ) :
    IsPartialColoring ℋ T g (liftSubcoverInduce ℋ (crossBlockSet ℋ A) T ψ) ∧
      ∀ v ∈ T, Disjoint (A v) (liftSubcoverInduce ℋ (crossBlockSet ℋ A) T ψ v) ∧
        ∀ y ∈ liftSubcoverInduce ℋ (crossBlockSet ℋ A) T ψ v,
          ∀ ⦃u : V⦄, u ≠ v → ∀ x ∈ A u, ¬ ℋ.graph.Adj x y := by
  refine ⟨⟨fun v c hc ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ liftSubcoverInduce_of_notMem hv,
      fun u v hu hv huv x hx y hy ↦ ?_⟩, fun v hv ↦ ?_⟩
  · by_cases hv : v ∈ T
    · rw [liftSubcoverInduce_of_mem hv, Finset.mem_map] at hc
      obtain ⟨y, hy, rfl⟩ := hc
      exact DpCover.mem_subcover_list_iff.mp (DpCover.mem_induce_list_iff.mp (hψ.1 ⟨v, hv⟩ hy))
    · simp [hv] at hc
  · rw [card_liftSubcoverInduce_of_mem hv, hψ.2.1 ⟨v, hv⟩]
  · rw [liftSubcoverInduce_of_mem hu, Finset.mem_map] at hx
    rw [liftSubcoverInduce_of_mem hv, Finset.mem_map] at hy
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    exact hψ.2.2 (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv x' hx' y' hy'
  · refine ⟨Finset.disjoint_left.mpr fun c hcA hcφ ↦ ?_, fun y hy u huv x hx ↦ ?_⟩
    · rw [liftSubcoverInduce_of_mem hv, Finset.mem_map] at hcφ
      obtain ⟨y, hy, rfl⟩ := hcφ
      exact (not_adj_of_mem_subcover_crossBlockSet_induce (hψ.1 ⟨v, hv⟩ hy)).1 hcA
    · rw [liftSubcoverInduce_of_mem hv, Finset.mem_map] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      exact (not_adj_of_mem_subcover_crossBlockSet_induce (hψ.1 ⟨v, hv⟩ hy')).2 huv x hx

/-- Combine a partial coloring `A` on `S` and a vertex coloring `ψ` of
`(ℋ.subcover (crossBlockSet ℋ A)).induce T` when `S ⊆ T`. -/
theorem isPartialColoring_union_subcover_crossBlockSet_induce [DecidableEq C] {ℋ : DpCover G C}
    {A : V → Finset C} {S T : Set V} [DecidablePred (· ∈ S)] {g h : V → ℕ} (hST : S ⊆ T)
    (hA : IsPartialColoring ℋ S h A)
    {ψ : T → Finset {y : {c : C // c ∉ crossBlockSet ℋ A} //
      ∃ w ∈ T, y ∈ (ℋ.subcover (crossBlockSet ℋ A)).list w}}
    (hψ : ((ℋ.subcover (crossBlockSet ℋ A)).induce T).IsVertexColoring
      (fun u : T ↦ if u.1 ∈ S then g u.1 - h u.1 else g u.1) ψ)
    (hg : ∀ v ∈ S, h v ≤ g v) :
    IsPartialColoring ℋ T g (fun v ↦ A v ∪ liftSubcoverInduce ℋ (crossBlockSet ℋ A) T ψ v) ∧
      ∀ v ∈ S, A v ⊆ A v ∪ liftSubcoverInduce ℋ (crossBlockSet ℋ A) T ψ v := by
  obtain ⟨hφ, hdisj⟩ := isPartialColoring_of_subcover_crossBlockSet_induce
    (g := fun v ↦ if v ∈ S then g v - h v else g v) hψ
  refine ⟨⟨fun v ↦ Finset.union_subset (hA.subset v) (hφ.subset v), fun v hv ↦ ?_,
      fun v hv ↦ by simp [hA.eq_empty_of_notMem (fun hS ↦ hv (hST hS)), hφ.eq_empty_of_notMem hv],
      fun u v hu hv huv x hx y hy ↦ ?_⟩, fun _ _ ↦ Finset.subset_union_left⟩
  · rw [Finset.card_union_of_disjoint (hdisj v hv).1, hφ.card_eq hv]
    by_cases hvS : v ∈ S
    · simp only [hvS, ↓reduceIte, hA.card_eq hvS]; exact Nat.add_sub_of_le (hg v hvS)
    · simp [hvS, hA.eq_empty_of_notMem hvS]
  · rcases Finset.mem_union.mp hx with hxA | hxφ <;> rcases Finset.mem_union.mp hy with hyA | hyφ
    · exact hA.not_adj_all huv hxA hyA
    · exact (hdisj v hv).2 y hyφ huv.ne x hxA
    · exact fun hxy ↦ (hdisj u hu).2 x hxφ huv.ne.symm y hyA hxy.symm
    · exact hφ.not_adj hu hv huv hxφ hyφ

/-- Combine a pre-coloring `A` on `S` and a vertex coloring `ψ` of
`(ℋ.subcover (crossBlockSet ℋ A)).induce T` when `S` and `T` partition `Set.univ`. -/
theorem isVertexColoring_of_subcover_crossBlockSet_induce [DecidableEq C] {ℋ : DpCover G C}
    {A : V → Finset C} {S T : Set V} {g : V → ℕ}
    (hST : S ∪ T = Set.univ) (hDisj : Disjoint S T)
    (hA_sub : ∀ v, A v ⊆ ℋ.list v) (hA_zero : ∀ v ∉ S, A v = ∅)
    (hA_card : ∀ v ∈ S, (A v).card = g v)
    (hA_noadj : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.Adj u v →
      ∀ x ∈ A u, ∀ y ∈ A v, ¬ ℋ.graph.Adj x y)
    {ψ : T → Finset {y : {c : C // c ∉ crossBlockSet ℋ A} //
      ∃ w ∈ T, y ∈ (ℋ.subcover (crossBlockSet ℋ A)).list w}}
    (hψ : ((ℋ.subcover (crossBlockSet ℋ A)).induce T).IsVertexColoring (fun u : T ↦ g u.1) ψ) :
    ℋ.IsVertexColoring g (fun v ↦ A v ∪ liftSubcoverInduce ℋ (crossBlockSet ℋ A) T ψ v) := by
  have hA : IsPartialColoring ℋ S g A := ⟨hA_sub, hA_card, hA_zero, hA_noadj⟩
  obtain ⟨hφ, hdisj⟩ := isPartialColoring_of_subcover_crossBlockSet_induce hψ
  refine DpCover.isVertexColoring_iff.mpr
    ⟨fun v ↦ Finset.union_subset (hA.subset v) (hφ.subset v), fun v ↦ ?_,
      fun u v huv x hx y hy ↦ ?_⟩
  · have hv_mem : v ∈ S ∪ T := hST ▸ Set.mem_univ v
    rcases hv_mem with hvS | hvT
    · rw [hφ.eq_empty_of_notMem (Set.disjoint_left.mp hDisj hvS), Finset.union_empty,
        hA.card_eq hvS]
    · rw [hA.eq_empty_of_notMem (Set.disjoint_right.mp hDisj hvT), Finset.empty_union,
        hφ.card_eq hvT]
  · rcases Finset.mem_union.mp hx with hxA | hxφ <;> rcases Finset.mem_union.mp hy with hyA | hyφ
    · exact hA.not_adj_all huv hxA hyA
    · have hvT : v ∈ T := by_contra fun hv ↦ by simp [hφ.eq_empty_of_notMem hv] at hyφ
      exact (hdisj v hvT).2 y hyφ huv.ne x hxA
    · have huT : u ∈ T := by_contra fun hu ↦ by simp [hφ.eq_empty_of_notMem hu] at hxφ
      exact fun hxy ↦ (hdisj u huT).2 x hxφ huv.ne.symm y hyA hxy.symm
    · exact hφ.not_adj_all huv hxφ hyφ

end CrossBlockSet

/-! ### Cut-Reduction Sizes and Reducible Configurations -/

section ReductionAndReducible

variable {V W : Type*}

/-- Cut-reduced list size `f'`: subtracts `∑ u ∈ N_G[v] ∩ X, h u` on `V₂` and leaves `f v`
unchanged outside `V₂`. -/
noncomputable def cutReducedListSize [Finite V] (G : SimpleGraph V) (X V₂ : Set V)
    (f h : V → ℕ) (v : V) : ℕ := by
  classical
  have := Fintype.ofFinite V
  exact if v ∈ V₂ then
    f v - ((if v ∈ X then h v else 0) + ∑ u ∈ (G.neighborFinset v).filter (· ∈ X), h u)
  else f v

theorem cutReducedListSize_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X V₂ : Set V) [DecidablePred (· ∈ X)] [DecidablePred (· ∈ V₂)] (f h : V → ℕ) (v : V) :
    cutReducedListSize G X V₂ f h v =
      if v ∈ V₂ then
        f v - ((if v ∈ X then h v else 0) + ∑ u ∈ (G.neighborFinset v).filter (· ∈ X), h u)
      else f v := by
  classical
  by_cases hv₂ : v ∈ V₂
  · simp only [cutReducedListSize, hv₂, ↓reduceIte]
    congr 1; congr 1
    · by_cases hvX : v ∈ X <;> simp [hvX]
    · rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr (by ext u; simp [mem_neighborFinset]) fun u _ ↦ ?_
      by_cases huX : u ∈ X <;> simp [huX]
  · simp [cutReducedListSize, hv₂]

@[simp] theorem cutReducedListSize_of_mem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X V₂ : Set V} [DecidablePred (· ∈ X)] {f h : V → ℕ} {v : V} (hv : v ∈ V₂) :
    cutReducedListSize G X V₂ f h v =
      f v - ((if v ∈ X then h v else 0) + ∑ u ∈ (G.neighborFinset v).filter (· ∈ X), h u) := by
  classical
  have := @cutReducedListSize_def V _ G _ X V₂ _ (Classical.decPred _) f h v
  simp only [hv, ↓reduceIte] at this; exact this

@[simp] theorem cutReducedListSize_of_notMem [Finite V] {G : SimpleGraph V} {X V₂ : Set V}
    {f h : V → ℕ} {v : V} (hv : v ∉ V₂) : cutReducedListSize G X V₂ f h v = f v := by
  classical simp [cutReducedListSize, hv]

theorem cutReducedListSize_le [Finite V] {G : SimpleGraph V} {X V₂ : Set V}
    {f h : V → ℕ} (v : V) : cutReducedListSize G X V₂ f h v ≤ f v := by
  classical simp only [cutReducedListSize]; split_ifs <;> simp

theorem cutReducedListSize_of_mem_eq_sum_insert [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X V₂ : Set V} [DecidablePred (· ∈ X)] {f h : V → ℕ} {v : V}
    (hv : v ∈ V₂) :
    cutReducedListSize G X V₂ f h v =
      f v - ∑ u ∈ (insert v (G.neighborFinset v)).filter (· ∈ X), h u := by
  rw [cutReducedListSize_of_mem hv]; congr 1
  have hv_not_mem : v ∉ G.neighborFinset v :=
    fun hmem ↦ G.loopless.irrefl v ((mem_neighborFinset G v v).mp hmem)
  rw [Finset.filter_insert]
  split_ifs with hvX
  · rw [Finset.sum_insert (fun hmem ↦ hv_not_mem (Finset.mem_filter.mp hmem).1)]
  · simp

/-- Cut-reduced target multiplicity `g'`: `g v - h v` on `X`, and `g v` outside `X`. -/
noncomputable def cutReducedTargetSize (X : Set V) (g h : V → ℕ) (v : V) : ℕ := by
  classical exact if v ∈ X then g v - h v else g v

theorem cutReducedTargetSize_def (X : Set V) [DecidablePred (· ∈ X)] (g h : V → ℕ) (v : V) :
    cutReducedTargetSize X g h v = if v ∈ X then g v - h v else g v := by
  classical by_cases hv : v ∈ X <;> simp [cutReducedTargetSize, hv]

@[simp] theorem cutReducedTargetSize_of_mem {X : Set V} {g h : V → ℕ} {v : V} (hv : v ∈ X) :
    cutReducedTargetSize X g h v = g v - h v := by
  classical simp [cutReducedTargetSize, hv]

@[simp] theorem cutReducedTargetSize_of_notMem {X : Set V} {g h : V → ℕ} {v : V} (hv : v ∉ X) :
    cutReducedTargetSize X g h v = g v := by
  classical simp [cutReducedTargetSize, hv]

theorem cutReducedTargetSize_le {X : Set V} {g h : V → ℕ} (v : V) :
    cutReducedTargetSize X g h v ≤ g v := by
  classical simp only [cutReducedTargetSize]; split_ifs <;> simp

theorem cutReducedTargetSize_add_eq {X : Set V} {g h : V → ℕ} (hg : ∀ v ∈ X, h v ≤ g v)
    {v : V} (hv : v ∈ X) : cutReducedTargetSize X g h v + h v = g v := by
  rw [cutReducedTargetSize_of_mem hv]; exact Nat.sub_add_cancel (hg v hv)

/-- Reduced list size on an induced subgraph `S : Set V` when extending an `(a, b)`-coloring from
the complement: `a - b * (G.degree u.1 - (G.induce S).degree u)`. -/
noncomputable def reducedListSize [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : ℕ) (S : Set V) (u : S) : ℕ := by
  classical exact a - b * (G.degree u.1 - (G.induce S).degree u)

theorem reducedListSize_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ)
    (S : Set V) [DecidablePred (· ∈ S)] (u : S) :
    reducedListSize G a b S u = a - b * (G.degree u.1 - (G.induce S).degree u) := by
  classical
  simp only [reducedListSize]; congr 3; apply congrArg Finset.card; ext w
  simp [mem_neighborFinset]

private lemma induce_degree_eq_card_filter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (u : S) :
    (G.induce S).degree u = ((G.neighborFinset u.1).filter (· ∈ S)).card := by
  simp only [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ?_)
  · rw [mem_neighborFinset, induce_adj] at hw
    exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G u.1 w.1).mpr hw, w.2⟩
  · rcases Finset.mem_filter.mp hx with ⟨hxu, hxS⟩
    exact ⟨⟨x, hxS⟩, (mem_neighborFinset (G.induce S) u ⟨x, hxS⟩).mpr
      ((mem_neighborFinset G u.1 x).mp hxu), rfl⟩

theorem induce_degree_le_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (u : S) : (G.induce S).degree u ≤ G.degree u.1 := by
  rw [induce_degree_eq_card_filter, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem degree_sub_induce_degree_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (u : S) :
    G.degree u.1 - (G.induce S).degree u = ((G.neighborFinset u.1).filter (· ∉ S)).card := by
  rw [induce_degree_eq_card_filter, ← card_neighborFinset_eq_degree]
  have hsum := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u.1) (p := (· ∈ S))
  omega

theorem reducedListSize_eq_sub_ext [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : ℕ) (S : Set V) [DecidablePred (· ∈ S)] (u : S) :
    reducedListSize G a b S u = a - b * ((G.neighborFinset u.1).filter (· ∉ S)).card := by
  classical rw [reducedListSize_def, degree_sub_induce_degree_eq]

theorem reducedListSize_eq_sub_ncard [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : ℕ) (S : Set V) (u : S) :
    reducedListSize G a b S u = a - b * ({w : V | G.Adj u.1 w ∧ w ∉ S}).ncard := by
  classical
  rw [reducedListSize_eq_sub_ext]
  have hEq : (((G.neighborFinset u.1).filter (· ∉ S) : Finset V) : Set V) =
      {w : V | G.Adj u.1 w ∧ w ∉ S} := by ext w; simp [mem_neighborFinset]
  rw [← hEq, Set.ncard_coe_finset]

/-- An induced subgraph on `S : Set V` is `(a, b)`-reducible in `G` if `G.induce S` is
`(reducedListSize G a b S, b)`-DP-colorable. -/
def IsReducible [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ)
    (S : Set V) : Prop :=
  (G.induce S).IsMultiDpColorable (reducedListSize G a b S) (fun _ ↦ b)

@[simp] theorem isReducible_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} {S : Set V} :
    IsReducible G a b S ↔
      (G.induce S).IsMultiDpColorable (reducedListSize G a b S) (fun _ ↦ b) := Iff.rfl

theorem isReducible_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ)
    (S : Set V) :
    IsReducible G a b S =
      (G.induce S).IsMultiDpColorable (reducedListSize G a b S) (fun _ ↦ b) :=
  propext isReducible_iff

/-- An `(a, b)`-reducible configuration `S` lifts an `(a, b)`-DP-coloring of `G - S` to an
`(a, b)`-DP-coloring of `G`. -/
theorem isMultiDpColorable_of_isReducible [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} {S : Set V} (hred : IsReducible G a b S)
    (hcomp : (G.induce ({v : V | v ∉ S})).IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)) :
    G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) := by
  classical
  intro C ℋ hf
  let T : Set V := {v : V | v ∉ S}
  have hfT : (ℋ.induce T).IsCoverSize (fun _ : T ↦ a) := fun u ↦ by
    rw [DpCover.card_induce_list, hf u.1]
  obtain ⟨ψT, hψT⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp (hcomp (ℋ.induce T) hfT)
  have hAT : IsPartialColoring ℋ T (fun _ ↦ b) (ofInduceColoring ℋ T ψT) :=
    IsPartialColoring.of_induce_isVertexColoring hψT
  let A := ofInduceColoring ℋ T ψT
  let ℋS := (ℋ.subcover (crossBlockSet ℋ A)).induce S
  have hfS : ∀ u : S, reducedListSize G a b S u ≤ (ℋS.list u).card := fun u ↦ by
    rw [reducedListSize_eq_sub_ext, DpCover.card_induce_list]
    have hcard := card_subcover_crossBlockSet_on_ge ℋ A hAT.subset T
      (fun v hv ↦ hAT.eq_empty_of_notMem hv) u.1
    have huT : u.1 ∉ T := fun h ↦ h u.2
    have hsum : ∑ w ∈ (G.neighborFinset u.1).filter (· ∈ T), (A w).card =
        ((G.neighborFinset u.1).filter (· ∉ S)).card * b := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr (by ext w; simp [T]) fun w hw ↦
        hAT.card_eq (Finset.mem_filter.mp hw).2
    simpa only [hf u.1, huT, ↓reduceIte, zero_add, hsum, mul_comm b] using hcard
  have hred' : (G.induce S).IsMultiDpColorable (reducedListSize G a b S) (fun _ ↦ b) :=
    isReducible_iff.mp hred
  have hcolS : ℋS.IsColorable (fun _ ↦ b) := (hred'.mono_left hfS) ℋS (fun _ ↦ rfl)
  obtain ⟨ψS, hψS⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp hcolS
  have hST : T ∪ S = Set.univ := by ext v; by_cases hv : v ∈ S <;> simp [T, hv]
  exact (isVertexColoring_of_subcover_crossBlockSet_induce hST
    (Set.disjoint_left.mpr fun _ hvT hvS ↦ hvT hvS) hAT.subset
    (fun v hv ↦ hAT.eq_empty_of_notMem hv) (fun v hv ↦ hAT.card_eq hv)
    (fun u v hu hv huv x hx y hy ↦ hAT.not_adj hu hv huv hx hy) hψS).toIsColorable

/-- Prove `IsReducible G a b S` from an isomorphism `e : H ≃g G.induce S` and an
`(f', b)`-DP-colorability theorem for `H` with `f' w ≤ reducedListSize G a b S (e w)`. -/
theorem isReducible_of_iso_colorable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} {S : Set V} {H : SimpleGraph W} (e : H ≃g G.induce S) {f' : W → ℕ}
    (hf' : ∀ w : W, f' w ≤ reducedListSize G a b S (e w))
    (hH : H.IsMultiDpColorable f' (fun _ ↦ b)) : IsReducible G a b S :=
  isReducible_iff.mpr ((SimpleGraph.Iso.isMultiDpColorable_iff e).mp (hH.mono_left hf'))

end ReductionAndReducible

end Papers.arxiv_2201_12028
