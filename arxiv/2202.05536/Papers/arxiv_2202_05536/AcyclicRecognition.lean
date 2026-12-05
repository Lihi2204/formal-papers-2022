module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lhouari Nourine, Simon Vilmin,
   "Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
   elements", arXiv:2202.05536, https://arxiv.org/abs/2202.05536, DOI:
   https://doi.org/10.1016/j.tcs.2023.114030. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Order.Antichain
public import Papers.arxiv_2202_05536.AcyclicSplits

import Mathlib.Order.Minimal

/-!
# Dualization of Extension Borders and Acyclic-Split Recognition

This module formalizes dual antichains (positive and negative borders) in finite closure systems,
the negative-border generator characterization of maximal extension traces under an acyclic split,
and the strongly connected component characterization and constructive recognition of acyclic
splits of implicational bases from Section 3.3 of Lhouari Nourine and Simon Vilmin, *"Hierarchical
decompositions of implicational bases for the enumeration of meet-irreducible elements"*,
`arXiv:2202.05536` (`arXiv:2202.05536v2`, *Theoretical Computer Science*, 2023, staged in
`arxiv.tex`), under standard Lean axioms.

## Main declarations

- **Inclusion-minimal and inclusion-maximal subfamilies and dual antichain borders**:
  `minSubsets`, `maxSubsets`, `isAntichain_minSubsets`, `isAntichain_maxSubsets`,
  `exists_mem_minSubsets_subset`, `exists_mem_maxSubsets_subset`,
  `minSubsets_eq_self_of_isAntichain`, `maxSubsets_eq_self_of_isAntichain`,
  `ClosureSystem.IsDualAntichains`, `ClosureSystem.posBorder`, `ClosureSystem.negBorder`,
  `ClosureSystem.IsDualAntichains.eq_posBorder`, `ClosureSystem.IsDualAntichains.eq_negBorder`,
  `ClosureSystem.isDualAntichains_posBorder`, `ClosureSystem.isDualAntichains_negBorder`,
  `ClosureSystem.IsAcyclicSplit.isDualAntichains_extTrace`, and
  `ImplicationalBase.IsAcyclicSplit.isDualAntichains_extTrace`.
- **Negative-border characterization for extension traces**:
  `ImplicationalBase.extNegGenerators`,
  `ImplicationalBase.IsAcyclicSplit.extNegGenerators_subset_sdiff_extTrace`,
  `ImplicationalBase.IsAcyclicSplit.mem_extTrace_iff_forall_extNegGenerators_not_subset`,
  `ImplicationalBase.IsAcyclicSplit.minSubsets_sdiff_extTrace_eq_minSubsets_extNegGenerators`, and
  `ImplicationalBase.IsAcyclicSplit.mem_minSubsets_sdiff_extTrace_iff`.
- **Acyclic-split recognition via the premise-component digraph and strongly connected components**:
  `ImplicationalBase.PremiseComp`, `ImplicationalBase.premiseCompOf`,
  `ImplicationalBase.premiseComponentDigraph`, `ImplicationalBase.sccVertices`,
  `ImplicationalBase.isAcyclicSplit_iff_exists_lower_scc_cut`,
  `ImplicationalBase.isAcyclicSplit_sdiff_sccVertices_of_isSink`,
  `ImplicationalBase.hasAcyclicSplit_iff_two_le_card_scc`,
  `ImplicationalBase.findAcyclicSplit`,
  `ImplicationalBase.isAcyclicSplit_of_findAcyclicSplit_eq_some`,
  `ImplicationalBase.findAcyclicSplit_isSome_iff_hasAcyclicSplit`, and the topological-cut
  counterexample `ImplicationalBase.sccCounterexampleBase`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2202.05536v2`):

- Dualization in closure systems and extension borders (lines 2538–2563): `minSubsets`,
  `maxSubsets`, `ClosureSystem.IsDualAntichains`, `ClosureSystem.posBorder`,
  `ClosureSystem.negBorder`, `ClosureSystem.IsDualAntichains.eq_posBorder`,
  `ClosureSystem.IsDualAntichains.eq_negBorder`, `ClosureSystem.isDualAntichains_posBorder`,
  `ClosureSystem.isDualAntichains_negBorder`, and
  `ClosureSystem.IsAcyclicSplit.isDualAntichains_extTrace`.
- `prop:trad:dual-ext` (lines 2564–2631): `ImplicationalBase.extNegGenerators`,
  `ImplicationalBase.IsAcyclicSplit.minSubsets_sdiff_extTrace_eq_minSubsets_extNegGenerators`, and
  `ImplicationalBase.IsAcyclicSplit.mem_minSubsets_sdiff_extTrace_iff`.
- Premise-component digraph and strongly connected component recognition of acyclic splits
  (lines 2680–2697): `ImplicationalBase.PremiseComp`,
  `ImplicationalBase.premiseComponentDigraph`, `ImplicationalBase.sccVertices`,
  `ImplicationalBase.isAcyclicSplit_iff_exists_lower_scc_cut`,
  `ImplicationalBase.hasAcyclicSplit_iff_two_le_card_scc`, and
  `ImplicationalBase.findAcyclicSplit`.

## Formalization Notes

- **Non-topological bipartitions of strongly connected components need not be acyclic splits**
  (`arXiv:2202.05536v2`, `arxiv.tex`, lines 2689–2693): In the
  acyclic-split recognition procedure on the premise-component digraph, lines 2689–2693 write
  *"an acyclic split exists if and only if there are at least two strongly connected components,
  and each non-trivial bipartition of the strongly connected components will represent an acyclic
  split."* While the existence equivalence (`HasAcyclicSplit ↔ 2 ≤ card SCC` for standard bases) is
  true, an arbitrary non-trivial bipartition of the strongly connected components need not induce an
  acyclic split: on $\mathcal{U} = \{1, 2, 3\}$ with standard acyclic base
  $\Sigma = \{1 \to 2, 2 \to 3\}$ (`ImplicationalBase.sccCounterexampleBase`), the three singleton
  premise components $\{1\}, \{2\}, \{3\}$ form three distinct strongly connected components, and
  grouping $\{1\}, \{3\}$ against $\{2\}$ yields a split $(\{1, 3\}, \{2\})$ of $\Sigma$ that is
  not acyclic in either order (`1 → 2` crosses $\{1, 3\} \to \{2\}$ whereas `2 → 3` crosses
  $\{2\} \to \{1, 3\}$). A non-trivial bipartition of the strongly connected components yields an
  acyclic split `(V₁, V₂)` if and only if the components forming `V₁` constitute a non-empty proper
  lower (initial) set in the condensation reachability order
  (`ImplicationalBase.isAcyclicSplit_iff_exists_lower_scc_cut`), and in particular separating any
  sink strongly connected component `S` as `V₂` with `V₁ = V \ S` always produces an acyclic split
  (`ImplicationalBase.isAcyclicSplit_sdiff_sccVertices_of_isSink`).
-/

@[expose] public section

namespace Papers.arxiv_2202_05536

section ExtremalSubfamilies

variable {α : Type*} [DecidableEq α]

/-- The subfamily `min(F)` of inclusion-minimal sets in a finite family `F`. -/
def minSubsets (F : Finset (Finset α)) : Finset (Finset α) :=
  F.filter fun X ↦ ∀ Y ∈ F, Y ⊆ X → Y = X

theorem minSubsets_def (F : Finset (Finset α)) :
    minSubsets F = F.filter fun X ↦ ∀ Y ∈ F, Y ⊆ X → Y = X := rfl

@[simp, grind =] theorem mem_minSubsets_iff {F : Finset (Finset α)} {X : Finset α} :
    X ∈ minSubsets F ↔ X ∈ F ∧ ∀ Y ∈ F, Y ⊆ X → Y = X := Finset.mem_filter

theorem minSubsets_subset (F : Finset (Finset α)) : minSubsets F ⊆ F :=
  Finset.filter_subset _ _

/-- The subfamily `max(F)` of inclusion-maximal sets in a finite family `F`. -/
def maxSubsets (F : Finset (Finset α)) : Finset (Finset α) :=
  F.filter fun X ↦ ∀ Y ∈ F, X ⊆ Y → X = Y

theorem maxSubsets_def (F : Finset (Finset α)) :
    maxSubsets F = F.filter fun X ↦ ∀ Y ∈ F, X ⊆ Y → X = Y := rfl

@[simp, grind =] theorem mem_maxSubsets_iff {F : Finset (Finset α)} {X : Finset α} :
    X ∈ maxSubsets F ↔ X ∈ F ∧ ∀ Y ∈ F, X ⊆ Y → X = Y := Finset.mem_filter

theorem maxSubsets_subset (F : Finset (Finset α)) : maxSubsets F ⊆ F :=
  Finset.filter_subset _ _

/-- For every finite family `F`, `minSubsets F` is an inclusion antichain. -/
theorem isAntichain_minSubsets (F : Finset (Finset α)) :
    IsAntichain (· ⊆ ·) (minSubsets F : Set (Finset α)) := fun X hX _ hY hne hXY ↦
  hne ((mem_minSubsets_iff.mp hY).2 X (minSubsets_subset F hX) hXY)

/-- For every finite family `F`, `maxSubsets F` is an inclusion antichain. -/
theorem isAntichain_maxSubsets (F : Finset (Finset α)) :
    IsAntichain (· ⊆ ·) (maxSubsets F : Set (Finset α)) := fun _ hX Y hY hne hXY ↦
  hne ((mem_maxSubsets_iff.mp hX).2 Y (maxSubsets_subset F hY) hXY)

/-- Every element `X ∈ F` contains at least one inclusion-minimal element of `F`. -/
theorem exists_mem_minSubsets_subset {F : Finset (Finset α)} {X : Finset α} (hX : X ∈ F) :
    ∃ Y ∈ minSubsets F, Y ⊆ X := by
  obtain ⟨Y, ⟨hYF, hYX⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun Z : Finset α ↦ Z ∈ F ∧ Z ⊆ X) ⟨X, hX, Finset.Subset.rfl⟩
  exact ⟨Y, mem_minSubsets_iff.mpr ⟨hYF, fun Z hZF hZY ↦
    Finset.Subset.antisymm hZY (hmin ⟨hZF, hZY.trans hYX⟩ hZY)⟩, hYX⟩

/-- Every element `X ∈ F` is contained in at least one inclusion-maximal element of `F`. -/
theorem exists_mem_maxSubsets_subset {F : Finset (Finset α)} {X : Finset α} (hX : X ∈ F) :
    ∃ Y ∈ maxSubsets F, X ⊆ Y := by
  have hfin : ({Z : Finset α | Z ∈ F ∧ X ⊆ Z}).Finite :=
    (F.finite_toSet).subset fun _ h ↦ h.1
  obtain ⟨Y, ⟨hYF, hXY⟩, hmax⟩ := hfin.exists_maximal ⟨X, hX, Finset.Subset.rfl⟩
  exact ⟨Y, mem_maxSubsets_iff.mpr ⟨hYF, fun Z hZF hYZ ↦
    Finset.Subset.antisymm hYZ (hmax ⟨hZF, hXY.trans hYZ⟩ hYZ)⟩, hXY⟩

/-- A finite family `F` that is already an inclusion antichain satisfies `minSubsets F = F`. -/
theorem minSubsets_eq_self_of_isAntichain {F : Finset (Finset α)}
    (h : IsAntichain (· ⊆ ·) (F : Set (Finset α))) : minSubsets F = F := by
  ext X; simp only [mem_minSubsets_iff, and_iff_left_iff_imp]
  intro hX Y hY hYX; by_contra hne; exact h hY hX hne hYX

/-- A finite family `F` that is already an inclusion antichain satisfies `maxSubsets F = F`. -/
theorem maxSubsets_eq_self_of_isAntichain {F : Finset (Finset α)}
    (h : IsAntichain (· ⊆ ·) (F : Set (Finset α))) : maxSubsets F = F := by
  ext X; simp only [mem_maxSubsets_iff, and_iff_left_iff_imp]
  intro hX Y hY hXY; by_contra hne; exact h hX hY hne hXY

end ExtremalSubfamilies

namespace ClosureSystem

section DualAntichains

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Two subfamilies `Bm` (negative border) and `Bp` (positive border) of `C` are dual antichains in
`C` if both are inclusion antichains of closed sets and `C.idealFamily Bp` and `C.filterFamily Bm`
partition `C.closed`. -/
def IsDualAntichains (C : ClosureSystem V) (Bm Bp : Finset (Finset α)) : Prop :=
  Bm ⊆ C.closed ∧ Bp ⊆ C.closed ∧
    IsAntichain (· ⊆ ·) (Bm : Set (Finset α)) ∧
    IsAntichain (· ⊆ ·) (Bp : Set (Finset α)) ∧
    C.idealFamily Bp ∪ C.filterFamily Bm = C.closed ∧
    Disjoint (C.idealFamily Bp) (C.filterFamily Bm)

theorem isDualAntichains_def (C : ClosureSystem V) (Bm Bp : Finset (Finset α)) :
    C.IsDualAntichains Bm Bp = (Bm ⊆ C.closed ∧ Bp ⊆ C.closed ∧
      IsAntichain (· ⊆ ·) (Bm : Set (Finset α)) ∧
      IsAntichain (· ⊆ ·) (Bp : Set (Finset α)) ∧
      C.idealFamily Bp ∪ C.filterFamily Bm = C.closed ∧
      Disjoint (C.idealFamily Bp) (C.filterFamily Bm)) := rfl

theorem isDualAntichains_iff (C : ClosureSystem V) (Bm Bp : Finset (Finset α)) :
    C.IsDualAntichains Bm Bp ↔ Bm ⊆ C.closed ∧ Bp ⊆ C.closed ∧
      IsAntichain (· ⊆ ·) (Bm : Set (Finset α)) ∧
      IsAntichain (· ⊆ ·) (Bp : Set (Finset α)) ∧
      C.idealFamily Bp ∪ C.filterFamily Bm = C.closed ∧
      Disjoint (C.idealFamily Bp) (C.filterFamily Bm) := Iff.rfl

/-- The positive border `max(C \ ↑Bm)` associated with a subfamily `Bm` in `C`. -/
def posBorder (C : ClosureSystem V) (Bm : Finset (Finset α)) : Finset (Finset α) :=
  maxSubsets (C.closed \ C.filterFamily Bm)

theorem posBorder_def (C : ClosureSystem V) (Bm : Finset (Finset α)) :
    C.posBorder Bm = maxSubsets (C.closed \ C.filterFamily Bm) := rfl

@[simp, grind =] theorem mem_posBorder_iff {C : ClosureSystem V} {Bm : Finset (Finset α)}
    {X : Finset α} :
    X ∈ C.posBorder Bm ↔
      (X ∈ C ∧ X ∉ C.filterFamily Bm) ∧
        ∀ Y ∈ C, Y ∉ C.filterFamily Bm → X ⊆ Y → X = Y := by
  simp only [posBorder_def, mem_maxSubsets_iff, Finset.mem_sdiff, mem_closed_iff, and_imp]

theorem posBorder_subset_closed (C : ClosureSystem V) (Bm : Finset (Finset α)) :
    C.posBorder Bm ⊆ C.closed :=
  (maxSubsets_subset _).trans Finset.sdiff_subset

theorem isAntichain_posBorder (C : ClosureSystem V) (Bm : Finset (Finset α)) :
    IsAntichain (· ⊆ ·) (C.posBorder Bm : Set (Finset α)) :=
  isAntichain_maxSubsets _

/-- The negative border `min(C \ ↓Bp)` associated with a subfamily `Bp` in `C`. -/
def negBorder (C : ClosureSystem V) (Bp : Finset (Finset α)) : Finset (Finset α) :=
  minSubsets (C.closed \ C.idealFamily Bp)

theorem negBorder_def (C : ClosureSystem V) (Bp : Finset (Finset α)) :
    C.negBorder Bp = minSubsets (C.closed \ C.idealFamily Bp) := rfl

@[simp, grind =] theorem mem_negBorder_iff {C : ClosureSystem V} {Bp : Finset (Finset α)}
    {X : Finset α} :
    X ∈ C.negBorder Bp ↔
      (X ∈ C ∧ X ∉ C.idealFamily Bp) ∧
        ∀ Y ∈ C, Y ∉ C.idealFamily Bp → Y ⊆ X → Y = X := by
  simp only [negBorder_def, mem_minSubsets_iff, Finset.mem_sdiff, mem_closed_iff, and_imp]

theorem negBorder_subset_closed (C : ClosureSystem V) (Bp : Finset (Finset α)) :
    C.negBorder Bp ⊆ C.closed :=
  (minSubsets_subset _).trans Finset.sdiff_subset

theorem isAntichain_negBorder (C : ClosureSystem V) (Bp : Finset (Finset α)) :
    IsAntichain (· ⊆ ·) (C.negBorder Bp : Set (Finset α)) :=
  isAntichain_minSubsets _

private lemma idealFamily_subset_closed (C : ClosureSystem V) (S : Finset (Finset α)) :
    C.idealFamily S ⊆ C.closed := fun _ h ↦ (C.mem_idealFamily_iff.mp h).1

private lemma filterFamily_subset_closed (C : ClosureSystem V) (S : Finset (Finset α)) :
    C.filterFamily S ⊆ C.closed := fun _ h ↦ (C.mem_filterFamily_iff.mp h).1

private lemma maxSubsets_idealFamily_of_isAntichain {C : ClosureSystem V} {Bp : Finset (Finset α)}
    (hBp : Bp ⊆ C.closed) (hAnti : IsAntichain (· ⊆ ·) (Bp : Set (Finset α))) :
    maxSubsets (C.idealFamily Bp) = Bp := by
  ext X; simp only [mem_maxSubsets_iff, C.mem_idealFamily_iff]
  refine ⟨fun ⟨⟨_, Z, hZ, hXZ⟩, hmax⟩ ↦ ?_, fun hX ↦
    ⟨⟨hBp hX, X, hX, Finset.Subset.rfl⟩, fun Y ⟨_, Z, hZ, hYZ⟩ hXY ↦ ?_⟩⟩
  · exact hmax Z ⟨hBp hZ, Z, hZ, Finset.Subset.rfl⟩ hXZ ▸ hZ
  · have hXZ : X = Z := by
      by_contra hne; exact hAnti hX hZ hne (hXY.trans hYZ)
    exact Finset.Subset.antisymm hXY (hXZ ▸ hYZ)

private lemma minSubsets_filterFamily_of_isAntichain {C : ClosureSystem V} {Bm : Finset (Finset α)}
    (hBm : Bm ⊆ C.closed) (hAnti : IsAntichain (· ⊆ ·) (Bm : Set (Finset α))) :
    minSubsets (C.filterFamily Bm) = Bm := by
  ext X; simp only [mem_minSubsets_iff, C.mem_filterFamily_iff]
  refine ⟨fun ⟨⟨_, Z, hZ, hZX⟩, hmin⟩ ↦ ?_, fun hX ↦
    ⟨⟨hBm hX, X, hX, Finset.Subset.rfl⟩, fun Y ⟨_, Z, hZ, hZY⟩ hYX ↦ ?_⟩⟩
  · exact hmin Z ⟨hBm hZ, Z, hZ, Finset.Subset.rfl⟩ hZX ▸ hZ
  · have hZX : Z = X := by
      by_contra hne; exact hAnti hZ hX hne (hZY.trans hYX)
    exact Finset.Subset.antisymm hYX (hZX ▸ hZY)

/-- Uniqueness of the positive border: if `Bm` and `Bp` are dual antichains in `C`, then
`Bp = C.posBorder Bm`. -/
theorem IsDualAntichains.eq_posBorder {C : ClosureSystem V} {Bm Bp : Finset (Finset α)}
    (h : C.IsDualAntichains Bm Bp) : Bp = C.posBorder Bm := by
  rcases h with ⟨_, hBp, _, hAntiBp, hU, hdisj⟩
  have hsdiff : C.closed \ C.filterFamily Bm = C.idealFamily Bp := by
    ext X; simp only [Finset.mem_sdiff, ← hU, Finset.mem_union]
    exact ⟨fun ⟨hX, hnot⟩ ↦ hX.resolve_right hnot,
      fun hX ↦ ⟨Or.inl hX, Finset.disjoint_left.mp hdisj hX⟩⟩
  rw [posBorder_def, hsdiff, maxSubsets_idealFamily_of_isAntichain hBp hAntiBp]

/-- Uniqueness of the negative border: if `Bm` and `Bp` are dual antichains in `C`, then
`Bm = C.negBorder Bp`. -/
theorem IsDualAntichains.eq_negBorder {C : ClosureSystem V} {Bm Bp : Finset (Finset α)}
    (h : C.IsDualAntichains Bm Bp) : Bm = C.negBorder Bp := by
  rcases h with ⟨hBm, _, hAntiBm, _, hU, hdisj⟩
  have hsdiff : C.closed \ C.idealFamily Bp = C.filterFamily Bm := by
    ext X; simp only [Finset.mem_sdiff, ← hU, Finset.mem_union]
    exact ⟨fun ⟨hX, hnot⟩ ↦ hX.resolve_left hnot,
      fun hX ↦ ⟨Or.inr hX, Finset.disjoint_right.mp hdisj hX⟩⟩
  rw [negBorder_def, hsdiff, minSubsets_filterFamily_of_isAntichain hBm hAntiBm]

/-- Every inclusion antichain `Bm ⊆ C.closed` is dual to its positive border `C.posBorder Bm`. -/
theorem isDualAntichains_posBorder {C : ClosureSystem V} {Bm : Finset (Finset α)}
    (hBm : Bm ⊆ C.closed) (hAnti : IsAntichain (· ⊆ ·) (Bm : Set (Finset α))) :
    C.IsDualAntichains Bm (C.posBorder Bm) := by
  have hideal : C.idealFamily (C.posBorder Bm) = C.closed \ C.filterFamily Bm := by
    ext Y; simp only [C.mem_idealFamily_iff, Finset.mem_sdiff, mem_closed_iff]
    refine ⟨fun ⟨hYC, X, hXp, hYX⟩ ↦ ⟨hYC, fun hYf ↦ ?_⟩, fun ⟨hYC, hnot⟩ ↦ ?_⟩
    · rcases C.mem_filterFamily_iff.mp hYf with ⟨_, Z, hZ, hZY⟩
      exact (C.mem_posBorder_iff.mp hXp).1.2
        (C.mem_filterFamily_iff.mpr ⟨(C.mem_posBorder_iff.mp hXp).1.1, Z, hZ, hZY.trans hYX⟩)
    · obtain ⟨X, hXp, hYX⟩ := exists_mem_maxSubsets_subset
        (Finset.mem_sdiff.mpr ⟨C.mem_closed_iff.mpr hYC, hnot⟩)
      exact ⟨hYC, X, hXp, hYX⟩
  refine ⟨hBm, C.posBorder_subset_closed Bm, hAnti, C.isAntichain_posBorder Bm, ?_, ?_⟩
  · rw [hideal]; exact Finset.sdiff_union_of_subset (C.filterFamily_subset_closed Bm)
  · rw [hideal]; exact Finset.sdiff_disjoint

/-- Every inclusion antichain `Bp ⊆ C.closed` is dual to its negative border `C.negBorder Bp`. -/
theorem isDualAntichains_negBorder {C : ClosureSystem V} {Bp : Finset (Finset α)}
    (hBp : Bp ⊆ C.closed) (hAnti : IsAntichain (· ⊆ ·) (Bp : Set (Finset α))) :
    C.IsDualAntichains (C.negBorder Bp) Bp := by
  have hfilter : C.filterFamily (C.negBorder Bp) = C.closed \ C.idealFamily Bp := by
    ext Y; simp only [C.mem_filterFamily_iff, Finset.mem_sdiff, mem_closed_iff]
    refine ⟨fun ⟨hYC, X, hXn, hXY⟩ ↦ ⟨hYC, fun hYi ↦ ?_⟩, fun ⟨hYC, hnot⟩ ↦ ?_⟩
    · rcases C.mem_idealFamily_iff.mp hYi with ⟨_, Z, hZ, hYZ⟩
      exact (C.mem_negBorder_iff.mp hXn).1.2
        (C.mem_idealFamily_iff.mpr ⟨(C.mem_negBorder_iff.mp hXn).1.1, Z, hZ, hXY.trans hYZ⟩)
    · obtain ⟨X, hXn, hXY⟩ := exists_mem_minSubsets_subset
        (Finset.mem_sdiff.mpr ⟨C.mem_closed_iff.mpr hYC, hnot⟩)
      exact ⟨hYC, X, hXn, hXY⟩
  refine ⟨C.negBorder_subset_closed Bp, hBp, C.isAntichain_negBorder Bp, hAnti, ?_, ?_⟩
  · rw [hfilter, Finset.union_comm]
    exact Finset.sdiff_union_of_subset (C.idealFamily_subset_closed Bp)
  · rw [hfilter]; exact Finset.disjoint_sdiff

/-- Taking the negative border after the positive border recovers any closed antichain `Bm`. -/
theorem negBorder_posBorder {C : ClosureSystem V} {Bm : Finset (Finset α)}
    (hBm : Bm ⊆ C.closed) (hAnti : IsAntichain (· ⊆ ·) (Bm : Set (Finset α))) :
    C.negBorder (C.posBorder Bm) = Bm :=
  ((C.isDualAntichains_posBorder hBm hAnti).eq_negBorder).symm

/-- Taking the positive border after the negative border recovers any closed antichain `Bp`. -/
theorem posBorder_negBorder {C : ClosureSystem V} {Bp : Finset (Finset α)}
    (hBp : Bp ⊆ C.closed) (hAnti : IsAntichain (· ⊆ ·) (Bp : Set (Finset α))) :
    C.posBorder (C.negBorder Bp) = Bp :=
  ((C.isDualAntichains_negBorder hBp hAnti).eq_posBorder).symm

/-- Under an acyclic split `(V₁, V₂)` of a closure system `C`, for every `C₂ ∈ C.ideal V₂`, the
minimal non-participating sets `min(C₁ \ (Ext(C₂) : V₁))` and the maximal extension traces
`max(Ext(C₂) : V₁)` form dual antichains in `C₁ = C.traceFilterClosureSystem`. -/
theorem IsAcyclicSplit.isDualAntichains_extTrace {C : ClosureSystem V} {V₁ V₂ C₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) (hC₂ : C₂ ∈ C.ideal V₂) :
    let C₁ := C.traceFilterClosureSystem h.isBipartition.union_eq.subset
    C₁.IsDualAntichains (minSubsets (C₁.closed \ C.extTrace V₁ V₂ C₂))
      (maxSubsets (C.extTrace V₁ V₂ C₂)) := by
  intro C₁
  have hsub : C.extTrace V₁ V₂ C₂ ⊆ C₁.closed := h.extTrace_subset_traceFilterClosureSystem hC₂
  have hBp_sub : maxSubsets (C.extTrace V₁ V₂ C₂) ⊆ C₁.closed :=
    (maxSubsets_subset _).trans hsub
  have hideal : C₁.idealFamily (maxSubsets (C.extTrace V₁ V₂ C₂)) = C.extTrace V₁ V₂ C₂ := by
    ext Y; rw [C₁.mem_idealFamily_iff]
    refine ⟨fun ⟨hYC₁, X, hXp, hYX⟩ ↦ C.mem_extTrace_of_subset h.isBipartition.union_eq
      h.isBipartition.disjoint (C.mem_ideal_iff.mp hC₂).2 (maxSubsets_subset _ hXp) hYC₁ hYX,
      fun hY ↦ ?_⟩
    obtain ⟨X, hXp, hYX⟩ := exists_mem_maxSubsets_subset hY
    exact ⟨hsub hY, X, hXp, hYX⟩
  have hneg : C₁.negBorder (maxSubsets (C.extTrace V₁ V₂ C₂)) =
      minSubsets (C₁.closed \ C.extTrace V₁ V₂ C₂) := by
    rw [negBorder_def, hideal]
  rw [← hneg]
  exact C₁.isDualAntichains_negBorder hBp_sub (isAntichain_maxSubsets _)

end DualAntichains

end ClosureSystem

namespace ImplicationalBase

section DualExtensionCharacterization

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Under an acyclic split `(V₁, V₂)` of a standard implicational base `B`, for every
`C₂ ∈ (B.restrict V₂).closureSystem`, `min(C₁ \ (Ext(C₂) : V₁))` and `max(Ext(C₂) : V₁)` are dual
antichains in `C₁ = (B.restrict V₁).closureSystem`. -/
theorem IsAcyclicSplit.isDualAntichains_extTrace {B : ImplicationalBase V} {V₁ V₂ C₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) :
    let C₁ := (B.restrict V₁).closureSystem
    C₁.IsDualAntichains (minSubsets (C₁.closed \ B.closureSystem.extTrace V₁ V₂ C₂))
      (maxSubsets (B.closureSystem.extTrace V₁ V₂ C₂)) := by
  intro C₁
  have hC₂_ideal : C₂ ∈ B.closureSystem.ideal V₂ := by
    rw [← ClosureSystem.idealClosureSystem_def _ (h.right_mem_closureSystem hstd),
      ← h.restrict_right_closureSystem_eq hstd]
    exact hC₂
  have hdual := (h.closureSystem_isAcyclicSplit hstd).isDualAntichains_extTrace hC₂_ideal
  dsimp only at hdual
  rwa [← h.restrict_left_closureSystem_eq] at hdual

/-- The candidate negative-border generator family
`{cl₁(A) | (A → b) ∈ B.bipartite V₁ V₂, b ∉ C₂}` in `(B.restrict V₁).closureSystem` associated
with `C₂`. -/
def extNegGenerators (B : ImplicationalBase V) (V₁ V₂ C₂ : Finset α) : Finset (Finset α) :=
  ((B.bipartite V₁ V₂).filter fun r ↦ r.conclusion ∉ C₂).image
    fun r ↦ (B.restrict V₁).closureSystem.closure r.premise

theorem extNegGenerators_def (B : ImplicationalBase V) (V₁ V₂ C₂ : Finset α) :
    B.extNegGenerators V₁ V₂ C₂ =
      ((B.bipartite V₁ V₂).filter fun r ↦ r.conclusion ∉ C₂).image
        fun r ↦ (B.restrict V₁).closureSystem.closure r.premise := rfl

@[simp, grind =] theorem mem_extNegGenerators_iff {B : ImplicationalBase V}
    {V₁ V₂ C₂ X : Finset α} :
    X ∈ B.extNegGenerators V₁ V₂ C₂ ↔
      ∃ r ∈ B.bipartite V₁ V₂, r.conclusion ∉ C₂ ∧
        (B.restrict V₁).closureSystem.closure r.premise = X := by
  rw [extNegGenerators_def, Finset.mem_image]
  simp only [Finset.mem_filter, and_assoc]

/-- Every generator in `B.extNegGenerators V₁ V₂ C₂` is closed in
`(B.restrict V₁).closureSystem`. -/
theorem extNegGenerators_subset_closed (B : ImplicationalBase V) (V₁ V₂ C₂ : Finset α) :
    B.extNegGenerators V₁ V₂ C₂ ⊆ (B.restrict V₁).closureSystem.closed := by
  intro X hX; rcases mem_extNegGenerators_iff.mp hX with ⟨r, _, _, rfl⟩
  exact (B.restrict V₁).closureSystem.closure_mem r.premise

/-- In a standard base `B` with acyclic split `(V₁, V₂)`, every generator in
`B.extNegGenerators V₁ V₂ C₂` strictly contains `∅` (and hence admits a lower cover in
`(B.restrict V₁).closureSystem`). -/
theorem IsAcyclicSplit.empty_ssubset_of_mem_extNegGenerators {B : ImplicationalBase V}
    {V₁ V₂ C₂ G : Finset α} (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hG : G ∈ B.extNegGenerators V₁ V₂ C₂) : ∅ ⊂ G := by
  rcases mem_extNegGenerators_iff.mp hG with ⟨r, hr, _, rfl⟩
  obtain ⟨x, hx⟩ := hstd r (B.bipartite_subset_rules V₁ V₂ hr)
  have hne : ((B.restrict V₁).closureSystem.closure r.premise).Nonempty :=
    ⟨x, (B.restrict V₁).closureSystem.subset_closure (h.premise_subset_left hr) hx⟩
  exact ssubset_of_subset_of_ne (Finset.empty_subset _) hne.ne_empty.symm

/-- Every generator in `B.extNegGenerators V₁ V₂ C₂` belongs to
`C₁.closed \ B.closureSystem.extTrace V₁ V₂ C₂`. -/
theorem IsAcyclicSplit.extNegGenerators_subset_sdiff_extTrace {B : ImplicationalBase V}
    {V₁ V₂ C₂ : Finset α} (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) :
    B.extNegGenerators V₁ V₂ C₂ ⊆
      (B.restrict V₁).closureSystem.closed \ B.closureSystem.extTrace V₁ V₂ C₂ := by
  intro G hG
  rcases mem_extNegGenerators_iff.mp hG with ⟨r, hr, hnotC₂, rfl⟩
  rw [Finset.mem_sdiff, ClosureSystem.mem_closed_iff]
  refine ⟨(B.restrict V₁).closureSystem.closure_mem r.premise, fun hext ↦ hnotC₂ ?_⟩
  exact ((h.mem_extTrace_iff hstd hC₂).mp hext).2 r hr
    ((B.restrict V₁).closureSystem.subset_closure (h.premise_subset_left hr))

/-- Characterization of extension traces via `B.extNegGenerators`: for
`X₁ ∈ (B.restrict V₁).closureSystem`, `X₁ ∈ B.closureSystem.extTrace V₁ V₂ C₂` if and only if no
generator `G ∈ B.extNegGenerators V₁ V₂ C₂` is contained in `X₁`. -/
theorem IsAcyclicSplit.mem_extTrace_iff_forall_extNegGenerators_not_subset
    {B : ImplicationalBase V} {V₁ V₂ C₂ X₁ : Finset α} (h : B.IsAcyclicSplit V₁ V₂)
    (hstd : B.IsStandardBase) (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem)
    (hX₁ : X₁ ∈ (B.restrict V₁).closureSystem) :
    X₁ ∈ B.closureSystem.extTrace V₁ V₂ C₂ ↔
      ∀ G ∈ B.extNegGenerators V₁ V₂ C₂, ¬ G ⊆ X₁ := by
  rw [h.mem_extTrace_iff hstd hC₂, and_iff_right hX₁]
  refine ⟨fun hbip G hG hsub ↦ ?_, fun hall r hr hp ↦ ?_⟩
  · rcases mem_extNegGenerators_iff.mp hG with ⟨r, hr, hnotC₂, rfl⟩
    exact hnotC₂ (hbip r hr
      (((B.restrict V₁).closureSystem.subset_closure (h.premise_subset_left hr)).trans hsub))
  · by_contra hnotC₂
    exact hall ((B.restrict V₁).closureSystem.closure r.premise)
      (mem_extNegGenerators_iff.mpr ⟨r, hr, hnotC₂, rfl⟩)
      ((B.restrict V₁).closureSystem.closure_subset_of_mem hX₁ hp)

/-- Negative-border identity for extension traces under an acyclic split of a standard
implicational base: `min(C₁ \ (Ext(C₂) : V₁))` coincides as a `Finset` with
`min(B.extNegGenerators V₁ V₂ C₂)`. -/
theorem IsAcyclicSplit.minSubsets_sdiff_extTrace_eq_minSubsets_extNegGenerators
    {B : ImplicationalBase V} {V₁ V₂ C₂ : Finset α} (h : B.IsAcyclicSplit V₁ V₂)
    (hstd : B.IsStandardBase) (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) :
    minSubsets ((B.restrict V₁).closureSystem.closed \ B.closureSystem.extTrace V₁ V₂ C₂) =
      minSubsets (B.extNegGenerators V₁ V₂ C₂) := by
  let C₁ := (B.restrict V₁).closureSystem
  ext X₁
  constructor
  · intro hBm
    have hX₁C₁ : X₁ ∈ C₁ := (Finset.mem_sdiff.mp (minSubsets_subset _ hBm)).1
    by_contra hnotMin
    by_cases hall : ∀ G ∈ B.extNegGenerators V₁ V₂ C₂, ¬ G ⊆ X₁
    · exact (Finset.mem_sdiff.mp (minSubsets_subset _ hBm)).2
        ((h.mem_extTrace_iff_forall_extNegGenerators_not_subset hstd hC₂ hX₁C₁).mpr hall)
    · push Not at hall
      rcases hall with ⟨G, hG, hGX₁⟩
      by_cases hEq : G = X₁
      · subst hEq
        rw [mem_minSubsets_iff, not_and] at hnotMin
        have hnotMin' := hnotMin hG; push Not at hnotMin'
        rcases hnotMin' with ⟨G', hG', hG'G, hne⟩
        exact hne ((mem_minSubsets_iff.mp hBm).2 G'
          (h.extNegGenerators_subset_sdiff_extTrace hstd hC₂ hG') hG'G)
      · exact hEq ((mem_minSubsets_iff.mp hBm).2 G
          (h.extNegGenerators_subset_sdiff_extTrace hstd hC₂ hG) hGX₁)
  · intro hMinG
    rcases mem_minSubsets_iff.mp hMinG with ⟨hG, hminG⟩
    refine mem_minSubsets_iff.mpr ⟨h.extNegGenerators_subset_sdiff_extTrace hstd hC₂ hG, ?_⟩
    intro C₁' hC₁'sdiff hsub
    by_contra hne
    have hC₁'mem : C₁' ∈ C₁ := (Finset.mem_sdiff.mp hC₁'sdiff).1
    have hallC₁' : ∀ G' ∈ B.extNegGenerators V₁ V₂ C₂, ¬ G' ⊆ C₁' := fun G' hG' hG'sub ↦ by
      have hEq : G' = X₁ := hminG G' hG' (hG'sub.trans hsub)
      exact hne (Finset.Subset.antisymm hsub (hEq ▸ hG'sub))
    exact (Finset.mem_sdiff.mp hC₁'sdiff).2
      ((h.mem_extTrace_iff_forall_extNegGenerators_not_subset hstd hC₂ hC₁'mem).mpr hallC₁')

/-- Elementwise form of the negative-border characterization for extension traces: for every
`C₂ ∈ (B.restrict V₂).closureSystem` and `X₁ : Finset α`, `X₁` belongs to the negative border
`min(C₁ \ (Ext(C₂) : V₁))` if and only if `X₁ ∈ min(B.extNegGenerators V₁ V₂ C₂)`. -/
theorem IsAcyclicSplit.mem_minSubsets_sdiff_extTrace_iff
    {B : ImplicationalBase V} {V₁ V₂ C₂ X₁ : Finset α} (h : B.IsAcyclicSplit V₁ V₂)
    (hstd : B.IsStandardBase) (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) :
    X₁ ∈ minSubsets ((B.restrict V₁).closureSystem.closed \ B.closureSystem.extTrace V₁ V₂ C₂) ↔
      X₁ ∈ minSubsets (B.extNegGenerators V₁ V₂ C₂) := by
  rw [h.minSubsets_sdiff_extTrace_eq_minSubsets_extNegGenerators hstd hC₂]

end DualExtensionCharacterization

section RunningExampleBorders

/-- On the running example base `runningBase` with acyclic split `(runningV₁, runningV₂)` and
`C₂ = {6}`, the positive border `max(Ext({6}) : V₁)` is `{{3}}` and the negative border computed
from `extNegGenerators` is `{{1}, {2}}`. -/
theorem runningBase_borders_six :
    maxSubsets (runningBase.closureSystem.extTrace runningV₁ runningV₂ {6}) = {{3}} ∧
      minSubsets (runningBase.extNegGenerators runningV₁ runningV₂ {6}) = {{1}, {2}} := by
  decide

end RunningExampleBorders

section AcyclicSplitRecognition

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- The finite subtype `{C : Finset α // C ∈ B.premiseComponents}` of premise-connected components
of an implicational base `B`. -/
abbrev PremiseComp (B : ImplicationalBase V) : Type _ :=
  {C : Finset α // C ∈ B.premiseComponents}

theorem premiseComp_def (B : ImplicationalBase V) :
    B.PremiseComp = {C : Finset α // C ∈ B.premiseComponents} := rfl

lemma PremiseComp.isPremiseComponent {B : ImplicationalBase V} (C : B.PremiseComp) :
    B.IsPremiseComponent C.1 := B.mem_premiseComponents_iff.mp C.2

lemma PremiseComp.nonempty {B : ImplicationalBase V} (C : B.PremiseComp) : C.1.Nonempty :=
  C.isPremiseComponent.1

lemma PremiseComp.subset_ground {B : ImplicationalBase V} (C : B.PremiseComp) : C.1 ⊆ V :=
  C.isPremiseComponent.2.1

lemma PremiseComp.disjoint_of_ne {B : ImplicationalBase V} {C₁ C₂ : B.PremiseComp}
    (hne : C₁ ≠ C₂) : Disjoint C₁.1 C₂.1 :=
  B.disjoint_of_isPremiseComponent C₁.isPremiseComponent C₂.isPremiseComponent
    (Subtype.coe_ne_coe.mpr hne)

/-- The premise-connected component `B.premiseCompOf hu` containing a ground element `u ∈ V`. -/
def premiseCompOf (B : ImplicationalBase V) {u : α} (hu : u ∈ V) : B.PremiseComp :=
  ⟨B.premiseComponentOf u,
    B.mem_premiseComponents_iff.mpr (B.isPremiseComponent_premiseComponentOf hu)⟩

theorem premiseCompOf_def (B : ImplicationalBase V) {u : α} (hu : u ∈ V) :
    (B.premiseCompOf hu).1 = B.premiseComponentOf u := rfl

@[simp, grind =] lemma coe_premiseCompOf (B : ImplicationalBase V) {u : α} (hu : u ∈ V) :
    (B.premiseCompOf hu).1 = B.premiseComponentOf u := rfl

lemma mem_premiseCompOf_self (B : ImplicationalBase V) {u : α} (hu : u ∈ V) :
    u ∈ (B.premiseCompOf hu).1 := B.mem_premiseComponentOf_self hu

lemma eq_premiseCompOf_of_mem {B : ImplicationalBase V} {C : B.PremiseComp} {u : α}
    (huC : u ∈ C.1) : C = B.premiseCompOf (C.subset_ground huC) := by
  by_contra hne
  exact Finset.disjoint_left.mp (PremiseComp.disjoint_of_ne hne) huC
    (B.mem_premiseCompOf_self (C.subset_ground huC))

lemma premise_subset_premiseCompOf {B : ImplicationalBase V} {r : Implication α}
    (hr : r ∈ B.rules) {u : α} (hu : u ∈ r.premise) :
    r.premise ⊆ (B.premiseCompOf ((B.subset_ground r hr).1 hu)).1 := by
  intro v hv
  rw [coe_premiseCompOf, mem_premiseComponentOf_iff]
  by_cases huv : u = v
  · exact huv ▸ PremiseConnected.refl ((B.subset_ground r hr).1 hu)
  · exact PremiseConnected.of_step
      ⟨(B.subset_ground r hr).1 hu, (B.subset_ground r hr).1 hv, huv, r, hr, hu, hv⟩

/-- The directed graph on the premise-connected components of `B`, with an arc from `C₁` to `C₂`
(`C₁ ≠ C₂`) whenever some implication `r ∈ B.rules` satisfies `r.premise ⊆ C₁.1` and
`r.conclusion ∈ C₂.1`. -/
def premiseComponentDigraph (B : ImplicationalBase V) : Digraph B.PremiseComp where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ r ∈ B.rules, r.premise ⊆ C₁.1 ∧ r.conclusion ∈ C₂.1

theorem premiseComponentDigraph_def (B : ImplicationalBase V) (C₁ C₂ : B.PremiseComp) :
    B.premiseComponentDigraph.Adj C₁ C₂ =
      (C₁ ≠ C₂ ∧ ∃ r ∈ B.rules, r.premise ⊆ C₁.1 ∧ r.conclusion ∈ C₂.1) := rfl

@[simp, grind =] theorem premiseComponentDigraph_adj (B : ImplicationalBase V)
    (C₁ C₂ : B.PremiseComp) :
    B.premiseComponentDigraph.Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ r ∈ B.rules, r.premise ⊆ C₁.1 ∧ r.conclusion ∈ C₂.1 := Iff.rfl

/-- Decidable adjacency on `B.premiseComponentDigraph`. -/
instance instDecidableRelPremiseComponentDigraphAdj (B : ImplicationalBase V) :
    DecidableRel B.premiseComponentDigraph.Adj :=
  fun C₁ C₂ ↦ inferInstanceAs
    (Decidable (C₁ ≠ C₂ ∧ ∃ r ∈ B.rules, r.premise ⊆ C₁.1 ∧ r.conclusion ∈ C₂.1))

theorem isLoopless_premiseComponentDigraph (B : ImplicationalBase V) :
    B.premiseComponentDigraph.IsLoopless := fun _ h ↦ h.1 rfl

/-- Finite enumeration of the strongly connected components of `B.premiseComponentDigraph`. -/
noncomputable instance instFintypePremiseComponentDigraphSCC (B : ImplicationalBase V) :
    Fintype B.premiseComponentDigraph.SCC := Fintype.ofFinite _

/-- Classical decidable equality on `B.premiseComponentDigraph.SCC`. -/
noncomputable instance instDecidableEqPremiseComponentDigraphSCC (B : ImplicationalBase V) :
    DecidableEq B.premiseComponentDigraph.SCC := Classical.decEq _

/-- The ground-vertex subset `⋃_{C ∈ S} C` covered by a strongly connected component
`S : B.premiseComponentDigraph.SCC`. -/
noncomputable def sccVertices (B : ImplicationalBase V)
    (S : B.premiseComponentDigraph.SCC) : Finset α :=
  S.finset.biUnion Subtype.val

theorem sccVertices_def (B : ImplicationalBase V) (S : B.premiseComponentDigraph.SCC) :
    B.sccVertices S = S.finset.biUnion Subtype.val := rfl

@[simp, grind =] theorem mem_sccVertices_iff {B : ImplicationalBase V}
    {S : B.premiseComponentDigraph.SCC} {x : α} :
    x ∈ B.sccVertices S ↔
      ∃ C : B.PremiseComp, B.premiseComponentDigraph.toSCC C = S ∧ x ∈ C.1 := by
  rw [sccVertices_def, Finset.mem_biUnion]; simp only [Digraph.SCC.mem_finset]

/-- A ground element `x ∈ V` lies in `B.sccVertices S` if and only if its premise component
`B.premiseCompOf hx` maps to `S` under `toSCC`. -/
theorem mem_sccVertices_iff_toSCC_premiseCompOf {B : ImplicationalBase V}
    {S : B.premiseComponentDigraph.SCC} {x : α} (hx : x ∈ V) :
    x ∈ B.sccVertices S ↔ B.premiseComponentDigraph.toSCC (B.premiseCompOf hx) = S := by
  rw [mem_sccVertices_iff]
  refine ⟨fun ⟨C, hCS, hxC⟩ ↦ ?_, fun hEq ↦ ⟨B.premiseCompOf hx, hEq, B.mem_premiseCompOf_self hx⟩⟩
  rw [eq_premiseCompOf_of_mem hxC] at hCS; exact hCS

theorem sccVertices_subset_ground (B : ImplicationalBase V)
    (S : B.premiseComponentDigraph.SCC) : B.sccVertices S ⊆ V := by
  intro x hx; rcases mem_sccVertices_iff.mp hx with ⟨C, -, hxC⟩; exact C.subset_ground hxC

theorem sccVertices_nonempty (B : ImplicationalBase V)
    (S : B.premiseComponentDigraph.SCC) : (B.sccVertices S).Nonempty := by
  obtain ⟨C, hCS⟩ := S.finset_nonempty
  obtain ⟨x, hxC⟩ := C.nonempty
  exact ⟨x, mem_sccVertices_iff.mpr ⟨C, Digraph.SCC.mem_finset.mp hCS, hxC⟩⟩

theorem disjoint_sccVertices_of_ne {B : ImplicationalBase V}
    {S₁ S₂ : B.premiseComponentDigraph.SCC} (hne : S₁ ≠ S₂) :
    Disjoint (B.sccVertices S₁) (B.sccVertices S₂) := by
  rw [Finset.disjoint_left]; intro x h₁ h₂
  have hx : x ∈ V := B.sccVertices_subset_ground S₁ h₁
  exact hne (((B.mem_sccVertices_iff_toSCC_premiseCompOf hx).mp h₁).symm.trans
    ((B.mem_sccVertices_iff_toSCC_premiseCompOf hx).mp h₂))

theorem pairwiseDisjoint_sccVertices (B : ImplicationalBase V) :
    (Set.univ : Set B.premiseComponentDigraph.SCC).PairwiseDisjoint B.sccVertices :=
  fun _ _ _ _ hne ↦ B.disjoint_sccVertices_of_ne hne

theorem biUnion_univ_sccVertices (B : ImplicationalBase V) :
    (Finset.univ : Finset B.premiseComponentDigraph.SCC).biUnion B.sccVertices = V := by
  ext x; rw [Finset.mem_biUnion]
  exact ⟨fun ⟨S, _, hx⟩ ↦ B.sccVertices_subset_ground S hx,
    fun hx ↦ ⟨B.premiseComponentDigraph.toSCC (B.premiseCompOf hx), Finset.mem_univ _,
      (B.mem_sccVertices_iff_toSCC_premiseCompOf hx).mpr rfl⟩⟩

private lemma premiseComp_subset_left_of_mem {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) {C : B.PremiseComp} {x : α} (hxC : x ∈ C.1) (hx₁ : x ∈ V₁) :
    C.1 ⊆ V₁ := by
  intro y hyC
  have hyV : y ∈ V₁ ∪ V₂ := h.isBipartition.union_eq ▸ C.subset_ground hyC
  exact (Finset.mem_union.mp hyV).resolve_right fun hy₂ ↦
    h.not_premiseConnected hx₁ hy₂ (C.isPremiseComponent.2.2.1 x hxC y hyC)

private lemma premiseComp_subset_left_of_reflTransGen {B : ImplicationalBase V}
    {V₁ V₂ : Finset α} (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase) :
    ∀ {C₁ C₂ : B.PremiseComp},
      Relation.ReflTransGen B.premiseComponentDigraph.Adj C₁ C₂ → C₂.1 ⊆ V₁ → C₁.1 ⊆ V₁ := by
  intro C₁ C₂ hrt
  induction hrt with
  | refl => exact id
  | @tail A D _ hadj ih =>
    intro hDV₁
    apply ih
    rcases hadj with ⟨_, r, hr, hpA, hcD⟩
    obtain ⟨u, huP⟩ := hstd r hr
    have huV : u ∈ V₁ ∪ V₂ := h.isBipartition.union_eq ▸ A.subset_ground (hpA huP)
    rcases Finset.mem_union.mp huV with hu₁ | hu₂
    · exact premiseComp_subset_left_of_mem h.isSplit (hpA huP) hu₁
    · have hAV₂ : A.1 ⊆ V₂ := premiseComp_subset_left_of_mem h.isSplit.symm (hpA huP) hu₂
      have hrb : r ∈ B.bipartite V₁ V₂ :=
        mem_bipartite_iff.mpr ⟨hr, Or.inr ⟨hpA.trans hAV₂, hDV₁ hcD⟩⟩
      exact False.elim (Finset.disjoint_left.mp h.isBipartition.disjoint
        (h.premise_subset_left hrb huP) hu₂)

/-- Topological-cut characterization of acyclic splits in a standard implicational base `B`:
`(V₁, V₂)` is an acyclic split of `B` if and only if `(V₁, V₂)` is a non-trivial bipartition of `V`
given by `(U.biUnion B.sccVertices, (Finset.univ \ U).biUnion B.sccVertices)` for a non-empty
proper lower (initial) set `U` in the reachability order on `B.premiseComponentDigraph.SCC`. -/
theorem isAcyclicSplit_iff_exists_lower_scc_cut {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    {V₁ V₂ : Finset α} :
    B.IsAcyclicSplit V₁ V₂ ↔
      ClosureSystem.IsBipartition V V₁ V₂ ∧
        ∃ U : Finset B.premiseComponentDigraph.SCC,
          U.Nonempty ∧ U ≠ Finset.univ ∧
          (∀ S₁ S₂ : B.premiseComponentDigraph.SCC, S₁ ≤ S₂ → S₂ ∈ U → S₁ ∈ U) ∧
          V₁ = U.biUnion B.sccVertices ∧
          V₂ = (Finset.univ \ U).biUnion B.sccVertices := by
  constructor
  · intro h
    classical
    have hbip := h.isBipartition
    let U : Finset B.premiseComponentDigraph.SCC :=
      Finset.univ.filter fun S ↦ B.sccVertices S ⊆ V₁
    have hmemU : ∀ {x : α} (hx : x ∈ V),
        x ∈ V₁ ↔ B.premiseComponentDigraph.toSCC (B.premiseCompOf hx) ∈ U := by
      intro x hx
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hx₁ y hy ↦ ?_, fun hsub ↦
        hsub ((B.mem_sccVertices_iff_toSCC_premiseCompOf hx).mpr rfl)⟩
      rcases mem_sccVertices_iff.mp hy with ⟨C, hCeq, hyC⟩
      have hrt : Relation.ReflTransGen B.premiseComponentDigraph.Adj C (B.premiseCompOf hx) :=
        (Digraph.toSCC_eq_iff.mp hCeq).1
      exact premiseComp_subset_left_of_reflTransGen h hstd hrt
        (premiseComp_subset_left_of_mem h.isSplit (B.mem_premiseCompOf_self hx) hx₁) hyC
    have hV₁ : V₁ = U.biUnion B.sccVertices := by
      ext x; rw [Finset.mem_biUnion]
      refine ⟨fun hx₁ ↦ ?_, fun ⟨S, hSU, hxS⟩ ↦ (Finset.mem_filter.mp hSU).2 hxS⟩
      have hx : x ∈ V := hbip.subset_left hx₁
      exact ⟨_, (hmemU hx).mp hx₁, (B.mem_sccVertices_iff_toSCC_premiseCompOf hx).mpr rfl⟩
    have hV₂ : V₂ = (Finset.univ \ U).biUnion B.sccVertices := by
      ext x; rw [Finset.mem_biUnion]
      refine ⟨fun hx₂ ↦ ?_, fun ⟨S, hSU, hxS⟩ ↦ ?_⟩
      · have hx : x ∈ V := hbip.subset_right hx₂
        have hxnot₁ : x ∉ V₁ := Finset.disjoint_right.mp hbip.disjoint hx₂
        exact ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt (hmemU hx).mpr hxnot₁⟩,
          (B.mem_sccVertices_iff_toSCC_premiseCompOf hx).mpr rfl⟩
      · have hx : x ∈ V := B.sccVertices_subset_ground S hxS
        have hEq := (B.mem_sccVertices_iff_toSCC_premiseCompOf hx).mp hxS
        have hxnot₁ : x ∉ V₁ := fun hx₁ ↦
          (Finset.mem_sdiff.mp hSU).2 (hEq ▸ (hmemU hx).mp hx₁)
        exact (Finset.mem_union.mp (hbip.union_eq ▸ hx)).resolve_left hxnot₁
    obtain ⟨x₁, hx₁⟩ := hbip.left_nonempty
    obtain ⟨x₂, hx₂⟩ := hbip.right_nonempty
    have hx₂not₁ : x₂ ∉ V₁ := Finset.disjoint_right.mp hbip.disjoint hx₂
    refine ⟨hbip, U, ⟨_, (hmemU (hbip.subset_left hx₁)).mp hx₁⟩, fun hUuniv ↦ hx₂not₁
      ((hmemU (hbip.subset_right hx₂)).mpr (hUuniv ▸ Finset.mem_univ _)), ?_, hV₁, hV₂⟩
    intro S₁ S₂ hle hS₂U
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hS₂U ⊢
    obtain ⟨C₂, rfl⟩ := B.premiseComponentDigraph.toSCC_surjective S₂
    have hC₂V₁ : C₂.1 ⊆ V₁ := fun y hy ↦ hS₂U (mem_sccVertices_iff.mpr ⟨C₂, rfl, hy⟩)
    intro z hz
    rcases mem_sccVertices_iff.mp hz with ⟨C₁, rfl, hzC₁⟩
    exact premiseComp_subset_left_of_reflTransGen h hstd (Digraph.toSCC_le_iff.mp hle) hC₂V₁ hzC₁
  · rintro ⟨hbip, U, _, _, hlower, rfl, rfl⟩
    have hsplit :
        B.IsSplit (U.biUnion B.sccVertices) ((Finset.univ \ U).biUnion B.sccVertices) := by
      refine ⟨hbip, fun r hr ↦ ?_⟩
      obtain ⟨u, huP⟩ := hstd r hr
      have huV : u ∈ V := (B.subset_ground r hr).1 huP
      let S := B.premiseComponentDigraph.toSCC (B.premiseCompOf huV)
      have hsubS : r.premise ⊆ B.sccVertices S := fun v hv ↦ mem_sccVertices_iff.mpr
        ⟨B.premiseCompOf huV, rfl, B.premise_subset_premiseCompOf hr huP hv⟩
      by_cases hSU : S ∈ U
      · exact Or.inl (hsubS.trans (Finset.subset_biUnion_of_mem B.sccVertices hSU))
      · exact Or.inr (hsubS.trans (Finset.subset_biUnion_of_mem B.sccVertices
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ S, hSU⟩)))
    refine ⟨hsplit, fun r hr ↦ ?_⟩
    rcases (mem_bipartite_iff.mp hr).2 with ⟨hp₁, _⟩ | ⟨hp₂, hc₁⟩
    · exact hp₁
    · obtain ⟨u, huP⟩ := hstd r (B.bipartite_subset_rules _ _ hr)
      have huV : u ∈ V := (B.subset_ground r (B.bipartite_subset_rules _ _ hr)).1 huP
      rcases Finset.mem_biUnion.mp (hp₂ huP) with ⟨S₁, hS₁diff, huS₁⟩
      rcases Finset.mem_biUnion.mp hc₁ with ⟨S₂, hS₂U, hcS₂⟩
      have hS₁eq : B.premiseComponentDigraph.toSCC (B.premiseCompOf huV) = S₁ :=
        (B.mem_sccVertices_iff_toSCC_premiseCompOf huV).mp huS₁
      have hcV : r.conclusion ∈ V := (B.subset_ground r (B.bipartite_subset_rules _ _ hr)).2
      have hS₂eq : B.premiseComponentDigraph.toSCC (B.premiseCompOf hcV) = S₂ :=
        (B.mem_sccVertices_iff_toSCC_premiseCompOf hcV).mp hcS₂
      have hS₁notU : S₁ ∉ U := (Finset.mem_sdiff.mp hS₁diff).2
      have hneC : B.premiseCompOf huV ≠ B.premiseCompOf hcV := fun hEq ↦
        hS₁notU (hS₁eq ▸ hEq ▸ hS₂eq.symm ▸ hS₂U)
      have hadj : B.premiseComponentDigraph.Adj (B.premiseCompOf huV) (B.premiseCompOf hcV) :=
        ⟨hneC, r, B.bipartite_subset_rules _ _ hr,
          B.premise_subset_premiseCompOf (B.bipartite_subset_rules _ _ hr) huP,
          B.mem_premiseCompOf_self hcV⟩
      have hle : S₁ ≤ S₂ := hS₁eq ▸ hS₂eq ▸ Digraph.toSCC_le_of_adj hadj
      exact False.elim (hS₁notU (hlower S₁ S₂ hle hS₂U))

/-- Separating any sink strongly connected component `S` of `B.premiseComponentDigraph` as the
right part `V₂ = B.sccVertices S` with `V₁ = V \ B.sccVertices S` yields an acyclic split of `B`
whenever `2 ≤ Fintype.card B.premiseComponentDigraph.SCC`. -/
theorem isAcyclicSplit_sdiff_sccVertices_of_isSink {B : ImplicationalBase V}
    {S : B.premiseComponentDigraph.SCC} (hS : S.IsSink)
    (hcard : 2 ≤ Fintype.card B.premiseComponentDigraph.SCC) :
    B.IsAcyclicSplit (V \ B.sccVertices S) (B.sccVertices S) := by
  have hsubV : B.sccVertices S ⊆ V := B.sccVertices_subset_ground S
  have hlt : 1 < Fintype.card B.premiseComponentDigraph.SCC := by omega
  obtain ⟨S₁, S₂, hS₁S₂⟩ := Fintype.one_lt_card_iff.mp hlt
  obtain ⟨T, hTS⟩ : ∃ T : B.premiseComponentDigraph.SCC, T ≠ S := by
    by_cases h₁ : S₁ = S
    · exact ⟨S₂, h₁ ▸ hS₁S₂.symm⟩
    · exact ⟨S₁, h₁⟩
  obtain ⟨z, hzT⟩ := B.sccVertices_nonempty T
  have hzdiff : z ∈ V \ B.sccVertices S := Finset.mem_sdiff.mpr
    ⟨B.sccVertices_subset_ground T hzT,
      Finset.disjoint_left.mp (B.disjoint_sccVertices_of_ne hTS) hzT⟩
  have hbip : ClosureSystem.IsBipartition V (V \ B.sccVertices S) (B.sccVertices S) :=
    ⟨Finset.sdiff_union_of_subset hsubV, Finset.sdiff_disjoint, ⟨z, hzdiff⟩,
      B.sccVertices_nonempty S⟩
  have hsplit : B.IsSplit (V \ B.sccVertices S) (B.sccVertices S) := by
    refine ⟨hbip, fun r hr ↦ ?_⟩
    rcases r.premise.eq_empty_or_nonempty with hemp | ⟨u, huP⟩
    · exact Or.inl (hemp ▸ Finset.empty_subset _)
    · have huV : u ∈ V := (B.subset_ground r hr).1 huP
      let Su := B.premiseComponentDigraph.toSCC (B.premiseCompOf huV)
      have hsubSu : r.premise ⊆ B.sccVertices Su := fun v hv ↦ mem_sccVertices_iff.mpr
        ⟨B.premiseCompOf huV, rfl, B.premise_subset_premiseCompOf hr huP hv⟩
      by_cases hEq : Su = S
      · exact Or.inr (hEq ▸ hsubSu)
      · exact Or.inl (hsubSu.trans fun v hv ↦ Finset.mem_sdiff.mpr
          ⟨B.sccVertices_subset_ground Su hv,
            Finset.disjoint_left.mp (B.disjoint_sccVertices_of_ne hEq) hv⟩)
  refine ⟨hsplit, fun r hr ↦ ?_⟩
  rcases r.premise.eq_empty_or_nonempty with hemp | ⟨u, huP⟩
  · exact hemp ▸ Finset.empty_subset _
  · rcases (mem_bipartite_iff.mp hr).2 with ⟨hp₁, _⟩ | ⟨hp₂, hc₁⟩
    · exact hp₁
    · have hrB := B.bipartite_subset_rules _ _ hr
      have huV : u ∈ V := (B.subset_ground r hrB).1 huP
      have hcV : r.conclusion ∈ V := (B.subset_ground r hrB).2
      have huS : B.premiseComponentDigraph.toSCC (B.premiseCompOf huV) = S :=
        (B.mem_sccVertices_iff_toSCC_premiseCompOf huV).mp (hp₂ huP)
      have hcNotS : B.premiseComponentDigraph.toSCC (B.premiseCompOf hcV) ≠ S := fun hEq ↦
        (Finset.mem_sdiff.mp hc₁).2 ((B.mem_sccVertices_iff_toSCC_premiseCompOf hcV).mpr hEq)
      have hneC : B.premiseCompOf huV ≠ B.premiseCompOf hcV := fun hEq ↦
        hcNotS (hEq ▸ huS)
      have hadj : B.premiseComponentDigraph.Adj (B.premiseCompOf huV) (B.premiseCompOf hcV) :=
        ⟨hneC, r, hrB, B.premise_subset_premiseCompOf hrB huP, B.mem_premiseCompOf_self hcV⟩
      exact False.elim (hcNotS (hS.mem_carrier_of_adj huS hadj))

/-- Strongly connected component characterization of acyclic splittability: a standard implicational
base `B` admits an acyclic split if and only if `B.premiseComponentDigraph` has at least two
strongly connected components. -/
theorem hasAcyclicSplit_iff_two_le_card_scc {B : ImplicationalBase V} (hstd : B.IsStandardBase) :
    B.HasAcyclicSplit ↔ 2 ≤ Fintype.card B.premiseComponentDigraph.SCC := by
  refine ⟨fun ⟨V₁, V₂, h⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · rcases (isAcyclicSplit_iff_exists_lower_scc_cut hstd).mp h with
      ⟨_, U, ⟨S₁, hS₁U⟩, hUuniv, -, -, -⟩
    have hnot : ∃ S₂ : B.premiseComponentDigraph.SCC, S₂ ∉ U := by
      by_contra hall; push Not at hall
      exact hUuniv (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨S₂, hS₂notU⟩ := hnot
    have hne : S₁ ≠ S₂ := fun hEq ↦ hS₂notU (hEq ▸ hS₁U)
    have hlt : 1 < Fintype.card B.premiseComponentDigraph.SCC :=
      Fintype.one_lt_card_iff.mpr ⟨S₁, S₂, hne⟩
    omega
  · have hpos : 0 < Fintype.card B.premiseComponentDigraph.SCC := by omega
    obtain ⟨C₀⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨S, hS, _⟩ := B.premiseComponentDigraph.exists_isSink_le C₀
    exact ⟨V \ B.sccVertices S, B.sccVertices S,
      isAcyclicSplit_sdiff_sccVertices_of_isSink hS hcard⟩

/-- Constructive sink-cut finder for acyclic splits: when `B.premiseComponentDigraph` has at least
two strongly connected components, selects a sink strongly connected component `S` and returns
`some (V \ B.sccVertices S, B.sccVertices S)`, and returns `none` otherwise. -/
noncomputable def findAcyclicSplit (B : ImplicationalBase V) :
    Option (Finset α × Finset α) :=
  if h : 2 ≤ Fintype.card B.premiseComponentDigraph.SCC then
    let C₀ : B.premiseComponentDigraph.SCC := (Fintype.card_pos_iff.mp (by omega)).some
    let S : B.premiseComponentDigraph.SCC :=
      (B.premiseComponentDigraph.exists_isSink_le C₀).choose
    some (V \ B.sccVertices S, B.sccVertices S)
  else
    none

theorem findAcyclicSplit_def (B : ImplicationalBase V) :
    B.findAcyclicSplit =
      if h : 2 ≤ Fintype.card B.premiseComponentDigraph.SCC then
        let C₀ : B.premiseComponentDigraph.SCC := (Fintype.card_pos_iff.mp (by omega)).some
        let S : B.premiseComponentDigraph.SCC :=
          (B.premiseComponentDigraph.exists_isSink_le C₀).choose
        some (V \ B.sccVertices S, B.sccVertices S)
      else
        none := rfl

@[simp] theorem findAcyclicSplit_isSome_iff_two_le_card_scc (B : ImplicationalBase V) :
    B.findAcyclicSplit.isSome ↔ 2 ≤ Fintype.card B.premiseComponentDigraph.SCC := by
  rw [findAcyclicSplit_def]; split_ifs with h <;> simp [h]

@[simp] theorem findAcyclicSplit_eq_none_iff (B : ImplicationalBase V) :
    B.findAcyclicSplit = none ↔ Fintype.card B.premiseComponentDigraph.SCC < 2 := by
  rw [findAcyclicSplit_def]; split_ifs with h
  · simp only [false_iff]; omega
  · simp only [true_iff]; omega

/-- Whenever `B.findAcyclicSplit` returns `some (V₁, V₂)`, `(V₁, V₂)` is an acyclic split of `B`. -/
theorem isAcyclicSplit_of_findAcyclicSplit_eq_some {B : ImplicationalBase V}
    {V₁ V₂ : Finset α} (h : B.findAcyclicSplit = some (V₁, V₂)) :
    B.IsAcyclicSplit V₁ V₂ := by
  rw [findAcyclicSplit_def] at h
  split_ifs at h with hcard
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
  have hpos : 0 < Fintype.card B.premiseComponentDigraph.SCC := by omega
  have hS :=
    (B.premiseComponentDigraph.exists_isSink_le (Fintype.card_pos_iff.mp hpos).some).choose_spec.1
  exact isAcyclicSplit_sdiff_sccVertices_of_isSink hS hcard

/-- For any standard implicational base `B`, `B.findAcyclicSplit` succeeds (`isSome`) if and only
if `B` admits an acyclic split. -/
theorem findAcyclicSplit_isSome_iff_hasAcyclicSplit {B : ImplicationalBase V}
    (hstd : B.IsStandardBase) :
    B.findAcyclicSplit.isSome ↔ B.HasAcyclicSplit :=
  (B.findAcyclicSplit_isSome_iff_two_le_card_scc).trans
    (hasAcyclicSplit_iff_two_le_card_scc hstd).symm

end AcyclicSplitRecognition

section SCCBipartitionCounterexample

/-- Ground set `{1, 2, 3} ⊂ ℕ` of the non-topological strongly connected component bipartition
counterexample. -/
def sccCounterexampleGround : Finset ℕ := {1, 2, 3}

theorem sccCounterexampleGround_def : sccCounterexampleGround = ({1, 2, 3} : Finset ℕ) := rfl

/-- Rule set `{1 → 2, 2 → 3}` over `{1, 2, 3}`. -/
def sccCounterexampleRules : Finset (Implication ℕ) := {⟨{1}, 2⟩, ⟨{2}, 3⟩}

theorem sccCounterexampleRules_def :
    sccCounterexampleRules = ({⟨{1}, 2⟩, ⟨{2}, 3⟩} : Finset (Implication ℕ)) := rfl

/-- Standard acyclic implicational base `Σ = {1 → 2, 2 → 3}` over `V = {1, 2, 3}` showing that an
arbitrary non-trivial bipartition of the strongly connected components of `premiseComponentDigraph`
need not represent an acyclic split. -/
def sccCounterexampleBase : ImplicationalBase sccCounterexampleGround where
  rules := sccCounterexampleRules
  subset_ground := by decide

theorem sccCounterexampleBase_def : sccCounterexampleBase.rules = sccCounterexampleRules := rfl

theorem sccCounterexampleBase_isStandardBase : sccCounterexampleBase.IsStandardBase := by decide

theorem sccCounterexampleBase_isLoopFree : sccCounterexampleBase.IsLoopFree := by decide

theorem sccCounterexampleBase_closureSystem_isStandard :
    sccCounterexampleBase.closureSystem.IsStandard := by decide

private lemma sccCounterexampleBase_lt_of_isImpStep {u v : ℕ}
    (h : sccCounterexampleBase.IsImpStep u v) : u < v := by
  rcases h with ⟨r, hr, hu, rfl⟩
  simp only [sccCounterexampleBase_def, sccCounterexampleRules_def, Finset.mem_insert,
    Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> simp only [Finset.mem_singleton] at hu <;> subst hu <;> decide

private lemma sccCounterexampleBase_lt_of_transGen {u v : ℕ}
    (h : Relation.TransGen sccCounterexampleBase.IsImpStep u v) : u < v := by
  induction h with
  | single hs => exact sccCounterexampleBase_lt_of_isImpStep hs
  | tail _ hs ih => exact ih.trans (sccCounterexampleBase_lt_of_isImpStep hs)

theorem sccCounterexampleBase_isAcyclic : sccCounterexampleBase.IsAcyclic :=
  fun u _ hcyc ↦ Nat.lt_irrefl u (sccCounterexampleBase_lt_of_transGen hcyc)

theorem sccCounterexampleBase_premiseComponents :
    sccCounterexampleBase.premiseComponents = {{1}, {2}, {3}} := by decide

private lemma sccCounterexampleBase_adj_sum_lt :
    ∀ C₁ C₂ : sccCounterexampleBase.PremiseComp,
      sccCounterexampleBase.premiseComponentDigraph.Adj C₁ C₂ →
        C₁.1.sum id < C₂.1.sum id := by decide

private lemma sccCounterexampleBase_transGen_sum_lt
    {C₁ C₂ : sccCounterexampleBase.PremiseComp}
    (h : Relation.TransGen sccCounterexampleBase.premiseComponentDigraph.Adj C₁ C₂) :
    C₁.1.sum id < C₂.1.sum id := by
  induction h with
  | single hadj => exact sccCounterexampleBase_adj_sum_lt _ _ hadj
  | tail _ hadj ih => exact ih.trans (sccCounterexampleBase_adj_sum_lt _ _ hadj)

/-- The premise-component digraph of `sccCounterexampleBase` is acyclic (`{1} → {2} → {3}`). -/
theorem sccCounterexampleBase_premiseComponentDigraph_isAcyclic :
    sccCounterexampleBase.premiseComponentDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun C hcyc ↦
    Nat.lt_irrefl (C.1.sum id) (sccCounterexampleBase_transGen_sum_lt hcyc)

/-- Canonical bijection between the three singleton premise components of `sccCounterexampleBase`
and the strongly connected components of its premise-component digraph. -/
noncomputable def sccCounterexampleSCCEquiv :
    sccCounterexampleBase.PremiseComp ≃ sccCounterexampleBase.premiseComponentDigraph.SCC :=
  Equiv.ofBijective sccCounterexampleBase.premiseComponentDigraph.toSCC
    ⟨fun _ _ hEq ↦ sccCounterexampleBase_premiseComponentDigraph_isAcyclic.eq_of_reflTransGen
        (Digraph.toSCC_eq_iff.mp hEq).1 (Digraph.toSCC_eq_iff.mp hEq).2,
      sccCounterexampleBase.premiseComponentDigraph.toSCC_surjective⟩

theorem sccCounterexampleSCCEquiv_apply (C : sccCounterexampleBase.PremiseComp) :
    sccCounterexampleSCCEquiv C = sccCounterexampleBase.premiseComponentDigraph.toSCC C := rfl

/-- `sccCounterexampleBase.premiseComponentDigraph` has exactly `3` strongly connected components
(`{1}`, `{2}`, and `{3}`). -/
theorem card_sccCounterexampleBase_scc :
    Fintype.card sccCounterexampleBase.premiseComponentDigraph.SCC = 3 := by
  rw [← Fintype.card_congr sccCounterexampleSCCEquiv]
  decide

/-- For every singleton premise component `C` of `sccCounterexampleBase`, the ground-vertex set of
its strongly connected component equals `C.1`. -/
theorem sccCounterexampleBase_sccVertices_toSCC (C : sccCounterexampleBase.PremiseComp) :
    sccCounterexampleBase.sccVertices (sccCounterexampleBase.premiseComponentDigraph.toSCC C) =
      C.1 := by
  ext x; rw [mem_sccVertices_iff]
  refine ⟨fun ⟨C', hEq, hx⟩ ↦ ?_, fun hx ↦ ⟨C, rfl, hx⟩⟩
  have hCC' : C' = C := sccCounterexampleSCCEquiv.injective hEq
  exact hCC' ▸ hx

/-- `{1, 3}` and `{2}` form a split of `sccCounterexampleBase` grouping the two strongly connected
components `{1}` and `{3}` against `{2}`. -/
theorem sccCounterexampleBase_isSplit_one_three_two :
    sccCounterexampleBase.IsSplit {1, 3} {2} := by decide

/-- Grouping the strongly connected components `{1}` and `{3}` against `{2}` yields a non-trivial
bipartition of `sccCounterexampleBase.premiseComponentDigraph.SCC` whose induced vertex partition
`({1, 3}, {2})` is not an acyclic split in either orientation. -/
theorem not_isAcyclicSplit_sccCounterexampleBase_one_three_two :
    (∃ U : Finset sccCounterexampleBase.premiseComponentDigraph.SCC,
      U.Nonempty ∧ U ≠ Finset.univ ∧
        U.biUnion sccCounterexampleBase.sccVertices = {1, 3} ∧
        (Finset.univ \ U).biUnion sccCounterexampleBase.sccVertices = {2}) ∧
      ¬ sccCounterexampleBase.IsAcyclicSplit {1, 3} {2} ∧
      ¬ sccCounterexampleBase.IsAcyclicSplit {2} {1, 3} := by
  refine ⟨?_, by decide, by decide⟩
  let C₁ : sccCounterexampleBase.PremiseComp := ⟨{1}, by decide⟩
  let C₂ : sccCounterexampleBase.PremiseComp := ⟨{2}, by decide⟩
  let C₃ : sccCounterexampleBase.PremiseComp := ⟨{3}, by decide⟩
  let S₁ := sccCounterexampleBase.premiseComponentDigraph.toSCC C₁
  let S₂ := sccCounterexampleBase.premiseComponentDigraph.toSCC C₂
  let S₃ := sccCounterexampleBase.premiseComponentDigraph.toSCC C₃
  have h12 : S₁ ≠ S₂ := fun h ↦
    absurd (congrArg Subtype.val (sccCounterexampleSCCEquiv.injective h)) (by decide)
  have h32 : S₃ ≠ S₂ := fun h ↦
    absurd (congrArg Subtype.val (sccCounterexampleSCCEquiv.injective h)) (by decide)
  refine ⟨{S₁, S₃}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
  · intro hU
    have hmem : S₂ ∈ ({S₁, S₃} : Finset _) := hU ▸ Finset.mem_univ S₂
    rcases Finset.mem_insert.mp hmem with h21 | h23
    · exact h12 h21.symm
    · exact h32 (Finset.mem_singleton.mp h23).symm
  · rw [Finset.biUnion_insert, Finset.singleton_biUnion,
      sccCounterexampleBase_sccVertices_toSCC C₁, sccCounterexampleBase_sccVertices_toSCC C₃]
    decide
  · have hdiff : Finset.univ \ ({S₁, S₃} : Finset _) = {S₂} := by
      ext S; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      obtain ⟨C, rfl⟩ := sccCounterexampleBase.premiseComponentDigraph.toSCC_surjective S
      have hmem : C.1 ∈ ({{1}, {2}, {3}} : Finset (Finset ℕ)) :=
        sccCounterexampleBase_premiseComponents ▸ C.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · have hC : C = C₁ := Subtype.ext h1
        rw [hC]; simp [S₁, h12]
      · have hC : C = C₂ := Subtype.ext h2
        rw [hC]; simp [S₂, h12.symm, h32.symm]
      · have hC : C = C₃ := Subtype.ext h3
        rw [hC]; simp [S₃, h32]
    rw [hdiff, Finset.singleton_biUnion, sccCounterexampleBase_sccVertices_toSCC C₂]

/-- By contrast, both topological cuts `({1}, {2, 3})` and `({1, 2}, {3})` of the condensation
chain `{1} → {2} → {3}` are acyclic splits of `sccCounterexampleBase`. -/
theorem isAcyclicSplit_sccCounterexampleBase_topological_cuts :
    sccCounterexampleBase.IsAcyclicSplit {1} {2, 3} ∧
      sccCounterexampleBase.IsAcyclicSplit {1, 2} {3} := by decide

end SCCBipartitionCounterexample

end ImplicationalBase

end Papers.arxiv_2202_05536
