module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Dániel Gerbner, Anastasia
   Halfpap, "On the number of $A$-transversals in hypergraphs", arXiv:2211.14101 (v1, 2022-11-25),
   https://arxiv.org/abs/2211.14101. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $A$-Transversals, Strong Independence, and Extremal Hypergraph Counts

This module establishes the core definitions, counting invariants, structural equivalences, and
extremal functions for $A$-transversals and maximal $A$-transversals in finite $r$-uniform
hypergraphs, formalized under standard Lean axioms on `TauCeti.UniformHypergraph` and
`SimpleGraph`.

## Main declarations

- **$A$-transversals and maximal $A$-transversals**:
  `IsATransversal`, `IsMaximalATransversal`, `aTransversalFinsets`, `aTransversalCount`,
  `maximalATransversalFinsets`, `maximalATransversalCount`, `exists_isMaximalATransversal_superset`.
- **Hypergraph independence, strong independence (`MSIS`), $k$-partiteness, and non-isolation**:
  `IsHypergraphIndep`, `isHypergraphIndep_iff_isStrongIndep`, `IsStronglyIndep`,
  `IsMaximalStronglyIndep`, `msisFinsets`, `msisCount`, `IsKPartite`, `HasNoIsolatedVertices`.
- **Relabelling invariance, disjoint sums, and the graph–hypergraph bridge**:
  `disjSumHypergraph`, `aTransversalCount_disjSumHypergraph`,
  `maximalATransversalCount_disjSumHypergraph`, `msisCount_disjSumHypergraph`, `toSimpleGraph`,
  `toSimpleGraph_toUniformHypergraph`, `toUniformHypergraph_toSimpleGraph`,
  `aTransversalCount_zero_one_toUniformHypergraph`,
  `maximalATransversalCount_zero_one_toUniformHypergraph`.
- **Extremal functions and growth formulas**:
  `misMax`, `maxATransversalsNoIso`, `maxMaximalATransversals`,
  `maxMaximalATransversals_zero_one_two_eq_misMax`, `moonMoserBound`, `moonMoserNat`, `msisBound`,
  `shiftedSet`, `shiftedBinomSum`, `card_powerset_filter_mem_shiftedSet`,
  `card_powerset_filter_union_mem`.

## Source correspondence

- `main.tex` (`arXiv:2211.14101v1`):
  - Abstract and Section 1 definitions (`IsATransversal`, `IsMaximalATransversal`,
    `IsHypergraphIndep`, `IsStronglyIndep`, `msisCount`, `IsKPartite`, `HasNoIsolatedVertices`).
  -  (`misMax`, `moonMoserBound`, `moonMoserNat`).
  -  (`msisCount`, `msisBound`).
  - , , and  (`maxATransversalsNoIso`,
    `maxMaximalATransversals`, and the `SimpleGraph` $\leftrightarrow$ `UniformHypergraph 2`
    bridge).
  -  and Section 1 binomial-sum observations (`shiftedSet`, `shiftedBinomSum`,
    `card_powerset_filter_mem_shiftedSet`, `card_powerset_filter_union_mem`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14101

open Finset TauCeti

/-! ### 1. $A$-Transversals and Maximal $A$-Transversals -/

section ATransversals

variable {r : ℕ} {V : Type*}

/-- A finite vertex set `S : Finset V` is an **$A$-transversal** of an `r`-uniform hypergraph `H`
if `|e ∩ S| ∈ A` for every hyperedge `e ∈ H.edges`. -/
def IsATransversal (H : UniformHypergraph r V) (A : Set ℕ) (S : Finset V) : Prop :=
  ∀ e ∈ H.edges, ((e : Set V) ∩ (S : Set V)).ncard ∈ A

lemma isATransversal_def (H : UniformHypergraph r V) (A : Set ℕ) (S : Finset V) :
    IsATransversal H A S = ∀ e ∈ H.edges, ((e : Set V) ∩ (S : Set V)).ncard ∈ A := by rfl

@[simp, grind =] lemma isATransversal_iff {H : UniformHypergraph r V} {A : Set ℕ} {S : Finset V} :
    IsATransversal H A S ↔ ∀ e ∈ H.edges, ((e : Set V) ∩ (S : Set V)).ncard ∈ A := Iff.rfl

lemma isATransversal_iff_card_inter [DecidableEq V] {H : UniformHypergraph r V} {A : Set ℕ}
    {S : Finset V} : IsATransversal H A S ↔ ∀ e ∈ H.edges, #(e ∩ S) ∈ A :=
  forall₂_congr fun _ _ ↦ by rw [← Finset.coe_inter, Set.ncard_coe_finset]

lemma ncard_inter_le_of_mem_edges {H : UniformHypergraph r V} {e : Finset V} (he : e ∈ H.edges)
    (S : Finset V) : ((e : Set V) ∩ (S : Set V)).ncard ≤ r :=
  (Set.ncard_le_ncard Set.inter_subset_left e.finite_toSet).trans_eq
    (by rw [Set.ncard_coe_finset, H.edge_card e he])

lemma ncard_inter_sdiff_univ_of_mem_edges [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    {e : Finset V} (he : e ∈ H.edges) (S : Finset V) :
    ((e : Set V) ∩ ((Finset.univ \ S : Finset V) : Set V)).ncard =
      r - ((e : Set V) ∩ (S : Set V)).ncard := by
  rw [← Finset.coe_inter, ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have heq : e ∩ (Finset.univ \ S) = e \ S := by ext x; simp
  have hpart : #(e \ S) + #(e ∩ S) = r := by
    rw [Finset.card_sdiff_add_card_inter, H.edge_card e he]
  rw [heq]; omega

lemma IsATransversal.mono_set {H : UniformHypergraph r V} {A B : Set ℕ} {S : Finset V}
    (hAB : A ⊆ B) (hS : IsATransversal H A S) : IsATransversal H B S := fun e he ↦ hAB (hS e he)

lemma IsATransversal.anti_edges {H₁ H₂ : UniformHypergraph r V} {A : Set ℕ} {S : Finset V}
    (h : H₁.edges ⊆ H₂.edges) (hS : IsATransversal H₂ A S) : IsATransversal H₁ A S :=
  fun e he ↦ hS e (h he)

lemma isATransversal_empty_hypergraph (r : ℕ) (V : Type*) (A : Set ℕ) (S : Finset V) :
    IsATransversal (UniformHypergraph.empty r V) A S := by
  intro e he; rw [UniformHypergraph.edges_empty] at he; exact absurd he (Finset.notMem_empty e)

lemma isATransversal_empty_of_zero_mem {H : UniformHypergraph r V} {A : Set ℕ} (h0 : 0 ∈ A) :
    IsATransversal H A ∅ := fun _ _ ↦ by simpa using h0

lemma isATransversal_univ_of_mem [Fintype V] {H : UniformHypergraph r V} {A : Set ℕ}
    (hr : r ∈ A) : IsATransversal H A Finset.univ := fun e he ↦ by simpa [H.edge_card e he] using hr

lemma isATransversal_Iic_r (H : UniformHypergraph r V) (S : Finset V) :
    IsATransversal H (Set.Iic r) S := fun _ he ↦ ncard_inter_le_of_mem_edges he S

lemma isATransversal_Iic_subset {H : UniformHypergraph r V} {a : ℕ} {S T : Finset V}
    (hT : IsATransversal H (Set.Iic a) T) (hST : S ⊆ T) : IsATransversal H (Set.Iic a) S :=
  fun e he ↦ (Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hST))
    (e.finite_toSet.inter_of_left _)).trans (hT e he)

/-- A finite vertex set `S : Finset V` is an **inclusion-maximal $A$-transversal** of `H`. -/
def IsMaximalATransversal (H : UniformHypergraph r V) (A : Set ℕ) (S : Finset V) : Prop :=
  Maximal (IsATransversal H A) S

lemma isMaximalATransversal_def (H : UniformHypergraph r V) (A : Set ℕ) (S : Finset V) :
    IsMaximalATransversal H A S = Maximal (IsATransversal H A) S := by rfl

lemma isMaximalATransversal_iff {H : UniformHypergraph r V} {A : Set ℕ} {S : Finset V} :
    IsMaximalATransversal H A S ↔
      IsATransversal H A S ∧ ∀ ⦃T : Finset V⦄, IsATransversal H A T → S ⊆ T → S = T := by
  rw [isMaximalATransversal_def, Maximal]
  exact and_congr_right fun _ ↦
    ⟨fun h T hT hST ↦ Finset.Subset.antisymm hST (h hT hST),
      fun h T hT hST ↦ (h hT hST).symm.subset⟩

lemma isMaximalATransversal_iff_forall_notMem {H : UniformHypergraph r V} {A : Set ℕ}
    {S : Finset V} :
    IsMaximalATransversal H A S ↔
      IsATransversal H A S ∧ ∀ ⦃T : Finset V⦄, S ⊂ T → ¬ IsATransversal H A T := by
  rw [isMaximalATransversal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T hST hT ↦ hST.ne (h hT hST.subset), fun h T hT hST ↦ ?_⟩
  by_contra hne; exact h (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne⟩) hT

lemma isMaximalATransversal_Iic_iff [DecidableEq V] {H : UniformHypergraph r V} {a : ℕ}
    {S : Finset V} :
    IsMaximalATransversal H (Set.Iic a) S ↔
      IsATransversal H (Set.Iic a) S ∧ ∀ v ∉ S, ¬ IsATransversal H (Set.Iic a) (insert v S) := by
  rw [isMaximalATransversal_iff_forall_notMem]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ h (Finset.ssubset_insert hv), fun h T hST hT ↦ ?_⟩
  obtain ⟨v, hvT, hvS⟩ := Finset.exists_of_ssubset hST
  exact h v hvS (isATransversal_Iic_subset hT (Finset.insert_subset hvT hST.subset))

lemma IsMaximalATransversal.isATransversal {H : UniformHypergraph r V} {A : Set ℕ}
    {S : Finset V} (h : IsMaximalATransversal H A S) : IsATransversal H A S := h.1

/-- The finset of all `A`-transversals of `H` on a finite vertex type `V`. -/
noncomputable def aTransversalFinsets [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ) :
    Finset (Finset V) := by classical exact Finset.univ.filter (IsATransversal H A)

lemma aTransversalFinsets_def [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ)
    [DecidablePred (IsATransversal H A)] :
    aTransversalFinsets H A = Finset.univ.filter (IsATransversal H A) := by
  classical ext S; simp [aTransversalFinsets]

@[simp, grind =] lemma mem_aTransversalFinsets_iff [Fintype V] {H : UniformHypergraph r V}
    {A : Set ℕ} {S : Finset V} : S ∈ aTransversalFinsets H A ↔ IsATransversal H A S := by
  classical simp [aTransversalFinsets]

/-- The number of `A`-transversals of `H` on a finite vertex type `V`. -/
noncomputable def aTransversalCount [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ) : ℕ :=
  #(aTransversalFinsets H A)

lemma aTransversalCount_def [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ) :
    aTransversalCount H A = #(aTransversalFinsets H A) := by rfl

/-- The finset of all inclusion-maximal `A`-transversals of `H` on a finite vertex type `V`. -/
noncomputable def maximalATransversalFinsets [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ) :
    Finset (Finset V) := by classical exact Finset.univ.filter (IsMaximalATransversal H A)

lemma maximalATransversalFinsets_def [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ)
    [DecidablePred (IsMaximalATransversal H A)] :
    maximalATransversalFinsets H A = Finset.univ.filter (IsMaximalATransversal H A) := by
  classical ext S; simp [maximalATransversalFinsets]

@[simp, grind =] lemma mem_maximalATransversalFinsets_iff [Fintype V] {H : UniformHypergraph r V}
    {A : Set ℕ} {S : Finset V} :
    S ∈ maximalATransversalFinsets H A ↔ IsMaximalATransversal H A S := by
  classical simp [maximalATransversalFinsets]

/-- The number of inclusion-maximal `A`-transversals of `H` on a finite vertex type `V`. -/
noncomputable def maximalATransversalCount [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ) :
    ℕ := #(maximalATransversalFinsets H A)

lemma maximalATransversalCount_def [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ) :
    maximalATransversalCount H A = #(maximalATransversalFinsets H A) := by rfl

lemma maximalATransversalFinsets_subset_aTransversalFinsets [Fintype V]
    (H : UniformHypergraph r V) (A : Set ℕ) :
    maximalATransversalFinsets H A ⊆ aTransversalFinsets H A :=
  fun _ h ↦ mem_aTransversalFinsets_iff.mpr (mem_maximalATransversalFinsets_iff.mp h).1

lemma maximalATransversalCount_le_aTransversalCount [Fintype V] (H : UniformHypergraph r V)
    (A : Set ℕ) : maximalATransversalCount H A ≤ aTransversalCount H A := by
  rw [maximalATransversalCount_def, aTransversalCount_def]
  exact Finset.card_le_card (maximalATransversalFinsets_subset_aTransversalFinsets H A)

lemma aTransversalCount_le_two_pow [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ) :
    aTransversalCount H A ≤ 2 ^ Fintype.card V := by
  rw [aTransversalCount_def]; exact (Finset.card_le_univ _).trans_eq Fintype.card_finset

lemma maximalATransversalCount_le_two_pow [Fintype V] (H : UniformHypergraph r V) (A : Set ℕ) :
    maximalATransversalCount H A ≤ 2 ^ Fintype.card V :=
  (maximalATransversalCount_le_aTransversalCount H A).trans (aTransversalCount_le_two_pow H A)

/-- On a finite vertex type, every `A`-transversal is contained in a maximal `A`-transversal. -/
theorem exists_isMaximalATransversal_superset [Finite V] {H : UniformHypergraph r V} {A : Set ℕ}
    {S : Finset V} (hS : IsATransversal H A S) :
    ∃ T : Finset V, S ⊆ T ∧ IsMaximalATransversal H A T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let F := (aTransversalFinsets H A).filter (S ⊆ ·)
  have hS_mem : S ∈ F :=
    Finset.mem_filter.mpr ⟨mem_aTransversalFinsets_iff.mpr hS, Finset.Subset.rfl⟩
  obtain ⟨T, hTF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨S, hS_mem⟩
  rcases Finset.mem_filter.mp hTF with ⟨hTA, hST⟩
  refine ⟨T, hST, isMaximalATransversal_iff.mpr ⟨mem_aTransversalFinsets_iff.mp hTA,
    fun T' hT' hTT' ↦ Finset.eq_of_subset_of_card_le hTT' (hmax T' ?_)⟩⟩
  exact Finset.mem_filter.mpr ⟨mem_aTransversalFinsets_iff.mpr hT', hST.trans hTT'⟩

lemma maximalATransversalCount_pos_iff_exists [Fintype V] {H : UniformHypergraph r V}
    {A : Set ℕ} : 0 < maximalATransversalCount H A ↔ ∃ S : Finset V, IsATransversal H A S := by
  rw [maximalATransversalCount_def, Finset.card_pos]
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨S, (mem_maximalATransversalFinsets_iff.mp hS).1⟩, fun ⟨_, hS⟩ ↦
    let ⟨T, _, hT⟩ := exists_isMaximalATransversal_superset hS
    ⟨T, mem_maximalATransversalFinsets_iff.mpr hT⟩⟩

lemma maximalATransversalCount_pos_of_zero_mem [Fintype V] (H : UniformHypergraph r V)
    {A : Set ℕ} (h0 : 0 ∈ A) : 0 < maximalATransversalCount H A :=
  maximalATransversalCount_pos_iff_exists.mpr ⟨∅, isATransversal_empty_of_zero_mem h0⟩

lemma aTransversalFinsets_empty_hypergraph [Fintype V] (r : ℕ) (A : Set ℕ) :
    aTransversalFinsets (UniformHypergraph.empty r V) A = Finset.univ := by ext S; simp

/-- The empty `r`-uniform hypergraph on `V` has `2 ^ Fintype.card V` `A`-transversals. -/
@[simp] theorem aTransversalCount_empty_hypergraph [Fintype V] (r : ℕ) (A : Set ℕ) :
    aTransversalCount (UniformHypergraph.empty r V) A = 2 ^ Fintype.card V := by
  rw [aTransversalCount_def, aTransversalFinsets_empty_hypergraph, card_univ, Fintype.card_finset]

lemma maximalATransversalFinsets_of_mem [Fintype V] {H : UniformHypergraph r V} {A : Set ℕ}
    (hr : r ∈ A) : maximalATransversalFinsets H A = {Finset.univ} := by
  ext S; simp only [mem_maximalATransversalFinsets_iff, isMaximalATransversal_iff, mem_singleton]
  exact ⟨fun ⟨_, hmax⟩ ↦ hmax (isATransversal_univ_of_mem hr) (Finset.subset_univ S),
    fun h ↦ h ▸ ⟨isATransversal_univ_of_mem hr,
      fun _ _ hsub ↦ (Finset.eq_univ_of_forall fun v ↦ hsub (Finset.mem_univ v)).symm⟩⟩

lemma maximalATransversalCount_of_mem [Fintype V] {H : UniformHypergraph r V} {A : Set ℕ}
    (hr : r ∈ A) : maximalATransversalCount H A = 1 := by
  rw [maximalATransversalCount_def, maximalATransversalFinsets_of_mem hr, Finset.card_singleton]

lemma maximalATransversalFinsets_empty_hypergraph [Fintype V] (r : ℕ) (A : Set ℕ) :
    maximalATransversalFinsets (UniformHypergraph.empty r V) A = {Finset.univ} := by
  ext S; simp only [mem_maximalATransversalFinsets_iff, isMaximalATransversal_iff, mem_singleton]
  exact ⟨fun ⟨_, hmax⟩ ↦ hmax (isATransversal_empty_hypergraph r V A Finset.univ)
    (Finset.subset_univ S),
    fun h ↦ h ▸ ⟨isATransversal_empty_hypergraph r V A Finset.univ,
      fun _ _ hsub ↦ (Finset.eq_univ_of_forall fun v ↦ hsub (Finset.mem_univ v)).symm⟩⟩

/-- The empty `r`-uniform hypergraph has `1` maximal `A`-transversal (`Finset.univ`). -/
@[simp] theorem maximalATransversalCount_empty_hypergraph [Fintype V] (r : ℕ) (A : Set ℕ) :
    maximalATransversalCount (UniformHypergraph.empty r V) A = 1 := by
  rw [maximalATransversalCount_def, maximalATransversalFinsets_empty_hypergraph, card_singleton]

end ATransversals

/-! ### 2. Hypergraph Independence, Strong Independence (`MSIS`), $k$-Partiteness, and Isolation -/

section StrongIndependence

variable {r : ℕ} {V : Type*}

/-- A vertex subset `S : Finset V` is **independent** in `H` if `S` contains no hyperedge of `H`. -/
def IsHypergraphIndep (H : UniformHypergraph r V) (S : Finset V) : Prop := ∀ e ∈ H.edges, ¬ e ⊆ S

lemma isHypergraphIndep_def (H : UniformHypergraph r V) (S : Finset V) :
    IsHypergraphIndep H S = ∀ e ∈ H.edges, ¬ e ⊆ S := by rfl

@[simp, grind =] lemma isHypergraphIndep_iff {H : UniformHypergraph r V} {S : Finset V} :
    IsHypergraphIndep H S ↔ ∀ e ∈ H.edges, ¬ e ⊆ S := Iff.rfl

/-- Bridge to `TauCeti.UniformHypergraph.IsStrongIndep` (which uses Alon–Spencer's terminology for
hypergraph independent sets containing no full hyperedge). -/
theorem isHypergraphIndep_iff_isStrongIndep {H : UniformHypergraph r V} {S : Finset V} :
    IsHypergraphIndep H S ↔ H.IsStrongIndep S := by
  rw [isHypergraphIndep_iff, UniformHypergraph.isStrongIndep_iff]

/-- For `1 ≤ r`, hypergraph independent sets are precisely `{0, …, r - 1}`-transversals. -/
theorem isHypergraphIndep_iff_isATransversal {H : UniformHypergraph r V} {S : Finset V}
    (hr : 1 ≤ r) : IsHypergraphIndep H S ↔ IsATransversal H (Set.Iic (r - 1)) S := by
  classical
  rw [isHypergraphIndep_iff, isATransversal_iff_card_inter]
  refine forall₂_congr fun e he ↦ ?_
  have her : #e = r := H.edge_card e he
  have hle : #(e ∩ S) ≤ r := her ▸ Finset.card_le_card Finset.inter_subset_left
  rw [Set.mem_Iic]
  refine ⟨fun hnsub ↦ ?_, fun hlt hsub ↦ ?_⟩
  · have hne : #(e ∩ S) ≠ r := fun hcard ↦ hnsub <| by
      have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (her.trans_le hcard.ge)
      exact heq ▸ Finset.inter_subset_right
    omega
  · rw [Finset.inter_eq_left.mpr hsub, her] at hlt; omega

/-- A vertex subset `S : Finset V` is **strongly independent** in `H` if every hyperedge of `H`
shares at most one vertex with `S`. -/
def IsStronglyIndep (H : UniformHypergraph r V) (S : Finset V) : Prop :=
  ∀ e ∈ H.edges, ((e : Set V) ∩ (S : Set V)).ncard ≤ 1

lemma isStronglyIndep_def (H : UniformHypergraph r V) (S : Finset V) :
    IsStronglyIndep H S = ∀ e ∈ H.edges, ((e : Set V) ∩ (S : Set V)).ncard ≤ 1 := by rfl

@[simp, grind =] lemma isStronglyIndep_iff {H : UniformHypergraph r V} {S : Finset V} :
    IsStronglyIndep H S ↔ ∀ e ∈ H.edges, ((e : Set V) ∩ (S : Set V)).ncard ≤ 1 := Iff.rfl

lemma isStronglyIndep_iff_card_inter [DecidableEq V] {H : UniformHypergraph r V}
    {S : Finset V} : IsStronglyIndep H S ↔ ∀ e ∈ H.edges, #(e ∩ S) ≤ 1 :=
  forall₂_congr fun _ _ ↦ by rw [← Finset.coe_inter, Set.ncard_coe_finset]

private lemma pair_zero_one_eq_Iic_one : ({0, 1} : Set ℕ) = Set.Iic 1 := by ext k; simp; omega

/-- Strongly independent sets are precisely `{0, 1}`-transversals. -/
theorem isStronglyIndep_iff_isATransversal {H : UniformHypergraph r V} {S : Finset V} :
    IsStronglyIndep H S ↔ IsATransversal H ({0, 1} : Set ℕ) S := by
  rw [pair_zero_one_eq_Iic_one, isStronglyIndep_iff, isATransversal_iff]; rfl

lemma IsStronglyIndep.subset {H : UniformHypergraph r V} {S T : Finset V}
    (hT : IsStronglyIndep H T) (hST : S ⊆ T) : IsStronglyIndep H S := by
  rw [isStronglyIndep_iff_isATransversal, pair_zero_one_eq_Iic_one] at hT ⊢
  exact isATransversal_Iic_subset hT hST

lemma isStronglyIndep_empty (H : UniformHypergraph r V) : IsStronglyIndep H ∅ := by
  rw [isStronglyIndep_iff_isATransversal]; exact isATransversal_empty_of_zero_mem (by simp)

lemma isStronglyIndep_singleton (H : UniformHypergraph r V) (v : V) :
    IsStronglyIndep H {v} := fun _ _ ↦
  (Set.ncard_le_ncard Set.inter_subset_right ({v} : Finset V).finite_toSet).trans_eq (by simp)

lemma isStronglyIndep_iff_forall_pair {H : UniformHypergraph r V} {S : Finset V} :
    IsStronglyIndep H S ↔
      ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ∀ e ∈ H.edges, ¬ (u ∈ e ∧ w ∈ e) := by
  classical
  rw [isStronglyIndep_iff_card_inter]
  refine ⟨fun h u huS w hwS huw e he ⟨hue, hwe⟩ ↦ ?_, fun h e he ↦ ?_⟩
  · have hsub : ({u, w} : Finset V) ⊆ e ∩ S := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨hue, huS⟩
      · exact Finset.mem_singleton.mp hx' ▸ Finset.mem_inter.mpr ⟨hwe, hwS⟩
    have h2 : 2 ≤ #(e ∩ S) := (Finset.card_pair huw).symm.trans_le (Finset.card_le_card hsub)
    exact absurd (h e he) (by omega)
  · by_contra hgt
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
    exact h u (Finset.mem_inter.mp hu).2 w (Finset.mem_inter.mp hw).2 huw e he
      ⟨(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hw).1⟩

lemma isStronglyIndep_insert_iff [DecidableEq V] {H : UniformHypergraph r V} {S : Finset V}
    {v : V} (hS : IsStronglyIndep H S) :
    IsStronglyIndep H (insert v S) ↔ ∀ u ∈ S, u ≠ v → ∀ e ∈ H.edges, ¬ (u ∈ e ∧ v ∈ e) := by
  rw [isStronglyIndep_iff_forall_pair]; rw [isStronglyIndep_iff_forall_pair] at hS
  refine ⟨fun h u huS huv e he hp ↦
    h u (Finset.mem_insert_of_mem huS) v (Finset.mem_insert_self v S) huv e he hp,
    fun h a ha b hb hab e he ⟨hae, hbe⟩ ↦ ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | haS <;> rcases Finset.mem_insert.mp hb with rfl | hbS
  · exact hab rfl
  · exact h b hbS hab.symm e he ⟨hbe, hae⟩
  · exact h a haS hab e he ⟨hae, hbe⟩
  · exact hS a haS b hbS hab e he ⟨hae, hbe⟩

/-- A vertex subset `S` is a **maximal strongly independent set** (`MSIS`) of `H`. -/
def IsMaximalStronglyIndep (H : UniformHypergraph r V) (S : Finset V) : Prop :=
  Maximal (IsStronglyIndep H) S

lemma isMaximalStronglyIndep_def (H : UniformHypergraph r V) (S : Finset V) :
    IsMaximalStronglyIndep H S = Maximal (IsStronglyIndep H) S := by rfl

lemma isMaximalStronglyIndep_iff_isMaximalATransversal {H : UniformHypergraph r V}
    {S : Finset V} :
    IsMaximalStronglyIndep H S ↔ IsMaximalATransversal H ({0, 1} : Set ℕ) S := by
  have heq : IsStronglyIndep H = IsATransversal H ({0, 1} : Set ℕ) :=
    funext fun _ ↦ propext isStronglyIndep_iff_isATransversal
  rw [isMaximalStronglyIndep_def, isMaximalATransversal_def, heq]

lemma isMaximalStronglyIndep_iff {H : UniformHypergraph r V} {S : Finset V} :
    IsMaximalStronglyIndep H S ↔
      IsStronglyIndep H S ∧ ∀ ⦃T : Finset V⦄, IsStronglyIndep H T → S ⊆ T → S = T := by
  simp_rw [isMaximalStronglyIndep_iff_isMaximalATransversal, isStronglyIndep_iff_isATransversal,
    isMaximalATransversal_iff]

lemma isMaximalStronglyIndep_iff_insert [DecidableEq V] {H : UniformHypergraph r V}
    {S : Finset V} :
    IsMaximalStronglyIndep H S ↔
      IsStronglyIndep H S ∧ ∀ v ∉ S, ¬ IsStronglyIndep H (insert v S) := by
  rw [isMaximalStronglyIndep_iff_isMaximalATransversal, pair_zero_one_eq_Iic_one,
    isMaximalATransversal_Iic_iff]
  simp_rw [← pair_zero_one_eq_Iic_one, ← isStronglyIndep_iff_isATransversal]

/-- The finset of all maximal strongly independent sets of `H` on a finite vertex type `V`. -/
noncomputable def msisFinsets [Fintype V] (H : UniformHypergraph r V) : Finset (Finset V) := by
  classical exact Finset.univ.filter (IsMaximalStronglyIndep H)

lemma msisFinsets_def [Fintype V] (H : UniformHypergraph r V)
    [DecidablePred (IsMaximalStronglyIndep H)] :
    msisFinsets H = Finset.univ.filter (IsMaximalStronglyIndep H) := by
  classical ext S; simp [msisFinsets]

@[simp, grind =] lemma mem_msisFinsets_iff [Fintype V] {H : UniformHypergraph r V} {S : Finset V} :
    S ∈ msisFinsets H ↔ IsMaximalStronglyIndep H S := by classical simp [msisFinsets]

/-- The number `MSIS(H)` of maximal strongly independent sets of `H`. -/
noncomputable def msisCount [Fintype V] (H : UniformHypergraph r V) : ℕ := #(msisFinsets H)

lemma msisCount_def [Fintype V] (H : UniformHypergraph r V) :
    msisCount H = #(msisFinsets H) := by rfl

lemma msisFinsets_eq_maximalATransversalFinsets [Fintype V] (H : UniformHypergraph r V) :
    msisFinsets H = maximalATransversalFinsets H ({0, 1} : Set ℕ) := by
  ext S; simp [isMaximalStronglyIndep_iff_isMaximalATransversal]

/-- `msisCount H` equals `maximalATransversalCount H {0, 1}`. -/
theorem msisCount_eq_maximalATransversalCount [Fintype V] (H : UniformHypergraph r V) :
    msisCount H = maximalATransversalCount H ({0, 1} : Set ℕ) := by
  rw [msisCount_def, maximalATransversalCount_def, msisFinsets_eq_maximalATransversalFinsets]

lemma msisCount_pos [Fintype V] (H : UniformHypergraph r V) : 0 < msisCount H := by
  rw [msisCount_eq_maximalATransversalCount]
  exact maximalATransversalCount_pos_of_zero_mem H (by simp)

lemma msisCount_le_two_pow [Fintype V] (H : UniformHypergraph r V) :
    msisCount H ≤ 2 ^ Fintype.card V := by
  rw [msisCount_eq_maximalATransversalCount]; exact maximalATransversalCount_le_two_pow H _

@[simp] lemma msisCount_empty_hypergraph [Fintype V] (r : ℕ) :
    msisCount (UniformHypergraph.empty r V) = 1 := by
  rw [msisCount_eq_maximalATransversalCount, maximalATransversalCount_empty_hypergraph]

/-- For `2 ≤ r ≤ Fintype.card V`, `msisCount (complete r V) = Fintype.card V`. -/
theorem msisCount_complete [Fintype V] {r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ Fintype.card V) :
    msisCount (UniformHypergraph.complete r V) = Fintype.card V := by
  classical
  have hno_pair : ∀ {T : Finset V},
      IsStronglyIndep (UniformHypergraph.complete r V) T → #T ≤ 1 := fun {T} hT ↦ by
    by_contra hgt
    obtain ⟨u, huT, w, hwT, huw⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
    have hpair : #({u, w} : Finset V) ≤ r := (Finset.card_pair huw).trans_le hr2
    obtain ⟨e, hsub, her⟩ := Finset.exists_superset_card_eq hpair hrn
    exact isStronglyIndep_iff_forall_pair.mp hT u huT w hwT huw e (by simp [her])
      ⟨hsub (by simp), hsub (by simp)⟩
  have hset : msisFinsets (UniformHypergraph.complete r V) =
      Finset.univ.image (fun v : V ↦ ({v} : Finset V)) := by
    ext S
    simp only [mem_msisFinsets_iff, isMaximalStronglyIndep_iff, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨hS, hmax⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ ⟨isStronglyIndep_singleton _ v,
      fun T hT hsub ↦ Finset.eq_of_subset_of_card_le hsub (by simpa using hno_pair hT)⟩⟩
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    have hpos : 0 < #S := by
      by_contra h0
      have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hEq := hmax (isStronglyIndep_singleton _ v₀) (hemp ▸ Finset.empty_subset {v₀})
      have hc : #({v₀} : Finset V) = 0 := by rw [← hEq, hemp, Finset.card_empty]
      simp at hc
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm (hno_pair hS) hpos)
    exact ⟨v, rfl⟩
  rw [msisCount_def, hset, Finset.card_image_of_injective _ Finset.singleton_injective, card_univ]

/-- When `3 ≤ Fintype.card V`, `msisCount (complete 3 V) = Fintype.card V`. -/
theorem msisCount_complete_three [Fintype V] (hcard : 3 ≤ Fintype.card V) :
    msisCount (UniformHypergraph.complete 3 V) = Fintype.card V :=
  msisCount_complete (by omega) hcard

/-- A finite `r`-uniform hypergraph `H` is **`k`-partite** if `V` admits a partition into `k`
strongly independent color classes. -/
def IsKPartite [Fintype V] (H : UniformHypergraph r V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ i : Fin k, IsStronglyIndep H (Finset.univ.filter fun v ↦ c v = i)

lemma isKPartite_def [Fintype V] (H : UniformHypergraph r V) (k : ℕ) :
    IsKPartite H k =
      ∃ c : V → Fin k, ∀ i : Fin k, IsStronglyIndep H (Finset.univ.filter fun v ↦ c v = i) := by
  rfl

@[simp, grind =] lemma isKPartite_iff [Fintype V] {H : UniformHypergraph r V} {k : ℕ} :
    IsKPartite H k ↔
      ∃ c : V → Fin k, ∀ i : Fin k, IsStronglyIndep H (Finset.univ.filter fun v ↦ c v = i) :=
  Iff.rfl

/-- A hypergraph `H` **has no isolated vertices** if every vertex lies in at least one hyperedge. -/
def HasNoIsolatedVertices (H : UniformHypergraph r V) : Prop := ∀ v : V, ∃ e ∈ H.edges, v ∈ e

lemma hasNoIsolatedVertices_def (H : UniformHypergraph r V) :
    HasNoIsolatedVertices H = ∀ v : V, ∃ e ∈ H.edges, v ∈ e := by rfl

@[simp, grind =] lemma hasNoIsolatedVertices_iff {H : UniformHypergraph r V} :
    HasNoIsolatedVertices H ↔ ∀ v : V, ∃ e ∈ H.edges, v ∈ e := Iff.rfl

lemma hasNoIsolatedVertices_iff_degree_pos [DecidableEq V] {H : UniformHypergraph r V} :
    HasNoIsolatedVertices H ↔ ∀ v : V, 0 < H.degree v :=
  forall_congr' fun v ↦ by rw [H.degree_def, Finset.card_pos, Finset.Nonempty]; simp

lemma HasNoIsolatedVertices.mono {H₁ H₂ : UniformHypergraph r V} (h : H₁.edges ⊆ H₂.edges)
    (h₁ : HasNoIsolatedVertices H₁) : HasNoIsolatedVertices H₂ :=
  fun v ↦ let ⟨e, he, hve⟩ := h₁ v; ⟨e, h he, hve⟩

lemma hasNoIsolatedVertices_of_isEmpty [IsEmpty V] (H : UniformHypergraph r V) :
    HasNoIsolatedVertices H := fun v ↦ (IsEmpty.false v).elim

lemma not_hasNoIsolatedVertices_empty [Nonempty V] (r : ℕ) :
    ¬ HasNoIsolatedVertices (UniformHypergraph.empty r V) := by
  obtain ⟨v⟩ := ‹Nonempty V›; rintro h; obtain ⟨e, he, _⟩ := h v
  rw [UniformHypergraph.edges_empty] at he; exact Finset.notMem_empty e he

lemma hasNoIsolatedVertices_complete [Fintype V] {r : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ Fintype.card V) : HasNoIsolatedVertices (UniformHypergraph.complete r V) := by
  classical
  intro v
  obtain ⟨e, hsub, her⟩ := Finset.exists_superset_card_eq (s := {v}) (by simpa using hr1) hrn
  exact ⟨e, by simp [her], hsub (Finset.mem_singleton_self v)⟩

lemma not_hasNoIsolatedVertices_of_card_lt [Fintype V] {r : ℕ} (hn : 1 ≤ Fintype.card V)
    (hlt : Fintype.card V < r) (H : UniformHypergraph r V) : ¬ HasNoIsolatedVertices H := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn; intro hH; obtain ⟨e, he, _⟩ := hH v
  have hle : #e ≤ Fintype.card V := e.card_le_univ; rw [H.edge_card e he] at hle; omega

end StrongIndependence

/-! ### 3. Relabelling Invariance, Disjoint Sums, and the Graph–Hypergraph Bridge -/

section BridgesAndDisjointSum

variable {r : ℕ} {U V W : Type*}

private lemma ncard_map_inter_map (φ : U ≃ V) (e S : Finset U) :
    (((e.map φ.toEmbedding : Finset V) : Set V) ∩
      ((S.map φ.toEmbedding : Finset V) : Set V)).ncard =
      ((e : Set U) ∩ (S : Set U)).ncard := by
  rw [Finset.coe_map, Finset.coe_map, Equiv.coe_toEmbedding,
    ← Set.image_inter φ.injective, Set.ncard_image_of_injective _ φ.injective]

private lemma map_symm_map_eq (φ : U ≃ V) (S : Finset U) :
    (S.map φ.toEmbedding).map φ.symm.toEmbedding = S := by ext u; simp

private lemma map_map_symm_eq (φ : U ≃ V) (T : Finset V) :
    (T.map φ.symm.toEmbedding).map φ.toEmbedding = T := by ext v; simp

lemma isATransversal_mapEquiv_iff (φ : U ≃ V) (H : UniformHypergraph r U) (A : Set ℕ)
    (S : Finset U) :
    IsATransversal (H.mapEquiv φ) A (S.map φ.toEmbedding) ↔ IsATransversal H A S := by
  rw [isATransversal_iff, isATransversal_iff, H.edges_mapEquiv]
  refine ⟨fun h e he ↦ ncard_map_inter_map φ e S ▸
    h (e.map φ.toEmbedding) (Finset.mem_map.mpr ⟨e, he, rfl⟩), fun h e' he' ↦ ?_⟩
  rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
  change (((e.map φ.toEmbedding : Finset V) : Set V) ∩
    ((S.map φ.toEmbedding : Finset V) : Set V)).ncard ∈ A
  rw [ncard_map_inter_map φ e S]; exact h e he

lemma isMaximalATransversal_mapEquiv_iff (φ : U ≃ V) (H : UniformHypergraph r U) (A : Set ℕ)
    (S : Finset U) :
    IsMaximalATransversal (H.mapEquiv φ) A (S.map φ.toEmbedding) ↔
      IsMaximalATransversal H A S := by
  rw [isMaximalATransversal_iff, isMaximalATransversal_iff, isATransversal_mapEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T hT hST ↦ Finset.map_injective φ.toEmbedding
    (h ((isATransversal_mapEquiv_iff φ H A T).mpr hT) (Finset.map_subset_map.mpr hST)),
    fun h T hT hST ↦ ?_⟩
  have hT' : IsATransversal H A (T.map φ.symm.toEmbedding) := by
    have hm := (isATransversal_mapEquiv_iff φ H A (T.map φ.symm.toEmbedding)).mp
    rw [map_map_symm_eq φ T] at hm; exact hm hT
  have hsub : S ⊆ T.map φ.symm.toEmbedding := by
    rw [← map_symm_map_eq φ S]; exact Finset.map_subset_map.mpr hST
  rw [← map_map_symm_eq φ T, ← h hT' hsub]

@[simp] lemma aTransversalCount_mapEquiv [Fintype U] [Fintype V] (φ : U ≃ V)
    (H : UniformHypergraph r U) (A : Set ℕ) :
    aTransversalCount (H.mapEquiv φ) A = aTransversalCount H A := by
  rw [aTransversalCount_def, aTransversalCount_def]
  refine Finset.card_bij (fun T _ ↦ T.map φ.symm.toEmbedding) (fun T hT ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective φ.symm.toEmbedding h) fun S hS ↦
    ⟨S.map φ.toEmbedding, mem_aTransversalFinsets_iff.mpr
      ((isATransversal_mapEquiv_iff φ H A S).mpr (mem_aTransversalFinsets_iff.mp hS)),
      map_symm_map_eq φ S⟩
  rw [mem_aTransversalFinsets_iff] at hT ⊢
  have hm := (isATransversal_mapEquiv_iff φ H A (T.map φ.symm.toEmbedding)).mp
  rw [map_map_symm_eq φ T] at hm; exact hm hT

@[simp] lemma maximalATransversalCount_mapEquiv [Fintype U] [Fintype V] (φ : U ≃ V)
    (H : UniformHypergraph r U) (A : Set ℕ) :
    maximalATransversalCount (H.mapEquiv φ) A = maximalATransversalCount H A := by
  rw [maximalATransversalCount_def, maximalATransversalCount_def]
  refine Finset.card_bij (fun T _ ↦ T.map φ.symm.toEmbedding) (fun T hT ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective φ.symm.toEmbedding h) fun S hS ↦
    ⟨S.map φ.toEmbedding, mem_maximalATransversalFinsets_iff.mpr
      ((isMaximalATransversal_mapEquiv_iff φ H A S).mpr (mem_maximalATransversalFinsets_iff.mp hS)),
      map_symm_map_eq φ S⟩
  rw [mem_maximalATransversalFinsets_iff] at hT ⊢
  have hm := (isMaximalATransversal_mapEquiv_iff φ H A (T.map φ.symm.toEmbedding)).mp
  rw [map_map_symm_eq φ T] at hm; exact hm hT

lemma isStronglyIndep_mapEquiv_iff (φ : U ≃ V) (H : UniformHypergraph r U) (S : Finset U) :
    IsStronglyIndep (H.mapEquiv φ) (S.map φ.toEmbedding) ↔ IsStronglyIndep H S := by
  rw [isStronglyIndep_iff_isATransversal, isStronglyIndep_iff_isATransversal]
  exact isATransversal_mapEquiv_iff φ H _ S

@[simp] lemma msisCount_mapEquiv [Fintype U] [Fintype V] (φ : U ≃ V) (H : UniformHypergraph r U) :
    msisCount (H.mapEquiv φ) = msisCount H := by
  rw [msisCount_eq_maximalATransversalCount, msisCount_eq_maximalATransversalCount,
    maximalATransversalCount_mapEquiv]

lemma hasNoIsolatedVertices_mapEquiv_iff (φ : U ≃ V) (H : UniformHypergraph r U) :
    HasNoIsolatedVertices (H.mapEquiv φ) ↔ HasNoIsolatedVertices H := by
  rw [hasNoIsolatedVertices_iff, hasNoIsolatedVertices_iff]
  refine ⟨fun h u ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨e', he', hu'⟩ := h (φ u)
    exact ⟨e'.map φ.symm.toEmbedding, H.mem_mapEquiv_edges_iff.mp he',
      Finset.mem_map.mpr ⟨φ u, hu', φ.symm_apply_apply u⟩⟩
  · obtain ⟨e, he, hv⟩ := h (φ.symm v)
    exact ⟨e.map φ.toEmbedding, H.map_mem_mapEquiv_edges_iff.mpr he,
      Finset.mem_map.mpr ⟨φ.symm v, hv, φ.apply_symm_apply v⟩⟩

private lemma isKPartite_of_mapEquiv [Fintype U] [Fintype V] (φ : U ≃ V)
    (H : UniformHypergraph r U) {k : ℕ} (h : IsKPartite (H.mapEquiv φ) k) : IsKPartite H k := by
  rcases h with ⟨c, hc⟩
  refine ⟨c ∘ φ, fun i ↦ (isStronglyIndep_mapEquiv_iff φ H _).mp ?_⟩
  have hfilt : (Finset.univ.filter fun u : U ↦ (c ∘ φ) u = i).map φ.toEmbedding =
      Finset.univ.filter fun v : V ↦ c v = i := by
    ext v; simp only [mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨φ.symm v, by simpa using hv,
      φ.apply_symm_apply v⟩⟩
  rw [hfilt]; exact hc i

lemma isKPartite_mapEquiv_iff [Fintype U] [Fintype V] (φ : U ≃ V) (H : UniformHypergraph r U)
    (k : ℕ) : IsKPartite (H.mapEquiv φ) k ↔ IsKPartite H k := by
  refine ⟨isKPartite_of_mapEquiv φ H, fun h ↦ isKPartite_of_mapEquiv φ.symm (H.mapEquiv φ) ?_⟩
  rwa [UniformHypergraph.mapEquiv_trans, Equiv.self_trans_symm, UniformHypergraph.mapEquiv_id]

/-- The vertex-disjoint sum of two `r`-uniform hypergraphs `H₁` (on `U`) and `H₂` (on `W`) on
`U ⊕ W`. -/
def disjSumHypergraph [DecidableEq U] [DecidableEq W] (H₁ : UniformHypergraph r U)
    (H₂ : UniformHypergraph r W) : UniformHypergraph r (U ⊕ W) where
  edges :=
    H₁.edges.map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding ∪
      H₂.edges.map (Finset.mapEmbedding Function.Embedding.inr).toEmbedding
  edge_card e he := by
    rcases Finset.mem_union.mp he with he₁ | he₂
    · rcases Finset.mem_map.mp he₁ with ⟨f, hf, rfl⟩; simpa using H₁.edge_card f hf
    · rcases Finset.mem_map.mp he₂ with ⟨f, hf, rfl⟩; simpa using H₂.edge_card f hf

lemma disjSumHypergraph_def [DecidableEq U] [DecidableEq W] (H₁ : UniformHypergraph r U)
    (H₂ : UniformHypergraph r W) :
    disjSumHypergraph H₁ H₂ =
      ⟨H₁.edges.map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding ∪
        H₂.edges.map (Finset.mapEmbedding Function.Embedding.inr).toEmbedding,
        fun e he ↦ by
          rcases Finset.mem_union.mp he with he₁ | he₂
          · rcases Finset.mem_map.mp he₁ with ⟨f, hf, rfl⟩; simpa using H₁.edge_card f hf
          · rcases Finset.mem_map.mp he₂ with ⟨f, hf, rfl⟩; simpa using H₂.edge_card f hf⟩ := by
  rfl

lemma edges_disjSumHypergraph [DecidableEq U] [DecidableEq W] (H₁ : UniformHypergraph r U)
    (H₂ : UniformHypergraph r W) :
    (disjSumHypergraph H₁ H₂).edges =
      H₁.edges.map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding ∪
        H₂.edges.map (Finset.mapEmbedding Function.Embedding.inr).toEmbedding := by rfl

@[simp, grind =] lemma mem_disjSumHypergraph_edges_iff [DecidableEq U] [DecidableEq W]
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r W} {e : Finset (U ⊕ W)} :
    e ∈ (disjSumHypergraph H₁ H₂).edges ↔
      (∃ e₁ ∈ H₁.edges, e₁.map Function.Embedding.inl = e) ∨
        (∃ e₂ ∈ H₂.edges, e₂.map Function.Embedding.inr = e) := by
  simp [edges_disjSumHypergraph]

lemma hasNoIsolatedVertices_disjSumHypergraph_iff [DecidableEq U] [DecidableEq W]
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r W} :
    HasNoIsolatedVertices (disjSumHypergraph H₁ H₂) ↔
      HasNoIsolatedVertices H₁ ∧ HasNoIsolatedVertices H₂ := by
  rw [hasNoIsolatedVertices_iff, hasNoIsolatedVertices_iff, hasNoIsolatedVertices_iff]
  refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun w ↦ ?_⟩, ?_⟩
  · obtain ⟨e, he, hu⟩ := h (Sum.inl u)
    rcases mem_disjSumHypergraph_edges_iff.mp he with ⟨e₁, he₁, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨e₁, he₁, by simpa using hu⟩
    · simp at hu
  · obtain ⟨e, he, hw⟩ := h (Sum.inr w)
    rcases mem_disjSumHypergraph_edges_iff.mp he with ⟨_, _, rfl⟩ | ⟨e₂, he₂, rfl⟩
    · simp at hw
    · exact ⟨e₂, he₂, by simpa using hw⟩
  · rintro ⟨h₁, h₂⟩ (u | w)
    · obtain ⟨e₁, he₁, hu⟩ := h₁ u
      exact ⟨e₁.map Function.Embedding.inl,
        mem_disjSumHypergraph_edges_iff.mpr (Or.inl ⟨e₁, he₁, rfl⟩), by simpa using hu⟩
    · obtain ⟨e₂, he₂, hw⟩ := h₂ w
      exact ⟨e₂.map Function.Embedding.inr,
        mem_disjSumHypergraph_edges_iff.mpr (Or.inr ⟨e₂, he₂, rfl⟩), by simpa using hw⟩

lemma isATransversal_disjSumHypergraph_iff [DecidableEq U] [DecidableEq W]
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r W} {A : Set ℕ} {S : Finset (U ⊕ W)} :
    IsATransversal (disjSumHypergraph H₁ H₂) A S ↔
      IsATransversal H₁ A (S.preimage Sum.inl Sum.inl_injective.injOn) ∧
        IsATransversal H₂ A (S.preimage Sum.inr Sum.inr_injective.injOn) := by
  rw [isATransversal_iff_card_inter, isATransversal_iff_card_inter, isATransversal_iff_card_inter]
  have hinl : ∀ e₁ : Finset U, #(e₁.map Function.Embedding.inl ∩ S) =
      #(e₁ ∩ S.preimage Sum.inl Sum.inl_injective.injOn) := fun e₁ ↦ by
    have hmap : e₁.map Function.Embedding.inl ∩ S =
        (e₁ ∩ S.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl := by
      ext (u | w) <;> simp
    rw [hmap, Finset.card_map]
  have hinr : ∀ e₂ : Finset W, #(e₂.map Function.Embedding.inr ∩ S) =
      #(e₂ ∩ S.preimage Sum.inr Sum.inr_injective.injOn) := fun e₂ ↦ by
    have hmap : e₂.map Function.Embedding.inr ∩ S =
        (e₂ ∩ S.preimage Sum.inr Sum.inr_injective.injOn).map Function.Embedding.inr := by
      ext (u | w) <;> simp
    rw [hmap, Finset.card_map]
  refine ⟨fun h ↦ ⟨fun e₁ he₁ ↦ hinl e₁ ▸ h _ (mem_disjSumHypergraph_edges_iff.mpr
      (Or.inl ⟨e₁, he₁, rfl⟩)),
    fun e₂ he₂ ↦ hinr e₂ ▸ h _ (mem_disjSumHypergraph_edges_iff.mpr (Or.inr ⟨e₂, he₂, rfl⟩))⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ e he
  rcases mem_disjSumHypergraph_edges_iff.mp he with ⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩
  · rw [hinl]; exact h₁ e₁ he₁
  · rw [hinr]; exact h₂ e₂ he₂

private lemma preimage_inl_disjSum (S₁ : Finset U) (S₂ : Finset W) :
    (S₁.disjSum S₂).preimage Sum.inl Sum.inl_injective.injOn = S₁ := by ext u; simp

private lemma preimage_inr_disjSum (S₁ : Finset U) (S₂ : Finset W) :
    (S₁.disjSum S₂).preimage Sum.inr Sum.inr_injective.injOn = S₂ := by ext w; simp

private lemma disjSum_preimage_eq (S : Finset (U ⊕ W)) :
    (S.preimage Sum.inl Sum.inl_injective.injOn).disjSum
      (S.preimage Sum.inr Sum.inr_injective.injOn) = S := by ext (u | w) <;> simp

lemma isMaximalATransversal_disjSumHypergraph_iff [DecidableEq U] [DecidableEq W]
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r W} {A : Set ℕ} {S : Finset (U ⊕ W)} :
    IsMaximalATransversal (disjSumHypergraph H₁ H₂) A S ↔
      IsMaximalATransversal H₁ A (S.preimage Sum.inl Sum.inl_injective.injOn) ∧
        IsMaximalATransversal H₂ A (S.preimage Sum.inr Sum.inr_injective.injOn) := by
  rw [isMaximalATransversal_iff, isMaximalATransversal_iff, isMaximalATransversal_iff,
    isATransversal_disjSumHypergraph_iff]
  constructor
  · rintro ⟨⟨hS₁, hS₂⟩, hmax⟩
    refine ⟨⟨hS₁, fun T₁ hT₁ hsub₁ ↦ ?_⟩, ⟨hS₂, fun T₂ hT₂ hsub₂ ↦ ?_⟩⟩
    · have htr : IsATransversal (disjSumHypergraph H₁ H₂) A
          (T₁.disjSum (S.preimage Sum.inr Sum.inr_injective.injOn)) := by
        rw [isATransversal_disjSumHypergraph_iff, preimage_inl_disjSum, preimage_inr_disjSum]
        exact ⟨hT₁, hS₂⟩
      have hsub : S ⊆ T₁.disjSum (S.preimage Sum.inr Sum.inr_injective.injOn) := by
        rintro (u | w) hx
        · exact Finset.mem_disjSum.mpr (Or.inl ⟨u, hsub₁ (Finset.mem_preimage.mpr hx), rfl⟩)
        · exact Finset.mem_disjSum.mpr (Or.inr ⟨w, Finset.mem_preimage.mpr hx, rfl⟩)
      simpa [preimage_inl_disjSum] using
        congrArg (fun X ↦ X.preimage Sum.inl Sum.inl_injective.injOn) (hmax htr hsub)
    · have htr : IsATransversal (disjSumHypergraph H₁ H₂) A
          ((S.preimage Sum.inl Sum.inl_injective.injOn).disjSum T₂) := by
        rw [isATransversal_disjSumHypergraph_iff, preimage_inl_disjSum, preimage_inr_disjSum]
        exact ⟨hS₁, hT₂⟩
      have hsub : S ⊆ (S.preimage Sum.inl Sum.inl_injective.injOn).disjSum T₂ := by
        rintro (u | w) hx
        · exact Finset.mem_disjSum.mpr (Or.inl ⟨u, Finset.mem_preimage.mpr hx, rfl⟩)
        · exact Finset.mem_disjSum.mpr (Or.inr ⟨w, hsub₂ (Finset.mem_preimage.mpr hx), rfl⟩)
      simpa [preimage_inr_disjSum] using
        congrArg (fun X ↦ X.preimage Sum.inr Sum.inr_injective.injOn) (hmax htr hsub)
  · rintro ⟨⟨hS₁, hmax₁⟩, ⟨hS₂, hmax₂⟩⟩
    refine ⟨⟨hS₁, hS₂⟩, fun T hT hST ↦ ?_⟩
    rcases isATransversal_disjSumHypergraph_iff.mp hT with ⟨hT₁, hT₂⟩
    have hEq₁ := hmax₁ hT₁ (fun u hu ↦ Finset.mem_preimage.mpr (hST (Finset.mem_preimage.mp hu)))
    have hEq₂ := hmax₂ hT₂ (fun w hw ↦ Finset.mem_preimage.mpr (hST (Finset.mem_preimage.mp hw)))
    rw [← disjSum_preimage_eq S, ← disjSum_preimage_eq T, hEq₁, hEq₂]

private lemma card_filter_sum_eq_mul
    {P : Finset (U ⊕ W) → Prop} {P₁ : Finset U → Prop} {P₂ : Finset W → Prop}
    {F : Finset (Finset (U ⊕ W))} {F₁ : Finset (Finset U)} {F₂ : Finset (Finset W)}
    (hF : ∀ S, S ∈ F ↔ P S) (hF₁ : ∀ S₁, S₁ ∈ F₁ ↔ P₁ S₁) (hF₂ : ∀ S₂, S₂ ∈ F₂ ↔ P₂ S₂)
    (hiff : ∀ S, P S ↔ P₁ (S.preimage Sum.inl Sum.inl_injective.injOn) ∧
      P₂ (S.preimage Sum.inr Sum.inr_injective.injOn)) : #F = #F₁ * #F₂ := by
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun S _ ↦ (S.preimage Sum.inl Sum.inl_injective.injOn,
      S.preimage Sum.inr Sum.inr_injective.injOn))
    (fun S hS ↦ by
      rcases (hiff S).mp ((hF S).mp hS) with ⟨h₁, h₂⟩
      exact Finset.mem_product.mpr ⟨(hF₁ _).mpr h₁, (hF₂ _).mpr h₂⟩)
    (fun S _ T _ heq ↦ by
      rcases Prod.mk.inj heq with ⟨hl, hr⟩
      rw [← disjSum_preimage_eq S, ← disjSum_preimage_eq T, hl, hr])
    (fun ⟨S₁, S₂⟩ hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨h₁, h₂⟩
      refine ⟨S₁.disjSum S₂, (hF _).mpr ((hiff _).mpr ?_),
        Prod.ext (preimage_inl_disjSum S₁ S₂) (preimage_inr_disjSum S₁ S₂)⟩
      rw [preimage_inl_disjSum, preimage_inr_disjSum]
      exact ⟨(hF₁ S₁).mp h₁, (hF₂ S₂).mp h₂⟩)

/-- Multiplicativity of `aTransversalCount` under vertex-disjoint sums of hypergraphs. -/
@[simp] theorem aTransversalCount_disjSumHypergraph [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (H₁ : UniformHypergraph r U) (H₂ : UniformHypergraph r W) (A : Set ℕ) :
    aTransversalCount (disjSumHypergraph H₁ H₂) A =
      aTransversalCount H₁ A * aTransversalCount H₂ A := by
  rw [aTransversalCount_def, aTransversalCount_def, aTransversalCount_def]
  exact card_filter_sum_eq_mul (fun _ ↦ mem_aTransversalFinsets_iff)
    (fun _ ↦ mem_aTransversalFinsets_iff) (fun _ ↦ mem_aTransversalFinsets_iff)
    fun _ ↦ isATransversal_disjSumHypergraph_iff

/-- Multiplicativity of `maximalATransversalCount` under vertex-disjoint sums of hypergraphs. -/
@[simp] theorem maximalATransversalCount_disjSumHypergraph [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (H₁ : UniformHypergraph r U) (H₂ : UniformHypergraph r W) (A : Set ℕ) :
    maximalATransversalCount (disjSumHypergraph H₁ H₂) A =
      maximalATransversalCount H₁ A * maximalATransversalCount H₂ A := by
  rw [maximalATransversalCount_def, maximalATransversalCount_def, maximalATransversalCount_def]
  exact card_filter_sum_eq_mul (fun _ ↦ mem_maximalATransversalFinsets_iff)
    (fun _ ↦ mem_maximalATransversalFinsets_iff) (fun _ ↦ mem_maximalATransversalFinsets_iff)
    fun _ ↦ isMaximalATransversal_disjSumHypergraph_iff

/-- Multiplicativity of `msisCount` under vertex-disjoint sums of hypergraphs. -/
@[simp] theorem msisCount_disjSumHypergraph [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H₁ : UniformHypergraph r U) (H₂ : UniformHypergraph r W) :
    msisCount (disjSumHypergraph H₁ H₂) = msisCount H₁ * msisCount H₂ := by
  rw [msisCount_eq_maximalATransversalCount, msisCount_eq_maximalATransversalCount,
    msisCount_eq_maximalATransversalCount, maximalATransversalCount_disjSumHypergraph]

/-- The simple graph underlying a `2`-uniform hypergraph `H` on `V`, where distinct vertices `u`
and `v` are adjacent iff `{u, v}` is a hyperedge of `H`. -/
def toSimpleGraph (H : UniformHypergraph 2 V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma toSimpleGraph_def (H : UniformHypergraph 2 V) :
    toSimpleGraph H =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

lemma toSimpleGraph_adj_def (H : UniformHypergraph 2 V) (u v : V) :
    (toSimpleGraph H).Adj u v = (u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e) := by rfl

@[simp, grind =] lemma toSimpleGraph_adj {H : UniformHypergraph 2 V} {u v : V} :
    (toSimpleGraph H).Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e := Iff.rfl

/-- Decidable adjacency instance for `toSimpleGraph H` when `V` has decidable equality. -/
instance instDecidableRelToSimpleGraphAdj [DecidableEq V] (H : UniformHypergraph 2 V) :
    DecidableRel (toSimpleGraph H).Adj := fun _ _ ↦ decidable_of_iff' _ toSimpleGraph_adj

lemma toSimpleGraph_adj_iff_pair_mem [DecidableEq V] {H : UniformHypergraph 2 V} {u v : V} :
    (toSimpleGraph H).Adj u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∈ H.edges := by
  rw [toSimpleGraph_adj]
  refine and_congr_right fun huv ↦ ⟨?_, fun h ↦ ⟨{u, v}, h, by simp, by simp⟩⟩
  rintro ⟨e, he, hue, hve⟩
  have hsub : ({u, v} : Finset V) ⊆ e := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hue
    · exact Finset.mem_singleton.mp hx' ▸ hve
  have hcard : #e ≤ #({u, v} : Finset V) := by rw [H.edge_card e he, Finset.card_pair huv]
  rwa [Finset.eq_of_subset_of_card_le hsub hcard]

/-- Converting `G.toUniformHypergraph` back via `toSimpleGraph` recovers `G`. -/
@[simp] theorem toSimpleGraph_toUniformHypergraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : toSimpleGraph G.toUniformHypergraph = G := by
  ext u v; rw [toSimpleGraph_adj_iff_pair_mem, SimpleGraph.insert_mem_toUniformHypergraph_edges]
  exact ⟨And.right, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

/-- Converting `toSimpleGraph H` to a `2`-uniform hypergraph recovers `H`. -/
@[simp] theorem toUniformHypergraph_toSimpleGraph [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 2 V) : (toSimpleGraph H).toUniformHypergraph = H := by
  ext e; rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff]
  refine ⟨fun ⟨hcl, hcard⟩ ↦ ?_, fun he ↦
    ⟨fun u hu v hv huv ↦ toSimpleGraph_adj.mpr ⟨huv, e, he, hu, hv⟩, H.edge_card e he⟩⟩
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  exact (toSimpleGraph_adj_iff_pair_mem.mp (hcl (by simp) (by simp) huv)).2

lemma hasNoIsolatedVertices_iff_toSimpleGraph_degree_pos [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 2 V} :
    HasNoIsolatedVertices H ↔ ∀ v : V, 0 < (toSimpleGraph H).degree v := by
  rw [hasNoIsolatedVertices_iff]; refine forall_congr' fun v ↦ ?_
  rw [← (toSimpleGraph H).card_neighborFinset_eq_degree, Finset.card_pos, Finset.Nonempty]
  simp only [SimpleGraph.mem_neighborFinset, toSimpleGraph_adj]
  refine ⟨fun ⟨e, he, hve⟩ ↦ ?_, fun ⟨_, _, e, he, hve, _⟩ ↦ ⟨e, he, hve⟩⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
  rcases Finset.mem_insert.mp hve with rfl | hvb
  · exact ⟨b, hab, {v, b}, he, by simp, by simp⟩
  · rw [Finset.mem_singleton.mp hvb]; exact ⟨a, hab.symm, {a, b}, he, by simp, by simp⟩

lemma hasNoIsolatedVertices_toUniformHypergraph_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    HasNoIsolatedVertices G.toUniformHypergraph ↔ ∀ v : V, 0 < G.degree v := by
  rw [hasNoIsolatedVertices_iff_toSimpleGraph_degree_pos]; refine forall_congr' fun v ↦ ?_
  rw [← (toSimpleGraph G.toUniformHypergraph).card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree]
  have hnbhd : (toSimpleGraph G.toUniformHypergraph).neighborFinset v = G.neighborFinset v := by
    ext w; simp
  rw [hnbhd]

lemma isATransversal_zero_one_iff_toSimpleGraph_isIndepSet {H : UniformHypergraph 2 V}
    {S : Finset V} :
    IsATransversal H ({0, 1} : Set ℕ) S ↔ (toSimpleGraph H).IsIndepSet (S : Set V) := by
  rw [← isStronglyIndep_iff_isATransversal, isStronglyIndep_iff_forall_pair,
    SimpleGraph.IsIndepSet]
  exact ⟨fun h u hu v hv huv hadj ↦
    let ⟨_, e, he, hue, hve⟩ := toSimpleGraph_adj.mp hadj; h u hu v hv huv e he ⟨hue, hve⟩,
    fun h u hu v hv huv e he ⟨hue, hve⟩ ↦
      h hu hv huv (toSimpleGraph_adj.mpr ⟨huv, e, he, hue, hve⟩)⟩

lemma isATransversal_zero_one_toUniformHypergraph_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} :
    IsATransversal G.toUniformHypergraph ({0, 1} : Set ℕ) S ↔ G.IsIndepSet (S : Set V) := by
  rw [isATransversal_zero_one_iff_toSimpleGraph_isIndepSet, toSimpleGraph_toUniformHypergraph]

lemma isMaximalATransversal_zero_one_iff_toSimpleGraph_maximal {H : UniformHypergraph 2 V}
    {S : Finset V} :
    IsMaximalATransversal H ({0, 1} : Set ℕ) S ↔
      Maximal (toSimpleGraph H).IsIndepSet (S : Set V) := by
  classical
  rw [← isMaximalStronglyIndep_iff_isMaximalATransversal, isMaximalStronglyIndep_iff_insert,
    SimpleGraph.isMaximalIndepSet_iff]
  simp_rw [isStronglyIndep_iff_isATransversal, isATransversal_zero_one_iff_toSimpleGraph_isIndepSet]
  refine and_congr_right fun _ ↦ ⟨fun hmax T hT hST x hxT ↦ ?_, fun hmax v hvS hins ↦ ?_⟩
  · by_contra hxS
    have hsub : ((insert x S : Finset V) : Set V) ⊆ T := by
      rw [Finset.coe_insert]; exact Set.insert_subset hxT hST
    exact hmax x hxS (hT.mono hsub)
  · exact hvS (hmax (insert v (S : Set V)) (by simpa [Finset.coe_insert] using hins)
      (Set.subset_insert v _) (Set.mem_insert v _))

lemma isMaximalATransversal_zero_one_toUniformHypergraph_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} :
    IsMaximalATransversal G.toUniformHypergraph ({0, 1} : Set ℕ) S ↔
      Maximal G.IsIndepSet (S : Set V) := by
  rw [isMaximalATransversal_zero_one_iff_toSimpleGraph_maximal, toSimpleGraph_toUniformHypergraph]

lemma aTransversalFinsets_zero_one_toUniformHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    aTransversalFinsets G.toUniformHypergraph ({0, 1} : Set ℕ) = G.indepFinsets := by
  ext S; rw [mem_aTransversalFinsets_iff, G.mem_indepFinsets,
    isATransversal_zero_one_toUniformHypergraph_iff]

/-- The number of `{0, 1}`-transversals of `G.toUniformHypergraph` equals `#G.indepFinsets`. -/
theorem aTransversalCount_zero_one_toUniformHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    aTransversalCount G.toUniformHypergraph ({0, 1} : Set ℕ) = #(G.indepFinsets) := by
  rw [aTransversalCount_def, aTransversalFinsets_zero_one_toUniformHypergraph]

lemma maximalATransversalFinsets_zero_one_toUniformHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    maximalATransversalFinsets G.toUniformHypergraph ({0, 1} : Set ℕ) = G.maximalIndepFinsets := by
  ext S; rw [mem_maximalATransversalFinsets_iff, G.mem_maximalIndepFinsets_iff,
    isMaximalATransversal_zero_one_toUniformHypergraph_iff]

/-- The number of maximal `{0, 1}`-transversals of `G.toUniformHypergraph` equals `G.misCount`. -/
theorem maximalATransversalCount_zero_one_toUniformHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    maximalATransversalCount G.toUniformHypergraph ({0, 1} : Set ℕ) = G.misCount := by
  rw [maximalATransversalCount_def, maximalATransversalFinsets_zero_one_toUniformHypergraph,
    G.misCount_def]

lemma maximalATransversalCount_zero_one_eq_toSimpleGraph_misCount [Fintype V]
    (H : UniformHypergraph 2 V) :
    maximalATransversalCount H ({0, 1} : Set ℕ) = (toSimpleGraph H).misCount := by
  classical
  conv_lhs => rw [← toUniformHypergraph_toSimpleGraph H]
  exact maximalATransversalCount_zero_one_toUniformHypergraph (toSimpleGraph H)

end BridgesAndDisjointSum

/-! ### 4. Extremal Functions and Bound / Growth Formulas -/

section ExtremalAndFormulas

/-- `MIS(n)`: the maximum number of maximal independent sets among all simple graphs on `Fin n`. -/
noncomputable def misMax (n : ℕ) : ℕ :=
  sSup (SimpleGraph.misCount '' (Set.univ : Set (SimpleGraph (Fin n))))

lemma misMax_def (n : ℕ) :
    misMax n = sSup (SimpleGraph.misCount '' (Set.univ : Set (SimpleGraph (Fin n)))) := by rfl

private lemma bddAbove_misCount_univ (n : ℕ) :
    BddAbove (SimpleGraph.misCount '' (Set.univ : Set (SimpleGraph (Fin n)))) :=
  ⟨2 ^ n, by rintro _ ⟨G, -, rfl⟩; simpa using G.misCount_le_two_pow⟩

private lemma nonempty_misCount_univ (n : ℕ) :
    (SimpleGraph.misCount '' (Set.univ : Set (SimpleGraph (Fin n)))).Nonempty :=
  ⟨(⊥ : SimpleGraph (Fin n)).misCount, ⊥, Set.mem_univ _, rfl⟩

lemma misCount_le_misMax_fin {n : ℕ} (G : SimpleGraph (Fin n)) : G.misCount ≤ misMax n :=
  le_csSup (bddAbove_misCount_univ n) ⟨G, Set.mem_univ G, rfl⟩

lemma misCount_le_misMax {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.misCount ≤ misMax (Fintype.card V) := by
  let e := Fintype.equivFin V
  let iso : G ≃g G.comap e.symm :=
    ⟨e, by intro a b; change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ _; simp⟩
  exact (G.misCount_congr iso).trans_le (misCount_le_misMax_fin _)

lemma exists_misCount_eq_misMax (n : ℕ) : ∃ G : SimpleGraph (Fin n), G.misCount = misMax n := by
  obtain ⟨G, -, hG⟩ := Nat.sSup_mem (nonempty_misCount_univ n) (bddAbove_misCount_univ n)
  exact ⟨G, hG⟩

lemma misMax_le_iff {n k : ℕ} :
    misMax n ≤ k ↔ ∀ G : SimpleGraph (Fin n), G.misCount ≤ k := by
  rw [misMax_def, csSup_le_iff (bddAbove_misCount_univ n) (nonempty_misCount_univ n)]; simp

lemma le_misMax_iff {n k : ℕ} :
    k ≤ misMax n ↔ ∃ G : SimpleGraph (Fin n), k ≤ G.misCount :=
  ⟨fun hk ↦ let ⟨G, hG⟩ := exists_misCount_eq_misMax n; ⟨G, hG ▸ hk⟩,
    fun ⟨G, hG⟩ ↦ hG.trans (misCount_le_misMax_fin G)⟩

lemma misMax_eq_iff {n k : ℕ} :
    misMax n = k ↔
      (∀ G : SimpleGraph (Fin n), G.misCount ≤ k) ∧ ∃ G : SimpleGraph (Fin n), G.misCount = k :=
  ⟨fun h ↦ h ▸ ⟨fun G ↦ misCount_le_misMax_fin G, exists_misCount_eq_misMax n⟩,
    fun ⟨hle, G, hG⟩ ↦ hG ▸ le_antisymm (misMax_le_iff.mpr (hG.symm ▸ hle))
      (misCount_le_misMax_fin G)⟩

lemma misMax_pos (n : ℕ) : 0 < misMax n :=
  (⊥ : SimpleGraph (Fin n)).misCount_pos.trans_le (misCount_le_misMax_fin ⊥)

lemma misMax_le_two_pow (n : ℕ) : misMax n ≤ 2 ^ n :=
  misMax_le_iff.mpr fun G ↦ by simpa using G.misCount_le_two_pow

@[simp] lemma misMax_zero : misMax 0 = 1 :=
  misMax_eq_iff.mpr ⟨fun G ↦ G.misCount_of_isEmpty.le, ⊥, SimpleGraph.misCount_bot⟩

@[simp] lemma misMax_one : misMax 1 = 1 :=
  misMax_eq_iff.mpr ⟨fun G ↦ G.misCount_eq_one_of_subsingleton.le, ⊥, SimpleGraph.misCount_bot⟩

/-- $g_A^{(r)}(n)$: the maximum number of `A`-transversals in an `r`-uniform hypergraph on `Fin n`
without isolated vertices. -/
noncomputable def maxATransversalsNoIso (A : Set ℕ) (r n : ℕ) : ℕ :=
  sSup ((fun H : UniformHypergraph r (Fin n) ↦ aTransversalCount H A) ''
    {H | HasNoIsolatedVertices H})

lemma maxATransversalsNoIso_def (A : Set ℕ) (r n : ℕ) :
    maxATransversalsNoIso A r n =
      sSup ((fun H : UniformHypergraph r (Fin n) ↦ aTransversalCount H A) ''
        {H | HasNoIsolatedVertices H}) := by rfl

private lemma bddAbove_aTransversalCount_noIso (A : Set ℕ) (r n : ℕ) :
    BddAbove ((fun H : UniformHypergraph r (Fin n) ↦ aTransversalCount H A) ''
      {H | HasNoIsolatedVertices H}) :=
  ⟨2 ^ n, by rintro _ ⟨H, -, rfl⟩; simpa using aTransversalCount_le_two_pow H A⟩

private lemma nonempty_noIso_of_or {r n : ℕ} (h : (1 ≤ r ∧ r ≤ n) ∨ n = 0) :
    {H : UniformHypergraph r (Fin n) | HasNoIsolatedVertices H}.Nonempty := by
  rcases h with ⟨hr1, hrn⟩ | rfl
  · exact ⟨UniformHypergraph.complete r (Fin n),
      hasNoIsolatedVertices_complete hr1 (by simpa using hrn)⟩
  · exact ⟨UniformHypergraph.empty r (Fin 0), hasNoIsolatedVertices_of_isEmpty _⟩

lemma aTransversalCount_le_maxATransversalsNoIso_fin {A : Set ℕ} {r n : ℕ}
    {H : UniformHypergraph r (Fin n)} (hH : HasNoIsolatedVertices H) :
    aTransversalCount H A ≤ maxATransversalsNoIso A r n :=
  le_csSup (bddAbove_aTransversalCount_noIso A r n) ⟨H, hH, rfl⟩

lemma aTransversalCount_le_maxATransversalsNoIso {V : Type*} [Fintype V] {A : Set ℕ} {r : ℕ}
    {H : UniformHypergraph r V} (hH : HasNoIsolatedVertices H) :
    aTransversalCount H A ≤ maxATransversalsNoIso A r (Fintype.card V) := by
  let φ := Fintype.equivFin V
  rw [← aTransversalCount_mapEquiv φ H A]
  exact aTransversalCount_le_maxATransversalsNoIso_fin
    ((hasNoIsolatedVertices_mapEquiv_iff φ H).mpr hH)

lemma maxATransversalsNoIso_le_iff {A : Set ℕ} {r n k : ℕ} :
    maxATransversalsNoIso A r n ≤ k ↔
      ∀ H : UniformHypergraph r (Fin n), HasNoIsolatedVertices H → aTransversalCount H A ≤ k := by
  rw [maxATransversalsNoIso_def]
  let S := (fun H : UniformHypergraph r (Fin n) ↦ aTransversalCount H A) ''
    {H | HasNoIsolatedVertices H}
  change sSup S ≤ k ↔ _
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]
    exact ⟨fun _ H hH ↦ False.elim ((Set.ext_iff.mp hemp _).mp ⟨H, hH, rfl⟩), fun _ ↦ bot_le⟩
  · rw [csSup_le_iff (bddAbove_aTransversalCount_noIso A r n) hne]; simp

lemma maxATransversalsNoIso_le_two_pow (A : Set ℕ) (r n : ℕ) :
    maxATransversalsNoIso A r n ≤ 2 ^ n :=
  maxATransversalsNoIso_le_iff.mpr fun H _ ↦ by simpa using aTransversalCount_le_two_pow H A

lemma exists_hasNoIsolatedVertices_aTransversalCount_eq_of_or (A : Set ℕ) {r n : ℕ}
    (h : (1 ≤ r ∧ r ≤ n) ∨ n = 0) :
    ∃ H : UniformHypergraph r (Fin n),
      HasNoIsolatedVertices H ∧ aTransversalCount H A = maxATransversalsNoIso A r n := by
  obtain ⟨H, hH, hEq⟩ := Nat.sSup_mem ((nonempty_noIso_of_or h).image _)
    (bddAbove_aTransversalCount_noIso A r n)
  exact ⟨H, hH, hEq⟩

lemma exists_hasNoIsolatedVertices_aTransversalCount_eq (A : Set ℕ) {r n : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ n) :
    ∃ H : UniformHypergraph r (Fin n),
      HasNoIsolatedVertices H ∧ aTransversalCount H A = maxATransversalsNoIso A r n :=
  exists_hasNoIsolatedVertices_aTransversalCount_eq_of_or A (Or.inl ⟨hr1, hrn⟩)

lemma le_maxATransversalsNoIso_iff {A : Set ℕ} {r n k : ℕ} (h : (1 ≤ r ∧ r ≤ n) ∨ n = 0) :
    k ≤ maxATransversalsNoIso A r n ↔
      ∃ H : UniformHypergraph r (Fin n), HasNoIsolatedVertices H ∧ k ≤ aTransversalCount H A :=
  ⟨fun hk ↦ let ⟨H, hH, hEq⟩ := exists_hasNoIsolatedVertices_aTransversalCount_eq_of_or A h
    ⟨H, hH, hEq ▸ hk⟩,
    fun ⟨_, hH, hk⟩ ↦ hk.trans (aTransversalCount_le_maxATransversalsNoIso_fin hH)⟩

lemma maxATransversalsNoIso_eq_iff {A : Set ℕ} {r n k : ℕ} (h : (1 ≤ r ∧ r ≤ n) ∨ n = 0) :
    maxATransversalsNoIso A r n = k ↔
      (∀ H : UniformHypergraph r (Fin n), HasNoIsolatedVertices H → aTransversalCount H A ≤ k) ∧
        ∃ H : UniformHypergraph r (Fin n), HasNoIsolatedVertices H ∧ aTransversalCount H A = k :=
  ⟨fun hk ↦ hk ▸ ⟨fun _ hH ↦ aTransversalCount_le_maxATransversalsNoIso_fin hH,
      exists_hasNoIsolatedVertices_aTransversalCount_eq_of_or A h⟩,
    fun ⟨hle, _, hH, hEq⟩ ↦ hEq ▸ le_antisymm (maxATransversalsNoIso_le_iff.mpr (hEq.symm ▸ hle))
      (aTransversalCount_le_maxATransversalsNoIso_fin hH)⟩

@[simp] lemma maxATransversalsNoIso_zero_right (A : Set ℕ) (r : ℕ) :
    maxATransversalsNoIso A r 0 = 1 :=
  (maxATransversalsNoIso_eq_iff (Or.inr rfl)).mpr
    ⟨fun H _ ↦ by simpa using aTransversalCount_le_two_pow H A,
      UniformHypergraph.empty r (Fin 0), hasNoIsolatedVertices_of_isEmpty _, by simp⟩

lemma maxATransversalsNoIso_eq_zero_of_lt (A : Set ℕ) {r n : ℕ} (hn : 1 ≤ n) (hlt : n < r) :
    maxATransversalsNoIso A r n = 0 :=
  Nat.eq_zero_of_le_zero <| maxATransversalsNoIso_le_iff.mpr fun H hH ↦
    (not_hasNoIsolatedVertices_of_card_lt (by simpa using hn) (by simpa using hlt) H hH).elim

/-- $h_A^{(r)}(n)$: the maximum number of maximal `A`-transversals among all `r`-uniform
hypergraphs on `Fin n`. -/
noncomputable def maxMaximalATransversals (A : Set ℕ) (r n : ℕ) : ℕ :=
  sSup ((fun H : UniformHypergraph r (Fin n) ↦ maximalATransversalCount H A) '' Set.univ)

lemma maxMaximalATransversals_def (A : Set ℕ) (r n : ℕ) :
    maxMaximalATransversals A r n =
      sSup ((fun H : UniformHypergraph r (Fin n) ↦ maximalATransversalCount H A) '' Set.univ) := by
  rfl

private lemma bddAbove_maximalATransversalCount_univ (A : Set ℕ) (r n : ℕ) :
    BddAbove ((fun H : UniformHypergraph r (Fin n) ↦ maximalATransversalCount H A) '' Set.univ) :=
  ⟨2 ^ n, by rintro _ ⟨H, -, rfl⟩; simpa using maximalATransversalCount_le_two_pow H A⟩

private lemma nonempty_maximalATransversalCount_univ (A : Set ℕ) (r n : ℕ) :
    ((fun H : UniformHypergraph r (Fin n) ↦ maximalATransversalCount H A) '' Set.univ).Nonempty :=
  ⟨maximalATransversalCount (UniformHypergraph.empty r (Fin n)) A,
    UniformHypergraph.empty r (Fin n), Set.mem_univ _, rfl⟩

lemma maximalATransversalCount_le_maxMaximalATransversals_fin {A : Set ℕ} {r n : ℕ}
    (H : UniformHypergraph r (Fin n)) :
    maximalATransversalCount H A ≤ maxMaximalATransversals A r n :=
  le_csSup (bddAbove_maximalATransversalCount_univ A r n) ⟨H, Set.mem_univ H, rfl⟩

lemma maximalATransversalCount_le_maxMaximalATransversals {V : Type*} [Fintype V] {A : Set ℕ}
    {r : ℕ} (H : UniformHypergraph r V) :
    maximalATransversalCount H A ≤ maxMaximalATransversals A r (Fintype.card V) := by
  let φ := Fintype.equivFin V
  rw [← maximalATransversalCount_mapEquiv φ H A]
  exact maximalATransversalCount_le_maxMaximalATransversals_fin (H.mapEquiv φ)

lemma exists_maximalATransversalCount_eq_maxMaximalATransversals (A : Set ℕ) (r n : ℕ) :
    ∃ H : UniformHypergraph r (Fin n),
      maximalATransversalCount H A = maxMaximalATransversals A r n := by
  obtain ⟨H, -, hEq⟩ := Nat.sSup_mem (nonempty_maximalATransversalCount_univ A r n)
    (bddAbove_maximalATransversalCount_univ A r n)
  exact ⟨H, hEq⟩

lemma maxMaximalATransversals_le_iff {A : Set ℕ} {r n k : ℕ} :
    maxMaximalATransversals A r n ≤ k ↔
      ∀ H : UniformHypergraph r (Fin n), maximalATransversalCount H A ≤ k := by
  rw [maxMaximalATransversals_def,
    csSup_le_iff (bddAbove_maximalATransversalCount_univ A r n)
      (nonempty_maximalATransversalCount_univ A r n)]; simp

lemma le_maxMaximalATransversals_iff {A : Set ℕ} {r n k : ℕ} :
    k ≤ maxMaximalATransversals A r n ↔
      ∃ H : UniformHypergraph r (Fin n), k ≤ maximalATransversalCount H A :=
  ⟨fun hk ↦ let ⟨H, hEq⟩ := exists_maximalATransversalCount_eq_maxMaximalATransversals A r n
    ⟨H, hEq ▸ hk⟩,
    fun ⟨H, hk⟩ ↦ hk.trans (maximalATransversalCount_le_maxMaximalATransversals_fin H)⟩

lemma maxMaximalATransversals_eq_iff {A : Set ℕ} {r n k : ℕ} :
    maxMaximalATransversals A r n = k ↔
      (∀ H : UniformHypergraph r (Fin n), maximalATransversalCount H A ≤ k) ∧
        ∃ H : UniformHypergraph r (Fin n), maximalATransversalCount H A = k :=
  ⟨fun hk ↦ hk ▸ ⟨fun H ↦ maximalATransversalCount_le_maxMaximalATransversals_fin H,
      exists_maximalATransversalCount_eq_maxMaximalATransversals A r n⟩,
    fun ⟨hle, H, hEq⟩ ↦ hEq ▸ le_antisymm (maxMaximalATransversals_le_iff.mpr (hEq.symm ▸ hle))
      (maximalATransversalCount_le_maxMaximalATransversals_fin H)⟩

lemma one_le_maxMaximalATransversals (A : Set ℕ) (r n : ℕ) :
    1 ≤ maxMaximalATransversals A r n := by
  simpa using maximalATransversalCount_le_maxMaximalATransversals_fin
    (UniformHypergraph.empty r (Fin n)) (A := A)

lemma maxMaximalATransversals_le_two_pow (A : Set ℕ) (r n : ℕ) :
    maxMaximalATransversals A r n ≤ 2 ^ n :=
  maxMaximalATransversals_le_iff.mpr fun H ↦ by simpa using maximalATransversalCount_le_two_pow H A

@[simp] lemma maxMaximalATransversals_zero_right (A : Set ℕ) (r : ℕ) :
    maxMaximalATransversals A r 0 = 1 :=
  le_antisymm (by simpa using maxMaximalATransversals_le_two_pow A r 0)
    (one_le_maxMaximalATransversals A r 0)

/-- For `2`-uniform hypergraphs and `A = {0, 1}`, $h_{\{0, 1\}}^{(2)}(n) = \mathrm{MIS}(n)$. -/
theorem maxMaximalATransversals_zero_one_two_eq_misMax (n : ℕ) :
    maxMaximalATransversals ({0, 1} : Set ℕ) 2 n = misMax n := by
  classical
  rw [maxMaximalATransversals_def, misMax_def]
  congr 1; ext k; simp only [Set.mem_image, Set.mem_univ, true_and]
  exact ⟨fun ⟨H, h⟩ ↦ ⟨toSimpleGraph H,
      (maximalATransversalCount_zero_one_eq_toSimpleGraph_misCount H).symm.trans h⟩,
    fun ⟨G, h⟩ ↦ ⟨G.toUniformHypergraph,
      (maximalATransversalCount_zero_one_toUniformHypergraph G).trans h⟩⟩

/-- The real-valued Moon–Moser formula on `n` vertices. -/
noncomputable def moonMoserBound (n : ℕ) : ℝ :=
  if n % 3 = 0 then (3 : ℝ) ^ (n / 3)
  else if n % 3 = 1 then 4 * (3 : ℝ) ^ ((n / 3 : ℤ) - 1)
  else 2 * (3 : ℝ) ^ (n / 3)

lemma moonMoserBound_def (n : ℕ) :
    moonMoserBound n =
      if n % 3 = 0 then (3 : ℝ) ^ (n / 3)
      else if n % 3 = 1 then 4 * (3 : ℝ) ^ ((n / 3 : ℤ) - 1)
      else 2 * (3 : ℝ) ^ (n / 3) := by rfl

lemma moonMoserBound_of_mod_eq_zero {n : ℕ} (h : n % 3 = 0) :
    moonMoserBound n = (3 : ℝ) ^ (n / 3) := by rw [moonMoserBound_def]; simp [h]

lemma moonMoserBound_of_mod_eq_one {n : ℕ} (h : n % 3 = 1) :
    moonMoserBound n = 4 * (3 : ℝ) ^ ((n / 3 : ℤ) - 1) := by
  rw [moonMoserBound_def]; split_ifs <;> first | rfl | omega

lemma moonMoserBound_of_mod_eq_two {n : ℕ} (h : n % 3 = 2) :
    moonMoserBound n = 2 * (3 : ℝ) ^ (n / 3) := by
  rw [moonMoserBound_def]; split_ifs <;> first | rfl | omega

lemma moonMoserBound_pos (n : ℕ) : 0 < moonMoserBound n := by
  rw [moonMoserBound_def]; split_ifs <;> positivity

/-- The exact natural-number Moon–Moser bound `MIS(n)` for all `n : ℕ` (including `n = 1`). -/
def moonMoserNat (n : ℕ) : ℕ :=
  if n = 1 then 1
  else if n % 3 = 0 then 3 ^ (n / 3)
  else if n % 3 = 1 then 4 * 3 ^ (n / 3 - 1)
  else 2 * 3 ^ (n / 3)

lemma moonMoserNat_def (n : ℕ) :
    moonMoserNat n =
      if n = 1 then 1
      else if n % 3 = 0 then 3 ^ (n / 3)
      else if n % 3 = 1 then 4 * 3 ^ (n / 3 - 1)
      else 2 * 3 ^ (n / 3) := by rfl

@[simp] lemma moonMoserNat_zero : moonMoserNat 0 = 1 := by rfl
@[simp] lemma moonMoserNat_one : moonMoserNat 1 = 1 := by rfl
@[simp] lemma moonMoserNat_two : moonMoserNat 2 = 2 := by rfl
@[simp] lemma moonMoserNat_three : moonMoserNat 3 = 3 := by rfl
@[simp] lemma moonMoserNat_four : moonMoserNat 4 = 4 := by rfl

lemma moonMoserNat_of_mod_eq_zero {n : ℕ} (h : n % 3 = 0) :
    moonMoserNat n = 3 ^ (n / 3) := by rw [moonMoserNat_def]; split_ifs <;> omega

lemma moonMoserNat_of_mod_eq_one {n : ℕ} (hn : n ≠ 1) (h : n % 3 = 1) :
    moonMoserNat n = 4 * 3 ^ (n / 3 - 1) := by rw [moonMoserNat_def]; split_ifs <;> omega

lemma moonMoserNat_of_mod_eq_two {n : ℕ} (h : n % 3 = 2) :
    moonMoserNat n = 2 * 3 ^ (n / 3) := by rw [moonMoserNat_def]; split_ifs <;> omega

lemma moonMoserNat_add_three {n : ℕ} (hn : 2 ≤ n) :
    moonMoserNat (n + 3) = 3 * moonMoserNat n := by
  have hdiv : (n + 3) / 3 = n / 3 + 1 := Nat.add_div_right n (by omega)
  have hmod : (n + 3) % 3 = n % 3 := Nat.add_mod_right n 3
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
  · rw [moonMoserNat_of_mod_eq_zero (hmod.trans h0), moonMoserNat_of_mod_eq_zero h0, hdiv,
      pow_succ']
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n / 3 by omega)
    rw [moonMoserNat_of_mod_eq_one (by omega) (hmod.trans h1),
      moonMoserNat_of_mod_eq_one (by omega) h1, hdiv, Nat.add_sub_cancel, hm,
      Nat.add_sub_cancel_left, add_comm 1 m, pow_succ']; ring
  · rw [moonMoserNat_of_mod_eq_two (hmod.trans h2), moonMoserNat_of_mod_eq_two h2, hdiv,
      pow_succ']; ring

/-- For every `n ≠ 1`, casting `moonMoserNat n` to `ℝ` agrees with `moonMoserBound n`. -/
theorem cast_moonMoserNat_eq_moonMoserBound {n : ℕ} (hn : n ≠ 1) :
    (moonMoserNat n : ℝ) = moonMoserBound n := by
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
  · rw [moonMoserNat_of_mod_eq_zero h0, moonMoserBound_of_mod_eq_zero h0]; push_cast; rfl
  · rw [moonMoserNat_of_mod_eq_one hn h1, moonMoserBound_of_mod_eq_one h1]
    have hexp : ((n / 3 : ℤ) - 1) = ((n / 3 - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]; push_cast; rfl
  · rw [moonMoserNat_of_mod_eq_two h2, moonMoserBound_of_mod_eq_two h2]; push_cast; rfl

/-- The sharp upper-bound function $g(n)$ for maximal strongly independent sets in `3`-uniform
hypergraphs on `n` vertices. -/
noncomputable def msisBound (n : ℕ) : ℝ :=
  if n % 3 = 0 then (3 : ℝ) ^ ((n : ℝ) / 3)
  else if n % 3 = 1 then 4 * (3 : ℝ) ^ (((n : ℝ) - 4) / 3)
  else 16 * (3 : ℝ) ^ (((n : ℝ) - 8) / 3)

lemma msisBound_def (n : ℕ) :
    msisBound n =
      if n % 3 = 0 then (3 : ℝ) ^ ((n : ℝ) / 3)
      else if n % 3 = 1 then 4 * (3 : ℝ) ^ (((n : ℝ) - 4) / 3)
      else 16 * (3 : ℝ) ^ (((n : ℝ) - 8) / 3) := by rfl

lemma msisBound_of_mod_eq_zero {n : ℕ} (h : n % 3 = 0) :
    msisBound n = (3 : ℝ) ^ ((n : ℝ) / 3) := by rw [msisBound_def]; simp [h]

lemma msisBound_of_mod_eq_one {n : ℕ} (h : n % 3 = 1) :
    msisBound n = 4 * (3 : ℝ) ^ (((n : ℝ) - 4) / 3) := by
  rw [msisBound_def]; split_ifs <;> first | rfl | omega

lemma msisBound_of_mod_eq_two {n : ℕ} (h : n % 3 = 2) :
    msisBound n = 16 * (3 : ℝ) ^ (((n : ℝ) - 8) / 3) := by
  rw [msisBound_def]; split_ifs <;> first | rfl | omega

lemma msisBound_of_mod_eq_zero_natPow {n : ℕ} (h : n % 3 = 0) :
    msisBound n = (3 : ℝ) ^ (n / 3) := by
  rw [msisBound_of_mod_eq_zero h]
  have hn : (n : ℝ) / 3 = ((n / 3 : ℕ) : ℝ) := by
    have hmul : n = 3 * (n / 3) := by omega
    conv_lhs => rw [hmul]
    push_cast; ring
  rw [hn, Real.rpow_natCast]

lemma msisBound_of_mod_eq_one_natPow {n : ℕ} (hn : 4 ≤ n) (h : n % 3 = 1) :
    msisBound n = 4 * (3 : ℝ) ^ ((n - 4) / 3) := by
  rw [msisBound_of_mod_eq_one h]
  have hexp : ((n : ℝ) - 4) / 3 = (((n - 4) / 3 : ℕ) : ℝ) := by
    have hmul : n = 3 * ((n - 4) / 3) + 4 := by omega
    conv_lhs => rw [hmul]
    push_cast; ring
  rw [hexp, Real.rpow_natCast]

lemma msisBound_of_mod_eq_two_natPow {n : ℕ} (hn : 8 ≤ n) (h : n % 3 = 2) :
    msisBound n = 16 * (3 : ℝ) ^ ((n - 8) / 3) := by
  rw [msisBound_of_mod_eq_two h]
  have hexp : ((n : ℝ) - 8) / 3 = (((n - 8) / 3 : ℕ) : ℝ) := by
    have hmul : n = 3 * ((n - 8) / 3) + 8 := by omega
    conv_lhs => rw [hmul]
    push_cast; ring
  rw [hexp, Real.rpow_natCast]

lemma msisBound_pos (n : ℕ) : 0 < msisBound n := by rw [msisBound_def]; split_ifs <;> positivity

lemma msisBound_add_three (n : ℕ) : msisBound (n + 3) = 3 * msisBound n := by
  have hmod : (n + 3) % 3 = n % 3 := Nat.add_mod_right n 3
  have h3 : (0 : ℝ) < 3 := by positivity
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
  · rw [msisBound_of_mod_eq_zero (hmod.trans h0), msisBound_of_mod_eq_zero h0]
    have hexp : ((n + 3 : ℕ) : ℝ) / 3 = (n : ℝ) / 3 + 1 := by push_cast; ring
    rw [hexp, Real.rpow_add_one h3.ne']; ring
  · rw [msisBound_of_mod_eq_one (hmod.trans h1), msisBound_of_mod_eq_one h1]
    have hexp : (((n + 3 : ℕ) : ℝ) - 4) / 3 = ((n : ℝ) - 4) / 3 + 1 := by push_cast; ring
    rw [hexp, Real.rpow_add_one h3.ne']; ring
  · rw [msisBound_of_mod_eq_two (hmod.trans h2), msisBound_of_mod_eq_two h2]
    have hexp : (((n + 3 : ℕ) : ℝ) - 8) / 3 = ((n : ℝ) - 8) / 3 + 1 := by push_cast; ring
    rw [hexp, Real.rpow_add_one h3.ne']; ring

/-- The shifted set $A(i) = \{a - i : a \in A\} \cap \mathbb{N}$ of `b : ℕ` with `b + i ∈ A`. -/
def shiftedSet (A : Set ℕ) (i : ℕ) : Set ℕ :=
  {b : ℕ | ∃ a ∈ A, (a : ℤ) - (i : ℤ) = (b : ℤ)}

lemma shiftedSet_def (A : Set ℕ) (i : ℕ) :
    shiftedSet A i = {b : ℕ | ∃ a ∈ A, (a : ℤ) - (i : ℤ) = (b : ℤ)} := by rfl

@[simp, grind =] lemma mem_shiftedSet_iff {A : Set ℕ} {i b : ℕ} :
    b ∈ shiftedSet A i ↔ b + i ∈ A := by
  rw [shiftedSet_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha, _⟩ ↦ (show a = b + i by omega) ▸ ha, fun h ↦ ⟨b + i, h, by omega⟩⟩

@[simp] lemma shiftedSet_zero (A : Set ℕ) : shiftedSet A 0 = A := by ext b; simp

@[simp] lemma shiftedSet_empty (i : ℕ) : shiftedSet ∅ i = ∅ := by ext b; simp

lemma shiftedSet_mono {A B : Set ℕ} (h : A ⊆ B) (i : ℕ) : shiftedSet A i ⊆ shiftedSet B i :=
  fun _ hb ↦ mem_shiftedSet_iff.mpr (h (mem_shiftedSet_iff.mp hb))

/-- The binomial sum $f(q, i, A) = \sum_{b \in A(i)} \binom{q}{b}$. -/
noncomputable def shiftedBinomSum (q i : ℕ) (A : Set ℕ) : ℕ :=
  ∑' b : shiftedSet A i, q.choose b.1

lemma shiftedBinomSum_def (q i : ℕ) (A : Set ℕ) :
    shiftedBinomSum q i A = ∑' b : shiftedSet A i, q.choose b.1 := by rfl

private noncomputable def shiftedRangeFinset (q i : ℕ) (A : Set ℕ) : Finset (shiftedSet A i) := by
  classical exact (Finset.range (q + 1)).subtype (· ∈ shiftedSet A i)

private lemma choose_eq_zero_of_notMem_shiftedRangeFinset {q i : ℕ} {A : Set ℕ}
    {x : shiftedSet A i} (hx : x ∉ shiftedRangeFinset q i A) : q.choose x.1 = 0 := by
  classical
  apply Nat.choose_eq_zero_of_lt; by_contra hle; apply hx
  simp only [shiftedRangeFinset, Finset.mem_subtype, Finset.mem_range]; omega

lemma summable_choose_shiftedSet (q i : ℕ) (A : Set ℕ) :
    Summable (fun b : shiftedSet A i ↦ q.choose b.1) :=
  summable_of_ne_finset_zero fun _ hx ↦ choose_eq_zero_of_notMem_shiftedRangeFinset hx

/-- Finite-sum evaluation of `shiftedBinomSum q i A` over `b ∈ {0, …, q} ∩ A(i)`. -/
theorem shiftedBinomSum_eq_sum_range (q i : ℕ) (A : Set ℕ)
    [DecidablePred (· ∈ shiftedSet A i)] :
    shiftedBinomSum q i A =
      ∑ b ∈ (Finset.range (q + 1)).filter (· ∈ shiftedSet A i), q.choose b := by
  classical
  rw [shiftedBinomSum_def,
    (hasSum_sum_of_ne_finset_zero fun _ hx ↦
      choose_eq_zero_of_notMem_shiftedRangeFinset hx).tsum_eq]
  simp only [shiftedRangeFinset]
  rw [Finset.sum_subtype_eq_sum_filter]
  exact Finset.sum_congr (by ext b; simp) fun _ _ ↦ rfl

@[simp] lemma shiftedBinomSum_empty (q i : ℕ) : shiftedBinomSum q i ∅ = 0 := by
  classical rw [shiftedBinomSum_eq_sum_range]; simp

lemma shiftedBinomSum_le_two_pow (q i : ℕ) (A : Set ℕ) : shiftedBinomSum q i A ≤ 2 ^ q := by
  classical
  rw [shiftedBinomSum_eq_sum_range, ← Nat.sum_range_choose q]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma shiftedBinomSum_pos_iff {q i : ℕ} {A : Set ℕ} :
    0 < shiftedBinomSum q i A ↔ ∃ b ≤ q, b + i ∈ A := by
  classical
  rw [shiftedBinomSum_eq_sum_range, Finset.sum_pos_iff]
  simp only [Finset.mem_filter, Finset.mem_range, mem_shiftedSet_iff]
  exact ⟨fun ⟨b, ⟨hbq, hbA⟩, _⟩ ↦ ⟨b, by omega, hbA⟩,
    fun ⟨b, hbq, hbA⟩ ↦ ⟨b, ⟨by omega, hbA⟩, Nat.choose_pos hbq⟩⟩

lemma shiftedBinomSum_mono_q {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (i : ℕ) (A : Set ℕ) :
    shiftedBinomSum q₁ i A ≤ shiftedBinomSum q₂ i A := by
  classical
  rw [shiftedBinomSum_eq_sum_range, shiftedBinomSum_eq_sum_range]
  have hsub : (Finset.range (q₁ + 1)).filter (· ∈ shiftedSet A i) ⊆
      (Finset.range (q₂ + 1)).filter (· ∈ shiftedSet A i) :=
    Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  exact (Finset.sum_le_sum fun b _ ↦ Nat.choose_le_choose b hq).trans
    (Finset.sum_le_sum_of_subset hsub)

/-- A `q`-set `Q` has `shiftedBinomSum q i A` subsets `H ⊆ Q` with `#H ∈ shiftedSet A i`. -/
theorem card_powerset_filter_mem_shiftedSet {V : Type*} {Q : Finset V} {q i : ℕ} {A : Set ℕ}
    (hq : #Q = q) [DecidablePred (fun H : Finset V ↦ #H ∈ shiftedSet A i)] :
    #(Q.powerset.filter fun H ↦ #H ∈ shiftedSet A i) = shiftedBinomSum q i A := by
  classical
  have hconv : #(Q.powerset.filter fun H ↦ #H ∈ shiftedSet A i) =
      ∑ b ∈ Finset.range (q + 1),
        #((Q.powerset.filter fun H ↦ #H ∈ shiftedSet A i).filter fun H ↦ #H = b) :=
    Finset.card_eq_sum_card_fiberwise fun H hH ↦ Finset.mem_range.mpr <| by
      have hle := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1); omega
  rw [hconv, shiftedBinomSum_eq_sum_range, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hbA
  · have hfib : ((Q.powerset.filter fun H ↦ #H ∈ shiftedSet A i).filter fun H ↦ #H = b) =
        Q.powersetCard b := by
      ext H; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hHQ, _⟩, hc⟩ ↦ ⟨hHQ, hc⟩, fun ⟨hHQ, hc⟩ ↦ ⟨⟨hHQ, hc ▸ hbA⟩, hc⟩⟩
    rw [hfib, Finset.card_powersetCard, hq]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ hH hc ↦ hbA (hc ▸ (Finset.mem_filter.mp hH).2)

/-- For disjoint `Q, X` of sizes `#Q = q` and `#X = i`, `Q` has `shiftedBinomSum q i A` subsets
`H ⊆ Q` satisfying `#(H ∪ X) ∈ A`. -/
theorem card_powerset_filter_union_mem {V : Type*} [DecidableEq V] {Q X : Finset V} {q i : ℕ}
    {A : Set ℕ} (hdisj : Disjoint Q X) (hq : #Q = q) (hi : #X = i)
    [DecidablePred (fun H : Finset V ↦ #(H ∪ X) ∈ A)] :
    #(Q.powerset.filter fun H ↦ #(H ∪ X) ∈ A) = shiftedBinomSum q i A := by
  classical
  have hfilt : (Q.powerset.filter fun H ↦ #(H ∪ X) ∈ A) =
      Q.powerset.filter fun H ↦ #H ∈ shiftedSet A i := Finset.filter_congr fun H hH ↦ by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left (Finset.mem_powerset.mp hH) hdisj), hi,
      mem_shiftedSet_iff]
  rw [hfilt, card_powerset_filter_mem_shiftedSet hq]

end ExtremalAndFormulas

end Papers.arxiv_2211_14101
