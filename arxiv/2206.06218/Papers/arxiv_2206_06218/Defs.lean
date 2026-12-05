module

public import PaperLib.Combinatorics.SetFamily.ShiftedGraphMatching
public import PaperLib.Combinatorics.SetFamily.UnionCondition

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Families, Vertex Links, and Base Lemmas for Frankl–Kupavskii's Union Conjecture

This module establishes the foundational definitions, exact enumerations, union-condition
sharpness, vertex-link identities, shifted-triple monotonicity, and base-case bounds for the
formalization of Hongliang Lu and Xuechun Zhang, *"A proof of Frankl-Kupavskii's conjecture on
edge-union condition"* (`arXiv:2206.06218v2`), anchored to
`main.tex`:

1. **Hitting families and extremal `3`-graphs**: defines `hitInitFamily p r n k`
   ($\mathcal{A}(p, r, n, k)$) and the three extremal `3`-graphs `extremalF1`, `extremalF2`, and
   `extremalF3`, proves left-compression, `3`-uniformity, exact binomial and rational polynomial
   cardinalities, the upper bound `extremalBound`, and `HasUnionProperty s (2 * s + 1)` sharpness
   for all three families.
2. **Vertex links**: defines `vertexLink` ($N_{\mathcal{F}}(v)$), establishes its membership,
   uniformity, shadow inclusion, cardinality, difference-reduction identity under vertex deletion,
   and the shifted link-shadow identity at vertex `0`.
3. **Conjecture statement and base reductions**: defines `FranklKupavskiiUnionConjectureAt`,
   packages shifted `HasUnionProperty` reduction on `Fin n`
   (`exists_isLeftCompressed_hasUnionProperty_fin`), proves the Erdős–Ko–Rado reduction for
   matching number at most `1`, the `s = 2` base case for `6 ≤ n`, the general `Fin 6` /
   three-pair transversal bound (`≤ 4`), and sorted-triple stability helpers.

## Main declarations

- `hitInitFamily`, `hitInitFamily_def`, `mem_hitInitFamily`, `sized_hitInitFamily`,
  `isLeftCompressed_hitInitFamily`: hitting initial-segment families $\mathcal{A}(p, r, n, k)$.
- `extremalF1`, `extremalF2`, `extremalF3`, `extremalBound`, `card_extremalF1`,
  `card_extremalF2`, `card_extremalF3`, `card_extremalF1_rat`, `card_extremalF2_rat`,
  `card_extremalF3_rat`, `extremalBound_eq_choose`, `hasUnionProperty_extremalF1`,
  `hasUnionProperty_extremalF2`, `hasUnionProperty_extremalF3`: the three extremal `3`-graphs,
  their exact sizes, and their $U(s, 2s + 1)$ sharpness.
- `vertexLink`, `vertexLink_def`, `mem_vertexLink`, `sized_vertexLink`,
  `vertexLink_subset_shadow`, `card_vertexLink`, `card_sdiff_eq_card_vertexLink_sdiff`,
  `vertexLink_zero_eq_deleteVertices_shadow`: vertex link `2`-graphs and shifted link-shadow
  reduction.
- `FranklKupavskiiUnionConjectureAt`, `franklKupavskiiUnionConjectureAt_def`,
  `franklKupavskiiUnionConjectureAt_iff`, `lemma_shifted_subgraph`, `lemma_shifted_matching`,
  `exists_isLeftCompressed_hasUnionProperty_fin`: conjecture predicate and Section 2 shifting
  lemmas on `Fin n`.
- `card_le_extremalBound_of_setMatchingNum_le_one`, `lemma_s_eq_two`,
  `four_le_card_transversal_three_pairs_sdiff`, `card_filter_transversal_three_pairs_le_four`,
  `card_le_four_of_transversal_six`, `exists_sorted_pair`, `exists_sorted_triple`,
  `mem_of_isLeftCompressed_pair`, `notMem_of_isLeftCompressed_pair`,
  `mem_of_isLeftCompressed_triple`, `notMem_of_isLeftCompressed_triple`: base-case reductions and
  shifted coordinate comparison helpers.

## Source correspondence

Anchored to `main.tex` (`arXiv:2206.06218v2`):

- Section 1 (`N_{\mathcal{F}}(v)`, line 108): `vertexLink`, `vertexLink_def`, `mem_vertexLink`,
  `sized_vertexLink`, `vertexLink_subset_shadow`, `card_vertexLink`,
  `card_sdiff_eq_card_vertexLink_sdiff`, `vertexLink_zero_eq_deleteVertices_shadow`.
- Section 1 (`\mathcal{A}(p,r,n,k)` and `\mathcal{F}_1,\mathcal{F}_2,\mathcal{F}_3`, lines
  111–128): `hitInitFamily`, `extremalF1`, `extremalF2`, `extremalF3`,
  `hasUnionProperty_extremalF1`, `hasUnionProperty_extremalF2`, `hasUnionProperty_extremalF3`.
- Section 1 (, , , lines 130–141): `card_extremalF1`,
  `card_extremalF2`, `card_extremalF3`, `card_extremalF1_rat`, `card_extremalF2_rat`,
  `card_extremalF3_rat`, `extremalBound`, `extremalBound_eq_choose`.
- Section 1 (, lines 144–146): `FranklKupavskiiUnionConjectureAt`,
  `franklKupavskiiUnionConjectureAt_def`, `franklKupavskiiUnionConjectureAt_iff`.
- Section 2 (, , , lines 172–229):
  `lemma_shifted_subgraph`, `lemma_shifted_matching`, `Finset.IsLeftCompressed.shadow`, and
  `exists_isLeftCompressed_hasUnionProperty_fin`.
- Section 3 (`\nu(\mathcal{F}) = 1` reduction and , lines 234–239):
  `card_le_extremalBound_of_setMatchingNum_le_one`, `lemma_s_eq_two`.
- Section 3 (, lines 338–341): `card_le_four_of_transversal_six`,
  `card_filter_transversal_three_pairs_le_four`, `four_le_card_transversal_three_pairs_sdiff`.
-/

public section

namespace Papers.arxiv_2206_06218

open Finset
open scoped FinsetFamily Nat

/-! ### 1. Hitting families and the three extremal 3-graphs -/

section ExtremalFamilies

/-- The `k`-uniform family on `Fin n` of all `k`-element sets intersecting the initial segment
`finInitialSegment n p` in at least `r` elements. -/
@[expose] def hitInitFamily (p r n k : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A ↦
    r ≤ #(A ∩ finInitialSegment n p)

/-- Definitional unfolding of `hitInitFamily`. -/
theorem hitInitFamily_def (p r n k : ℕ) :
    hitInitFamily p r n k =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A ↦
        r ≤ #(A ∩ finInitialSegment n p) := rfl

/-- Membership characterization for `hitInitFamily`. -/
@[simp, grind =]
theorem mem_hitInitFamily {p r n k : ℕ} {A : Finset (Fin n)} :
    A ∈ hitInitFamily p r n k ↔ #A = k ∧ r ≤ #(A ∩ finInitialSegment n p) := by
  simp [hitInitFamily_def]

/-- Every family `hitInitFamily p r n k` is `k`-uniform (`Set.Sized k`). -/
theorem sized_hitInitFamily (p r n k : ℕ) :
    (hitInitFamily p r n k : Set (Finset (Fin n))).Sized k :=
  fun _ hA ↦ (mem_hitInitFamily.mp hA).1

/-- Every hitting initial-segment family `hitInitFamily p r n k` is left-compressed. -/
theorem isLeftCompressed_hitInitFamily (p r n k : ℕ) :
    IsLeftCompressed (hitInitFamily p r n k) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij A hA hj hi
  obtain ⟨hcard, hhit⟩ := mem_hitInitFamily.mp hA
  refine mem_hitInitFamily.mpr ⟨?_, ?_⟩
  · rw [card_insert_of_notMem (mt mem_of_mem_erase hi), card_erase_add_one hj, hcard]
  · by_cases hjp : j ∈ finInitialSegment n p
    · have hip : i ∈ finInitialSegment n p :=
        mem_finInitialSegment.mpr (lt_trans hij (mem_finInitialSegment.mp hjp))
      have heq : insert i (A.erase j) ∩ finInitialSegment n p =
          insert i ((A ∩ finInitialSegment n p).erase j) := by
        ext x
        simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxj, hxA⟩, hxp⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxj, hxA, hxp⟩
        · rintro (rfl | ⟨hxj, hxA, hxp⟩)
          · exact ⟨Or.inl rfl, hip⟩
          · exact ⟨Or.inr ⟨hxj, hxA⟩, hxp⟩
      rw [heq, card_insert_of_notMem fun h ↦ hi (mem_inter.mp (mem_of_mem_erase h)).1,
        card_erase_add_one (mem_inter.mpr ⟨hj, hjp⟩)]
      exact hhit
    · have hsub : A ∩ finInitialSegment n p ⊆ insert i (A.erase j) ∩ finInitialSegment n p := by
        intro x hx
        obtain ⟨hxA, hxp⟩ := mem_inter.mp hx
        have hxj : x ≠ j := fun h ↦ hjp (h ▸ hxp)
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hxj, hxA⟩), hxp⟩
      exact hhit.trans (card_le_card hsub)

/-- First extremal `3`-graph on `Fin n`: all `3`-element subsets containing vertex `0`. -/
@[expose] def extremalF1 (n : ℕ) : Finset (Finset (Fin n)) := hitInitFamily 1 1 n 3

/-- Definitional unfolding of `extremalF1`. -/
theorem extremalF1_def (n : ℕ) : extremalF1 n = hitInitFamily 1 1 n 3 := rfl

/-- Membership characterization for `extremalF1`. -/
@[simp, grind =]
theorem mem_extremalF1 {n : ℕ} {A : Finset (Fin n)} :
    A ∈ extremalF1 n ↔ #A = 3 ∧ ∃ x ∈ A, x.val = 0 := by
  rw [extremalF1_def, mem_hitInitFamily]
  refine and_congr_right fun _ ↦ ?_
  rw [one_le_card, Finset.Nonempty]
  simp only [mem_inter, mem_finInitialSegment, Nat.lt_one_iff]

/-- Second extremal `3`-graph on `Fin n`: all `3`-element subsets intersecting the first `s + 1`
vertices in at least `2` elements. -/
@[expose] def extremalF2 (n s : ℕ) : Finset (Finset (Fin n)) := hitInitFamily (s + 1) 2 n 3

/-- Definitional unfolding of `extremalF2`. -/
theorem extremalF2_def (n s : ℕ) : extremalF2 n s = hitInitFamily (s + 1) 2 n 3 := rfl

/-- Membership characterization for `extremalF2`. -/
@[simp, grind =]
theorem mem_extremalF2 {n s : ℕ} {A : Finset (Fin n)} :
    A ∈ extremalF2 n s ↔ #A = 3 ∧ 2 ≤ #(A ∩ finInitialSegment n (s + 1)) := by
  rw [extremalF2_def, mem_hitInitFamily]

/-- Third extremal `3`-graph on `Fin n`: all `3`-element subsets contained in the first
`2 * s + 1` vertices. -/
@[expose] def extremalF3 (n s : ℕ) : Finset (Finset (Fin n)) := hitInitFamily (2 * s + 1) 3 n 3

/-- Definitional unfolding of `extremalF3`. -/
theorem extremalF3_def (n s : ℕ) : extremalF3 n s = hitInitFamily (2 * s + 1) 3 n 3 := rfl

/-- Membership characterization for `extremalF3`. -/
@[simp, grind =]
theorem mem_extremalF3 {n s : ℕ} {A : Finset (Fin n)} :
    A ∈ extremalF3 n s ↔ #A = 3 ∧ ∀ x ∈ A, x.val < 2 * s + 1 := by
  rw [extremalF3_def, mem_hitInitFamily]
  refine and_congr_right fun hcard ↦ ?_
  constructor
  · intro h3
    have hle : #(A ∩ finInitialSegment n (2 * s + 1)) ≤ #A := card_le_card inter_subset_left
    have heq : A ∩ finInitialSegment n (2 * s + 1) = A :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    intro x hx
    have hx' : x ∈ A ∩ finInitialSegment n (2 * s + 1) := heq.symm ▸ hx
    exact mem_finInitialSegment.mp (mem_inter.mp hx').2
  · intro hall
    have heq : A ∩ finInitialSegment n (2 * s + 1) = A := by
      ext x
      simp only [mem_inter, mem_finInitialSegment, and_iff_left_iff_imp]
      exact hall x
    rw [heq, hcard]

/-- `extremalF1 n` is `3`-uniform. -/
theorem sized_extremalF1 (n : ℕ) : (extremalF1 n : Set (Finset (Fin n))).Sized 3 :=
  sized_hitInitFamily 1 1 n 3

/-- `extremalF2 n s` is `3`-uniform. -/
theorem sized_extremalF2 (n s : ℕ) : (extremalF2 n s : Set (Finset (Fin n))).Sized 3 :=
  sized_hitInitFamily (s + 1) 2 n 3

/-- `extremalF3 n s` is `3`-uniform. -/
theorem sized_extremalF3 (n s : ℕ) : (extremalF3 n s : Set (Finset (Fin n))).Sized 3 :=
  sized_hitInitFamily (2 * s + 1) 3 n 3

/-- `extremalF1 n` is left-compressed. -/
theorem isLeftCompressed_extremalF1 (n : ℕ) : IsLeftCompressed (extremalF1 n) :=
  isLeftCompressed_hitInitFamily 1 1 n 3

/-- `extremalF2 n s` is left-compressed. -/
theorem isLeftCompressed_extremalF2 (n s : ℕ) : IsLeftCompressed (extremalF2 n s) :=
  isLeftCompressed_hitInitFamily (s + 1) 2 n 3

/-- `extremalF3 n s` is left-compressed. -/
theorem isLeftCompressed_extremalF3 (n s : ℕ) : IsLeftCompressed (extremalF3 n s) :=
  isLeftCompressed_hitInitFamily (2 * s + 1) 3 n 3

/-- Exact cardinality of `extremalF1 n` for all `n : ℕ`: `#(extremalF1 n) = (n - 1).choose 2`. -/
theorem card_extremalF1 (n : ℕ) : #(extremalF1 n) = (n - 1).choose 2 := by
  rcases n with _ | m
  · have hemp : extremalF1 0 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro A hA
      have h3 := (mem_extremalF1.mp hA).1
      have h0 : #A ≤ 0 := A.card_le_univ.trans_eq (by simp)
      omega
    simp [hemp]
  · let z : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    have hbij : #(extremalF1 (m + 1)) = #((Finset.univ.erase z).powersetCard 2) := by
      refine Finset.card_nbij' (fun A ↦ A.erase z) (fun B ↦ insert z B) ?_ ?_ ?_ ?_
      · intro A hA
        rw [mem_coe, mem_extremalF1] at hA
        obtain ⟨hcard, x, hxA, hx0⟩ := hA
        have hxz : x = z := Fin.ext hx0
        have hzA : z ∈ A := hxz ▸ hxA
        rw [mem_coe, mem_powersetCard, card_erase_of_mem hzA, hcard]
        exact ⟨erase_subset_erase z (subset_univ A), rfl⟩
      · intro B hB
        rw [mem_coe, mem_powersetCard] at hB
        have hzB : z ∉ B := fun hz ↦ notMem_erase z univ (hB.1 hz)
        rw [mem_coe, mem_extremalF1, card_insert_of_notMem hzB, hB.2]
        exact ⟨rfl, z, mem_insert_self z B, rfl⟩
      · intro A hA
        rw [mem_coe, mem_extremalF1] at hA
        obtain ⟨_, x, hxA, hx0⟩ := hA
        have hxz : x = z := Fin.ext hx0
        exact insert_erase (hxz ▸ hxA)
      · intro B hB
        rw [mem_coe, mem_powersetCard] at hB
        exact erase_insert fun hz ↦ notMem_erase z univ (hB.1 hz)
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]

/-- Exact cardinality of `extremalF2 n s` whenever `s + 1 ≤ n`. -/
theorem card_extremalF2 {n s : ℕ} (hn : s + 1 ≤ n) :
    #(extremalF2 n s) = (s + 1).choose 2 * (n - s - 1) + (s + 1).choose 3 := by
  let P : Finset (Fin n) := finInitialSegment n (s + 1)
  let E₂ : Finset (Finset (Fin n)) := (extremalF2 n s).filter fun A ↦ #(A ∩ P) = 2
  let E₃ : Finset (Finset (Fin n)) := (extremalF2 n s).filter fun A ↦ #(A ∩ P) = 3
  have hdisj : Disjoint E₂ E₃ := by
    rw [disjoint_filter]
    intro A _ h2 h3
    omega
  have hunion : E₂ ∪ E₃ = extremalF2 n s := by
    ext A
    simp only [E₂, E₃, mem_union, mem_filter]
    constructor
    · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
    · intro hA
      have hcard : #A = 3 := (mem_extremalF2.mp hA).1
      have hge : 2 ≤ #(A ∩ P) := (mem_extremalF2.mp hA).2
      have hle : #(A ∩ P) ≤ 3 := (card_le_card inter_subset_left).trans_eq hcard
      rcases (by omega : #(A ∩ P) = 2 ∨ #(A ∩ P) = 3) with h2 | h3
      · exact Or.inl ⟨hA, h2⟩
      · exact Or.inr ⟨hA, h3⟩
  have hE₃ : E₃ = P.powersetCard 3 := by
    ext A
    simp only [E₃, mem_filter, mem_extremalF2, mem_powersetCard]
    constructor
    · rintro ⟨⟨hcard, _⟩, h3⟩
      have heq : A ∩ P = A := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact ⟨heq ▸ inter_subset_right, hcard⟩
    · rintro ⟨hsub, hcard⟩
      have heq : A ∩ P = A := inter_eq_left.mpr hsub
      exact ⟨⟨hcard, by rw [heq, hcard]; omega⟩, by rw [heq, hcard]⟩
  have hE₂ : #E₂ = (s + 1).choose 2 * (n - s - 1) := by
    have hbij : #((P.powersetCard 2) ×ˢ (Finset.univ \ P)) = #E₂ := by
      refine Finset.card_nbij (fun p ↦ insert p.2 p.1) ?_ ?_ ?_
      · intro p hp
        rw [mem_coe, mem_product, mem_powersetCard, mem_sdiff] at hp
        rcases hp with ⟨⟨hBP, hB2⟩, ⟨_, hxP⟩⟩
        have hxB : p.2 ∉ p.1 := fun hx ↦ hxP (hBP hx)
        have hinter : insert p.2 p.1 ∩ P = p.1 := by
          ext y
          simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hy, hyP⟩ ↦ hy.elim (fun h ↦ (hxP (h ▸ hyP)).elim) id,
            fun hy ↦ ⟨Or.inr hy, hBP hy⟩⟩
        rw [mem_coe, mem_filter, mem_extremalF2, card_insert_of_notMem hxB, hB2, hinter]
        exact ⟨⟨rfl, by omega⟩, hB2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        rw [mem_coe, mem_product, mem_powersetCard, mem_sdiff] at hp₁ hp₂
        rcases hp₁ with ⟨⟨hB₁P, _⟩, ⟨_, hx₁P⟩⟩
        rcases hp₂ with ⟨⟨hB₂P, _⟩, ⟨_, hx₂P⟩⟩
        have hinter₁ : insert p₁.2 p₁.1 ∩ P = p₁.1 := by
          ext y
          simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hy, hyP⟩ ↦ hy.elim (fun h ↦ (hx₁P (h ▸ hyP)).elim) id,
            fun hy ↦ ⟨Or.inr hy, hB₁P hy⟩⟩
        have hinter₂ : insert p₂.2 p₂.1 ∩ P = p₂.1 := by
          ext y
          simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hy, hyP⟩ ↦ hy.elim (fun h ↦ (hx₂P (h ▸ hyP)).elim) id,
            fun hy ↦ ⟨Or.inr hy, hB₂P hy⟩⟩
        have hB : p₁.1 = p₂.1 := by rw [← hinter₁, heq, hinter₂]
        have hx₁_mem : p₁.2 ∈ insert p₂.2 p₂.1 := heq ▸ mem_insert_self p₁.2 p₁.1
        have hx₁_not : p₁.2 ∉ p₂.1 := fun h ↦ hx₁P (hB₂P h)
        have hx : p₁.2 = p₂.2 := (mem_insert.mp hx₁_mem).resolve_right hx₁_not
        exact Prod.ext hB hx
      · intro A hA
        rw [mem_coe, mem_filter, mem_extremalF2] at hA
        rcases hA with ⟨⟨hcard, _⟩, h2⟩
        have hsdiff : #(A \ P) = 1 := by
          have h := card_sdiff_add_card_inter A P
          omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hsdiff
        have hxmem : x ∈ A \ P := hx ▸ mem_singleton_self x
        obtain ⟨hxA, hxP⟩ := mem_sdiff.mp hxmem
        refine ⟨(A ∩ P, x), mem_coe.mpr (mem_product.mpr ⟨mem_powersetCard.mpr
          ⟨inter_subset_right, h2⟩, mem_sdiff.mpr ⟨mem_univ x, hxP⟩⟩), ?_⟩
        ext y
        simp only [mem_insert, mem_inter]
        constructor
        · rintro (rfl | ⟨hyA, _⟩)
          · exact hxA
          · exact hyA
        · intro hyA
          by_cases hyP : y ∈ P
          · exact Or.inr ⟨hyA, hyP⟩
          · have hy_mem : y ∈ ({x} : Finset (Fin n)) := hx ▸ mem_sdiff.mpr ⟨hyA, hyP⟩
            exact Or.inl (mem_singleton.mp hy_mem)
    rw [← hbij, card_product, card_powersetCard, card_sdiff_of_subset (subset_univ P),
      card_finInitialSegment_of_le hn, card_univ, Fintype.card_fin]
    simp [Nat.sub_sub]
  have hP : #P = s + 1 := card_finInitialSegment_of_le hn
  rw [← hunion, card_union_of_disjoint hdisj, hE₂, hE₃, card_powersetCard, hP]

/-- Exact cardinality of `extremalF3 n s` whenever `2 * s + 1 ≤ n`. -/
theorem card_extremalF3 {n s : ℕ} (hn : 2 * s + 1 ≤ n) :
    #(extremalF3 n s) = (2 * s + 1).choose 3 := by
  let P : Finset (Fin n) := finInitialSegment n (2 * s + 1)
  have heq : extremalF3 n s = P.powersetCard 3 := by
    ext A
    simp only [mem_extremalF3, mem_powersetCard, subset_iff, mem_finInitialSegment, P]
    exact and_comm
  rw [heq, card_powersetCard, card_finInitialSegment_of_le hn]

private lemma choose_two_cast_rat (m : ℕ) :
    (m.choose 2 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  rcases m with _ | m
  · simp
  · have h : (m + 1).choose 2 * 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel]
      exact Nat.even_mul_pred_self (m + 1) |>.two_dvd
    have hq : ((m + 1).choose 2 : ℚ) * 2 = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast h
    push_cast at hq ⊢
    linarith

private lemma choose_three_cast_rat (m : ℕ) :
    (m.choose 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  rcases m with _ | _ | m
  · simp
  · simp [Nat.choose_eq_zero_of_lt]
  · have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
    have hdesc : (m + 2).descFactorial 3 = (m + 2) * (m + 1) * m := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [hdesc, show (3)! = 6 by decide] at h
    have hq : (6 : ℚ) * ((m + 2).choose 3 : ℚ) =
        ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
      exact_mod_cast h.symm
    push_cast at hq ⊢
    linarith

/-- Rational polynomial formula for `#(extremalF1 n)` when `1 ≤ n`. -/
theorem card_extremalF1_rat {n : ℕ} (hn : 1 ≤ n) :
    (#(extremalF1 n) : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 := by
  rw [card_extremalF1, choose_two_cast_rat, Nat.cast_sub hn]
  push_cast
  ring

/-- Rational polynomial formula for `#(extremalF2 n s)` when `s + 1 ≤ n`. -/
theorem card_extremalF2_rat {n s : ℕ} (hn : s + 1 ≤ n) :
    (#(extremalF2 n s) : ℚ) =
      -(1 / 3 : ℚ) * (s : ℚ) ^ 3 + ((n : ℚ) / 2 - 1) * (s : ℚ) ^ 2 +
        ((n : ℚ) / 2 - 2 / 3) * (s : ℚ) := by
  rw [card_extremalF2 hn]
  push_cast
  rw [choose_two_cast_rat, choose_three_cast_rat, Nat.sub_sub, Nat.cast_sub hn]
  push_cast
  ring

/-- Rational polynomial formula for `#(extremalF3 n s)` when `2 * s + 1 ≤ n`. -/
theorem card_extremalF3_rat {n s : ℕ} (hn : 2 * s + 1 ≤ n) :
    (#(extremalF3 n s) : ℚ) = (4 / 3 : ℚ) * (s : ℚ) ^ 3 - (1 / 3 : ℚ) * (s : ℚ) := by
  rw [card_extremalF3 hn, choose_three_cast_rat]
  push_cast
  ring

/-- The extremal upper bound `max {|ℱ₁|, |ℱ₂|, |ℱ₃|}` on `Fin n` for parameter `s`. -/
@[expose] def extremalBound (n s : ℕ) : ℕ :=
  max #(extremalF1 n) (max #(extremalF2 n s) #(extremalF3 n s))

/-- Definitional unfolding of `extremalBound`. -/
theorem extremalBound_def (n s : ℕ) :
    extremalBound n s = max #(extremalF1 n) (max #(extremalF2 n s) #(extremalF3 n s)) := rfl

/-- Binomial evaluation of `extremalBound n s` whenever `2 * s + 1 ≤ n`. -/
theorem extremalBound_eq_choose {n s : ℕ} (hn : 2 * s + 1 ≤ n) :
    extremalBound n s =
      max ((n - 1).choose 2)
        (max ((s + 1).choose 2 * (n - s - 1) + (s + 1).choose 3) ((2 * s + 1).choose 3)) := by
  rw [extremalBound_def, card_extremalF1 n, card_extremalF2 (by omega), card_extremalF3 hn]

/-- Lower bound `#(extremalF1 n) ≤ extremalBound n s`. -/
theorem card_extremalF1_le_extremalBound (n s : ℕ) : #(extremalF1 n) ≤ extremalBound n s :=
  le_max_left _ _

/-- Lower bound `#(extremalF2 n s) ≤ extremalBound n s`. -/
theorem card_extremalF2_le_extremalBound (n s : ℕ) : #(extremalF2 n s) ≤ extremalBound n s :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Lower bound `#(extremalF3 n s) ≤ extremalBound n s`. -/
theorem card_extremalF3_le_extremalBound (n s : ℕ) : #(extremalF3 n s) ≤ extremalBound n s :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- The first extremal `3`-graph `extremalF1 n` satisfies `HasUnionProperty s (2 * s + 1)` for
every `s : ℕ`. -/
theorem hasUnionProperty_extremalF1 (n s : ℕ) :
    HasUnionProperty s (2 * s + 1) (extremalF1 n) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact hasUnionProperty_zero_left _ _
  · intro e he
    obtain ⟨_, x₀, _, hx₀⟩ := mem_extremalF1.mp (he ⟨0, hs⟩)
    have hsub : univ.biUnion e ⊆ insert x₀ (univ.biUnion fun i ↦ (e i).erase x₀) := by
      intro y hy
      obtain ⟨i, _, hyi⟩ := mem_biUnion.mp hy
      by_cases hyx : y = x₀
      · exact hyx ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ i, mem_erase.mpr ⟨hyx, hyi⟩⟩)
    have hcard_er : ∀ i : Fin s, #((e i).erase x₀) = 2 := fun i ↦ by
      obtain ⟨h3, x, hxi, hx⟩ := mem_extremalF1.mp (he i)
      have hxx₀ : x = x₀ := Fin.ext (hx.trans hx₀.symm)
      rw [card_erase_of_mem (hxx₀ ▸ hxi), h3]
    calc #(univ.biUnion e)
      _ ≤ #(insert x₀ (univ.biUnion fun i ↦ (e i).erase x₀)) := card_le_card hsub
      _ ≤ #(univ.biUnion fun i ↦ (e i).erase x₀) + 1 := card_insert_le _ _
      _ ≤ (∑ i : Fin s, #((e i).erase x₀)) + 1 := Nat.add_le_add_right card_biUnion_le 1
      _ = (∑ _i : Fin s, 2) + 1 := by simp [hcard_er]
      _ = 2 * s + 1 := by simp [Nat.mul_comm]

/-- The second extremal `3`-graph `extremalF2 n s` satisfies `HasUnionProperty s (2 * s + 1)` for
all `n, s : ℕ`. -/
theorem hasUnionProperty_extremalF2 (n s : ℕ) :
    HasUnionProperty s (2 * s + 1) (extremalF2 n s) := by
  intro e he
  let P : Finset (Fin n) := finInitialSegment n (s + 1)
  have h1 : #(univ.biUnion e ∩ P) ≤ s + 1 := by
    calc #(univ.biUnion e ∩ P)
      _ ≤ #P := card_le_card inter_subset_right
      _ = min n (s + 1) := card_finInitialSegment n (s + 1)
      _ ≤ s + 1 := min_le_right _ _
  have hsub : univ.biUnion e \ P ⊆ univ.biUnion fun i ↦ e i \ P := by
    intro y hy
    obtain ⟨hyu, hyP⟩ := mem_sdiff.mp hy
    obtain ⟨i, _, hyi⟩ := mem_biUnion.mp hyu
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_sdiff.mpr ⟨hyi, hyP⟩⟩
  have hcard_sd : ∀ i : Fin s, #(e i \ P) ≤ 1 := fun i ↦ by
    obtain ⟨h3, h2⟩ := mem_extremalF2.mp (he i)
    change 2 ≤ #(e i ∩ P) at h2
    have h := card_sdiff_add_card_inter (e i) P
    omega
  have h2 : #(univ.biUnion e \ P) ≤ s := by
    calc #(univ.biUnion e \ P)
      _ ≤ #(univ.biUnion fun i ↦ e i \ P) := card_le_card hsub
      _ ≤ ∑ i : Fin s, #(e i \ P) := card_biUnion_le
      _ ≤ ∑ _i : Fin s, 1 := sum_le_sum fun i _ ↦ hcard_sd i
      _ = s := by simp
  have hsplit := card_inter_add_card_sdiff (univ.biUnion e) P
  omega

/-- The third extremal `3`-graph `extremalF3 n s` satisfies `HasUnionProperty s (2 * s + 1)` for
all `n, s : ℕ`. -/
theorem hasUnionProperty_extremalF3 (n s : ℕ) :
    HasUnionProperty s (2 * s + 1) (extremalF3 n s) := by
  intro e he
  have hsub : univ.biUnion e ⊆ finInitialSegment n (2 * s + 1) := by
    refine biUnion_subset.mpr fun i _ x hx ↦ ?_
    exact mem_finInitialSegment.mpr ((mem_extremalF3.mp (he i)).2 x hx)
  calc #(univ.biUnion e)
    _ ≤ #(finInitialSegment n (2 * s + 1)) := card_le_card hsub
    _ = min n (2 * s + 1) := card_finInitialSegment n (2 * s + 1)
    _ ≤ 2 * s + 1 := min_le_right _ _

end ExtremalFamilies

/-! ### 2. Vertex link graphs -/

section VertexLink

/-- The link family `N_ℱ(v) = {e.erase v | e ∈ ℱ, v ∈ e}` of vertex `v` in `ℱ`. -/
@[expose] def vertexLink {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (v : α) :
    Finset (Finset α) :=
  (ℱ.filter (v ∈ ·)).image fun e ↦ e.erase v

/-- Definitional unfolding of `vertexLink`. -/
theorem vertexLink_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (v : α) :
    vertexLink ℱ v = (ℱ.filter (v ∈ ·)).image fun e ↦ e.erase v := rfl

/-- Membership characterization for `vertexLink`. -/
@[simp, grind =]
theorem mem_vertexLink {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {v : α}
    {e : Finset α} : e ∈ vertexLink ℱ v ↔ v ∉ e ∧ insert v e ∈ ℱ := by
  rw [vertexLink_def, mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hfℱ, hvf⟩ := mem_filter.mp hf
    exact ⟨notMem_erase v f, by rwa [insert_erase hvf]⟩
  · rintro ⟨hv, hins⟩
    exact ⟨insert v e, mem_filter.mpr ⟨hins, mem_insert_self v e⟩, erase_insert hv⟩

/-- If `ℱ` is `(k + 1)`-uniform, then `vertexLink ℱ v` is `k`-uniform. -/
theorem sized_vertexLink {α : Type*} [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized (k + 1)) (v : α) :
    (vertexLink ℱ v : Set (Finset α)).Sized k := by
  intro e he
  obtain ⟨hv, hins⟩ := mem_vertexLink.mp (mem_coe.mp he)
  have hcard := hsz hins
  rw [card_insert_of_notMem hv] at hcard
  omega

/-- The vertex link `vertexLink ℱ v` is contained in the lower shadow `∂ ℱ`. -/
theorem vertexLink_subset_shadow {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (v : α) :
    vertexLink ℱ v ⊆ ∂ ℱ := by
  intro e he
  obtain ⟨hv, hins⟩ := mem_vertexLink.mp he
  exact mem_shadow_iff_insert_mem.mpr ⟨v, hv, hins⟩

/-- The cardinality of `vertexLink ℱ v` equals the degree `#{e ∈ ℱ | v ∈ e}`. -/
theorem card_vertexLink {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (v : α) :
    #(vertexLink ℱ v) = #{e ∈ ℱ | v ∈ e} := by
  rw [vertexLink_def, card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  dsimp only at heq
  rw [← insert_erase (mem_filter.mp he₁).2, ← insert_erase (mem_filter.mp he₂).2, heq]

/-- If deleting `v` turns `ℱ` into a subfamily of `𝒢`, then `#(ℱ \ 𝒢)` reduces to the link
difference `#(vertexLink ℱ v \ vertexLink 𝒢 v)`. -/
theorem card_sdiff_eq_card_vertexLink_sdiff {α : Type*} [DecidableEq α]
    {ℱ 𝒢 : Finset (Finset α)} {v : α} (hdel : deleteVertices ℱ {v} ⊆ deleteVertices 𝒢 {v}) :
    #(ℱ \ 𝒢) = #(vertexLink ℱ v \ vertexLink 𝒢 v) := by
  refine Finset.card_nbij' (fun e ↦ e.erase v) (fun B ↦ insert v B) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨heℱ, he𝒢⟩ := mem_sdiff.mp (mem_coe.mp he)
    have hve : v ∈ e := by
      by_contra hnot
      have he_del : e ∈ deleteVertices ℱ {v} :=
        mem_deleteVertices.mpr ⟨heℱ, disjoint_singleton_right.mpr hnot⟩
      exact he𝒢 (mem_deleteVertices.mp (hdel he_del)).1
    rw [mem_coe, mem_sdiff, mem_vertexLink, mem_vertexLink]
    exact ⟨⟨notMem_erase v e, by rwa [insert_erase hve]⟩,
      fun ⟨_, hins⟩ ↦ he𝒢 (by rwa [insert_erase hve] at hins)⟩
  · intro B hB
    rw [mem_coe, mem_sdiff, mem_vertexLink, mem_vertexLink] at hB
    obtain ⟨⟨hvB, hinsℱ⟩, hnot𝒢⟩ := hB
    exact mem_coe.mpr (mem_sdiff.mpr ⟨hinsℱ, fun hmem ↦ hnot𝒢 ⟨hvB, hmem⟩⟩)
  · intro e he
    obtain ⟨heℱ, he𝒢⟩ := mem_sdiff.mp (mem_coe.mp he)
    have hve : v ∈ e := by
      by_contra hnot
      exact he𝒢 (mem_deleteVertices.mp (hdel (mem_deleteVertices.mpr
        ⟨heℱ, disjoint_singleton_right.mpr hnot⟩))).1
    exact insert_erase hve
  · intro B hB
    rw [mem_coe, mem_sdiff, mem_vertexLink] at hB
    exact erase_insert hB.1.1

/-- For any left-compressed family `ℱ` on `Fin n` (`0 < n`), the link of vertex `0` coincides with
`deleteVertices (∂ ℱ) {⟨0, hn⟩}`. -/
theorem vertexLink_zero_eq_deleteVertices_shadow {n : ℕ} (hn : 0 < n)
    {ℱ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℱ) :
    vertexLink ℱ ⟨0, hn⟩ = deleteVertices (∂ ℱ) {⟨0, hn⟩} := by
  ext e
  rw [mem_vertexLink, mem_deleteVertices, disjoint_singleton_right, and_comm]
  refine and_congr_left fun hnot ↦ ?_
  exact ⟨fun hins ↦ mem_shadow_iff_insert_mem.mpr ⟨⟨0, hn⟩, hnot, hins⟩,
    fun heshad ↦ hlc.insert_mem_of_mem_shadow heshad hnot fun y ↦ Nat.zero_le y.val⟩

end VertexLink

/-! ### 3. Frankl–Kupavskii conjecture predicate and shifted reduction on `Fin n` -/

section ConjectureAndShifting

/-- Pointwise Frankl–Kupavskii union conjecture at `(n, s)`: every `3`-uniform family on `Fin n`
satisfying `HasUnionProperty s (2 * s + 1)` has at most `extremalBound n s` edges. -/
@[expose] def FranklKupavskiiUnionConjectureAt (n s : ℕ) : Prop :=
  ∀ ℱ : Finset (Finset (Fin n)),
    (ℱ : Set (Finset (Fin n))).Sized 3 →
    HasUnionProperty s (2 * s + 1) ℱ →
    #ℱ ≤ extremalBound n s

/-- Definitional unfolding of `FranklKupavskiiUnionConjectureAt`. -/
theorem franklKupavskiiUnionConjectureAt_def (n s : ℕ) :
    FranklKupavskiiUnionConjectureAt n s =
      (∀ ℱ : Finset (Finset (Fin n)),
        (ℱ : Set (Finset (Fin n))).Sized 3 →
        HasUnionProperty s (2 * s + 1) ℱ →
        #ℱ ≤ extremalBound n s) := rfl

/-- Unfolding equivalence for `FranklKupavskiiUnionConjectureAt`. -/
@[grind =]
theorem franklKupavskiiUnionConjectureAt_iff (n s : ℕ) :
    FranklKupavskiiUnionConjectureAt n s ↔
      ∀ ℱ : Finset (Finset (Fin n)),
        (ℱ : Set (Finset (Fin n))).Sized 3 →
        HasUnionProperty s (2 * s + 1) ℱ →
        #ℱ ≤ extremalBound n s := Iff.rfl

/-- **Lemma 2.1**: every left-compressed `2`-uniform graph `𝒢` on `Fin n`
is contained in `shiftedMatchingGraph n (setMatchingNum 𝒢) (shiftedCriticalParam 𝒢)`. -/
theorem lemma_shifted_subgraph {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2) (hlc : IsLeftCompressed 𝒢) :
    𝒢 ⊆ shiftedMatchingGraph n (setMatchingNum 𝒢) (shiftedCriticalParam 𝒢) :=
  subset_shiftedMatchingGraph_of_isLeftCompressed hsz hlc

/-- **Lemma 2.2**: if `𝒢` is a left-compressed `2`-uniform graph on `Fin n`
with `s ≤ setMatchingNum 𝒢` and `2 * s ≤ n`, then `finNestedMatching n s h` is a matching of size
`s` in `𝒢`. -/
theorem lemma_shifted_matching {n s : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2) (hlc : IsLeftCompressed 𝒢)
    (hs : s ≤ setMatchingNum 𝒢) (h : 2 * s ≤ n) :
    IsSetMatching (finNestedMatching n s h) 𝒢 ∧ #(finNestedMatching n s h) = s :=
  ⟨isSetMatching_finNestedMatching_of_isLeftCompressed hsz hlc hs h, card_finNestedMatching n s h⟩

/-- **Lemma 2.3**: every `k`-uniform family `ℱ` on `Fin n` satisfying
`HasUnionProperty s q` can be replaced by a left-compressed `k`-uniform family `ℱ'` of the same
cardinality satisfying `HasUnionProperty s q`. -/
theorem exists_isLeftCompressed_hasUnionProperty_fin {n k s q : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hU : HasUnionProperty s q ℱ) :
    ∃ ℱ' : Finset (Finset (Fin n)),
      IsLeftCompressed ℱ' ∧ (ℱ' : Set (Finset (Fin n))).Sized k ∧
        HasUnionProperty s q ℱ' ∧ #ℱ' = #ℱ := by
  obtain ⟨ℱ', hcs, hU', hcard, hsz'⟩ := exists_isCoordShifted_hasUnionProperty ℱ hU
  exact ⟨ℱ', isCoordShifted_iff_isLeftCompressed.mp hcs, hsz' k hsz, hU', hcard⟩

end ConjectureAndShifting

/-! ### 4. Base reductions (`ν ≤ 1`, `s = 2`) and three-pair transversal bound (`≤ 4`) -/

section BaseLemmas

/-- Any `3`-uniform family `ℱ` on `Fin n` (`6 ≤ n`) with `setMatchingNum ℱ ≤ 1` satisfies
`#ℱ ≤ extremalBound n s` by the Erdős–Ko–Rado theorem. -/
theorem card_le_extremalBound_of_setMatchingNum_le_one {n s : ℕ} (hn : 6 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hν : setMatchingNum ℱ ≤ 1) : #ℱ ≤ extremalBound n s := by
  have hint : (ℱ : Set (Finset (Fin n))).Intersecting :=
    (setMatchingNum_le_one_iff_intersecting_of_sized (by omega : 1 ≤ 3) hsz).mp hν
  have hekr := PaperLib.Finset.card_le_choose_pred_of_sized_intersecting (X := Fin n) (r := 3)
    (by omega) (by simpa using hn) hsz hint
  rw [Fintype.card_fin] at hekr
  change #ℱ ≤ (n - 1).choose 2 at hekr
  rw [← card_extremalF1 n] at hekr
  exact hekr.trans (card_extremalF1_le_extremalBound n s)

/-- The `s = 2` case of Frankl–Kupavskii's conjecture for all `6 ≤ n`: any `3`-uniform family on
`Fin n` with `HasUnionProperty 2 5` has cardinality at most `extremalBound n 2`. -/
theorem lemma_s_eq_two {n : ℕ} (hn : 6 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 3) (hu : HasUnionProperty 2 5 ℱ) :
    #ℱ ≤ extremalBound n 2 := by
  have hint : (ℱ : Set (Finset (Fin n))).Intersecting :=
    (hasUnionProperty_two_iff_intersecting (k := 3) (by omega) hsz).mp hu
  have hν : setMatchingNum ℱ ≤ 1 :=
    (setMatchingNum_le_one_iff_intersecting_of_sized (by omega : 1 ≤ 3) hsz).mpr hint
  exact card_le_extremalBound_of_setMatchingNum_le_one hn hsz hν

private lemma three_pair_transversal_eq_image {α : Type*} [DecidableEq α] {e₁ e₂ e₃ : Finset α}
    (h12 : Disjoint e₁ e₂) (h13 : Disjoint e₁ e₃) (h23 : Disjoint e₂ e₃) :
    ((e₁ ∪ e₂ ∪ e₃).powersetCard 3).filter
        (fun f ↦ ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂ ∧ ¬ Disjoint f e₃) =
      (e₁ ×ˢ (e₂ ×ˢ e₃)).image (fun p ↦ {p.1, p.2.1, p.2.2}) := by
  ext f
  simp only [mem_filter, mem_powersetCard, mem_image, mem_product]
  constructor
  · rintro ⟨⟨_, hcard⟩, h1, h2, h3⟩
    obtain ⟨x₁, hx₁f, hx₁e⟩ := not_disjoint_iff.mp h1
    obtain ⟨x₂, hx₂f, hx₂e⟩ := not_disjoint_iff.mp h2
    obtain ⟨x₃, hx₃f, hx₃e⟩ := not_disjoint_iff.mp h3
    have hne12 : x₁ ≠ x₂ := fun h ↦ disjoint_left.mp h12 hx₁e (h ▸ hx₂e)
    have hne13 : x₁ ≠ x₃ := fun h ↦ disjoint_left.mp h13 hx₁e (h ▸ hx₃e)
    have hne23 : x₂ ≠ x₃ := fun h ↦ disjoint_left.mp h23 hx₂e (h ▸ hx₃e)
    have hsub : ({x₁, x₂, x₃} : Finset α) ⊆ f := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have h3c : #({x₁, x₂, x₃} : Finset α) = 3 := by
      rw [card_insert_of_notMem, card_pair hne23]
      simp [hne12, hne13]
    have heq : {x₁, x₂, x₃} = f := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨(x₁, x₂, x₃), ⟨hx₁e, hx₂e, hx₃e⟩, heq⟩
  · rintro ⟨⟨x₁, x₂, x₃⟩, ⟨hx₁e, hx₂e, hx₃e⟩, rfl⟩
    have hne12 : x₁ ≠ x₂ := fun h ↦ disjoint_left.mp h12 hx₁e (h ▸ hx₂e)
    have hne13 : x₁ ≠ x₃ := fun h ↦ disjoint_left.mp h13 hx₁e (h ▸ hx₃e)
    have hne23 : x₂ ≠ x₃ := fun h ↦ disjoint_left.mp h23 hx₂e (h ▸ hx₃e)
    have hsub : ({x₁, x₂, x₃} : Finset α) ⊆ e₁ ∪ e₂ ∪ e₃ := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hx₁e)
      · exact mem_union_left _ (mem_union_right _ hx₂e)
      · exact mem_union_right _ hx₃e
    have h3c : #({x₁, x₂, x₃} : Finset α) = 3 := by
      rw [card_insert_of_notMem, card_pair hne23]
      simp [hne12, hne13]
    exact ⟨⟨hsub, h3c⟩,
      not_disjoint_iff.mpr ⟨x₁, mem_insert_self _ _, hx₁e⟩,
      not_disjoint_iff.mpr ⟨x₂, mem_insert_of_mem (mem_insert_self _ _), hx₂e⟩,
      not_disjoint_iff.mpr ⟨x₃, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
        hx₃e⟩⟩

private lemma three_pair_transversal_card {α : Type*} [DecidableEq α] {e₁ e₂ e₃ : Finset α}
    (he₁ : #e₁ = 2) (he₂ : #e₂ = 2) (he₃ : #e₃ = 2)
    (h12 : Disjoint e₁ e₂) (h13 : Disjoint e₁ e₃) (h23 : Disjoint e₂ e₃) :
    #(((e₁ ∪ e₂ ∪ e₃).powersetCard 3).filter
        fun f ↦ ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂ ∧ ¬ Disjoint f e₃) = 8 := by
  rw [three_pair_transversal_eq_image h12 h13 h23, card_image_of_injOn]
  · rw [card_product, card_product, he₁, he₂, he₃]
  · intro p hp q hq heq
    rw [mem_coe, mem_product, mem_product] at hp hq
    rcases hp with ⟨hp1, hp2, hp3⟩
    rcases hq with ⟨hq1, hq2, hq3⟩
    dsimp only at heq
    have hp1_mem : p.1 ∈ ({q.1, q.2.1, q.2.2} : Finset α) := heq ▸ mem_insert_self _ _
    have hp2_mem : p.2.1 ∈ ({q.1, q.2.1, q.2.2} : Finset α) :=
      heq ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hp3_mem : p.2.2 ∈ ({q.1, q.2.1, q.2.2} : Finset α) :=
      heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert, mem_singleton] at hp1_mem hp2_mem hp3_mem
    have h1 : p.1 = q.1 := by
      rcases hp1_mem with h | h | h
      · exact h
      · exact False.elim (disjoint_left.mp h12 hp1 (h ▸ hq2))
      · exact False.elim (disjoint_left.mp h13 hp1 (h ▸ hq3))
    have h2 : p.2.1 = q.2.1 := by
      rcases hp2_mem with h | h | h
      · exact False.elim (disjoint_right.mp h12 hp2 (h ▸ hq1))
      · exact h
      · exact False.elim (disjoint_left.mp h23 hp2 (h ▸ hq3))
    have h3 : p.2.2 = q.2.2 := by
      rcases hp3_mem with h | h | h
      · exact False.elim (disjoint_right.mp h13 hp3 (h ▸ hq1))
      · exact False.elim (disjoint_right.mp h23 hp3 (h ▸ hq2))
      · exact h
    exact Prod.ext h1 (Prod.ext h2 h3)

private lemma not_disjoint_sdiff_of_card_two {α : Type*} [DecidableEq α]
    {S e f : Finset α} (heS : e ⊆ S) (he2 : #e = 2) (hf1 : #(f ∩ e) ≤ 1) :
    ¬ Disjoint (S \ f) e := by
  have hpos : 0 < #(e \ (f ∩ e)) := by
    have := card_sdiff_add_card_inter e (f ∩ e)
    have hle : #(e ∩ (f ∩ e)) ≤ #(f ∩ e) := card_le_card inter_subset_right
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  obtain ⟨hye, hynot⟩ := mem_sdiff.mp hy
  refine not_disjoint_iff.mpr ⟨y, mem_sdiff.mpr ⟨heS hye, fun hyf ↦ hynot ?_⟩, hye⟩
  exact mem_inter.mpr ⟨hyf, hye⟩

/-- Given three pairwise disjoint `2`-element sets `e₁, e₂, e₃`, there are `8` transversal
`3`-element subsets of `e₁ ∪ e₂ ∪ e₃`; if `ℱ` has matching number at most `1` inside
`e₁ ∪ e₂ ∪ e₃`, at least `4` of those `8` transversal `3`-sets lie outside `ℱ`. -/
theorem four_le_card_transversal_three_pairs_sdiff {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) {e₁ e₂ e₃ : Finset α}
    (he₁ : #e₁ = 2) (he₂ : #e₂ = 2) (he₃ : #e₃ = 2)
    (h12 : Disjoint e₁ e₂) (h13 : Disjoint e₁ e₃) (h23 : Disjoint e₂ e₃)
    (hν : setMatchingNum (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃) ≤ 1) :
    let T := ((e₁ ∪ e₂ ∪ e₃).powersetCard 3).filter
      (fun f ↦ ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂ ∧ ¬ Disjoint f e₃);
    #T = 8 ∧ 4 ≤ #(T \ ℱ) := by
  dsimp only
  set S : Finset α := e₁ ∪ e₂ ∪ e₃
  set T : Finset (Finset α) :=
    (S.powersetCard 3).filter fun f ↦ ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂ ∧ ¬ Disjoint f e₃
  have hT8 : #T = 8 := three_pair_transversal_card he₁ he₂ he₃ h12 h13 h23
  refine ⟨hT8, ?_⟩
  have hS6 : #S = 6 := by
    have h12u : #(e₁ ∪ e₂) = 4 := by rw [card_union_of_disjoint h12, he₁, he₂]
    have h123d : Disjoint (e₁ ∪ e₂) e₃ := disjoint_union_left.mpr ⟨h13, h23⟩
    rw [show S = e₁ ∪ e₂ ∪ e₃ from rfl, card_union_of_disjoint h123d, h12u, he₃]
  have hcompl_mem : ∀ f ∈ T, S \ f ∈ T := by
    intro f hf
    dsimp only [T, S] at hf
    rw [three_pair_transversal_eq_image h12 h13 h23, mem_image] at hf
    obtain ⟨⟨x₁, x₂, x₃⟩, hmem, rfl⟩ := hf
    rw [mem_product, mem_product] at hmem
    obtain ⟨hx₁e, hx₂e, hx₃e⟩ := hmem
    have hne12 : x₁ ≠ x₂ := fun h ↦ disjoint_left.mp h12 hx₁e (h ▸ hx₂e)
    have hne13 : x₁ ≠ x₃ := fun h ↦ disjoint_left.mp h13 hx₁e (h ▸ hx₃e)
    have hne23 : x₂ ≠ x₃ := fun h ↦ disjoint_left.mp h23 hx₂e (h ▸ hx₃e)
    have hfS : ({x₁, x₂, x₃} : Finset α) ⊆ S := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hx₁e)
      · exact mem_union_left _ (mem_union_right _ hx₂e)
      · exact mem_union_right _ hx₃e
    have hf3 : #({x₁, x₂, x₃} : Finset α) = 3 := by
      rw [card_insert_of_notMem, card_pair hne23]
      simp [hne12, hne13]
    have hinter₁ : ({x₁, x₂, x₃} : Finset α) ∩ e₁ = {x₁} := by
      ext y
      simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hy, hye⟩ ↦ hy.elim id fun h ↦ h.elim
          (fun h2 ↦ False.elim (disjoint_left.mp h12 hye (h2 ▸ hx₂e)))
          (fun h3 ↦ False.elim (disjoint_left.mp h13 hye (h3 ▸ hx₃e))),
        fun hy ↦ ⟨Or.inl hy, hy ▸ hx₁e⟩⟩
    have hinter₂ : ({x₁, x₂, x₃} : Finset α) ∩ e₂ = {x₂} := by
      ext y
      simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hy, hye⟩ ↦ hy.elim
          (fun h1 ↦ False.elim (disjoint_right.mp h12 hye (h1 ▸ hx₁e)))
          fun h ↦ h.elim id fun h3 ↦ False.elim (disjoint_left.mp h23 hye (h3 ▸ hx₃e)),
        fun hy ↦ ⟨Or.inr (Or.inl hy), hy ▸ hx₂e⟩⟩
    have hinter₃ : ({x₁, x₂, x₃} : Finset α) ∩ e₃ = {x₃} := by
      ext y
      simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hy, hye⟩ ↦ hy.elim
          (fun h1 ↦ False.elim (disjoint_right.mp h13 hye (h1 ▸ hx₁e)))
          fun h ↦ h.elim (fun h2 ↦ False.elim (disjoint_right.mp h23 hye (h2 ▸ hx₂e))) id,
        fun hy ↦ ⟨Or.inr (Or.inr hy), hy ▸ hx₃e⟩⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_, ?_, ?_⟩
    · rw [card_sdiff_of_subset hfS, hS6, hf3]
    · exact not_disjoint_sdiff_of_card_two (subset_union_left.trans subset_union_left) he₁
        (by rw [hinter₁, card_singleton])
    · exact not_disjoint_sdiff_of_card_two (subset_union_right.trans subset_union_left) he₂
        (by rw [hinter₂, card_singleton])
    · exact not_disjoint_sdiff_of_card_two subset_union_right he₃
        (by rw [hinter₃, card_singleton])
  have hle : #(T ∩ ℱ) ≤ #(T \ ℱ) := by
    refine Finset.card_le_card_of_injOn (fun f ↦ S \ f) ?_ ?_
    · intro f hf
      obtain ⟨hfT, hfℱ⟩ := mem_inter.mp (mem_coe.mp hf)
      have hsfT : S \ f ∈ T := hcompl_mem f hfT
      have hsfℱ : S \ f ∉ ℱ := by
        intro hmem
        have hfS : f ⊆ S := (mem_powersetCard.mp (mem_filter.mp hfT).1).1
        have hf3 : #f = 3 := (mem_powersetCard.mp (mem_filter.mp hfT).1).2
        have hne : f ≠ S \ f := fun h ↦ by
          have hdisj : Disjoint f (S \ f) := disjoint_sdiff_self_right
          rw [← h, disjoint_self_iff_empty] at hdisj
          rw [hdisj, card_empty] at hf3
          omega
        have hM : IsSetMatching {f, S \ f} (ℱ.filter fun g ↦ g ⊆ S) := by
          rw [isSetMatching_iff]
          refine ⟨?_, ?_⟩
          · intro g hg
            rcases mem_insert.mp hg with rfl | hg'
            · exact mem_filter.mpr ⟨hfℱ, hfS⟩
            · rw [mem_singleton.mp hg']
              exact mem_filter.mpr ⟨hmem, sdiff_subset⟩
          · intro g₁ hg₁ g₂ hg₂ hgne
            rcases mem_insert.mp hg₁ with rfl | hg₁' <;>
              rcases mem_insert.mp hg₂ with rfl | hg₂'
            · exact (hgne rfl).elim
            · rw [mem_singleton.mp hg₂']
              exact disjoint_sdiff_self_right
            · rw [mem_singleton.mp hg₁']
              exact disjoint_sdiff_self_left
            · rw [mem_singleton.mp hg₁', mem_singleton.mp hg₂'] at hgne
              exact (hgne rfl).elim
        have h2 := le_setMatchingNum_of_isSetMatching hM
        rw [card_pair hne] at h2
        omega
      exact mem_coe.mpr (mem_sdiff.mpr ⟨hsfT, hsfℱ⟩)
    · intro f₁ hf₁ f₂ hf₂ heq
      have hf₁S : f₁ ⊆ S := (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp hf₁).1).1).1
      have hf₂S : f₂ ⊆ S := (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp hf₂).1).1).1
      have := congrArg (fun g ↦ S \ g) heq
      dsimp only at this
      rwa [Finset.sdiff_sdiff_eq_self hf₁S, Finset.sdiff_sdiff_eq_self hf₂S] at this
  have hsplit := card_sdiff_add_card_inter T ℱ
  rw [hT8] at hsplit
  omega

/-- Generalized three-pair transversal bound: given three pairwise disjoint `2`-element sets
`e₁, e₂, e₃` and a `3`-uniform family `ℱ` whose restriction to `e₁ ∪ e₂ ∪ e₃` has matching number
at most `1`, at most `4` sets in `ℱ` lie in `e₁ ∪ e₂ ∪ e₃` and hit all three pairs. -/
theorem card_filter_transversal_three_pairs_le_four {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized 3) {e₁ e₂ e₃ : Finset α}
    (he₁ : #e₁ = 2) (he₂ : #e₂ = 2) (he₃ : #e₃ = 2)
    (h12 : Disjoint e₁ e₂) (h13 : Disjoint e₁ e₃) (h23 : Disjoint e₂ e₃)
    (hν : setMatchingNum (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃) ≤ 1) :
    #{f ∈ ℱ | f ⊆ e₁ ∪ e₂ ∪ e₃ ∧ ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂ ∧ ¬ Disjoint f e₃} ≤ 4 := by
  let T : Finset (Finset α) := ((e₁ ∪ e₂ ∪ e₃).powersetCard 3).filter
    fun f ↦ ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂ ∧ ¬ Disjoint f e₃
  have hsub :
      (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃ ∧ ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂ ∧ ¬ Disjoint f e₃) =
        T ∩ ℱ := by
    ext f
    simp only [T, mem_filter, mem_inter, mem_powersetCard]
    exact ⟨fun ⟨hfℱ, hsub, h1, h2, h3⟩ ↦ ⟨⟨⟨hsub, hsz hfℱ⟩, h1, h2, h3⟩, hfℱ⟩,
      fun ⟨⟨⟨hsub, _⟩, h1, h2, h3⟩, hfℱ⟩ ↦ ⟨hfℱ, hsub, h1, h2, h3⟩⟩
  obtain ⟨hT8, hsdiff⟩ :=
    four_le_card_transversal_three_pairs_sdiff ℱ he₁ he₂ he₃ h12 h13 h23 hν
  change #T = 8 at hT8
  change 4 ≤ #(T \ ℱ) at hsdiff
  have hsplit := card_sdiff_add_card_inter T ℱ
  rw [hsub]
  omega

/-- On `Fin 6`, any `3`-uniform family `ℱ` meeting `{i, 5 - i}` for every `i : Fin 3` with
`setMatchingNum ℱ ≤ 1` has cardinality at most `4`. -/
theorem card_le_four_of_transversal_six {ℱ : Finset (Finset (Fin 6))}
    (hsz : (ℱ : Set (Finset (Fin 6))).Sized 3)
    (hhit : ∀ e ∈ ℱ, ∀ i : Fin 3, ¬ Disjoint e {⟨i.val, by omega⟩, ⟨5 - i.val, by omega⟩})
    (hν : setMatchingNum ℱ ≤ 1) : #ℱ ≤ 4 := by
  let e₁ : Finset (Fin 6) := {0, 5}
  let e₂ : Finset (Fin 6) := {1, 4}
  let e₃ : Finset (Fin 6) := {2, 3}
  have huniv : e₁ ∪ e₂ ∪ e₃ = Finset.univ := by decide
  have hν' : setMatchingNum (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃) ≤ 1 := by
    simpa [huniv] using hν
  have hbound := card_filter_transversal_three_pairs_le_four hsz (by decide : #e₁ = 2)
    (by decide : #e₂ = 2) (by decide : #e₃ = 2) (by decide : Disjoint e₁ e₂)
    (by decide : Disjoint e₁ e₃) (by decide : Disjoint e₂ e₃) hν'
  have hfilter :
      (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃ ∧ ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂ ∧ ¬ Disjoint f e₃) =
        ℱ := by
    ext f
    rw [mem_filter]
    refine ⟨fun h ↦ h.1, fun hf ↦ ⟨hf, huniv.symm ▸ subset_univ f, ?_⟩⟩
    exact ⟨hhit f hf 0, hhit f hf 1, hhit f hf 2⟩
  rwa [hfilter] at hbound

end BaseLemmas

/-! ### 5. Sorted-pair/triple decomposition and shifted coordinate comparison -/

section ShiftedComparison

/-- Any `2`-element subset of a linearly ordered type decomposes as `{a, b}` with `a < b`. -/
theorem exists_sorted_pair {α : Type*} [LinearOrder α] {e : Finset α} (he : #e = 2) :
    ∃ a b : α, a < b ∧ e = {a, b} := by
  let f := e.orderEmbOfFin he
  refine ⟨f 0, f 1, f.lt_iff_lt.mpr (by decide : (0 : Fin 2) < 1), ?_⟩
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [← image_orderEmbOfFin_univ e he, hu, image_insert, image_singleton]

/-- Any `3`-element subset of a linearly ordered type decomposes as `{a, b, c}` with
`a < b < c`. -/
theorem exists_sorted_triple {α : Type*} [LinearOrder α] {e : Finset α} (he : #e = 3) :
    ∃ a b c : α, a < b ∧ b < c ∧ e = {a, b, c} := by
  let f := e.orderEmbOfFin he
  refine ⟨f 0, f 1, f 2, f.lt_iff_lt.mpr (by decide : (0 : Fin 3) < 1),
    f.lt_iff_lt.mpr (by decide : (1 : Fin 3) < 2), ?_⟩
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [← image_orderEmbOfFin_univ e he, hu, image_insert, image_insert, image_singleton]

/-- Coordinatewise monotonicity of membership in a left-compressed family on `2`-element sets. -/
theorem mem_of_isLeftCompressed_pair {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsLeftCompressed ℱ) {a₁ b₁ a₂ b₂ : Fin n} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hmem : ({a₂, b₂} : Finset (Fin n)) ∈ ℱ) :
    ({a₁, b₁} : Finset (Fin n)) ∈ ℱ := by
  refine isCoordShifted_iff_isLeftCompressed.mpr hℱ hmem ?_
  rw [isCoordLe_iff_card_filter_le, card_pair h1.ne, card_pair h2.ne]
  refine ⟨rfl, fun m ↦ ?_⟩
  by_cases hb₂ : b₂ ≤ m
  · have heq : ({x ∈ ({a₁, b₁} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) = {a₁, b₁} := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · exact h1.le.trans (hb.trans hb₂)
      · exact hb.trans hb₂
    rw [heq, card_pair h1.ne, ← card_pair h2.ne]
    exact card_le_card (filter_subset _ _)
  · by_cases ha₂ : a₂ ≤ m
    · have hsub : ({x ∈ ({a₂, b₂} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) ⊆ {a₂} := by
        intro x hx
        rcases mem_filter.mp hx with ⟨hxmem, hxm⟩
        simp only [mem_insert, mem_singleton] at hxmem
        rcases hxmem with rfl | rfl
        · exact mem_singleton_self _
        · exact (hb₂ hxm).elim
      have ha₁ : a₁ ∈ ({x ∈ ({a₁, b₁} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) :=
        mem_filter.mpr ⟨mem_insert_self _ _, ha.trans ha₂⟩
      exact (card_le_card hsub).trans ((card_singleton a₂).trans_le (card_pos.mpr ⟨a₁, ha₁⟩))
    · have hemp : ({x ∈ ({a₂, b₂} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        rcases mem_filter.mp hx with ⟨hxmem, hxm⟩
        simp only [mem_insert, mem_singleton] at hxmem
        rcases hxmem with rfl | rfl
        · exact ha₂ hxm
        · exact ha₂ (h2.le.trans hxm)
      rw [hemp, card_empty]
      exact Nat.zero_le _

/-- Contrapositive coordinatewise monotonicity of non-membership in a left-compressed family on
`2`-element sets. -/
theorem notMem_of_isLeftCompressed_pair {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsLeftCompressed ℱ) {a₁ b₁ a₂ b₂ : Fin n} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hnot : ({a₁, b₁} : Finset (Fin n)) ∉ ℱ) :
    ({a₂, b₂} : Finset (Fin n)) ∉ ℱ :=
  fun hmem ↦ hnot (mem_of_isLeftCompressed_pair hℱ h1 h2 ha hb hmem)

private lemma card_triple_of_lt {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) : #({a, b, c} : Finset α) = 3 := by
  rw [card_insert_of_notMem, card_pair hbc.ne]
  simp [hab.ne, (hab.trans hbc).ne]

/-- Coordinatewise monotonicity of membership in a left-compressed family on `3`-element sets. -/
theorem mem_of_isLeftCompressed_triple {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsLeftCompressed ℱ) {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (h1 : a₁ < b₁) (h1' : b₁ < c₁) (h2 : a₂ < b₂) (h2' : b₂ < c₂)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (hmem : ({a₂, b₂, c₂} : Finset (Fin n)) ∈ ℱ) :
    ({a₁, b₁, c₁} : Finset (Fin n)) ∈ ℱ := by
  refine isCoordShifted_iff_isLeftCompressed.mpr hℱ hmem ?_
  rw [isCoordLe_iff_card_filter_le, card_triple_of_lt h1 h1', card_triple_of_lt h2 h2']
  refine ⟨rfl, fun m ↦ ?_⟩
  by_cases hc₂ : c₂ ≤ m
  · have heq : ({x ∈ ({a₁, b₁, c₁} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) =
        {a₁, b₁, c₁} := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl | rfl)
      · exact (h1.trans h1').le.trans (hc.trans hc₂)
      · exact h1'.le.trans (hc.trans hc₂)
      · exact hc.trans hc₂
    rw [heq, card_triple_of_lt h1 h1', ← card_triple_of_lt h2 h2']
    exact card_le_card (filter_subset _ _)
  · by_cases hb₂ : b₂ ≤ m
    · have hsub₂ : ({x ∈ ({a₂, b₂, c₂} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) ⊆
          {a₂, b₂} := by
        intro x hx
        rcases mem_filter.mp hx with ⟨hxmem, hxm⟩
        simp only [mem_insert, mem_singleton] at hxmem
        rcases hxmem with rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact (hc₂ hxm).elim
      have hsub₁ : ({a₁, b₁} : Finset (Fin n)) ⊆
          ({x ∈ ({a₁, b₁, c₁} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨mem_insert_self _ _, h1.le.trans (hb.trans hb₂)⟩
        · exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hb.trans hb₂⟩
      calc #({x ∈ ({a₂, b₂, c₂} : Finset (Fin n)) | x ≤ m} : Finset (Fin n))
        _ ≤ #({a₂, b₂} : Finset (Fin n)) := card_le_card hsub₂
        _ = 2 := card_pair h2.ne
        _ = #({a₁, b₁} : Finset (Fin n)) := (card_pair h1.ne).symm
        _ ≤ #({x ∈ ({a₁, b₁, c₁} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) :=
            card_le_card hsub₁
    · by_cases ha₂ : a₂ ≤ m
      · have hsub : ({x ∈ ({a₂, b₂, c₂} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) ⊆
            {a₂} := by
          intro x hx
          rcases mem_filter.mp hx with ⟨hxmem, hxm⟩
          simp only [mem_insert, mem_singleton] at hxmem
          rcases hxmem with rfl | rfl | rfl
          · exact mem_singleton_self _
          · exact (hb₂ hxm).elim
          · exact (hb₂ (h2'.le.trans hxm)).elim
        have ha₁ : a₁ ∈ ({x ∈ ({a₁, b₁, c₁} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) :=
          mem_filter.mpr ⟨mem_insert_self _ _, ha.trans ha₂⟩
        exact (card_le_card hsub).trans ((card_singleton a₂).trans_le (card_pos.mpr ⟨a₁, ha₁⟩))
      · have hemp : ({x ∈ ({a₂, b₂, c₂} : Finset (Fin n)) | x ≤ m} : Finset (Fin n)) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro x hx
          rcases mem_filter.mp hx with ⟨hxmem, hxm⟩
          simp only [mem_insert, mem_singleton] at hxmem
          rcases hxmem with rfl | rfl | rfl
          · exact ha₂ hxm
          · exact ha₂ (h2.le.trans hxm)
          · exact ha₂ ((h2.trans h2').le.trans hxm)
        rw [hemp, card_empty]
        exact Nat.zero_le _

/-- Contrapositive coordinatewise monotonicity of non-membership in a left-compressed family on
`3`-element sets. -/
theorem notMem_of_isLeftCompressed_triple {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsLeftCompressed ℱ) {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (h1 : a₁ < b₁) (h1' : b₁ < c₁) (h2 : a₂ < b₂) (h2' : b₂ < c₂)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (hnot : ({a₁, b₁, c₁} : Finset (Fin n)) ∉ ℱ) :
    ({a₂, b₂, c₂} : Finset (Fin n)) ∉ ℱ :=
  fun hmem ↦ hnot (mem_of_isLeftCompressed_triple hℱ h1 h1' h2 h2' ha hb hc hmem)

end ShiftedComparison

end Papers.arxiv_2206_06218
