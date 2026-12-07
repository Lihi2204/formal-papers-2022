module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v6,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.Basic

/-!
# Equivalence Between Complete Non-Ambiguous Trees and Matrices

This module proves that a non-ambiguous tree is complete if and only if every vertex has `0` or
`2` children, shows that occupied row and column indices of a CNAT equal `Finset.range` of its
leaf count, constructs the canonical bijection `cnatEquivCNM` between size-`n` CNATs and `CNM n`,
and transfers the `n`, `n - 1`, and `2 * n - 1` vertex-count identities to `NonAmbiguousTree`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.isComplete_iff_children_card_zero_or_two`:
  completeness of a NAT is equivalent to every vertex having `0` or `2` children.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.row_col_image_eq_range_card_leaves`: occupied rows
  and columns of a CNAT form initial segments of size `T.leaves.card`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.cnatToCNM`, `cnmToCNAT`, `cnatEquivCNM`:
  equivalence between `{T : NonAmbiguousTree // T.IsComplete ∧ T.leaves.card = n}` and `CNM n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.card_leaves_pos`, `card_internals`, `card_vertices`,
  `card_leaves_eq_of_card_vertices`: exact leaf, internal, and total vertex counts for CNATs.

## Source correspondence

Corresponds to Definitions 2.1–2.2 and Section 2.1 (`main.tex`, lines 119–174) of Chen
and Ohlig, `arXiv:2210.11117v6`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

section ChildrenAndMinimality

theorem isRightChild_unique {T : NonAmbiguousTree} {p q₁ q₂ : ℕ × ℕ}
    (h₁ : T.isRightChild p q₁) (h₂ : T.isRightChild p q₂) : q₁ = q₂ := by
  ext
  · exact h₁.2.2.1.trans h₂.2.2.1.symm
  · exact le_antisymm
      (h₁.2.2.2.2 q₂ h₂.2.1 h₂.2.2.1 h₂.2.2.2.1)
      (h₂.2.2.2.2 q₁ h₁.2.1 h₁.2.2.1 h₁.2.2.2.1)

theorem isDownChild_unique {T : NonAmbiguousTree} {p q₁ q₂ : ℕ × ℕ}
    (h₁ : T.isDownChild p q₁) (h₂ : T.isDownChild p q₂) : q₁ = q₂ := by
  ext
  · exact le_antisymm
      (h₁.2.2.2.2 q₂ h₂.2.1 h₂.2.2.1 h₂.2.2.2.1)
      (h₂.2.2.2.2 q₁ h₁.2.1 h₁.2.2.1 h₁.2.2.2.1)
  · exact h₁.2.2.1.trans h₂.2.2.1.symm

theorem exists_isRightChild_iff {T : NonAmbiguousTree} {p : ℕ × ℕ} (hp : p ∈ T.vertices) :
    (∃ q, T.isRightChild p q) ↔ ∃ q ∈ T.vertices, q.1 = p.1 ∧ p.2 < q.2 := by
  constructor
  · rintro ⟨q, _, hq, h1, h2, _⟩
    exact ⟨q, hq, h1, h2⟩
  · rintro ⟨q₀, hq₀, h1, h2⟩
    let S := T.vertices.filter (fun r ↦ r.1 = p.1 ∧ p.2 < r.2)
    have hS : S.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, h1, h2⟩⟩
    obtain ⟨q, hqS, hmin⟩ := S.exists_min_image Prod.snd hS
    rcases Finset.mem_filter.mp hqS with ⟨hq, hq1, hq2⟩
    refine ⟨q, hp, hq, hq1, hq2, fun r hr hr1 hr2 ↦ ?_⟩
    exact hmin r (Finset.mem_filter.mpr ⟨hr, hr1, hr2⟩)

theorem exists_isDownChild_iff {T : NonAmbiguousTree} {p : ℕ × ℕ} (hp : p ∈ T.vertices) :
    (∃ q, T.isDownChild p q) ↔ ∃ q ∈ T.vertices, q.2 = p.2 ∧ p.1 < q.1 := by
  constructor
  · rintro ⟨q, _, hq, h1, h2, _⟩
    exact ⟨q, hq, h1, h2⟩
  · rintro ⟨q₀, hq₀, h1, h2⟩
    let S := T.vertices.filter (fun r ↦ r.2 = p.2 ∧ p.1 < r.1)
    have hS : S.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, h1, h2⟩⟩
    obtain ⟨q, hqS, hmin⟩ := S.exists_min_image Prod.fst hS
    rcases Finset.mem_filter.mp hqS with ⟨hq, hq1, hq2⟩
    refine ⟨q, hp, hq, hq1, hq2, fun r hr hr1 hr2 ↦ ?_⟩
    exact hmin r (Finset.mem_filter.mpr ⟨hr, hr1, hr2⟩)

theorem ne_of_isRightChild_isDownChild {T : NonAmbiguousTree} {p q₁ q₂ : ℕ × ℕ}
    (h₁ : T.isRightChild p q₁) (h₂ : T.isDownChild p q₂) : q₁ ≠ q₂ := by
  intro heq
  have : p.1 < p.1 := by
    calc p.1 < q₂.1 := h₂.2.2.2.1
      _ = q₁.1 := by rw [heq]
      _ = p.1 := h₁.2.2.1
  exact lt_irrefl _ this

/-- A non-ambiguous tree is complete if and only if every vertex has either `0` or `2` children. -/
theorem isComplete_iff_children_card_zero_or_two (T : NonAmbiguousTree) :
    T.IsComplete ↔ ∀ p ∈ T, (T.children p).card = 0 ∨ (T.children p).card = 2 := by
  rw [isComplete_def]
  refine forall₂_congr fun p hp ↦ ?_
  rw [← exists_isRightChild_iff hp, ← exists_isDownChild_iff hp]
  by_cases hR : ∃ q, T.isRightChild p q <;> by_cases hD : ∃ q, T.isDownChild p q
  · rcases hR with ⟨qR, hqR⟩
    rcases hD with ⟨qD, hqD⟩
    have hne : qR ≠ qD := ne_of_isRightChild_isDownChild hqR hqD
    have hch : T.children p = {qR, qD} := by
      ext q
      simp only [mem_children, isChild_def, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (isRightChild_unique h' hqR))
          (fun h' ↦ Or.inr (isDownChild_unique h' hqD)),
        fun h ↦ h.elim (fun h' ↦ Or.inl (h' ▸ hqR)) (fun h' ↦ Or.inr (h' ▸ hqD))⟩
    rw [hch, Finset.card_pair hne]
    simp only [OfNat.ofNat_ne_zero, or_true, iff_true]
    exact ⟨fun _ ↦ ⟨qD, hqD⟩, fun _ ↦ ⟨qR, hqR⟩⟩
  · rcases hR with ⟨qR, hqR⟩
    have hch : T.children p = {qR} := by
      ext q
      simp only [mem_children, isChild_def, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h' ↦ isRightChild_unique h' hqR)
          (fun h' ↦ False.elim (hD ⟨q, h'⟩)),
        fun h ↦ Or.inl (h ▸ hqR)⟩
    rw [hch, Finset.card_singleton]
    simp only [one_ne_zero, OfNat.one_ne_ofNat, or_self, iff_false]
    exact fun h ↦ hD (h.mp ⟨qR, hqR⟩)
  · rcases hD with ⟨qD, hqD⟩
    have hch : T.children p = {qD} := by
      ext q
      simp only [mem_children, isChild_def, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h' ↦ False.elim (hR ⟨q, h'⟩))
          (fun h' ↦ isDownChild_unique h' hqD),
        fun h ↦ Or.inr (h ▸ hqD)⟩
    rw [hch, Finset.card_singleton]
    simp only [one_ne_zero, OfNat.one_ne_ofNat, or_self, iff_false]
    exact fun h ↦ hR (h.mpr ⟨qD, hqD⟩)
  · have hch : T.children p = ∅ := by
      ext q
      simp only [mem_children, isChild_def, Finset.notMem_empty, iff_false, not_or]
      exact ⟨fun h' ↦ hR ⟨q, h'⟩, fun h' ↦ hD ⟨q, h'⟩⟩
    rw [hch, Finset.card_empty]
    simp only [true_or, iff_true]
    exact ⟨fun h ↦ False.elim (hR h), fun h ↦ False.elim (hD h)⟩

theorem isLeaf_iff_children_eq_empty {T : NonAmbiguousTree} {p : ℕ × ℕ} (hp : p ∈ T.vertices) :
    T.isLeaf p ↔ T.children p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  have h1 : (∀ q ∈ T.vertices, q.1 = p.1 → q.2 ≤ p.2) ↔ ¬ ∃ q, T.isRightChild p q := by
    rw [exists_isRightChild_iff hp]
    push Not
    rfl
  have h2 : (∀ q ∈ T.vertices, q.2 = p.2 → q.1 ≤ p.1) ↔ ¬ ∃ q, T.isDownChild p q := by
    rw [exists_isDownChild_iff hp]
    push Not
    rfl
  simp only [isLeaf_def, hp, true_and, h1, h2, mem_children, isChild_def, not_or, not_exists,
    forall_and]

private theorem finset_eq_range_card_of_downward_closed (S : Finset ℕ)
    (hdown : ∀ k ∈ S, ∀ i < k, i ∈ S) : S = Finset.range S.card := by
  by_cases hne : S.Nonempty
  · let m := S.max' hne
    have hSm : S = Finset.range (m + 1) := by
      ext i
      simp only [Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨fun hi ↦ Finset.le_max' S i hi, fun hi ↦ ?_⟩
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact hdown m (Finset.max'_mem S hne) i hlt
      · exact Finset.max'_mem S hne
    rw [hSm, Finset.card_range]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- For a complete non-ambiguous tree `T`, the occupied row indices and occupied column indices
are each equal to `Finset.range T.leaves.card`. -/
theorem row_col_image_eq_range_card_leaves {T : NonAmbiguousTree} (hC : T.IsComplete) :
    T.vertices.image Prod.fst = Finset.range T.leaves.card ∧
    T.vertices.image Prod.snd = Finset.range T.leaves.card := by
  have hrow_eq : (T.vertices.image Prod.fst).card = T.leaves.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h1 ↦ ?_)
      (fun i hi ↦ ?_)
    · exact Finset.mem_image.mpr ⟨p, (mem_leaves.mp hp).1, rfl⟩
    · rw [mem_leaves] at hp₁ hp₂
      ext
      · exact h1
      · exact le_antisymm (hp₂.2.1 p₁ hp₁.1 h1) (hp₁.2.1 p₂ hp₂.1 h1.symm)
    · rcases Finset.mem_image.mp hi with ⟨p₀, hp₀, rfl⟩
      let S := T.vertices.filter (fun r ↦ r.1 = p₀.1)
      have hS : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
      obtain ⟨q, hqS, hmax⟩ := S.exists_max_image Prod.snd hS
      rcases Finset.mem_filter.mp hqS with ⟨hq, hq1⟩
      have hright : ∀ r ∈ T.vertices, r.1 = q.1 → r.2 ≤ q.2 := by
        intro r hr hr1
        exact hmax r (Finset.mem_filter.mpr ⟨hr, hr1.trans hq1⟩)
      have hdown : ∀ r ∈ T.vertices, r.2 = q.2 → r.1 ≤ q.1 := by
        have hnoR : ¬ ∃ r ∈ T.vertices, r.1 = q.1 ∧ q.2 < r.2 := by
          push Not; exact hright
        have hnoD : ¬ ∃ r ∈ T.vertices, r.2 = q.2 ∧ q.1 < r.1 :=
          fun h ↦ hnoR ((hC q hq).mpr h)
        push Not at hnoD
        exact hnoD
      exact ⟨q, mem_leaves.mpr ⟨hq, hright, hdown⟩, hq1⟩
  have hcol_eq : (T.vertices.image Prod.snd).card = T.leaves.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h2 ↦ ?_)
      (fun j hj ↦ ?_)
    · exact Finset.mem_image.mpr ⟨p, (mem_leaves.mp hp).1, rfl⟩
    · rw [mem_leaves] at hp₁ hp₂
      ext
      · exact le_antisymm (hp₂.2.2 p₁ hp₁.1 h2) (hp₁.2.2 p₂ hp₂.1 h2.symm)
      · exact h2
    · rcases Finset.mem_image.mp hj with ⟨p₀, hp₀, rfl⟩
      let S := T.vertices.filter (fun r ↦ r.2 = p₀.2)
      have hS : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
      obtain ⟨q, hqS, hmax⟩ := S.exists_max_image Prod.fst hS
      rcases Finset.mem_filter.mp hqS with ⟨hq, hq2⟩
      have hdown : ∀ r ∈ T.vertices, r.2 = q.2 → r.1 ≤ q.1 := by
        intro r hr hr2
        exact hmax r (Finset.mem_filter.mpr ⟨hr, hr2.trans hq2⟩)
      have hright : ∀ r ∈ T.vertices, r.1 = q.1 → r.2 ≤ q.2 := by
        have hnoD : ¬ ∃ r ∈ T.vertices, r.2 = q.2 ∧ q.1 < r.1 := by
          push Not; exact hdown
        have hnoR : ¬ ∃ r ∈ T.vertices, r.1 = q.1 ∧ q.2 < r.2 :=
          fun h ↦ hnoD ((hC q hq).mp h)
        push Not at hnoR
        exact hnoR
      exact ⟨q, mem_leaves.mpr ⟨hq, hright, hdown⟩, hq2⟩
  refine ⟨?_, ?_⟩
  · rw [← hrow_eq]
    refine finset_eq_range_card_of_downward_closed _ fun k hk i hik ↦ ?_
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hq1⟩ := T.row_minimal p hp i hik
    exact Finset.mem_image.mpr ⟨q, hq, hq1⟩
  · rw [← hcol_eq]
    refine finset_eq_range_card_of_downward_closed _ fun k hk j hjk ↦ ?_
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hq2⟩ := T.col_minimal p hp j hjk
    exact Finset.mem_image.mpr ⟨q, hq, hq2⟩

end ChildrenAndMinimality

/-! ### Bijection between size-`n` CNATs and `CNM n` -/

private def finProdEmb (n : ℕ) : Fin n × Fin n ↪ ℕ × ℕ :=
  ⟨fun p ↦ (p.1.val, p.2.val), fun _ _ h ↦
    Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)⟩

/-- Forward map sending a size-`n` CNAT to its `n × n` CNM. -/
def cnatToCNM (n : ℕ)
    (T : {T : NonAmbiguousTree // T.IsComplete ∧ T.leaves.card = n}) : CNM n :=
  have hbounds := row_col_image_eq_range_card_leaves T.2.1
  have hrow : T.1.vertices.image Prod.fst = Finset.range n :=
    hbounds.1.trans (congrArg Finset.range T.2.2)
  have hcol : T.1.vertices.image Prod.snd = Finset.range n :=
    hbounds.2.trans (congrArg Finset.range T.2.2)
  have hpos : 0 < n := by
    have h0 : 0 ∈ T.1.vertices.image Prod.fst :=
      Finset.mem_image.mpr ⟨(0, 0), T.1.root_mem, rfl⟩
    rw [hrow, Finset.mem_range] at h0
    exact h0
  let verts : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ (p.1.val, p.2.val) ∈ T.1.vertices
  have hmem : ∀ p : Fin n × Fin n, p ∈ verts ↔ (p.1.val, p.2.val) ∈ T.1.vertices := by
    intro p
    simp only [verts, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt1 : ∀ q ∈ T.1.vertices, q.1 < n := fun q hq ↦ by
    have : q.1 ∈ Finset.range n := hrow ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩
    exact Finset.mem_range.mp this
  have hlt2 : ∀ q ∈ T.1.vertices, q.2 < n := fun q hq ↦ by
    have : q.2 ∈ Finset.range n := hcol ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩
    exact Finset.mem_range.mp this
  { pos := hpos
    vertices := verts
    root_mem := (hmem _).mpr T.1.root_mem
    nonAmbiguous := fun p hp hne ↦ by
      have hp' : (p.1.val, p.2.val) ∈ T.1.vertices := (hmem p).mp hp
      have hne' : (p.1.val, p.2.val) ≠ (0, 0) := fun heq ↦
        hne (Prod.ext (Fin.ext (Prod.mk.inj heq).1) (Fin.ext (Prod.mk.inj heq).2))
      have hL : (∃ r ∈ verts, r.1 = p.1 ∧ r.2 < p.2) ↔
          (∃ r ∈ T.1.vertices, r.1 = p.1.val ∧ r.2 < p.2.val) := by
        constructor
        · rintro ⟨r, hr, h1, h2⟩
          exact ⟨(r.1.val, r.2.val), (hmem r).mp hr, congrArg Fin.val h1, h2⟩
        · rintro ⟨r, hr, h1, h2⟩
          exact ⟨(⟨r.1, hlt1 r hr⟩, ⟨r.2, hlt2 r hr⟩), (hmem _).mpr hr, Fin.ext h1, h2⟩
      have hU : (∃ r ∈ verts, r.2 = p.2 ∧ r.1 < p.1) ↔
          (∃ r ∈ T.1.vertices, r.2 = p.2.val ∧ r.1 < p.1.val) := by
        constructor
        · rintro ⟨r, hr, h2, h1⟩
          exact ⟨(r.1.val, r.2.val), (hmem r).mp hr, congrArg Fin.val h2, h1⟩
        · rintro ⟨r, hr, h2, h1⟩
          exact ⟨(⟨r.1, hlt1 r hr⟩, ⟨r.2, hlt2 r hr⟩), (hmem _).mpr hr, Fin.ext h2, h1⟩
      rcases T.1.nonAmbiguous (p.1.val, p.2.val) hp' hne' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨hL.mpr ha, fun h ↦ hb (hU.mp h)⟩
      · exact Or.inr ⟨hU.mpr ha, fun h ↦ hb (hL.mp h)⟩
    complete := fun p hp ↦ by
      have hp' : (p.1.val, p.2.val) ∈ T.1.vertices := (hmem p).mp hp
      have hR : (∃ q ∈ verts, q.1 = p.1 ∧ p.2 < q.2) ↔
          (∃ q ∈ T.1.vertices, q.1 = p.1.val ∧ p.2.val < q.2) := by
        constructor
        · rintro ⟨q, hq, h1, h2⟩
          exact ⟨(q.1.val, q.2.val), (hmem q).mp hq, congrArg Fin.val h1, h2⟩
        · rintro ⟨q, hq, h1, h2⟩
          exact ⟨(⟨q.1, hlt1 q hq⟩, ⟨q.2, hlt2 q hq⟩), (hmem _).mpr hq, Fin.ext h1, h2⟩
      have hD : (∃ q ∈ verts, q.2 = p.2 ∧ p.1 < q.1) ↔
          (∃ q ∈ T.1.vertices, q.2 = p.2.val ∧ p.1.val < q.1) := by
        constructor
        · rintro ⟨q, hq, h2, h1⟩
          exact ⟨(q.1.val, q.2.val), (hmem q).mp hq, congrArg Fin.val h2, h1⟩
        · rintro ⟨q, hq, h2, h1⟩
          exact ⟨(⟨q.1, hlt1 q hq⟩, ⟨q.2, hlt2 q hq⟩), (hmem _).mpr hq, Fin.ext h2, h1⟩
      rw [hR, hD]
      exact T.2.1 (p.1.val, p.2.val) hp'
    row_nonempty := fun i ↦ by
      have hi : i.val ∈ T.1.vertices.image Prod.fst := hrow ▸ Finset.mem_range.mpr i.isLt
      rcases Finset.mem_image.mp hi with ⟨⟨q1, q2⟩, hq, hq1⟩
      dsimp only at hq1
      exact ⟨⟨q2, hlt2 (q1, q2) hq⟩, (hmem _).mpr (hq1 ▸ hq)⟩
    col_nonempty := fun j ↦ by
      have hj : j.val ∈ T.1.vertices.image Prod.snd := hcol ▸ Finset.mem_range.mpr j.isLt
      rcases Finset.mem_image.mp hj with ⟨⟨q1, q2⟩, hq, hq2⟩
      dsimp only at hq2
      exact ⟨⟨q1, hlt1 (q1, q2) hq⟩, (hmem _).mpr (hq2 ▸ hq)⟩ }

/-- Inverse map sending an `n × n` CNM to its size-`n` CNAT. -/
def cnmToCNAT {n : ℕ} (M : CNM n) :
    {T : NonAmbiguousTree // T.IsComplete ∧ T.leaves.card = n} :=
  let emb := finProdEmb n
  let verts : Finset (ℕ × ℕ) := M.vertices.map emb
  let T : NonAmbiguousTree :=
    { vertices := verts
      root_mem := Finset.mem_map.mpr ⟨M.root, M.root_mem, rfl⟩
      nonAmbiguous := fun p hp hne ↦ by
        rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
        have hne' : p' ≠ M.root := fun h ↦ hne (by subst h; rfl)
        have hL : (∃ r ∈ verts, r.1 = p'.1.val ∧ r.2 < p'.2.val) ↔
            (∃ r ∈ M.vertices, r.1 = p'.1 ∧ r.2 < p'.2) := by
          constructor
          · rintro ⟨r, hr, h1, h2⟩
            rcases Finset.mem_map.mp hr with ⟨r', hr', rfl⟩
            exact ⟨r', hr', Fin.ext h1, h2⟩
          · rintro ⟨r', hr', h1, h2⟩
            exact ⟨emb r', Finset.mem_map.mpr ⟨r', hr', rfl⟩, congrArg Fin.val h1, h2⟩
        have hU : (∃ r ∈ verts, r.2 = p'.2.val ∧ r.1 < p'.1.val) ↔
            (∃ r ∈ M.vertices, r.2 = p'.2 ∧ r.1 < p'.1) := by
          constructor
          · rintro ⟨r, hr, h2, h1⟩
            rcases Finset.mem_map.mp hr with ⟨r', hr', rfl⟩
            exact ⟨r', hr', Fin.ext h2, h1⟩
          · rintro ⟨r', hr', h2, h1⟩
            exact ⟨emb r', Finset.mem_map.mpr ⟨r', hr', rfl⟩, congrArg Fin.val h2, h1⟩
        rcases M.nonAmbiguous p' hp' hne' with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨hL.mpr ha, fun h ↦ hb (hU.mp h)⟩
        · exact Or.inr ⟨hU.mpr ha, fun h ↦ hb (hL.mp h)⟩
      row_minimal := fun p hp i hik ↦ by
        rcases Finset.mem_map.mp hp with ⟨p', _, rfl⟩
        have hi : i < n := lt_trans hik p'.1.isLt
        obtain ⟨j, hj⟩ := M.row_nonempty ⟨i, hi⟩
        exact ⟨emb (⟨i, hi⟩, j), Finset.mem_map.mpr ⟨(⟨i, hi⟩, j), hj, rfl⟩, rfl⟩
      col_minimal := fun p hp j hjk ↦ by
        rcases Finset.mem_map.mp hp with ⟨p', _, rfl⟩
        have hj : j < n := lt_trans hjk p'.2.isLt
        obtain ⟨i, hi⟩ := M.col_nonempty ⟨j, hj⟩
        exact ⟨emb (i, ⟨j, hj⟩), Finset.mem_map.mpr ⟨(i, ⟨j, hj⟩), hi, rfl⟩, rfl⟩ }
  have hC : T.IsComplete := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
    have hR : (∃ q ∈ T.vertices, q.1 = p'.1.val ∧ p'.2.val < q.2) ↔
        (∃ q ∈ M.vertices, q.1 = p'.1 ∧ p'.2 < q.2) := by
      constructor
      · rintro ⟨q, hq, h1, h2⟩
        rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
        exact ⟨q', hq', Fin.ext h1, h2⟩
      · rintro ⟨q', hq', h1, h2⟩
        exact ⟨emb q', Finset.mem_map.mpr ⟨q', hq', rfl⟩, congrArg Fin.val h1, h2⟩
    have hD : (∃ q ∈ T.vertices, q.2 = p'.2.val ∧ p'.1.val < q.1) ↔
        (∃ q ∈ M.vertices, q.2 = p'.2 ∧ p'.1 < q.1) := by
      constructor
      · rintro ⟨q, hq, h2, h1⟩
        rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
        exact ⟨q', hq', Fin.ext h2, h1⟩
      · rintro ⟨q', hq', h2, h1⟩
        exact ⟨emb q', Finset.mem_map.mpr ⟨q', hq', rfl⟩, congrArg Fin.val h2, h1⟩
    exact hR.trans ((M.complete p' hp').trans hD.symm)
  have hleaves : T.leaves = M.leaves.map emb := by
    ext p
    simp only [mem_leaves, isLeaf_def, Finset.mem_map, CNM.mem_leaves, CNM.isLeaf_def]
    constructor
    · rintro ⟨hp, hR, hD⟩
      rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
      refine ⟨p', ⟨hp', fun q hq hq1 ↦ ?_, fun q hq hq2 ↦ ?_⟩, rfl⟩
      · exact hR (emb q) (Finset.mem_map.mpr ⟨q, hq, rfl⟩) (congrArg Fin.val hq1)
      · exact hD (emb q) (Finset.mem_map.mpr ⟨q, hq, rfl⟩) (congrArg Fin.val hq2)
    · rintro ⟨p', ⟨hp', hR, hD⟩, rfl⟩
      refine ⟨Finset.mem_map.mpr ⟨p', hp', rfl⟩, fun q hq hq1 ↦ ?_, fun q hq hq2 ↦ ?_⟩
      · rcases Finset.mem_map.mp hq with ⟨q', q'_mem, rfl⟩
        exact hR q' q'_mem (Fin.ext hq1)
      · rcases Finset.mem_map.mp hq with ⟨q', q'_mem, rfl⟩
        exact hD q' q'_mem (Fin.ext hq2)
  ⟨T, hC, by rw [hleaves, Finset.card_map, M.card_leaves]⟩

/-- Canonical bijection between complete non-ambiguous trees with `n` leaves and `n × n`
complete non-ambiguous matrices. -/
def cnatEquivCNM (n : ℕ) :
    {T : NonAmbiguousTree // T.IsComplete ∧ T.leaves.card = n} ≃ CNM n where
  toFun := cnatToCNM n
  invFun := cnmToCNAT
  left_inv := fun ⟨T, hC, hcard⟩ ↦ by
    apply Subtype.ext
    ext ⟨i, j⟩
    have hbounds := row_col_image_eq_range_card_leaves hC
    have hrow : T.vertices.image Prod.fst = Finset.range n :=
      hbounds.1.trans (congrArg Finset.range hcard)
    have hcol : T.vertices.image Prod.snd = Finset.range n :=
      hbounds.2.trans (congrArg Finset.range hcard)
    simp only [cnmToCNAT, cnatToCNM, finProdEmb, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, heq⟩
      exact heq ▸ hp
    · intro hij
      have hi : i < n := Finset.mem_range.mp (hrow ▸ Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩)
      have hj : j < n := Finset.mem_range.mp (hcol ▸ Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩)
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij, rfl⟩
  right_inv := fun M ↦ by
    ext ⟨i, j⟩
    simp only [cnatToCNM, cnmToCNAT, finProdEmb, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · rintro ⟨q, hq, hqe⟩
      have heq : q = (i, j) :=
        Prod.ext (Fin.ext (Prod.mk.inj hqe).1) (Fin.ext (Prod.mk.inj hqe).2)
      exact heq ▸ hq
    · intro hij
      exact ⟨(i, j), hij, rfl⟩

theorem cnatEquivCNM_apply {n : ℕ}
    (T : {T : NonAmbiguousTree // T.IsComplete ∧ T.leaves.card = n}) :
    cnatEquivCNM n T = cnatToCNM n T := by
  rw [cnatEquivCNM]
  rfl

theorem cnatEquivCNM_symm_apply {n : ℕ} (M : CNM n) :
    (cnatEquivCNM n).symm M = cnmToCNAT M := by
  let _ := M.vertices
  rw [cnatEquivCNM]
  rfl

@[simp]
theorem mem_cnatEquivCNM_iff {n : ℕ}
    (T : {T : NonAmbiguousTree // T.IsComplete ∧ T.leaves.card = n}) (p : Fin n × Fin n) :
    p ∈ (cnatEquivCNM n T).vertices ↔ (p.1.val, p.2.val) ∈ T.1.vertices := by
  rw [cnatEquivCNM_apply, cnatToCNM]
  simp

theorem mem_cnatEquivCNM_symm_iff {n : ℕ} (M : CNM n) (p : ℕ × ℕ) :
    p ∈ ((cnatEquivCNM n).symm M).1.vertices ↔
      ∃ q ∈ M.vertices, q.1.val = p.1 ∧ q.2.val = p.2 := by
  rw [cnatEquivCNM_symm_apply, cnmToCNAT]
  simp only [finProdEmb, Finset.mem_map]
  constructor
  · rintro ⟨q, hq, heq⟩
    exact ⟨q, hq, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
  · rintro ⟨q, hq, h1, h2⟩
    exact ⟨q, hq, Prod.ext h1 h2⟩

/-! ### Leaf, internal, and vertex counts on `NonAmbiguousTree` -/

private theorem card_vertices_eq_of_isComplete {T : NonAmbiguousTree} (hC : T.IsComplete) :
    T.vertices.card = (cnatEquivCNM T.leaves.card ⟨T, hC, rfl⟩).vertices.card := by
  have hbounds := row_col_image_eq_range_card_leaves hC
  symm
  refine Finset.card_bij (fun q _ ↦ (q.1.val, q.2.val)) ?_ ?_ ?_
  · intro q hq
    exact (mem_cnatEquivCNM_iff ⟨T, hC, rfl⟩ q).mp hq
  · intro q₁ _ q₂ _ h
    exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
  · intro p hp
    have hp1 : p.1 < T.leaves.card :=
      Finset.mem_range.mp (hbounds.1 ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have hp2 : p.2 < T.leaves.card :=
      Finset.mem_range.mp (hbounds.2 ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    exact ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩),
      (mem_cnatEquivCNM_iff ⟨T, hC, rfl⟩ (⟨p.1, hp1⟩, ⟨p.2, hp2⟩)).mpr hp, rfl⟩

/-- Every complete non-ambiguous tree has at least one leaf. -/
theorem card_leaves_pos {T : NonAmbiguousTree} (hC : T.IsComplete) : 0 < T.leaves.card :=
  (cnatEquivCNM T.leaves.card ⟨T, hC, rfl⟩).pos

/-- Every complete non-ambiguous tree has `2 * T.leaves.card - 1` vertices. -/
theorem card_vertices {T : NonAmbiguousTree} (hC : T.IsComplete) :
    T.vertices.card = 2 * T.leaves.card - 1 := by
  rw [card_vertices_eq_of_isComplete hC]
  exact (cnatEquivCNM T.leaves.card ⟨T, hC, rfl⟩).card_vertices

/-- Every complete non-ambiguous tree has `T.leaves.card - 1` internal vertices. -/
theorem card_internals {T : NonAmbiguousTree} (hC : T.IsComplete) :
    T.internals.card = T.leaves.card - 1 := by
  have hdisj : Disjoint T.leaves T.internals := by
    rw [Finset.disjoint_left]
    intro p hpL hpI
    exact (mem_internals.mp hpI).2 (mem_leaves.mp hpL)
  have hunion : T.leaves ∪ T.internals = T.vertices := by
    ext p
    simp only [Finset.mem_union, mem_leaves, mem_internals]
    constructor
    · rintro (hL | ⟨hp, _⟩)
      · rw [isLeaf_def] at hL; exact hL.1
      · exact hp
    · intro hp
      by_cases hL : T.isLeaf p
      · exact Or.inl hL
      · exact Or.inr ⟨hp, hL⟩
  have hadd : T.leaves.card + T.internals.card = T.vertices.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hv := card_vertices hC
  have hpos := card_leaves_pos hC
  omega

/-- A complete non-ambiguous tree with `2 * n - 1` vertices (`0 < n`) has `n` leaves and `n - 1`
internal vertices. -/
theorem card_leaves_eq_of_card_vertices {T : NonAmbiguousTree} (hC : T.IsComplete)
    {n : ℕ} (hn : 0 < n) (hcard : T.vertices.card = 2 * n - 1) :
    T.leaves.card = n ∧ T.internals.card = n - 1 := by
  have hv := card_vertices hC
  have hi := card_internals hC
  have hpos := card_leaves_pos hC
  omega

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
