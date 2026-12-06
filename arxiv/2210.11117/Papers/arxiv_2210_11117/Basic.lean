module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.CNATDefs

/-!
# Structural API for Complete Non-Ambiguous Matrices

This module develops the parent-child binary tree structure, leaf and vertex cardinality
identities, upper-diagonal characterizations, second-diagonal bounds, transpose parent duality,
and concrete low-order `CNM` examples inside `Papers.arxiv_2210_11117`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.mem_internals_iff_exists_right`,
  `mem_internals_iff_exists_down`, `disjoint_leaves_internals`, `leaves_union_internals`,
  `card_leaves_add_card_internals`: partition of CNM vertices into leaves and internals.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.existsUnique_parent`, `rightChild`,
  `downChild`: binary tree parent-child structure on a CNM.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.card_leaves`, `card_internals`, `card_vertices`:
  exact counts `n`, `n - 1`, and `2 * n - 1`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.isUpperDiagonal_iff_leaves`,
  `mem_of_isUpperDiagonal_lt`, `isInternal_iff_lt_of_isUpperDiagonal`, `secondDiagPos_sum`,
  `CNM.secondDiagPos_mem_internals`: upper-diagonal and second-diagonal properties.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.isParent_transpose`: transposition duality for
  `CNM.isParent`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.one`, `two`, `three`, `threeCycle`,
  `fourUpperDiag`: concrete `CNM` witnesses.

## Source correspondence

Corresponds to the structural consequences in Sections 2.1, 4.1, and 4.2 of Chen and Ohlig,
`arXiv:2210.11117v2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

namespace CNM

section Basic

variable {n : ℕ}

theorem mem_internals_iff_exists_right {M : CNM n} {p : Fin n × Fin n} (hp : p ∈ M.vertices) :
    p ∈ M.internals ↔ ∃ q ∈ M.vertices, q.1 = p.1 ∧ p.2 < q.2 := by
  rw [mem_internals, isLeaf_iff_rightmost hp]
  simp only [hp, true_and]
  push Not
  rfl

theorem mem_internals_iff_exists_down {M : CNM n} {p : Fin n × Fin n} (hp : p ∈ M.vertices) :
    p ∈ M.internals ↔ ∃ q ∈ M.vertices, q.2 = p.2 ∧ p.1 < q.1 := by
  rw [mem_internals_iff_exists_right hp, M.complete p hp]

theorem disjoint_leaves_internals (M : CNM n) : Disjoint M.leaves M.internals := by
  rw [Finset.disjoint_left]
  intro p hpL hpI
  exact (M.mem_internals.mp hpI).2 (M.mem_leaves.mp hpL)

theorem leaves_union_internals (M : CNM n) : M.leaves ∪ M.internals = M.vertices := by
  ext p
  simp only [Finset.mem_union, mem_leaves, mem_internals]
  exact ⟨fun h ↦ h.elim isLeaf_mem And.left,
    fun hp ↦ if hL : M.isLeaf p then Or.inl hL else Or.inr ⟨hp, hL⟩⟩

theorem card_leaves_add_card_internals (M : CNM n) :
    M.leaves.card + M.internals.card = M.vertices.card := by
  rw [← Finset.card_union_of_disjoint M.disjoint_leaves_internals, M.leaves_union_internals]

/-! ### Parent-child binary tree structure and cardinalities -/

/-- Equivalent characterization of `isLeftParent`: `p` is the rightmost occupied entry strictly
to the left of `q` in the same row. -/
theorem isLeftParent_iff_max_left (M : CNM n) (p q : Fin n × Fin n) :
    M.isLeftParent p q ↔
      p ∈ M.vertices ∧ q ∈ M.vertices ∧ q.1 = p.1 ∧ p.2 < q.2 ∧
        ∀ r ∈ M.vertices, r.1 = q.1 → r.2 < q.2 → r.2 ≤ p.2 := by
  rw [M.isLeftParent_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun h1 ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h r hr hr1 hr2
    by_contra hlt
    exact not_le_of_gt hr2 (h r hr (hr1.trans h1) (lt_of_not_ge hlt))
  · intro h r hr hr1 hr2
    by_contra hlt
    exact not_le_of_gt hr2 (h r hr (hr1.trans h1.symm) (lt_of_not_ge hlt))

/-- Equivalent characterization of `isUpParent`: `p` is the bottommost occupied entry strictly
above `q` in the same column. -/
theorem isUpParent_iff_max_up (M : CNM n) (p q : Fin n × Fin n) :
    M.isUpParent p q ↔
      p ∈ M.vertices ∧ q ∈ M.vertices ∧ q.2 = p.2 ∧ p.1 < q.1 ∧
        ∀ r ∈ M.vertices, r.2 = q.2 → r.1 < q.1 → r.1 ≤ p.1 := by
  rw [M.isUpParent_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun h2 ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h r hr hr2 hr1
    by_contra hlt
    exact not_le_of_gt hr1 (h r hr (hr2.trans h2) (lt_of_not_ge hlt))
  · intro h r hr hr2 hr1
    by_contra hlt
    exact not_le_of_gt hr1 (h r hr (hr2.trans h2.symm) (lt_of_not_ge hlt))

theorem isLeftParent_ne_root {M : CNM n} {p q : Fin n × Fin n} (h : M.isLeftParent p q) :
    q ≠ M.root := by
  rw [isLeftParent_def] at h
  intro heq
  have hlt : p.2.val < q.2.val := h.2.2.2.1
  rw [heq, root_snd_val] at hlt
  exact Nat.not_lt_zero _ hlt

theorem isUpParent_ne_root {M : CNM n} {p q : Fin n × Fin n} (h : M.isUpParent p q) :
    q ≠ M.root := by
  rw [isUpParent_def] at h
  intro heq
  have hlt : p.1.val < q.1.val := h.2.2.2.1
  rw [heq, root_fst_val] at hlt
  exact Nat.not_lt_zero _ hlt

theorem isParent_ne_root {M : CNM n} {p q : Fin n × Fin n} (h : M.isParent p q) :
    q ≠ M.root := by
  rw [isParent_def] at h
  exact h.elim isLeftParent_ne_root isUpParent_ne_root

theorem isParent_mem_left {M : CNM n} {p q : Fin n × Fin n} (h : M.isParent p q) :
    p ∈ M.vertices := by
  rw [isParent_def] at h
  rcases h with hL | hU
  · rw [isLeftParent_def] at hL; exact hL.1
  · rw [isUpParent_def] at hU; exact hU.1

theorem isParent_mem_right {M : CNM n} {p q : Fin n × Fin n} (h : M.isParent p q) :
    q ∈ M.vertices := by
  rw [isParent_def] at h
  rcases h with hL | hU
  · rw [isLeftParent_def] at hL; exact hL.2.1
  · rw [isUpParent_def] at hU; exact hU.2.1

theorem isParent_mem_internals {M : CNM n} {p q : Fin n × Fin n} (h : M.isParent p q) :
    p ∈ M.internals := by
  rw [isParent_def] at h
  rcases h with hL | hU
  · rw [isLeftParent_def] at hL
    exact (mem_internals_iff_exists_right hL.1).mpr ⟨q, hL.2.1, hL.2.2.1, hL.2.2.2.1⟩
  · rw [isUpParent_def] at hU
    exact (mem_internals_iff_exists_down hU.1).mpr ⟨q, hU.2.1, hU.2.2.1, hU.2.2.2.1⟩

theorem isParent_le {M : CNM n} {p q : Fin n × Fin n} (h : M.isParent p q) :
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p.1.val + p.2.val < q.1.val + q.2.val := by
  rw [isParent_def] at h
  rcases h with hL | hU
  · rw [isLeftParent_def] at hL
    have h2 : p.2.val < q.2.val := hL.2.2.2.1
    exact ⟨le_of_eq hL.2.2.1.symm, le_of_lt hL.2.2.2.1, by omega⟩
  · rw [isUpParent_def] at hU
    have h1 : p.1.val < q.1.val := hU.2.2.2.1
    exact ⟨le_of_lt hU.2.2.2.1, le_of_eq hU.2.2.1.symm, by omega⟩

/-- Transposition reverses left-parent and upward-parent relations on a CNM. -/
theorem isParent_transpose {M : CNM n} {p q : Fin n × Fin n} :
    M.transpose.isParent p.swap q.swap ↔ M.isParent p q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  rw [isParent_def, isParent_def, or_comm]
  refine or_congr ?_ ?_
  · rw [isUpParent_def, isLeftParent_def]
    simp only [Prod.swap_prod_mk, mem_transpose_iff]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun ⟨x, y⟩ hr h3' h4' ↦
        h5 (y, x) ((mem_transpose_iff M y x).mpr hr) h3' h4'⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun ⟨y, x⟩ hr h3' h4' ↦
        h5 (x, y) ((mem_transpose_iff M y x).mp hr) h3' h4'⟩⟩
  · rw [isLeftParent_def, isUpParent_def]
    simp only [Prod.swap_prod_mk, mem_transpose_iff]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun ⟨x, y⟩ hr h3' h4' ↦
        h5 (y, x) ((mem_transpose_iff M y x).mpr hr) h3' h4'⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun ⟨y, x⟩ hr h3' h4' ↦
        h5 (x, y) ((mem_transpose_iff M y x).mp hr) h3' h4'⟩⟩

/-- Every non-root vertex of a CNM has a unique parent. -/
theorem existsUnique_parent {M : CNM n} {q : Fin n × Fin n}
    (hq : q ∈ M.vertices) (hne : q ≠ M.root) :
    ∃! p : Fin n × Fin n, M.isParent p q := by
  rcases M.nonAmbiguous q hq hne with ⟨hL, hnoU⟩ | ⟨hU, hnoL⟩
  · rcases hL with ⟨r₀, hr₀, hr₀1, hr₀2⟩
    let S := M.vertices.filter (fun r ↦ r.1 = q.1 ∧ r.2 < q.2)
    have hS : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, hr₀1, hr₀2⟩⟩
    obtain ⟨p, hpS, hmax⟩ := S.exists_max_image Prod.snd hS
    rcases Finset.mem_filter.mp hpS with ⟨hp, hp1, hp2⟩
    have hpar : M.isLeftParent p q := by
      rw [isLeftParent_iff_max_left]
      exact ⟨hp, hq, hp1.symm, hp2, fun r hr hr1 hr2 ↦
        hmax r (Finset.mem_filter.mpr ⟨hr, hr1, hr2⟩)⟩
    refine ⟨p, (isParent_def M p q).mpr (Or.inl hpar), fun p' hp' ↦ ?_⟩
    dsimp only at hp'
    rw [isParent_def] at hp'
    rcases hp' with hL' | hU'
    · rw [isLeftParent_iff_max_left] at hL'
      apply Prod.ext
      · exact hL'.2.2.1.symm.trans hp1.symm
      · exact le_antisymm
          (hmax p' (Finset.mem_filter.mpr ⟨hL'.1, hL'.2.2.1.symm, hL'.2.2.2.1⟩))
          (hL'.2.2.2.2 p hp hp1 hp2)
    · rw [isUpParent_def] at hU'
      exact False.elim (hnoU ⟨p', hU'.1, hU'.2.2.1.symm, hU'.2.2.2.1⟩)
  · rcases hU with ⟨r₀, hr₀, hr₀2, hr₀1⟩
    let S := M.vertices.filter (fun r ↦ r.2 = q.2 ∧ r.1 < q.1)
    have hS : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, hr₀2, hr₀1⟩⟩
    obtain ⟨p, hpS, hmax⟩ := S.exists_max_image Prod.fst hS
    rcases Finset.mem_filter.mp hpS with ⟨hp, hp2, hp1⟩
    have hpar : M.isUpParent p q := by
      rw [isUpParent_iff_max_up]
      exact ⟨hp, hq, hp2.symm, hp1, fun r hr hr2 hr1 ↦
        hmax r (Finset.mem_filter.mpr ⟨hr, hr2, hr1⟩)⟩
    refine ⟨p, (isParent_def M p q).mpr (Or.inr hpar), fun p' hp' ↦ ?_⟩
    dsimp only at hp'
    rw [isParent_def] at hp'
    rcases hp' with hL' | hU'
    · rw [isLeftParent_def] at hL'
      exact False.elim (hnoL ⟨p', hL'.1, hL'.2.2.1.symm, hL'.2.2.2.1⟩)
    · rw [isUpParent_iff_max_up] at hU'
      apply Prod.ext
      · exact le_antisymm
          (hmax p' (Finset.mem_filter.mpr ⟨hU'.1, hU'.2.2.1.symm, hU'.2.2.2.1⟩))
          (hU'.2.2.2.2 p hp hp2 hp1)
      · exact hU'.2.2.1.symm.trans hp2.symm

/-- The right child of an internal vertex `p` in `M`: the nearest occupied entry strictly to the
right of `p` in row `p.1`. -/
def rightChild (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) : Fin n × Fin n :=
  (p.1, ((M.vertices.filter (fun q ↦ q.1 = p.1 ∧ p.2 < q.2)).image Prod.snd).min' <| by
    obtain ⟨q, hq, hq1, hq2⟩ := (mem_internals_iff_exists_right (mem_internals.mp hp).1).mp hp
    exact ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq1, hq2⟩, rfl⟩⟩)

/-- The down child of an internal vertex `p` in `M`: the nearest occupied entry strictly below
`p` in column `p.2`. -/
def downChild (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) : Fin n × Fin n :=
  (((M.vertices.filter (fun q ↦ q.2 = p.2 ∧ p.1 < q.1)).image Prod.fst).min' <| by
    obtain ⟨q, hq, hq2, hq1⟩ := (mem_internals_iff_exists_down (mem_internals.mp hp).1).mp hp
    exact ⟨q.1, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq2, hq1⟩, rfl⟩⟩, p.2)

@[simp]
theorem rightChild_fst (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) :
    (M.rightChild p hp).1 = p.1 := by
  let _ := M.vertices; rw [rightChild]

@[simp]
theorem downChild_snd (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) :
    (M.downChild p hp).2 = p.2 := by
  let _ := M.vertices; rw [downChild]

theorem isLeftParent_rightChild (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) :
    M.isLeftParent p (M.rightChild p hp) := by
  let S := (M.vertices.filter (fun q ↦ q.1 = p.1 ∧ p.2 < q.2)).image Prod.snd
  have hS : S.Nonempty := by
    obtain ⟨q, hq, hq1, hq2⟩ := (mem_internals_iff_exists_right (mem_internals.mp hp).1).mp hp
    exact ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq1, hq2⟩, rfl⟩⟩
  have hmem' : (M.rightChild p hp).2 ∈ S := by
    rw [rightChild]
    exact Finset.min'_mem S hS
  rcases Finset.mem_image.mp hmem' with ⟨q, hqF, hq2⟩
  rcases Finset.mem_filter.mp hqF with ⟨hq, hq1, hpq⟩
  have hqeq : q = M.rightChild p hp := Prod.ext (hq1.trans (rightChild_fst M p hp).symm) hq2
  rw [isLeftParent_def]
  refine ⟨(mem_internals.mp hp).1, hqeq ▸ hq, rightChild_fst M p hp, hq2 ▸ hpq, ?_⟩
  intro r hr hr1 hr2
  rw [rightChild]
  exact Finset.min'_le S r.2
    (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hr1, hr2⟩, rfl⟩)

theorem isUpParent_downChild (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) :
    M.isUpParent p (M.downChild p hp) := by
  let S := (M.vertices.filter (fun q ↦ q.2 = p.2 ∧ p.1 < q.1)).image Prod.fst
  have hS : S.Nonempty := by
    obtain ⟨q, hq, hq2, hq1⟩ := (mem_internals_iff_exists_down (mem_internals.mp hp).1).mp hp
    exact ⟨q.1, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq2, hq1⟩, rfl⟩⟩
  have hmem' : (M.downChild p hp).1 ∈ S := by
    rw [downChild]
    exact Finset.min'_mem S hS
  rcases Finset.mem_image.mp hmem' with ⟨q, hqF, hq1⟩
  rcases Finset.mem_filter.mp hqF with ⟨hq, hq2, hpq⟩
  have hqeq : q = M.downChild p hp := Prod.ext hq1 (hq2.trans (downChild_snd M p hp).symm)
  rw [isUpParent_def]
  refine ⟨(mem_internals.mp hp).1, hqeq ▸ hq, downChild_snd M p hp, hq1 ▸ hpq, ?_⟩
  intro r hr hr2 hr1
  rw [downChild]
  exact Finset.min'_le S r.1
    (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hr2, hr1⟩, rfl⟩)

theorem rightChild_mem (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) :
    M.rightChild p hp ∈ M.vertices :=
  ((isLeftParent_def M p _).mp (M.isLeftParent_rightChild p hp)).2.1

theorem downChild_mem (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) :
    M.downChild p hp ∈ M.vertices :=
  ((isUpParent_def M p _).mp (M.isUpParent_downChild p hp)).2.1

theorem lt_rightChild_snd (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) :
    p.2 < (M.rightChild p hp).2 :=
  ((isLeftParent_def M p _).mp (M.isLeftParent_rightChild p hp)).2.2.2.1

theorem lt_downChild_fst (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) :
    p.1 < (M.downChild p hp).1 :=
  ((isUpParent_def M p _).mp (M.isUpParent_downChild p hp)).2.2.2.1

theorem rightChild_eq_iff (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals)
    {q : Fin n × Fin n} : M.rightChild p hp = q ↔ M.isLeftParent p q := by
  refine ⟨fun h ↦ h ▸ M.isLeftParent_rightChild p hp, fun hq ↦ ?_⟩
  have hR := (isLeftParent_def M p _).mp (M.isLeftParent_rightChild p hp)
  have hq' := (isLeftParent_def M p q).mp hq
  apply Prod.ext
  · exact hR.2.2.1.trans hq'.2.2.1.symm
  · exact le_antisymm
      (hR.2.2.2.2 q hq'.2.1 hq'.2.2.1 hq'.2.2.2.1)
      (hq'.2.2.2.2 _ hR.2.1 hR.2.2.1 hR.2.2.2.1)

theorem downChild_eq_iff (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals)
    {q : Fin n × Fin n} : M.downChild p hp = q ↔ M.isUpParent p q := by
  refine ⟨fun h ↦ h ▸ M.isUpParent_downChild p hp, fun hq ↦ ?_⟩
  have hD := (isUpParent_def M p _).mp (M.isUpParent_downChild p hp)
  have hq' := (isUpParent_def M p q).mp hq
  apply Prod.ext
  · exact le_antisymm
      (hD.2.2.2.2 q hq'.2.1 hq'.2.2.1 hq'.2.2.2.1)
      (hq'.2.2.2.2 _ hD.2.1 hD.2.2.1 hD.2.2.2.1)
  · exact hD.2.2.1.trans hq'.2.2.1.symm

theorem rightChild_ne_downChild (M : CNM n) (p : Fin n × Fin n) (hp : p ∈ M.internals) :
    M.rightChild p hp ≠ M.downChild p hp := by
  intro heq
  have hlt : p.1 < (M.downChild p hp).1 := M.lt_downChild_fst p hp
  rw [← heq, rightChild_fst] at hlt
  exact lt_irrefl _ hlt

/-- Every `n × n` CNM has exactly `n` leaves. -/
theorem card_leaves (M : CNM n) : M.leaves.card = n := by
  have hEq : M.leaves = Finset.univ.image (fun i : Fin n ↦ (i, M.perm i)) := by
    ext ⟨i, j⟩
    simp only [mem_leaves, isLeaf_iff_perm_eq, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨i', hi, hj⟩ ↦ hi ▸ hj⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ,
    Fintype.card_fin]

private theorem card_erase_root_eq_two_mul_internals (M : CNM n) :
    (M.vertices.erase M.root).card = 2 * M.internals.card := by
  have hbij : (M.internals ×ˢ (Finset.univ : Finset Bool)).card =
      (M.vertices.erase M.root).card := by
    refine Finset.card_bij
      (fun x hx ↦ if x.2 then M.downChild x.1 (Finset.mem_product.mp hx).1
        else M.rightChild x.1 (Finset.mem_product.mp hx).1)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · rcases x with ⟨p, b⟩
      have hp : p ∈ M.internals := (Finset.mem_product.mp hx).1
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_erase]
        exact ⟨isLeftParent_ne_root (M.isLeftParent_rightChild p hp), M.rightChild_mem p hp⟩
      · simp only [↓reduceIte, Finset.mem_erase]
        exact ⟨isUpParent_ne_root (M.isUpParent_downChild p hp), M.downChild_mem p hp⟩
    · rcases x₁ with ⟨p₁, b₁⟩
      rcases x₂ with ⟨p₂, b₂⟩
      have hp₁ : p₁ ∈ M.internals := (Finset.mem_product.mp hx₁).1
      have hp₂ : p₂ ∈ M.internals := (Finset.mem_product.mp hx₂).1
      set q := if b₁ then M.downChild p₁ hp₁ else M.rightChild p₁ hp₁
      have hpar₁ : M.isParent p₁ q := by
        rw [isParent_def]
        cases b₁
        · exact Or.inl (M.isLeftParent_rightChild p₁ hp₁)
        · exact Or.inr (M.isUpParent_downChild p₁ hp₁)
      have hpar₂ : M.isParent p₂ q := by
        have hq' : q = if b₂ then M.downChild p₂ hp₂ else M.rightChild p₂ hp₂ := heq
        rw [isParent_def]
        cases b₂
        · exact Or.inl (hq' ▸ M.isLeftParent_rightChild p₂ hp₂)
        · exact Or.inr (hq' ▸ M.isUpParent_downChild p₂ hp₂)
      have hqmem : q ∈ M.vertices := isParent_mem_right hpar₁
      have hqne : q ≠ M.root := isParent_ne_root hpar₁
      have hp_eq : p₁ = p₂ := (existsUnique_parent hqmem hqne).unique hpar₁ hpar₂
      subst hp_eq
      refine Prod.ext rfl ?_
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (M.rightChild_ne_downChild p₁ hp₁ heq)
      · exact False.elim (M.rightChild_ne_downChild p₁ hp₁ heq.symm)
      · rfl
    · rcases Finset.mem_erase.mp hq with ⟨hqne, hqmem⟩
      obtain ⟨p, hpar, -⟩ := existsUnique_parent hqmem hqne
      have hp : p ∈ M.internals := isParent_mem_internals hpar
      rw [isParent_def] at hpar
      rcases hpar with hL | hU
      · refine ⟨(p, false), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (M.rightChild_eq_iff p hp).mpr hL
      · refine ⟨(p, true), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, ?_⟩
        simp only [↓reduceIte]
        exact (M.downChild_eq_iff p hp).mpr hU
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- Every `n × n` CNM has exactly `n - 1` internal vertices. -/
theorem card_internals (M : CNM n) : M.internals.card = n - 1 := by
  have h1 := M.card_erase_root_eq_two_mul_internals
  have h2 : (M.vertices.erase M.root).card + 1 = M.vertices.card :=
    Finset.card_erase_add_one M.root_mem_vertices
  have h3 := M.card_leaves_add_card_internals
  have h4 := M.card_leaves
  have hpos := M.pos
  omega

/-- Every `n × n` CNM has exactly `2 * n - 1` vertices. -/
theorem card_vertices (M : CNM n) : M.vertices.card = 2 * n - 1 := by
  have h1 := M.card_leaves_add_card_internals
  have h2 := M.card_leaves
  have h3 := M.card_internals
  have hpos := M.pos
  omega

/-! ### Upper-diagonal CNMs -/

/-- A CNM `M` is upper-diagonal if and only if its leaves are precisely the entries on the
anti-diagonal `i + j + 1 = n`. -/
theorem isUpperDiagonal_iff_leaves (M : CNM n) :
    M.IsUpperDiagonal ↔ ∀ i j : Fin n, M.isLeaf (i, j) ↔ i.val + j.val + 1 = n := by
  rw [isUpperDiagonal_def]
  constructor
  · intro h i j
    rw [isLeaf_iff_perm_eq, h i, Fin.ext_iff, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro h i
    have hli : i.val + (M.perm i).val + 1 = n := (h i (M.perm i)).mp (M.isLeaf_perm i)
    apply Fin.ext
    rw [Fin.val_rev]
    have hi := i.isLt
    omega

/-- Every occupied entry of an upper-diagonal CNM lies on or above the anti-diagonal. -/
theorem mem_of_isUpperDiagonal_lt {M : CNM n} (h : M.IsUpperDiagonal) :
    ∀ p ∈ M.vertices, p.1.val + p.2.val + 1 ≤ n := by
  intro ⟨i, j⟩ hp
  have hle : j ≤ M.perm i := M.le_perm_of_mem hp
  rw [isUpperDiagonal_def] at h
  rw [h i, Fin.le_iff_val_le_val, Fin.val_rev] at hle
  have hi := i.isLt
  dsimp only
  omega

/-- An occupied entry of an upper-diagonal CNM is internal if and only if it lies strictly above
the anti-diagonal. -/
theorem isInternal_iff_lt_of_isUpperDiagonal {M : CNM n} (h : M.IsUpperDiagonal) :
    ∀ p ∈ M.vertices, p ∈ M.internals ↔ p.1.val + p.2.val + 1 < n := by
  intro ⟨i, j⟩ hp
  have hle : i.val + j.val + 1 ≤ n := M.mem_of_isUpperDiagonal_lt h (i, j) hp
  rw [mem_internals, (M.isUpperDiagonal_iff_leaves.mp h) i j]
  simp only [hp, true_and]
  omega

end Basic

end CNM

/-! ### Second diagonal properties -/

theorem secondDiagPos_sum (n : ℕ) (k : Fin (n - 1)) :
    (secondDiagPos n k).1.val + (secondDiagPos n k).2.val + 2 = n := by
  have hk := k.isLt
  simp only [secondDiagPos_fst_val, secondDiagPos_snd_val]
  omega

theorem secondDiagPos_injective (n : ℕ) : Function.Injective (secondDiagPos n) := by
  intro k₁ k₂ h
  have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h
  exact Fin.ext h2

namespace CNM

theorem secondDiagPos_mem_internals {n : ℕ} {M : CNM n} (h : M.IsUpperDiagonal)
    {k : Fin (n - 1)} (hk : secondDiagPos n k ∈ M.vertices) :
    secondDiagPos n k ∈ M.internals := by
  rw [M.isInternal_iff_lt_of_isUpperDiagonal h _ hk]
  have hsum := secondDiagPos_sum n k
  omega

/-! ### Concrete examples (non-vacuity checks) -/

/-- The unique `1 × 1` complete non-ambiguous matrix. -/
def one : CNM 1 :=
  ofFinset (by omega) {(0, 0)} (by decide)

@[simp]
theorem one_vertices : one.vertices = {(0, 0)} := by
  rw [one, ofFinset_vertices]

@[simp]
theorem one_perm : one.perm = 1 :=
  Subsingleton.elim _ _

theorem one_isUpperDiagonal : one.IsUpperDiagonal := by
  rw [isUpperDiagonal_def, one_perm]
  intro i
  fin_cases i
  rfl

/-- The unique `2 × 2` complete non-ambiguous matrix. -/
def two : CNM 2 :=
  ofFinset (by omega) {(0, 0), (0, 1), (1, 0)} (by decide)

@[simp]
theorem two_vertices : two.vertices = {(0, 0), (0, 1), (1, 0)} := by
  rw [two, ofFinset_vertices]

@[simp]
theorem two_perm : two.perm = Equiv.swap 0 1 := by
  refine Equiv.Perm.ext fun i ↦ ?_
  rw [← isLeaf_iff_perm_eq, isLeaf_def, two_vertices]
  fin_cases i <;> decide

theorem two_isUpperDiagonal : two.IsUpperDiagonal := by
  rw [isUpperDiagonal_def, two_perm]
  intro i
  fin_cases i <;> rfl

theorem two_secondDiagEntry : two.secondDiagEntry ⟨0, by omega⟩ = true := by
  rw [secondDiagEntry_eq_true, two_vertices]
  decide

/-- An upper-diagonal `3 × 3` complete non-ambiguous matrix with occupied second-diagonal entry
at `k = 0`, i.e., `(1, 0)`. -/
def three : CNM 3 :=
  ofFinset (by omega) {(0, 0), (1, 0), (2, 0), (1, 1), (0, 2)} (by decide)

@[simp]
theorem three_vertices : three.vertices = {(0, 0), (1, 0), (2, 0), (1, 1), (0, 2)} := by
  rw [three, ofFinset_vertices]

@[simp]
theorem three_perm : three.perm = Equiv.swap 0 2 := by
  refine Equiv.Perm.ext fun i ↦ ?_
  rw [← isLeaf_iff_perm_eq, isLeaf_def, three_vertices]
  fin_cases i <;> decide

theorem three_isUpperDiagonal : three.IsUpperDiagonal := by
  rw [isUpperDiagonal_def, three_perm]
  intro i
  fin_cases i <;> rfl

theorem three_secondDiagEntry_zero : three.secondDiagEntry ⟨0, by omega⟩ = true := by
  rw [secondDiagEntry_eq_true, three_vertices]
  decide

theorem three_secondDiagEntry_one : three.secondDiagEntry ⟨1, by omega⟩ = false := by
  rw [secondDiagEntry_eq_false, three_vertices]
  decide

/-- A non-upper-diagonal `3 × 3` complete non-ambiguous matrix whose associated permutation is
the 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
def threeCycle : CNM 3 :=
  ofFinset (by omega) {(0, 0), (0, 1), (1, 0), (1, 2), (2, 0)} (by decide)

@[simp]
theorem threeCycle_vertices :
    threeCycle.vertices = {(0, 0), (0, 1), (1, 0), (1, 2), (2, 0)} := by
  rw [threeCycle, ofFinset_vertices]

@[simp]
theorem threeCycle_perm : threeCycle.perm = Equiv.swap 0 1 * Equiv.swap 1 2 := by
  refine Equiv.Perm.ext fun i ↦ ?_
  rw [← isLeaf_iff_perm_eq, isLeaf_def, threeCycle_vertices]
  fin_cases i <;> decide

theorem threeCycle_not_isUpperDiagonal : ¬ threeCycle.IsUpperDiagonal := by
  rw [isUpperDiagonal_def]
  intro h
  have h0 := h 0
  rw [threeCycle_perm] at h0
  revert h0
  decide

/-- A `4 × 4` upper-diagonal complete non-ambiguous matrix whose associated permutation `rev` is
even, giving `(fourUpperDiag.toMatrix ℤ).det = 1`. -/
def fourUpperDiag : CNM 4 :=
  ofFinset (by omega) {(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (2, 1), (3, 0)} (by decide)

@[simp]
theorem fourUpperDiag_vertices :
    fourUpperDiag.vertices =
      {(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (2, 1), (3, 0)} := by
  rw [fourUpperDiag, ofFinset_vertices]

@[simp]
theorem fourUpperDiag_perm : fourUpperDiag.perm = Fin.revPerm := by
  refine Equiv.Perm.ext fun i ↦ ?_
  rw [← isLeaf_iff_perm_eq, isLeaf_def, fourUpperDiag_vertices]
  fin_cases i <;> decide

theorem fourUpperDiag_isUpperDiagonal : fourUpperDiag.IsUpperDiagonal := by
  rw [isUpperDiagonal_def, fourUpperDiag_perm]
  intro i
  rfl

end CNM

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
