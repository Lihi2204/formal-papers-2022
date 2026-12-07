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
# Parent-Chain and Column-0 Decomposition of CNMs

This module develops the shared parent-chain reachability, column-`0` subtree decomposition, and
flattened column-`0` sub-block CNM infrastructure used both by the DGG bijection and by the
row/column swap reduction to upper-diagonal form inside `Papers.arxiv_2210_11117`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.reflTransGen_isParent_le`,
  `reflTransGen_isParent_root`, `reflTransGen_isParent_row`, `reflTransGen_isParent_col`,
  `reflTransGen_isParent_linear`: parent-chain ordering, root reachability, and linearity.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.exists_col0_rightChild_ancestor`,
  `col0_rightChild_ancestor_unique`, `same_row_col0_anc_eq`, `same_col_col0_anc_eq`:
  decomposition of positive-column vertices by their column-`0` right-child ancestor.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.col0Ints`, `col0SubVerts`, `col0Rows`,
  `col0Cols`: the column-`0` internal row indices and their disjoint row/column blocks.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.flattenCol0Block`, `mem_flattenCol0Block_iff`,
  `flattenCol0Block_perm_eq`, `flattenCol0Block_perm_symm_eq`, `isParent_flattenCol0Block_iff`:
  flattened `CNM` blocks for each column-`0` internal vertex.

## Source correspondence

Supports the inductive column-`0` submatrix decompositions in Section 4.1
and Section 4.2 of Chen and Ohlig, `arXiv:2210.11117v6`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

namespace CNM

/-! ### Parent chains -/

theorem reflTransGen_isParent_le {n : ℕ} {M : CNM n} {p q : Fin n × Fin n}
    (h : Relation.ReflTransGen M.isParent p q) : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @tail _ _ _ hbc ih =>
    have := isParent_le hbc
    exact ⟨ih.1.trans this.1, ih.2.trans this.2.1⟩

private theorem reflTransGen_ne_parent {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) (hne : x ≠ y) :
    ∃ u : α, Relation.ReflTransGen R x u ∧ R u y := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail b _ hab hbc _ => exact ⟨b, hab, hbc⟩

/-- Every occupied vertex of a CNM is reachable from the root along parent edges. -/
theorem reflTransGen_isParent_root {n : ℕ} {M : CNM n} {p : Fin n × Fin n}
    (hp : p ∈ M.vertices) : Relation.ReflTransGen M.isParent M.root p := by
  suffices h : ∀ k : ℕ, ∀ q : Fin n × Fin n, q.1.val + q.2.val = k → q ∈ M.vertices →
      Relation.ReflTransGen M.isParent M.root q from h (p.1.val + p.2.val) p rfl hp
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q hsum hq
    by_cases hroot : q = M.root
    · subst hroot; exact .refl
    · obtain ⟨r, hr, -⟩ := M.existsUnique_parent hq hroot
      have hlt : r.1.val + r.2.val < k := hsum ▸ (isParent_le hr).2.2
      exact (ih (r.1.val + r.2.val) hlt r rfl (isParent_mem_left hr)).tail hr

theorem reflTransGen_isParent_row {n : ℕ} {M : CNM n} {i j₁ j₂ : Fin n}
    (h₁ : (i, j₁) ∈ M.vertices) (h₂ : (i, j₂) ∈ M.vertices) (hlt : j₁ < j₂) :
    Relation.ReflTransGen M.isParent (i, j₁) (i, j₂) := by
  suffices h : ∀ k : ℕ, ∀ j : Fin n, j.val = k → (i, j) ∈ M.vertices →
      j₁ < j → Relation.ReflTransGen M.isParent (i, j₁) (i, j) from h j₂.val j₂ rfl h₂ hlt
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hj hk hj₁
    have hne : (i, j) ≠ M.root := fun heq ↦ by
      have h0 : j.val = 0 := by rw [← M.root_snd_val, ← heq]
      rw [Fin.lt_def] at hj₁
      omega
    obtain ⟨p, hpar, -⟩ := M.existsUnique_parent hk hne
    rw [isParent_def] at hpar
    rcases hpar with hL | hU
    · have hL' := (M.isLeftParent_iff_max_left p (i, j)).mp hL
      have hp1 : p.1 = i := hL'.2.2.1.symm
      rcases lt_or_eq_of_le (hL'.2.2.2.2 (i, j₁) h₁ rfl hj₁) with hj₁p | heq
      · have hk' : p.2.val < k := by rw [← hj, ← Fin.lt_def]; exact hL'.2.2.2.1
        have hp_eq : p = (i, p.2) := Prod.ext hp1 rfl
        exact Relation.ReflTransGen.tail
          (ih p.2.val hk' p.2 rfl (hp_eq ▸ hL'.1) hj₁p)
          ((isParent_def M _ _).mpr (Or.inl (hp_eq ▸ hL)))
      · rw [(Prod.ext hp1 heq.symm : p = (i, j₁))] at hL
        exact .single ((isParent_def M _ _).mpr (Or.inl hL))
    · exfalso
      rw [isUpParent_def] at hU
      rcases M.nonAmbiguous (i, j) hk hne with ⟨_, hno⟩ | ⟨_, hno⟩
      · exact hno ⟨p, hU.1, hU.2.2.1.symm, hU.2.2.2.1⟩
      · exact hno ⟨(i, j₁), h₁, rfl, hj₁⟩

theorem reflTransGen_isParent_col {n : ℕ} {M : CNM n} {i₁ i₂ j : Fin n}
    (h₁ : (i₁, j) ∈ M.vertices) (h₂ : (i₂, j) ∈ M.vertices) (hlt : i₁ < i₂) :
    Relation.ReflTransGen M.isParent (i₁, j) (i₂, j) := by
  have hmap : ∀ {x y : Fin n × Fin n}, Relation.ReflTransGen M.transpose.isParent x y →
      Relation.ReflTransGen M.isParent x.swap y.swap := fun h ↦ by
    induction h with
    | refl => exact .refl
    | @tail _ _ _ hbc ih =>
      exact ih.tail (isParent_transpose.mp (by simpa only [Prod.swap_swap] using hbc))
  exact hmap (reflTransGen_isParent_row
    ((mem_transpose_iff M j i₁).mpr h₁) ((mem_transpose_iff M j i₂).mpr h₂) hlt)

theorem reflTransGen_isParent_linear {n : ℕ} {M : CNM n} {x₁ x₂ q : Fin n × Fin n}
    (hq : q ∈ M.vertices) (h₁ : Relation.ReflTransGen M.isParent x₁ q)
    (h₂ : Relation.ReflTransGen M.isParent x₂ q) :
    Relation.ReflTransGen M.isParent x₁ x₂ ∨ Relation.ReflTransGen M.isParent x₂ x₁ := by
  suffices h : ∀ k : ℕ, ∀ q : Fin n × Fin n, q.1.val + q.2.val = k → q ∈ M.vertices →
      Relation.ReflTransGen M.isParent x₁ q → Relation.ReflTransGen M.isParent x₂ q →
      Relation.ReflTransGen M.isParent x₁ x₂ ∨ Relation.ReflTransGen M.isParent x₂ x₁ from
    h (q.1.val + q.2.val) q rfl hq h₁ h₂
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q hsum hqM hq₁ hq₂
    by_cases hx₁ : x₁ = q
    · exact Or.inr (hx₁ ▸ hq₂)
    · by_cases hx₂ : x₂ = q
      · exact Or.inl (hx₂ ▸ hq₁)
      · obtain ⟨u₁, hu₁, hp₁⟩ := reflTransGen_ne_parent hq₁ hx₁
        obtain ⟨u₂, hu₂, hp₂⟩ := reflTransGen_ne_parent hq₂ hx₂
        obtain rfl := (M.existsUnique_parent hqM (isParent_ne_root hp₁)).unique hp₁ hp₂
        exact ih (u₁.1.val + u₁.2.val) (hsum ▸ (isParent_le hp₁).2.2) u₁ rfl
          (isParent_mem_left hp₁) hu₁ hu₂

/-! ### Column-`0` ancestor decomposition -/

theorem exists_col0_rightChild_ancestor {n : ℕ} {M : CNM n} {q : Fin n × Fin n}
    (hq : q ∈ M.vertices) (hq2 : 0 < q.2.val) :
    ∃ (r : Fin n) (hr : (r, ⟨0, M.pos⟩) ∈ M.internals),
      Relation.ReflTransGen M.isParent (M.rightChild (r, ⟨0, M.pos⟩) hr) q := by
  suffices h : ∀ k : ℕ, ∀ q : Fin n × Fin n, q.1.val + q.2.val = k →
      q ∈ M.vertices → 0 < q.2.val →
      ∃ (r : Fin n) (hr : (r, ⟨0, M.pos⟩) ∈ M.internals),
        Relation.ReflTransGen M.isParent (M.rightChild (r, ⟨0, M.pos⟩) hr) q from
    h (q.1.val + q.2.val) q rfl hq hq2
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q hsum hqM hq2pos
    have hne : q ≠ M.root := fun heq ↦ by
      have h0 : q.2.val = 0 := by rw [heq, M.root_snd_val]
      omega
    obtain ⟨p, hpar, -⟩ := M.existsUnique_parent hqM hne
    have hlt : p.1.val + p.2.val < k := hsum ▸ (isParent_le hpar).2.2
    rw [isParent_def] at hpar
    rcases hpar with hL | hU
    · have hL' := (isLeftParent_def M p q).mp hL
      by_cases hp0 : p.2.val = 0
      · have hpeq : p = (q.1, ⟨0, M.pos⟩) := Prod.ext hL'.2.2.1.symm (Fin.ext hp0)
        rw [hpeq] at hL
        have hrint := isParent_mem_internals ((isParent_def M _ _).mpr (Or.inl hL))
        have hrc := (M.rightChild_eq_iff (q.1, ⟨0, M.pos⟩) hrint).mpr hL
        rw [← hrc]
        exact ⟨q.1, hrint, .refl⟩
      · obtain ⟨r, hr, hpath⟩ := ih (p.1.val + p.2.val) hlt p rfl hL'.1 (Nat.pos_of_ne_zero hp0)
        exact ⟨r, hr, Relation.ReflTransGen.tail hpath ((isParent_def M _ _).mpr (Or.inl hL))⟩
    · have hU' := (isUpParent_def M p q).mp hU
      obtain ⟨r, hr, hpath⟩ := ih (p.1.val + p.2.val) hlt p rfl hU'.1 (hU'.2.2.1.symm ▸ hq2pos)
      exact ⟨r, hr, Relation.ReflTransGen.tail hpath ((isParent_def M _ _).mpr (Or.inr hU))⟩

theorem col0_rightChild_ancestor_unique {n : ℕ} {M : CNM n} {r₁ r₂ : Fin n}
    (hr₁ : (r₁, ⟨0, M.pos⟩) ∈ M.internals) (hr₂ : (r₂, ⟨0, M.pos⟩) ∈ M.internals)
    {q : Fin n × Fin n} (hq : q ∈ M.vertices)
    (h₁ : Relation.ReflTransGen M.isParent (M.rightChild (r₁, ⟨0, M.pos⟩) hr₁) q)
    (h₂ : Relation.ReflTransGen M.isParent (M.rightChild (r₂, ⟨0, M.pos⟩) hr₂) q) :
    r₁ = r₂ := by
  have hsub : ∀ {a b : Fin n} (ha : (a, ⟨0, M.pos⟩) ∈ M.internals)
      (hb : (b, ⟨0, M.pos⟩) ∈ M.internals), Relation.ReflTransGen M.isParent
        (M.rightChild (a, ⟨0, M.pos⟩) ha) (M.rightChild (b, ⟨0, M.pos⟩) hb) → a = b := by
    intro a b ha hb hpath
    by_cases heq : M.rightChild (a, ⟨0, M.pos⟩) ha = M.rightChild (b, ⟨0, M.pos⟩) hb
    · simpa only [rightChild_fst] using congrArg Prod.fst heq
    · obtain ⟨u, hu, hup⟩ := reflTransGen_ne_parent hpath heq
      have hpar : M.isParent (b, ⟨0, M.pos⟩) (M.rightChild (b, ⟨0, M.pos⟩) hb) :=
        (isParent_def M _ _).mpr (Or.inl (M.isLeftParent_rightChild (b, ⟨0, M.pos⟩) hb))
      rw [(M.existsUnique_parent (M.rightChild_mem _ hb)
        (isParent_ne_root hpar)).unique hup hpar] at hu
      exact False.elim (not_le_of_gt (M.lt_rightChild_snd _ ha) (reflTransGen_isParent_le hu).2)
  rcases reflTransGen_isParent_linear hq h₁ h₂ with h12 | h21
  · exact hsub hr₁ hr₂ h12
  · exact (hsub hr₂ hr₁ h21).symm

theorem same_row_col0_anc_eq {n : ℕ} {M : CNM n} {r₁ r₂ i y₁ y₂ : Fin n}
    (hr₁ : (r₁, ⟨0, M.pos⟩) ∈ M.internals) (hr₂ : (r₂, ⟨0, M.pos⟩) ∈ M.internals)
    (h₁M : (i, y₁) ∈ M.vertices) (h₂M : (i, y₂) ∈ M.vertices)
    (h₁ : Relation.ReflTransGen M.isParent (M.rightChild (r₁, ⟨0, M.pos⟩) hr₁) (i, y₁))
    (h₂ : Relation.ReflTransGen M.isParent (M.rightChild (r₂, ⟨0, M.pos⟩) hr₂) (i, y₂)) :
    r₁ = r₂ := by
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · exact col0_rightChild_ancestor_unique hr₁ hr₂ h₂M
      (h₁.trans (reflTransGen_isParent_row h₁M h₂M hlt)) h₂
  · exact col0_rightChild_ancestor_unique hr₁ hr₂ h₂M h₁ h₂
  · exact col0_rightChild_ancestor_unique hr₁ hr₂ h₁M h₁
      (h₂.trans (reflTransGen_isParent_row h₂M h₁M hgt))

theorem same_col_col0_anc_eq {n : ℕ} {M : CNM n} {r₁ r₂ x₁ x₂ j : Fin n}
    (hr₁ : (r₁, ⟨0, M.pos⟩) ∈ M.internals) (hr₂ : (r₂, ⟨0, M.pos⟩) ∈ M.internals)
    (h₁M : (x₁, j) ∈ M.vertices) (h₂M : (x₂, j) ∈ M.vertices)
    (h₁ : Relation.ReflTransGen M.isParent (M.rightChild (r₁, ⟨0, M.pos⟩) hr₁) (x₁, j))
    (h₂ : Relation.ReflTransGen M.isParent (M.rightChild (r₂, ⟨0, M.pos⟩) hr₂) (x₂, j)) :
    r₁ = r₂ := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact col0_rightChild_ancestor_unique hr₁ hr₂ h₂M
      (h₁.trans (reflTransGen_isParent_col h₁M h₂M hlt)) h₂
  · exact col0_rightChild_ancestor_unique hr₁ hr₂ h₂M h₁ h₂
  · exact col0_rightChild_ancestor_unique hr₁ hr₂ h₁M h₁
      (h₂.trans (reflTransGen_isParent_col h₂M h₁M hgt))

theorem col0_leaf_pos {n : ℕ} (hn : 2 ≤ n) (M : CNM n) :
    0 < (M.perm.symm ⟨0, M.pos⟩).val := by
  by_contra hle
  have hzero : M.perm.symm ⟨0, M.pos⟩ = ⟨0, M.pos⟩ := Fin.ext (by dsimp; omega)
  have hleaf0 : M.isLeaf (⟨0, M.pos⟩, ⟨0, M.pos⟩) := by
    rw [isLeaf_iff_perm_eq]
    simpa [hzero] using M.perm.apply_symm_apply ⟨0, M.pos⟩
  rw [isLeaf_def] at hleaf0
  let i₁ : Fin n := ⟨1, by omega⟩
  let S := M.vertices.filter (fun p ↦ p.1 = i₁)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := M.row_nonempty i₁
    exact ⟨(i₁, j), Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  obtain ⟨p, hpS, hmin⟩ := S.exists_min_image Prod.snd hS
  rcases Finset.mem_filter.mp hpS with ⟨hpM, hp1⟩
  have hpne : p ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) := fun heq ↦ by
    have hv := congrArg (fun q : Fin n × Fin n ↦ q.1.val) heq
    rw [hp1] at hv
    simp only [i₁] at hv
    omega
  have hnoL : ¬ ∃ r ∈ M.vertices, r.1 = p.1 ∧ r.2 < p.2 := fun ⟨r, hr, hr1, hr2⟩ ↦
    not_le_of_gt hr2 (hmin r (Finset.mem_filter.mpr ⟨hr, hr1.trans hp1⟩))
  rcases M.nonAmbiguous p hpM hpne with ⟨hL, _⟩ | ⟨⟨r, hrM, hr2, hr1⟩, _⟩
  · exact hnoL hL
  · have hr0 : r.1 = ⟨0, M.pos⟩ := by
      rw [hp1, Fin.lt_def] at hr1
      exact Fin.ext (by simp only [i₁] at hr1 ⊢; omega)
    have hr20 : r.2 = ⟨0, M.pos⟩ := Fin.ext (Nat.le_zero.mp (hleaf0.2.1 r hrM hr0))
    have hprow : p.1 ≤ ⟨0, M.pos⟩ := hleaf0.2.2 p hpM (hr2.symm.trans hr20)
    rw [hp1, Fin.le_def] at hprow
    simp only [i₁] at hprow
    omega

/-! ### Column-`0` blocks (`col0Ints`, `col0Rows`, `col0Cols`) -/

/-- Row indices of internal vertices in column `0` of a CNM `M`. -/
def col0Ints {n : ℕ} (M : CNM n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (i, ⟨0, M.pos⟩) ∈ M.internals

@[simp]
theorem mem_col0Ints {n : ℕ} {M : CNM n} {i : Fin n} :
    i ∈ col0Ints M ↔ (i, ⟨0, M.pos⟩) ∈ M.internals := by
  simp [col0Ints]

theorem zero_mem_col0Ints {n : ℕ} (hn : 2 ≤ n) (M : CNM n) :
    ⟨0, M.pos⟩ ∈ col0Ints M := by
  rw [mem_col0Ints, mem_internals, isLeaf_iff_perm_eq]
  refine ⟨M.root_mem, fun h ↦ ?_⟩
  have h0 := congrArg M.perm.symm h
  rw [M.perm.symm_apply_apply] at h0
  have hpos := col0_leaf_pos hn M
  rw [← h0] at hpos
  exact Nat.lt_irrefl 0 hpos

theorem lt_col0Leaf_of_mem_col0Ints {n : ℕ} {M : CNM n} {i : Fin n}
    (hi : i ∈ col0Ints M) : i < M.perm.symm ⟨0, M.pos⟩ := by
  have hi' := mem_col0Ints.mp hi
  have hmem := (mem_internals.mp hi').1
  have hne : i ≠ M.perm.symm ⟨0, M.pos⟩ := fun heq ↦ by
    have hL : M.isLeaf (i, ⟨0, M.pos⟩) := by
      rw [isLeaf_iff_perm_eq, heq, M.perm.apply_symm_apply]
    exact (mem_internals.mp hi').2 hL
  exact lt_of_le_of_ne (M.le_perm_symm_of_mem hmem) hne

/-- The descendant vertices of the right child of `(i, 0)` in `M`. -/
noncomputable def col0SubVerts {n : ℕ} (M : CNM n) (i : Fin n) (hi : i ∈ col0Ints M) :
    Finset (Fin n × Fin n) := by
  classical
  exact M.vertices.filter fun q ↦
    Relation.ReflTransGen M.isParent (M.rightChild (i, ⟨0, M.pos⟩) (mem_col0Ints.mp hi)) q

/-- Row indices appearing in the column-`0` block rooted at the right child of `(i, 0)`. -/
noncomputable def col0Rows {n : ℕ} (M : CNM n) (i : Fin n) : Finset (Fin n) :=
  if hi : i ∈ col0Ints M then (col0SubVerts M i hi).image Prod.fst else ∅

/-- Column indices appearing in the column-`0` block rooted at the right child of `(i, 0)`. -/
noncomputable def col0Cols {n : ℕ} (M : CNM n) (i : Fin n) : Finset (Fin n) :=
  if hi : i ∈ col0Ints M then (col0SubVerts M i hi).image Prod.snd else ∅

theorem mem_col0Rows_iff {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M)
    {r : Fin n} :
    r ∈ col0Rows M i ↔ ∃ q ∈ M.vertices, q.1 = r ∧
      Relation.ReflTransGen M.isParent (M.rightChild (i, ⟨0, M.pos⟩) (mem_col0Ints.mp hi)) q := by
  classical
  rw [col0Rows, dite_eq_left hi, col0SubVerts]
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨q, ⟨h1, h2⟩, h3⟩ ↦ ⟨q, h1, h3, h2⟩, fun ⟨q, h1, h3, h2⟩ ↦ ⟨q, ⟨h1, h2⟩, h3⟩⟩

theorem mem_col0Cols_iff {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M)
    {c : Fin n} :
    c ∈ col0Cols M i ↔ ∃ q ∈ M.vertices, q.2 = c ∧
      Relation.ReflTransGen M.isParent (M.rightChild (i, ⟨0, M.pos⟩) (mem_col0Ints.mp hi)) q := by
  classical
  rw [col0Cols, dite_eq_left hi, col0SubVerts]
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨q, ⟨h1, h2⟩, h3⟩ ↦ ⟨q, h1, h3, h2⟩, fun ⟨q, h1, h3, h2⟩ ↦ ⟨q, ⟨h1, h2⟩, h3⟩⟩

theorem mem_col0Rows_self {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M) :
    i ∈ col0Rows M i :=
  (mem_col0Rows_iff hi).mpr ⟨M.rightChild (i, ⟨0, M.pos⟩) (mem_col0Ints.mp hi),
    M.rightChild_mem _ _, M.rightChild_fst _ _, .refl⟩

theorem min_col0Rows {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M)
    {r : Fin n} (hr : r ∈ col0Rows M i) : i ≤ r := by
  obtain ⟨q, _, hq1, hqp⟩ := (mem_col0Rows_iff hi).mp hr
  have hle := (reflTransGen_isParent_le hqp).1
  rw [rightChild_fst] at hle
  exact hq1 ▸ hle

theorem col0Cols_pos {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M)
    {c : Fin n} (hc : c ∈ col0Cols M i) : 0 < c.val := by
  obtain ⟨q, _, hq2, hqp⟩ := (mem_col0Cols_iff hi).mp hc
  have hlt := lt_of_lt_of_le (M.lt_rightChild_snd _ (mem_col0Ints.mp hi))
    (reflTransGen_isParent_le hqp).2
  rw [← hq2]
  exact hlt

theorem col0_notin_col0Cols {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M) :
    ⟨0, M.pos⟩ ∉ col0Cols M i := fun h ↦
  Nat.lt_irrefl 0 (col0Cols_pos hi h)

theorem col0Cols_nonempty {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M) :
    (col0Cols M i).Nonempty :=
  ⟨(M.rightChild (i, ⟨0, M.pos⟩) (mem_col0Ints.mp hi)).2,
    (mem_col0Cols_iff hi).mpr ⟨_, M.rightChild_mem _ _, rfl, .refl⟩⟩

theorem card_col0Cols_pos {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M) :
    0 < (col0Cols M i).card :=
  Finset.card_pos.mpr (col0Cols_nonempty hi)

theorem card_col0Cols_lt {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M) :
    (col0Cols M i).card < n := by
  have hne : col0Cols M i ≠ Finset.univ := fun h ↦
    col0_notin_col0Cols hi (h ▸ Finset.mem_univ _)
  simpa [Finset.card_univ, Fintype.card_fin] using
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)

theorem perm_mem_col0Cols_iff {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M)
    {r : Fin n} : r ∈ col0Rows M i ↔ M.perm r ∈ col0Cols M i := by
  constructor
  · intro hr
    obtain ⟨q, hqM, hq1, hqp⟩ := (mem_col0Rows_iff hi).mp hr
    rw [← hq1]
    rcases lt_or_eq_of_le (M.le_perm_of_mem hqM) with hlt | heq
    · exact (mem_col0Cols_iff hi).mpr ⟨(q.1, M.perm q.1), M.perm_mem_vertices q.1, rfl,
        hqp.trans (reflTransGen_isParent_row hqM (M.perm_mem_vertices q.1) hlt)⟩
    · exact (mem_col0Cols_iff hi).mpr ⟨q, hqM, heq, hqp⟩
  · intro hc
    obtain ⟨q, hqM, hq2, hqp⟩ := (mem_col0Cols_iff hi).mp hc
    have hqsymm : M.perm.symm q.2 = r := by rw [hq2, M.perm.symm_apply_apply]
    rw [← hqsymm]
    rcases lt_or_eq_of_le (M.le_perm_symm_of_mem hqM) with hlt | heq
    · exact (mem_col0Rows_iff hi).mpr ⟨(M.perm.symm q.2, q.2), (M.isLeaf_symm_perm q.2).1, rfl,
        hqp.trans (reflTransGen_isParent_col hqM (M.isLeaf_symm_perm q.2).1 hlt)⟩
    · exact (mem_col0Rows_iff hi).mpr ⟨q, hqM, heq, hqp⟩

theorem card_col0Rows_eq {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M) :
    (col0Rows M i).card = (col0Cols M i).card :=
  Finset.card_bij (fun r _ ↦ M.perm r)
    (fun _ hr ↦ (perm_mem_col0Cols_iff hi).mp hr)
    (fun _ _ _ _ h ↦ M.perm.injective h)
    (fun c hc ↦ ⟨M.perm.symm c, (perm_mem_col0Cols_iff hi).mpr (by simpa using hc),
      M.perm.apply_symm_apply c⟩)

theorem disjoint_col0Rows_of_ne {n : ℕ} {M : CNM n} {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ col0Ints M) (hi₂ : i₂ ∈ col0Ints M) (hne : i₁ ≠ i₂) :
    Disjoint (col0Rows M i₁) (col0Rows M i₂) := by
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  obtain ⟨⟨_, _⟩, h₁M, h1, h₁p⟩ := (mem_col0Rows_iff hi₁).mp hr₁
  obtain ⟨⟨_, _⟩, h₂M, h2, h₂p⟩ := (mem_col0Rows_iff hi₂).mp hr₂
  dsimp only at h1 h2
  subst h1 h2
  exact hne (same_row_col0_anc_eq (mem_col0Ints.mp hi₁) (mem_col0Ints.mp hi₂)
    h₁M h₂M h₁p h₂p)

theorem disjoint_col0Cols_of_ne {n : ℕ} {M : CNM n} {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ col0Ints M) (hi₂ : i₂ ∈ col0Ints M) (hne : i₁ ≠ i₂) :
    Disjoint (col0Cols M i₁) (col0Cols M i₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  obtain ⟨⟨_, _⟩, h₁M, h1, h₁p⟩ := (mem_col0Cols_iff hi₁).mp hc₁
  obtain ⟨⟨_, _⟩, h₂M, h2, h₂p⟩ := (mem_col0Cols_iff hi₂).mp hc₂
  dsimp only at h1 h2
  subst h1 h2
  exact hne (same_col_col0_anc_eq (mem_col0Ints.mp hi₁) (mem_col0Ints.mp hi₂)
    h₁M h₂M h₁p h₂p)

theorem mem_col0Rows_of_mem_col0Cols {n : ℕ} {M : CNM n} {i : Fin n}
    (hi : i ∈ col0Ints M) {r c : Fin n} (hc : c ∈ col0Cols M i) (hrc : (r, c) ∈ M.vertices) :
    r ∈ col0Rows M i := by
  obtain ⟨⟨x, y⟩, hqM, hq2, hqp⟩ := (mem_col0Cols_iff hi).mp hc
  dsimp only at hq2
  subst hq2
  have hcpos : 0 < y.val := col0Cols_pos hi hc
  obtain ⟨i', hi', hpath'⟩ := exists_col0_rightChild_ancestor hrc hcpos
  have hi_eq := same_col_col0_anc_eq hi' (mem_col0Ints.mp hi) hrc hqM hpath' hqp
  subst hi_eq
  exact (mem_col0Rows_iff hi).mpr ⟨(r, y), hrc, rfl, hpath'⟩

theorem mem_col0Cols_or_col0 {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M)
    {r c : Fin n} (hr : r ∈ col0Rows M i) (hrc : (r, c) ∈ M.vertices) :
    c ∈ col0Cols M i ∨ (r = i ∧ c = ⟨0, M.pos⟩) := by
  by_cases hc0 : 0 < c.val
  · obtain ⟨i', hi', hpath'⟩ := exists_col0_rightChild_ancestor hrc hc0
    obtain ⟨⟨x, y⟩, hqM, hq1, hqp⟩ := (mem_col0Rows_iff hi).mp hr
    dsimp only at hq1
    subst hq1
    have hi_eq := same_row_col0_anc_eq hi' (mem_col0Ints.mp hi) hrc hqM hpath' hqp
    subst hi_eq
    exact Or.inl ((mem_col0Cols_iff hi).mpr ⟨(x, c), hrc, rfl, hpath'⟩)
  · have hc_eq : c = ⟨0, M.pos⟩ := Fin.ext (by dsimp; omega)
    obtain ⟨⟨x, y⟩, hqM, hq1, hqp⟩ := (mem_col0Rows_iff hi).mp hr
    dsimp only at hq1
    subst hq1
    have hint : (x, ⟨0, M.pos⟩) ∈ M.internals :=
      (M.mem_internals_iff_exists_right (hc_eq ▸ hrc)).mpr
        ⟨(x, y), hqM, rfl, by
          have hlt := lt_of_lt_of_le (M.lt_rightChild_snd _ (mem_col0Ints.mp hi))
            (reflTransGen_isParent_le hqp).2
          simpa [Fin.lt_def] using hlt⟩
    have hrc_le := ((isLeftParent_def M _ _).mp (M.isLeftParent_rightChild (x, ⟨0, M.pos⟩)
      hint)).2.2.2.2 (x, y) hqM rfl
      (by
        have hlt := lt_of_lt_of_le (M.lt_rightChild_snd _ (mem_col0Ints.mp hi))
          (reflTransGen_isParent_le hqp).2
        simpa [Fin.lt_def] using hlt)
    have hrc_path : Relation.ReflTransGen M.isParent
        (M.rightChild (x, ⟨0, M.pos⟩) hint) (x, y) := by
      rcases lt_or_eq_of_le hrc_le with hlt | heq
      · have hrc_eq : M.rightChild (x, ⟨0, M.pos⟩) hint =
            (x, (M.rightChild (x, ⟨0, M.pos⟩) hint).2) :=
          Prod.ext (M.rightChild_fst _ hint) rfl
        rw [hrc_eq]
        exact reflTransGen_isParent_row (hrc_eq ▸ M.rightChild_mem _ hint) hqM hlt
      · exact (Prod.ext (M.rightChild_fst _ hint) heq :
          M.rightChild (x, ⟨0, M.pos⟩) hint = (x, y)) ▸ .refl
    exact Or.inr ⟨col0_rightChild_ancestor_unique hint (mem_col0Ints.mp hi) hqM hrc_path hqp,
      hc_eq⟩

theorem exists_col0Int_of_pos_col {n : ℕ} {M : CNM n} {c : Fin n} (hc : 0 < c.val) :
    ∃ i ∈ col0Ints M, c ∈ col0Cols M i := by
  obtain ⟨r, hrM⟩ := M.col_nonempty c
  obtain ⟨i, hi, hpath⟩ := exists_col0_rightChild_ancestor hrM hc
  exact ⟨i, mem_col0Ints.mpr hi, (mem_col0Cols_iff (mem_col0Ints.mpr hi)).mpr
    ⟨(r, c), hrM, rfl, hpath⟩⟩

theorem col0Leaf_notin_col0Rows {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M) :
    M.perm.symm ⟨0, M.pos⟩ ∉ col0Rows M i := by
  intro hr
  have hpc := (perm_mem_col0Cols_iff hi).mp hr
  rw [M.perm.apply_symm_apply] at hpc
  exact col0_notin_col0Cols hi hpc

theorem exists_col0Int_of_ne_leaf {n : ℕ} {M : CNM n} {r : Fin n}
    (hr : r ≠ M.perm.symm ⟨0, M.pos⟩) : ∃ i ∈ col0Ints M, r ∈ col0Rows M i := by
  have hcpos : 0 < (M.perm r).val := by
    by_contra h0
    have heq : M.perm r = ⟨0, M.pos⟩ := Fin.ext (by dsimp; omega)
    exact hr (by simpa using congrArg M.perm.symm heq)
  obtain ⟨i, hi, hc⟩ := exists_col0Int_of_pos_col hcpos
  exact ⟨i, hi, (perm_mem_col0Cols_iff hi).mpr hc⟩

theorem col0_mem_col0Ints_or_leaf {n : ℕ} {M : CNM n} {r : Fin n}
    (hr : (r, ⟨0, M.pos⟩) ∈ M.vertices) :
    r ∈ col0Ints M ∨ r = M.perm.symm ⟨0, M.pos⟩ := by
  by_cases hL : M.isLeaf (r, ⟨0, M.pos⟩)
  · rw [isLeaf_iff_perm_eq] at hL
    exact Or.inr ((congrArg M.perm.symm hL).symm.trans (M.perm.symm_apply_apply r)).symm
  · exact Or.inl (mem_col0Ints.mpr (mem_internals.mpr ⟨hr, hL⟩))

/-! ### Flattening column-`0` blocks of a CNM -/

theorem iso_zero_eq_of_min {n d : ℕ} {S : Finset (Fin n)} {x : Fin n}
    (hcard : S.card = d) (hx : x ∈ S) (hmin : ∀ y ∈ S, x ≤ y) (hpos : 0 < d) :
    (S.orderIsoOfFin hcard ⟨0, hpos⟩).1 = x := by
  let e := S.orderIsoOfFin hcard
  refine le_antisymm ?_ (hmin _ (e ⟨0, hpos⟩).2)
  obtain ⟨a, ha⟩ := e.surjective ⟨x, hx⟩
  have hle : e ⟨0, hpos⟩ ≤ e a := e.monotone (Fin.le_def.mpr (Nat.zero_le a.val))
  rw [ha] at hle
  exact hle

/-- The flattened CNM obtained by restricting `M` to the row/column block of the right child of
`(i, 0)`. -/
noncomputable def flattenCol0Block {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ col0Ints M) :
    CNM (col0Cols M i).card :=
  let d := (col0Cols M i).card
  have hpos : 0 < d := card_col0Cols_pos hi
  have hcard : (col0Rows M i).card = d := card_col0Rows_eq hi
  let eR : Fin d ≃o (col0Rows M i : Set (Fin n)) := (col0Rows M i).orderIsoOfFin hcard
  let eC : Fin d ≃o (col0Cols M i : Set (Fin n)) := (col0Cols M i).orderIsoOfFin rfl
  let rc := M.rightChild (i, ⟨0, M.pos⟩) (mem_col0Ints.mp hi)
  have hrc_mem : rc ∈ M.vertices := M.rightChild_mem _ _
  have hrc_fst : rc.1 = i := M.rightChild_fst _ _
  have hrc_R : i ∈ col0Rows M i := mem_col0Rows_self hi
  have hrc_C : rc.2 ∈ col0Cols M i := (mem_col0Cols_iff hi).mpr ⟨rc, hrc_mem, rfl, .refl⟩
  have hrc_minC : ∀ c ∈ col0Cols M i, rc.2 ≤ c := fun c hc ↦ by
    obtain ⟨q, _, hq2, hqp⟩ := (mem_col0Cols_iff hi).mp hc
    exact hq2 ▸ (reflTransGen_isParent_le hqp).2
  have heR0 : (eR ⟨0, hpos⟩).1 = i :=
    iso_zero_eq_of_min hcard hrc_R (fun _ h ↦ min_col0Rows hi h) hpos
  have heC0 : (eC ⟨0, hpos⟩).1 = rc.2 :=
    iso_zero_eq_of_min rfl hrc_C hrc_minC hpos
  let verts : Finset (Fin d × Fin d) :=
    Finset.univ.filter fun p : Fin d × Fin d ↦ ((eR p.1).1, (eC p.2).1) ∈ M.vertices
  have hmem : ∀ a b : Fin d, (a, b) ∈ verts ↔ ((eR a).1, (eC b).1) ∈ M.vertices := fun a b ↦ by
    simp [verts]
  have hcol_in : ∀ b : Fin d, ∀ x : Fin n, (x, (eC b).1) ∈ M.vertices → x ∈ col0Rows M i :=
    fun b x hx ↦ mem_col0Rows_of_mem_col0Cols hi (eC b).2 hx
  { pos := hpos
    vertices := verts
    root_mem := (hmem _ _).mpr (by rw [heR0, heC0]; exact hrc_fst ▸ hrc_mem)
    nonAmbiguous := fun ⟨a, b⟩ hp hne ↦ by
      have hpM := (hmem a b).mp hp
      have hneM : ((eR a).1, (eC b).1) ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) := fun heq ↦ by
        have h0 : (eC b).1 = ⟨0, M.pos⟩ := (Prod.mk.inj heq).2
        exact col0_notin_col0Cols hi (h0 ▸ (eC b).2)
      have hL : (∃ q ∈ verts, q.1 = a ∧ q.2 < b) ↔
          (∃ q ∈ M.vertices, q.1 = (eR a).1 ∧ q.2 < (eC b).1) := by
        constructor
        · rintro ⟨q, hq, h1, h2⟩
          exact ⟨((eR q.1).1, (eC q.2).1), (hmem q.1 q.2).mp hq,
            congrArg (fun x ↦ (eR x).1) h1, eC.strictMono h2⟩
        · rintro ⟨⟨x, y⟩, hqM, h1, h2⟩
          dsimp only at h1 h2
          subst h1
          rcases mem_col0Cols_or_col0 hi (eR a).2 hqM with hqC | ⟨ha_i, hq0⟩
          · obtain ⟨b', hb'⟩ := eC.surjective ⟨y, hqC⟩
            have hb'v : (eC b').1 = y := congrArg Subtype.val hb'
            refine ⟨(a, b'), (hmem a b').mpr (hb'v ▸ hqM), rfl, ?_⟩
            rw [← eC.lt_iff_lt]
            change (eC b').1 < (eC b).1
            rw [hb'v]
            exact h2
          · have ha0 : a = ⟨0, hpos⟩ := eR.injective (Subtype.ext (heR0.symm ▸ ha_i))
            have hne_b : b ≠ ⟨0, hpos⟩ := fun hb0 ↦ hne (Prod.ext ha0 hb0)
            have hb_lt : (⟨0, hpos⟩ : Fin d) < b := by
              rw [Fin.lt_def]
              exact Nat.pos_of_ne_zero (fun hv ↦ hne_b (Fin.ext hv))
            refine ⟨(a, ⟨0, hpos⟩), (hmem a ⟨0, hpos⟩).mpr ?_, rfl, hb_lt⟩
            rw [ha0, heR0, heC0]
            exact hrc_fst ▸ hrc_mem
      have hU : (∃ q ∈ verts, q.2 = b ∧ q.1 < a) ↔
          (∃ q ∈ M.vertices, q.2 = (eC b).1 ∧ q.1 < (eR a).1) := by
        constructor
        · rintro ⟨q, hq, h2, h1⟩
          exact ⟨((eR q.1).1, (eC q.2).1), (hmem q.1 q.2).mp hq,
            congrArg (fun x ↦ (eC x).1) h2, eR.strictMono h1⟩
        · rintro ⟨⟨x, y⟩, hqM, h2, h1⟩
          dsimp only at h1 h2
          subst h2
          obtain ⟨a', ha'⟩ := eR.surjective ⟨x, hcol_in b x hqM⟩
          have ha'v : (eR a').1 = x := congrArg Subtype.val ha'
          refine ⟨(a', b), (hmem a' b).mpr (ha'v ▸ hqM), rfl, ?_⟩
          rw [← eR.lt_iff_lt]
          change (eR a').1 < (eR a).1
          rw [ha'v]
          exact h1
      rw [hL, hU]
      exact M.nonAmbiguous ((eR a).1, (eC b).1) hpM hneM
    complete := fun ⟨a, b⟩ hp ↦ by
      have hR : (∃ q ∈ verts, q.1 = a ∧ b < q.2) ↔
          (∃ q ∈ M.vertices, q.1 = (eR a).1 ∧ (eC b).1 < q.2) := by
        constructor
        · rintro ⟨q, hq, h1, h2⟩
          exact ⟨((eR q.1).1, (eC q.2).1), (hmem q.1 q.2).mp hq,
            congrArg (fun x ↦ (eR x).1) h1, eC.strictMono h2⟩
        · rintro ⟨⟨x, y⟩, hqM, h1, h2⟩
          dsimp only at h1 h2
          subst h1
          rcases mem_col0Cols_or_col0 hi (eR a).2 hqM with hqC | ⟨_, hq0⟩
          · obtain ⟨b', hb'⟩ := eC.surjective ⟨y, hqC⟩
            have hb'v : (eC b').1 = y := congrArg Subtype.val hb'
            refine ⟨(a, b'), (hmem a b').mpr (hb'v ▸ hqM), rfl, ?_⟩
            rw [← eC.lt_iff_lt]
            change (eC b).1 < (eC b').1
            rw [hb'v]
            exact h2
          · exfalso
            have h0lt : (0 : ℕ) < (eC b).1.val := col0Cols_pos hi (eC b).2
            rw [hq0, Fin.lt_def] at h2
            dsimp at h2
            omega
      have hD : (∃ q ∈ verts, q.2 = b ∧ a < q.1) ↔
          (∃ q ∈ M.vertices, q.2 = (eC b).1 ∧ (eR a).1 < q.1) := by
        constructor
        · rintro ⟨q, hq, h2, h1⟩
          exact ⟨((eR q.1).1, (eC q.2).1), (hmem q.1 q.2).mp hq,
            congrArg (fun x ↦ (eC x).1) h2, eR.strictMono h1⟩
        · rintro ⟨⟨x, y⟩, hqM, h2, h1⟩
          dsimp only at h1 h2
          subst h2
          obtain ⟨a', ha'⟩ := eR.surjective ⟨x, hcol_in b x hqM⟩
          have ha'v : (eR a').1 = x := congrArg Subtype.val ha'
          refine ⟨(a', b), (hmem a' b).mpr (ha'v ▸ hqM), rfl, ?_⟩
          rw [← eR.lt_iff_lt]
          change (eR a).1 < (eR a').1
          rw [ha'v]
          exact h1
      rw [hR, hD]
      exact M.complete ((eR a).1, (eC b).1) ((hmem a b).mp hp)
    row_nonempty := fun a ↦ by
      have hpa : ((eR a).1, M.perm (eR a).1) ∈ M.vertices := M.perm_mem_vertices (eR a).1
      have hpC : M.perm (eR a).1 ∈ col0Cols M i := (perm_mem_col0Cols_iff hi).mp (eR a).2
      obtain ⟨b, hb⟩ := eC.surjective ⟨M.perm (eR a).1, hpC⟩
      exact ⟨b, (hmem a b).mpr (congrArg Subtype.val hb ▸ hpa)⟩
    col_nonempty := fun b ↦ by
      have hpb : (M.perm.symm (eC b).1, (eC b).1) ∈ M.vertices := (M.isLeaf_symm_perm _).1
      have hpR : M.perm.symm (eC b).1 ∈ col0Rows M i :=
        (perm_mem_col0Cols_iff hi).mpr (by simp)
      obtain ⟨a, ha⟩ := eR.surjective ⟨M.perm.symm (eC b).1, hpR⟩
      exact ⟨a, (hmem a b).mpr (congrArg Subtype.val ha ▸ hpb)⟩ }

theorem mem_flattenCol0Block_iff {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ col0Ints M)
    (a b : Fin (col0Cols M i).card) :
    (a, b) ∈ (flattenCol0Block M hi).vertices ↔
      (((col0Rows M i).orderIsoOfFin (card_col0Rows_eq hi) a).1,
        ((col0Cols M i).orderIsoOfFin rfl b).1) ∈ M.vertices := by
  let _ := M.vertices
  rw [flattenCol0Block]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem flattenCol0Block_perm_eq {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ col0Ints M)
    (a : Fin (col0Cols M i).card) :
    M.perm ((col0Rows M i).orderIsoOfFin (card_col0Rows_eq hi) a).1 =
      ((col0Cols M i).orderIsoOfFin rfl ((flattenCol0Block M hi).perm a)).1 := by
  let eR := (col0Rows M i).orderIsoOfFin (card_col0Rows_eq hi)
  let eC := (col0Cols M i).orderIsoOfFin rfl
  let M' := flattenCol0Block M hi
  change M.perm (eR a).1 = (eC (M'.perm a)).1
  rw [← M.isLeaf_iff_perm_eq]
  have hmem := (mem_flattenCol0Block_iff M hi a (M'.perm a)).mp (M'.perm_mem_vertices a)
  rw [M.isLeaf_iff_rightmost hmem]
  intro ⟨x, y⟩ hqM hq1
  dsimp only at hq1 ⊢
  subst hq1
  rcases mem_col0Cols_or_col0 hi (eR a).2 hqM with hqC | ⟨_, hq0⟩
  · obtain ⟨b, hb⟩ := eC.surjective ⟨y, hqC⟩
    have hbval : (eC b).1 = y := congrArg Subtype.val hb
    rw [← hbval]
    exact eC.monotone (M'.le_perm_of_mem ((mem_flattenCol0Block_iff M hi a b).mpr (hbval ▸ hqM)))
  · rw [hq0, Fin.le_def]
    exact Nat.zero_le _

theorem flattenCol0Block_perm_symm_eq {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ col0Ints M)
    (b : Fin (col0Cols M i).card) :
    M.perm.symm ((col0Cols M i).orderIsoOfFin rfl b).1 =
      ((col0Rows M i).orderIsoOfFin (card_col0Rows_eq hi)
        ((flattenCol0Block M hi).perm.symm b)).1 := by
  apply M.perm.injective
  rw [M.perm.apply_symm_apply, flattenCol0Block_perm_eq M hi _,
    (flattenCol0Block M hi).perm.apply_symm_apply]

/-- The parent relation in `flattenCol0Block M hi` agrees with the ambient parent relation
`M.isParent` via the row and column order isomorphisms. -/
theorem isParent_flattenCol0Block_iff {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ col0Ints M)
    (a₁ b₁ a₂ b₂ : Fin (col0Cols M i).card) :
    (flattenCol0Block M hi).isParent (a₁, b₁) (a₂, b₂) ↔
      M.isParent
        (((col0Rows M i).orderIsoOfFin (card_col0Rows_eq hi) a₁).1,
          ((col0Cols M i).orderIsoOfFin rfl b₁).1)
        (((col0Rows M i).orderIsoOfFin (card_col0Rows_eq hi) a₂).1,
          ((col0Cols M i).orderIsoOfFin rfl b₂).1) := by
  let eR := (col0Rows M i).orderIsoOfFin (card_col0Rows_eq hi)
  let eC := (col0Cols M i).orderIsoOfFin rfl
  let M' := flattenCol0Block M hi
  rw [isParent_def, isParent_def]
  refine or_congr ?_ ?_
  · rw [isLeftParent_def, isLeftParent_def]
    simp only [mem_flattenCol0Block_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine and_congr
      ⟨fun h ↦ congrArg (fun x ↦ (eR x).1) h, fun h ↦ eR.injective (Subtype.ext h)⟩ ?_
    refine and_congr eC.lt_iff_lt.symm ?_
    constructor
    · intro h ⟨r1, r2⟩ hr hr1 hr2
      dsimp only at hr1 hr2
      subst hr1
      rcases mem_col0Cols_or_col0 hi (eR a₁).2 hr with hrC | ⟨_, hr0⟩
      · obtain ⟨b', hb'⟩ := eC.surjective ⟨r2, hrC⟩
        have hb'v : (eC b').1 = r2 := congrArg Subtype.val hb'
        rw [← hb'v] at hr hr2 ⊢
        exact eC.monotone
          (h (a₁, b') ((mem_flattenCol0Block_iff M hi a₁ b').mpr hr) rfl (eC.lt_iff_lt.mp hr2))
      · exfalso
        have hpos : 0 < (eC b₁).1.val := col0Cols_pos hi (eC b₁).2
        rw [hr0, Fin.lt_def] at hr2
        exact Nat.not_lt_zero _ (hpos.trans hr2)
    · intro h ⟨a', b'⟩ hr hr1 hr2
      dsimp only at hr1 hr2
      subst hr1
      have hrM := (mem_flattenCol0Block_iff M hi a' b').mp hr
      exact eC.le_iff_le.mp (Subtype.coe_le_coe.mp
        (show (eC b₂).1 ≤ ((eR a').1, (eC b').1).2 from h _ hrM rfl (eC.strictMono hr2)))
  · rw [isUpParent_def, isUpParent_def]
    simp only [mem_flattenCol0Block_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine and_congr
      ⟨fun h ↦ congrArg (fun x ↦ (eC x).1) h, fun h ↦ eC.injective (Subtype.ext h)⟩ ?_
    refine and_congr eR.lt_iff_lt.symm ?_
    constructor
    · intro h ⟨r1, r2⟩ hr hr2 hr1
      dsimp only at hr1 hr2
      subst hr2
      have hrR : r1 ∈ col0Rows M i := mem_col0Rows_of_mem_col0Cols hi (eC b₁).2 hr
      obtain ⟨a', ha'⟩ := eR.surjective ⟨r1, hrR⟩
      have ha'v : (eR a').1 = r1 := congrArg Subtype.val ha'
      rw [← ha'v] at hr hr1 ⊢
      exact eR.monotone
        (h (a', b₁) ((mem_flattenCol0Block_iff M hi a' b₁).mpr hr) rfl (eR.lt_iff_lt.mp hr1))
    · intro h ⟨a', b'⟩ hr hr2 hr1
      dsimp only at hr1 hr2
      subst hr2
      have hrM := (mem_flattenCol0Block_iff M hi a' b').mp hr
      exact eR.le_iff_le.mp (Subtype.coe_le_coe.mp
        (show (eR a₂).1 ≤ ((eR a').1, (eC b').1).1 from h _ hrM rfl (eR.strictMono hr1)))

end CNM

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
