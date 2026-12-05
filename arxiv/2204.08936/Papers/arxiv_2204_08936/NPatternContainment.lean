module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.PosetDeletion
public import Papers.arxiv_2204_08936.NPatternSolvers

import Mathlib.Tactic.FinCases

/-!
# N-Pattern Containment Criteria and Deletion Bijection Helpers

Shared four-index containment characterizations for the eight dihedral orbit representatives of
N-patterns (`2134`, `2143`, `1234`, `1324`, `1432`, `3124`, `1423`, `3142`) together with shared
position-deletion, value-deletion, maximum-insertion, and finite-partition cardinality lemmas used
across the Section 3 enumerative proofs of Sergey Kitaev and Artem
Pyatkin, *On permutations avoiding partially ordered patterns defined by bipartite graphs*
(`arXiv:2204.08936`, `main.tex`), formalized under standard Lean
axioms.

## Main declarations

- `containsPosetPattern_nPattern_iff_four` and `containsPosetPattern_nWord{2134, 2143, 1234,
  1324, 1432, 3124, 1423, 3142}_iff`: four-index containment equivalences for all eight Table 1
  N-pattern orbit representatives.
- `not_four_ne_of_avoids_deletePos`, `not_four_ne_of_avoids_deleteVal`: generic hereditary
  contradiction lemmas for position deletion and value deletion in any `nPattern w`.
- `card_partition_two`, `card_partition_three`, `card_partition_four`, `card_eq_of_deletePos`,
  `card_eq_of_deleteVal`, `insertMax_succ_props`, `insertMax_castSucc_props`: shared partition and
  single-element bijection lemmas.

## Source correspondence

Corresponds to Section 3 and Table 1 of
`main.tex` (`arXiv:2204.08936`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section DeletionAndPartitionHelpers

/-- Numeric value of `p.succAbove x`. -/
theorem val_succAbove {m : ℕ} (p : Fin (m + 1)) (x : Fin m) :
    (p.succAbove x).val = if x.val < p.val then x.val else x.val + 1 := by
  split_ifs with h
  · exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt p x h)
  · exact congrArg Fin.val (Fin.succAbove_of_le_castSucc p x (not_lt.mp h))

/-- Numeric inequality on `ω.symm v` deduced from `(ω i).val ≠ v.val`. -/
theorem symm_val_ne_of_val_ne {n : ℕ} (ω : Equiv.Perm (Fin n)) (v i : Fin n)
    (h : (ω i).val ≠ v.val) : (ω.symm v).val ≠ i.val := fun heq ↦
  h (by rw [← Fin.ext heq, Equiv.apply_symm_apply])

/-- Numeric inequality on `ω i` deduced from `(ω.symm v).val ≠ i.val`. -/
theorem val_ne_of_symm_val_ne {n : ℕ} (ω : Equiv.Perm (Fin n)) (v i : Fin n)
    (h : (ω.symm v).val ≠ i.val) : (ω i).val ≠ v.val := fun heq ↦
  h (congrArg Fin.val (ω.symm_apply_eq.mpr (Fin.ext heq).symm))

private lemma succAbove_last_last (m : ℕ) :
    (Fin.last (m + 1)).succAbove (Fin.last m) = (⟨m, by omega⟩ : Fin (m + 2)) :=
  Fin.succAbove_of_castSucc_lt (Fin.last (m + 1)) (Fin.last m)
    (Fin.lt_def.mpr (show m < m + 1 by omega))

/-- Position of `Fin.last m` in `ω.deleteVal (Fin.last (m + 1))` when `m` immediately precedes
`m + 1` in `ω`. -/
theorem deleteMax_succ_eq {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (hadj : (ω.symm ⟨m, by omega⟩).val + 1 = (ω.symm (Fin.last (m + 1))).val) :
    ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).succ = ω.symm (Fin.last (m + 1)) ∧
      ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val =
        (ω.symm ⟨m, by omega⟩).val := by
  have hs := congrArg Fin.val
    (Equiv.Perm.symm_succAbove_deleteVal_symm ω (Fin.last (m + 1)) (Fin.last m))
  rw [succAbove_last_last, val_succAbove] at hs
  have hk : ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val =
      (ω.symm ⟨m, by omega⟩).val := by split_ifs at hs <;> omega
  exact ⟨Fin.ext (show ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val + 1 =
    (ω.symm (Fin.last (m + 1))).val by omega), hk⟩

/-- Position of `Fin.last m` in `ω.deleteVal (Fin.last (m + 1))` when `m + 1` immediately precedes
`m` in `ω`. -/
theorem deleteMax_castSucc_eq {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (hadj : (ω.symm (Fin.last (m + 1))).val + 1 = (ω.symm ⟨m, by omega⟩).val) :
    ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).castSucc = ω.symm (Fin.last (m + 1)) ∧
      ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val =
        (ω.symm (Fin.last (m + 1))).val := by
  have hs := congrArg Fin.val
    (Equiv.Perm.symm_succAbove_deleteVal_symm ω (Fin.last (m + 1)) (Fin.last m))
  rw [succAbove_last_last, val_succAbove] at hs
  have hk : ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val =
      (ω.symm (Fin.last (m + 1))).val := by split_ifs at hs <;> omega
  exact ⟨Fin.ext hk, hk⟩

/-- Position and value invariants for inserting the new maximum immediately after the old
maximum. -/
theorem insertMax_succ_props {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    {k : Fin (m + 1)} (hk : k = π.symm (Fin.last m))
    {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω = Equiv.Perm.insertPosVal k.succ (Fin.last (m + 1)) π) :
    ω.symm (Fin.last (m + 1)) = k.succ ∧
      ω.symm ⟨m, by omega⟩ = k.castSucc ∧
      (ω k.succ).val = m + 1 ∧
      (ω k.castSucc).val = m ∧
      (∀ x : Fin (m + 2), x ≠ k.succ → x ≠ k.castSucc → (ω x).val < m) ∧
      (k.val < m → (ω (Fin.last (m + 1))).val < m) := by
  subst hk; subst hω
  let k₀ := π.symm (Fin.last m)
  let ω' := Equiv.Perm.insertPosVal k₀.succ (Fin.last (m + 1)) π
  have hu : ω'.symm (Fin.last (m + 1)) = k₀.succ :=
    Equiv.Perm.insertPosVal_symm_self k₀.succ (Fin.last (m + 1)) π
  have hv : ω'.symm ⟨m, by omega⟩ = k₀.castSucc := by
    rw [← succAbove_last_last m, Equiv.Perm.insertPosVal_symm_succAbove]
    exact Fin.succAbove_of_castSucc_lt k₀.succ k₀ Fin.castSucc_lt_succ
  have h1 : (ω' k₀.succ).val = m + 1 :=
    congrArg Fin.val (Equiv.Perm.insertPosVal_self k₀.succ (Fin.last (m + 1)) π)
  have h2 : (ω' k₀.castSucc).val = m :=
    congrArg Fin.val (hv ▸ ω'.apply_symm_apply ⟨m, by omega⟩)
  have ho : ∀ x : Fin (m + 2), x ≠ k₀.succ → x ≠ k₀.castSucc → (ω' x).val < m :=
    fun x hx1 hx2 ↦ by
      have := (ω' x).isLt
      have hn1 := val_ne_of_symm_val_ne ω' (Fin.last (m + 1)) x
        (by rw [hu]; exact Fin.val_ne_of_ne hx1.symm)
      have hn2 := val_ne_of_symm_val_ne ω' ⟨m, by omega⟩ x
        (by rw [hv]; exact Fin.val_ne_of_ne hx2.symm)
      change (ω' x).val ≠ m + 1 at hn1; change (ω' x).val ≠ m at hn2; omega
  refine ⟨hu, hv, h1, h2, ho, fun hkl ↦ ho (Fin.last (m + 1)) ?_ ?_⟩
  · exact Fin.ne_of_val_ne (by change m + 1 ≠ k₀.val + 1; omega)
  · exact Fin.ne_of_val_ne (by change m + 1 ≠ k₀.val; omega)

/-- Position and value invariants for inserting the new maximum immediately before the old
maximum. -/
theorem insertMax_castSucc_props {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    {k : Fin (m + 1)} (hk : k = π.symm (Fin.last m))
    {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω = Equiv.Perm.insertPosVal k.castSucc (Fin.last (m + 1)) π) :
    ω.symm (Fin.last (m + 1)) = k.castSucc ∧
      ω.symm ⟨m, by omega⟩ = k.succ ∧
      (ω k.castSucc).val = m + 1 ∧
      (ω k.succ).val = m ∧
      (∀ x : Fin (m + 2), x ≠ k.castSucc → x ≠ k.succ → (ω x).val < m) ∧
      (k.val < m → (ω (Fin.last (m + 1))).val < m) := by
  subst hk; subst hω
  let k₀ := π.symm (Fin.last m)
  let ω' := Equiv.Perm.insertPosVal k₀.castSucc (Fin.last (m + 1)) π
  have hu : ω'.symm (Fin.last (m + 1)) = k₀.castSucc :=
    Equiv.Perm.insertPosVal_symm_self k₀.castSucc (Fin.last (m + 1)) π
  have hv : ω'.symm ⟨m, by omega⟩ = k₀.succ := by
    rw [← succAbove_last_last m, Equiv.Perm.insertPosVal_symm_succAbove]
    exact Fin.succAbove_of_le_castSucc k₀.castSucc k₀ le_rfl
  have h1 : (ω' k₀.castSucc).val = m + 1 :=
    congrArg Fin.val (Equiv.Perm.insertPosVal_self k₀.castSucc (Fin.last (m + 1)) π)
  have h2 : (ω' k₀.succ).val = m :=
    congrArg Fin.val (hv ▸ ω'.apply_symm_apply ⟨m, by omega⟩)
  have ho : ∀ x : Fin (m + 2), x ≠ k₀.castSucc → x ≠ k₀.succ → (ω' x).val < m :=
    fun x hx1 hx2 ↦ by
      have := (ω' x).isLt
      have hn1 := val_ne_of_symm_val_ne ω' (Fin.last (m + 1)) x
        (by rw [hu]; exact Fin.val_ne_of_ne hx1.symm)
      have hn2 := val_ne_of_symm_val_ne ω' ⟨m, by omega⟩ x
        (by rw [hv]; exact Fin.val_ne_of_ne hx2.symm)
      change (ω' x).val ≠ m + 1 at hn1; change (ω' x).val ≠ m at hn2; omega
  refine ⟨hu, hv, h1, h2, ho, fun hkl ↦ ho (Fin.last (m + 1)) ?_ ?_⟩
  · exact Fin.ne_of_val_ne (by change m + 1 ≠ k₀.val; omega)
  · exact Fin.ne_of_val_ne (by change m + 1 ≠ k₀.val + 1; omega)

/-- Two-way partition of a `Finset` into two disjoint filtered parts. -/
theorem card_partition_two {α : Type*} (S : Finset α) (P₁ P₂ : α → Prop)
    [DecidablePred P₁] [DecidablePred P₂]
    (hcov : ∀ x ∈ S, P₁ x ∨ P₂ x)
    (hdisj : ∀ x ∈ S, ¬ (P₁ x ∧ P₂ x)) :
    S.card = (S.filter P₁).card + (S.filter P₂).card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [Finset.mem_filter] at hx1 hx2
    exact hdisj x hx1.1 ⟨hx1.2, hx2.2⟩)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun hx ↦ (hcov x hx).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩),
    fun h ↦ h.elim And.left And.left⟩

/-- Three-way partition of a `Finset` into pairwise disjoint filtered parts. -/
theorem card_partition_three {α : Type*} (S : Finset α) (P₁ P₂ P₃ : α → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (hcov : ∀ x ∈ S, P₁ x ∨ P₂ x ∨ P₃ x)
    (hd12 : ∀ x ∈ S, ¬ (P₁ x ∧ P₂ x))
    (hd13 : ∀ x ∈ S, ¬ (P₁ x ∧ P₃ x))
    (hd23 : ∀ x ∈ S, ¬ (P₂ x ∧ P₃ x)) :
    S.card = (S.filter P₁).card + (S.filter P₂).card + (S.filter P₃).card := by
  have h1 : S.card = (S.filter P₁).card + (S.filter fun x ↦ P₂ x ∨ P₃ x).card :=
    card_partition_two S P₁ (fun x ↦ P₂ x ∨ P₃ x) hcov fun x hx ⟨h1, h23⟩ ↦
      h23.elim (fun h2 ↦ hd12 x hx ⟨h1, h2⟩) (fun h3 ↦ hd13 x hx ⟨h1, h3⟩)
  have h2 : (S.filter fun x ↦ P₂ x ∨ P₃ x).card = (S.filter P₂).card + (S.filter P₃).card := by
    rw [card_partition_two (S.filter fun x ↦ P₂ x ∨ P₃ x) P₂ P₃
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x hx ↦ hd23 x (Finset.mem_filter.mp hx).1)]
    exact congrArg₂ (· + ·)
      (congrArg Finset.card (by ext x; simp only [Finset.mem_filter]; tauto))
      (congrArg Finset.card (by ext x; simp only [Finset.mem_filter]; tauto))
  omega

/-- Four-way partition of a `Finset` into pairwise disjoint filtered parts. -/
theorem card_partition_four {α : Type*} (S : Finset α) (P₁ P₂ P₃ P₄ : α → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] [DecidablePred P₄]
    (hcov : ∀ x ∈ S, P₁ x ∨ P₂ x ∨ P₃ x ∨ P₄ x)
    (hd12 : ∀ x ∈ S, ¬ (P₁ x ∧ P₂ x)) (hd13 : ∀ x ∈ S, ¬ (P₁ x ∧ P₃ x))
    (hd14 : ∀ x ∈ S, ¬ (P₁ x ∧ P₄ x)) (hd23 : ∀ x ∈ S, ¬ (P₂ x ∧ P₃ x))
    (hd24 : ∀ x ∈ S, ¬ (P₂ x ∧ P₄ x)) (hd34 : ∀ x ∈ S, ¬ (P₃ x ∧ P₄ x)) :
    S.card =
      (S.filter P₁).card + (S.filter P₂).card + (S.filter P₃).card + (S.filter P₄).card := by
  have h1 : S.card =
      (S.filter P₁).card + (S.filter P₂).card + (S.filter fun x ↦ P₃ x ∨ P₄ x).card :=
    card_partition_three S P₁ P₂ (fun x ↦ P₃ x ∨ P₄ x) hcov hd12
      (fun x hx ⟨h1, h34⟩ ↦ h34.elim (fun h3 ↦ hd13 x hx ⟨h1, h3⟩) (fun h4 ↦ hd14 x hx ⟨h1, h4⟩))
      (fun x hx ⟨h2, h34⟩ ↦ h34.elim (fun h3 ↦ hd23 x hx ⟨h2, h3⟩) (fun h4 ↦ hd24 x hx ⟨h2, h4⟩))
  have h2 : (S.filter fun x ↦ P₃ x ∨ P₄ x).card = (S.filter P₃).card + (S.filter P₄).card := by
    rw [card_partition_two (S.filter fun x ↦ P₃ x ∨ P₄ x) P₃ P₄
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x hx ↦ hd34 x (Finset.mem_filter.mp hx).1)]
    exact congrArg₂ (· + ·)
      (congrArg Finset.card (by ext x; simp only [Finset.mem_filter]; tauto))
      (congrArg Finset.card (by ext x; simp only [Finset.mem_filter]; tauto))
  omega

/-- Bijective cardinality equality via deleting a fixed position-value pair `(pos, val)`. -/
theorem card_eq_of_deletePos {m : ℕ}
    (S : Finset (Equiv.Perm (Fin (m + 1)))) (T : Finset (Equiv.Perm (Fin m)))
    (pos val : Fin (m + 1))
    (hfwd : ∀ ω ∈ S, ω pos = val ∧ ω.deletePos pos ∈ T)
    (hbwd : ∀ π ∈ T, Equiv.Perm.insertPosVal pos val π ∈ S) :
    S.card = T.card :=
  Finset.card_bij (fun ω _ ↦ ω.deletePos pos) (fun ω hω ↦ (hfwd ω hω).2)
    (fun ω₁ h₁ ω₂ h₂ heq ↦ by
      rw [← Equiv.Perm.insertPosVal_deletePos ω₁ pos, ← Equiv.Perm.insertPosVal_deletePos ω₂ pos,
        (hfwd ω₁ h₁).1, (hfwd ω₂ h₂).1, heq])
    (fun π hπ ↦ ⟨Equiv.Perm.insertPosVal pos val π, hbwd π hπ,
      Equiv.Perm.deletePos_insertPosVal pos val π⟩)

/-- Bijective cardinality equality via deleting value `val` inserted at computed position `pos π`.
-/
theorem card_eq_of_deleteVal {m : ℕ}
    (S : Finset (Equiv.Perm (Fin (m + 1)))) (T : Finset (Equiv.Perm (Fin m)))
    (val : Fin (m + 1)) (pos : Equiv.Perm (Fin m) → Fin (m + 1))
    (hfwd : ∀ ω ∈ S, ω.symm val = pos (ω.deleteVal val) ∧ ω.deleteVal val ∈ T)
    (hbwd : ∀ π ∈ T, Equiv.Perm.insertPosVal (pos π) val π ∈ S) :
    S.card = T.card :=
  Finset.card_bij (fun ω _ ↦ ω.deleteVal val) (fun ω hω ↦ (hfwd ω hω).2)
    (fun ω₁ h₁ ω₂ h₂ heq ↦ by
      rw [← Equiv.Perm.insertPosVal_deleteVal ω₁ val, ← Equiv.Perm.insertPosVal_deleteVal ω₂ val,
        (hfwd ω₁ h₁).1, (hfwd ω₂ h₂).1, heq])
    (fun π hπ ↦ ⟨Equiv.Perm.insertPosVal (pos π) val π, hbwd π hπ,
      Equiv.Perm.deleteVal_insertPosVal (pos π) val π⟩)

end DeletionAndPartitionHelpers

section FourIndexContainment

/-- Generic four-index characterization of `nPattern w` containment in a permutation `ω`. -/
theorem containsPosetPattern_nPattern_iff_four {n : ℕ}
    (ω : Equiv.Perm (Fin n)) (w : Equiv.Perm (Fin 4)) :
    ω.ContainsPosetPattern (nPattern w) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, ∃ (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃),
        ω (orderEmbFour h01 h12 h23 (w 0)) < ω (orderEmbFour h01 h12 h23 (w 1)) ∧
          ω (orderEmbFour h01 h12 h23 (w 2)) < ω (orderEmbFour h01 h12 h23 (w 1)) ∧
          ω (orderEmbFour h01 h12 h23 (w 2)) < ω (orderEmbFour h01 h12 h23 (w 3)) := by
  rw [containsPosetPattern_nPattern_iff]
  constructor
  · rintro ⟨e, h1, h2, h3⟩
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    have h23 : e 2 < e 3 := e.strictMono (by decide)
    have he : orderEmbFour h01 h12 h23 = e := by ext x; fin_cases x <;> rfl
    exact ⟨e 0, e 1, e 2, e 3, h01, h12, h23, by rwa [he], by rwa [he], by rwa [he]⟩
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, h1, h2, h3⟩
    exact ⟨orderEmbFour h01 h12 h23, h1, h2, h3⟩

/-- Four-index characterization of containment of `nPattern nWord2134` in `ω`. -/
theorem containsPosetPattern_nWord2134_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern (nPattern nWord2134) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        ω i₁ < ω i₀ ∧ ω i₂ < ω i₀ ∧ ω i₂ < ω i₃ := by
  have hw0 : nWord2134 0 = 1 := by decide
  have hw1 : nWord2134 1 = 0 := by decide
  have hw2 : nWord2134 2 = 2 := by decide
  have hw3 : nWord2134 3 = 3 := by decide
  rw [containsPosetPattern_nPattern_iff_four]
  simp only [hw0, hw1, hw2, hw3, orderEmbFour_zero, orderEmbFour_one, orderEmbFour_two,
    orderEmbFour_three, exists_prop]

/-- Four-index characterization of containment of `nPattern nWord2143` in `ω`. -/
theorem containsPosetPattern_nWord2143_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern (nPattern nWord2143) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        ω i₁ < ω i₀ ∧ ω i₃ < ω i₀ ∧ ω i₃ < ω i₂ := by
  have hw0 : nWord2143 0 = 1 := by decide
  have hw1 : nWord2143 1 = 0 := by decide
  have hw2 : nWord2143 2 = 3 := by decide
  have hw3 : nWord2143 3 = 2 := by decide
  rw [containsPosetPattern_nPattern_iff_four]
  simp only [hw0, hw1, hw2, hw3, orderEmbFour_zero, orderEmbFour_one, orderEmbFour_two,
    orderEmbFour_three, exists_prop]

/-- Four-index characterization of containment of `nPattern nWord1234` in `ω`. -/
theorem containsPosetPattern_nWord1234_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern (nPattern nWord1234) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        ω i₀ < ω i₁ ∧ ω i₂ < ω i₁ ∧ ω i₂ < ω i₃ := by
  have hw0 : nWord1234 0 = 0 := by decide
  have hw1 : nWord1234 1 = 1 := by decide
  have hw2 : nWord1234 2 = 2 := by decide
  have hw3 : nWord1234 3 = 3 := by decide
  rw [containsPosetPattern_nPattern_iff_four]
  simp only [hw0, hw1, hw2, hw3, orderEmbFour_zero, orderEmbFour_one, orderEmbFour_two,
    orderEmbFour_three, exists_prop]

/-- Four-index characterization of containment of `nPattern nWord1324` in `ω`. -/
theorem containsPosetPattern_nWord1324_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern (nPattern nWord1324) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        ω i₀ < ω i₂ ∧ ω i₁ < ω i₂ ∧ ω i₁ < ω i₃ := by
  have hw0 : nWord1324 0 = 0 := by decide
  have hw1 : nWord1324 1 = 2 := by decide
  have hw2 : nWord1324 2 = 1 := by decide
  have hw3 : nWord1324 3 = 3 := by decide
  rw [containsPosetPattern_nPattern_iff_four]
  simp only [hw0, hw1, hw2, hw3, orderEmbFour_zero, orderEmbFour_one, orderEmbFour_two,
    orderEmbFour_three, exists_prop]

/-- Four-index characterization of containment of `nPattern nWord1432` in `ω`. -/
theorem containsPosetPattern_nWord1432_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern (nPattern nWord1432) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        ω i₀ < ω i₃ ∧ ω i₂ < ω i₃ ∧ ω i₂ < ω i₁ := by
  have hw0 : nWord1432 0 = 0 := by decide
  have hw1 : nWord1432 1 = 3 := by decide
  have hw2 : nWord1432 2 = 2 := by decide
  have hw3 : nWord1432 3 = 1 := by decide
  rw [containsPosetPattern_nPattern_iff_four]
  simp only [hw0, hw1, hw2, hw3, orderEmbFour_zero, orderEmbFour_one, orderEmbFour_two,
    orderEmbFour_three, exists_prop]

/-- Four-index characterization of containment of `nPattern nWord3124` in `ω`. -/
theorem containsPosetPattern_nWord3124_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern (nPattern nWord3124) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        ω i₂ < ω i₀ ∧ ω i₁ < ω i₀ ∧ ω i₁ < ω i₃ := by
  have hw0 : nWord3124 0 = 2 := by decide
  have hw1 : nWord3124 1 = 0 := by decide
  have hw2 : nWord3124 2 = 1 := by decide
  have hw3 : nWord3124 3 = 3 := by decide
  rw [containsPosetPattern_nPattern_iff_four]
  simp only [hw0, hw1, hw2, hw3, orderEmbFour_zero, orderEmbFour_one, orderEmbFour_two,
    orderEmbFour_three, exists_prop]

/-- Four-index characterization of containment of `nPattern nWord1423` in `ω`. -/
theorem containsPosetPattern_nWord1423_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern (nPattern nWord1423) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        ω i₀ < ω i₃ ∧ ω i₁ < ω i₃ ∧ ω i₁ < ω i₂ := by
  have hw0 : nWord1423 0 = 0 := by decide
  have hw1 : nWord1423 1 = 3 := by decide
  have hw2 : nWord1423 2 = 1 := by decide
  have hw3 : nWord1423 3 = 2 := by decide
  rw [containsPosetPattern_nPattern_iff_four]
  simp only [hw0, hw1, hw2, hw3, orderEmbFour_zero, orderEmbFour_one, orderEmbFour_two,
    orderEmbFour_three, exists_prop]

/-- Four-index characterization of containment of `nPattern nWord3142` in `ω`. -/
theorem containsPosetPattern_nWord3142_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern (nPattern nWord3142) ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        ω i₂ < ω i₀ ∧ ω i₃ < ω i₀ ∧ ω i₃ < ω i₁ := by
  have hw0 : nWord3142 0 = 2 := by decide
  have hw1 : nWord3142 1 = 0 := by decide
  have hw2 : nWord3142 2 = 3 := by decide
  have hw3 : nWord3142 3 = 1 := by decide
  rw [containsPosetPattern_nPattern_iff_four]
  simp only [hw0, hw1, hw2, hw3, orderEmbFour_zero, orderEmbFour_one, orderEmbFour_two,
    orderEmbFour_three, exists_prop]

/-- Contradiction from four occurrence positions avoiding the deleted position `pos` when
`ω.deletePos pos` avoids `nPattern w`. -/
theorem not_four_ne_of_avoids_deletePos {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    {pos : Fin (m + 1)} {w : Equiv.Perm (Fin 4)}
    (hav : (ω.deletePos pos).AvoidsPosetPattern (nPattern w))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ pos) (hne1 : j₁ ≠ pos) (hne2 : j₂ ≠ pos) (hne3 : j₃ ≠ pos)
    (hc1 : ω (orderEmbFour h01 h12 h23 (w 0)) < ω (orderEmbFour h01 h12 h23 (w 1)))
    (hc2 : ω (orderEmbFour h01 h12 h23 (w 2)) < ω (orderEmbFour h01 h12 h23 (w 1)))
    (hc3 : ω (orderEmbFour h01 h12 h23 (w 2)) < ω (orderEmbFour h01 h12 h23 (w 3))) : False := by
  obtain ⟨k₀, rfl⟩ := Fin.exists_succAbove_eq hne0
  obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq hne1
  obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hne2
  obtain ⟨k₃, rfl⟩ := Fin.exists_succAbove_eq hne3
  have hk01 : k₀ < k₁ := (Fin.strictMono_succAbove pos).lt_iff_lt.mp h01
  have hk12 : k₁ < k₂ := (Fin.strictMono_succAbove pos).lt_iff_lt.mp h12
  have hk23 : k₂ < k₃ := (Fin.strictMono_succAbove pos).lt_iff_lt.mp h23
  have heq : ∀ x : Fin 4,
      orderEmbFour h01 h12 h23 x = pos.succAbove (orderEmbFour hk01 hk12 hk23 x) := fun x ↦ by
    fin_cases x <;> rfl
  rw [avoidsPosetPattern_nPattern_iff_forall] at hav
  refine hav (orderEmbFour hk01 hk12 hk23) ⟨?_, ?_, ?_⟩
  · rw [Equiv.Perm.deletePos_lt_iff, ← heq (w 0), ← heq (w 1)]; exact hc1
  · rw [Equiv.Perm.deletePos_lt_iff, ← heq (w 2), ← heq (w 1)]; exact hc2
  · rw [Equiv.Perm.deletePos_lt_iff, ← heq (w 2), ← heq (w 3)]; exact hc3

/-- Contradiction from four occurrence positions avoiding the position of deleted value `val` when
`ω.deleteVal val` avoids `nPattern w`. -/
theorem not_four_ne_of_avoids_deleteVal {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    {val : Fin (m + 1)} {w : Equiv.Perm (Fin 4)}
    (hav : (ω.deleteVal val).AvoidsPosetPattern (nPattern w))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ ω.symm val) (hne1 : j₁ ≠ ω.symm val)
    (hne2 : j₂ ≠ ω.symm val) (hne3 : j₃ ≠ ω.symm val)
    (hc1 : ω (orderEmbFour h01 h12 h23 (w 0)) < ω (orderEmbFour h01 h12 h23 (w 1)))
    (hc2 : ω (orderEmbFour h01 h12 h23 (w 2)) < ω (orderEmbFour h01 h12 h23 (w 1)))
    (hc3 : ω (orderEmbFour h01 h12 h23 (w 2)) < ω (orderEmbFour h01 h12 h23 (w 3))) : False := by
  obtain ⟨k₀, rfl⟩ := Fin.exists_succAbove_eq hne0
  obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq hne1
  obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hne2
  obtain ⟨k₃, rfl⟩ := Fin.exists_succAbove_eq hne3
  have hk01 : k₀ < k₁ := (Fin.strictMono_succAbove (ω.symm val)).lt_iff_lt.mp h01
  have hk12 : k₁ < k₂ := (Fin.strictMono_succAbove (ω.symm val)).lt_iff_lt.mp h12
  have hk23 : k₂ < k₃ := (Fin.strictMono_succAbove (ω.symm val)).lt_iff_lt.mp h23
  have heq : ∀ x : Fin 4,
      orderEmbFour h01 h12 h23 x = (ω.symm val).succAbove (orderEmbFour hk01 hk12 hk23 x) :=
    fun x ↦ by fin_cases x <;> rfl
  rw [avoidsPosetPattern_nPattern_iff_forall] at hav
  refine hav (orderEmbFour hk01 hk12 hk23) ⟨?_, ?_, ?_⟩
  · rw [Equiv.Perm.deleteVal_lt_iff, ← heq (w 0), ← heq (w 1)]; exact hc1
  · rw [Equiv.Perm.deleteVal_lt_iff, ← heq (w 2), ← heq (w 1)]; exact hc2
  · rw [Equiv.Perm.deleteVal_lt_iff, ← heq (w 2), ← heq (w 3)]; exact hc3

/-- Specialized contradiction helper for `nPattern nWord2134` after position deletion. -/
theorem not_four_ne_2134 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} {pos : Fin (m + 1)}
    (hav : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord2134))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ pos) (hne1 : j₁ ≠ pos) (hne2 : j₂ ≠ pos) (hne3 : j₃ ≠ pos)
    (hc1 : ω j₁ < ω j₀) (hc2 : ω j₂ < ω j₀) (hc3 : ω j₂ < ω j₃) : False := by
  have hw0 : nWord2134 0 = 1 := by decide
  have hw1 : nWord2134 1 = 0 := by decide
  have hw2 : nWord2134 2 = 2 := by decide
  have hw3 : nWord2134 3 = 3 := by decide
  exact not_four_ne_of_avoids_deletePos hav h01 h12 h23 hne0 hne1 hne2 hne3
    (by simpa [hw0, hw1]) (by simpa [hw2, hw1]) (by simpa [hw2, hw3])

/-- Specialized contradiction helper for `nPattern nWord2143` after position deletion. -/
theorem not_four_ne_2143 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} {pos : Fin (m + 1)}
    (hav : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord2143))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ pos) (hne1 : j₁ ≠ pos) (hne2 : j₂ ≠ pos) (hne3 : j₃ ≠ pos)
    (hc1 : ω j₁ < ω j₀) (hc2 : ω j₃ < ω j₀) (hc3 : ω j₃ < ω j₂) : False := by
  have hw0 : nWord2143 0 = 1 := by decide
  have hw1 : nWord2143 1 = 0 := by decide
  have hw2 : nWord2143 2 = 3 := by decide
  have hw3 : nWord2143 3 = 2 := by decide
  exact not_four_ne_of_avoids_deletePos hav h01 h12 h23 hne0 hne1 hne2 hne3
    (by simpa [hw0, hw1]) (by simpa [hw2, hw1]) (by simpa [hw2, hw3])

/-- Contradiction helper for `nPattern nWord2134` when deleting position `0`. -/
theorem not_four_ne_zero_2134 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hav : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord2134))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ 0) (hc1 : ω j₁ < ω j₀) (hc2 : ω j₂ < ω j₀) (hc3 : ω j₂ < ω j₃) : False := by
  have hp0 : 0 < j₀ := Fin.pos_of_ne_zero hne0
  exact not_four_ne_2134 hav h01 h12 h23 hne0 (ne_of_gt (hp0.trans h01))
    (ne_of_gt ((hp0.trans h01).trans h12)) (ne_of_gt (((hp0.trans h01).trans h12).trans h23))
    hc1 hc2 hc3

/-- Contradiction helper for `nPattern nWord2134` when deleting position `Fin.last m`. -/
theorem not_four_ne_last_2134 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hav : (ω.deletePos (Fin.last m)).AvoidsPosetPattern (nPattern nWord2134))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne3 : j₃ ≠ Fin.last m)
    (hc1 : ω j₁ < ω j₀) (hc2 : ω j₂ < ω j₀) (hc3 : ω j₂ < ω j₃) : False := by
  have hlt3 : j₃ < Fin.last m := lt_of_le_of_ne (Fin.le_last j₃) hne3
  exact not_four_ne_2134 hav h01 h12 h23
    (ne_of_lt (h01.trans (h12.trans (h23.trans hlt3))))
    (ne_of_lt (h12.trans (h23.trans hlt3))) (ne_of_lt (h23.trans hlt3)) hne3 hc1 hc2 hc3

/-- Contradiction helper for `nPattern nWord2143` when deleting position `Fin.last m`. -/
theorem not_four_ne_last_2143 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hav : (ω.deletePos (Fin.last m)).AvoidsPosetPattern (nPattern nWord2143))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne3 : j₃ ≠ Fin.last m)
    (hc1 : ω j₁ < ω j₀) (hc2 : ω j₃ < ω j₀) (hc3 : ω j₃ < ω j₂) : False := by
  have hlt3 : j₃ < Fin.last m := lt_of_le_of_ne (Fin.le_last j₃) hne3
  exact not_four_ne_2143 hav h01 h12 h23
    (ne_of_lt (h01.trans (h12.trans (h23.trans hlt3))))
    (ne_of_lt (h12.trans (h23.trans hlt3))) (ne_of_lt (h23.trans hlt3)) hne3 hc1 hc2 hc3

end FourIndexContainment

end Papers.arxiv_2204_08936
