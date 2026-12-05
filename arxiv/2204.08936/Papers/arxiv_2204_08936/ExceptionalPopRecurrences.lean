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

public import Papers.arxiv_2204_08936.ExceptionalPopSubcounts

import Mathlib.Tactic.Ring

/-!
# Exceptional Length-5 Complete Bipartite POPs: Sub-count Recurrences

Recurrences for the combinatorial sub-counts `b(n)`, `d(n)`, and `e(n)` of permutations avoiding
the exceptional length-`5` complete bipartite POP `exceptionalPop14`, proving
`e(n) = 3 * e(n - 1) + 2 * d(n - 1) + a(n - 2) - a(n - 3) - b(n - 2)`,
`d(n) = 2 * b(n - 2) + d(n - 1) = 2 * ∑ i ∈ Icc 2 (n - 2), b(i)`, and
`b(n) = a(n - 2) + b(n - 1) + d(n)` from Section 2 of Sergey Kitaev and Artem Pyatkin,
*On permutations avoiding partially ordered patterns defined by bipartite graphs*
(`arXiv:2204.08936`, `main.tex`), formalized under standard Lean
axioms.

## Main declarations

- `exceptionalCombE_rec`: recurrence `e(n) = 3 * e(n - 1) + 2 * d(n - 1) + a(n - 2) - a(n - 3)
  - b(n - 2)` for `n ≥ 5`.
- `exceptionalCombD_rec`, `exceptionalCombD_eq_two_mul_sum`: recurrence and closed sum for `d(n)`.
- `exceptionalCombB_eq_add_exceptionalCombD`, `exceptionalCombB_rec`: three-case and summation
  recurrences for `b(n)`.

## Source correspondence

Section 2 of `main.tex` (`arXiv:2204.08936`), lines 350–392.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section SubcountRecurrences

private lemma succAbove_mk_eq {m a b c : ℕ} (ha : a < m + 1) (hb : b < m) (hc : c < m + 1)
    (h : (if b < a then b else b + 1) = c) :
    (⟨a, ha⟩ : Fin (m + 1)).succAbove ⟨b, hb⟩ = ⟨c, hc⟩ := by
  ext; rw [val_succAbove_eq]; dsimp at *; exact h

private lemma deleteVal_symm_val_of_succAbove {m a b c : ℕ} (ω : Equiv.Perm (Fin (m + 1)))
    (ha : a < m + 1) (hb : b < m) (hc : c < m + 1) (h : (if b < a then b else b + 1) = c) :
    (if ((ω.deleteVal ⟨a, ha⟩).symm ⟨b, hb⟩).val < (ω.symm ⟨a, ha⟩).val then
      ((ω.deleteVal ⟨a, ha⟩).symm ⟨b, hb⟩).val
    else ((ω.deleteVal ⟨a, ha⟩).symm ⟨b, hb⟩).val + 1) = (ω.symm ⟨c, hc⟩).val := by
  have hs := congrArg Fin.val (succAbove_mk_eq ha hb hc h ▸
    Equiv.Perm.symm_succAbove_deleteVal_symm ω ⟨a, ha⟩ ⟨b, hb⟩)
  rwa [val_succAbove_eq] at hs

private lemma insertPosVal_symm_val_of_succAbove {m a b c : ℕ} (q : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (ha : a < m + 1) (hb : b < m) (hc : c < m + 1)
    (h : (if b < a then b else b + 1) = c) :
    ((Equiv.Perm.insertPosVal q ⟨a, ha⟩ π).symm ⟨c, hc⟩).val =
      if (π.symm ⟨b, hb⟩).val < q.val then (π.symm ⟨b, hb⟩).val
      else (π.symm ⟨b, hb⟩).val + 1 := by
  have hs := congrArg Fin.val (succAbove_mk_eq ha hb hc h ▸
    Equiv.Perm.insertPosVal_symm_succAbove q ⟨a, ha⟩ π ⟨b, hb⟩)
  rwa [val_succAbove_eq] at hs

private lemma card_v3_sub_three (r : ℕ) (K : ℕ → Prop) [DecidablePred K]
    (hK : ∀ x, K x → x ≤ r + 3) :
    ((exceptionalPop14.avoidFinset (r + 5)).filter fun ω : Equiv.Perm (Fin (r + 5)) ↦
      K (ω.symm ⟨r + 4, by omega⟩).val ∧
        (ω.symm ⟨r + 3, by omega⟩).val + 2 = (ω.symm ⟨r + 4, by omega⟩).val ∧
        (ω.symm ⟨r + 2, by omega⟩).val + 3 = (ω.symm ⟨r + 4, by omega⟩).val).card =
    ((exceptionalPop14.avoidFinset (r + 4)).filter fun π : Equiv.Perm (Fin (r + 4)) ↦
      K ((π.symm ⟨r + 3, by omega⟩).val + 1) ∧
        (π.symm ⟨r + 2, by omega⟩).val + 2 = (π.symm ⟨r + 3, by omega⟩).val).card := by
  refine card_filter_deleteVal_eq ⟨r + 2, by omega⟩ _ _
    (fun π ↦ ⟨(π.symm ⟨r + 2, by omega⟩).val, by have := (π.symm ⟨r + 2, by omega⟩).isLt; omega⟩)
    (fun ω _ ⟨hKω, hgap, hj3⟩ ↦ ?_) (fun π hπ ⟨hKπ, hgapπ⟩ ↦ ?_)
  · have hs2 := deleteVal_symm_val_of_succAbove ω (a := r + 2) (b := r + 2) (c := r + 3)
      (by omega) (by omega) (by omega) (by split_ifs <;> omega)
    have hs1 := deleteVal_symm_val_of_succAbove ω (a := r + 2) (b := r + 3) (c := r + 4)
      (by omega) (by omega) (by omega) (by split_ifs <;> omega)
    have hk2 : ((ω.deleteVal ⟨r + 2, by omega⟩).symm ⟨r + 2, by omega⟩).val =
        (ω.symm ⟨r + 2, by omega⟩).val := by split_ifs at hs2 <;> omega
    have hk1 : ((ω.deleteVal ⟨r + 2, by omega⟩).symm ⟨r + 3, by omega⟩).val + 1 =
        (ω.symm ⟨r + 4, by omega⟩).val := by split_ifs at hs1 <;> omega
    exact ⟨⟨by rwa [hk1], by omega⟩, Fin.ext hk2.symm⟩
  · have hk1_le := hK _ hKπ
    set q : Fin (r + 5) :=
      ⟨(π.symm ⟨r + 2, by omega⟩).val, by have := (π.symm ⟨r + 2, by omega⟩).isLt; omega⟩
    set ω := Equiv.Perm.insertPosVal q ⟨r + 2, by omega⟩ π
    have hq_val : q.val = (π.symm ⟨r + 2, by omega⟩).val := rfl
    have hs3 : (ω.symm ⟨r + 2, by omega⟩).val = (π.symm ⟨r + 2, by omega⟩).val :=
      congrArg Fin.val (Equiv.Perm.insertPosVal_symm_self q ⟨r + 2, by omega⟩ π)
    have hs2 : (ω.symm ⟨r + 3, by omega⟩).val = (π.symm ⟨r + 2, by omega⟩).val + 1 := by
      have h := insertPosVal_symm_val_of_succAbove q π (a := r + 2) (b := r + 2) (c := r + 3)
        (by omega) (by omega) (by omega) (by split_ifs <;> omega)
      rw [hq_val] at h; split_ifs at h <;> omega
    have hs1 : (ω.symm ⟨r + 4, by omega⟩).val = (π.symm ⟨r + 3, by omega⟩).val + 1 := by
      have h := insertPosVal_symm_val_of_succAbove q π (a := r + 2) (b := r + 3) (c := r + 4)
        (by omega) (by omega) (by omega) (by split_ifs <;> omega)
      rw [hq_val] at h; split_ifs at h <;> omega
    have hgapω : (ω.symm ⟨r + 3, by omega⟩).val + 2 = (ω.symm ⟨r + 4, by omega⟩).val := by omega
    have hq'_ge : (r + 4) - 2 ≤ (ω (ω.symm ⟨r + 3, by omega⟩)).val := by
      rw [ω.apply_symm_apply]; change (r + 4) - 2 ≤ r + 3; omega
    exact ⟨avoids_deleteVal_of_gap_two_adj (m := r + 4) (by omega) hgapω
      (v := ⟨r + 2, by omega⟩) (q' := ω.symm ⟨r + 3, by omega⟩) (by dsimp; omega) hq'_ge
      (Or.inr (by omega)) ((Equiv.Perm.deleteVal_insertPosVal q ⟨r + 2, by omega⟩ π).symm ▸ hπ),
      hs1.symm ▸ hKπ, hgapω, by omega⟩

private lemma card_v3_last (r : ℕ) (K : ℕ → Prop) [DecidablePred K] :
    ((exceptionalPop14.avoidFinset (r + 4)).filter fun ω : Equiv.Perm (Fin (r + 4)) ↦
      K (ω.symm ⟨r + 3, by omega⟩).val ∧
        (ω.symm ⟨r + 2, by omega⟩).val + 2 = (ω.symm ⟨r + 3, by omega⟩).val ∧
        (ω.symm ⟨r + 1, by omega⟩).val = r + 3).card =
    ((exceptionalPop14.avoidFinset (r + 3)).filter fun π : Equiv.Perm (Fin (r + 3)) ↦
      K (π.symm ⟨r + 2, by omega⟩).val ∧
        (π.symm ⟨r + 1, by omega⟩).val + 2 = (π.symm ⟨r + 2, by omega⟩).val).card := by
  refine card_filter_deleteVal_eq ⟨r + 1, by omega⟩ _ _ (fun _ ↦ Fin.last (r + 3))
    (fun ω _ ⟨hKω, hgap, hlast⟩ ↦ ?_) (fun π hπ ⟨hKπ, hgapπ⟩ ↦ ?_)
  · have hs2 := deleteVal_symm_val_of_succAbove ω (a := r + 1) (b := r + 1) (c := r + 2)
      (by omega) (by omega) (by omega) (by split_ifs <;> omega)
    have hs1 := deleteVal_symm_val_of_succAbove ω (a := r + 1) (b := r + 2) (c := r + 3)
      (by omega) (by omega) (by omega) (by split_ifs <;> omega)
    have := ((ω.deleteVal ⟨r + 1, by omega⟩).symm ⟨r + 1, by omega⟩).isLt
    have := ((ω.deleteVal ⟨r + 1, by omega⟩).symm ⟨r + 2, by omega⟩).isLt
    have hk2 : ((ω.deleteVal ⟨r + 1, by omega⟩).symm ⟨r + 1, by omega⟩).val =
        (ω.symm ⟨r + 2, by omega⟩).val := by split_ifs at hs2 <;> omega
    have hk1 : ((ω.deleteVal ⟨r + 1, by omega⟩).symm ⟨r + 2, by omega⟩).val =
        (ω.symm ⟨r + 3, by omega⟩).val := by split_ifs at hs1 <;> omega
    exact ⟨⟨by rwa [hk1], by omega⟩, Fin.ext hlast⟩
  · set ω := Equiv.Perm.insertPosVal (Fin.last (r + 3)) ⟨r + 1, by omega⟩ π
    have hs3 : ω.symm ⟨r + 1, by omega⟩ = Fin.last (r + 3) :=
      Equiv.Perm.insertPosVal_symm_self (Fin.last (r + 3)) ⟨r + 1, by omega⟩ π
    have hlast_val : (Fin.last (r + 3)).val = r + 3 := rfl
    have := (π.symm ⟨r + 1, by omega⟩).isLt; have := (π.symm ⟨r + 2, by omega⟩).isLt
    have hs2 : (ω.symm ⟨r + 2, by omega⟩).val = (π.symm ⟨r + 1, by omega⟩).val := by
      have h := insertPosVal_symm_val_of_succAbove (Fin.last (r + 3)) π
        (a := r + 1) (b := r + 1) (c := r + 2) (by omega) (by omega) (by omega)
        (by split_ifs <;> omega)
      rw [hlast_val] at h; split_ifs at h; omega
    have hs1 : (ω.symm ⟨r + 3, by omega⟩).val = (π.symm ⟨r + 2, by omega⟩).val := by
      have h := insertPosVal_symm_val_of_succAbove (Fin.last (r + 3)) π
        (a := r + 1) (b := r + 2) (c := r + 3) (by omega) (by omega) (by omega)
        (by split_ifs <;> omega)
      rw [hlast_val] at h; split_ifs at h; omega
    have hgapω : (ω.symm ⟨r + 2, by omega⟩).val + 2 = (ω.symm ⟨r + 3, by omega⟩).val := by omega
    exact ⟨avoids_deleteVal_v3_last_of_gap_two (m := r + 3) (by omega) hgapω hs3
      ((Equiv.Perm.deleteVal_insertPosVal (Fin.last (r + 3)) ⟨r + 1, by omega⟩ π).symm ▸ hπ),
      hs1.symm ▸ hKπ, hgapω, (congrArg Fin.val hs3 : (ω.symm ⟨r + 1, by omega⟩).val = r + 3)⟩

private lemma card_v3_add_one (r : ℕ) :
    ((exceptionalPop14.avoidFinset (r + 5)).filter fun ω : Equiv.Perm (Fin (r + 5)) ↦
      (ω.symm ⟨r + 4, by omega⟩).val < r + 3 ∧
        (ω.symm ⟨r + 3, by omega⟩).val + 2 = (ω.symm ⟨r + 4, by omega⟩).val ∧
        (ω.symm ⟨r + 2, by omega⟩).val = (ω.symm ⟨r + 4, by omega⟩).val + 1).card =
      exceptionalCombD (r + 4) + exceptionalCombE (r + 4) := by
  rw [← card_de_filter_eq (n := r + 4) (by omega)]
  change _ = ((exceptionalPop14.avoidFinset (r + 4)).filter fun π : Equiv.Perm (Fin (r + 4)) ↦
    (π.symm ⟨r + 3, by omega⟩).val < r + 3 ∧
      (π.symm ⟨r + 2, by omega⟩).val + 2 = (π.symm ⟨r + 3, by omega⟩).val).card
  refine card_filter_deleteVal_eq ⟨r + 2, by omega⟩ _ _
    (fun π ↦ ⟨min ((π.symm ⟨r + 3, by omega⟩).val + 1) (r + 4), by omega⟩)
    (fun ω _ ⟨hlt, hgap, hj⟩ ↦ ?_) (fun π hπ ⟨hlt, hgap⟩ ↦ ?_)
  · have hs2 := deleteVal_symm_val_of_succAbove ω (a := r + 2) (b := r + 2) (c := r + 3)
      (by omega) (by omega) (by omega) (by split_ifs <;> omega)
    have hs1 := deleteVal_symm_val_of_succAbove ω (a := r + 2) (b := r + 3) (c := r + 4)
      (by omega) (by omega) (by omega) (by split_ifs <;> omega)
    have hk2 : ((ω.deleteVal ⟨r + 2, by omega⟩).symm ⟨r + 2, by omega⟩).val =
        (ω.symm ⟨r + 3, by omega⟩).val := by split_ifs at hs2 <;> omega
    have hk1 : ((ω.deleteVal ⟨r + 2, by omega⟩).symm ⟨r + 3, by omega⟩).val =
        (ω.symm ⟨r + 4, by omega⟩).val := by split_ifs at hs1 <;> omega
    exact ⟨⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
  · set q : Fin (r + 5) := ⟨min ((π.symm ⟨r + 3, by omega⟩).val + 1) (r + 4), by omega⟩
    set ω := Equiv.Perm.insertPosVal q ⟨r + 2, by omega⟩ π
    have hq : q.val = (π.symm ⟨r + 3, by omega⟩).val + 1 := by dsimp [q]; omega
    have hs3 : (ω.symm ⟨r + 2, by omega⟩).val = (π.symm ⟨r + 3, by omega⟩).val + 1 :=
      (congrArg Fin.val (Equiv.Perm.insertPosVal_symm_self q ⟨r + 2, by omega⟩ π)).trans hq
    have hs2 : (ω.symm ⟨r + 3, by omega⟩).val = (π.symm ⟨r + 2, by omega⟩).val := by
      have h := insertPosVal_symm_val_of_succAbove q π (a := r + 2) (b := r + 2) (c := r + 3)
        (by omega) (by omega) (by omega) (by split_ifs <;> omega)
      rw [hq] at h; split_ifs at h <;> omega
    have hs1 : (ω.symm ⟨r + 4, by omega⟩).val = (π.symm ⟨r + 3, by omega⟩).val := by
      have h := insertPosVal_symm_val_of_succAbove q π (a := r + 2) (b := r + 3) (c := r + 4)
        (by omega) (by omega) (by omega) (by split_ifs <;> omega)
      rw [hq] at h; split_ifs at h <;> omega
    have hgapω : (ω.symm ⟨r + 3, by omega⟩).val + 2 = (ω.symm ⟨r + 4, by omega⟩).val := by omega
    have hq'_ge : (r + 4) - 2 ≤ (ω (ω.symm ⟨r + 4, by omega⟩)).val := by
      rw [ω.apply_symm_apply]; change (r + 4) - 2 ≤ r + 4; omega
    exact ⟨avoids_deleteVal_of_gap_two_adj (m := r + 4) (by omega) hgapω
      (v := ⟨r + 2, by omega⟩) (q' := ω.symm ⟨r + 4, by omega⟩) (by dsimp; omega) hq'_ge
      (Or.inl (by omega)) ((Equiv.Perm.deleteVal_insertPosVal q ⟨r + 2, by omega⟩ π).symm ▸ hπ),
      by omega, hgapω, by omega⟩

private lemma card_consec_triple_eq (r : ℕ) (K : ℕ → Prop) [DecidablePred K]
    (hK : ∀ x, K x → x < r + 2) :
    ((exceptionalPop14.avoidFinset (r + 4)).filter fun ω : Equiv.Perm (Fin (r + 4)) ↦
      K (ω.symm ⟨r + 2, by omega⟩).val ∧
        (ω.symm ⟨r + 3, by omega⟩).val = (ω.symm ⟨r + 2, by omega⟩).val + 2 ∧
        (ω.symm ⟨r + 1, by omega⟩).val = (ω.symm ⟨r + 2, by omega⟩).val + 1).card =
    ((exceptionalPop14.avoidFinset (r + 2)).filter fun π : Equiv.Perm (Fin (r + 2)) ↦
      K (π.symm ⟨r + 1, by omega⟩).val).card := by
  have hstep1 :
      ((exceptionalPop14.avoidFinset (r + 4)).filter fun ω : Equiv.Perm (Fin (r + 4)) ↦
        K (ω.symm ⟨r + 2, by omega⟩).val ∧
          (ω.symm ⟨r + 3, by omega⟩).val = (ω.symm ⟨r + 2, by omega⟩).val + 2 ∧
          (ω.symm ⟨r + 1, by omega⟩).val = (ω.symm ⟨r + 2, by omega⟩).val + 1).card =
      ((exceptionalPop14.avoidFinset (r + 3)).filter fun ω₁ : Equiv.Perm (Fin (r + 3)) ↦
        K (ω₁.symm ⟨r + 2, by omega⟩).val ∧
          (ω₁.symm ⟨r + 1, by omega⟩).val = (ω₁.symm ⟨r + 2, by omega⟩).val + 1).card := by
    refine card_filter_deleteVal_eq ⟨r + 3, by omega⟩ _ _
      (fun ω₁ ↦ ⟨min ((ω₁.symm ⟨r + 2, by omega⟩).val + 2) (r + 3), by omega⟩)
      (fun ω _ ⟨hKω, hgap, hj⟩ ↦ ?_) (fun ω₁ hω₁ ⟨hK1, hadj1⟩ ↦ ?_)
    · have hs1 := deleteVal_symm_val_of_succAbove ω (a := r + 3) (b := r + 2) (c := r + 2)
        (by omega) (by omega) (by omega) (by split_ifs <;> omega)
      have hs2 := deleteVal_symm_val_of_succAbove ω (a := r + 3) (b := r + 1) (c := r + 1)
        (by omega) (by omega) (by omega) (by split_ifs <;> omega)
      have := hK _ hKω
      have heq1 : ((ω.deleteVal ⟨r + 3, by omega⟩).symm ⟨r + 2, by omega⟩).val =
          (ω.symm ⟨r + 2, by omega⟩).val := by split_ifs at hs1 <;> omega
      have heq2 : ((ω.deleteVal ⟨r + 3, by omega⟩).symm ⟨r + 1, by omega⟩).val =
          (ω.symm ⟨r + 1, by omega⟩).val := by split_ifs at hs2 <;> omega
      exact ⟨⟨by rwa [heq1], by omega⟩, Fin.ext (by dsimp; omega)⟩
    · have hk1_lt := hK _ hK1
      set q : Fin (r + 4) := ⟨min ((ω₁.symm ⟨r + 2, by omega⟩).val + 2) (r + 3), by omega⟩
      set ω := Equiv.Perm.insertPosVal q ⟨r + 3, by omega⟩ ω₁
      have hq : q.val = (ω₁.symm ⟨r + 2, by omega⟩).val + 2 := by dsimp [q]; omega
      have hs_top : (ω.symm ⟨r + 3, by omega⟩).val = (ω₁.symm ⟨r + 2, by omega⟩).val + 2 :=
        (congrArg Fin.val (Equiv.Perm.insertPosVal_symm_self q ⟨r + 3, by omega⟩ ω₁)).trans hq
      have hs1 : (ω.symm ⟨r + 2, by omega⟩).val = (ω₁.symm ⟨r + 2, by omega⟩).val := by
        have h := insertPosVal_symm_val_of_succAbove q ω₁ (a := r + 3) (b := r + 2) (c := r + 2)
          (by omega) (by omega) (by omega) (by split_ifs <;> omega)
        rw [hq] at h; split_ifs at h <;> omega
      have hs2 : (ω.symm ⟨r + 1, by omega⟩).val = (ω₁.symm ⟨r + 1, by omega⟩).val := by
        have h := insertPosVal_symm_val_of_succAbove q ω₁ (a := r + 3) (b := r + 1) (c := r + 1)
          (by omega) (by omega) (by omega) (by split_ifs <;> omega)
        rw [hq] at h; split_ifs at h <;> omega
      have hgapω : (ω.symm ⟨r + 2, by omega⟩).val + 2 = (ω.symm ⟨r + 3, by omega⟩).val := by omega
      have hq'_ge : (r + 3) - 2 ≤ (ω (ω.symm ⟨r + 1, by omega⟩)).val := by
        rw [ω.apply_symm_apply]; change (r + 3) - 2 ≤ r + 1; omega
      exact ⟨avoids_deleteVal_of_gap_two_adj (m := r + 3) (by omega) hgapω
        (v := ⟨r + 3, by omega⟩) (q' := ω.symm ⟨r + 1, by omega⟩) (by dsimp; omega) hq'_ge
        (Or.inl (by omega)) ((Equiv.Perm.deleteVal_insertPosVal q ⟨r + 3, by omega⟩ ω₁).symm ▸ hω₁),
        hs1.symm ▸ hK1, by omega, by omega⟩
  rw [hstep1]
  have hlast_eq : (Fin.last (r + 2) : Fin (r + 3)) = ⟨r + 2, by omega⟩ := rfl
  refine card_filter_deleteVal_eq (Fin.last (r + 2)) _ _
    (fun π ↦ ⟨(π.symm ⟨r + 1, by omega⟩).val, by have := (π.symm ⟨r + 1, by omega⟩).isLt; omega⟩)
    (fun ω₁ _ ⟨hK1, hadj1⟩ ↦ ?_) (fun π hπ hKπ ↦ ?_)
  · have hs := deleteVal_symm_val_of_succAbove ω₁ (a := r + 2) (b := r + 1) (c := r + 1)
      (by omega) (by omega) (by omega) (by split_ifs <;> omega)
    rw [← hlast_eq] at hs
    have hq_eq : (ω₁.symm (Fin.last (r + 2))).val = (ω₁.symm ⟨r + 2, by omega⟩).val := rfl
    have hr_eq : ((ω₁.deleteVal (Fin.last (r + 2))).symm ⟨r + 1, by omega⟩).val =
        (ω₁.symm ⟨r + 2, by omega⟩).val := by split_ifs at hs <;> omega
    exact ⟨by rwa [hr_eq], Fin.ext (by dsimp; omega)⟩
  · set q : Fin (r + 3) :=
      ⟨(π.symm ⟨r + 1, by omega⟩).val, by have := (π.symm ⟨r + 1, by omega⟩).isLt; omega⟩
    set ω := Equiv.Perm.insertPosVal q (Fin.last (r + 2)) π
    have hq_val : q.val = (π.symm ⟨r + 1, by omega⟩).val := rfl
    have hs1 : (ω.symm ⟨r + 2, by omega⟩).val = (π.symm ⟨r + 1, by omega⟩).val :=
      congrArg Fin.val (Equiv.Perm.insertPosVal_symm_self q (Fin.last (r + 2)) π)
    have hs2 : (ω.symm ⟨r + 1, by omega⟩).val = (π.symm ⟨r + 1, by omega⟩).val + 1 := by
      have h := insertPosVal_symm_val_of_succAbove q π (a := r + 2) (b := r + 1) (c := r + 1)
        (by omega) (by omega) (by omega) (by split_ifs <;> omega)
      rw [← hlast_eq, hq_val] at h; split_ifs at h <;> omega
    have hadj : (ω.symm (Fin.last (r + 2))).val + 1 = (ω.symm ⟨r + 2 - 1, by omega⟩).val := by
      change (ω.symm ⟨r + 2, by omega⟩).val + 1 = (ω.symm ⟨r + 1, by omega⟩).val; omega
    exact ⟨avoids_deleteVal_last_of_adj (m := r + 2) (by omega) (Or.inr hadj)
      ((Equiv.Perm.deleteVal_insertPosVal q (Fin.last (r + 2)) π).symm ▸ hπ),
      hs1.symm ▸ hKπ, by omega⟩

/-- Four-case recurrence `e(n) = 3 * e(n - 1) + 2 * d(n - 1) + a(n - 2) - a(n - 3) - b(n - 2)`
for `n ≥ 5`. -/
theorem exceptionalCombE_rec {n : ℕ} (hn : 5 ≤ n) :
    exceptionalCombE n =
      3 * exceptionalCombE (n - 1) + 2 * exceptionalCombD (n - 1) +
        exceptionalPop14.avoidCount (n - 2) - exceptionalPop14.avoidCount (n - 3) -
        exceptionalCombB (n - 2) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm] at hr; subst hr
  change exceptionalCombE (r + 5) =
    3 * exceptionalCombE (r + 4) + 2 * exceptionalCombD (r + 4) +
      exceptionalPop14.avoidCount (r + 3) - exceptionalPop14.avoidCount (r + 2) -
      exceptionalCombB (r + 3)
  let E := (exceptionalPop14.avoidFinset (r + 5)).filter fun ω : Equiv.Perm (Fin (r + 5)) ↦
    (ω.symm ⟨r + 4, by omega⟩).val < r + 3 ∧
      (ω.symm ⟨r + 3, by omega⟩).val + 2 = (ω.symm ⟨r + 4, by omega⟩).val
  have hE_card : exceptionalCombE (r + 5) = E.card := by
    rw [exceptionalCombE_def, dite_eq_left (by omega)]; congr 1; ext ω
    simp only [E, Finset.mem_filter]
    exact and_congr_right fun _ ↦ mem_e_iff_symm (n := r + 5) (by omega) ω
  have hpart : ∀ ω ∈ E,
      (ω.symm ⟨r + 2, by omega⟩).val + 3 = (ω.symm ⟨r + 4, by omega⟩).val ∨
        (ω.symm ⟨r + 2, by omega⟩).val + 1 = (ω.symm ⟨r + 4, by omega⟩).val ∨
        (ω.symm ⟨r + 2, by omega⟩).val = (ω.symm ⟨r + 4, by omega⟩).val + 1 ∨
        (ω.symm ⟨r + 2, by omega⟩).val = r + 4 := by
    intro ω hω; simp only [E, Finset.mem_filter, mem_avoidFinset] at hω
    obtain ⟨hav, hlt, hgap⟩ := hω; have := (ω.symm ⟨r + 2, by omega⟩).isLt
    have hne1 : (ω.symm ⟨r + 2, by omega⟩).val ≠ (ω.symm ⟨r + 4, by omega⟩).val :=
      Fin.val_ne_of_ne (ω.symm.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
    have hne2 : (ω.symm ⟨r + 2, by omega⟩).val ≠ (ω.symm ⟨r + 3, by omega⟩).val :=
      Fin.val_ne_of_ne (ω.symm.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
    have hn_lo : ¬ (ω.symm ⟨r + 2, by omega⟩).val + 4 ≤ (ω.symm ⟨r + 4, by omega⟩).val := fun h ↦
      not_avoids_of_j_lt_sub_three (n := r + 5) (by omega) hav hgap
        (by change (ω.symm ⟨r + 4, by omega⟩).val < r + 4; omega) h
    have hn_mid : ¬ ((ω.symm ⟨r + 4, by omega⟩).val + 2 ≤ (ω.symm ⟨r + 2, by omega⟩).val ∧
        (ω.symm ⟨r + 2, by omega⟩).val < r + 4) := fun ⟨h1, h2⟩ ↦
      not_avoids_of_j_between (n := r + 5) (by omega) hav hgap h1 h2
    omega
  have hs1 := (Finset.card_filter_add_card_filter_not (s := E)
    (fun ω ↦ (ω.symm ⟨r + 2, by omega⟩).val + 3 = (ω.symm ⟨r + 4, by omega⟩).val)).symm
  let E₁ := E.filter fun ω ↦ ¬ (ω.symm ⟨r + 2, by omega⟩).val + 3 = (ω.symm ⟨r + 4, by omega⟩).val
  have hs2 := (Finset.card_filter_add_card_filter_not (s := E₁)
    (fun ω ↦ (ω.symm ⟨r + 2, by omega⟩).val + 1 = (ω.symm ⟨r + 4, by omega⟩).val)).symm
  let E₂ := E₁.filter fun ω ↦ ¬ (ω.symm ⟨r + 2, by omega⟩).val + 1 = (ω.symm ⟨r + 4, by omega⟩).val
  have hs3 := (Finset.card_filter_add_card_filter_not (s := E₂)
    (fun ω ↦ (ω.symm ⟨r + 2, by omega⟩).val = (ω.symm ⟨r + 4, by omega⟩).val + 1)).symm
  have hc1 : (E.filter fun ω ↦
      (ω.symm ⟨r + 2, by omega⟩).val + 3 = (ω.symm ⟨r + 4, by omega⟩).val).card =
      exceptionalCombE (r + 4) := by
    have h := card_v3_sub_three r (fun x ↦ x < r + 3) (fun _ hx ↦ by omega)
    have hlhs : (E.filter fun ω ↦
        (ω.symm ⟨r + 2, by omega⟩).val + 3 = (ω.symm ⟨r + 4, by omega⟩).val).card =
        ((exceptionalPop14.avoidFinset (r + 5)).filter fun ω : Equiv.Perm (Fin (r + 5)) ↦
          (ω.symm ⟨r + 4, by omega⟩).val < r + 3 ∧
            (ω.symm ⟨r + 3, by omega⟩).val + 2 = (ω.symm ⟨r + 4, by omega⟩).val ∧
            (ω.symm ⟨r + 2, by omega⟩).val + 3 = (ω.symm ⟨r + 4, by omega⟩).val).card := by
      congr 1; ext ω; simp only [E, Finset.mem_filter]; tauto
    rw [hlhs, h]
    rcases r with _ | s
    · rw [exceptionalCombE_of_lt_five (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _ ⟨_, _⟩; omega
    · rw [exceptionalCombE_def, dite_eq_left (by omega)]; congr 1; ext π
      simp only [Finset.mem_filter, mem_e_iff_symm (n := s + 1 + 4) (by omega) π]
      refine and_congr_right fun _ ↦ and_congr ?_ ?_
      · change (π.symm ⟨s + 1 + 3, by omega⟩).val + 1 < s + 1 + 3 ↔
          (π.symm ⟨s + 1 + 3, by omega⟩).val < s + 1 + 2
        omega
      · rfl
  have hc2 : (E₁.filter fun ω ↦
      (ω.symm ⟨r + 2, by omega⟩).val + 1 = (ω.symm ⟨r + 4, by omega⟩).val).card =
      exceptionalCombF (r + 3) - exceptionalCombB (r + 3) := by
    have h := card_consec_triple_eq (r + 1) (fun x ↦ x < r + 1) (fun _ hx ↦ by omega)
    change ((exceptionalPop14.avoidFinset (r + 5)).filter fun ω : Equiv.Perm (Fin (r + 5)) ↦
        (ω.symm ⟨r + 3, by omega⟩).val < r + 1 ∧
          (ω.symm ⟨r + 4, by omega⟩).val = (ω.symm ⟨r + 3, by omega⟩).val + 2 ∧
          (ω.symm ⟨r + 2, by omega⟩).val = (ω.symm ⟨r + 3, by omega⟩).val + 1).card =
      ((exceptionalPop14.avoidFinset (r + 3)).filter fun π : Equiv.Perm (Fin (r + 3)) ↦
        (π.symm ⟨r + 2, by omega⟩).val < r + 1).card at h
    have hlhs : (E₁.filter fun ω ↦
        (ω.symm ⟨r + 2, by omega⟩).val + 1 = (ω.symm ⟨r + 4, by omega⟩).val).card =
        ((exceptionalPop14.avoidFinset (r + 3)).filter fun π : Equiv.Perm (Fin (r + 3)) ↦
          (π.symm ⟨r + 2, by omega⟩).val < r + 1).card := by
      rw [← h]; congr 1; ext ω; simp only [E₁, E, Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨hav, hlt, hgap⟩, _⟩, hj⟩ ↦ ⟨hav, by omega, by omega, by omega⟩,
        fun ⟨hav, hk, hgap, hj⟩ ↦ ⟨⟨⟨hav, by omega, by omega⟩, by omega⟩, by omega⟩⟩
    rw [hlhs, exceptionalCombF_def, dite_eq_left (by omega), exceptionalCombB_def,
      dite_eq_left (by omega)]
    let Fset := (exceptionalPop14.avoidFinset (r + 3)).filter fun π : Equiv.Perm (Fin (r + 3)) ↦
      π ⟨r + 2, by omega⟩ ≠ ⟨r + 2, by omega⟩
    have hsplitF := (Finset.card_filter_add_card_filter_not
      (s := Fset) (fun π ↦ π ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩)).symm
    have hFB : (Fset.filter fun π ↦ π ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩) =
        ((exceptionalPop14.avoidFinset (r + 3)).filter fun π ↦
          π ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩) := by
      ext π; simp only [Fset, Finset.mem_filter]
      refine ⟨fun ⟨⟨hav, _⟩, hb⟩ ↦ ⟨hav, hb⟩, fun ⟨hav, hb⟩ ↦ ⟨⟨hav, fun heq ↦ ?_⟩, hb⟩⟩
      have : r + 1 = r + 2 := congrArg Fin.val (π.injective (hb.trans heq.symm)); omega
    have hFrem : (Fset.filter fun π ↦ ¬ π ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩) =
        ((exceptionalPop14.avoidFinset (r + 3)).filter fun π ↦
          (π.symm ⟨r + 2, by omega⟩).val < r + 1) := by
      ext π; simp only [Fset, Finset.mem_filter]
      refine ⟨fun ⟨⟨hav, hne1⟩, hne2⟩ ↦ ⟨hav, ?_⟩, fun ⟨hav, hlt⟩ ↦ ⟨⟨hav, ?_⟩, ?_⟩⟩
      · have := (π.symm ⟨r + 2, by omega⟩).isLt
        have h1 : (π.symm ⟨r + 2, by omega⟩).val ≠ r + 2 := Fin.val_ne_of_ne
          (fun (h : π.symm ⟨r + 2, by omega⟩ = ⟨r + 2, by omega⟩) ↦
            hne1 (π.symm_apply_eq.mp h).symm)
        have h2 : (π.symm ⟨r + 2, by omega⟩).val ≠ r + 1 := Fin.val_ne_of_ne
          (fun (h : π.symm ⟨r + 2, by omega⟩ = ⟨r + 1, by omega⟩) ↦
            hne2 (π.symm_apply_eq.mp h).symm)
        omega
      · intro heq
        have : (π.symm ⟨r + 2, by omega⟩).val = r + 2 :=
          congrArg Fin.val (π.symm_apply_eq.mpr heq.symm)
        omega
      · intro heq
        have : (π.symm ⟨r + 2, by omega⟩).val = r + 1 :=
          congrArg Fin.val (π.symm_apply_eq.mpr heq.symm)
        omega
    have hB_eq : ((exceptionalPop14.avoidFinset (r + 3)).filter fun π : Equiv.Perm (Fin (r + 3)) ↦
        π ⟨r + 3 - 2, by omega⟩ = ⟨r + 3 - 1, by omega⟩) =
      ((exceptionalPop14.avoidFinset (r + 3)).filter fun π : Equiv.Perm (Fin (r + 3)) ↦
        π ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩) := rfl
    change ((exceptionalPop14.avoidFinset (r + 3)).filter _).card = Fset.card - _
    rw [hB_eq, ← hFrem]; rw [hFB] at hsplitF; omega
  have hc3 : (E₂.filter fun ω ↦
      (ω.symm ⟨r + 2, by omega⟩).val = (ω.symm ⟨r + 4, by omega⟩).val + 1).card =
      exceptionalCombD (r + 4) + exceptionalCombE (r + 4) := by
    rw [← card_v3_add_one r]; congr 1; ext ω; simp only [E₂, E₁, E, Finset.mem_filter]
    exact ⟨fun ⟨⟨⟨⟨hav, hlt, hgap⟩, _⟩, _⟩, hj⟩ ↦ ⟨hav, hlt, hgap, hj⟩,
      fun ⟨hav, hlt, hgap, hj⟩ ↦ ⟨⟨⟨⟨hav, hlt, hgap⟩, by omega⟩, by omega⟩, hj⟩⟩
  have hc4 : (E₂.filter fun ω ↦
      ¬ (ω.symm ⟨r + 2, by omega⟩).val = (ω.symm ⟨r + 4, by omega⟩).val + 1).card =
      exceptionalCombD (r + 4) + exceptionalCombE (r + 4) := by
    have hde := card_de_filter_eq (n := r + 4) (by omega)
    change ((exceptionalPop14.avoidFinset (r + 4)).filter fun π : Equiv.Perm (Fin (r + 4)) ↦
      (π.symm ⟨r + 3, by omega⟩).val < r + 3 ∧
        (π.symm ⟨r + 2, by omega⟩).val + 2 = (π.symm ⟨r + 3, by omega⟩).val).card = _ at hde
    have hlast := card_v3_last (r + 1) (fun x ↦ x < r + 3)
    change ((exceptionalPop14.avoidFinset (r + 5)).filter fun ω : Equiv.Perm (Fin (r + 5)) ↦
        (ω.symm ⟨r + 4, by omega⟩).val < r + 3 ∧
          (ω.symm ⟨r + 3, by omega⟩).val + 2 = (ω.symm ⟨r + 4, by omega⟩).val ∧
          (ω.symm ⟨r + 2, by omega⟩).val = r + 4).card =
      ((exceptionalPop14.avoidFinset (r + 4)).filter fun π : Equiv.Perm (Fin (r + 4)) ↦
        (π.symm ⟨r + 3, by omega⟩).val < r + 3 ∧
          (π.symm ⟨r + 2, by omega⟩).val + 2 = (π.symm ⟨r + 3, by omega⟩).val).card at hlast
    rw [← hde, ← hlast]; congr 1; ext ω; simp only [E₂, E₁, E, Finset.mem_filter]
    refine ⟨fun ⟨⟨⟨hE, hn1⟩, hn2⟩, hn3⟩ ↦ ⟨hE.1, hE.2.1, hE.2.2, ?_⟩,
      fun ⟨hav, hlt, hgap, h4⟩ ↦ ⟨⟨⟨⟨hav, hlt, hgap⟩, by omega⟩, by omega⟩, by omega⟩⟩
    rcases hpart ω (Finset.mem_filter.mpr hE) with h | h | h | h <;> omega
  have hf_eq := exceptionalCombF_eq (n := r + 3) (by omega)
  have hle_a := avoidCount_le_succ_exceptionalPop14 (r + 2)
  have hbf := exceptionalCombB_le_exceptionalCombF (r + 3)
  rw [hE_card, hs1, hs2, hs3, hc1, hc2, hc3, hc4]
  change exceptionalPop14.avoidCount (r + 2) ≤ exceptionalPop14.avoidCount (r + 3) at hle_a
  change exceptionalCombF (r + 3) =
    exceptionalPop14.avoidCount (r + 3) - exceptionalPop14.avoidCount (r + 2) at hf_eq
  omega

/-- Three-case recurrence `d(n) = 2 * b(n - 2) + d(n - 1)` for `n ≥ 4`. -/
theorem exceptionalCombD_rec {n : ℕ} (hn : 4 ≤ n) :
    exceptionalCombD n = 2 * exceptionalCombB (n - 2) + exceptionalCombD (n - 1) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm] at hr; subst hr
  change exceptionalCombD (r + 4) = 2 * exceptionalCombB (r + 2) + exceptionalCombD (r + 3)
  let D := (exceptionalPop14.avoidFinset (r + 4)).filter fun ω : Equiv.Perm (Fin (r + 4)) ↦
    (ω.symm ⟨r + 3, by omega⟩).val = r + 2 ∧
      (ω.symm ⟨r + 2, by omega⟩).val + 2 = (ω.symm ⟨r + 3, by omega⟩).val
  have hD_card : exceptionalCombD (r + 4) = D.card := by
    rw [exceptionalCombD_def, dite_eq_left (by omega)]; congr 1; ext ω
    simp only [D, Finset.mem_filter]
    change ω ∈ _ ∧ ω ⟨r, by omega⟩ = ⟨r + 2, by omega⟩ ∧
      ω ⟨r + 2, by omega⟩ = ⟨r + 3, by omega⟩ ↔ _
    refine ⟨fun ⟨hav, h2, h1⟩ ↦ ?_,
      fun ⟨hav, h1, hgap⟩ ↦ ⟨hav, (ω.symm_apply_eq.mp (Fin.ext (by dsimp; omega))).symm,
        (ω.symm_apply_eq.mp (Fin.ext h1)).symm⟩⟩
    have hs1 : (ω.symm ⟨r + 3, by omega⟩).val = r + 2 :=
      congrArg Fin.val (ω.symm_apply_eq.mpr h1.symm)
    have hs2 : (ω.symm ⟨r + 2, by omega⟩).val = r :=
      congrArg Fin.val (ω.symm_apply_eq.mpr h2.symm)
    exact ⟨hav, hs1, by omega⟩
  have hpart : ∀ ω ∈ D, (ω.symm ⟨r + 1, by omega⟩).val + 3 = r + 2 ∨
      (ω.symm ⟨r + 1, by omega⟩).val = r + 1 ∨ (ω.symm ⟨r + 1, by omega⟩).val = r + 3 := by
    intro ω hω; simp only [D, Finset.mem_filter, mem_avoidFinset] at hω
    obtain ⟨hav, h1, hgap⟩ := hω; have := (ω.symm ⟨r + 1, by omega⟩).isLt
    have hne1 : (ω.symm ⟨r + 1, by omega⟩).val ≠ (ω.symm ⟨r + 3, by omega⟩).val :=
      Fin.val_ne_of_ne (ω.symm.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
    have hne2 : (ω.symm ⟨r + 1, by omega⟩).val ≠ (ω.symm ⟨r + 2, by omega⟩).val :=
      Fin.val_ne_of_ne (ω.symm.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
    have hn_lo : ¬ (ω.symm ⟨r + 1, by omega⟩).val + 4 ≤ (ω.symm ⟨r + 3, by omega⟩).val := fun h ↦
      not_avoids_of_j_lt_sub_three (n := r + 4) (by omega) hav hgap
        (by change (ω.symm ⟨r + 3, by omega⟩).val < r + 3; omega) h
    omega
  have hs1 := (Finset.card_filter_add_card_filter_not (s := D)
    (fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val + 3 = r + 2)).symm
  let D₁ := D.filter fun ω ↦ ¬ (ω.symm ⟨r + 1, by omega⟩).val + 3 = r + 2
  have hs2 := (Finset.card_filter_add_card_filter_not (s := D₁)
    (fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val = r + 1)).symm
  have hc1 : (D.filter fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val + 3 = r + 2).card =
      exceptionalCombD (r + 3) := by
    rcases r with _ | s
    · rw [exceptionalCombD_of_lt_four (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _ hj; omega
    · have hD1 : exceptionalCombD (s + 4) =
          ((exceptionalPop14.avoidFinset (s + 4)).filter fun π : Equiv.Perm (Fin (s + 4)) ↦
            ((π.symm ⟨s + 3, by omega⟩).val + 1 = s + 3) ∧
              (π.symm ⟨s + 2, by omega⟩).val + 2 = (π.symm ⟨s + 3, by omega⟩).val).card := by
        rw [exceptionalCombD_def, dite_eq_left (by omega)]; congr 1; ext π
        simp only [Finset.mem_filter]
        change π ∈ _ ∧ π ⟨s, by omega⟩ = ⟨s + 2, by omega⟩ ∧
          π ⟨s + 2, by omega⟩ = ⟨s + 3, by omega⟩ ↔ _
        refine ⟨fun ⟨hav, h2, h1⟩ ↦ ?_,
          fun ⟨hav, h1, hgap⟩ ↦ ⟨hav, (π.symm_apply_eq.mp (Fin.ext (by dsimp; omega))).symm,
            (π.symm_apply_eq.mp (Fin.ext (by dsimp; omega))).symm⟩⟩
        have hs1' : (π.symm ⟨s + 3, by omega⟩).val = s + 2 :=
          congrArg Fin.val (π.symm_apply_eq.mpr h1.symm)
        have hs2' : (π.symm ⟨s + 2, by omega⟩).val = s :=
          congrArg Fin.val (π.symm_apply_eq.mpr h2.symm)
        exact ⟨hav, by omega, by omega⟩
      change _ = exceptionalCombD (s + 4)
      rw [hD1, ← card_v3_sub_three s (fun x ↦ x = s + 3) (fun _ hx ↦ by omega)]
      congr 1; ext ω; simp only [D, Finset.mem_filter]
      change (ω ∈ _ ∧ (ω.symm ⟨s + 4, by omega⟩).val = s + 3 ∧
        (ω.symm ⟨s + 3, by omega⟩).val + 2 = (ω.symm ⟨s + 4, by omega⟩).val) ∧
        (ω.symm ⟨s + 2, by omega⟩).val + 3 = s + 3 ↔ _
      exact ⟨fun ⟨⟨hav, h1, hgap⟩, hj⟩ ↦ ⟨hav, h1, hgap, by omega⟩,
        fun ⟨hav, h1, hgap, hj⟩ ↦ ⟨⟨hav, h1, hgap⟩, by omega⟩⟩
  have hc2 : (D₁.filter fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val = r + 1).card =
      exceptionalCombB (r + 2) := by
    have hB1 : exceptionalCombB (r + 2) =
        ((exceptionalPop14.avoidFinset (r + 2)).filter fun π : Equiv.Perm (Fin (r + 2)) ↦
          (π.symm ⟨r + 1, by omega⟩).val = r).card := by
      rw [exceptionalCombB_def, dite_eq_left (by omega)]; congr 1; ext π
      simp only [Finset.mem_filter]; change π ∈ _ ∧ π ⟨r, by omega⟩ = ⟨r + 1, by omega⟩ ↔ _
      exact and_congr_right fun _ ↦ ⟨fun h ↦ congrArg Fin.val (π.symm_apply_eq.mpr h.symm),
        fun h ↦ (π.symm_apply_eq.mp (Fin.ext h)).symm⟩
    rw [hB1, ← card_consec_triple_eq r (fun x ↦ x = r) (fun _ hx ↦ by omega)]
    congr 1; ext ω; simp only [D₁, D, Finset.mem_filter]
    exact ⟨fun ⟨⟨⟨hav, h1, hgap⟩, _⟩, hj⟩ ↦ ⟨hav, by omega, by omega, by omega⟩,
      fun ⟨hav, hk, hgap, hj⟩ ↦ ⟨⟨⟨hav, by omega, by omega⟩, by omega⟩, by omega⟩⟩
  have hc3 : (D₁.filter fun ω ↦ ¬ (ω.symm ⟨r + 1, by omega⟩).val = r + 1).card =
      exceptionalCombB (r + 2) := by
    have hlhs : (D₁.filter fun ω ↦ ¬ (ω.symm ⟨r + 1, by omega⟩).val = r + 1).card =
        ((exceptionalPop14.avoidFinset (r + 3)).filter fun π : Equiv.Perm (Fin (r + 3)) ↦
          (π.symm ⟨r + 2, by omega⟩).val = r + 2 ∧
            (π.symm ⟨r + 1, by omega⟩).val + 2 = (π.symm ⟨r + 2, by omega⟩).val).card := by
      rw [← card_v3_last r (fun x ↦ x = r + 2)]; congr 1; ext ω
      simp only [D₁, D, Finset.mem_filter]
      refine ⟨fun ⟨⟨hD, hn1⟩, hn2⟩ ↦ ⟨hD.1, hD.2.1, hD.2.2, ?_⟩,
        fun ⟨hav, h1, hgap, hlast⟩ ↦ ⟨⟨⟨hav, h1, hgap⟩, by omega⟩, by omega⟩⟩
      rcases hpart ω (Finset.mem_filter.mpr hD) with h1 | h2 | h3 <;> omega
    rw [hlhs, exceptionalCombB_def, dite_eq_left (by omega)]
    have hlast_eq : (Fin.last (r + 2) : Fin (r + 3)) = ⟨r + 2, by omega⟩ := rfl
    refine card_filter_deleteVal_eq (Fin.last (r + 2)) _ _ (fun _ ↦ Fin.last (r + 2))
      (fun π _ ⟨h1, hgap⟩ ↦ ?_) (fun σ hσ hB ↦ ?_)
    · have hs := deleteVal_symm_val_of_succAbove π (a := r + 2) (b := r + 1) (c := r + 1)
        (by omega) (by omega) (by omega) (by split_ifs <;> omega)
      rw [← hlast_eq] at hs; have hq : (π.symm (Fin.last (r + 2))).val = r + 2 := h1
      have hr : ((π.deleteVal (Fin.last (r + 2))).symm ⟨r + 1, by omega⟩).val = r := by
        split_ifs at hs <;> omega
      exact ⟨((π.deleteVal (Fin.last (r + 2))).symm_apply_eq.mp (Fin.ext hr)).symm, Fin.ext hq⟩
    · set ω := Equiv.Perm.insertPosVal (Fin.last (r + 2)) (Fin.last (r + 2)) σ
      have hlast_val : (Fin.last (r + 2)).val = r + 2 := rfl
      have hs1_val : (ω.symm ⟨r + 2, by omega⟩).val = r + 2 :=
        congrArg Fin.val (Equiv.Perm.insertPosVal_symm_self (Fin.last (r + 2)) (Fin.last (r + 2)) σ)
      have := (σ.symm ⟨r + 1, by omega⟩).isLt
      have hs2 : (ω.symm ⟨r + 1, by omega⟩).val = (σ.symm ⟨r + 1, by omega⟩).val := by
        have hx := insertPosVal_symm_val_of_succAbove (Fin.last (r + 2)) σ
          (a := r + 2) (b := r + 1) (c := r + 1) (by omega) (by omega) (by omega)
          (by split_ifs <;> omega)
        rw [← hlast_eq, hlast_val] at hx; split_ifs at hx; omega
      have hσ_pos : (σ.symm ⟨r + 1, by omega⟩).val = r :=
        congrArg Fin.val (σ.symm_apply_eq.mpr hB.symm)
      have hself := Equiv.Perm.insertPosVal_self (Fin.last (r + 2)) (Fin.last (r + 2)) σ
      exact ⟨avoids_deleteVal_last_pos hself
        ((Equiv.Perm.deleteVal_insertPosVal (Fin.last (r + 2)) (Fin.last (r + 2)) σ).symm ▸ hσ),
        hs1_val, by omega⟩
  rw [hD_card, hs1, hs2, hc1, hc2, hc3]; ring

/-- Closed summation `d(n) = 2 * ∑ i ∈ Finset.Icc 2 (n - 2), b(i)` for every `n : ℕ`. -/
theorem exceptionalCombD_eq_two_mul_sum (n : ℕ) :
    exceptionalCombD n = 2 * ∑ i ∈ Finset.Icc 2 (n - 2), exceptionalCombB i := by
  induction n with
  | zero => simp [exceptionalCombD_of_lt_four]
  | succ m ih =>
    by_cases hm3 : 3 ≤ m
    · rw [exceptionalCombD_rec (by omega), Nat.add_sub_cancel, ih, show m + 1 - 2 = m - 1 by omega]
      have hsum := Finset.sum_Icc_succ_top (a := 2) (b := m - 2) (by omega) exceptionalCombB
      rw [show m - 2 + 1 = m - 1 by omega] at hsum; rw [hsum]; ring
    · rw [exceptionalCombD_of_lt_four (by omega), Finset.Icc_eq_empty (by omega),
        Finset.sum_empty, mul_zero]

private lemma card_b_adj_case (r t : ℕ) (p : Fin (r + 2))
    (hp : (t = r ∧ p.val = r) ∨ (t = r + 2 ∧ p.val = r + 1)) :
    ((exceptionalPop14.avoidFinset (r + 3)).filter fun ω : Equiv.Perm (Fin (r + 3)) ↦
      ω ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩ ∧ (ω.symm ⟨r + 1, by omega⟩).val = t).card =
    ((exceptionalPop14.avoidFinset (r + 2)).filter fun π : Equiv.Perm (Fin (r + 2)) ↦
      π p = ⟨r + 1, by omega⟩).card := by
  have hlast_eq : (Fin.last (r + 2) : Fin (r + 3)) = ⟨r + 2, by omega⟩ := rfl
  refine card_filter_deleteVal_eq (Fin.last (r + 2)) _ _ (fun _ ↦ ⟨r + 1, by omega⟩)
    (fun ω _ ⟨hb, hj⟩ ↦ ?_) (fun π hπ hbπ ↦ ?_)
  · have hs := deleteVal_symm_val_of_succAbove ω (a := r + 2) (b := r + 1) (c := r + 1)
      (by omega) (by omega) (by omega) (by split_ifs <;> omega)
    rw [← hlast_eq] at hs
    have hq : (ω.symm (Fin.last (r + 2))).val = r + 1 :=
      congrArg Fin.val (ω.symm_apply_eq.mpr hb.symm)
    have hk : ((ω.deleteVal (Fin.last (r + 2))).symm ⟨r + 1, by omega⟩).val = p.val := by
      rcases hp with ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩ <;> split_ifs at hs <;> omega
    exact ⟨((ω.deleteVal (Fin.last (r + 2))).symm_apply_eq.mp (Fin.ext hk)).symm, Fin.ext hq⟩
  · set ω := Equiv.Perm.insertPosVal ⟨r + 1, by omega⟩ (Fin.last (r + 2)) π
    have hs_top : (ω.symm (Fin.last (r + 2))).val = r + 1 :=
      congrArg Fin.val (Equiv.Perm.insertPosVal_symm_self ⟨r + 1, by omega⟩ (Fin.last (r + 2)) π)
    have hπ_pos : (π.symm ⟨r + 1, by omega⟩).val = p.val :=
      congrArg Fin.val (π.symm_apply_eq.mpr hbπ.symm)
    have hs2_eq : (ω.symm ⟨r + 1, by omega⟩).val = t := by
      have hx := insertPosVal_symm_val_of_succAbove ⟨r + 1, by omega⟩ π
        (a := r + 2) (b := r + 1) (c := r + 1) (by omega) (by omega) (by omega)
        (by split_ifs <;> omega)
      rw [← hlast_eq] at hx
      change (ω.symm ⟨r + 1, by omega⟩).val =
        if (π.symm ⟨r + 1, by omega⟩).val < r + 1 then (π.symm ⟨r + 1, by omega⟩).val
        else (π.symm ⟨r + 1, by omega⟩).val + 1 at hx
      rcases hp with ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩
      · rw [ite_eq_left_iff.mpr fun _ ↦ by omega] at hx; omega
      · rw [ite_eq_right_iff.mpr fun _ ↦ by omega] at hx; omega
    have hadj : (ω.symm ⟨r + 2 - 1, by omega⟩).val + 1 = (ω.symm (Fin.last (r + 2))).val ∨
        (ω.symm (Fin.last (r + 2))).val + 1 = (ω.symm ⟨r + 2 - 1, by omega⟩).val := by
      change (ω.symm ⟨r + 1, by omega⟩).val + 1 = (ω.symm (Fin.last (r + 2))).val ∨
        (ω.symm (Fin.last (r + 2))).val + 1 = (ω.symm ⟨r + 1, by omega⟩).val
      omega
    exact ⟨avoids_deleteVal_last_of_adj (m := r + 2) (by omega) hadj
      ((Equiv.Perm.deleteVal_insertPosVal ⟨r + 1, by omega⟩ (Fin.last (r + 2)) π).symm ▸ hπ),
      Equiv.Perm.insertPosVal_self ⟨r + 1, by omega⟩ (Fin.last (r + 2)) π, hs2_eq⟩

/-- Three-case identity `b(n) = a(n - 2) + b(n - 1) + d(n)` for `n ≥ 3`. -/
theorem exceptionalCombB_eq_add_exceptionalCombD {n : ℕ} (hn : 3 ≤ n) :
    exceptionalCombB n =
      exceptionalPop14.avoidCount (n - 2) + exceptionalCombB (n - 1) + exceptionalCombD n := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm] at hr; subst hr
  change exceptionalCombB (r + 3) =
    exceptionalPop14.avoidCount (r + 1) + exceptionalCombB (r + 2) + exceptionalCombD (r + 3)
  let B := (exceptionalPop14.avoidFinset (r + 3)).filter fun ω : Equiv.Perm (Fin (r + 3)) ↦
    ω ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩
  have hB_card : exceptionalCombB (r + 3) = B.card := by
    rw [exceptionalCombB_def, dite_eq_left (by omega)]; rfl
  have hpart : ∀ ω ∈ B, (ω.symm ⟨r + 1, by omega⟩).val = r + 2 ∨
      (ω.symm ⟨r + 1, by omega⟩).val = r ∨ (ω.symm ⟨r + 1, by omega⟩).val + 3 = r + 2 := by
    intro ω hω; simp only [B, Finset.mem_filter, mem_avoidFinset] at hω
    obtain ⟨hav, hb⟩ := hω
    have hs1 : (ω.symm ⟨r + 2, by omega⟩).val = r + 1 :=
      congrArg Fin.val (ω.symm_apply_eq.mpr hb.symm)
    have := (ω.symm ⟨r + 1, by omega⟩).isLt
    have hne : (ω.symm ⟨r + 1, by omega⟩).val ≠ (ω.symm ⟨r + 2, by omega⟩).val :=
      Fin.val_ne_of_ne (ω.symm.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
    have hn_lo : ¬ (ω.symm ⟨r + 1, by omega⟩).val + 3 ≤ (ω.symm ⟨r + 2, by omega⟩).val := fun h ↦
      not_avoids_of_gap_ge_three (n := r + 3) (by omega) hav h
        (by change (ω.symm ⟨r + 2, by omega⟩).val < r + 2; omega)
    omega
  have hs1 := (Finset.card_filter_add_card_filter_not (s := B)
    (fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val = r + 2)).symm
  let B₁ := B.filter fun ω ↦ ¬ (ω.symm ⟨r + 1, by omega⟩).val = r + 2
  have hs2 := (Finset.card_filter_add_card_filter_not (s := B₁)
    (fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val = r)).symm
  have hc1 : (B.filter fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val = r + 2).card =
      exceptionalPop14.avoidCount (r + 1) := by
    have hB1_eq : (B.filter fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val = r + 2) =
        ((exceptionalPop14.avoidFinset (r + 3)).filter fun ω ↦
          ω ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩ ∧
            (ω.symm ⟨r + 1, by omega⟩).val = r + 2) := by
      ext ω; simp only [B, Finset.mem_filter, and_assoc]
    rw [← card_avoidFinset_last_eq (r + 1), hB1_eq,
      card_b_adj_case r (r + 2) (Fin.last (r + 1)) (Or.inr ⟨rfl, rfl⟩)]
    rfl
  have hc2 : (B₁.filter fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val = r).card =
      exceptionalCombB (r + 2) := by
    have hB2_eq : (B₁.filter fun ω ↦ (ω.symm ⟨r + 1, by omega⟩).val = r) =
        ((exceptionalPop14.avoidFinset (r + 3)).filter fun ω ↦
          ω ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩ ∧ (ω.symm ⟨r + 1, by omega⟩).val = r) := by
      ext ω; simp only [B₁, B, Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨hav, hb⟩, _⟩, hj⟩ ↦ ⟨hav, hb, hj⟩,
        fun ⟨hav, hb, hj⟩ ↦ ⟨⟨⟨hav, hb⟩, by omega⟩, hj⟩⟩
    rw [exceptionalCombB_def, dite_eq_left (by omega), hB2_eq,
      card_b_adj_case r r ⟨r, by omega⟩ (Or.inl ⟨rfl, rfl⟩)]
    rfl
  have hc3 : (B₁.filter fun ω ↦ ¬ (ω.symm ⟨r + 1, by omega⟩).val = r).card =
      exceptionalCombD (r + 3) := by
    rcases r with _ | s
    · rw [exceptionalCombD_of_lt_four (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ω hω hn2; simp only [B₁, Finset.mem_filter] at hω
      rcases hpart ω hω.1 with h | h | h <;> omega
    · rw [exceptionalCombD_def, dite_eq_left (by omega)]; congr 1; ext ω
      simp only [B₁, B, Finset.mem_filter]
      change ((ω ∈ _ ∧ ω ⟨s + 2, by omega⟩ = ⟨s + 3, by omega⟩) ∧
        ¬ (ω.symm ⟨s + 2, by omega⟩).val = s + 3) ∧ ¬ (ω.symm ⟨s + 2, by omega⟩).val = s + 1 ↔
        ω ∈ _ ∧ ω ⟨s, by omega⟩ = ⟨s + 2, by omega⟩ ∧ ω ⟨s + 2, by omega⟩ = ⟨s + 3, by omega⟩
      refine ⟨fun ⟨⟨hB, hn1⟩, hn2⟩ ↦ ⟨hB.1, ?_, hB.2⟩, fun ⟨hav, hd2, hd1⟩ ↦ ?_⟩
      · have hp := hpart ω (Finset.mem_filter.mpr hB)
        change (ω.symm ⟨s + 2, by omega⟩).val = s + 3 ∨ (ω.symm ⟨s + 2, by omega⟩).val = s + 1 ∨
          (ω.symm ⟨s + 2, by omega⟩).val + 3 = s + 3 at hp
        rcases hp with h | h | h <;>
          [omega; omega; exact (ω.symm_apply_eq.mp (Fin.ext (by dsimp; omega))).symm]
      · have : (ω.symm ⟨s + 2, by omega⟩).val = s :=
          congrArg Fin.val (ω.symm_apply_eq.mpr hd2.symm)
        exact ⟨⟨⟨hav, hd1⟩, by omega⟩, by omega⟩
  rw [hB_card, hs1, hs2, hc1, hc2, hc3]; ring

/-- Summation recurrence `b(n) = a(n - 2) + b(n - 1) + 2 * ∑ i ∈ Finset.Icc 2 (n - 2), b(i)`
for `n ≥ 3`. -/
theorem exceptionalCombB_rec {n : ℕ} (hn : 3 ≤ n) :
    exceptionalCombB n =
      exceptionalPop14.avoidCount (n - 2) + exceptionalCombB (n - 1) +
        2 * ∑ i ∈ Finset.Icc 2 (n - 2), exceptionalCombB i := by
  rw [exceptionalCombB_eq_add_exceptionalCombD hn, exceptionalCombD_eq_two_mul_sum]

end SubcountRecurrences

end Papers.arxiv_2204_08936
