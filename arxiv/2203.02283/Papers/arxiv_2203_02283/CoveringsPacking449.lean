module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02283.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2203_02283.CoveringsBase
import Papers.arxiv_2203_02283.CoveringsPacking449States
import Papers.arxiv_2203_02283.CoveringsPacking449Certs
import Papers.arxiv_2203_02283.CoveringsPacking449Verify
import Papers.arxiv_2203_02283.CoveringsPacking449Case12
import Papers.arxiv_2203_02283.CoveringsPacking449Case3Base

/-!
# Combinatorial Upper Bound `T_{4,4}(9) ≤ 69` (`arXiv:2203.02283`)

This module proves `packingNumber_4_4_9_le : packingNumber 4 4 9 ≤ 69` from the Case 1–2
refutations (`CoveringsPacking449Case12`) and Case 3 cubic-graph classification
(`CoveringsPacking449Case3Base`), normalizing each `K_{3,3}` / triangular-prism neighborhood graph
and dispatching to the `GE40` and `EQ39` Farkas certificates under standard Lean axioms.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 4. Permutations, Graph Masks, and `T_0`-Bound Verification -/

private def liftHead3Perm (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 9) where
  toFun i := if h : i.1 < 3 then ⟨(σ ⟨i.1, h⟩).1, by omega⟩ else i
  invFun i := if h : i.1 < 3 then ⟨(σ.symm ⟨i.1, h⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases h : i.1 < 3
    · have hi : (σ ⟨i.1, h⟩).1 < 3 := (σ ⟨i.1, h⟩).2
      ext; simp [h, hi]
    · simp [h]
  right_inv i := by
    by_cases h : i.1 < 3
    · have hi : (σ.symm ⟨i.1, h⟩).1 < 3 := (σ.symm ⟨i.1, h⟩).2
      ext; simp [h, hi]
    · simp [h]

private def liftTail6Perm (σ : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 9) where
  toFun i := if h : i.1 < 3 then i else ⟨(σ ⟨i.1 - 3, by omega⟩).1 + 3, by omega⟩
  invFun i := if h : i.1 < 3 then i else ⟨(σ.symm ⟨i.1 - 3, by omega⟩).1 + 3, by omega⟩
  left_inv i := by
    by_cases h : i.1 < 3
    · simp [h]
    · have hi : ¬ ((σ ⟨i.1 - 3, by omega⟩).1 + 3 < 3) := by omega
      ext; simp [h, hi]; omega
  right_inv i := by
    by_cases h : i.1 < 3
    · simp [h]
    · have hi : ¬ ((σ.symm ⟨i.1 - 3, by omega⟩).1 + 3 < 3) := by omega
      ext; simp [h, hi]; omega

private def liftSlice3Perm (offset : ℕ) (hoff : offset + 3 ≤ 6) (σ : Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin 6) where
  toFun i :=
    if h : offset ≤ i.1 ∧ i.1 < offset + 3 then
      ⟨(σ ⟨i.1 - offset, by omega⟩).1 + offset, by omega⟩
    else i
  invFun i :=
    if h : offset ≤ i.1 ∧ i.1 < offset + 3 then
      ⟨(σ.symm ⟨i.1 - offset, by omega⟩).1 + offset, by omega⟩
    else i
  left_inv i := by
    by_cases h : offset ≤ i.1 ∧ i.1 < offset + 3
    · have hi : offset ≤ (σ ⟨i.1 - offset, by omega⟩).1 + offset ∧
          (σ ⟨i.1 - offset, by omega⟩).1 + offset < offset + 3 :=
        ⟨by omega, by have := (σ ⟨i.1 - offset, by omega⟩).2; omega⟩
      ext; simp [h, hi]
    · simp [h]
  right_inv i := by
    by_cases h : offset ≤ i.1 ∧ i.1 < offset + 3
    · have hi : offset ≤ (σ.symm ⟨i.1 - offset, by omega⟩).1 + offset ∧
          (σ.symm ⟨i.1 - offset, by omega⟩).1 + offset < offset + 3 :=
        ⟨by omega, by have := (σ.symm ⟨i.1 - offset, by omega⟩).2; omega⟩
      ext; simp [h, hi]
    · simp [h]

private def swapParts6 : Equiv.Perm (Fin 6) where
  toFun u := ⟨(u.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩
  invFun u := ⟨(u.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩
  left_inv u := by ext; simp; omega
  right_inv u := by ext; simp; omega

private def diag3Perm (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 6) :=
  (liftSlice3Perm 0 (by omega) σ).trans (liftSlice3Perm 3 (by omega) σ)

private lemma liftHead3Perm_apply_ge (σ : Equiv.Perm (Fin 3)) {i : Fin 9} (hi : ¬ i.1 < 3) :
    liftHead3Perm σ i = i := by
  ext; simp [liftHead3Perm, hi]

private lemma liftHead3Perm_symm (σ : Equiv.Perm (Fin 3)) :
    (liftHead3Perm σ).symm = liftHead3Perm σ.symm := by
  ext i; rfl

private lemma liftTail6Perm_apply_lt (σ : Equiv.Perm (Fin 6)) {i : Fin 9} (hi : i.1 < 3) :
    liftTail6Perm σ i = i := by
  ext; simp [liftTail6Perm, hi]

private lemma liftTail6Perm_symm (σ : Equiv.Perm (Fin 6)) :
    (liftTail6Perm σ).symm = liftTail6Perm σ.symm := by
  ext i; rfl

private lemma liftHead3Perm_apply_fin3 (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    liftHead3Perm σ ⟨k.1, by omega⟩ = ⟨(σ k).1, by omega⟩ := by
  ext; simp [liftHead3Perm, k.2]

private lemma liftTail6Perm_apply_add3 (σ : Equiv.Perm (Fin 6)) (u : Fin 6) :
    liftTail6Perm σ ⟨u.1 + 3, by omega⟩ = ⟨(σ u).1 + 3, by omega⟩ := by
  ext
  have hu : ¬ (u.1 + 3 < 3) := by omega
  simp [liftTail6Perm, hu]

private lemma liftTail6Perm_apply_ge3 (σ : Equiv.Perm (Fin 6)) {i : Fin 9} (hi : ¬ i.1 < 3) :
    liftTail6Perm σ i = ⟨(σ ⟨i.1 - 3, by omega⟩).1 + 3, by omega⟩ := by
  ext; simp [liftTail6Perm, hi]

private lemma liftTail6Perm_apply_8_eq_8 (σ : Equiv.Perm (Fin 6)) (h : σ 5 = 5) :
    liftTail6Perm σ 8 = 8 := by
  have h5 : (⟨(8 : Fin 9).1 - 3, by omega⟩ : Fin 6) = 5 := rfl
  rw [liftTail6Perm_apply_ge3 σ (by decide)]
  refine Fin.ext ?_
  dsimp only
  rw [h5, h]
  rfl

private lemma liftSlice3Perm_apply_out {offset : ℕ} (hoff : offset + 3 ≤ 6)
    (σ : Equiv.Perm (Fin 3)) {i : Fin 6} (hi : ¬ (offset ≤ i.1 ∧ i.1 < offset + 3)) :
    liftSlice3Perm offset hoff σ i = i := by
  ext; simp [liftSlice3Perm, hi]

private lemma liftSlice3Perm_0_apply_lt3 (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    liftSlice3Perm 0 (by omega) σ ⟨k.1, by omega⟩ = ⟨(σ k).1, by omega⟩ := by
  ext
  dsimp only [liftSlice3Perm, Equiv.coe_fn_mk]
  split_ifs
  · rfl
  · omega

private lemma liftSlice3Perm_0_apply_ge3 (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    liftSlice3Perm 0 (by omega) σ ⟨k.1 + 3, by omega⟩ = ⟨k.1 + 3, by omega⟩ := by
  ext
  have hk : ¬ ((0 : ℕ) ≤ k.1 + 3 ∧ k.1 + 3 < 0 + 3) := by omega
  simp only [liftSlice3Perm, Equiv.coe_fn_mk, hk, ↓reduceDIte]

private lemma liftSlice3Perm_3_apply_lt3 (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    liftSlice3Perm 3 (by omega) σ ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
  ext
  have hk : ¬ ((3 : ℕ) ≤ k.1 ∧ k.1 < 3 + 3) := by omega
  simp only [liftSlice3Perm, Equiv.coe_fn_mk, hk, ↓reduceDIte]

private lemma liftSlice3Perm_3_apply_ge3 (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    liftSlice3Perm 3 (by omega) σ ⟨k.1 + 3, by omega⟩ = ⟨(σ k).1 + 3, by omega⟩ := by
  ext
  dsimp only [liftSlice3Perm, Equiv.coe_fn_mk]
  split_ifs
  · dsimp only
    have hk' : (⟨k.1 + 3 - 3, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp; omega)
    rw [hk']
  · omega

private lemma swapParts6_apply (u : Fin 6) :
    swapParts6 u = ⟨(u.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩ := by
  rfl

private lemma diag3Perm_apply_lt3 (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    diag3Perm σ ⟨k.1, by omega⟩ = ⟨(σ k).1, by omega⟩ := by
  change liftSlice3Perm 3 (by omega) σ (liftSlice3Perm 0 (by omega) σ ⟨k.1, by omega⟩) = _
  rw [liftSlice3Perm_0_apply_lt3, liftSlice3Perm_3_apply_lt3]

private lemma diag3Perm_apply_ge3 (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    diag3Perm σ ⟨k.1 + 3, by omega⟩ = ⟨(σ k).1 + 3, by omega⟩ := by
  change liftSlice3Perm 3 (by omega) σ (liftSlice3Perm 0 (by omega) σ ⟨k.1 + 3, by omega⟩) = _
  rw [liftSlice3Perm_0_apply_ge3, liftSlice3Perm_3_apply_ge3]

private lemma swapParts6_adjK33 (u v : Fin 6) :
    adjK33 (swapParts6 u) (swapParts6 v) = adjK33 u v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma liftSlice0_adjK33 (σ : Equiv.Perm (Fin 3)) (u v : Fin 6) :
    adjK33 (liftSlice3Perm 0 (by omega) σ u) (liftSlice3Perm 0 (by omega) σ v) = adjK33 u v := by
  have hlt : ∀ w : Fin 6, (liftSlice3Perm 0 (by omega) σ w).1 < 3 ↔ w.1 < 3 := fun w ↦ by
    by_cases hw : w.1 < 3
    · have hw' : w = ⟨(⟨w.1, hw⟩ : Fin 3).1, by omega⟩ := Fin.ext rfl
      rw [hw', liftSlice3Perm_0_apply_lt3]
      exact ⟨fun _ ↦ hw, fun _ ↦ (σ ⟨w.1, hw⟩).2⟩
    · rw [liftSlice3Perm_apply_out (by omega) σ (by omega)]
  simp only [adjK33_eq, ← Nat.not_lt]
  simp_rw [hlt]

private lemma liftSlice3_adjK33 (σ : Equiv.Perm (Fin 3)) (u v : Fin 6) :
    adjK33 (liftSlice3Perm 3 (by omega) σ u) (liftSlice3Perm 3 (by omega) σ v) = adjK33 u v := by
  have hlt : ∀ w : Fin 6, (liftSlice3Perm 3 (by omega) σ w).1 < 3 ↔ w.1 < 3 := fun w ↦ by
    by_cases hw : w.1 < 3
    · rw [liftSlice3Perm_apply_out (by omega) σ (by omega)]
    · have hw' : w = ⟨(⟨w.1 - 3, by omega⟩ : Fin 3).1 + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hw', liftSlice3Perm_3_apply_ge3]
      constructor <;> intro h <;> dsimp only at h ⊢ <;> omega
  simp only [adjK33_eq, ← Nat.not_lt]
  simp_rw [hlt]

private lemma swap34_adjK33 (u v : Fin 6) :
    adjK33 (Equiv.swap (3 : Fin 6) 4 u) (Equiv.swap (3 : Fin 6) 4 v) = adjK33 u v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma swapParts6_adjPrism (u v : Fin 6) :
    adjPrism (swapParts6 u) (swapParts6 v) = adjPrism u v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma diag3Perm_adjPrism (σ : Equiv.Perm (Fin 3)) (u v : Fin 6) :
    adjPrism (diag3Perm σ u) (diag3Perm σ v) = adjPrism u v := by
  have hbne : (diag3Perm σ u != diag3Perm σ v) = (u != v) := by
    simp [bne, (diag3Perm σ).injective.eq_iff]
  have hlt : ∀ w : Fin 6, (diag3Perm σ w).1 < 3 ↔ w.1 < 3 := fun w ↦ by
    by_cases hw : w.1 < 3
    · have hw' : w = ⟨(⟨w.1, hw⟩ : Fin 3).1, by omega⟩ := Fin.ext rfl
      rw [hw', diag3Perm_apply_lt3]
      exact ⟨fun _ ↦ hw, fun _ ↦ (σ ⟨w.1, hw⟩).2⟩
    · have hw' : w = ⟨(⟨w.1 - 3, by omega⟩ : Fin 3).1 + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hw', diag3Perm_apply_ge3]
      constructor <;> intro h <;> dsimp only at h ⊢ <;> omega
  have hmod : ∀ w : Fin 6,
      (diag3Perm σ w).1 % 3 = (σ ⟨w.1 % 3, Nat.mod_lt _ (by omega)⟩).1 := fun w ↦ by
    by_cases hw : w.1 < 3
    · have hw' : w = ⟨(⟨w.1, hw⟩ : Fin 3).1, by omega⟩ := Fin.ext rfl
      rw [hw', diag3Perm_apply_lt3]
      dsimp only
      have hwm : w.1 % 3 = w.1 := Nat.mod_eq_of_lt hw
      rw [Nat.mod_eq_of_lt (σ ⟨w.1, hw⟩).2]
      congr 2; ext; exact hwm.symm
    · have hw' : w = ⟨(⟨w.1 - 3, by omega⟩ : Fin 3).1 + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hw', diag3Perm_apply_ge3]
      dsimp only
      rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt (σ ⟨w.1 - 3, by omega⟩).2]
      congr 2; ext; dsimp; omega
  have hmatch : ∀ a b : Fin 6,
      (a.1 + 3 == b.1) = (a.1 % 3 == b.1 % 3 && a.1 < 3 && !(b.1 < 3)) := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> decide
  have hside : ∀ a b : Fin 6,
      ((diag3Perm σ a).1 + 3 == (diag3Perm σ b).1) = (a.1 + 3 == b.1) := fun a b ↦ by
    rw [hmatch, hmatch, hmod a, hmod b]
    simp_rw [hlt]
    have hinj3 : ((σ ⟨a.1 % 3, Nat.mod_lt _ (by omega)⟩).1 ==
        (σ ⟨b.1 % 3, Nat.mod_lt _ (by omega)⟩).1) = (a.1 % 3 == b.1 % 3) := by
      cases heq : (a.1 % 3 == b.1 % 3)
      · rw [beq_eq_false_iff_ne] at heq ⊢
        intro h
        exact heq (congrArg Fin.val (σ.injective (Fin.ext h)))
      · rw [beq_iff_eq] at heq ⊢
        have hfin : (⟨a.1 % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) =
            ⟨b.1 % 3, Nat.mod_lt _ (by omega)⟩ := Fin.ext heq
        rw [hfin]
    rw [hinj3]
  simp only [adjPrism_eq, ← Nat.not_lt]
  rw [hbne]
  simp_rw [hlt, hside]

private def IsT0Graph (C : Multiset (Finset (Fin 9))) (adj : Fin 6 → Fin 6 → Bool) : Prop :=
  ∀ u v : Fin 6, u ≠ v →
    (insert ⟨u.1 + 3, by omega⟩ (insert ⟨v.1 + 3, by omega⟩ ({0, 1, 2} : Finset (Fin 9))) ∈ C ↔
      adj u v = true)

private lemma t0Set_map_liftHead3 (σ : Equiv.Perm (Fin 3)) (u v : Fin 6) :
    (insert ⟨u.1 + 3, by omega⟩ (insert ⟨v.1 + 3, by omega⟩
      ({0, 1, 2} : Finset (Fin 9)))).map (liftHead3Perm σ).toEmbedding =
      insert ⟨u.1 + 3, by omega⟩ (insert ⟨v.1 + 3, by omega⟩ ({0, 1, 2} : Finset (Fin 9))) := by
  have hfin3_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by
    fin_cases x <;> simp
  have hfin3 : ∀ k : Fin 3, liftHead3Perm σ ⟨k.1, by omega⟩ = 0 ∨
      liftHead3Perm σ ⟨k.1, by omega⟩ = 1 ∨ liftHead3Perm σ ⟨k.1, by omega⟩ = 2 := fun k ↦ by
    rw [liftHead3Perm_apply_fin3]
    rcases hfin3_cases (σ k) with h | h | h <;> simp [h]
  have hpre3 : ∀ k : Fin 3, σ.symm k = 0 ∨ σ.symm k = 1 ∨ σ.symm k = 2 := fun k ↦
    hfin3_cases (σ.symm k)
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · left; exact liftHead3Perm_apply_ge σ (by dsimp; omega)
    · right; left; exact liftHead3Perm_apply_ge σ (by dsimp; omega)
    · right; right; exact hfin3 0
    · right; right; exact hfin3 1
    · right; right; exact hfin3 2
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨u.1 + 3, by omega⟩, Or.inl rfl, liftHead3Perm_apply_ge σ (by dsimp; omega)⟩
    · exact ⟨⟨v.1 + 3, by omega⟩, Or.inr (Or.inl rfl),
        liftHead3Perm_apply_ge σ (by dsimp; omega)⟩
    · refine ⟨⟨(σ.symm 0).1, by omega⟩, Or.inr (Or.inr ?_), ?_⟩
      · rcases hpre3 0 with h | h | h <;> simp [h]
      · rw [liftHead3Perm_apply_fin3]; simp
    · refine ⟨⟨(σ.symm 1).1, by omega⟩, Or.inr (Or.inr ?_), ?_⟩
      · rcases hpre3 1 with h | h | h <;> simp [h]
      · rw [liftHead3Perm_apply_fin3]; simp
    · refine ⟨⟨(σ.symm 2).1, by omega⟩, Or.inr (Or.inr ?_), ?_⟩
      · rcases hpre3 2 with h | h | h <;> simp [h]
      · rw [liftHead3Perm_apply_fin3]; simp

private lemma isT0Graph_mapPacking_liftHead3 (σ : Equiv.Perm (Fin 3))
    {C : Multiset (Finset (Fin 9))} {adj : Fin 6 → Fin 6 → Bool}
    (h : IsT0Graph C adj) : IsT0Graph (mapPacking (liftHead3Perm σ) C) adj := fun u v huv ↦ by
  rw [mem_mapPacking_iff, liftHead3Perm_symm, t0Set_map_liftHead3]
  exact h u v huv

private lemma t0Set_map_liftTail6 (σ : Equiv.Perm (Fin 6)) (u v : Fin 6) :
    (insert ⟨u.1 + 3, by omega⟩ (insert ⟨v.1 + 3, by omega⟩
      ({0, 1, 2} : Finset (Fin 9)))).map (liftTail6Perm σ).toEmbedding =
      insert ⟨(σ u).1 + 3, by omega⟩
        (insert ⟨(σ v).1 + 3, by omega⟩ ({0, 1, 2} : Finset (Fin 9))) := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · left; exact liftTail6Perm_apply_add3 σ u
    · right; left; exact liftTail6Perm_apply_add3 σ v
    · right; right; left; exact liftTail6Perm_apply_lt σ (by decide)
    · right; right; right; left; exact liftTail6Perm_apply_lt σ (by decide)
    · right; right; right; right; exact liftTail6Perm_apply_lt σ (by decide)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨u.1 + 3, by omega⟩, Or.inl rfl, liftTail6Perm_apply_add3 σ u⟩
    · exact ⟨⟨v.1 + 3, by omega⟩, Or.inr (Or.inl rfl), liftTail6Perm_apply_add3 σ v⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inl rfl)), liftTail6Perm_apply_lt σ (by decide)⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inl rfl))), liftTail6Perm_apply_lt σ (by decide)⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr rfl))), liftTail6Perm_apply_lt σ (by decide)⟩

private lemma isT0Graph_mapPacking_liftTail6 (σ : Equiv.Perm (Fin 6))
    {C : Multiset (Finset (Fin 9))} {adj : Fin 6 → Fin 6 → Bool}
    (hauto : ∀ u v : Fin 6, adj (σ u) (σ v) = adj u v)
    (h : IsT0Graph C adj) :
    IsT0Graph (mapPacking (liftTail6Perm σ.symm) C) adj := fun u v huv ↦ by
  rw [mem_mapPacking_iff, liftTail6Perm_symm, Equiv.symm_symm, t0Set_map_liftTail6,
    h (σ u) (σ v) (fun heq ↦ huv (σ.injective heq)), hauto u v]

private def t0EdgeMask (u v : Fin 6) : ℕ :=
  7 ||| (1 <<< (u.1 + 3)) ||| (1 <<< (v.1 + 3))

private def checkT0Bounds (lb ub : B8 (B16 ℕ)) (adj : Fin 6 → Fin 6 → Bool) : Bool :=
  (List.finRange 126).all fun j ↦
    if (s5Mask j &&& 7) == 7 then
      (List.finRange 6).any fun u ↦ (List.finRange 6).any fun v ↦
        (u.1 < v.1) && (s5Mask j == t0EdgeMask u v) &&
          (b8Get lb j.1 == (if adj u v then 1 else 0)) &&
          (b8Get ub j.1 == (if adj u v then 1 else 0))
    else
      (b8Get lb j.1 == 0) && (b8Get ub j.1 == 1)

private lemma testBit_7 (k : ℕ) (hk : k < 9) : (7 : ℕ).testBit k = decide (k < 3) := by
  have h : (List.range 9).all (fun m ↦ (7 : ℕ).testBit m == decide (m < 3)) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk))

private lemma testBit_shiftLeft_one (m k : ℕ) : (1 <<< m).testBit k = decide (k = m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : k = m
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma maskToFinset_t0EdgeMask (u v : Fin 6) :
    maskToFinset 9 (t0EdgeMask u v) =
      insert ⟨u.1 + 3, by omega⟩ (insert ⟨v.1 + 3, by omega⟩ ({0, 1, 2} : Finset (Fin 9))) := by
  ext y
  rw [mem_maskToFinset]
  simp only [t0EdgeMask, Nat.testBit_or, testBit_7 y.1 y.2, testBit_shiftLeft_one,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have hy9 := y.2
  have hu := u.2
  have hv := v.2
  by_cases hy3 : y.1 < 3 <;> by_cases hyu : y.1 = u.1 + 3 <;> by_cases hyv : y.1 = v.1 + 3 <;>
    simp [hy3, hyu, hyv] <;> omega

private lemma t0Bounds_of_isT0Graph {C : Multiset (Finset (Fin 9))}
    {lb ub : B8 (B16 ℕ)} {adj : Fin 6 → Fin 6 → Bool}
    (hx1 : ∀ j : Fin 126, xOf C j ≤ 1)
    (hgraph : IsT0Graph C adj)
    (hchk : checkT0Bounds lb ub adj = true) :
    (∀ j : Fin 126, b8Get lb j.1 ≤ xOf C j) ∧
    (∀ j : Fin 126, xOf C j ≤ b8Get ub j.1) := by
  have hall := List.all_eq_true.mp hchk
  constructor <;> intro j
  · have hj := hall j (List.mem_finRange j)
    split_ifs at hj with hm
    · rw [List.any_eq_true] at hj
      rcases hj with ⟨u, _, hj⟩
      rw [List.any_eq_true] at hj
      rcases hj with ⟨v, _, hj⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
      rcases hj with ⟨⟨⟨huv, hmask⟩, hlb⟩, _⟩
      have hne : u ≠ v := fun h ↦ by subst h; omega
      have hsj : s5Set j = insert ⟨u.1 + 3, by omega⟩
          (insert ⟨v.1 + 3, by omega⟩ ({0, 1, 2} : Finset (Fin 9))) := by
        rw [s5Set_def, hmask, maskToFinset_t0EdgeMask]
      rw [hlb]
      cases hadj : adj u v
      · simp
      · have hmem : s5Set j ∈ C := hsj ▸ (hgraph u v hne).mpr hadj
        rw [xOf_eq]; exact Multiset.count_pos.mpr hmem
    · simp only [Bool.and_eq_true, beq_iff_eq] at hj
      rw [hj.1]; exact Nat.zero_le _
  · have hj := hall j (List.mem_finRange j)
    split_ifs at hj with hm
    · rw [List.any_eq_true] at hj
      rcases hj with ⟨u, _, hj⟩
      rw [List.any_eq_true] at hj
      rcases hj with ⟨v, _, hj⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
      rcases hj with ⟨⟨⟨huv, hmask⟩, _⟩, hub⟩
      have hne : u ≠ v := fun h ↦ by subst h; omega
      have hsj : s5Set j = insert ⟨u.1 + 3, by omega⟩
          (insert ⟨v.1 + 3, by omega⟩ ({0, 1, 2} : Finset (Fin 9))) := by
        rw [s5Set_def, hmask, maskToFinset_t0EdgeMask]
      rw [hub]
      cases hadj : adj u v
      · have hnmem : s5Set j ∉ C := by
          intro hmem
          have ht := (hgraph u v hne).mp (hsj ▸ hmem)
          rw [ht] at hadj; contradiction
        rw [xOf_eq, Multiset.count_eq_zero.mpr hnmem]; simp
      · simpa using hx1 j
    · simp only [Bool.and_eq_true, beq_iff_eq] at hj
      rw [hj.2]; exact hx1 j

/-! ### 5. Case 3 Refutations (`GE40` and `EQ39`) and Main Theorem `T_{4,4}(9) ≤ 69` -/

private lemma n0X_le_sum {x : Fin 126 → ℕ} {n : ℕ} (hsum : ∑ j : Fin 126, x j = n) :
    n0X x ≤ n := by
  calc n0X x = ∑ j : Fin 126, if inN0 j then x j else 0 := rfl
    _ ≤ ∑ j : Fin 126, x j := Finset.sum_le_sum fun j _ ↦ by cases inN0 j <;> simp
    _ = n := hsum

private lemma case3_from_T0 {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) (hcard : C.card = 70) (hx1 : ∀ j : Fin 126, xOf C j ≤ 1)
    (htrip : tripleCount C ({0, 1, 2} : Finset (Fin 9)) = 9)
    (z6 : Fin 6)
    (hregime :
      (∀ v : Fin 9, degX (xOf C) v ≤ degX (xOf C) 0 ∧ 40 ≤ degX (xOf C) 0) ∨
      (degX (xOf C) ⟨z6.1 + 3, by omega⟩ = 38 ∧
        ∀ v : Fin 9, v ≠ ⟨z6.1 + 3, by omega⟩ → degX (xOf C) v = 39)) :
    False := by
  have hC' := (isPacking_iff 4 4 9 C).mp hC
  let T0 : Finset (Fin 9) := {0, 1, 2}
  have hT0_card : T0.card = 3 := by decide
  let adj : Fin 6 → Fin 6 → Prop :=
    fun u v ↦ tAdj C T0 ⟨u.1 + 3, by omega⟩ ⟨v.1 + 3, by omega⟩ = true
  have hirr : ∀ u : Fin 6, ¬ adj u u := fun u h ↦ (tAdj_iff.mp h).1 rfl
  have hsym : ∀ u v : Fin 6, adj u v → adj v u := fun _ _ h ↦ tAdj_symm h
  have hdeg3 : ∀ u : Fin 6, (Finset.univ.filter (adj u)).card = 3 := fun u ↦ by
    have hxT : (⟨u.1 + 3, by omega⟩ : Fin 9) ∉ T0 := by
      dsimp [T0]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp; omega
    have hcard_eq : (Finset.univ.filter (adj u)).card =
        (Finset.univ.filter fun y : Fin 9 ↦ tAdj C T0 ⟨u.1 + 3, by omega⟩ y = true).card := by
      refine Finset.card_bij (fun v _ ↦ ⟨v.1 + 3, by omega⟩) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      · intro v₁ _ v₂ _ heq
        ext; have := congrArg Fin.val heq; dsimp at this; omega
      · intro y hy
        rcases tAdj_iff.mp (Finset.mem_filter.mp hy).2 with ⟨_, _, hyT, _⟩
        have hy3 : 3 ≤ y.1 := by
          dsimp [T0] at hyT
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hyT
          dsimp at hyT; omega
        refine ⟨⟨y.1 - 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hy_eq : (⟨y.1 - 3 + 3, by omega⟩ : Fin 9) = y := by ext; dsimp; omega
          simpa [adj, hy_eq] using (Finset.mem_filter.mp hy).2
        · ext; dsimp; omega
    exact hcard_eq.trans (tAdj_degree_three hC hx1 hT0_card htrip hxT)
  rcases fin6_cubic_classify adj hirr hsym hdeg3 z6 with ⟨σ, hσz, hσ⟩ | ⟨σ, hσz, hσ⟩
  · let gσ : Equiv.Perm (Fin 9) := liftTail6Perm σ.symm
    let C1 := mapPacking gσ C
    have hC1 : IsPacking 4 4 9 C1 := isPacking_mapPacking gσ hC
    have hC1_5 := (isPacking_iff 4 4 9 C1).mp hC1 |>.1
    have hcard1 : C1.card = 70 := (card_mapPacking gσ C).trans hcard
    have hx1_1 : ∀ j : Fin 126, xOf C1 j ≤ 1 := xOf_mapPacking_le_one gσ hx1
    have hgraph1 : IsT0Graph C1 adjK33 := fun u v huv ↦ by
      rw [mem_mapPacking_iff]
      have hsym_g : gσ.symm = liftTail6Perm σ := by
        dsimp only [gσ]; rw [liftTail6Perm_symm, Equiv.symm_symm]
      rw [hsym_g, t0Set_map_liftTail6]
      have hne : (σ u) ≠ (σ v) := fun h ↦ huv (σ.injective h)
      have hne' : (⟨(σ u).1 + 3, by omega⟩ : Fin 9) ≠ ⟨(σ v).1 + 3, by omega⟩ := by
        intro h; exact hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      have huT : (⟨(σ u).1 + 3, by omega⟩ : Fin 9) ∉ T0 := by
        dsimp [T0]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp; omega
      have hvT : (⟨(σ v).1 + 3, by omega⟩ : Fin 9) ∉ T0 := by
        dsimp [T0]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp; omega
      constructor
      · intro hm
        exact (hσ u v).mp (tAdj_iff.mpr ⟨hne', huT, hvT, hm⟩)
      · intro hadj
        exact (tAdj_iff.mp ((hσ u v).mpr hadj)).2.2.2
    rcases hregime with hmax0 | ⟨hz38, hzrest⟩
    · have h40_0 : 40 ≤ degX (xOf C) 0 := (hmax0 0).2
      let τ12 : Equiv.Perm (Fin 3) :=
        if degX (xOf C1) 1 < degX (xOf C1) 2 then Equiv.swap 1 2 else Equiv.refl _
      let g1 := liftHead3Perm τ12
      let C2 := mapPacking g1 C1
      have hC2 : IsPacking 4 4 9 C2 := isPacking_mapPacking g1 hC1
      have hC2_5 := (isPacking_iff 4 4 9 C2).mp hC2 |>.1
      have hcard2 : C2.card = 70 := (card_mapPacking g1 C1).trans hcard1
      have hx1_2 : ∀ j : Fin 126, xOf C2 j ≤ 1 := xOf_mapPacking_le_one g1 hx1_1
      have hgraph2 : IsT0Graph C2 adjK33 := isT0Graph_mapPacking_liftHead3 τ12 hgraph1
      let dA : Fin 3 → ℕ := fun k ↦ degX (xOf C2) ⟨k.1 + 3, by omega⟩
      let dB : Fin 3 → ℕ := fun k ↦ degX (xOf C2) ⟨k.1 + 6, by omega⟩
      let τA : Equiv.Perm (Fin 3) := Tuple.sortDesc dA
      let τB : Equiv.Perm (Fin 3) := Tuple.sortDesc dB
      let τAB : Equiv.Perm (Fin 6) :=
        (liftSlice3Perm 0 (by omega) τA).trans (liftSlice3Perm 3 (by omega) τB)
      let g2 := liftTail6Perm τAB.symm
      let C3 := mapPacking g2 C2
      have hC3 : IsPacking 4 4 9 C3 := isPacking_mapPacking g2 hC2
      have hC3_5 := (isPacking_iff 4 4 9 C3).mp hC3 |>.1
      have hcard3 : C3.card = 70 := (card_mapPacking g2 C2).trans hcard2
      have hx1_3 : ∀ j : Fin 126, xOf C3 j ≤ 1 := xOf_mapPacking_le_one g2 hx1_2
      have hgraph3 : IsT0Graph C3 adjK33 :=
        isT0Graph_mapPacking_liftTail6 τAB (fun u v ↦ by
          dsimp only [τAB]
          simp_rw [Equiv.trans_apply]
          rw [liftSlice3_adjK33, liftSlice0_adjK33]) hgraph2
      let τsw : Equiv.Perm (Fin 6) :=
        if degX (xOf C3) 3 < degX (xOf C3) 6 then swapParts6 else Equiv.refl _
      let g3 := liftTail6Perm τsw.symm
      let C4 := mapPacking g3 C3
      have hC4 : IsPacking 4 4 9 C4 := isPacking_mapPacking g3 hC3
      have hC4_5 := (isPacking_iff 4 4 9 C4).mp hC4 |>.1
      have hcard4 : C4.card = 70 := (card_mapPacking g3 C3).trans hcard3
      have hx1_4 : ∀ j : Fin 126, xOf C4 j ≤ 1 := xOf_mapPacking_le_one g3 hx1_3
      have hgraph4 : IsT0Graph C4 adjK33 :=
        isT0Graph_mapPacking_liftTail6 τsw (fun u v ↦ by
          dsimp [τsw]; split_ifs with hc
          · exact swapParts6_adjK33 u v
          · rfl) hgraph3
      have hdeg0_C1 : degX (xOf C1) 0 = degX (xOf C) 0 := by
        rw [degX_mapPacking gσ hC'.1 0]
        have : gσ.symm 0 = 0 := by
          dsimp only [gσ]; rw [liftTail6Perm_symm]
          exact liftTail6Perm_apply_lt _ (by decide)
        rw [this]
      have hmax_C1 : ∀ v : Fin 9, degX (xOf C1) v ≤ degX (xOf C1) 0 := fun v ↦ by
        rw [degX_mapPacking gσ hC'.1 v, hdeg0_C1]; exact (hmax0 (gσ.symm v)).1
      have hdeg0_C2 : degX (xOf C2) 0 = degX (xOf C1) 0 := by
        rw [degX_mapPacking g1 hC1_5 0]
        have hfix0 : g1.symm 0 = 0 := by
          dsimp only [g1, τ12]; rw [liftHead3Perm_symm]
          split_ifs
          · exact (liftHead3Perm_apply_fin3 _ 0).trans (by decide)
          · exact (liftHead3Perm_apply_fin3 _ 0).trans rfl
        rw [hfix0]
      have hdeg12_C2 : degX (xOf C2) 2 ≤ degX (xOf C2) 1 := by
        rw [degX_mapPacking g1 hC1_5 2, degX_mapPacking g1 hC1_5 1]
        dsimp only [g1, τ12]; rw [liftHead3Perm_symm]
        split_ifs with hc
        · have h2 : liftHead3Perm (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 :=
            (liftHead3Perm_apply_fin3 _ 2).trans (by decide)
          have h1 : liftHead3Perm (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 :=
            (liftHead3Perm_apply_fin3 _ 1).trans (by decide)
          rw [h2, h1]; exact hc.le
        · have h2 : liftHead3Perm (Equiv.refl (Fin 3)).symm 2 = 2 :=
            (liftHead3Perm_apply_fin3 _ 2).trans rfl
          have h1 : liftHead3Perm (Equiv.refl (Fin 3)).symm 1 = 1 :=
            (liftHead3Perm_apply_fin3 _ 1).trans rfl
          rw [h2, h1]; exact Nat.not_lt.mp hc
      have hmax_C2 : ∀ v : Fin 9, degX (xOf C2) v ≤ degX (xOf C2) 0 := fun v ↦ by
        rw [degX_mapPacking g1 hC1_5 v, hdeg0_C2]; exact hmax_C1 (g1.symm v)
      have hdeg_C3_eq : ∀ k : Fin 3,
          degX (xOf C3) ⟨k.1 + 3, by omega⟩ = dA (τA k) ∧
          degX (xOf C3) ⟨k.1 + 6, by omega⟩ = dB (τB k) := fun k ↦ by
        rw [degX_mapPacking g2 hC2_5 ⟨k.1 + 3, by omega⟩,
          degX_mapPacking g2 hC2_5 ⟨k.1 + 6, by omega⟩]
        have hsA : g2.symm ⟨k.1 + 3, by omega⟩ = ⟨(τA k).1 + 3, by omega⟩ := by
          dsimp only [g2]; rw [liftTail6Perm_symm, Equiv.symm_symm]
          rw [liftTail6Perm_apply_add3 τAB ⟨k.1, by omega⟩]
          refine Fin.ext ?_
          dsimp only [τAB]; rw [Equiv.trans_apply, liftSlice3Perm_0_apply_lt3,
            liftSlice3Perm_3_apply_lt3]
        have hsB : g2.symm ⟨k.1 + 6, by omega⟩ = ⟨(τB k).1 + 6, by omega⟩ := by
          dsimp only [g2]; rw [liftTail6Perm_symm, Equiv.symm_symm]
          rw [liftTail6Perm_apply_add3 τAB ⟨k.1 + 3, by omega⟩]
          refine Fin.ext ?_
          dsimp only [τAB]; rw [Equiv.trans_apply, liftSlice3Perm_0_apply_ge3,
            liftSlice3Perm_3_apply_ge3]
        rw [hsA, hsB]; exact ⟨rfl, rfl⟩
      have hdegA_C3 : degX (xOf C3) 4 ≤ degX (xOf C3) 3 ∧ degX (xOf C3) 5 ≤ degX (xOf C3) 4 := by
        change degX (xOf C3) ⟨(1 : Fin 3).1 + 3, by omega⟩ ≤
            degX (xOf C3) ⟨(0 : Fin 3).1 + 3, by omega⟩ ∧
          degX (xOf C3) ⟨(2 : Fin 3).1 + 3, by omega⟩ ≤
            degX (xOf C3) ⟨(1 : Fin 3).1 + 3, by omega⟩
        rw [(hdeg_C3_eq 0).1, (hdeg_C3_eq 1).1, (hdeg_C3_eq 2).1]
        exact ⟨Tuple.antitone_sortDesc dA (by decide : (0 : Fin 3) ≤ 1),
          Tuple.antitone_sortDesc dA (by decide : (1 : Fin 3) ≤ 2)⟩
      have hdegB_C3 : degX (xOf C3) 7 ≤ degX (xOf C3) 6 ∧ degX (xOf C3) 8 ≤ degX (xOf C3) 7 := by
        change degX (xOf C3) ⟨(1 : Fin 3).1 + 6, by omega⟩ ≤
            degX (xOf C3) ⟨(0 : Fin 3).1 + 6, by omega⟩ ∧
          degX (xOf C3) ⟨(2 : Fin 3).1 + 6, by omega⟩ ≤
            degX (xOf C3) ⟨(1 : Fin 3).1 + 6, by omega⟩
        rw [(hdeg_C3_eq 0).2, (hdeg_C3_eq 1).2, (hdeg_C3_eq 2).2]
        exact ⟨Tuple.antitone_sortDesc dB (by decide : (0 : Fin 3) ≤ 1),
          Tuple.antitone_sortDesc dB (by decide : (1 : Fin 3) ≤ 2)⟩
      have hdeg012_C3 : degX (xOf C3) 0 = degX (xOf C2) 0 ∧
          degX (xOf C3) 1 = degX (xOf C2) 1 ∧ degX (xOf C3) 2 = degX (xOf C2) 2 := by
        refine ⟨?_, ?_, ?_⟩ <;>
        · rw [degX_mapPacking g2 hC2_5]
          have : ∀ x : Fin 9, x.1 < 3 → g2.symm x = x := fun x hx ↦ by
            dsimp only [g2]; rw [liftTail6Perm_symm]; exact liftTail6Perm_apply_lt _ hx
          rw [this _ (by decide)]
      have hmax_C3 : ∀ v : Fin 9, degX (xOf C3) v ≤ degX (xOf C3) 0 := fun v ↦ by
        rw [degX_mapPacking g2 hC2_5 v, hdeg012_C3.1]; exact hmax_C2 (g2.symm v)
      have hdeg012_C4 : degX (xOf C4) 0 = degX (xOf C3) 0 ∧
          degX (xOf C4) 1 = degX (xOf C3) 1 ∧ degX (xOf C4) 2 = degX (xOf C3) 2 := by
        refine ⟨?_, ?_, ?_⟩ <;>
        · rw [degX_mapPacking g3 hC3_5]
          have : ∀ x : Fin 9, x.1 < 3 → g3.symm x = x := fun x hx ↦ by
            dsimp only [g3]; rw [liftTail6Perm_symm]; exact liftTail6Perm_apply_lt _ hx
          rw [this _ (by decide)]
      have hmax_C4 : ∀ v : Fin 9, degX (xOf C4) v ≤ degX (xOf C4) 0 := fun v ↦ by
        rw [degX_mapPacking g3 hC3_5 v, hdeg012_C4.1]; exact hmax_C3 (g3.symm v)
      have hs1 : (∀ v : Fin 8, degX (xOf C4) v.succ ≤ degX (xOf C4) 0) ∧
          degX (xOf C4) 2 ≤ degX (xOf C4) 1 ∧ degX (xOf C4) 4 ≤ degX (xOf C4) 3 ∧
          degX (xOf C4) 5 ≤ degX (xOf C4) 4 ∧ degX (xOf C4) 7 ≤ degX (xOf C4) 6 ∧
          degX (xOf C4) 8 ≤ degX (xOf C4) 7 ∧ degX (xOf C4) 6 ≤ degX (xOf C4) 3 := by
        refine ⟨fun v ↦ hmax_C4 v.succ, ?_, ?_⟩
        · rw [hdeg012_C4.2.1, hdeg012_C4.2.2, hdeg012_C3.2.1, hdeg012_C3.2.2]
          exact hdeg12_C2
        · dsimp only [C4]
          simp_rw [degX_mapPacking g3 hC3_5]
          dsimp only [g3]
          by_cases hc : degX (xOf C3) 3 < degX (xOf C3) 6
          · have hsw : ∀ (v r : Fin 9), ¬ v.1 < 3 → (v.1 - 3 + 3) % 6 + 3 = r.1 →
                (liftTail6Perm τsw.symm).symm v = r := fun v r hv hr ↦ by
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ hv]
              refine Fin.ext ?_
              dsimp only [τsw]; simp only [hc, ↓reduceIte, swapParts6_apply]
              exact hr
            rw [hsw 3 6 (by decide) (by decide), hsw 4 7 (by decide) (by decide),
              hsw 5 8 (by decide) (by decide), hsw 6 3 (by decide) (by decide),
              hsw 7 4 (by decide) (by decide), hsw 8 5 (by decide) (by decide)]
            exact ⟨hdegB_C3.1, hdegB_C3.2, hdegA_C3.1, hdegA_C3.2, hc.le⟩
          · have hrf : ∀ v : Fin 9, ¬ v.1 < 3 →
                (liftTail6Perm τsw.symm).symm v = v := fun v hv ↦ by
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ hv]
              refine Fin.ext ?_
              dsimp only [τsw]; simp only [hc, ↓reduceIte, Equiv.refl_apply]; omega
            rw [hrf 3 (by decide), hrf 4 (by decide), hrf 5 (by decide),
              hrf 6 (by decide), hrf 7 (by decide), hrf 8 (by decide)]
            exact ⟨hdegA_C3.1, hdegA_C3.2, hdegB_C3.1, hdegB_C3.2, Nat.not_lt.mp hc⟩
      have h40_4 : 40 ≤ degX (xOf C4) 0 := by
        rw [hdeg012_C4.1, hdeg012_C3.1, hdeg0_C2, hdeg0_C1]; exact h40_0
      have hchk : checkT0Bounds stInitK33GE40.lb stInitK33GE40.ub adjK33 = true := by decide
      have ⟨hlb, hub⟩ := t0Bounds_of_isT0Graph hx1_4 hgraph4 hchk
      refine stateValid_zbounds_of_packing hC4 hcard4 stInitK33GE40.lb stInitK33GE40.ub
        stInitK33GE40.degLo stInitK33GE40.degHi stInitK33GE40.n0Lo stInitK33GE40.n0Hi
        stInitK33GE40.hasNondeg stInitK33GE40.c4le4 stInitK33GE40.symMode
        stInitK33GE40.pair8 hlb hub ?_ ?_ ?_ (fun _ ↦ fun v ↦ degX_ge_35 hC4 hcard4 v)
        (fun h ↦ by cases h) (fun _ ↦ hs1) (fun h ↦ by cases h) (fun h ↦ by cases h)
        (by decide) cert_K33_GE40
      · intro v; fin_cases v
        · exact h40_4
        all_goals exact degX_ge_35 hC4 hcard4 _
      · intro v; fin_cases v <;> exact degX_le_42 hC4 _
      · exact ⟨Nat.zero_le _, n0X_le_sum (sum_xOf (isPacking_iff 4 4 9 C4 |>.mp hC4).1 ▸ hcard4)⟩
    · have hgs8 : gσ.symm 8 = ⟨z6.1 + 3, by omega⟩ := by
        dsimp only [gσ]; rw [liftTail6Perm_symm, Equiv.symm_symm]
        exact (liftTail6Perm_apply_add3 σ 5).trans (Fin.ext (by dsimp; rw [hσz]))
      have hdeg1_8 : degX (xOf C1) 8 = 38 := by
        rw [degX_mapPacking gσ hC'.1 8, hgs8]; exact hz38
      have hdeg1_rest : ∀ v : Fin 9, v ≠ 8 → degX (xOf C1) v = 39 := fun v hv ↦ by
        rw [degX_mapPacking gσ hC'.1 v]
        exact hzrest (gσ.symm v) (fun h ↦ hv (gσ.symm.injective (h.trans hgs8.symm)))
      let fH : Fin 3 → ℕ := fun k ↦ pair8X (xOf C1) ⟨k.1, by omega⟩
      let τH : Equiv.Perm (Fin 3) := Tuple.sortDesc fH
      let g1 := liftHead3Perm τH.symm
      let C2 := mapPacking g1 C1
      have hC2 : IsPacking 4 4 9 C2 := isPacking_mapPacking g1 hC1
      have hC2_5 := (isPacking_iff 4 4 9 C2).mp hC2 |>.1
      have hcard2 : C2.card = 70 := (card_mapPacking g1 C1).trans hcard1
      have hx1_2 : ∀ j : Fin 126, xOf C2 j ≤ 1 := xOf_mapPacking_le_one g1 hx1_1
      have hgraph2 : IsT0Graph C2 adjK33 := isT0Graph_mapPacking_liftHead3 τH.symm hgraph1
      have hg1_8 : g1 8 = 8 := liftHead3Perm_apply_ge _ (by omega)
      have hg1s_8 : g1.symm 8 = 8 := (Equiv.symm_apply_eq g1).mpr hg1_8.symm
      have hdeg2_8 : degX (xOf C2) 8 = 38 := by
        rw [degX_mapPacking g1 hC1_5 8, hg1s_8]; exact hdeg1_8
      have hdeg2_rest : ∀ v : Fin 9, v ≠ 8 → degX (xOf C2) v = 39 := fun v hv ↦ by
        rw [degX_mapPacking g1 hC1_5 v]
        exact hdeg1_rest (g1.symm v) (fun h ↦ hv (g1.symm.injective (h.trans hg1s_8.symm)))
      have hp8_012_C2 :
          pair8X (xOf C2) 1 ≤ pair8X (xOf C2) 0 ∧
          pair8X (xOf C2) 2 ≤ pair8X (xOf C2) 1 := by
        have hval : ∀ k : Fin 3, pair8X (xOf C2) ⟨k.1, by omega⟩ = fH (τH k) := fun k ↦ by
          rw [pair8X_mapPacking g1 hg1_8 hC1_5 ⟨k.1, by omega⟩]
          have hs : g1.symm ⟨k.1, by omega⟩ = ⟨(τH k).1, by omega⟩ := by
            dsimp only [g1]; rw [liftHead3Perm_symm, Equiv.symm_symm]
            exact liftHead3Perm_apply_fin3 τH k
          rw [hs]
        change pair8X (xOf C2) ⟨(1 : Fin 3).1, by omega⟩ ≤
            pair8X (xOf C2) ⟨(0 : Fin 3).1, by omega⟩ ∧
          pair8X (xOf C2) ⟨(2 : Fin 3).1, by omega⟩ ≤
            pair8X (xOf C2) ⟨(1 : Fin 3).1, by omega⟩
        rw [hval 0, hval 1, hval 2]
        exact ⟨Tuple.antitone_sortDesc fH (by decide : (0 : Fin 3) ≤ 1),
          Tuple.antitone_sortDesc fH (by decide : (1 : Fin 3) ≤ 2)⟩
      let fA : Fin 3 → ℕ := fun k ↦ pair8X (xOf C2) ⟨k.1 + 3, by omega⟩
      let τA : Equiv.Perm (Fin 3) := Tuple.sortDesc fA
      let τ67 : Equiv.Perm (Fin 6) :=
        if pair8X (xOf C2) 6 < pair8X (xOf C2) 7 then Equiv.swap 3 4 else Equiv.refl _
      let τAB : Equiv.Perm (Fin 6) := (liftSlice3Perm 0 (by omega) τA).trans τ67
      let g2 := liftTail6Perm τAB.symm
      let C3 := mapPacking g2 C2
      have hC3 : IsPacking 4 4 9 C3 := isPacking_mapPacking g2 hC2
      have hC3_5 := (isPacking_iff 4 4 9 C3).mp hC3 |>.1
      have hcard3 : C3.card = 70 := (card_mapPacking g2 C2).trans hcard2
      have hx1_3 : ∀ j : Fin 126, xOf C3 j ≤ 1 := xOf_mapPacking_le_one g2 hx1_2
      have hgraph3 : IsT0Graph C3 adjK33 :=
        isT0Graph_mapPacking_liftTail6 τAB (fun u v ↦ by
          dsimp [τAB, τ67]
          split_ifs
          · rw [swap34_adjK33, liftSlice0_adjK33]
          · exact liftSlice0_adjK33 τA u v) hgraph2
      have hτAB5 : τAB 5 = 5 := by
        dsimp only [τAB]
        rw [Equiv.trans_apply, liftSlice3Perm_apply_out (by omega) τA (by decide)]
        dsimp only [τ67]; split_ifs
        · exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        · rfl
      have hg2_8 : g2 8 = 8 := by
        have h5 : τAB.symm 5 = 5 := (Equiv.symm_apply_eq τAB).mpr hτAB5.symm
        dsimp only [g2]
        rw [liftTail6Perm_apply_ge3 τAB.symm (by decide)]
        refine Fin.ext ?_
        change (τAB.symm 5).1 + 3 = 8
        rw [h5]; decide
      have hg2s_8 : g2.symm 8 = 8 := (Equiv.symm_apply_eq g2).mpr hg2_8.symm
      have hdeg3_8 : degX (xOf C3) 8 = 38 := by
        rw [degX_mapPacking g2 hC2_5 8, hg2s_8]; exact hdeg2_8
      have hdeg3_rest : ∀ v : Fin 9, v ≠ 8 → degX (xOf C3) v = 39 := fun v hv ↦ by
        rw [degX_mapPacking g2 hC2_5 v]
        exact hdeg2_rest (g2.symm v) (fun h ↦ hv (g2.symm.injective (h.trans hg2s_8.symm)))
      have hp8_C3 :
          pair8X (xOf C3) 1 ≤ pair8X (xOf C3) 0 ∧
          pair8X (xOf C3) 2 ≤ pair8X (xOf C3) 1 ∧
          pair8X (xOf C3) 4 ≤ pair8X (xOf C3) 3 ∧
          pair8X (xOf C3) 5 ≤ pair8X (xOf C3) 4 ∧
          pair8X (xOf C3) 7 ≤ pair8X (xOf C3) 6 := by
        have hp8_012 : ∀ k : Fin 3,
            pair8X (xOf C3) ⟨k.1, by omega⟩ = pair8X (xOf C2) ⟨k.1, by omega⟩ := fun k ↦ by
          rw [pair8X_mapPacking g2 hg2_8 hC2_5 ⟨k.1, by omega⟩]
          have hs : g2.symm ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
            dsimp only [g2]; rw [liftTail6Perm_symm, Equiv.symm_symm]
            exact liftTail6Perm_apply_lt τAB k.2
          rw [hs]
        have hp8_345 : ∀ k : Fin 3,
            pair8X (xOf C3) ⟨k.1 + 3, by omega⟩ = fA (τA k) := fun k ↦ by
          rw [pair8X_mapPacking g2 hg2_8 hC2_5 ⟨k.1 + 3, by omega⟩]
          have hs : g2.symm ⟨k.1 + 3, by omega⟩ = ⟨(τA k).1 + 3, by omega⟩ := by
            have hτ67 : ∀ u : Fin 3, τ67 ⟨u.1, by omega⟩ = ⟨u.1, by omega⟩ := fun u ↦ by
              dsimp [τ67]; split_ifs
              · exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega))
              · rfl
            dsimp only [g2]; rw [liftTail6Perm_symm, Equiv.symm_symm]
            rw [liftTail6Perm_apply_add3 τAB ⟨k.1, by omega⟩]
            refine Fin.ext ?_
            dsimp only [τAB]
            rw [Equiv.trans_apply, liftSlice3Perm_0_apply_lt3, hτ67 (τA k)]
          rw [hs]
        have hp8_67 : pair8X (xOf C3) 7 ≤ pair8X (xOf C3) 6 := by
          rw [pair8X_mapPacking g2 hg2_8 hC2_5 7, pair8X_mapPacking g2 hg2_8 hC2_5 6]
          have hlift3 : ∀ m : Fin 6, 3 ≤ m.1 → liftSlice3Perm 0 (by omega) τA m = m := fun m hm ↦
            liftSlice3Perm_apply_out (by omega) τA (by omega)
          by_cases hc : pair8X (xOf C2) 6 < pair8X (xOf C2) 7
          · have h6 : g2.symm 6 = 7 := by
              dsimp only [g2]
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ (by decide)]
              refine Fin.ext ?_
              dsimp only [τAB]
              rw [Equiv.trans_apply, hlift3 _ (by decide)]
              dsimp only [τ67]; simp only [hc, ↓reduceIte]; decide
            have h7 : g2.symm 7 = 6 := by
              dsimp only [g2]
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ (by decide)]
              refine Fin.ext ?_
              dsimp only [τAB]
              rw [Equiv.trans_apply, hlift3 _ (by decide)]
              dsimp only [τ67]; simp only [hc, ↓reduceIte]; decide
            rw [h6, h7]; exact hc.le
          · have h6 : g2.symm 6 = 6 := by
              dsimp only [g2]
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ (by decide)]
              refine Fin.ext ?_
              dsimp only [τAB]
              rw [Equiv.trans_apply, hlift3 _ (by decide)]
              dsimp only [τ67]; simp only [hc, ↓reduceIte]; decide
            have h7 : g2.symm 7 = 7 := by
              dsimp only [g2]
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ (by decide)]
              refine Fin.ext ?_
              dsimp only [τAB]
              rw [Equiv.trans_apply, hlift3 _ (by decide)]
              dsimp only [τ67]; simp only [hc, ↓reduceIte]; decide
            rw [h6, h7]; exact Nat.not_lt.mp hc
        refine ⟨?_, ?_, ?_, ?_, hp8_67⟩
        · change pair8X (xOf C3) ⟨(1 : Fin 3).1, by omega⟩ ≤
              pair8X (xOf C3) ⟨(0 : Fin 3).1, by omega⟩
          rw [hp8_012 0, hp8_012 1]; exact hp8_012_C2.1
        · change pair8X (xOf C3) ⟨(2 : Fin 3).1, by omega⟩ ≤
              pair8X (xOf C3) ⟨(1 : Fin 3).1, by omega⟩
          rw [hp8_012 1, hp8_012 2]; exact hp8_012_C2.2
        · change pair8X (xOf C3) ⟨(1 : Fin 3).1 + 3, by omega⟩ ≤
              pair8X (xOf C3) ⟨(0 : Fin 3).1 + 3, by omega⟩
          rw [hp8_345 0, hp8_345 1]
          exact Tuple.antitone_sortDesc fA (by decide : (0 : Fin 3) ≤ 1)
        · change pair8X (xOf C3) ⟨(2 : Fin 3).1 + 3, by omega⟩ ≤
              pair8X (xOf C3) ⟨(1 : Fin 3).1 + 3, by omega⟩
          rw [hp8_345 1, hp8_345 2]
          exact Tuple.antitone_sortDesc fA (by decide : (1 : Fin 3) ≤ 2)
      have hchk : checkT0Bounds stInitK33EQ39.lb stInitK33EQ39.ub adjK33 = true := by decide
      have ⟨hlb, hub⟩ := t0Bounds_of_isT0Graph hx1_3 hgraph3 hchk
      refine stateValid_zbounds_of_packing hC3 hcard3 stInitK33EQ39.lb stInitK33EQ39.ub
        stInitK33EQ39.degLo stInitK33EQ39.degHi stInitK33EQ39.n0Lo stInitK33EQ39.n0Hi
        stInitK33EQ39.hasNondeg stInitK33EQ39.c4le4 stInitK33EQ39.symMode
        stInitK33EQ39.pair8 hlb hub ?_ ?_ ?_ (fun _ ↦ fun v ↦ degX_ge_35 hC3 hcard3 v)
        (fun h ↦ by cases h) (fun _ ↦ ?_) (fun h ↦ by cases h) (fun _ ↦ ?_)
        (by decide) cert_K33_EQ39
      · intro v; fin_cases v
        any_goals exact (hdeg3_rest _ (by decide)).ge
        exact hdeg3_8.ge
      · intro v; fin_cases v
        any_goals exact (hdeg3_rest _ (by decide)).le
        exact hdeg3_8.le
      · exact ⟨Nat.zero_le _, n0X_le_sum (sum_xOf hC3_5 ▸ hcard3)⟩
      · refine ⟨fun v ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hv : v.succ ≠ 8 ∨ v.succ = 8 := ne_or_eq _ _
          rcases hv with hne | heq
          · rw [hdeg3_rest 0 (by decide), hdeg3_rest v.succ hne]
          · rw [hdeg3_rest 0 (by decide), heq, hdeg3_8]; omega
        · rw [hdeg3_rest 1 (by decide), hdeg3_rest 2 (by decide)]
        · rw [hdeg3_rest 3 (by decide), hdeg3_rest 4 (by decide)]
        · rw [hdeg3_rest 4 (by decide), hdeg3_rest 5 (by decide)]
        · rw [hdeg3_rest 6 (by decide), hdeg3_rest 7 (by decide)]
        · rw [hdeg3_rest 7 (by decide), hdeg3_8]; omega
        · rw [hdeg3_rest 3 (by decide), hdeg3_rest 6 (by decide)]
      · refine ⟨Or.inl rfl, hp8_C3.1, hp8_C3.2.1, fun _ ↦ ⟨hp8_C3.2.2.1, hp8_C3.2.2.2.1,
          hp8_C3.2.2.2.2⟩, fun h ↦ by cases h⟩
  · let gσ : Equiv.Perm (Fin 9) := liftTail6Perm σ.symm
    let C1 := mapPacking gσ C
    have hC1 : IsPacking 4 4 9 C1 := isPacking_mapPacking gσ hC
    have hC1_5 := (isPacking_iff 4 4 9 C1).mp hC1 |>.1
    have hcard1 : C1.card = 70 := (card_mapPacking gσ C).trans hcard
    have hx1_1 : ∀ j : Fin 126, xOf C1 j ≤ 1 := xOf_mapPacking_le_one gσ hx1
    have hgraph1 : IsT0Graph C1 adjPrism := fun u v huv ↦ by
      rw [mem_mapPacking_iff]
      have hsym_g : gσ.symm = liftTail6Perm σ := by
        dsimp only [gσ]; rw [liftTail6Perm_symm, Equiv.symm_symm]
      rw [hsym_g, t0Set_map_liftTail6]
      have hne : (σ u) ≠ (σ v) := fun h ↦ huv (σ.injective h)
      have hne' : (⟨(σ u).1 + 3, by omega⟩ : Fin 9) ≠ ⟨(σ v).1 + 3, by omega⟩ := by
        intro h; exact hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      have huT : (⟨(σ u).1 + 3, by omega⟩ : Fin 9) ∉ T0 := by
        dsimp [T0]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp; omega
      have hvT : (⟨(σ v).1 + 3, by omega⟩ : Fin 9) ∉ T0 := by
        dsimp [T0]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp; omega
      constructor
      · intro hm
        exact (hσ u v).mp (tAdj_iff.mpr ⟨hne', huT, hvT, hm⟩)
      · intro hadj
        exact (tAdj_iff.mp ((hσ u v).mpr hadj)).2.2.2
    rcases hregime with hmax0 | ⟨hz38, hzrest⟩
    · have h40_0 : 40 ≤ degX (xOf C) 0 := (hmax0 0).2
      let τ12 : Equiv.Perm (Fin 3) :=
        if degX (xOf C1) 1 < degX (xOf C1) 2 then Equiv.swap 1 2 else Equiv.refl _
      let g1 := liftHead3Perm τ12
      let C2 := mapPacking g1 C1
      have hC2 : IsPacking 4 4 9 C2 := isPacking_mapPacking g1 hC1
      have hC2_5 := (isPacking_iff 4 4 9 C2).mp hC2 |>.1
      have hcard2 : C2.card = 70 := (card_mapPacking g1 C1).trans hcard1
      have hx1_2 : ∀ j : Fin 126, xOf C2 j ≤ 1 := xOf_mapPacking_le_one g1 hx1_1
      have hgraph2 : IsT0Graph C2 adjPrism := isT0Graph_mapPacking_liftHead3 τ12 hgraph1
      let dP : Fin 3 → ℕ := fun k ↦
        degX (xOf C2) ⟨k.1 + 3, by omega⟩ + degX (xOf C2) ⟨k.1 + 6, by omega⟩
      let τP : Equiv.Perm (Fin 3) := Tuple.sortDesc dP
      let τD : Equiv.Perm (Fin 6) := diag3Perm τP
      let g2 := liftTail6Perm τD.symm
      let C3 := mapPacking g2 C2
      have hC3 : IsPacking 4 4 9 C3 := isPacking_mapPacking g2 hC2
      have hC3_5 := (isPacking_iff 4 4 9 C3).mp hC3 |>.1
      have hcard3 : C3.card = 70 := (card_mapPacking g2 C2).trans hcard2
      have hx1_3 : ∀ j : Fin 126, xOf C3 j ≤ 1 := xOf_mapPacking_le_one g2 hx1_2
      have hgraph3 : IsT0Graph C3 adjPrism :=
        isT0Graph_mapPacking_liftTail6 τD (fun u v ↦ diag3Perm_adjPrism τP u v) hgraph2
      let τsw : Equiv.Perm (Fin 6) :=
        if degX (xOf C3) 3 + degX (xOf C3) 4 + degX (xOf C3) 5 <
            degX (xOf C3) 6 + degX (xOf C3) 7 + degX (xOf C3) 8 then
          swapParts6
        else Equiv.refl _
      let g3 := liftTail6Perm τsw.symm
      let C4 := mapPacking g3 C3
      have hC4 : IsPacking 4 4 9 C4 := isPacking_mapPacking g3 hC3
      have hC4_5 := (isPacking_iff 4 4 9 C4).mp hC4 |>.1
      have hcard4 : C4.card = 70 := (card_mapPacking g3 C3).trans hcard3
      have hx1_4 : ∀ j : Fin 126, xOf C4 j ≤ 1 := xOf_mapPacking_le_one g3 hx1_3
      have hgraph4 : IsT0Graph C4 adjPrism :=
        isT0Graph_mapPacking_liftTail6 τsw (fun u v ↦ by
          dsimp [τsw]; split_ifs
          · exact swapParts6_adjPrism u v
          · rfl) hgraph3
      have hdeg0_C1 : degX (xOf C1) 0 = degX (xOf C) 0 := by
        rw [degX_mapPacking gσ hC'.1 0]
        have : gσ.symm 0 = 0 := by
          dsimp only [gσ]; rw [liftTail6Perm_symm]
          exact liftTail6Perm_apply_lt _ (by decide)
        rw [this]
      have hmax_C1 : ∀ v : Fin 9, degX (xOf C1) v ≤ degX (xOf C1) 0 := fun v ↦ by
        rw [degX_mapPacking gσ hC'.1 v, hdeg0_C1]; exact (hmax0 (gσ.symm v)).1
      have hdeg0_C2 : degX (xOf C2) 0 = degX (xOf C1) 0 := by
        rw [degX_mapPacking g1 hC1_5 0]
        have hfix0 : g1.symm 0 = 0 := by
          dsimp only [g1, τ12]; rw [liftHead3Perm_symm]
          split_ifs
          · exact (liftHead3Perm_apply_fin3 _ 0).trans (by decide)
          · exact (liftHead3Perm_apply_fin3 _ 0).trans rfl
        rw [hfix0]
      have hdeg12_C2 : degX (xOf C2) 2 ≤ degX (xOf C2) 1 := by
        rw [degX_mapPacking g1 hC1_5 2, degX_mapPacking g1 hC1_5 1]
        dsimp only [g1, τ12]; rw [liftHead3Perm_symm]
        split_ifs with hc
        · have h2 : liftHead3Perm (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 :=
            (liftHead3Perm_apply_fin3 _ 2).trans (by decide)
          have h1 : liftHead3Perm (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 :=
            (liftHead3Perm_apply_fin3 _ 1).trans (by decide)
          rw [h2, h1]; exact hc.le
        · have h2 : liftHead3Perm (Equiv.refl (Fin 3)).symm 2 = 2 :=
            (liftHead3Perm_apply_fin3 _ 2).trans rfl
          have h1 : liftHead3Perm (Equiv.refl (Fin 3)).symm 1 = 1 :=
            (liftHead3Perm_apply_fin3 _ 1).trans rfl
          rw [h2, h1]; exact Nat.not_lt.mp hc
      have hmax_C2 : ∀ v : Fin 9, degX (xOf C2) v ≤ degX (xOf C2) 0 := fun v ↦ by
        rw [degX_mapPacking g1 hC1_5 v, hdeg0_C2]; exact hmax_C1 (g1.symm v)
      have hdeg_C3_eq : ∀ k : Fin 3,
          degX (xOf C3) ⟨k.1 + 3, by omega⟩ = degX (xOf C2) ⟨(τP k).1 + 3, by omega⟩ ∧
          degX (xOf C3) ⟨k.1 + 6, by omega⟩ = degX (xOf C2) ⟨(τP k).1 + 6, by omega⟩ := fun k ↦ by
        rw [degX_mapPacking g2 hC2_5 ⟨k.1 + 3, by omega⟩,
          degX_mapPacking g2 hC2_5 ⟨k.1 + 6, by omega⟩]
        have hsA : g2.symm ⟨k.1 + 3, by omega⟩ = ⟨(τP k).1 + 3, by omega⟩ := by
          dsimp only [g2]; rw [liftTail6Perm_symm, Equiv.symm_symm]
          rw [liftTail6Perm_apply_add3 τD ⟨k.1, by omega⟩]
          refine Fin.ext ?_
          dsimp only [τD]; rw [diag3Perm_apply_lt3]
        have hsB : g2.symm ⟨k.1 + 6, by omega⟩ = ⟨(τP k).1 + 6, by omega⟩ := by
          dsimp only [g2]; rw [liftTail6Perm_symm, Equiv.symm_symm]
          rw [liftTail6Perm_apply_add3 τD ⟨k.1 + 3, by omega⟩]
          refine Fin.ext ?_
          dsimp only [τD]; rw [diag3Perm_apply_ge3]
        rw [hsA, hsB]; exact ⟨rfl, rfl⟩
      have hpair_C3 :
          degX (xOf C3) 4 + degX (xOf C3) 7 ≤ degX (xOf C3) 3 + degX (xOf C3) 6 ∧
          degX (xOf C3) 5 + degX (xOf C3) 8 ≤ degX (xOf C3) 4 + degX (xOf C3) 7 := by
        change degX (xOf C3) ⟨(1 : Fin 3).1 + 3, by omega⟩ +
              degX (xOf C3) ⟨(1 : Fin 3).1 + 6, by omega⟩ ≤
            degX (xOf C3) ⟨(0 : Fin 3).1 + 3, by omega⟩ +
              degX (xOf C3) ⟨(0 : Fin 3).1 + 6, by omega⟩ ∧
          degX (xOf C3) ⟨(2 : Fin 3).1 + 3, by omega⟩ +
              degX (xOf C3) ⟨(2 : Fin 3).1 + 6, by omega⟩ ≤
            degX (xOf C3) ⟨(1 : Fin 3).1 + 3, by omega⟩ +
              degX (xOf C3) ⟨(1 : Fin 3).1 + 6, by omega⟩
        rw [(hdeg_C3_eq 0).1, (hdeg_C3_eq 0).2, (hdeg_C3_eq 1).1, (hdeg_C3_eq 1).2,
          (hdeg_C3_eq 2).1, (hdeg_C3_eq 2).2]
        exact ⟨Tuple.antitone_sortDesc dP (by decide : (0 : Fin 3) ≤ 1),
          Tuple.antitone_sortDesc dP (by decide : (1 : Fin 3) ≤ 2)⟩
      have hdeg012_C3 : degX (xOf C3) 0 = degX (xOf C2) 0 ∧
          degX (xOf C3) 1 = degX (xOf C2) 1 ∧ degX (xOf C3) 2 = degX (xOf C2) 2 := by
        refine ⟨?_, ?_, ?_⟩ <;>
        · rw [degX_mapPacking g2 hC2_5]
          have : ∀ x : Fin 9, x.1 < 3 → g2.symm x = x := fun x hx ↦ by
            dsimp only [g2]; rw [liftTail6Perm_symm]; exact liftTail6Perm_apply_lt _ hx
          rw [this _ (by decide)]
      have hmax_C3 : ∀ v : Fin 9, degX (xOf C3) v ≤ degX (xOf C3) 0 := fun v ↦ by
        rw [degX_mapPacking g2 hC2_5 v, hdeg012_C3.1]; exact hmax_C2 (g2.symm v)
      have hdeg012_C4 : degX (xOf C4) 0 = degX (xOf C3) 0 ∧
          degX (xOf C4) 1 = degX (xOf C3) 1 ∧ degX (xOf C4) 2 = degX (xOf C3) 2 := by
        refine ⟨?_, ?_, ?_⟩ <;>
        · rw [degX_mapPacking g3 hC3_5]
          have : ∀ x : Fin 9, x.1 < 3 → g3.symm x = x := fun x hx ↦ by
            dsimp only [g3]; rw [liftTail6Perm_symm]; exact liftTail6Perm_apply_lt _ hx
          rw [this _ (by decide)]
      have hmax_C4 : ∀ v : Fin 9, degX (xOf C4) v ≤ degX (xOf C4) 0 := fun v ↦ by
        rw [degX_mapPacking g3 hC3_5 v, hdeg012_C4.1]; exact hmax_C3 (g3.symm v)
      have hs2 : (∀ v : Fin 8, degX (xOf C4) v.succ ≤ degX (xOf C4) 0) ∧
          degX (xOf C4) 2 ≤ degX (xOf C4) 1 ∧
          degX (xOf C4) 4 + degX (xOf C4) 7 ≤ degX (xOf C4) 3 + degX (xOf C4) 6 ∧
          degX (xOf C4) 5 + degX (xOf C4) 8 ≤ degX (xOf C4) 4 + degX (xOf C4) 7 ∧
          degX (xOf C4) 6 + degX (xOf C4) 7 + degX (xOf C4) 8 ≤
            degX (xOf C4) 3 + degX (xOf C4) 4 + degX (xOf C4) 5 := by
        refine ⟨fun v ↦ hmax_C4 v.succ, ?_, ?_⟩
        · rw [hdeg012_C4.2.1, hdeg012_C4.2.2, hdeg012_C3.2.1, hdeg012_C3.2.2]
          exact hdeg12_C2
        · dsimp only [C4]
          simp_rw [degX_mapPacking g3 hC3_5]
          dsimp only [g3]
          by_cases hc : degX (xOf C3) 3 + degX (xOf C3) 4 + degX (xOf C3) 5 <
              degX (xOf C3) 6 + degX (xOf C3) 7 + degX (xOf C3) 8
          · have hsw : ∀ (v r : Fin 9), ¬ v.1 < 3 → (v.1 - 3 + 3) % 6 + 3 = r.1 →
                (liftTail6Perm τsw.symm).symm v = r := fun v r hv hr ↦ by
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ hv]
              refine Fin.ext ?_
              dsimp only [τsw]; simp only [hc, ↓reduceIte, swapParts6_apply]
              exact hr
            rw [hsw 3 6 (by decide) (by decide), hsw 4 7 (by decide) (by decide),
              hsw 5 8 (by decide) (by decide), hsw 6 3 (by decide) (by decide),
              hsw 7 4 (by decide) (by decide), hsw 8 5 (by decide) (by decide)]
            refine ⟨by omega, by omega, hc.le⟩
          · have hrf : ∀ v : Fin 9, ¬ v.1 < 3 →
                (liftTail6Perm τsw.symm).symm v = v := fun v hv ↦ by
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ hv]
              refine Fin.ext ?_
              dsimp only [τsw]; simp only [hc, ↓reduceIte, Equiv.refl_apply]; omega
            rw [hrf 3 (by decide), hrf 4 (by decide), hrf 5 (by decide),
              hrf 6 (by decide), hrf 7 (by decide), hrf 8 (by decide)]
            exact ⟨hpair_C3.1, hpair_C3.2, Nat.not_lt.mp hc⟩
      have h40_4 : 40 ≤ degX (xOf C4) 0 := by
        rw [hdeg012_C4.1, hdeg012_C3.1, hdeg0_C2, hdeg0_C1]; exact h40_0
      have hchk : checkT0Bounds stInitPrismGE40.lb stInitPrismGE40.ub adjPrism = true := by
        decide
      have ⟨hlb, hub⟩ := t0Bounds_of_isT0Graph hx1_4 hgraph4 hchk
      refine stateValid_zbounds_of_packing hC4 hcard4 stInitPrismGE40.lb stInitPrismGE40.ub
        stInitPrismGE40.degLo stInitPrismGE40.degHi stInitPrismGE40.n0Lo
        stInitPrismGE40.n0Hi stInitPrismGE40.hasNondeg stInitPrismGE40.c4le4
        stInitPrismGE40.symMode stInitPrismGE40.pair8 hlb hub ?_ ?_ ?_
        (fun _ ↦ fun v ↦ degX_ge_35 hC4 hcard4 v) (fun h ↦ by cases h)
        (fun h ↦ by cases h) (fun _ ↦ hs2) (fun h ↦ by cases h) (by decide) cert_PRISM_GE40
      · intro v; fin_cases v
        · exact h40_4
        all_goals exact degX_ge_35 hC4 hcard4 _
      · intro v; fin_cases v <;> exact degX_le_42 hC4 _
      · exact ⟨Nat.zero_le _, n0X_le_sum (sum_xOf (isPacking_iff 4 4 9 C4 |>.mp hC4).1 ▸ hcard4)⟩
    · have hgs8 : gσ.symm 8 = ⟨z6.1 + 3, by omega⟩ := by
        dsimp only [gσ]; rw [liftTail6Perm_symm, Equiv.symm_symm]
        exact (liftTail6Perm_apply_add3 σ 5).trans (Fin.ext (by dsimp; rw [hσz]))
      have hdeg1_8 : degX (xOf C1) 8 = 38 := by
        rw [degX_mapPacking gσ hC'.1 8, hgs8]; exact hz38
      have hdeg1_rest : ∀ v : Fin 9, v ≠ 8 → degX (xOf C1) v = 39 := fun v hv ↦ by
        rw [degX_mapPacking gσ hC'.1 v]
        exact hzrest (gσ.symm v) (fun h ↦ hv (gσ.symm.injective (h.trans hgs8.symm)))
      let fH : Fin 3 → ℕ := fun k ↦ pair8X (xOf C1) ⟨k.1, by omega⟩
      let τH : Equiv.Perm (Fin 3) := Tuple.sortDesc fH
      let g1 := liftHead3Perm τH.symm
      let C2 := mapPacking g1 C1
      have hC2 : IsPacking 4 4 9 C2 := isPacking_mapPacking g1 hC1
      have hC2_5 := (isPacking_iff 4 4 9 C2).mp hC2 |>.1
      have hcard2 : C2.card = 70 := (card_mapPacking g1 C1).trans hcard1
      have hx1_2 : ∀ j : Fin 126, xOf C2 j ≤ 1 := xOf_mapPacking_le_one g1 hx1_1
      have hgraph2 : IsT0Graph C2 adjPrism := isT0Graph_mapPacking_liftHead3 τH.symm hgraph1
      have hg1_8 : g1 8 = 8 := liftHead3Perm_apply_ge _ (by omega)
      have hg1s_8 : g1.symm 8 = 8 := (Equiv.symm_apply_eq g1).mpr hg1_8.symm
      have hdeg2_8 : degX (xOf C2) 8 = 38 := by
        rw [degX_mapPacking g1 hC1_5 8, hg1s_8]; exact hdeg1_8
      have hdeg2_rest : ∀ v : Fin 9, v ≠ 8 → degX (xOf C2) v = 39 := fun v hv ↦ by
        rw [degX_mapPacking g1 hC1_5 v]
        exact hdeg1_rest (g1.symm v) (fun h ↦ hv (g1.symm.injective (h.trans hg1s_8.symm)))
      have hp8_012_C2 :
          pair8X (xOf C2) 1 ≤ pair8X (xOf C2) 0 ∧
          pair8X (xOf C2) 2 ≤ pair8X (xOf C2) 1 := by
        have hval : ∀ k : Fin 3, pair8X (xOf C2) ⟨k.1, by omega⟩ = fH (τH k) := fun k ↦ by
          rw [pair8X_mapPacking g1 hg1_8 hC1_5 ⟨k.1, by omega⟩]
          have hs : g1.symm ⟨k.1, by omega⟩ = ⟨(τH k).1, by omega⟩ := by
            dsimp only [g1]; rw [liftHead3Perm_symm, Equiv.symm_symm]
            exact liftHead3Perm_apply_fin3 τH k
          rw [hs]
        change pair8X (xOf C2) ⟨(1 : Fin 3).1, by omega⟩ ≤
            pair8X (xOf C2) ⟨(0 : Fin 3).1, by omega⟩ ∧
          pair8X (xOf C2) ⟨(2 : Fin 3).1, by omega⟩ ≤
            pair8X (xOf C2) ⟨(1 : Fin 3).1, by omega⟩
        rw [hval 0, hval 1, hval 2]
        exact ⟨Tuple.antitone_sortDesc fH (by decide : (0 : Fin 3) ≤ 1),
          Tuple.antitone_sortDesc fH (by decide : (1 : Fin 3) ≤ 2)⟩
      let τsw : Equiv.Perm (Fin 6) :=
        if pair8X (xOf C2) 3 < pair8X (xOf C2) 4 then diag3Perm (Equiv.swap 0 1) else Equiv.refl _
      let g2 := liftTail6Perm τsw.symm
      let C3 := mapPacking g2 C2
      have hC3 : IsPacking 4 4 9 C3 := isPacking_mapPacking g2 hC2
      have hC3_5 := (isPacking_iff 4 4 9 C3).mp hC3 |>.1
      have hcard3 : C3.card = 70 := (card_mapPacking g2 C2).trans hcard2
      have hx1_3 : ∀ j : Fin 126, xOf C3 j ≤ 1 := xOf_mapPacking_le_one g2 hx1_2
      have hgraph3 : IsT0Graph C3 adjPrism :=
        isT0Graph_mapPacking_liftTail6 τsw (fun u v ↦ by
          dsimp [τsw]; split_ifs
          · exact diag3Perm_adjPrism (Equiv.swap 0 1) u v
          · rfl) hgraph2
      have hτsw5 : τsw 5 = 5 := by
        dsimp [τsw]; split_ifs
        · have hsw : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
            Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
          exact (diag3Perm_apply_ge3 _ 2).trans (Fin.ext (by dsimp only; rw [hsw]; decide))
        · rfl
      have hg2_8 : g2 8 = 8 :=
        liftTail6Perm_apply_8_eq_8 τsw.symm ((Equiv.symm_apply_eq τsw).mpr hτsw5.symm)
      have hg2s_8 : g2.symm 8 = 8 := (Equiv.symm_apply_eq g2).mpr hg2_8.symm
      have hdeg3_8 : degX (xOf C3) 8 = 38 := by
        rw [degX_mapPacking g2 hC2_5 8, hg2s_8]; exact hdeg2_8
      have hdeg3_rest : ∀ v : Fin 9, v ≠ 8 → degX (xOf C3) v = 39 := fun v hv ↦ by
        rw [degX_mapPacking g2 hC2_5 v]
        exact hdeg2_rest (g2.symm v) (fun h ↦ hv (g2.symm.injective (h.trans hg2s_8.symm)))
      have hp8_C3 :
          pair8X (xOf C3) 1 ≤ pair8X (xOf C3) 0 ∧
          pair8X (xOf C3) 2 ≤ pair8X (xOf C3) 1 ∧
          pair8X (xOf C3) 4 ≤ pair8X (xOf C3) 3 := by
        have hp8_012 : ∀ k : Fin 3,
            pair8X (xOf C3) ⟨k.1, by omega⟩ = pair8X (xOf C2) ⟨k.1, by omega⟩ := fun k ↦ by
          rw [pair8X_mapPacking g2 hg2_8 hC2_5 ⟨k.1, by omega⟩]
          have hs : g2.symm ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
            dsimp only [g2]; rw [liftTail6Perm_symm, Equiv.symm_symm]
            exact liftTail6Perm_apply_lt τsw k.2
          rw [hs]
        refine ⟨?_, ?_, ?_⟩
        · change pair8X (xOf C3) ⟨(1 : Fin 3).1, by omega⟩ ≤
              pair8X (xOf C3) ⟨(0 : Fin 3).1, by omega⟩
          rw [hp8_012 0, hp8_012 1]; exact hp8_012_C2.1
        · change pair8X (xOf C3) ⟨(2 : Fin 3).1, by omega⟩ ≤
              pair8X (xOf C3) ⟨(1 : Fin 3).1, by omega⟩
          rw [hp8_012 1, hp8_012 2]; exact hp8_012_C2.2
        · rw [pair8X_mapPacking g2 hg2_8 hC2_5 4, pair8X_mapPacking g2 hg2_8 hC2_5 3]
          by_cases hc : pair8X (xOf C2) 3 < pair8X (xOf C2) 4
          · have hdiag0 : diag3Perm (Equiv.swap (0 : Fin 3) 1) 0 = 1 :=
              (diag3Perm_apply_lt3 _ 0).trans (by decide)
            have hdiag1 : diag3Perm (Equiv.swap (0 : Fin 3) 1) 1 = 0 :=
              (diag3Perm_apply_lt3 _ 1).trans (by decide)
            have h3 : g2.symm 3 = 4 := by
              dsimp only [g2]
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ (by decide)]
              refine Fin.ext ?_
              dsimp only [τsw]; simp only [hc, ↓reduceIte]
              change (diag3Perm (Equiv.swap (0 : Fin 3) 1) 0).1 + 3 = 4
              rw [hdiag0]; decide
            have h4 : g2.symm 4 = 3 := by
              dsimp only [g2]
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ (by decide)]
              refine Fin.ext ?_
              dsimp only [τsw]; simp only [hc, ↓reduceIte]
              change (diag3Perm (Equiv.swap (0 : Fin 3) 1) 1).1 + 3 = 3
              rw [hdiag1]; decide
            rw [h3, h4]; exact hc.le
          · have h3 : g2.symm 3 = 3 := by
              dsimp only [g2]
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ (by decide)]
              refine Fin.ext ?_
              dsimp only [τsw]; simp only [hc, ↓reduceIte]; decide
            have h4 : g2.symm 4 = 4 := by
              dsimp only [g2]
              rw [liftTail6Perm_symm, Equiv.symm_symm, liftTail6Perm_apply_ge3 _ (by decide)]
              refine Fin.ext ?_
              dsimp only [τsw]; simp only [hc, ↓reduceIte]; decide
            rw [h3, h4]; exact Nat.not_lt.mp hc
      have hchk : checkT0Bounds stInitPrismEQ39.lb stInitPrismEQ39.ub adjPrism = true := by
        decide
      have ⟨hlb, hub⟩ := t0Bounds_of_isT0Graph hx1_3 hgraph3 hchk
      refine stateValid_zbounds_of_packing hC3 hcard3 stInitPrismEQ39.lb stInitPrismEQ39.ub
        stInitPrismEQ39.degLo stInitPrismEQ39.degHi stInitPrismEQ39.n0Lo
        stInitPrismEQ39.n0Hi stInitPrismEQ39.hasNondeg stInitPrismEQ39.c4le4
        stInitPrismEQ39.symMode stInitPrismEQ39.pair8 hlb hub ?_ ?_ ?_
        (fun _ ↦ fun v ↦ degX_ge_35 hC3 hcard3 v) (fun h ↦ by cases h)
        (fun h ↦ by cases h) (fun _ ↦ ?_) (fun _ ↦ ?_) (by decide) cert_PRISM_EQ39
      · intro v; fin_cases v
        any_goals exact (hdeg3_rest _ (by decide)).ge
        exact hdeg3_8.ge
      · intro v; fin_cases v
        any_goals exact (hdeg3_rest _ (by decide)).le
        exact hdeg3_8.le
      · exact ⟨Nat.zero_le _, n0X_le_sum (sum_xOf hC3_5 ▸ hcard3)⟩
      · refine ⟨fun v ↦ ?_, ?_, ?_, ?_, ?_⟩
        · have hv : v.succ ≠ 8 ∨ v.succ = 8 := ne_or_eq _ _
          rcases hv with hne | heq
          · rw [hdeg3_rest 0 (by decide), hdeg3_rest v.succ hne]
          · rw [hdeg3_rest 0 (by decide), heq, hdeg3_8]; omega
        · rw [hdeg3_rest 1 (by decide), hdeg3_rest 2 (by decide)]
        · rw [hdeg3_rest 3 (by decide), hdeg3_rest 4 (by decide),
            hdeg3_rest 6 (by decide), hdeg3_rest 7 (by decide)]
        · rw [hdeg3_rest 4 (by decide), hdeg3_rest 5 (by decide),
            hdeg3_rest 7 (by decide), hdeg3_8]; omega
        · rw [hdeg3_rest 3 (by decide), hdeg3_rest 4 (by decide), hdeg3_rest 5 (by decide),
            hdeg3_rest 6 (by decide), hdeg3_rest 7 (by decide), hdeg3_8]; omega
      · refine ⟨Or.inr rfl, hp8_C3.1, hp8_C3.2.1, (fun h ↦ by cases h), fun _ ↦ hp8_C3.2.2⟩

private lemma case3_false {C : Multiset (Finset (Fin 9))} (hC : IsPacking 4 4 9 C)
    (hcard : C.card = 70) (hx1 : ∀ j : Fin 126, xOf C j ≤ 1) : False := by
  have hC' := (isPacking_iff 4 4 9 C).mp hC
  by_cases h40 : ∃ v₀ : Fin 9, 40 ≤ degX (xOf C) v₀
  · rcases exists_triple_GE40 hC h40 with ⟨vmax, T, hT3, hvT, htrip, hmax⟩
    have hv40 : 40 ≤ degX (xOf C) vmax := by
      rcases h40 with ⟨v₀, hv₀⟩
      exact hv₀.trans (hmax v₀)
    rcases exists_perm_disjoint (P := ∅) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (show ({vmax} : Finset (Fin 9)).card =
        ({0} : Finset (Fin 9)).card by simp) with ⟨ga, -, hga⟩
    have hga_v : ga vmax = 0 := by
      have : ga vmax ∈ ({0} : Finset (Fin 9)) := by
        rw [← hga]; exact Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)
      exact Finset.mem_singleton.mp this
    let Ta : Finset (Fin 9) := T.map ga.toEmbedding
    have h0Ta : (0 : Fin 9) ∈ Ta := hga_v ▸ Finset.mem_map_of_mem _ hvT
    have hTa_er_card : (Ta.erase 0).card = 2 := by
      rw [Finset.card_erase_of_mem h0Ta, Finset.card_map, hT3]
    have h12_card : ({1, 2} : Finset (Fin 9)).card = 2 := by decide
    have hdisjA : Disjoint ({0} : Finset (Fin 9)) (Ta.erase 0) :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Ta)
    have hdisjB : Disjoint ({0} : Finset (Fin 9)) ({1, 2} : Finset (Fin 9)) := by decide
    rcases exists_perm_disjoint hdisjA hdisjB (hTa_er_card.trans h12_card.symm) with
      ⟨gb, hgb0, hgbT⟩
    have hgb_zero : gb 0 = 0 := hgb0 0 (Finset.mem_singleton_self 0)
    let g := ga.trans gb
    let C' := mapPacking g C
    have hC'p : IsPacking 4 4 9 C' := isPacking_mapPacking g hC
    have hcard' : C'.card = 70 := (card_mapPacking g C).trans hcard
    have hx1' : ∀ j : Fin 126, xOf C' j ≤ 1 := xOf_mapPacking_le_one g hx1
    have hgT : T.map g.toEmbedding = {0, 1, 2} := by
      have hmap_comp : T.map g.toEmbedding = Ta.map gb.toEmbedding := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
          exact Finset.mem_map.mpr ⟨ga a, Finset.mem_map_of_mem _ ha, rfl⟩
        · intro hx
          rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
          rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
          exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
      rw [hmap_comp, ← Finset.insert_erase h0Ta, Finset.map_insert]
      simp only [Equiv.coe_toEmbedding, hgb_zero, hgbT]
    have htrip' : tripleCount C' ({0, 1, 2} : Finset (Fin 9)) = 9 := by
      rw [← hgT, tripleCount_mapPacking]; exact htrip
    have hgv : g.symm 0 = vmax := by
      have : g vmax = 0 := by simp [g, hga_v, hgb_zero]
      rw [← this, g.symm_apply_apply]
    have hdeg0 : degX (xOf C') 0 = degX (xOf C) vmax := by
      rw [degX_mapPacking g hC'.1 0, hgv]
    have hmax' : ∀ v : Fin 9, degX (xOf C') v ≤ degX (xOf C') 0 ∧ 40 ≤ degX (xOf C') 0 :=
      fun v ↦ by
        rw [degX_mapPacking g hC'.1 v, hdeg0]
        exact ⟨hmax (g.symm v), hv40⟩
    exact case3_from_T0 hC'p hcard' hx1' htrip' 0 (Or.inl hmax')
  · have h39 : ∀ v : Fin 9, degX (xOf C) v ≤ 39 := fun v ↦ by
      by_contra hlt; exact h40 ⟨v, by omega⟩
    rcases exists_triple_EQ39 hC hcard h39 with ⟨w₀, T, hw₀38, hw₀rest, hT3, hw₀T, htrip⟩
    have h012 : T.card = ({0, 1, 2} : Finset (Fin 9)).card := hT3.trans (by decide)
    rcases exists_perm_disjoint (P := ∅) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) h012 with ⟨g, -, hgT⟩
    let C' := mapPacking g C
    have hC'p : IsPacking 4 4 9 C' := isPacking_mapPacking g hC
    have hcard' : C'.card = 70 := (card_mapPacking g C).trans hcard
    have hx1' : ∀ j : Fin 126, xOf C' j ≤ 1 := xOf_mapPacking_le_one g hx1
    have htrip' : tripleCount C' ({0, 1, 2} : Finset (Fin 9)) = 9 := by
      rw [← hgT, tripleCount_mapPacking]; exact htrip
    have hgw_nmem : g w₀ ∉ ({0, 1, 2} : Finset (Fin 9)) := by
      rw [← hgT, Finset.mem_map]
      rintro ⟨x, hxT, hxg⟩
      exact hw₀T (g.injective hxg ▸ hxT)
    have hgw3 : 3 ≤ (g w₀).1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hgw_nmem
      omega
    let z6 : Fin 6 := ⟨(g w₀).1 - 3, by omega⟩
    have hz6_eq : (⟨z6.1 + 3, by omega⟩ : Fin 9) = g w₀ := by
      ext; simp [z6]; omega
    have hgsz : g.symm ⟨z6.1 + 3, by omega⟩ = w₀ := by
      rw [hz6_eq, g.symm_apply_apply]
    have hz38' : degX (xOf C') ⟨z6.1 + 3, by omega⟩ = 38 := by
      rw [degX_mapPacking g hC'.1 ⟨z6.1 + 3, by omega⟩, hgsz]; exact hw₀38
    have hzrest' : ∀ v : Fin 9, v ≠ ⟨z6.1 + 3, by omega⟩ → degX (xOf C') v = 39 := fun v hv ↦ by
      rw [degX_mapPacking g hC'.1 v]
      exact hw₀rest (g.symm v) (fun h ↦ hv (g.symm.injective (h.trans hgsz.symm)))
    exact case3_from_T0 hC'p hcard' hx1' htrip' z6 (Or.inr ⟨hz38', hzrest'⟩)

/-- Combinatorial upper bound `T_{4,4}(9) ≤ 69`. -/
theorem packingNumber_4_4_9_le : packingNumber 4 4 9 ≤ 69 := by
  rw [packingNumber_le_iff]
  intro C hC
  by_contra hlt
  have hge70 : 70 ≤ C.card := by omega
  rcases exists_packing_trim (C.card - 70) hC (by omega) with ⟨C', hC', hcard'⟩
  by_cases hx3 : ∃ j : Fin 126, 3 ≤ xOf C' j
  · exact case1_false hC' hcard' hx3
  · have hx2 : ∀ j : Fin 126, xOf C' j ≤ 2 := fun j ↦ by
      by_contra h; exact hx3 ⟨j, by omega⟩
    by_cases heq2 : ∃ j : Fin 126, xOf C' j = 2
    · exact case2_false hC' hcard' hx2 heq2
    · have hx1 : ∀ j : Fin 126, xOf C' j ≤ 1 := fun j ↦ by
        have hle := hx2 j
        by_contra h
        exact heq2 ⟨j, by omega⟩
      exact case3_false hC' hcard' hx1

end Papers.arxiv_2203_02283
