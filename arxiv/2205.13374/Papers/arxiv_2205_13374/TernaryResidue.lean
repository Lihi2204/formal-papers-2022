module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Counting edges according
   to edge-type in $t$-ary trees", arXiv:2205.13374 (v1), https://arxiv.org/abs/2205.13374.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13374.ResidueClass

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ternary Down-Step Residue Classes and Figure 1 Subtree-Level Symmetries (Section 2)

Formalization of the ternary ($t = 3$) Section 2 residue-class analysis (`main.tex` lines 95–96)
of Helmut Prodinger, *"Counting edges according to edge-type in $t$-ary trees"*
(`arXiv:2205.13374v1`):

1. **Prefix height modulo `3` and `n = 3` non-separation (`ternaryPathSteps_prefixHeight_mod_three`,
   `middle_edge_residue_class_nonseparation`):**
   - Every step of `ternaryPathSteps tr` lies in `{-2, 1}`, so prefix height satisfies
     `h(k) ≡ k (mod 3)`.
   - The `n = 3` ternary trees `ternaryThreeLeftLeft` (`middleEdges = 0`) and
     `ternaryThreeMiddleMiddle` (`middleEdges = 2`) have identical `-2` down-step residue counts
     `(1, 1, 1)` modulo `3`, showing that individual trees do not separate edge types by down-step
     residue class alone.
2. **Ternary level-shift recurrence (`downStepResCount_node`, `downStepResCount_figure1PathPerm`,
   `downStepResCount_eq_permEdgeCounts`):**
   - Because Figure 1 places the left, middle, and right subtrees at base levels `1`, `2`, and `0`
     modulo `3`, decomposing `downStepResCount (.node cs) r` shifts the residue class by
     `shiftPerm1.symm`, `shiftPerm1`, and `id` respectively, plus `1` at `r = 2` for the third red
     down-step `-2`.
   - Inductively, `downStepResCount tr r = permEdgeCounts figure1PathPerm tr r +
     [tr ≠ nil ∧ r = 2]`, yielding `card_ternaryTrees_downStepResOne_eq_middleEdges` and
     `card_ternaryTrees_downStepResProfile`.
-/

public section

open Finset Combinatorics Combinatorics.TAryTree

namespace Papers.arxiv_2205_13374

/-! ### Prefix height modulo `3` for `ternaryPathSteps` -/

private theorem ternaryPathSteps_mem_pair (tr : TAryTree 3) (i : Fin (3 * tr.numNodes)) :
    ternaryPathSteps tr i = 1 ∨ ternaryPathSteps tr i = -2 := by
  induction tr with
  | nil => exact Fin.elim0 i
  | node cs ih =>
    rw [ternaryPathSteps_node]
    dsimp only
    split_ifs
    · rw [redStepLeft_def]; exact Or.inl rfl
    · exact ih 0 _
    · rw [redStepMiddle_def]; exact Or.inl rfl
    · exact ih 1 _
    · rw [redStepRight_def]; exact Or.inr rfl
    · exact ih 2 _

private theorem sum_fin_three_blocks (l0 l1 l2 : ℕ) (f : Fin (3 + l0 + l1 + l2) → ℤ) :
    (∑ u : Fin (3 + l0 + l1 + l2), f u) =
      f ⟨0, by omega⟩ + (∑ j : Fin l0, f ⟨1 + j.1, by omega⟩) +
      f ⟨1 + l0, by omega⟩ + (∑ j : Fin l1, f ⟨2 + l0 + j.1, by omega⟩) +
      f ⟨2 + l0 + l1, by omega⟩ + (∑ j : Fin l2, f ⟨3 + l0 + l1 + j.1, by omega⟩) := by
  let e : Fin ((l0 + 1) + ((l1 + 1) + (l2 + 1))) ≃ Fin (3 + l0 + l1 + l2) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  conv_lhs =>
    arg 1
    rw [Fin.sum_univ_succ]
  conv_lhs =>
    arg 2
    rw [Fin.sum_univ_add, Fin.sum_univ_succ]
    arg 2
    rw [Fin.sum_univ_succ]
  have h0 : e (Fin.castAdd ((l1 + 1) + (l2 + 1)) 0) = ⟨0, by omega⟩ := by ext; simp [e]
  have h1 : ∀ j : Fin l0, e (Fin.castAdd ((l1 + 1) + (l2 + 1)) j.succ) =
      ⟨1 + j.1, by omega⟩ := fun j ↦ by ext; simp [e]; omega
  have h2 : e (Fin.natAdd (l0 + 1) (Fin.castAdd (l2 + 1) 0)) = ⟨1 + l0, by omega⟩ := by
    ext; simp [e]; omega
  have h3 : ∀ j : Fin l1, e (Fin.natAdd (l0 + 1) (Fin.castAdd (l2 + 1) j.succ)) =
      ⟨2 + l0 + j.1, by omega⟩ := fun j ↦ by ext; simp [e]; omega
  have h4 : e (Fin.natAdd (l0 + 1) (Fin.natAdd (l1 + 1) 0)) = ⟨2 + l0 + l1, by omega⟩ := by
    ext; simp [e]; omega
  have h5 : ∀ j : Fin l2, e (Fin.natAdd (l0 + 1) (Fin.natAdd (l1 + 1) j.succ)) =
      ⟨3 + l0 + l1 + j.1, by omega⟩ := fun j ↦ by ext; simp [e]; omega
  rw [h0, h2, h4]
  simp_rw [h1, h3, h5]
  ring

private theorem ternaryPathSteps_prefixSum_nonneg (tr : TAryTree 3) :
    ∀ k ≤ 3 * tr.numNodes,
      (0 ≤ ∑ i : Fin (3 * tr.numNodes), if (i : ℕ) < k then ternaryPathSteps tr i else 0) ∧
      (∑ i : Fin (3 * tr.numNodes), ternaryPathSteps tr i) = 0 := by
  induction tr with
  | nil =>
    have hz : ∀ f : Fin (3 * (TAryTree.nil : TAryTree 3).numNodes) → ℤ,
        ∑ i : Fin (3 * (TAryTree.nil : TAryTree 3).numNodes), f i = 0 := fun f ↦
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (i.cast (by simp [numNodes_nil]))
    intro k _
    exact ⟨le_of_eq (hz _).symm, hz _⟩
  | node cs ih =>
    let l0 := 3 * (cs 0).numNodes
    let l1 := 3 * (cs 1).numNodes
    let l2 := 3 * (cs 2).numNodes
    have hN : 3 * (TAryTree.node cs).numNodes = 3 + l0 + l1 + l2 := by
      simp only [numNodes_node, Fin.sum_univ_three, l0, l1, l2]; omega
    have hsplit : ∀ k : ℕ,
        (∑ i : Fin (3 * (TAryTree.node cs).numNodes),
          if (i : ℕ) < k then ternaryPathSteps (.node cs) i else 0) =
        (if 0 < k then (1 : ℤ) else 0) +
        (∑ j : Fin l0, if 1 + j.1 < k then ternaryPathSteps (cs 0) j else 0) +
        (if 1 + l0 < k then (1 : ℤ) else 0) +
        (∑ j : Fin l1, if 2 + l0 + j.1 < k then ternaryPathSteps (cs 1) j else 0) +
        (if 2 + l0 + l1 < k then (-2 : ℤ) else 0) +
        (∑ j : Fin l2, if 3 + l0 + l1 + j.1 < k then ternaryPathSteps (cs 2) j else 0) := by
      intro k
      let e : Fin (3 + l0 + l1 + l2) ≃ Fin (3 * (TAryTree.node cs).numNodes) := finCongr hN.symm
      rw [← Equiv.sum_comp e, sum_fin_three_blocks]
      simp only [e, finCongr_apply, Fin.cast_mk]
      have hs_zero : ternaryPathSteps (.node cs) ⟨0, by omega⟩ = 1 := by
        rw [ternaryPathSteps_node]; dsimp only; rw [dite_eq_left rfl, redStepLeft_def]
      have hs0 : ∀ j : Fin l0, ternaryPathSteps (.node cs) ⟨1 + j.1, by omega⟩ =
          ternaryPathSteps (cs 0) j := fun j ↦ by
        rw [ternaryPathSteps_node]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; ext; dsimp; omega
      have hs_mid : ternaryPathSteps (.node cs) ⟨1 + l0, by omega⟩ = 1 := by
        rw [ternaryPathSteps_node]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl, redStepMiddle_def]
      have hs1 : ∀ j : Fin l1, ternaryPathSteps (.node cs) ⟨2 + l0 + j.1, by omega⟩ =
          ternaryPathSteps (cs 1) j := fun j ↦ by
        rw [ternaryPathSteps_node]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega)]
        congr 1; ext; dsimp; omega
      have hs_right : ternaryPathSteps (.node cs) ⟨2 + l0 + l1, by omega⟩ = -2 := by
        rw [ternaryPathSteps_node]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left rfl, redStepRight_def]
      have hs2 : ∀ j : Fin l2, ternaryPathSteps (.node cs) ⟨3 + l0 + l1 + j.1, by omega⟩ =
          ternaryPathSteps (cs 2) j := fun j ↦ by
        rw [ternaryPathSteps_node]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; ext; dsimp; omega
      rw [hs_zero, hs_mid, hs_right]
      simp_rw [hs0, hs1, hs2]
    have hshiftSum : ∀ (m a k : ℕ) (f : Fin m → ℤ),
        (∑ j : Fin m, if a + j.1 < k then f j else 0) =
          ∑ j : Fin m, if j.1 < k - a then f j else 0 := fun m a k f ↦
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j.1 < k - a
        · rw [ite_eq_left (by omega), ite_eq_left hj]
        · rw [ite_eq_right (by omega), ite_eq_right hj]
    have htot : (∑ i : Fin (3 * (TAryTree.node cs).numNodes), ternaryPathSteps (.node cs) i) =
        0 := by
      have hall : (∑ i : Fin (3 * (TAryTree.node cs).numNodes), ternaryPathSteps (.node cs) i) =
          ∑ i : Fin (3 * (TAryTree.node cs).numNodes),
            if (i : ℕ) < 3 * (TAryTree.node cs).numNodes then
              ternaryPathSteps (.node cs) i else 0 :=
        Finset.sum_congr rfl fun i _ ↦ (ite_eq_left i.isLt).symm
      rw [hall, hsplit (3 * (TAryTree.node cs).numNodes)]
      have s0 : (∑ j : Fin l0, if 1 + j.1 < 3 * (TAryTree.node cs).numNodes then
          ternaryPathSteps (cs 0) j else 0) = 0 :=
        (Finset.sum_congr rfl fun j _ ↦ ite_eq_left (by omega)).trans (ih 0 0 (Nat.zero_le _)).2
      have s1 : (∑ j : Fin l1, if 2 + l0 + j.1 < 3 * (TAryTree.node cs).numNodes then
          ternaryPathSteps (cs 1) j else 0) = 0 :=
        (Finset.sum_congr rfl fun j _ ↦ ite_eq_left (by omega)).trans (ih 1 0 (Nat.zero_le _)).2
      have s2 : (∑ j : Fin l2, if 3 + l0 + l1 + j.1 < 3 * (TAryTree.node cs).numNodes then
          ternaryPathSteps (cs 2) j else 0) = 0 :=
        (Finset.sum_congr rfl fun j _ ↦ ite_eq_left (by omega)).trans (ih 2 0 (Nat.zero_le _)).2
      rw [s0, s1, s2, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      ring
    intro k hk
    refine ⟨?_, htot⟩
    rw [hsplit k, hshiftSum l0 1 k, hshiftSum l1 (2 + l0) k, hshiftSum l2 (3 + l0 + l1) k]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k ≤ 1 + l0
      · have s0 : 0 ≤ ∑ j : Fin l0, if j.1 < k - 1 then ternaryPathSteps (cs 0) j else 0 :=
          (ih 0 (k - 1) (by omega)).1
        have z1 : k - (2 + l0) = 0 := by omega
        have z2 : k - (3 + l0 + l1) = 0 := by omega
        simp only [z1, z2, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
        rw [ite_eq_left (by omega : 0 < k), ite_eq_right (by omega : ¬(1 + l0 < k)),
          ite_eq_right (by omega : ¬(2 + l0 + l1 < k))]
        omega
      · by_cases hk2 : k ≤ 2 + l0 + l1
        · have s0 : (∑ j : Fin l0, if j.1 < k - 1 then ternaryPathSteps (cs 0) j else 0) = 0 :=
            (Finset.sum_congr rfl fun j _ ↦ ite_eq_left (by omega)).trans (ih 0 0 (Nat.zero_le _)).2
          have s1 : 0 ≤ ∑ j : Fin l1,
              if j.1 < k - (2 + l0) then ternaryPathSteps (cs 1) j else 0 :=
            (ih 1 (k - (2 + l0)) (by omega)).1
          have z2 : k - (3 + l0 + l1) = 0 := by omega
          simp only [z2, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
          rw [s0, ite_eq_left (by omega : 0 < k), ite_eq_left (by omega : 1 + l0 < k),
            ite_eq_right (by omega : ¬(2 + l0 + l1 < k))]
          omega
        · have s0 : (∑ j : Fin l0, if j.1 < k - 1 then ternaryPathSteps (cs 0) j else 0) = 0 :=
            (Finset.sum_congr rfl fun j _ ↦ ite_eq_left (by omega)).trans (ih 0 0 (Nat.zero_le _)).2
          have s1 : (∑ j : Fin l1, if j.1 < k - (2 + l0) then
              ternaryPathSteps (cs 1) j else 0) = 0 :=
            (Finset.sum_congr rfl fun j _ ↦ ite_eq_left (by omega)).trans (ih 1 0 (Nat.zero_le _)).2
          have s2 : 0 ≤ ∑ j : Fin l2,
              if j.1 < k - (3 + l0 + l1) then ternaryPathSteps (cs 2) j else 0 :=
            (ih 2 (k - (3 + l0 + l1)) (by omega)).1
          rw [s0, s1, ite_eq_left (by omega : 0 < k), ite_eq_left (by omega : 1 + l0 < k),
            ite_eq_left (by omega : 2 + l0 + l1 < k)]
          omega

/-- Because every step of `ternaryPathSteps tr` belongs to `{-2, 1}`, each step changes height by
`+1 (mod 3)`, so the prefix height after `k ≤
  3 * tr.numNodes` steps satisfies `h(k) ≡ k (mod 3)`. -/
theorem ternaryPathSteps_prefixHeight_mod_three (tr : TAryTree 3) {k : ℕ}
    (hk : k ≤ 3 * tr.numNodes) :
    (∑ i : Fin (3 * tr.numNodes),
      if (i : ℕ) < k then ternaryPathSteps tr i else 0).toNat % 3 = k % 3 := by
  have hmodZ : ∀ m ≤ 3 * tr.numNodes,
      (∑ i : Fin (3 * tr.numNodes),
        if (i : ℕ) < m then ternaryPathSteps tr i else 0) % 3 = (m : ℤ) % 3 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : m < 3 * tr.numNodes := by omega
      have hstep :
          (∑ i : Fin (3 * tr.numNodes),
            if (i : ℕ) < m + 1 then ternaryPathSteps tr i else 0) =
          (∑ i : Fin (3 * tr.numNodes),
            if (i : ℕ) < m then ternaryPathSteps tr i else 0) +
          ternaryPathSteps tr ⟨m, hlt⟩ := by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (3 * tr.numNodes)))
          (fun i ↦ if (i : ℕ) < m + 1 then ternaryPathSteps tr i else 0) (Finset.mem_univ ⟨m, hlt⟩)
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (3 * tr.numNodes)))
          (fun i ↦ if (i : ℕ) < m then ternaryPathSteps tr i else 0) (Finset.mem_univ ⟨m, hlt⟩)
        simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte, zero_add] at h1 h2
        rw [← h1, ← h2, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        by_cases him : i.1 < m
        · rw [ite_eq_left (by omega), ite_eq_left him]
        · rw [ite_eq_right (by omega), ite_eq_right him]
      rw [hstep]
      have hih := ih (by omega)
      rcases ternaryPathSteps_mem_pair tr ⟨m, hlt⟩ with hs | hs <;> rw [hs] <;> omega
  have hnonneg := (ternaryPathSteps_prefixSum_nonneg tr k hk).1
  have hZ := hmodZ k hk
  omega

/-! ### Ternary (`t = 3`) specialization and `n = 3` non-separation witness -/

private theorem ternaryPathSteps_eq_tAryPathSteps (tr : TAryTree 3) (i : Fin (3 * tr.numNodes)) :
    ternaryPathSteps tr i = tAryPathSteps 3 tr i := by
  induction tr with
  | nil => exact Fin.elim0 i
  | node cs ih =>
    let l0 := 3 * (cs 0).numNodes
    let l1 := 3 * (cs 1).numNodes
    let l2 := 3 * (cs 2).numNodes
    have hN : 3 * (TAryTree.node cs).numNodes = 3 + l0 + l1 + l2 := by
      simp only [numNodes_node, Fin.sum_univ_three, l0, l1, l2]; omega
    have hiLt : i.1 < 3 + l0 + l1 + l2 := hN ▸ i.isLt
    have hb0 : tAryBlockStart 3 cs 0 = 0 := tAryBlockStart_zero 3 cs
    have hb1 : tAryBlockStart 3 cs 1 = 1 + l0 := by
      have hs0 := tAryBlockStart_succ 3 cs 0; dsimp at hs0; rw [hs0, hb0]
    have hb2 : tAryBlockStart 3 cs 2 = 2 + l0 + l1 := by
      have hs1 := tAryBlockStart_succ 3 cs 1; dsimp at hs1; rw [hs1, hb1]; dsimp [l1]; ring
    rw [ternaryPathSteps_node]
    dsimp only
    split_ifs with h0 h1 h2 h3 h4
    · have hi : i =
          ⟨tAryBlockStart 3 cs (0 : Fin 3).1, by change tAryBlockStart 3 cs 0 < _; omega⟩ := by
        ext; change i.1 = tAryBlockStart 3 cs 0; omega
      conv_rhs => rw [hi, tAryPathSteps_node_sep]
      rw [redStepLeft_def]; rfl
    · let m : Fin (3 * (cs 0).numNodes) := ⟨i.1 - 1, by dsimp [l0] at *; omega⟩
      have hi : i = ⟨tAryBlockStart 3 cs (0 : Fin 3).1 + 1 + m.1, by
          change tAryBlockStart 3 cs 0 + 1 + m.1 < _; rw [hb0, hN]; dsimp [m]; omega⟩ := by
        ext; change i.1 = tAryBlockStart 3 cs 0 + 1 + m.1; rw [hb0]; dsimp [m]; omega
      conv_rhs => rw [hi, tAryPathSteps_node_child]
      exact ih 0 m
    · have hi : i =
          ⟨tAryBlockStart 3 cs (1 : Fin 3).1, by change tAryBlockStart 3 cs 1 < _; omega⟩ := by
        ext; change i.1 = tAryBlockStart 3 cs 1; omega
      conv_rhs => rw [hi, tAryPathSteps_node_sep]
      rw [redStepMiddle_def]; rfl
    · let m : Fin (3 * (cs 1).numNodes) := ⟨i.1 - (2 + l0), by dsimp [l1] at *; omega⟩
      have hi : i = ⟨tAryBlockStart 3 cs (1 : Fin 3).1 + 1 + m.1, by
          change tAryBlockStart 3 cs 1 + 1 + m.1 < _; rw [hb1, hN]; dsimp [m]; omega⟩ := by
        ext; change i.1 = tAryBlockStart 3 cs 1 + 1 + m.1; rw [hb1]; dsimp [m]; omega
      conv_rhs => rw [hi, tAryPathSteps_node_child]
      exact ih 1 m
    · have hi : i =
          ⟨tAryBlockStart 3 cs (2 : Fin 3).1, by change tAryBlockStart 3 cs 2 < _; omega⟩ := by
        ext; change i.1 = tAryBlockStart 3 cs 2; omega
      conv_rhs => rw [hi, tAryPathSteps_node_sep]
      rw [redStepRight_def]; rfl
    · let m : Fin (3 * (cs 2).numNodes) := ⟨i.1 - (3 + l0 + l1), by dsimp [l2] at *; omega⟩
      have hi : i = ⟨tAryBlockStart 3 cs (2 : Fin 3).1 + 1 + m.1, by
          change tAryBlockStart 3 cs 2 + 1 + m.1 < _; rw [hb2, hN]; dsimp [m]; omega⟩ := by
        ext; change i.1 = tAryBlockStart 3 cs 2 + 1 + m.1; rw [hb2]; dsimp [m]; omega
      conv_rhs => rw [hi, tAryPathSteps_node_child]
      exact ih 2 m

private theorem downStepResCount_eq_tAryDownStepResCount (tr : TAryTree 3) (r : Fin 3) :
    downStepResCount tr r = tAryDownStepResCount 3 tr r := by
  rw [downStepResCount_def, tAryDownStepResCount_def]
  simp only [ternaryPathSteps_eq_tAryPathSteps]
  rfl

private theorem figure1StepPerm_eq_tAryLevelStepPerm_symm (j : Fin 3) :
    figure1StepPerm j = (tAryLevelStepPerm 3 (by decide) j).symm := by
  fin_cases j <;> ext r <;> fin_cases r <;> rfl

private theorem figure1PathPerm_eq_tAryLevelPathPerm (p : List (Fin 3)) :
    figure1PathPerm p = tAryLevelPathPerm 3 (by decide) p := by
  rw [figure1PathPerm_def, tAryLevelPathPerm_def]
  simp only [figure1StepPerm_eq_tAryLevelStepPerm_symm]

@[simp]
theorem downStepResCount_nil (r : Fin 3) : downStepResCount .nil r = 0 := by
  rw [downStepResCount_eq_tAryDownStepResCount, tAryDownStepResCount_nil]

/-- **Ternary level-shift recurrence for `-2` down-step residue classes (`main.tex` line 95):**
because Figure 1 places the left, middle, and right subtrees at base heights `1`, `2`, and `0`
modulo `3`, their `-2` down-step residue classes shift by `shiftPerm1.symm`, `shiftPerm1`, and
`id`, with `+1` at `r = 2` for the third red down-step. -/
theorem downStepResCount_node (cs : Fin 3 → TAryTree 3) (r : Fin 3) :
    downStepResCount (.node cs) r =
      downStepResCount (cs 0) (shiftPerm1.symm r) +
      downStepResCount (cs 1) (shiftPerm1 r) +
      downStepResCount (cs 2) r +
      (if r = 2 then 1 else 0) := by
  simp only [downStepResCount_eq_tAryDownStepResCount]
  rw [tAryDownStepResCount_node (by decide : 2 ≤ 3), Fin.sum_univ_three]
  have h0 : (tAryLevelStepPerm 3 (by decide) 0).symm r = shiftPerm1.symm r := by
    fin_cases r <;> rfl
  have h1 : (tAryLevelStepPerm 3 (by decide) 1).symm r = shiftPerm1 r := by
    fin_cases r <;> rfl
  have h2 : (tAryLevelStepPerm 3 (by decide) 2).symm r = r := by
    fin_cases r <;> rfl
  have hr2 : (if r.1 = 2 then (1 : ℕ) else 0) = if r = 2 then 1 else 0 := by
    fin_cases r <;> rfl
  rw [h0, h1, h2, hr2]

/-- **Non-separation by `-2` down-step residue classes (`main.tex` lines 95–96):**
the `n = 3` ternary trees `ternaryThreeLeftLeft` (`0` middle edges) and `ternaryThreeMiddleMiddle`
(`2` middle edges) have identical `-2` down-step residue counts `(1, 1, 1)` modulo `3`. -/
theorem middle_edge_residue_class_nonseparation :
    ternaryThreeLeftLeft.numNodes = 3 ∧
    ternaryThreeMiddleMiddle.numNodes = 3 ∧
    middleEdges ternaryThreeLeftLeft = 0 ∧
    middleEdges ternaryThreeMiddleMiddle = 2 ∧
    (∀ r : Fin 3,
      downStepResCount ternaryThreeLeftLeft r =
        downStepResCount ternaryThreeMiddleMiddle r) := by
  refine ⟨rfl, rfl, ?_, ?_, fun r ↦ ?_⟩
  · rw [middleEdges_def, ternaryThreeLeftLeft_def, ternaryTwoLeft_def, corolla_def]
    simp [edgeCount_node, Fin.sum_univ_three]
  · rw [middleEdges_def, ternaryThreeMiddleMiddle_def, ternaryTwoMiddle_def, corolla_def]
    simp [edgeCount_node, Fin.sum_univ_three, reduceCtorEq]
  · fin_cases r <;>
      · rw [ternaryThreeLeftLeft_def, ternaryThreeMiddleMiddle_def, ternaryTwoLeft_def,
          ternaryTwoMiddle_def, corolla_def]
        simp [downStepResCount_node]

/-- Node-path invariant connecting `downStepResCount` along `figure1PathPerm p` to
`permEdgeCountAux figure1PathPerm p`. -/
theorem downStepResCount_figure1PathPerm (p : List (Fin 3)) (tr : TAryTree 3) (r : Fin 3) :
    downStepResCount tr (figure1PathPerm p r) =
      permEdgeCountAux figure1PathPerm p tr r +
        (if tr = .nil then 0 else if figure1PathPerm p r = 2 then 1 else 0) := by
  simp only [downStepResCount_eq_tAryDownStepResCount, figure1PathPerm_eq_tAryLevelPathPerm]
  rw [tAryDownStepResCount_levelPathPerm (by decide : 2 ≤ 3),
    ← funext figure1PathPerm_eq_tAryLevelPathPerm]
  congr 1
  by_cases hnil : tr = .nil
  · simp [hnil]
  · rw [ite_eq_right hnil, ite_eq_right hnil]
    generalize figure1PathPerm p r = q
    fin_cases q <;> rfl

/-- **Exact ternary residue-class formula (`main.tex` lines 95–96):**
for every ternary tree `tr` and `r : Fin 3`, `downStepResCount tr r` equals
`permEdgeCounts figure1PathPerm tr r + (if tr = .nil then 0 else if r = 2 then 1 else 0)`. -/
theorem downStepResCount_eq_permEdgeCounts (tr : TAryTree 3) (r : Fin 3) :
    downStepResCount tr r =
      permEdgeCounts figure1PathPerm tr r +
        (if tr = .nil then 0 else if r = 2 then 1 else 0) := by
  have h := downStepResCount_figure1PathPerm [] tr r
  simp only [figure1PathPerm_nil, Equiv.refl_apply] at h
  rw [permEdgeCounts_apply]
  exact h

/-- **Justification of middle-edge counting via down-step residue class `1 mod 3`:**
for all `n, k : ℕ`, the number of ternary trees with `n` internal nodes and `k` down-steps `-2`
at indices `≡ 1 (mod 3)` equals $T(n, k)$, the number of ternary trees with `n` internal nodes and
`k` middle edges. -/
theorem card_ternaryTrees_downStepResOne_eq_middleEdges (n k : ℕ) :
    Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ downStepResCount tr 1 = k } =
      Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } := by
  simp only [downStepResCount_eq_tAryDownStepResCount, middleEdges_def]
  exact card_tAryTrees_downStepRes_eq_edgeCount (by decide : 2 ≤ 3) (r := 1) (by decide) n k

/-- **Ternary joint down-step residue-class profile enumeration:**
for $n \ge 1$ and $a_0 + a_1 + a_2 = n - 1$, the number of ternary trees with `n` internal nodes
whose `-2` down-steps have residue counts `(a₀, a₁, a₂ + 1)` modulo `3` equals
$\bigl(\binom{n}{a_0} \binom{n}{a_1} \binom{n}{a_2}\bigr) / n$. -/
theorem card_ternaryTrees_downStepResProfile {n : ℕ} (hn : 1 ≤ n) (a₀ a₁ a₂ : ℕ)
    (ha : a₀ + a₁ + a₂ = n - 1) :
    Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧
        downStepResCount tr 0 = a₀ ∧
        downStepResCount tr 1 = a₁ ∧
        downStepResCount tr 2 = a₂ + 1 } =
      (n.choose a₀ * n.choose a₁ * n.choose a₂) / n := by
  let a : Fin 3 → ℕ := ![a₀, a₁, a₂]
  have ha_sum : ∑ i : Fin 3, a i = n - 1 := by
    simp [a, Fin.sum_univ_three, ha]
  let e : { tr : TAryTree 3 // tr.numNodes = n ∧
        downStepResCount tr 0 = a₀ ∧
        downStepResCount tr 1 = a₁ ∧
        downStepResCount tr 2 = a₂ + 1 } ≃
      { tr : TAryTree 3 // tr.numNodes = n ∧
        ∀ r : Fin 3, tAryDownStepResCount 3 tr r = a r + (if r.1 = 2 then 1 else 0) } :=
    { toFun x := ⟨x.1, x.2.1, fun r ↦ by
        rw [← downStepResCount_eq_tAryDownStepResCount]
        fin_cases r
        · exact x.2.2.1
        · exact x.2.2.2.1
        · exact x.2.2.2.2⟩
      invFun y := ⟨y.1, y.2.1,
        by simpa [a, downStepResCount_eq_tAryDownStepResCount] using y.2.2 0,
        by simpa [a, downStepResCount_eq_tAryDownStepResCount] using y.2.2 1,
        by simpa [a, downStepResCount_eq_tAryDownStepResCount] using y.2.2 2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr e, card_tAryTrees_downStepResProfile (by decide : 2 ≤ 3) hn a ha_sum]
  simp [a, Fin.prod_univ_three, mul_assoc]

end Papers.arxiv_2205_13374
