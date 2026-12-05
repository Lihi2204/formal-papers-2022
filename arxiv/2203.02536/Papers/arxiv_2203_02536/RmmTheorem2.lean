module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.RmmInputReuses
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2, Algorithm 1, Lemma 8, and Literal-Formula Witnesses

This module assembles the cross-call reuse formulas from `RmmTemporaries` and `RmmInputReuses`
to prove **Theorem 2** (`rmm_reuseDistMultiset_eq`), **Algorithm 1**
(`computeRmmRdd_eq_trace_count`), and **Lemma 8** (`rmm_level_reuse_counts`) of `arXiv:2203.02536`
(`main.tex` lines 520–571), along with compiling counterexample
witnesses for the literal Lemma 5 and Lemma 6 printings (`lemma5_literal_discrepancy_at_2`,
`lemma6_literal_discrepancy_at_4`).
-/

public section

namespace Papers.arxiv_2203_02536

section RmmTheorem2

/-! ### Part 3: Theorem 2, Algorithm 1, Lemma 4, and Literal Formula Witnesses -/

private theorem addLoop_disj_prefix (k : ℕ) (c₁ c₂ : Fin 8) (cr cc : ℕ)
    (P : List RmmAddr)
    (hP : ∀ x ∈ P.toFinset,
      (∃ r c, x = RmmAddr.A r c) ∨ (∃ r c, x = RmmAddr.B r c) ∨
      (∃ c' : Fin 8, ∃ q r' c'', x = RmmAddr.T (c' :: q) r' c'' ∧ c' ≠ c₁ ∧ c' ≠ c₂) ∨
      (∃ r' c', x = RmmAddr.T [] r' c' ∧
        ¬ (cr ≤ r' ∧ r' < cr + 2 ^ k ∧ cc ≤ c' ∧ c' < cc + 2 ^ k))) :
    Disjoint P.toFinset (rmmAddLoop [c₁] [c₂] [] cr cc (2 ^ k)).toFinset := by
  rw [rmmAddLoop_toFinset, Finset.disjoint_left]
  intro x hxP hxA
  simp only [Finset.mem_union] at hxA
  rcases hP x hxP with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨c', q, r', c'', rfl, hc1, hc2⟩ |
      ⟨r', c'', rfl, hout⟩
  · rcases hxA with (h | h) | h
    · rcases mem_rmmOutSet.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
    · rcases mem_rmmOutSet.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
    · rcases mem_rmmOutSetOff.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases hxA with (h | h) | h
    · rcases mem_rmmOutSet.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
    · rcases mem_rmmOutSet.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
    · rcases mem_rmmOutSetOff.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases hxA with (h | h) | h
    · rcases mem_rmmOutSet.mp h with ⟨_, _, _, _, hEq⟩
      simp only [RmmAddr.T.injEq, List.cons.injEq] at hEq; exact hc1 hEq.1.1
    · rcases mem_rmmOutSet.mp h with ⟨_, _, _, _, hEq⟩
      simp only [RmmAddr.T.injEq, List.cons.injEq] at hEq; exact hc2 hEq.1.1
    · rcases mem_rmmOutSetOff.mp h with ⟨_, _, _, _, hEq⟩
      simp only [RmmAddr.T.injEq] at hEq; cases hEq.1
  · rcases hxA with (h | h) | h
    · rcases mem_rmmOutSet.mp h with ⟨_, _, _, _, hEq⟩
      simp only [RmmAddr.T.injEq] at hEq; cases hEq.1
    · rcases mem_rmmOutSet.mp h with ⟨_, _, _, _, hEq⟩
      simp only [RmmAddr.T.injEq] at hEq; cases hEq.1
    · rcases mem_rmmOutSetOff.mp h with ⟨r, hr, c, hc, hEq⟩
      simp only [RmmAddr.T.injEq] at hEq; exact hout ⟨by omega, by omega, by omega, by omega⟩

private theorem rmmCall_mem_classify (k : ℕ) (c : Fin 8) (ar ac br bc : ℕ) {x : RmmAddr}
    (hx : x ∈ (rmmCall k [c] ar ac br bc).toFinset) :
    (∃ r c', x = RmmAddr.A r c') ∨ (∃ r c', x = RmmAddr.B r c') ∨
    (∃ q r' c', x = RmmAddr.T (c :: q) r' c') := by
  rw [rmmCall_toFinset_eq] at hx
  simp only [Finset.mem_union] at hx
  rcases hx with (hA | hB) | hT
  · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, rfl⟩; exact Or.inl ⟨_, _, rfl⟩
  · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, rfl⟩; exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  · rcases mem_rmmTempSet_prefix hT with ⟨q, r', c', rfl⟩; exact Or.inr (Or.inr ⟨q, r', c', rfl⟩)

private theorem not_mem_rmmCall_T_head_ne {k : ℕ} {c c' : Fin 8} {ar ac br bc : ℕ}
    {q : List (Fin 8)} {r col : ℕ} (hne : c' ≠ c) :
    RmmAddr.T (c' :: q) r col ∉ (rmmCall k [c] ar ac br bc).toFinset := by
  intro hx
  rcases rmmCall_mem_classify k c ar ac br bc hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
  · exact RmmAddr.noConfusion h
  · exact RmmAddr.noConfusion h
  · simp only [RmmAddr.T.injEq, List.cons.injEq] at h; exact hne h.1.1

private theorem not_mem_rmmAddLoop_T_head_ne {c₁ c₂ c' : Fin 8} {cr cc h : ℕ}
    {q : List (Fin 8)} {r col : ℕ} (h1 : c' ≠ c₁) (h2 : c' ≠ c₂) :
    RmmAddr.T (c' :: q) r col ∉ (rmmAddLoop [c₁] [c₂] [] cr cc h).toFinset := by
  rw [rmmAddLoop_toFinset]
  intro hx
  simp only [Finset.mem_union] at hx
  rcases hx with (hm | hm) | hm
  · rcases mem_rmmOutSet.mp hm with ⟨_, _, _, _, hEq⟩
    simp only [RmmAddr.T.injEq, List.cons.injEq] at hEq; exact h1 hEq.1.1
  · rcases mem_rmmOutSet.mp hm with ⟨_, _, _, _, hEq⟩
    simp only [RmmAddr.T.injEq, List.cons.injEq] at hEq; exact h2 hEq.1.1
  · rcases mem_rmmOutSetOff.mp hm with ⟨_, _, _, _, hEq⟩
    simp only [RmmAddr.T.injEq] at hEq; cases hEq.1

private theorem not_mem_rmmCall_A_toFinset {k : ℕ} {c : Fin 8} {ar ac br bc r col : ℕ}
    (hout : ¬ (ar ≤ r ∧ r < ar + 2 ^ k ∧ ac ≤ col ∧ col < ac + 2 ^ k)) :
    RmmAddr.A r col ∉ (rmmCall k [c] ar ac br bc).toFinset := by
  rw [List.mem_toFinset, mem_rmmCall_A_iff]; exact hout

private theorem not_mem_rmmCall_B_toFinset {k : ℕ} {c : Fin 8} {ar ac br bc r col : ℕ}
    (hout : ¬ (br ≤ r ∧ r < br + 2 ^ k ∧ bc ≤ col ∧ col < bc + 2 ^ k)) :
    RmmAddr.B r col ∉ (rmmCall k [c] ar ac br bc).toFinset := by
  rw [List.mem_toFinset, mem_rmmCall_B_iff]; exact hout

private theorem not_mem_rmmAddLoop_A_toFinset {p₁ p₂ pOut : List (Fin 8)} {cr cc h r col : ℕ} :
    RmmAddr.A r col ∉ (rmmAddLoop p₁ p₂ pOut cr cc h).toFinset := by
  rw [List.mem_toFinset]; exact not_mem_rmmAddLoop_A p₁ p₂ pOut cr cc h r col

private theorem not_mem_rmmAddLoop_B_toFinset {p₁ p₂ pOut : List (Fin 8)} {cr cc h r col : ℕ} :
    RmmAddr.B r col ∉ (rmmAddLoop p₁ p₂ pOut cr cc h).toFinset := by
  rw [List.mem_toFinset]; exact not_mem_rmmAddLoop_B p₁ p₂ pOut cr cc h r col

private def rmmPrefix9 (k : ℕ) : List RmmAddr :=
  let h := 2 ^ k
  rmmCall k [0] 0 0 0 0 ++ rmmCall k [1] 0 h h 0 ++ rmmAddLoop [0] [1] [] 0 0 h ++
  rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++ rmmAddLoop [2] [3] [] 0 h h ++
  rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++ rmmAddLoop [4] [5] [] h 0 h

private theorem not_mem_rmmPrefix9_T {k : ℕ} {c : Fin 8} {q : List (Fin 8)} {r' c' : ℕ}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hc4 : c ≠ 4) (hc5 : c ≠ 5) :
    RmmAddr.T (c :: q) r' c' ∉ (rmmPrefix9 k).toFinset := by
  simp only [rmmPrefix9, List.toFinset_append, Finset.mem_union, not_or]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨not_mem_rmmCall_T_head_ne hc0, not_mem_rmmCall_T_head_ne hc1⟩,
    not_mem_rmmAddLoop_T_head_ne hc0 hc1⟩, not_mem_rmmCall_T_head_ne hc2⟩,
    not_mem_rmmCall_T_head_ne hc3⟩, not_mem_rmmAddLoop_T_head_ne hc2 hc3⟩,
    not_mem_rmmCall_T_head_ne hc4⟩, not_mem_rmmCall_T_head_ne hc5⟩,
    not_mem_rmmAddLoop_T_head_ne hc4 hc5⟩

private theorem rmm_hcrC6 (k : ℕ) :
    let h := 2 ^ k
    crossReuseMultiset (rmmPrefix9 k) (rmmCall k [6] h 0 0 h) =
      ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmF k p.1 p.2) +
      ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k p.1 (p.2 + h)) := by
  intro h
  rw [crossReuseMultiset_eq_map]
  have hinter : (rmmPrefix9 k).toFinset ∩ (rmmCall k [6] h 0 0 h).toFinset =
      rmmBlockA h 0 h ∪ rmmBlockB 0 h h := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxL, hxR⟩
      rw [rmmCall_toFinset_eq] at hxR; simp only [Finset.mem_union] at hxR
      rcases hxR with (hA | hB) | hT
      · exact Or.inl hA
      · exact Or.inr hB
      · exfalso
        rcases mem_rmmTempSet_prefix hT with ⟨q, r', c', rfl⟩
        simp only [List.cons_append, List.nil_append] at hxL
        exact not_mem_rmmPrefix9_T (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hxL
    · rintro (hA | hB)
      · dsimp only [h] at hA
        refine ⟨?_, by rw [rmmCall_toFinset_eq]; simp only [Finset.mem_union]; tauto⟩
        simp only [rmmPrefix9, List.toFinset_append, Finset.mem_union, rmmCall_toFinset_eq]
        tauto
      · dsimp only [h] at hB
        refine ⟨?_, by rw [rmmCall_toFinset_eq]; simp only [Finset.mem_union]; tauto⟩
        simp only [rmmPrefix9, List.toFinset_append, Finset.mem_union, rmmCall_toFinset_eq]
        tauto
  rw [hinter, finset_union_val_of_disjoint rmmBlockA_disjoint_B, Multiset.map_add,
    rmmBlockA_val_map_eq, rmmBlockB_val_map_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Multiset.map_congr rfl
    intro ⟨i, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    have hmem4 : RmmAddr.A (h + i) j ∈ rmmCall k [4] h 0 0 0 :=
      (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
    have hsuf_eq : suffixFromLast (rmmPrefix9 k) (RmmAddr.A (h + i) j) =
        suffixFromLast (rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++
          rmmAddLoop [4] [5] [] h 0 h) (RmmAddr.A (h + i) j) := by
      have hsplit : rmmPrefix9 k =
          (rmmCall k [0] 0 0 0 0 ++ rmmCall k [1] 0 h h 0 ++ rmmAddLoop [0] [1] [] 0 0 h ++
            rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++ rmmAddLoop [2] [3] [] 0 h h) ++
          (rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++ rmmAddLoop [4] [5] [] h 0 h) := by
        simp [rmmPrefix9, h, List.append_assoc]
      rw [hsplit]
      exact suffixFromLast_append_of_mem_right (by simp [hmem4])
    simp only [Nat.zero_add]
    rw [hsuf_eq]
    exact rmm_a_reuse_left k 4 5 6 (by decide) (by decide) (by decide) h h hi hj
  · apply Multiset.map_congr rfl
    intro ⟨i, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    simpa only [Nat.zero_add, rmmPrefix9] using rmm_b_reuse_C6 k hi hj

private theorem rmm_hcrC7 (k : ℕ) :
    let h := 2 ^ k
    crossReuseMultiset (rmmPrefix9 k ++ rmmCall k [6] h 0 0 h) (rmmCall k [7] h h h h) =
      ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmF k p.1 (p.2 + h)) +
      ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k (p.1 + h) (p.2 + h)) := by
  intro h
  rw [crossReuseMultiset_eq_map]
  have hinter : (rmmPrefix9 k ++ rmmCall k [6] h 0 0 h).toFinset ∩
      (rmmCall k [7] h h h h).toFinset = rmmBlockA h h h ∪ rmmBlockB h h h := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxL, hxR⟩
      rw [rmmCall_toFinset_eq] at hxR; simp only [Finset.mem_union] at hxR
      rcases hxR with (hA | hB) | hT
      · exact Or.inl hA
      · exact Or.inr hB
      · exfalso
        rcases mem_rmmTempSet_prefix hT with ⟨q, r', c', rfl⟩
        simp only [List.toFinset_append, Finset.mem_union,
          List.cons_append, List.nil_append] at hxL
        rcases hxL with hL | hR
        · exact not_mem_rmmPrefix9_T (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) hL
        · exact not_mem_rmmCall_T_head_ne (by decide) hR
    · rintro (hA | hB)
      · dsimp only [h] at hA
        refine ⟨?_, by rw [rmmCall_toFinset_eq]; simp only [Finset.mem_union]; tauto⟩
        simp only [rmmPrefix9, List.toFinset_append, Finset.mem_union, rmmCall_toFinset_eq]
        tauto
      · dsimp only [h] at hB
        refine ⟨?_, by rw [rmmCall_toFinset_eq]; simp only [Finset.mem_union]; tauto⟩
        simp only [rmmPrefix9, List.toFinset_append, Finset.mem_union, rmmCall_toFinset_eq]
        tauto
  rw [hinter, finset_union_val_of_disjoint rmmBlockA_disjoint_B, Multiset.map_add,
    rmmBlockA_val_map_eq, rmmBlockB_val_map_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Multiset.map_congr rfl
    intro ⟨i, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    have hmem5 : RmmAddr.A (h + i) (h + j) ∈ rmmCall k [5] h h h 0 :=
      (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
    have hsuf_eq : suffixFromLast (rmmPrefix9 k ++ rmmCall k [6] h 0 0 h)
          (RmmAddr.A (h + i) (h + j)) =
        suffixFromLast (rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++
          rmmAddLoop [4] [5] [] h 0 h ++ rmmCall k [6] h 0 0 h)
          (RmmAddr.A (h + i) (h + j)) := by
      have hsplit : rmmPrefix9 k ++ rmmCall k [6] h 0 0 h =
          (rmmCall k [0] 0 0 0 0 ++ rmmCall k [1] 0 h h 0 ++ rmmAddLoop [0] [1] [] 0 0 h ++
            rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++ rmmAddLoop [2] [3] [] 0 h h) ++
          (rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++ rmmAddLoop [4] [5] [] h 0 h ++
            rmmCall k [6] h 0 0 h) := by
        simp [rmmPrefix9, h, List.append_assoc]
      rw [hsplit]
      exact suffixFromLast_append_of_mem_right (by simp [hmem5])
    rw [hsuf_eq]
    exact rmm_a_reuse_right k 4 5 6 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h h hi hj
  · apply Multiset.map_congr rfl
    intro ⟨i, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    simpa only [rmmPrefix9] using rmm_b_reuse_C7 k hi hj

/-- **Theorem 2 (`thm:rds`, `main.tex:537-548`)**: the exact multiset of all finite reuse
distances of the `2^k × 2^k` RMM access trace `rmmTrace k` equals the symbolic multiset
`rmmReuseDistMultiset k` summed over all levels `m < k`. -/
theorem rmm_reuseDistMultiset_eq (k : ℕ) :
    reuseDistMultiset (rmmTrace k) = rmmReuseDistMultiset k := by
  induction k with
  | zero =>
    have hnodup : (rmmTrace 0).Nodup := by
      rw [rmmTrace_zero]; simp [List.nodup_cons]
    rw [reuseDistMultiset_of_nodup hnodup]
    rfl
  | succ k ih =>
    let h := 2 ^ k
    let C0 := rmmCall k [0] 0 0 0 0
    let C1 := rmmCall k [1] 0 h h 0
    let A01 := rmmAddLoop [0] [1] [] 0 0 h
    let C2 := rmmCall k [2] 0 0 0 h
    let C3 := rmmCall k [3] 0 h h h
    let A23 := rmmAddLoop [2] [3] [] 0 h h
    let C4 := rmmCall k [4] h 0 0 0
    let C5 := rmmCall k [5] h h h 0
    let A45 := rmmAddLoop [4] [5] [] h 0 h
    let C6 := rmmCall k [6] h 0 0 h
    let C7 := rmmCall k [7] h h h h
    let A67 := rmmAddLoop [6] [7] [] h h h
    have htr : rmmTrace (k + 1) =
        C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 ++ A67 :=
      rmmTrace_succ k
    have hno01 : reuseDistMultiset A01 = 0 :=
      reuseDistMultiset_of_nodup (rmmAddLoop_nodup (by decide) (by decide) (by decide) ..)
    have hno23 : reuseDistMultiset A23 = 0 :=
      reuseDistMultiset_of_nodup (rmmAddLoop_nodup (by decide) (by decide) (by decide) ..)
    have hno45 : reuseDistMultiset A45 = 0 :=
      reuseDistMultiset_of_nodup (rmmAddLoop_nodup (by decide) (by decide) (by decide) ..)
    have hno67 : reuseDistMultiset A67 = 0 :=
      reuseDistMultiset_of_nodup (rmmAddLoop_nodup (by decide) (by decide) (by decide) ..)
    have hcr01 : crossReuseMultiset C0 C1 = 0 := by
      apply crossReuseMultiset_eq_zero_of_disjoint
      rw [rmmCall_toFinset_eq, rmmCall_toFinset_eq]
      simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨⟨⟨rmmBlockA_disjoint_of_range (by omega), rmmBlockA_disjoint_B.symm⟩,
                rmmBlockA_disjoint_tempSet.symm⟩,
               ⟨⟨rmmBlockA_disjoint_B, rmmBlockB_disjoint_of_range (by omega)⟩,
                rmmBlockB_disjoint_tempSet.symm⟩⟩,
              ⟨⟨rmmBlockA_disjoint_tempSet, rmmBlockB_disjoint_tempSet⟩,
               rmmTempSet_disjoint_siblings (path := []) (by decide)⟩⟩
    let msT1 : Multiset ℕ :=
      (Finset.range h ×ˢ Finset.range h).val.map fun p ↦ dt1 h p.1 p.2
    let msT2 : Multiset ℕ :=
      (Finset.range h ×ˢ Finset.range h).val.map fun p ↦ dt2Exact h p.1 p.2
    have hcrA01 : crossReuseMultiset (C0 ++ C1) A01 = msT1 + msT2 :=
      rmm_add_crossReuseMultiset k
    have hcrA23 : crossReuseMultiset (C0 ++ C1 ++ A01 ++ C2 ++ C3) A23 = msT1 + msT2 := by
      rw [show C0 ++ C1 ++ A01 ++ C2 ++ C3 = (C0 ++ C1 ++ A01) ++ (C2 ++ C3) by
        simp [List.append_assoc]]
      rw [crossReuseMultiset_append_left_disjoint]
      · have hsym := rmm_add_symmetry k [] (c₁ := 2) (c₂ := 3) (by decide) 0 0 0 h 0 h
        simpa only [List.nil_append, Nat.zero_add, h, C0, C1, A01, C2, C3, A23, hcrA01] using hsym
      · apply addLoop_disj_prefix k 2 3 0 h
        intro x hx
        simp only [List.toFinset_append, Finset.mem_union, A01, rmmAddLoop_toFinset] at hx
        rcases hx with (h0 | h1) | ((h0' | h1') | hr)
        · rcases rmmCall_mem_classify k 0 0 0 0 0 h0 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨0, q, r', c', rfl, by decide, by decide⟩))
        · rcases rmmCall_mem_classify k 1 0 h h 0 h1 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨1, q, r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h0' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨0, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h1' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨1, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSetOff.mp hr with ⟨r', hr', c', hc', rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨0 + r', 0 + c', rfl, by omega⟩))
    have hcrA45 : crossReuseMultiset (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5) A45 =
        msT1 + msT2 := by
      rw [show C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5 =
          (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23) ++ (C4 ++ C5) by simp [List.append_assoc]]
      rw [crossReuseMultiset_append_left_disjoint]
      · have hsym := rmm_add_symmetry k [] (c₁ := 4) (c₂ := 5) (by decide) h 0 0 0 h 0
        simpa only [List.nil_append, Nat.zero_add, h, C0, C1, A01, C4, C5, A45, hcrA01] using hsym
      · apply addLoop_disj_prefix k 4 5 h 0
        intro x hx
        simp only [List.toFinset_append, Finset.mem_union, A01, A23, rmmAddLoop_toFinset] at hx
        rcases hx with (((((h0 | h1) | ((h0' | h1') | hr1)) | h2) | h3) | ((h2' | h3') | hr2))
        · rcases rmmCall_mem_classify k 0 0 0 0 0 h0 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨0, q, r', c', rfl, by decide, by decide⟩))
        · rcases rmmCall_mem_classify k 1 0 h h 0 h1 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨1, q, r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h0' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨0, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h1' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨1, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSetOff.mp hr1 with ⟨r', hr', c', hc', rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨0 + r', 0 + c', rfl, by omega⟩))
        · rcases rmmCall_mem_classify k 2 0 0 0 h h2 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨2, q, r', c', rfl, by decide, by decide⟩))
        · rcases rmmCall_mem_classify k 3 0 h h h h3 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨3, q, r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h2' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨2, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h3' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨3, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSetOff.mp hr2 with ⟨r', hr', c', hc', rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨0 + r', h + c', rfl, by omega⟩))
    have hcrA67 : crossReuseMultiset
        (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7) A67 =
        msT1 + msT2 := by
      rw [show C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 =
          (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5 ++ A45) ++ (C6 ++ C7) by
        simp [List.append_assoc]]
      rw [crossReuseMultiset_append_left_disjoint]
      · have hsym := rmm_add_symmetry k [] (c₁ := 6) (c₂ := 7) (by decide) h 0 0 h h h
        simpa only [List.nil_append, Nat.zero_add, h, C0, C1, A01, C6, C7, A67, hcrA01] using hsym
      · apply addLoop_disj_prefix k 6 7 h h
        intro x hx
        simp only [List.toFinset_append, Finset.mem_union, A01, A23, A45, rmmAddLoop_toFinset] at hx
        rcases hx with ((((((((h0 | h1) | ((h0' | h1') | hr1)) | h2) | h3) |
            ((h2' | h3') | hr2)) | h4) | h5) | ((h4' | h5') | hr3))
        · rcases rmmCall_mem_classify k 0 0 0 0 0 h0 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨0, q, r', c', rfl, by decide, by decide⟩))
        · rcases rmmCall_mem_classify k 1 0 h h 0 h1 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨1, q, r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h0' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨0, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h1' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨1, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSetOff.mp hr1 with ⟨r', hr', c', hc', rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨0 + r', 0 + c', rfl, by omega⟩))
        · rcases rmmCall_mem_classify k 2 0 0 0 h h2 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨2, q, r', c', rfl, by decide, by decide⟩))
        · rcases rmmCall_mem_classify k 3 0 h h h h3 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨3, q, r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h2' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨2, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h3' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨3, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSetOff.mp hr2 with ⟨r', hr', c', hc', rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨0 + r', h + c', rfl, by omega⟩))
        · rcases rmmCall_mem_classify k 4 h 0 0 0 h4 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨4, q, r', c', rfl, by decide, by decide⟩))
        · rcases rmmCall_mem_classify k 5 h h h 0 h5 with hA | hB | ⟨q, r', c', rfl⟩
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl ⟨5, q, r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h4' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨4, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSet.mp h5' with ⟨r', _, c', _, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨5, [], r', c', rfl, by decide, by decide⟩))
        · rcases mem_rmmOutSetOff.mp hr3 with ⟨r', hr', c', hc', rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨h + r', 0 + c', rfl, by omega⟩))
    have hcrC2 : crossReuseMultiset (C0 ++ C1 ++ A01) C2 =
        (Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmF k p.1 p.2 := by
      rw [crossReuseMultiset_eq_map]
      have hinter : (C0 ++ C1 ++ A01).toFinset ∩ C2.toFinset = rmmBlockA 0 0 h := by
        ext x
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxL, hxR⟩
          rw [rmmCall_toFinset_eq] at hxR; simp only [Finset.mem_union] at hxR
          rcases hxR with (hA | hB) | hT
          · exact hA
          · exfalso
            rcases mem_rmmBlockB.mp hB with ⟨i, hi, j, hj, rfl⟩
            simp only [List.toFinset_append, Finset.mem_union, C0, C1, A01] at hxL
            exact absurd hxL (by
              simp only [not_or]
              exact ⟨⟨not_mem_rmmCall_B_toFinset (by omega),
                not_mem_rmmCall_B_toFinset (by omega)⟩,
                not_mem_rmmAddLoop_B_toFinset⟩)
          · exfalso
            rcases mem_rmmTempSet_prefix hT with ⟨q, r', c', rfl⟩
            simp only [List.toFinset_append, Finset.mem_union, C0, C1, A01,
              List.cons_append, List.nil_append] at hxL
            exact absurd hxL (by
              simp only [not_or]
              exact ⟨⟨not_mem_rmmCall_T_head_ne (by decide),
                not_mem_rmmCall_T_head_ne (by decide)⟩,
                not_mem_rmmAddLoop_T_head_ne (by decide) (by decide)⟩)
        · intro hA
          dsimp only [h] at hA
          refine ⟨?_, by rw [rmmCall_toFinset_eq]; simp only [Finset.mem_union]; tauto⟩
          simp only [List.toFinset_append, Finset.mem_union, C0, rmmCall_toFinset_eq]; tauto
      rw [hinter, rmmBlockA_val_map_eq]
      apply Multiset.map_congr rfl
      intro ⟨i, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
      rw [Finset.mem_range] at hi hj
      simpa only [Nat.zero_add, C0, C1, A01, C2] using
        rmm_a_reuse_left k 0 1 2 (by decide) (by decide) (by decide) 0 0 hi hj
    have hcrC3 : crossReuseMultiset (C0 ++ C1 ++ A01 ++ C2) C3 =
        (Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmF k p.1 (p.2 + h) := by
      rw [crossReuseMultiset_eq_map]
      have hinter : (C0 ++ C1 ++ A01 ++ C2).toFinset ∩ C3.toFinset = rmmBlockA 0 h h := by
        ext x
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxL, hxR⟩
          rw [rmmCall_toFinset_eq] at hxR; simp only [Finset.mem_union] at hxR
          rcases hxR with (hA | hB) | hT
          · exact hA
          · exfalso
            rcases mem_rmmBlockB.mp hB with ⟨i, hi, j, hj, rfl⟩
            simp only [List.toFinset_append, Finset.mem_union, C0, C1, A01, C2] at hxL
            exact absurd hxL (by
              simp only [not_or]
              exact ⟨⟨⟨not_mem_rmmCall_B_toFinset (by omega),
                not_mem_rmmCall_B_toFinset (by omega)⟩,
                not_mem_rmmAddLoop_B_toFinset⟩,
                not_mem_rmmCall_B_toFinset (by omega)⟩)
          · exfalso
            rcases mem_rmmTempSet_prefix hT with ⟨q, r', c', rfl⟩
            simp only [List.toFinset_append, Finset.mem_union, C0, C1, A01, C2,
              List.cons_append, List.nil_append] at hxL
            exact absurd hxL (by
              simp only [not_or]
              exact ⟨⟨⟨not_mem_rmmCall_T_head_ne (by decide),
                not_mem_rmmCall_T_head_ne (by decide)⟩,
                not_mem_rmmAddLoop_T_head_ne (by decide) (by decide)⟩,
                not_mem_rmmCall_T_head_ne (by decide)⟩)
        · intro hA
          dsimp only [h] at hA
          refine ⟨?_, by rw [rmmCall_toFinset_eq]; simp only [Finset.mem_union]; tauto⟩
          simp only [List.toFinset_append, Finset.mem_union, C1, rmmCall_toFinset_eq, h]; tauto
      rw [hinter, rmmBlockA_val_map_eq]
      apply Multiset.map_congr rfl
      intro ⟨i, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
      rw [Finset.mem_range] at hi hj
      simpa only [Nat.zero_add, C0, C1, A01, C2, C3] using
        rmm_a_reuse_right k 0 1 2 3 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) 0 0 hi hj
    have hcrC4 : crossReuseMultiset (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23) C4 =
        (Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k p.1 p.2 := by
      rw [crossReuseMultiset_eq_map]
      have hinter : (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23).toFinset ∩ C4.toFinset =
          rmmBlockB 0 0 h := by
        ext x
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxL, hxR⟩
          rw [rmmCall_toFinset_eq] at hxR; simp only [Finset.mem_union] at hxR
          rcases hxR with (hA | hB) | hT
          · exfalso
            rcases mem_rmmBlockA.mp hA with ⟨i, hi, j, hj, rfl⟩
            simp only [List.toFinset_append, Finset.mem_union, C0, C1, A01, C2, C3, A23] at hxL
            exact absurd hxL (by
              simp only [not_or]
              exact ⟨⟨⟨⟨⟨not_mem_rmmCall_A_toFinset (by omega),
                not_mem_rmmCall_A_toFinset (by omega)⟩,
                not_mem_rmmAddLoop_A_toFinset⟩,
                not_mem_rmmCall_A_toFinset (by omega)⟩,
                not_mem_rmmCall_A_toFinset (by omega)⟩,
                not_mem_rmmAddLoop_A_toFinset⟩)
          · exact hB
          · exfalso
            rcases mem_rmmTempSet_prefix hT with ⟨q, r', c', rfl⟩
            simp only [List.toFinset_append, Finset.mem_union, C0, C1, A01, C2, C3, A23,
              List.cons_append, List.nil_append] at hxL
            exact absurd hxL (by
              simp only [not_or]
              exact ⟨⟨⟨⟨⟨not_mem_rmmCall_T_head_ne (by decide),
                not_mem_rmmCall_T_head_ne (by decide)⟩,
                not_mem_rmmAddLoop_T_head_ne (by decide) (by decide)⟩,
                not_mem_rmmCall_T_head_ne (by decide)⟩,
                not_mem_rmmCall_T_head_ne (by decide)⟩,
                not_mem_rmmAddLoop_T_head_ne (by decide) (by decide)⟩)
        · intro hB
          dsimp only [h] at hB
          refine ⟨?_, by rw [rmmCall_toFinset_eq]; simp only [Finset.mem_union]; tauto⟩
          simp only [List.toFinset_append, Finset.mem_union, C0, rmmCall_toFinset_eq]; tauto
      rw [hinter, rmmBlockB_val_map_eq]
      apply Multiset.map_congr rfl
      intro ⟨i, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
      rw [Finset.mem_range] at hi hj
      simpa only [Nat.zero_add, C0, C1, A01, C2, C3, A23, C4] using rmm_b_reuse_C4 k hi hj
    have hcrC5 : crossReuseMultiset (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4) C5 =
        (Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k (p.1 + h) p.2 := by
      rw [crossReuseMultiset_eq_map]
      have hinter : (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4).toFinset ∩ C5.toFinset =
          rmmBlockB h 0 h := by
        ext x
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxL, hxR⟩
          rw [rmmCall_toFinset_eq] at hxR; simp only [Finset.mem_union] at hxR
          rcases hxR with (hA | hB) | hT
          · exfalso
            rcases mem_rmmBlockA.mp hA with ⟨i, hi, j, hj, rfl⟩
            simp only [List.toFinset_append, Finset.mem_union, C0, C1, A01, C2, C3, A23, C4] at hxL
            exact absurd hxL (by
              simp only [not_or]
              exact ⟨⟨⟨⟨⟨⟨not_mem_rmmCall_A_toFinset (by omega),
                not_mem_rmmCall_A_toFinset (by omega)⟩,
                not_mem_rmmAddLoop_A_toFinset⟩,
                not_mem_rmmCall_A_toFinset (by omega)⟩,
                not_mem_rmmCall_A_toFinset (by omega)⟩,
                not_mem_rmmAddLoop_A_toFinset⟩,
                not_mem_rmmCall_A_toFinset (by omega)⟩)
          · exact hB
          · exfalso
            rcases mem_rmmTempSet_prefix hT with ⟨q, r', c', rfl⟩
            simp only [List.toFinset_append, Finset.mem_union, C0, C1, A01, C2, C3, A23, C4,
              List.cons_append, List.nil_append] at hxL
            exact absurd hxL (by
              simp only [not_or]
              exact ⟨⟨⟨⟨⟨⟨not_mem_rmmCall_T_head_ne (by decide),
                not_mem_rmmCall_T_head_ne (by decide)⟩,
                not_mem_rmmAddLoop_T_head_ne (by decide) (by decide)⟩,
                not_mem_rmmCall_T_head_ne (by decide)⟩,
                not_mem_rmmCall_T_head_ne (by decide)⟩,
                not_mem_rmmAddLoop_T_head_ne (by decide) (by decide)⟩,
                not_mem_rmmCall_T_head_ne (by decide)⟩)
        · intro hB
          dsimp only [h] at hB
          refine ⟨?_, by rw [rmmCall_toFinset_eq]; simp only [Finset.mem_union]; tauto⟩
          simp only [List.toFinset_append, Finset.mem_union, C1, rmmCall_toFinset_eq, h]; tauto
      rw [hinter, rmmBlockB_val_map_eq]
      apply Multiset.map_congr rfl
      intro ⟨i, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
      rw [Finset.mem_range] at hi hj
      simpa only [Nat.zero_add, C0, C1, A01, C2, C3, A23, C4, C5] using rmm_b_reuse_C5 k hi hj
    have hcrC6 : crossReuseMultiset
        (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5 ++ A45) C6 =
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmF k p.1 p.2) +
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k p.1 (p.2 + h)) :=
      rmm_hcrC6 k
    have hcrC7 : crossReuseMultiset
        (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5 ++ A45 ++ C6) C7 =
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmF k p.1 (p.2 + h)) +
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k (p.1 + h) (p.2 + h)) :=
      rmm_hcrC7 k
    rw [htr]
    repeat rw [reuseDistMultiset_append]
    rw [hno01, hno23, hno45, hno67, hcr01, hcrA01, hcrA23, hcrA45, hcrA67,
      hcrC2, hcrC3, hcrC4, hcrC5, hcrC6, hcrC7]
    simp only [C0, C1, C2, C3, C4, C5, C6, C7, rmmCall_reuseDistMultiset_eq, ih, add_zero]
    rw [rmmReuseDistMultiset_succ, rmmLevelMultiset_succ_self]
    have hmsA : ((Finset.range h ×ˢ Finset.range (2 * h)).val.map fun p ↦ rmmF k p.1 p.2) =
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmF k p.1 p.2) +
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmF k p.1 (p.2 + h)) :=
      prod_range_two_mul_right h (fun p ↦ rmmF k p.1 p.2)
    have hmsB : ((Finset.range (2 * h) ×ˢ Finset.range (2 * h)).val.map fun p ↦ rmmG k p.1 p.2) =
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k p.1 p.2) +
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k (p.1 + h) p.2) +
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k p.1 (p.2 + h)) +
        ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ rmmG k (p.1 + h) (p.2 + h)) :=
      prod_range_two_mul_left h (fun p ↦ rmmG k p.1 p.2)
    dsimp only [h, msT1, msT2] at hmsA hmsB ⊢
    simp only [Finset.product_val, Finset.range_val] at hmsA hmsB ⊢
    rw [hmsA, hmsB]
    abel

/-- **Algorithm 1 (`alg:rdd`, `main.tex:552-575`) exact correctness**: `computeRmmRdd k rd`
returns the exact number of occurrences of finite reuse distance `rd` in `rmmTrace k`. -/
theorem computeRmmRdd_eq_trace_count (k rd : ℕ) :
    computeRmmRdd k rd = (reuseDistMultiset (rmmTrace k)).count rd := by
  rw [computeRmmRdd_eq_count, rmm_reuseDistMultiset_eq]

/-- **Lemma 4 (`lemma:ab_reuses`, `main.tex:413-424`) and total finite reuse count**:
at each level `l = 2^m < 2^k`, the input-`A` and input-`B` reuse counts are `2^(3(k-m)-2) * 2l^2`
and `2^(3(k-m)-3) * 4l^2` (each `= (2^k)^3 / (2 * 2^m)`), matching `RC(N, l) = N / (2l)`. -/
theorem rmm_level_reuse_counts {k m : ℕ} (hmk : m < k) :
    let l := 2 ^ m
    let multT := nodeCount k m / 2
    let multA := 2 ^ (3 * (k - m) - 2)
    let multB := 2 ^ (3 * (k - m) - 3)
    (rmmLevelMultiset k m).card =
      2 * multT * l ^ 2 + multA * (2 * l ^ 2) + multB * (4 * l ^ 2) ∧
    multA * (2 * l ^ 2) = (2 ^ k) ^ 3 / (2 * l) ∧
    multB * (4 * l ^ 2) = (2 ^ k) ^ 3 / (2 * l) := by
  intro l multT multA multB
  refine ⟨rmmLevelMultiset_card k m, ?_, ?_⟩
  · dsimp only [l, multA]
    have h1 : 2 ^ (3 * (k - m) - 2) * (2 * (2 ^ m) ^ 2) = 2 ^ (3 * k - (m + 1)) := by
      rw [show (2 ^ m) ^ 2 = 2 ^ (2 * m) by rw [← pow_mul]; ring_nf,
        show 2 * 2 ^ (2 * m) = 2 ^ (2 * m + 1) by rw [pow_succ'],
        ← pow_add]
      congr 1; omega
    have h2 : (2 ^ k) ^ 3 / (2 * 2 ^ m) = 2 ^ (3 * k - (m + 1)) := by
      rw [← pow_mul, show k * 3 = 3 * k by ring,
        show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ'],
        Nat.pow_div (by omega) (by omega)]
    rw [h1, h2]
  · dsimp only [l, multB]
    have h1 : 2 ^ (3 * (k - m) - 3) * (4 * (2 ^ m) ^ 2) = 2 ^ (3 * k - (m + 1)) := by
      rw [show (2 ^ m) ^ 2 = 2 ^ (2 * m) by rw [← pow_mul]; ring_nf,
        show 4 * 2 ^ (2 * m) = 2 ^ (2 * m + 2) by rw [pow_succ', pow_succ']; ring,
        ← pow_add]
      congr 1; omega
    have h2 : (2 ^ k) ^ 3 / (2 * 2 ^ m) = 2 ^ (3 * k - (m + 1)) := by
      rw [← pow_mul, show k * 3 = 3 * k by ring,
        show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ'],
        Nat.pow_div (by omega) (by omega)]
    rw [h1, h2]

/-- Explicit witness for the Lemma 5 formula typos (`main.tex:446`): at `N = 2` (`k = 1`),
`i = 1, j = 0`, the literal `f_T` formula evaluates to `27`, whereas the true temporary count in
the `A`-reuse interval is `28`. -/
theorem lemma5_literal_discrepancy_at_2 :
    fTempLiteral 1 1 0 = 27 ∧ fTemp 1 1 0 = 28 ∧ fTempLiteral 1 1 0 ≠ fTemp 1 1 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Explicit witness for the Lemma 6 formula typos (`main.tex:466, 472-479`): at `N = 4` (`k = 2`),
`i = 0, j = 0`, the literal `f_{A,B}` formula evaluates to `144`, whereas the true unique
`A ∪ B` count is `64`. -/
theorem lemma6_literal_discrepancy_at_4 :
    fABLiteralAt4 0 0 = 144 ∧ fAB 2 0 0 = 64 ∧ fABLiteralAt4 0 0 ≠ fAB 2 0 0 := by
  refine ⟨by decide, by decide, by decide⟩

end RmmTheorem2

end Papers.arxiv_2203_02536
