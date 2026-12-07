module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.LinearSubdigraph

import Mathlib.Tactic

/-!
# Singularity Predicates and Decidability for Linear Subdigraphs

This module develops the theory of IDI corners, cycle enclosure, points of singularity, singular
cycles, complex linear subdigraphs, and computable decidability instances for Sudip Bera,
*A matrix for counting paths in acyclic colored digraphs* (`arXiv:2204.03367`, Section 2).

## Main declarations

* **IDI corners**: `LinearSubdigraph.isIDICorner_def`, `LinearSubdigraph.isIDICorner_iff`,
  `LinearSubdigraph.IsIDICorner.ne_cycleMin`, `LinearSubdigraph.IsIDICorner.lt_inv_apply`,
  `LinearSubdigraph.IsIDICorner.lt_apply`, `LinearSubdigraph.IsIDICorner.apply_ne_self`.
* **Cycle enclosure**: `LinearSubdigraph.isEnclosedBy_def`,
  `LinearSubdigraph.IsEnclosedBy.congr_left`, `LinearSubdigraph.IsEnclosedBy.not_sameCycle`,
  `LinearSubdigraph.IsEnclosedBy.nontrivial_left`,
  `LinearSubdigraph.IsEnclosedBy.nontrivial_right`,
  `LinearSubdigraph.isEnclosedBy_iff_exists_down_step`.
* **Points of singularity and singular cycles**: `LinearSubdigraph.isPointOfSingularity_def`,
  `LinearSubdigraph.IsPointOfSingularity.congr_left`,
  `LinearSubdigraph.IsPointOfSingularity.nontrivial`, `LinearSubdigraph.isSingularCycle_def`,
  `LinearSubdigraph.IsSingularCycle.congr`, `LinearSubdigraph.IsSingularCycle.nontrivial`,
  `LinearSubdigraph.HasIDIPath`, `LinearSubdigraph.hasIDIPath_def`,
  `LinearSubdigraph.isSingularCycle_iff_exists_isEnclosedBy_or_hasIDIPath`.
* **Complex linear subdigraphs**: `LinearSubdigraph.isComplex_def`,
  `LinearSubdigraph.isComplex_iff_exists_isSingularCycle`, `LinearSubdigraph.not_isComplex_one`.
* **Decidability**: `LinearSubdigraph.ne_cycleMin_iff_exists`,
  `LinearSubdigraph.cycleMin_lt_iff_exists`, `LinearSubdigraph.lt_cycleMax_iff_exists`,
  `LinearSubdigraph.instDecidableIsIDICorner`, `LinearSubdigraph.instDecidableIsEnclosedBy`,
  `LinearSubdigraph.instDecidableIsPointOfSingularity`,
  `LinearSubdigraph.instDecidableIsSingularCycle`, `LinearSubdigraph.instDecidableIsComplex`.
-/

namespace Papers.arxiv_2204_03367

namespace LinearSubdigraph

@[expose] public section

/-! ### IDI corners -/

section IDICorner

variable {V : Type*}

private lemma getElem_zero_lt_of_isChain [Preorder V] :
    ∀ {l : List V}, l.IsChain (· < ·) → ∀ {i : ℕ} (hi0 : 0 < i) (hi : i < l.length),
      l[0]'(Nat.lt_trans hi0 hi) < l[i]'hi
  | [], _, _, _, hi => by simp at hi
  | [_], _, _, hi0, hi => by simp at hi; omega
  | a :: b :: rest, hchain, i + 1, _, hi => by
    have hab : a < b := (List.isChain_cons_cons.mp hchain).1
    rcases i with _ | i
    · exact hab
    · exact hab.trans (getElem_zero_lt_of_isChain (List.isChain_cons_cons.mp hchain).2
        (Nat.succ_pos i) (by simp at hi ⊢; omega))

private lemma lt_getLast_of_isChain_gt [LT V] :
    ∀ (a : V) (l : List V) (w : V), (a :: l ++ [w]).IsChain (· > ·) →
      w < (a :: l).getLast (List.cons_ne_nil a l)
  | a, [], w, h => by simpa using h
  | a, b :: l, w, h => by
    simpa using lt_getLast_of_isChain_gt b l w (List.isChain_cons_cons.mp h).2

/-- Defining equivalence for `IsIDICorner`. -/
theorem isIDICorner_def [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (w : V) :
    IsIDICorner σ w ↔
      ∃ (p1 : List V) (j : V) (p2 p3 : List V),
        IsIncreasingPath (p1 ++ [j]) ∧
        IsDecreasingPath (j :: p2 ++ [w]) ∧
        IsIncreasingPath (w :: p3) ∧
        (p1 ++ j :: p2 ++ w :: p3) <:+: permCycleStd σ w :=
  Iff.rfl

/-- A vertex `w` is an IDI corner in `σ` if and only if `w ≠ cycleMin σ w`, `w < σ⁻¹ w`, and
`w < σ w`. -/
theorem isIDICorner_iff [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (w : V) :
    IsIDICorner σ w ↔ w ≠ cycleMin σ w ∧ w < σ⁻¹ w ∧ w < σ w := by
  let L := permCycleVertices σ w
  let S := permCycleStd σ w
  have hL_len_def : L.length = (permCycleVertices σ w).length := rfl
  have hS_len_def : S.length = (permCycleStd σ w).length := rfl
  have hS_eq : S = L ++ [cycleMin σ w] := rfl
  have hL_len_pos : 0 < L.length := by
    rw [hL_len_def, length_permCycleVertices]
    exact card_sameCycleFinset_pos σ w
  have hL_zero : L[0]'hL_len_pos = cycleMin σ w := by
    have h0 := getElem_permCycleStd_eq_pow σ w 0
      (by rw [length_permCycleStd]; exact Nat.zero_lt_succ _)
    simpa [L, permCycleStd_def, List.getElem_append_left hL_len_pos] using h0
  constructor
  · rintro ⟨p1, j, p2, p3, hinc1, hdec, hinc2, pre, post, hsub⟩
    have hp1_pos : 0 < p1.length := by
      have := hinc1.1; simp only [List.length_append, List.length_singleton] at this; omega
    rcases p3 with _ | ⟨y, p3'⟩
    · exact absurd hinc2.1 (by simp)
    have hwy : w < y := (List.isChain_cons_cons.mp hinc2.2).1
    have hw_pred : w < (j :: p2).getLast (List.cons_ne_nil j p2) :=
      lt_getLast_of_isChain_gt j p2 w hdec.2
    let left := pre ++ p1 ++ (j :: p2)
    let right := y :: p3' ++ post
    have hS_split : S = left ++ w :: right := by
      simpa [S, left, right, List.append_assoc] using hsub.symm
    have hleft_ge2 : 2 ≤ left.length := by
      simp only [left, List.length_append, List.length_cons]; omega
    have hS_len : S.length = left.length + 1 + right.length := by
      rw [hS_split]; simp only [List.length_append, List.length_cons]; omega
    have hL_len : L.length = left.length + right.length := by
      have : S.length = L.length + 1 := by simp [hS_eq]
      omega
    have hi_lt_L : left.length < L.length := by
      have : 0 < right.length := by simp [right]
      omega
    have hi_lt_S : left.length < S.length := by omega
    have hSi : S[left.length]'hi_lt_S = w := by
      simp only [hS_split, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
    have hLi : L[left.length]'hi_lt_L = w :=
      (by simp only [hS_eq, List.getElem_append_left hi_lt_L] :
        S[left.length]'hi_lt_S = L[left.length]'hi_lt_L).symm.trans hSi
    have hw_ne_min : w ≠ cycleMin σ w := fun heq ↦ by
      rw [heq, ← hL_zero] at hLi
      exact absurd ((permCycleVertices_nodup σ w).getElem_inj_iff.mp hLi) (by omega)
    have hw_lt_inv : w < σ⁻¹ w := by
      have hchain := List.isChain_iff_getElem.mp (isChain_permCycleStd σ w)
        (left.length - 1) (by omega)
      have hidx : (left.length - 1) + 1 = left.length := by omega
      have hσ_eq : w = σ (S[left.length - 1]'(by omega)) := by
        change S[(left.length - 1) + 1]'(by omega) = σ (S[left.length - 1]'(by omega)) at hchain
        simp_rw [hidx, hSi] at hchain
        exact hchain
      have hS_prev : S[left.length - 1]'(by omega) =
          (j :: p2).getLast (List.cons_ne_nil j p2) := by
        have hlt_left : left.length - 1 < left.length := by omega
        have h1 : S[left.length - 1]'(by omega) = left[left.length - 1]'hlt_left := by
          simp only [hS_split, List.getElem_append_left hlt_left]
        rw [h1]
        have hge : (pre ++ p1).length ≤ left.length - 1 := by
          simp only [left, List.length_append, List.length_cons]
          omega
        have h2 : left[left.length - 1]'hlt_left =
            (j :: p2)[(left.length - 1) - (pre ++ p1).length]'(by
              simp only [left, List.length_append, List.length_cons]; omega) := by
          simp only [left, List.getElem_append_right hge]
        rw [h2, List.getLast_eq_getElem (List.cons_ne_nil j p2)]
        congr 1
        simp only [left, List.length_append, List.length_cons]
        omega
      have hinv_eq : σ⁻¹ w = (j :: p2).getLast (List.cons_ne_nil j p2) := by
        rw [← hS_prev]
        exact Equiv.Perm.inv_eq_iff_eq.mpr hσ_eq
      exact hinv_eq ▸ hw_pred
    have hw_lt_app : w < σ w := by
      have hchain := List.isChain_iff_getElem.mp (isChain_permCycleStd σ w)
        left.length (by omega)
      have hS_succ : S[left.length + 1]'(by omega) = y := by
        have hge : left.length ≤ left.length + 1 := Nat.le_succ _
        simp only [hS_split, List.getElem_append_right hge, Nat.add_sub_cancel_left,
          List.getElem_cons_succ]
        rfl
      have hσ_eq : y = σ w := by
        change S[left.length + 1]'(by omega) = σ (S[left.length]'hi_lt_S) at hchain
        rw [hS_succ, hSi] at hchain
        exact hchain
      exact hσ_eq ▸ hwy
    exact ⟨hw_ne_min, hw_lt_inv, hw_lt_app⟩
  · rintro ⟨hw_ne_min, hw_lt_inv, hw_lt_app⟩
    have hw_mem : w ∈ L := mem_permCycleVertices_iff.mpr .rfl
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hw_mem
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := Nat.eq_zero_of_not_pos h0
      have heq : L[i]'hi_lt = L[0]'hL_len_pos := by congr 1
      rw [hi_eq, hL_zero] at heq
      exact hw_ne_min heq
    have hσ_pred : σ (L[i - 1]'(by omega)) = w := by
      have hchain := List.isChain_iff_getElem.mp (isChain_permCycleStd σ w) (i - 1)
        (by rw [← hS_len_def, hS_eq, List.length_append, List.length_singleton]; omega)
      have hidx : (i - 1) + 1 = i := by omega
      have hSi : S[i]'(by rw [hS_eq, List.length_append, List.length_singleton]; omega) = w := by
        simp [hS_eq, List.getElem_append_left hi_lt, hi_eq]
      have hSprev : S[i - 1]'(by
          rw [hS_eq, List.length_append, List.length_singleton]; omega) = L[i - 1]'(by omega) := by
        simp [hS_eq, List.getElem_append_left (by omega : i - 1 < L.length)]
      change S[(i - 1) + 1]'(by
          rw [hS_eq, List.length_append, List.length_singleton]; omega) =
        σ (S[i - 1]'(by
          rw [hS_eq, List.length_append, List.length_singleton]; omega)) at hchain
      simp_rw [hidx, hSi, hSprev] at hchain
      exact hchain.symm
    have hi_ge2 : 2 ≤ i := by
      by_contra hlt2
      have hi1 : i = 1 := by omega
      have hL0 : L[i - 1]'(by omega) = cycleMin σ w := by
        have : L[i - 1]'(by omega) = L[0]'hL_len_pos := by congr 1; omega
        exact this.trans hL_zero
      have hinv_min : σ⁻¹ w = cycleMin σ w :=
        Equiv.Perm.inv_eq_iff_eq.mpr (hσ_pred.symm.trans (congrArg σ hL0))
      exact (not_lt_of_ge (cycleMin_le .rfl)) (hinv_min ▸ hw_lt_inv)
    let P := L.take (i + 1)
    have hP_len : P.length = i + 1 := List.length_take_of_le (by omega)
    have hP_get : ∀ {k : ℕ} (hk : k < P.length),
        P[k]'hk = L[k]'(by omega) := fun _ ↦ List.getElem_take
    let R := P.reverse
    have hR_len : R.length = i + 1 := by simp [R, hP_len]
    have hR_get : ∀ {k : ℕ} (hk : k < R.length),
        R[k]'hk = P[i - k]'(by omega) := fun _ ↦ by
      simp only [R, List.getElem_reverse, hP_len, Nat.add_sub_cancel]
    have hR_eq : R = w :: σ⁻¹ w :: R.drop 2 := by
      apply List.ext_getElem
      · simp only [List.length_cons, List.length_drop, hR_len]; omega
      · rintro (_ | _ | k) hk1 hk2
        · rw [hR_get hk1, hP_get]
          simpa [Nat.sub_zero] using hi_eq
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hget : R[1]'hk1 = L[i - 1]'(by omega) :=
            (hR_get hk1).trans (hP_get (by omega))
          exact hget.trans (Equiv.Perm.inv_eq_iff_eq.mpr hσ_pred.symm).symm
        · simp only [List.getElem_cons_succ, List.getElem_drop]
          rw [hR_get hk1, hR_get]
          congr 1; omega
    have hR_nodup : (w :: σ⁻¹ w :: R.drop 2).Nodup :=
      hR_eq ▸ List.nodup_reverse.mpr (permCycleVertices_nodup σ w).take
    have hR_not_chain : ¬ (w :: σ⁻¹ w :: R.drop 2).IsChain (· < ·) := by
      rw [← hR_eq]
      intro hchain
      have hlt := getElem_zero_lt_of_isChain hchain hi_pos (by omega)
      have hR0 : R[0]'(by omega) = w :=
        (hR_get (by omega)).trans ((hP_get (by omega)).trans (by simpa using hi_eq))
      have hRi : R[i]'(by omega) = cycleMin σ w :=
        (hR_get (by omega)).trans ((hP_get (by omega)).trans (by simpa using hL_zero))
      rw [hR0, hRi] at hlt
      exact (not_lt_of_ge (cycleMin_le .rfl)) hlt
    obtain ⟨mid, j, prev, hinc_rev, hpj, t, ht⟩ :=
      exists_peak_prefix_of_nodup_not_isChain hR_nodup hw_lt_inv hR_not_chain
    rw [← hR_eq] at ht
    have hP_eq : P = t.reverse ++ ([prev] ++ j :: mid.reverse ++ [w]) := by
      have hrev := congrArg List.reverse ht
      simp only [R, List.reverse_reverse, List.reverse_append, List.reverse_cons,
        List.nil_append, List.append_assoc, List.cons_append] at hrev
      exact hrev.symm
    have hS_split : S = P ++ (L.drop (i + 1) ++ [cycleMin σ w]) := by
      change S = L.take (i + 1) ++ (L.drop (i + 1) ++ [cycleMin σ w])
      rw [hS_eq]; nth_rw 1 [← List.take_append_drop (i + 1) L]; rw [List.append_assoc]
    have htail_pos : 0 < (L.drop (i + 1) ++ [cycleMin σ w]).length := by simp
    have htail_head : (L.drop (i + 1) ++ [cycleMin σ w])[0]'htail_pos = σ w := by
      have hS_idx : S[i + 1]'(by rw [hS_eq]; simp; omega) =
          (L.drop (i + 1) ++ [cycleMin σ w])[0]'htail_pos := by
        simp only [hS_split, List.getElem_append_right (by omega : P.length ≤ i + 1)]
        congr 1; omega
      have hchain := List.isChain_iff_getElem.mp (isChain_permCycleStd σ w) i
        (by rw [← hS_len_def, hS_eq]; simp; omega)
      have hSi : S[i]'(by rw [hS_eq]; simp; omega) = w := by
        simp [hS_eq, List.getElem_append_left hi_lt, hi_eq]
      change S[i + 1]'(by rw [hS_eq]; simp; omega) =
        σ (S[i]'(by rw [hS_eq]; simp; omega)) at hchain
      rw [hS_idx, hSi] at hchain
      exact hchain
    have htail_eq : L.drop (i + 1) ++ [cycleMin σ w] =
        σ w :: (L.drop (i + 1) ++ [cycleMin σ w]).drop 1 := by
      cases htail : L.drop (i + 1) ++ [cycleMin σ w] with
      | nil => simp [htail] at htail_pos
      | cons a rest => simp [show a = σ w by simpa [htail] using htail_head]
    refine ⟨[prev], j, mid.reverse, [σ w], ?_, ?_, ?_, t.reverse,
      (L.drop (i + 1) ++ [cycleMin σ w]).drop 1, ?_⟩
    · exact ⟨by simp, List.isChain_cons_cons.mpr ⟨hpj, .singleton j⟩⟩
    · exact ⟨by simp, by
        simpa [List.reverse_cons, List.reverse_append, List.append_assoc] using
          List.isChain_reverse.mpr hinc_rev⟩
    · exact ⟨by simp, List.isChain_cons_cons.mpr ⟨hw_lt_app, .singleton (σ w)⟩⟩
    · change t.reverse ++ ([prev] ++ j :: mid.reverse ++ w :: [σ w]) ++
          (L.drop (i + 1) ++ [cycleMin σ w]).drop 1 = S
      rw [hS_split, hP_eq, htail_eq]; simp [List.append_assoc]

/-- An IDI corner `w` is never the minimum vertex of its cycle. -/
theorem IsIDICorner.ne_cycleMin [Fintype V] [LinearOrder V] {σ : Equiv.Perm V} {w : V}
    (h : IsIDICorner σ w) : w ≠ cycleMin σ w :=
  ((isIDICorner_iff σ w).mp h).1

/-- An IDI corner `w` satisfies `w < σ⁻¹ w`. -/
theorem IsIDICorner.lt_inv_apply [Fintype V] [LinearOrder V] {σ : Equiv.Perm V} {w : V}
    (h : IsIDICorner σ w) : w < σ⁻¹ w :=
  ((isIDICorner_iff σ w).mp h).2.1

/-- An IDI corner `w` satisfies `w < σ w`. -/
theorem IsIDICorner.lt_apply [Fintype V] [LinearOrder V] {σ : Equiv.Perm V} {w : V}
    (h : IsIDICorner σ w) : w < σ w :=
  ((isIDICorner_iff σ w).mp h).2.2

/-- An IDI corner `w` is never a fixed point of `σ`. -/
theorem IsIDICorner.apply_ne_self [Fintype V] [LinearOrder V] {σ : Equiv.Perm V} {w : V}
    (h : IsIDICorner σ w) : σ w ≠ w :=
  h.lt_apply.ne'

end IDICorner

/-! ### Cycle enclosure -/

section EnclosedBy

private lemma exists_downStep_of_lt_of_gt {V : Type*} [LinearOrder V] {f : ℕ → V} {w : V} :
    ∀ {d a : ℕ}, 0 < d → w < f a → f (a + d) < w →
      (∀ k : ℕ, a ≤ k → k ≤ a + d → f k ≠ w) →
      ∃ s : ℕ, a ≤ s ∧ s < a + d ∧ w < f s ∧ f (s + 1) < w
  | 1, a, _, ha, had, _ => ⟨a, le_rfl, Nat.lt_succ_self a, ha, had⟩
  | d + 2, a, _, ha, had, hne => by
    rcases lt_or_gt_of_ne (hne (a + 1) (by omega) (by omega)) with hlt | hgt
    · exact ⟨a, le_rfl, by omega, ha, hlt⟩
    · obtain ⟨s, has, hsb, hs, hs1⟩ := exists_downStep_of_lt_of_gt (d := d + 1) (a := a + 1)
        (Nat.succ_pos d) hgt (by rw [show a + 1 + (d + 1) = a + (d + 2) by omega]; exact had)
        (fun k hk1 hk2 ↦ hne k (by omega) (by omega))
      exact ⟨s, by omega, by omega, hs, hs1⟩

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Defining equivalence for `IsEnclosedBy`. -/
theorem isEnclosedBy_def (σ : Equiv.Perm V) (v w : V) :
    IsEnclosedBy σ v w ↔
      ¬ σ.SameCycle v w ∧ σ w ≠ w ∧ cycleMin σ v < w ∧ w < cycleMax σ v :=
  Iff.rfl

/-- Enclosure is invariant under changing the representative of the enclosing cycle. -/
theorem IsEnclosedBy.congr_left {σ : Equiv.Perm V} {u v w : V}
    (h : IsEnclosedBy σ u w) (huv : σ.SameCycle u v) : IsEnclosedBy σ v w :=
  ⟨fun hvw ↦ h.1 (huv.trans hvw), h.2.1, cycleMin_congr huv ▸ h.2.2.1,
    cycleMax_congr huv ▸ h.2.2.2⟩

/-- An enclosed vertex `w` does not lie in the enclosing cycle of `v`. -/
theorem IsEnclosedBy.not_sameCycle {σ : Equiv.Perm V} {v w : V}
    (h : IsEnclosedBy σ v w) : ¬ σ.SameCycle v w :=
  h.1

/-- The enclosing cycle of `v` in `IsEnclosedBy σ v w` is nontrivial (`σ v ≠ v`). -/
theorem IsEnclosedBy.nontrivial_left {σ : Equiv.Perm V} {v w : V}
    (h : IsEnclosedBy σ v w) : σ v ≠ v :=
  (cycleMin_lt_cycleMax_iff σ v).mp (h.2.2.1.trans h.2.2.2)

/-- The enclosed vertex `w` in `IsEnclosedBy σ v w` is not a fixed point (`σ w ≠ w`). -/
theorem IsEnclosedBy.nontrivial_right {σ : Equiv.Perm V} {v w : V}
    (h : IsEnclosedBy σ v w) : σ w ≠ w :=
  h.2.1

/-- A vertex `w` is enclosed by the cycle of `v` if and only if `w` lies outside the cycle of `v`,
`σ w ≠ w`, and some vertex `u` in the cycle of `v` steps down across `w` (`σ u < w < u`). -/
theorem isEnclosedBy_iff_exists_down_step (σ : Equiv.Perm V) (v w : V) :
    IsEnclosedBy σ v w ↔
      ¬ σ.SameCycle v w ∧ σ w ≠ w ∧ ∃ u : V, σ.SameCycle v u ∧ σ u < w ∧ w < u := by
  constructor
  · rintro ⟨hnot, hne, hmin, hmax⟩
    refine ⟨hnot, hne, ?_⟩
    let v₁ := cycleMin σ v
    let vmax := cycleMax σ v
    have hv₁_same : σ.SameCycle v v₁ := sameCycle_cycleMin σ v
    have hvmax_same : σ.SameCycle v₁ vmax := hv₁_same.symm.trans (sameCycle_cycleMax σ v)
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (mem_permCycleVertices_iff.mpr hvmax_same)
    let L := permCycleVertices σ v₁
    let S := permCycleStd σ v₁
    have hL_len : L.length = (permCycleVertices σ v₁).length := rfl
    have hS_len : S.length = L.length + 1 := by
      simp [S, L, length_permCycleStd, length_permCycleVertices]
    let f : ℕ → V := fun k ↦ S[k]?.getD v₁
    have hf_lt : ∀ {k : ℕ} (hk : k < S.length), f k = S[k]'hk := fun hk ↦ by
      simp [f, List.getElem?_eq_getElem hk]
    have hSs : ∀ {k : ℕ} (hk : k < L.length), S[k]'(by omega) = L[k]'hk := fun hk ↦ by
      simp [S, L, permCycleStd_def, List.getElem_append_left hk]
    have hfi : w < f i := by
      rw [hf_lt (by omega), hSs hi_lt]
      simpa [L, hi_eq] using hmax
    have hfL : f (i + (L.length - i)) < w := by
      rw [show i + (L.length - i) = L.length by omega, hf_lt (by omega)]
      have hlast : S[L.length]'(by omega) = v₁ := by
        simp only [S, L, permCycleStd_def, List.getElem_append_right (le_refl _),
          Nat.sub_self, List.getElem_singleton]
        exact cycleMin_congr hv₁_same.symm
      rw [hlast]
      exact hmin
    have hf_ne : ∀ k : ℕ, i ≤ k → k ≤ i + (L.length - i) → f k ≠ w := by
      intro k _ hk heq
      have hk_lt : k < S.length := by omega
      rw [hf_lt hk_lt] at heq
      have hsame : σ.SameCycle v₁ (S[k]'hk_lt) := mem_permCycleStd_iff.mp (List.getElem_mem hk_lt)
      exact hnot (hv₁_same.trans (heq ▸ hsame))
    obtain ⟨s, _, hs_lt, hws, hs1⟩ :=
      exists_downStep_of_lt_of_gt (Nat.sub_pos_of_lt hi_lt) hfi hfL hf_ne
    have hs_lt_L : s < L.length := by omega
    refine ⟨L[s]'hs_lt_L, hv₁_same.trans (mem_permCycleVertices_iff.mp (List.getElem_mem hs_lt_L)),
      ?_, ?_⟩
    · have hchain := List.isChain_iff_getElem.mp (isChain_permCycleStd σ v₁) s
        (by rw [← show S = permCycleStd σ v₁ from rfl]; omega)
      have hσ_eq : σ (L[s]'hs_lt_L) = S[s + 1]'(by omega) := by
        simpa [S, hSs hs_lt_L] using hchain.symm
      rw [hσ_eq, ← hf_lt (by omega)]
      exact hs1
    · rw [← hSs hs_lt_L, ← hf_lt (by omega)]
      exact hws
  · rintro ⟨hnot, hne, u, hu_same, hσu, hu⟩
    refine ⟨hnot, hne, ?_, ?_⟩
    · exact lt_of_le_of_lt (cycleMin_le (hu_same.trans (Equiv.Perm.sameCycle_apply_right.mpr .rfl)))
        hσu
    · exact lt_of_lt_of_le hu (le_cycleMax hu_same)

end EnclosedBy

/-! ### Points of singularity, singular cycles, and complex linear subdigraphs -/

section SingularityAndComplex

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Defining equivalence for `IsPointOfSingularity`. -/
theorem isPointOfSingularity_def (σ : Equiv.Perm V) (v w : V) :
    IsPointOfSingularity σ v w ↔
      IsEnclosedBy σ v w ∨ (σ.SameCycle v w ∧ IsIDICorner σ w) :=
  Iff.rfl

/-- `IsPointOfSingularity` is invariant under changing the cycle representative `v`. -/
theorem IsPointOfSingularity.congr_left {σ : Equiv.Perm V} {u v w : V}
    (h : IsPointOfSingularity σ u w) (huv : σ.SameCycle u v) :
    IsPointOfSingularity σ v w :=
  h.elim (fun henc ↦ Or.inl (henc.congr_left huv))
    (fun ⟨huw, hidi⟩ ↦ Or.inr ⟨huv.symm.trans huw, hidi⟩)

/-- Any cycle admitting a point of singularity is nontrivial (`σ v ≠ v`). -/
theorem IsPointOfSingularity.nontrivial {σ : Equiv.Perm V} {v w : V}
    (h : IsPointOfSingularity σ v w) : σ v ≠ v :=
  h.elim (fun henc ↦ henc.nontrivial_left)
    (fun ⟨hsame, hidi⟩ hfix ↦ hidi.apply_ne_self (hsame.apply_eq_self_iff.mp hfix))

/-- Defining equivalence for `IsSingularCycle`. -/
theorem isSingularCycle_def (σ : Equiv.Perm V) (v : V) :
    IsSingularCycle σ v ↔ ∃ w : V, IsPointOfSingularity σ v w :=
  Iff.rfl

/-- `IsSingularCycle` is invariant within each cycle of `σ`. -/
theorem IsSingularCycle.congr {σ : Equiv.Perm V} {u v : V}
    (h : IsSingularCycle σ u) (huv : σ.SameCycle u v) : IsSingularCycle σ v :=
  let ⟨w, hw⟩ := h
  ⟨w, hw.congr_left huv⟩

/-- Every singular cycle is nontrivial (`σ v ≠ v`). -/
theorem IsSingularCycle.nontrivial {σ : Equiv.Perm V} {v : V}
    (h : IsSingularCycle σ v) : σ v ≠ v :=
  let ⟨_, hw⟩ := h
  hw.nontrivial

/-- The cycle of `v` in `σ` contains an IDI corner (and hence an IDI path). -/
def HasIDIPath (σ : Equiv.Perm V) (v : V) : Prop :=
  ∃ w : V, σ.SameCycle v w ∧ IsIDICorner σ w

/-- Defining equivalence for `HasIDIPath`. -/
theorem hasIDIPath_def (σ : Equiv.Perm V) (v : V) :
    HasIDIPath σ v ↔ ∃ w : V, σ.SameCycle v w ∧ IsIDICorner σ w :=
  Iff.rfl

/-- A cycle is singular if and only if it encloses some vertex or contains an IDI path. -/
theorem isSingularCycle_iff_exists_isEnclosedBy_or_hasIDIPath (σ : Equiv.Perm V) (v : V) :
    IsSingularCycle σ v ↔ (∃ w : V, IsEnclosedBy σ v w) ∨ HasIDIPath σ v := by
  simp only [isSingularCycle_def, isPointOfSingularity_def, hasIDIPath_def, exists_or]

/-- Defining equivalence for `IsComplex`. -/
theorem isComplex_def (σ : Equiv.Perm V) :
    IsComplex σ ↔ (∃ v w : V, IsEnclosedBy σ v w) ∨ (∃ w : V, IsIDICorner σ w) :=
  Iff.rfl

/-- A linear subdigraph is complex if and only if it contains at least one singular cycle. -/
theorem isComplex_iff_exists_isSingularCycle (σ : Equiv.Perm V) :
    IsComplex σ ↔ ∃ v : V, IsSingularCycle σ v := by
  rw [isComplex_def]
  constructor
  · rintro (⟨v, w, henc⟩ | ⟨w, hidi⟩)
    · exact ⟨v, w, Or.inl henc⟩
    · exact ⟨w, w, Or.inr ⟨.rfl, hidi⟩⟩
  · rintro ⟨v, w, henc | ⟨_, hidi⟩⟩
    · exact Or.inl ⟨v, w, henc⟩
    · exact Or.inr ⟨w, hidi⟩

/-- The identity permutation is not a complex linear subdigraph. -/
theorem not_isComplex_one : ¬ IsComplex (1 : Equiv.Perm V) := by
  rw [isComplex_iff_exists_isSingularCycle]
  rintro ⟨v, hv⟩
  exact hv.nontrivial rfl

end SingularityAndComplex

/-! ### Computable decidability -/

section Decidability

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `v ≠ cycleMin σ v` if and only if some vertex in the cycle of `v` is strictly less than `v`.
-/
theorem ne_cycleMin_iff_exists (σ : Equiv.Perm V) (v : V) :
    v ≠ cycleMin σ v ↔ ∃ u : V, σ.SameCycle v u ∧ u < v := by
  constructor
  · intro hne
    exact ⟨cycleMin σ v, sameCycle_cycleMin σ v, lt_of_le_of_ne (cycleMin_le .rfl) hne.symm⟩
  · rintro ⟨u, hu, huv⟩ heq
    rw [heq] at huv
    exact (not_lt_of_ge (cycleMin_le hu)) huv

/-- `cycleMin σ v < w` if and only if some vertex in the cycle of `v` is strictly less than `w`.
-/
theorem cycleMin_lt_iff_exists (σ : Equiv.Perm V) (v w : V) :
    cycleMin σ v < w ↔ ∃ u : V, σ.SameCycle v u ∧ u < w :=
  ⟨fun h ↦ ⟨cycleMin σ v, sameCycle_cycleMin σ v, h⟩,
   fun ⟨_, hu, huw⟩ ↦ lt_of_le_of_lt (cycleMin_le hu) huw⟩

/-- `w < cycleMax σ v` if and only if `w` is strictly less than some vertex in the cycle of `v`.
-/
theorem lt_cycleMax_iff_exists (σ : Equiv.Perm V) (v w : V) :
    w < cycleMax σ v ↔ ∃ u : V, σ.SameCycle v u ∧ w < u :=
  ⟨fun h ↦ ⟨cycleMax σ v, sameCycle_cycleMax σ v, h⟩,
   fun ⟨_, hu, hwu⟩ ↦ lt_of_lt_of_le hwu (le_cycleMax hu)⟩

instance instDecidableIsIDICorner (σ : Equiv.Perm V) (w : V) : Decidable (IsIDICorner σ w) :=
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  let _ : DecidableRel σ.SameCycle := fun a b ↦
    decidable_of_iff' _ (sameCycle_iff_exists_fin_pow σ a b)
  decidable_of_iff'
    ((∃ u : V, σ.SameCycle w u ∧ u < w) ∧ w < σ⁻¹ w ∧ w < σ w)
    (by rw [isIDICorner_iff, ne_cycleMin_iff_exists])

instance instDecidableIsEnclosedBy (σ : Equiv.Perm V) (v w : V) :
    Decidable (IsEnclosedBy σ v w) :=
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  let _ : DecidableRel σ.SameCycle := fun a b ↦
    decidable_of_iff' _ (sameCycle_iff_exists_fin_pow σ a b)
  decidable_of_iff'
    (¬ σ.SameCycle v w ∧ σ w ≠ w ∧
      (∃ u : V, σ.SameCycle v u ∧ u < w) ∧ (∃ u : V, σ.SameCycle v u ∧ w < u))
    (by rw [isEnclosedBy_def, cycleMin_lt_iff_exists, lt_cycleMax_iff_exists])

instance instDecidableIsPointOfSingularity (σ : Equiv.Perm V) (v w : V) :
    Decidable (IsPointOfSingularity σ v w) :=
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  let _ : DecidableRel σ.SameCycle := fun a b ↦
    decidable_of_iff' _ (sameCycle_iff_exists_fin_pow σ a b)
  decidable_of_iff' _ (isPointOfSingularity_def σ v w)

instance instDecidableIsSingularCycle (σ : Equiv.Perm V) (v : V) :
    Decidable (IsSingularCycle σ v) :=
  decidable_of_iff' _ (isSingularCycle_def σ v)

instance instDecidableIsComplex (σ : Equiv.Perm V) : Decidable (IsComplex σ) :=
  decidable_of_iff' _ (isComplex_def σ)

end Decidability

end

end LinearSubdigraph

end Papers.arxiv_2204_03367
