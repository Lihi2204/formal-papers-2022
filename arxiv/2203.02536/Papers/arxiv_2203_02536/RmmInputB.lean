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

public import Papers.arxiv_2203_02536.RmmInputRecs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# RMM Input-`B` Prefix/Suffix Footprints

This module proves `rmmTrace_B_footprints`, the exact inductive prefix and suffix footprints
around the first and last accesses to each input entry `B[i, j]` in `rmmTrace k` (Lemmas 7–8 of
`arXiv:2203.02536`, `main.tex` lines 484–534).

## Main results

* `rmmTrace_B_footprints`: exact prefix/suffix temporary, `A`, and `B` footprints around `B[i, j]`
  in `rmmTrace k` for all `k : ℕ` and `i, j < 2^k`.
-/

public section

namespace Papers.arxiv_2203_02536

section RmmInputB

/-- Helper: `B`-filtered prefix of `rmmCall k [c₁] ar₁ ac₁ br bc` equals that of
`rmmCall k [c₂] ar₂ ac₂ br bc` when both share the same `B`-block `(br, bc)`. -/
private theorem preB_filter_eq_of_same_B (k : ℕ) (c₁ c₂ : Fin 8)
    (ar₁ ac₁ ar₂ ac₂ br bc i' j' : ℕ) :
    (prefixBeforeFirst (rmmCall k [c₁] ar₁ ac₁ br bc)
        (RmmAddr.B (br + i') (bc + j'))).toFinset.filter (fun x ↦ isAddrB x = true) =
    (prefixBeforeFirst (rmmCall k [c₂] ar₂ ac₂ br bc)
        (RmmAddr.B (br + i') (bc + j'))).toFinset.filter (fun x ↦ isAddrB x = true) := by
  conv_lhs =>
    rw [rmmCall_eq_map_rmmTrace k [c₁],
      show RmmAddr.B (br + i') (bc + j') = rmmShift [c₁] ar₁ ac₁ br bc (RmmAddr.B i' j') from rfl,
      prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
  conv_rhs =>
    rw [rmmCall_eq_map_rmmTrace k [c₂],
      show RmmAddr.B (br + i') (bc + j') = rmmShift [c₂] ar₂ ac₂ br bc (RmmAddr.B i' j') from rfl,
      prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
  ext z
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hB⟩
    cases w <;> simp at hB
    exact ⟨⟨RmmAddr.B _ _, hw, by simp⟩, rfl⟩
  · rintro ⟨⟨w, hw, rfl⟩, hB⟩
    cases w <;> simp at hB
    exact ⟨⟨RmmAddr.B _ _, hw, by simp⟩, rfl⟩

/-- Exact inductive prefix/suffix footprints around `B[i, j]` in `rmmTrace k`. -/
theorem rmmTrace_B_footprints (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    ((prefixBeforeFirst (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)).card +
      (((suffixFromLast (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] (2 ^ k)).card +
      3 * tempCount (2 ^ k) + 2 * (2 ^ k) ^ 2 = gTemp k i j ∧
    ((prefixBeforeFirst (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrA x = true)).card = preBACount k i j ∧
    ((suffixFromLast (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrA x = true)).card = sufBACount k i j ∧
    insert (RmmAddr.B i j)
      (((suffixFromLast (rmmTrace k) (RmmAddr.B i j)).toFinset ∪
        (prefixBeforeFirst (rmmTrace k) (RmmAddr.B i j)).toFinset).filter
          (fun x ↦ isAddrB x = true)) = rmmBlockB 0 0 (2 ^ k) := by
  induction k generalizing i j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [rmmTrace_zero, pow_zero, rmmOutSet_one, tempCount_one, gTemp_zero,
        suffixFromLast_eq_reverse_prefixBeforeFirst, prefixBeforeFirst_cons,
        Finset.filter_singleton]
    · simp [rmmTrace_zero, preBACount_zero, prefixBeforeFirst_cons, Finset.filter_singleton]
    · simp [rmmTrace_zero, sufBACount_zero, suffixFromLast_eq_reverse_prefixBeforeFirst,
        prefixBeforeFirst_cons, Finset.filter_singleton]
    · simp [rmmTrace_zero, pow_zero, rmmBlockB_one, suffixFromLast_eq_reverse_prefixBeforeFirst,
        prefixBeforeFirst_cons, Finset.filter_insert, Finset.filter_singleton]
  | succ k ih =>
    let h := 2 ^ k
    let N := 2 ^ (k + 1)
    have hN : N = 2 * h := by dsimp only [N, h]; ring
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
    have hdisj_T_sub : ∀ {c₁ c₂ : Fin 8} {X Y : Finset RmmAddr},
        X ⊆ rmmTempSet k [c₁] → Y ⊆ rmmTempSet k [c₂] → c₁ ≠ c₂ →
          Disjoint X Y := fun hX hY hne ↦
      Disjoint.mono hX hY (rmmTempSet_disjoint_siblings (path := []) hne)
    have hdisj_T_out : ∀ (c : Fin 8) (cr cc : ℕ) (X : Finset RmmAddr),
        X ⊆ rmmTempSet k [c] → Disjoint X (rmmOutSetOff [] cr cc h) := fun c cr cc X hX ↦
      Disjoint.mono_left hX <| Finset.disjoint_left.mpr fun y hT hO ↦ by
        rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, rfl⟩
        rcases mem_rmmOutSetOff.mp hO with ⟨_, _, _, _, hEq⟩
        simp only [RmmAddr.T.injEq] at hEq
        have := congrArg List.length hEq.1; simp at this
    have hdisj_T_outN : ∀ (c : Fin 8) (X : Finset RmmAddr),
        X ⊆ rmmTempSet k [c] → Disjoint X (rmmOutSet [] N) := fun c X hX ↦
      Disjoint.mono_left hX (rmmOutSet_disjoint_child_tempSet (path := [])).symm
    have hA_row0_card : (rmmBlockA 0 0 h ∪ rmmBlockA 0 h h).card = 2 * h ^ 2 := by
      rw [Finset.card_union_of_disjoint (rmmBlockA_disjoint_of_range (by omega)),
        rmmBlockA_card, rmmBlockA_card]; ring
    have hA_rowh_card : (rmmBlockA h 0 h ∪ rmmBlockA h h h).card = 2 * h ^ 2 := by
      rw [Finset.card_union_of_disjoint (rmmBlockA_disjoint_of_range (by omega)),
        rmmBlockA_card, rmmBlockA_card]; ring
    have hB_cov_from_sub : ∀ (X : Finset RmmAddr) (br' bc' : ℕ),
        (X = rmmBlockB br' bc' h) →
        (∀ br'' bc'', (br'' = 0 ∨ br'' = h) → (bc'' = 0 ∨ bc'' = h) →
          (br'' ≠ br' ∨ bc'' ≠ bc') →
          rmmBlockB br'' bc'' h ⊆
            ((suffixFromLast (rmmTrace (k + 1)) (RmmAddr.B i j)).toFinset ∪
              (prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.B i j)).toFinset).filter
                (fun x ↦ isAddrB x = true)) →
        X ⊆ insert (RmmAddr.B i j)
            (((suffixFromLast (rmmTrace (k + 1)) (RmmAddr.B i j)).toFinset ∪
              (prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.B i j)).toFinset).filter
                (fun x ↦ isAddrB x = true)) →
        insert (RmmAddr.B i j)
          (((suffixFromLast (rmmTrace (k + 1)) (RmmAddr.B i j)).toFinset ∪
            (prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.B i j)).toFinset).filter
              (fun x ↦ isAddrB x = true)) = rmmBlockB 0 0 N := by
      intro X br' bc' hX hrest hXin
      apply Finset.Subset.antisymm
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact mem_rmmBlockB.mpr ⟨i, hi, j, hj, by simp⟩
        · rw [Finset.mem_filter, Finset.mem_union] at hy
          have hsub : y ∈ (rmmTrace (k + 1)).toFinset := by
            rcases hy.1 with h1 | h1
            · exact suffixFromLast_subset _ _ h1
            · exact prefixBeforeFirst_subset _ _ h1
          rw [← filter_isAddrB_call (k + 1) [] 0 0 0 0]
          exact Finset.mem_filter.mpr ⟨hsub, hy.2⟩
      · rw [hN, rmmBlockB_quadrants]; simp only [Nat.zero_add]
        intro y hy
        have hgo : ∀ a b, (a = 0 ∨ a = h) → (b = 0 ∨ b = h) → y ∈ rmmBlockB a b h →
            y ∈ insert (RmmAddr.B i j)
              (((suffixFromLast (rmmTrace (k + 1)) (RmmAddr.B i j)).toFinset ∪
                (prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.B i j)).toFinset).filter
                  (fun x ↦ isAddrB x = true)) := by
          intro a b ha hb hyab
          by_cases hab : a = br' ∧ b = bc'
          · rw [hab.1, hab.2, ← hX] at hyab; exact hXin hyab
          · exact Finset.mem_insert_of_mem (hrest a b ha hb (by tauto) hyab)
        simp only [Finset.mem_union] at hy
        rcases hy with ((h1 | h1) | h1) | h1
        · exact hgo 0 0 (Or.inl rfl) (Or.inl rfl) h1
        · exact hgo 0 h (Or.inl rfl) (Or.inr rfl) h1
        · exact hgo h 0 (Or.inr rfl) (Or.inl rfl) h1
        · exact hgo h h (Or.inr rfl) (Or.inr rfl) h1
    have hcall_B_cov : ∀ (c : Fin 8) (ar' ac' br' bc' i' j' : ℕ),
        i' < h → j' < h →
        insert (RmmAddr.B (br' + i') (bc' + j'))
          (((suffixFromLast (rmmCall k [c] ar' ac' br' bc')
              (RmmAddr.B (br' + i') (bc' + j'))).toFinset ∪
            (prefixBeforeFirst (rmmCall k [c] ar' ac' br' bc')
              (RmmAddr.B (br' + i') (bc' + j'))).toFinset).filter
              (fun x ↦ isAddrB x = true)) = rmmBlockB br' bc' h := by
      intro c ar' ac' br' bc' i' j' hi' hj'
      have hih := (ih hi' hj').2.2.2
      have h0 : insert (RmmAddr.B (br' + i') (bc' + j'))
          (((suffixFromLast (rmmCall k [c] ar' ac' br' bc')
              (RmmAddr.B (br' + i') (bc' + j'))).toFinset ∪
            (prefixBeforeFirst (rmmCall k [c] ar' ac' br' bc')
              (RmmAddr.B (br' + i') (bc' + j'))).toFinset).filter
              (fun x ↦ isAddrB x = true)) =
          (insert (RmmAddr.B i' j')
            (((suffixFromLast (rmmTrace k) (RmmAddr.B i' j')).toFinset ∪
              (prefixBeforeFirst (rmmTrace k) (RmmAddr.B i' j')).toFinset).filter
                (fun x ↦ isAddrB x = true))).image (rmmShift [c] ar' ac' br' bc') := by
        rw [rmmCall_eq_map_rmmTrace, show RmmAddr.B (br' + i') (bc' + j') =
            rmmShift [c] ar' ac' br' bc' (RmmAddr.B i' j') from rfl,
          suffixFromLast_map (rmmShift_injective ..), prefixBeforeFirst_map (rmmShift_injective ..),
          list_toFinset_map, list_toFinset_map, ← Finset.image_union, Finset.image_insert]
        congr 1
        ext y; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hpy⟩; exact ⟨x, ⟨hx, by rwa [isAddrB_shift] at hpy⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hpx⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [isAddrB_shift]⟩
      rw [h0, hih, rmmBlockB_image_shift]
    by_cases hih : i < h <;> by_cases hjh : j < h
    · -- Quadrant `(i < h, j < h)`: first in `C0`, last in `C4`!
      have hmemC0 : RmmAddr.B i j ∈ C0 :=
        (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hmemC4 : RmmAddr.B i j ∈ C4 :=
        (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hnotC5 : RmmAddr.B i j ∉ C5 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hnotC6 : RmmAddr.B i j ∉ C6 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hnotC7 : RmmAddr.B i j ∉ C7 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hpre : prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.B i j) =
          prefixBeforeFirst C0 (RmmAddr.B i j) := by
        rw [htr]
        repeat rw [prefixBeforeFirst_append_of_mem_left (by simp [hmemC0])]
      have hsuf : suffixFromLast (rmmTrace (k + 1)) (RmmAddr.B i j) =
          suffixFromLast C4 (RmmAddr.B i j) ++ C5 ++ A45 ++ C6 ++ C7 ++ A67 := by
        rw [htr]
        rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC7,
          suffixFromLast_append_of_notMem_right hnotC6,
          suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC5,
          suffixFromLast_append_of_mem_right hmemC4]
      have hih' := ih hih hjh
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpre, hsuf]
        have hpreT := preB_call_T_card k [0] 0 0 0 0 (i := i) (j := j)
        have hsufT_base := sufB_call_T_card k [4] h 0 0 0 (i := i) (j := j)
        simp only [Nat.zero_add] at hpreT hsufT_base
        have hsuf_eq :
            ((suffixFromLast C4 (RmmAddr.B i j) ++ C5 ++ A45 ++ C6 ++ C7 ++ A67).toFinset.filter
              (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] N =
            (((suffixFromLast C4 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
              rmmOutSet [4] h) ∪
            rmmTempSet k [5] ∪ rmmTempSet k [6] ∪ rmmTempSet k [7] ∪ rmmOutSet [] N := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C5, C6, C7, A45, A67]
          have hsub5 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [5])
          have hsub6 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [6])
          have hsub7 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [7])
          have ho2 : rmmOutSetOff [] h 0 h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have ho3 : rmmOutSetOff [] h h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have hao2 := Finset.union_eq_left.mpr ho2
          have hao3 := Finset.union_eq_left.mpr ho3
          calc _ = (((suffixFromLast C4 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [4] h) ∪
              (rmmTempSet k [5] ∪ rmmOutSet [5] h) ∪ (rmmTempSet k [6] ∪ rmmOutSet [6] h) ∪
              (rmmTempSet k [7] ∪ rmmOutSet [7] h) ∪
              ((rmmOutSet [] N ∪ rmmOutSetOff [] h 0 h) ∪ rmmOutSetOff [] h h h) := by ac_rfl
            _ = _ := by rw [hsub5, hsub6, hsub7, hao2, hao3]
        rw [hsuf_eq]
        have hc4_sub : (((suffixFromLast C4 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [4] h) ⊆ rmmTempSet k [4] :=
          (child_T_subset_tempSet k 4 h 0 0 0 (RmmAddr.B i j)).2
        have hS4_card : (((suffixFromLast C4 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [4] h).card = _ := hsufT_base
        generalize (((suffixFromLast C4 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [4] h) = S4 at hc4_sub hS4_card ⊢
        have hsuf_c : (S4 ∪ rmmTempSet k [5] ∪ rmmTempSet k [6] ∪ rmmTempSet k [7] ∪
            rmmOutSet [] N).card = S4.card + tempCount h + tempCount h + tempCount h + N ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨hdisj_T_outN _ _ hc4_sub, hdisj_T_outN _ _ Finset.Subset.rfl⟩,
              hdisj_T_outN _ _ Finset.Subset.rfl⟩, hdisj_T_outN _ _ Finset.Subset.rfl⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨hdisj_T_sub hc4_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_sub hc4_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (hdisj_T_sub hc4_sub Finset.Subset.rfl (by decide)),
            rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmOutSet_card]
        rw [hsuf_c, hS4_card]; dsimp only [C0]; rw [hpreT]
        rw [gTemp_succ k hi hj, Nat.mod_eq_of_lt hih, Nat.mod_eq_of_lt hjh]
        have hTh := tempCount_two_mul (Nat.one_le_pow k 2 (by omega))
        have hih1 := hih'.1
        dsimp only [h, N] at hN hih hjh hih1 ⊢
        rw [hN, hTh]
        simp only [show ¬ (2 ^ k ≤ i) by omega, show ¬ (2 ^ k ≤ j) by omega, ↓reduceIte]
        have hsq : (2 * 2 ^ k) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
        omega
      · rw [hpre]
        have h1 := preB_call_A_card k [0] 0 0 0 0 (i := i) (j := j)
        simp only [Nat.zero_add] at h1
        rw [h1, hih'.2.1, preBACount_succ]
        simp [hih, hjh, h]
      · rw [hsuf]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
          filter_isAddrA_addLoop, Finset.union_empty, C5, C6, C7, A45, A67]
        have hsub : (suffixFromLast C4 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrA x = true) ⊆ rmmBlockA h 0 h :=
          (child_A_subset_block k 4 h 0 0 0 _).2
        have heq : ((suffixFromLast C4 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrA x = true)) ∪ rmmBlockA h h h ∪ rmmBlockA h 0 h ∪ rmmBlockA h h h =
            rmmBlockA h 0 h ∪ rmmBlockA h h h := by
          have habs := Finset.union_eq_left.mpr hsub
          calc _ = (rmmBlockA h 0 h ∪ ((suffixFromLast C4 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrA x = true))) ∪ (rmmBlockA h h h ∪ rmmBlockA h h h) := by ac_rfl
            _ = _ := by rw [habs, Finset.union_idempotent]
        rw [heq, hA_rowh_card, sufBACount_succ]; simp [hjh, h]
      · apply hB_cov_from_sub (rmmBlockB 0 0 h) 0 0 rfl
        · intro a b ha hb hne y hy
          rw [hsuf]
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
            filter_isAddrB_addLoop, Finset.union_empty, Finset.mem_union, C5, C6, C7, A45, A67]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · simp at hne
          · simp [h, hy]
          · simp [h, hy]
          · simp [h, hy]
        · intro y hy
          have hC4_cov := hcall_B_cov 4 h 0 0 0 i j hih hjh
          simp only [Nat.zero_add] at hC4_cov
          have hpre4 : (prefixBeforeFirst C0 (RmmAddr.B i j)).toFinset.filter
              (fun x ↦ isAddrB x = true) =
              (prefixBeforeFirst C4 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrB x = true) := by
            have := preB_filter_eq_of_same_B k 0 4 0 0 h 0 0 0 i j
            simpa only [Nat.zero_add, C0, C4] using this
          rw [← hC4_cov, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact Finset.mem_insert_self _ _
          · rw [Finset.filter_union, ← hpre4, Finset.mem_union] at hy
            apply Finset.mem_insert_of_mem
            rw [hpre, hsuf]
            simp only [List.toFinset_append, Finset.filter_union, Finset.mem_union]
            rcases hy with hs4 | hp0
            · left; left; left; left; left; left; exact hs4
            · right; exact hp0
    · -- Quadrant `(i < h, h ≤ j < 2*h)`: first in `C2`, last in `C6`!
      have hj' : j - h < h := by omega
      have hjeq : h + (j - h) = j := by omega
      have hnotC0 : RmmAddr.B i j ∉ C0 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hnotC1 : RmmAddr.B i j ∉ C1 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hmemC2 : RmmAddr.B i j ∈ C2 :=
        (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hmemC6 : RmmAddr.B i j ∈ C6 :=
        (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hnotC7 : RmmAddr.B i j ∉ C7 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hpre : prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.B i j) =
          C0 ++ C1 ++ A01 ++ prefixBeforeFirst C2 (RmmAddr.B i j) := by
        rw [show rmmTrace (k + 1) = ((C0 ++ C1 ++ A01) ++ C2) ++
              (C3 ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 ++ A67) by
            rw [htr]; simp [List.append_assoc],
          prefixBeforeFirst_append_of_mem_left (by simp [hmemC2]),
          prefixBeforeFirst_append_of_notMem_left (by
            simp only [List.mem_append, not_or]
            exact ⟨⟨hnotC0, hnotC1⟩, not_mem_rmmAddLoop_B _ _ _ _ _ _ i j⟩)]
      have hsuf : suffixFromLast (rmmTrace (k + 1)) (RmmAddr.B i j) =
          suffixFromLast C6 (RmmAddr.B i j) ++ C7 ++ A67 := by
        rw [htr]
        rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC7,
          suffixFromLast_append_of_mem_right hmemC6]
      have hih' := ih hih hj'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpre, hsuf]
        have hpreT := preB_call_T_card k [2] 0 0 0 h (i := i) (j := j - h)
        have hsufT_base := sufB_call_T_card k [6] h 0 0 h (i := i) (j := j - h)
        simp only [Nat.zero_add, hjeq] at hpreT hsufT_base
        have hpre_eq :
            (C0 ++ C1 ++ A01 ++ prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter
              (fun x ↦ isAddrT x = true) =
            rmmTempSet k [0] ∪ rmmTempSet k [1] ∪
            ((prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
            rmmOutSetOff [] 0 0 h := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C0, C1, A01]
          have hsub0 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [0])
          have hsub1 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [1])
          calc _ = (rmmTempSet k [0] ∪ rmmOutSet [0] h) ∪ (rmmTempSet k [1] ∪ rmmOutSet [1] h) ∪
                ((prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter
                  (fun x ↦ isAddrT x = true)) ∪ rmmOutSetOff [] 0 0 h := by ac_rfl
            _ = _ := by rw [hsub0, hsub1]
        have hsuf_eq :
            ((suffixFromLast C6 (RmmAddr.B i j) ++ C7 ++ A67).toFinset.filter
              (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] N =
            (((suffixFromLast C6 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
              rmmOutSet [6] h) ∪ rmmTempSet k [7] ∪ rmmOutSet [] N := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C7, A67]
          have hsub7 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [7])
          have ho3 : rmmOutSetOff [] h h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have hao3 := Finset.union_eq_left.mpr ho3
          calc _ = (((suffixFromLast C6 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [6] h) ∪
              (rmmTempSet k [7] ∪ rmmOutSet [7] h) ∪
              (rmmOutSet [] N ∪ rmmOutSetOff [] h h h) := by ac_rfl
            _ = _ := by rw [hsub7, hao3]
        rw [hpre_eq, hsuf_eq]
        have hc2_sub : ((prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ⊆ rmmTempSet k [2] :=
          (child_T_subset_tempSet k 2 0 0 0 h (RmmAddr.B i j)).1
        have hc6_sub : (((suffixFromLast C6 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [6] h) ⊆ rmmTempSet k [6] :=
          (child_T_subset_tempSet k 6 h 0 0 h (RmmAddr.B i j)).2
        have hP2_card : ((prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)).card = _ := hpreT
        have hS6_card : (((suffixFromLast C6 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [6] h).card = _ := hsufT_base
        generalize ((prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) = P2 at hc2_sub hP2_card ⊢
        generalize (((suffixFromLast C6 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [6] h) = S6 at hc6_sub hS6_card ⊢
        have hpre_c : (rmmTempSet k [0] ∪ rmmTempSet k [1] ∪ P2 ∪ rmmOutSetOff [] 0 0 h).card =
            tempCount h + tempCount h + P2.card + h ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨hdisj_T_out _ _ _ _ Finset.Subset.rfl, hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ hc2_sub⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_sub Finset.Subset.rfl hc2_sub (by decide),
              hdisj_T_sub Finset.Subset.rfl hc2_sub (by decide)⟩),
            Finset.card_union_of_disjoint
              (hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)),
            rmmTempSet_card, rmmTempSet_card, rmmOutSetOff_card]
        have hsuf_c : (S6 ∪ rmmTempSet k [7] ∪ rmmOutSet [] N).card =
            S6.card + tempCount h + N ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_outN _ _ hc6_sub, hdisj_T_outN _ _ Finset.Subset.rfl⟩),
            Finset.card_union_of_disjoint (hdisj_T_sub hc6_sub Finset.Subset.rfl (by decide)),
            rmmTempSet_card, rmmOutSet_card]
        rw [hpre_c, hsuf_c, hP2_card, hS6_card]
        rw [gTemp_succ k hi hj, Nat.mod_eq_of_lt hih,
          show j % h = j - h by
            have : j = (j - h) + h := by omega
            conv_lhs => rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hj']
        have hTh := tempCount_two_mul (Nat.one_le_pow k 2 (by omega))
        have hih1 := hih'.1
        dsimp only [h, N] at hN hih hjh hih1 ⊢
        rw [hN, hTh]
        simp only [show ¬ (2 ^ k ≤ i) by omega, show 2 ^ k ≤ j by omega, ↓reduceIte]
        have hsq : (2 * 2 ^ k) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
        omega
      · rw [hpre]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
          filter_isAddrA_addLoop, Finset.union_empty, C0, C1, A01]
        have hsub : (prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrA x = true) ⊆ rmmBlockA 0 0 h :=
          (child_A_subset_block k 2 0 0 0 h _).1
        have heq : rmmBlockA 0 0 h ∪ rmmBlockA 0 h h ∪
            ((prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrA x = true)) =
            rmmBlockA 0 0 h ∪ rmmBlockA 0 h h := by
          have habs := Finset.union_eq_left.mpr hsub
          calc _ = (rmmBlockA 0 0 h ∪ ((prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrA x = true))) ∪ rmmBlockA 0 h h := by ac_rfl
            _ = _ := by rw [habs]
        rw [heq, hA_row0_card, preBACount_succ]; simp [hjh, h]
      · rw [hsuf]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
          filter_isAddrA_addLoop, Finset.union_empty, C7, A67]
        have hdisj : Disjoint ((suffixFromLast C6 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrA x = true)) (rmmBlockA h h h) :=
          Disjoint.mono_left (child_A_subset_block k 6 h 0 0 h _).2
            (rmmBlockA_disjoint_of_range (by omega))
        rw [Finset.card_union_of_disjoint hdisj, rmmBlockA_card]
        have h1 := sufB_call_A_card k [6] h 0 0 h (i := i) (j := j - h)
        simp only [Nat.zero_add, hjeq] at h1
        rw [h1, hih'.2.2.1, sufBACount_succ]
        simp [hih, hjh, h, add_comm]
      · apply hB_cov_from_sub (rmmBlockB 0 h h) 0 h rfl
        · intro a b ha hb hne y hy
          rw [hpre, hsuf]
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
            filter_isAddrB_addLoop, Finset.union_empty, Finset.mem_union, C0, C1, C7, A01, A67]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · simp [h, hy]
          · simp at hne
          · simp [h, hy]
          · simp [h, hy]
        · intro y hy
          have hC6_cov := hcall_B_cov 6 h 0 0 h i (j - h) hih hj'
          simp only [Nat.zero_add, hjeq] at hC6_cov
          have hpre6 : (prefixBeforeFirst C2 (RmmAddr.B i j)).toFinset.filter
              (fun x ↦ isAddrB x = true) =
              (prefixBeforeFirst C6 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrB x = true) := by
            have := preB_filter_eq_of_same_B k 2 6 0 0 h 0 0 h i (j - h)
            simpa only [Nat.zero_add, hjeq, C2, C6] using this
          rw [← hC6_cov, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact Finset.mem_insert_self _ _
          · rw [Finset.filter_union, ← hpre6, Finset.mem_union] at hy
            apply Finset.mem_insert_of_mem
            rw [hpre, hsuf]
            simp only [List.toFinset_append, Finset.filter_union, Finset.mem_union]
            rcases hy with hs6 | hp2
            · left; left; left; exact hs6
            · right; right; exact hp2
    · -- Quadrant `(h ≤ i < 2*h, j < h)`: first in `C1`, last in `C5`!
      have hi' : i - h < h := by omega
      have hieq : h + (i - h) = i := by omega
      have hnotC0 : RmmAddr.B i j ∉ C0 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hmemC1 : RmmAddr.B i j ∈ C1 :=
        (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hmemC5 : RmmAddr.B i j ∈ C5 :=
        (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hnotC6 : RmmAddr.B i j ∉ C6 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hnotC7 : RmmAddr.B i j ∉ C7 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hpre : prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.B i j) =
          C0 ++ prefixBeforeFirst C1 (RmmAddr.B i j) := by
        rw [show rmmTrace (k + 1) = (C0 ++ C1) ++
              (A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 ++ A67) by
            rw [htr]; simp [List.append_assoc],
          prefixBeforeFirst_append_of_mem_left (by simp [hmemC1]),
          prefixBeforeFirst_append_of_notMem_left hnotC0]
      have hsuf : suffixFromLast (rmmTrace (k + 1)) (RmmAddr.B i j) =
          suffixFromLast C5 (RmmAddr.B i j) ++ A45 ++ C6 ++ C7 ++ A67 := by
        rw [htr]
        rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC7,
          suffixFromLast_append_of_notMem_right hnotC6,
          suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ i j),
          suffixFromLast_append_of_mem_right hmemC5]
      have hih' := ih hi' hjh
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpre, hsuf]
        have hpreT := preB_call_T_card k [1] 0 h h 0 (i := i - h) (j := j)
        have hsufT_base := sufB_call_T_card k [5] h h h 0 (i := i - h) (j := j)
        simp only [Nat.zero_add, hieq] at hpreT hsufT_base
        have hpre_eq :
            (C0 ++ prefixBeforeFirst C1 (RmmAddr.B i j)).toFinset.filter
              (fun x ↦ isAddrT x = true) =
            rmmTempSet k [0] ∪
            ((prefixBeforeFirst C1 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrT x =
              true)) := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call, C0]
        have hsuf_eq :
            ((suffixFromLast C5 (RmmAddr.B i j) ++ A45 ++ C6 ++ C7 ++ A67).toFinset.filter
              (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] N =
            (((suffixFromLast C5 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
              rmmOutSet [5] h) ∪ rmmOutSet [4] h ∪
            rmmTempSet k [6] ∪ rmmTempSet k [7] ∪ rmmOutSet [] N := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C6, C7, A45, A67]
          have hsub6 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [6])
          have hsub7 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [7])
          have ho2 : rmmOutSetOff [] h 0 h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have ho3 : rmmOutSetOff [] h h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have hao2 := Finset.union_eq_left.mpr ho2
          have hao3 := Finset.union_eq_left.mpr ho3
          calc _ = (((suffixFromLast C5 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [5] h) ∪ rmmOutSet [4] h ∪
              (rmmTempSet k [6] ∪ rmmOutSet [6] h) ∪ (rmmTempSet k [7] ∪ rmmOutSet [7] h) ∪
              ((rmmOutSet [] N ∪ rmmOutSetOff [] h 0 h) ∪ rmmOutSetOff [] h h h) := by ac_rfl
            _ = _ := by rw [hsub6, hsub7, hao2, hao3]
        rw [hpre_eq, hsuf_eq]
        have hc1_sub : ((prefixBeforeFirst C1 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ⊆ rmmTempSet k [1] :=
          (child_T_subset_tempSet k 1 0 h h 0 (RmmAddr.B i j)).1
        have hc5_sub : (((suffixFromLast C5 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [5] h) ⊆ rmmTempSet k [5] :=
          (child_T_subset_tempSet k 5 h h h 0 (RmmAddr.B i j)).2
        have hP1_card : ((prefixBeforeFirst C1 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)).card = _ := hpreT
        have hS5_card : (((suffixFromLast C5 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [5] h).card = _ := hsufT_base
        have ho4_sub := rmmOutSet_subset_rmmTempSet k [4]
        generalize ((prefixBeforeFirst C1 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) = P1 at hc1_sub hP1_card ⊢
        generalize (((suffixFromLast C5 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [5] h) = S5 at hc5_sub hS5_card ⊢
        have hpre_c : (rmmTempSet k [0] ∪ P1).card = tempCount h + P1.card := by
          rw [Finset.card_union_of_disjoint (hdisj_T_sub Finset.Subset.rfl hc1_sub (by decide)),
            rmmTempSet_card]
        have hsuf_c : (S5 ∪ rmmOutSet [4] h ∪ rmmTempSet k [6] ∪ rmmTempSet k [7] ∪
            rmmOutSet [] N).card = S5.card + h ^ 2 + tempCount h + tempCount h + N ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨hdisj_T_outN _ _ hc5_sub, hdisj_T_outN _ _ ho4_sub⟩,
              hdisj_T_outN _ _ Finset.Subset.rfl⟩, hdisj_T_outN _ _ Finset.Subset.rfl⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨hdisj_T_sub hc5_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub ho4_sub Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_sub hc5_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub ho4_sub Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (hdisj_T_sub hc5_sub ho4_sub (by decide)),
            rmmOutSet_card, rmmTempSet_card, rmmTempSet_card, rmmOutSet_card]
        rw [hpre_c, hsuf_c, hP1_card, hS5_card]
        rw [gTemp_succ k hi hj, Nat.mod_eq_of_lt hjh,
          show i % h = i - h by
            have : i = (i - h) + h := by omega
            conv_lhs => rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hi']
        have hTh := tempCount_two_mul (Nat.one_le_pow k 2 (by omega))
        have hih1 := hih'.1
        dsimp only [h, N] at hN hih hjh hih1 ⊢
        rw [hN, hTh]
        simp only [show 2 ^ k ≤ i by omega, show ¬ (2 ^ k ≤ j) by omega, ↓reduceIte]
        have hsq : (2 * 2 ^ k) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
        omega
      · rw [hpre]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call, C0]
        have hdisj : Disjoint (rmmBlockA 0 0 h)
            ((prefixBeforeFirst C1 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrA x = true)) :=
          Disjoint.mono_right (child_A_subset_block k 1 0 h h 0 _).1
            (rmmBlockA_disjoint_of_range (by omega))
        rw [Finset.card_union_of_disjoint hdisj, rmmBlockA_card]
        have h1 := preB_call_A_card k [1] 0 h h 0 (i := i - h) (j := j)
        simp only [Nat.zero_add, hieq] at h1
        rw [h1, hih'.2.1, preBACount_succ]
        simp [hih, hjh, h]
      · rw [hsuf]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
          filter_isAddrA_addLoop, Finset.union_empty, C6, C7, A45, A67]
        have hsub : (suffixFromLast C5 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrA x = true) ⊆ rmmBlockA h h h :=
          (child_A_subset_block k 5 h h h 0 _).2
        have heq : ((suffixFromLast C5 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrA x = true)) ∪ rmmBlockA h 0 h ∪ rmmBlockA h h h =
            rmmBlockA h 0 h ∪ rmmBlockA h h h := by
          have habs := Finset.union_eq_left.mpr hsub
          calc _ = rmmBlockA h 0 h ∪ (rmmBlockA h h h ∪
                ((suffixFromLast C5 (RmmAddr.B i j)).toFinset.filter
                  (fun x ↦ isAddrA x = true))) := by ac_rfl
            _ = _ := by rw [habs]
        rw [heq, hA_rowh_card, sufBACount_succ]; simp [hjh, h]
      · apply hB_cov_from_sub (rmmBlockB h 0 h) h 0 rfl
        · intro a b ha hb hne y hy
          rw [hpre, hsuf]
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
            filter_isAddrB_addLoop, Finset.union_empty, Finset.mem_union, C0, C6, C7, A45, A67]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · simp [h, hy]
          · simp [h, hy]
          · simp at hne
          · simp [h, hy]
        · intro y hy
          have hC5_cov := hcall_B_cov 5 h h h 0 (i - h) j hi' hjh
          simp only [Nat.zero_add, hieq] at hC5_cov
          have hpre5 : (prefixBeforeFirst C1 (RmmAddr.B i j)).toFinset.filter
              (fun x ↦ isAddrB x = true) =
              (prefixBeforeFirst C5 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrB x = true) := by
            have := preB_filter_eq_of_same_B k 1 5 0 h h h h 0 (i - h) j
            simpa only [Nat.zero_add, hieq, C1, C5] using this
          rw [← hC5_cov, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact Finset.mem_insert_self _ _
          · rw [Finset.filter_union, ← hpre5, Finset.mem_union] at hy
            apply Finset.mem_insert_of_mem
            rw [hpre, hsuf]
            simp only [List.toFinset_append, Finset.filter_union, Finset.mem_union]
            rcases hy with hs5 | hp1
            · simp [C5, hs5]
            · simp [hp1]
    · -- Quadrant `(h ≤ i < 2*h, h ≤ j < 2*h)`: first in `C3`, last in `C7`!
      have hi' : i - h < h := by omega
      have hj' : j - h < h := by omega
      have hieq : h + (i - h) = i := by omega
      have hjeq : h + (j - h) = j := by omega
      have hnotC0 : RmmAddr.B i j ∉ C0 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hnotC1 : RmmAddr.B i j ∉ C1 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hnotC2 : RmmAddr.B i j ∉ C2 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
      have hmemC3 : RmmAddr.B i j ∈ C3 :=
        (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hmemC7 : RmmAddr.B i j ∈ C7 :=
        (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hpre : prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.B i j) =
          C0 ++ C1 ++ A01 ++ C2 ++ prefixBeforeFirst C3 (RmmAddr.B i j) := by
        rw [show rmmTrace (k + 1) = ((C0 ++ C1 ++ A01 ++ C2) ++ C3) ++
              (A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 ++ A67) by
            rw [htr]; simp [List.append_assoc],
          prefixBeforeFirst_append_of_mem_left (by simp [hmemC3]),
          prefixBeforeFirst_append_of_notMem_left (by
            simp only [List.mem_append, not_or]
            exact ⟨⟨⟨hnotC0, hnotC1⟩, not_mem_rmmAddLoop_B _ _ _ _ _ _ i j⟩, hnotC2⟩)]
      have hsuf : suffixFromLast (rmmTrace (k + 1)) (RmmAddr.B i j) =
          suffixFromLast C7 (RmmAddr.B i j) ++ A67 := by
        rw [htr]
        rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ i j),
          suffixFromLast_append_of_mem_right hmemC7]
      have hih' := ih hi' hj'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpre, hsuf]
        have hpreT := preB_call_T_card k [3] 0 h h h (i := i - h) (j := j - h)
        have hsufT_base := sufB_call_T_card k [7] h h h h (i := i - h) (j := j - h)
        simp only [hieq, hjeq] at hpreT hsufT_base
        have hpre_eq :
            (C0 ++ C1 ++ A01 ++ C2 ++ prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter
              (fun x ↦ isAddrT x = true) =
            rmmTempSet k [0] ∪ rmmTempSet k [1] ∪ rmmTempSet k [2] ∪
            ((prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
            rmmOutSetOff [] 0 0 h := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C0, C1, C2, A01]
          have hsub0 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [0])
          have hsub1 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [1])
          calc _ = (rmmTempSet k [0] ∪ rmmOutSet [0] h) ∪ (rmmTempSet k [1] ∪ rmmOutSet [1] h) ∪
                rmmTempSet k [2] ∪
                ((prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter
                  (fun x ↦ isAddrT x = true)) ∪ rmmOutSetOff [] 0 0 h := by ac_rfl
            _ = _ := by rw [hsub0, hsub1]
        have hsuf_eq :
            ((suffixFromLast C7 (RmmAddr.B i j) ++ A67).toFinset.filter
              (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] N =
            (((suffixFromLast C7 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
              rmmOutSet [7] h) ∪ rmmOutSet [6] h ∪ rmmOutSet [] N := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_addLoop, A67]
          have ho3 : rmmOutSetOff [] h h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have hao3 := Finset.union_eq_left.mpr ho3
          calc _ = (((suffixFromLast C7 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [7] h) ∪ rmmOutSet [6] h ∪
              (rmmOutSet [] N ∪ rmmOutSetOff [] h h h) := by ac_rfl
            _ = _ := by rw [hao3]
        rw [hpre_eq, hsuf_eq]
        have hc3_sub : ((prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ⊆ rmmTempSet k [3] :=
          (child_T_subset_tempSet k 3 0 h h h (RmmAddr.B i j)).1
        have hc7_sub : (((suffixFromLast C7 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [7] h) ⊆ rmmTempSet k [7] :=
          (child_T_subset_tempSet k 7 h h h h (RmmAddr.B i j)).2
        have hP3_card : ((prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)).card = _ := hpreT
        have hS7_card : (((suffixFromLast C7 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [7] h).card = _ := hsufT_base
        have ho6_sub := rmmOutSet_subset_rmmTempSet k [6]
        generalize ((prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) = P3 at hc3_sub hP3_card ⊢
        generalize (((suffixFromLast C7 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [7] h) = S7 at hc7_sub hS7_card ⊢
        have hpre_c : (rmmTempSet k [0] ∪ rmmTempSet k [1] ∪ rmmTempSet k [2] ∪ P3 ∪
            rmmOutSetOff [] 0 0 h).card =
            tempCount h + tempCount h + tempCount h + P3.card + h ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨hdisj_T_out _ _ _ _ Finset.Subset.rfl, hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩, hdisj_T_out _ _ _ _ hc3_sub⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨hdisj_T_sub Finset.Subset.rfl hc3_sub (by decide),
              hdisj_T_sub Finset.Subset.rfl hc3_sub (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl hc3_sub (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint
              (hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)),
            rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmOutSetOff_card]
        have hsuf_c : (S7 ∪ rmmOutSet [6] h ∪ rmmOutSet [] N).card = S7.card + h ^ 2 + N ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_outN _ _ hc7_sub, hdisj_T_outN _ _ ho6_sub⟩),
            Finset.card_union_of_disjoint (hdisj_T_sub hc7_sub ho6_sub (by decide)),
            rmmOutSet_card, rmmOutSet_card]
        rw [hpre_c, hsuf_c, hP3_card, hS7_card]
        rw [gTemp_succ k hi hj,
          show i % h = i - h by
            have : i = (i - h) + h := by omega
            conv_lhs => rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hi',
          show j % h = j - h by
            have : j = (j - h) + h := by omega
            conv_lhs => rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hj']
        have hTh := tempCount_two_mul (Nat.one_le_pow k 2 (by omega))
        have hih1 := hih'.1
        dsimp only [h, N] at hN hih hjh hih1 ⊢
        rw [hN, hTh]
        simp only [show 2 ^ k ≤ i by omega, show 2 ^ k ≤ j by omega, ↓reduceIte]
        have hsq : (2 * 2 ^ k) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
        omega
      · rw [hpre]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
          filter_isAddrA_addLoop, Finset.union_empty, C0, C1, C2, A01]
        have hsub : (prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter
            (fun x ↦ isAddrA x = true) ⊆ rmmBlockA 0 h h :=
          (child_A_subset_block k 3 0 h h h _).1
        have heq : rmmBlockA 0 0 h ∪ rmmBlockA 0 h h ∪ rmmBlockA 0 0 h ∪
            ((prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter (fun x ↦ isAddrA x = true)) =
            rmmBlockA 0 0 h ∪ rmmBlockA 0 h h := by
          have habs := Finset.union_eq_left.mpr hsub
          calc _ = (rmmBlockA 0 0 h ∪ rmmBlockA 0 0 h) ∪ (rmmBlockA 0 h h ∪
                ((prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter
                  (fun x ↦ isAddrA x = true))) := by ac_rfl
            _ = _ := by rw [Finset.union_idempotent, habs]
        rw [heq, hA_row0_card, preBACount_succ]; simp [hjh, h]
      · rw [hsuf]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_addLoop,
          Finset.union_empty, A67]
        have h1 := sufB_call_A_card k [7] h h h h (i := i - h) (j := j - h)
        simp only [hieq, hjeq] at h1
        rw [h1, hih'.2.2.1, sufBACount_succ]
        simp [hih, hjh, h]
      · apply hB_cov_from_sub (rmmBlockB h h h) h h rfl
        · intro a b ha hb hne y hy
          rw [hpre]
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
            filter_isAddrB_addLoop, Finset.union_empty, Finset.mem_union, C0, C1, C2, A01]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · simp [h, hy]
          · simp [h, hy]
          · simp [h, hy]
          · simp at hne
        · intro y hy
          have hC7_cov := hcall_B_cov 7 h h h h (i - h) (j - h) hi' hj'
          simp only [hieq, hjeq] at hC7_cov
          have hpre7 : (prefixBeforeFirst C3 (RmmAddr.B i j)).toFinset.filter
              (fun x ↦ isAddrB x = true) =
              (prefixBeforeFirst C7 (RmmAddr.B i j)).toFinset.filter
                (fun x ↦ isAddrB x = true) := by
            have := preB_filter_eq_of_same_B k 3 7 0 h h h h h (i - h) (j - h)
            simpa only [hieq, hjeq, C3, C7] using this
          rw [← hC7_cov, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact Finset.mem_insert_self _ _
          · rw [Finset.filter_union, ← hpre7, Finset.mem_union] at hy
            apply Finset.mem_insert_of_mem
            rw [hpre, hsuf]
            simp only [List.toFinset_append, Finset.filter_union, Finset.mem_union]
            rcases hy with hs7 | hp3
            · left; left; exact hs7
            · right; right; exact hp3

end RmmInputB

end Papers.arxiv_2203_02536
