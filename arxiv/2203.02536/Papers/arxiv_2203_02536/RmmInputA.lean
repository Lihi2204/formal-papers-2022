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
# RMM Input-`A` Prefix/Suffix Footprints

This module proves `rmmTrace_A_footprints`, the exact inductive prefix and suffix footprints
around the first and last accesses to each input entry `A[i, j]` in `rmmTrace k` (Lemmas 5–6 of
`arXiv:2203.02536`, `main.tex` lines 426–483).

## Main results

* `rmmTrace_A_footprints`: exact prefix/suffix temporary, `B`, and `A` footprints around `A[i, j]`
  in `rmmTrace k` for all `k : ℕ` and `i, j < 2^k`.
-/

public section

namespace Papers.arxiv_2203_02536

section RmmInputA

/-- Helper: `A`-filtered prefix of `rmmCall k [c₁] ar ac br₁ bc₁` equals that of
`rmmCall k [c₂] ar ac br₂ bc₂` when both share the same `A`-block `(ar, ac)`. -/
private theorem preA_filter_eq_of_same_A (k : ℕ) (c₁ c₂ : Fin 8)
    (ar ac br₁ bc₁ br₂ bc₂ i' j' : ℕ) :
    (prefixBeforeFirst (rmmCall k [c₁] ar ac br₁ bc₁)
        (RmmAddr.A (ar + i') (ac + j'))).toFinset.filter (fun x ↦ isAddrA x = true) =
    (prefixBeforeFirst (rmmCall k [c₂] ar ac br₂ bc₂)
        (RmmAddr.A (ar + i') (ac + j'))).toFinset.filter (fun x ↦ isAddrA x = true) := by
  conv_lhs =>
    rw [rmmCall_eq_map_rmmTrace k [c₁],
      show RmmAddr.A (ar + i') (ac + j') = rmmShift [c₁] ar ac br₁ bc₁ (RmmAddr.A i' j') from rfl,
      prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
  conv_rhs =>
    rw [rmmCall_eq_map_rmmTrace k [c₂],
      show RmmAddr.A (ar + i') (ac + j') = rmmShift [c₂] ar ac br₂ bc₂ (RmmAddr.A i' j') from rfl,
      prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
  ext z
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hA⟩
    cases w <;> simp at hA
    exact ⟨⟨RmmAddr.A _ _, hw, by simp⟩, rfl⟩
  · rintro ⟨⟨w, hw, rfl⟩, hA⟩
    cases w <;> simp at hA
    exact ⟨⟨RmmAddr.A _ _, hw, by simp⟩, rfl⟩

/-- Exact inductive prefix/suffix footprints around `A[i, j]` in `rmmTrace k`. -/
theorem rmmTrace_A_footprints (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    ((prefixBeforeFirst (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)).card +
      (((suffixFromLast (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] (2 ^ k)).card +
      tempCount (2 ^ k) + (2 ^ k) ^ 2 = fTemp k i j ∧
    ((prefixBeforeFirst (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrB x = true)).card = preABCount k i j ∧
    ((suffixFromLast (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrB x = true)).card = sufABCount k i j ∧
    insert (RmmAddr.A i j)
      (((suffixFromLast (rmmTrace k) (RmmAddr.A i j)).toFinset ∪
        (prefixBeforeFirst (rmmTrace k) (RmmAddr.A i j)).toFinset).filter
          (fun x ↦ isAddrA x = true)) = rmmBlockA 0 0 (2 ^ k) := by
  induction k generalizing i j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [rmmTrace_zero, pow_zero, rmmOutSet_one, tempCount_one, fTemp_zero,
        suffixFromLast_eq_reverse_prefixBeforeFirst, prefixBeforeFirst_cons,
        Finset.filter_insert, Finset.filter_singleton]
    · simp [rmmTrace_zero, preABCount_zero, prefixBeforeFirst_cons]
    · simp [rmmTrace_zero, sufABCount_zero, suffixFromLast_eq_reverse_prefixBeforeFirst,
        prefixBeforeFirst_cons, Finset.filter_insert, Finset.filter_singleton]
    · simp [rmmTrace_zero, pow_zero, rmmBlockA_one, suffixFromLast_eq_reverse_prefixBeforeFirst,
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
    have hdisj_out_00_0h : Disjoint (rmmOutSetOff [] 0 0 h) (rmmOutSetOff [] 0 h h) :=
      Finset.disjoint_left.mpr fun y h1 h2 ↦ by
        rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, c1, hc1, rfl⟩
        rcases mem_rmmOutSetOff.mp h2 with ⟨_, _, c2, _, hEq⟩
        simp only [RmmAddr.T.injEq] at hEq; omega
    have hdisj_B_quads :
        (rmmBlockB 0 0 h ∪ rmmBlockB 0 h h ∪ rmmBlockB h 0 h ∪ rmmBlockB h h h).card =
          4 * h ^ 2 := by
      have heq : rmmBlockB 0 0 h ∪ rmmBlockB 0 h h ∪ rmmBlockB h 0 h ∪ rmmBlockB h h h =
          rmmBlockB 0 0 N := by rw [hN, rmmBlockB_quadrants]; simp
      rw [heq, rmmBlockB_card, hN]; ring
    have hA_cov_from_sub : ∀ (X : Finset RmmAddr) (ar' ac' : ℕ),
        (X = rmmBlockA ar' ac' h) →
        (∀ ar'' ac'', (ar'' = 0 ∨ ar'' = h) → (ac'' = 0 ∨ ac'' = h) →
          (ar'' ≠ ar' ∨ ac'' ≠ ac') →
          rmmBlockA ar'' ac'' h ⊆
            ((suffixFromLast (rmmTrace (k + 1)) (RmmAddr.A i j)).toFinset ∪
              (prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.A i j)).toFinset).filter
                (fun x ↦ isAddrA x = true)) →
        X ⊆ insert (RmmAddr.A i j)
            (((suffixFromLast (rmmTrace (k + 1)) (RmmAddr.A i j)).toFinset ∪
              (prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.A i j)).toFinset).filter
                (fun x ↦ isAddrA x = true)) →
        insert (RmmAddr.A i j)
          (((suffixFromLast (rmmTrace (k + 1)) (RmmAddr.A i j)).toFinset ∪
            (prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.A i j)).toFinset).filter
              (fun x ↦ isAddrA x = true)) = rmmBlockA 0 0 N := by
      intro X ar' ac' hX hrest hXin
      apply Finset.Subset.antisymm
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact mem_rmmBlockA.mpr ⟨i, hi, j, hj, by simp⟩
        · rw [Finset.mem_filter, Finset.mem_union] at hy
          have hsub : y ∈ (rmmTrace (k + 1)).toFinset := by
            rcases hy.1 with h1 | h1
            · exact suffixFromLast_subset _ _ h1
            · exact prefixBeforeFirst_subset _ _ h1
          rw [← filter_isAddrA_call (k + 1) [] 0 0 0 0]
          exact Finset.mem_filter.mpr ⟨hsub, hy.2⟩
      · rw [hN, rmmBlockA_quadrants]; simp only [Nat.zero_add]
        intro y hy
        have hgo : ∀ a b, (a = 0 ∨ a = h) → (b = 0 ∨ b = h) → y ∈ rmmBlockA a b h →
            y ∈ insert (RmmAddr.A i j)
              (((suffixFromLast (rmmTrace (k + 1)) (RmmAddr.A i j)).toFinset ∪
                (prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.A i j)).toFinset).filter
                  (fun x ↦ isAddrA x = true)) := by
          intro a b ha hb hyab
          by_cases hab : a = ar' ∧ b = ac'
          · rw [hab.1, hab.2, ← hX] at hyab; exact hXin hyab
          · exact Finset.mem_insert_of_mem (hrest a b ha hb (by tauto) hyab)
        simp only [Finset.mem_union] at hy
        rcases hy with ((h1 | h1) | h1) | h1
        · exact hgo 0 0 (Or.inl rfl) (Or.inl rfl) h1
        · exact hgo 0 h (Or.inl rfl) (Or.inr rfl) h1
        · exact hgo h 0 (Or.inr rfl) (Or.inl rfl) h1
        · exact hgo h h (Or.inr rfl) (Or.inr rfl) h1
    have hcall_A_cov : ∀ (c : Fin 8) (ar' ac' br' bc' i' j' : ℕ),
        i' < h → j' < h →
        insert (RmmAddr.A (ar' + i') (ac' + j'))
          (((suffixFromLast (rmmCall k [c] ar' ac' br' bc')
              (RmmAddr.A (ar' + i') (ac' + j'))).toFinset ∪
            (prefixBeforeFirst (rmmCall k [c] ar' ac' br' bc')
              (RmmAddr.A (ar' + i') (ac' + j'))).toFinset).filter
              (fun x ↦ isAddrA x = true)) = rmmBlockA ar' ac' h := by
      intro c ar' ac' br' bc' i' j' hi' hj'
      have hih := (ih hi' hj').2.2.2
      have h0 : insert (RmmAddr.A (ar' + i') (ac' + j'))
          (((suffixFromLast (rmmCall k [c] ar' ac' br' bc')
              (RmmAddr.A (ar' + i') (ac' + j'))).toFinset ∪
            (prefixBeforeFirst (rmmCall k [c] ar' ac' br' bc')
              (RmmAddr.A (ar' + i') (ac' + j'))).toFinset).filter
              (fun x ↦ isAddrA x = true)) =
          (insert (RmmAddr.A i' j')
            (((suffixFromLast (rmmTrace k) (RmmAddr.A i' j')).toFinset ∪
              (prefixBeforeFirst (rmmTrace k) (RmmAddr.A i' j')).toFinset).filter
                (fun x ↦ isAddrA x = true))).image (rmmShift [c] ar' ac' br' bc') := by
        rw [rmmCall_eq_map_rmmTrace, show RmmAddr.A (ar' + i') (ac' + j') =
            rmmShift [c] ar' ac' br' bc' (RmmAddr.A i' j') from rfl,
          suffixFromLast_map (rmmShift_injective ..), prefixBeforeFirst_map (rmmShift_injective ..),
          list_toFinset_map, list_toFinset_map, ← Finset.image_union, Finset.image_insert]
        congr 1
        ext y; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hpy⟩; exact ⟨x, ⟨hx, by rwa [isAddrA_shift] at hpy⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hpx⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [isAddrA_shift]⟩
      rw [h0, hih, rmmBlockA_image_shift]
    by_cases hih : i < h <;> by_cases hjh : j < h
    · -- Quadrant `(i < h, j < h)`: first in `C0`, last in `C2`!
      have hmemC0 : RmmAddr.A i j ∈ C0 :=
        (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hmemC2 : RmmAddr.A i j ∈ C2 :=
        (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hnotC3 : RmmAddr.A i j ∉ C3 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC4 : RmmAddr.A i j ∉ C4 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC5 : RmmAddr.A i j ∉ C5 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC6 : RmmAddr.A i j ∉ C6 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC7 : RmmAddr.A i j ∉ C7 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hpre : prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.A i j) =
          prefixBeforeFirst C0 (RmmAddr.A i j) := by
        rw [htr]
        repeat rw [prefixBeforeFirst_append_of_mem_left (by simp [hmemC0])]
      have hsuf : suffixFromLast (rmmTrace (k + 1)) (RmmAddr.A i j) =
          suffixFromLast C2 (RmmAddr.A i j) ++ C3 ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 ++ A67 := by
        rw [htr]
        rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC7,
          suffixFromLast_append_of_notMem_right hnotC6,
          suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC5,
          suffixFromLast_append_of_notMem_right hnotC4,
          suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC3,
          suffixFromLast_append_of_mem_right hmemC2]
      have hih_rec := ih hih hjh
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- Temporaries
        rw [hpre, hsuf]
        have hpreT := preA_call_T_card k [0] 0 0 0 0 (i := i) (j := j)
        have hsufT_base := sufA_call_T_card k [2] 0 0 0 h (i := i) (j := j)
        simp only [Nat.zero_add] at hpreT hsufT_base
        have hsuf_eq :
            ((suffixFromLast C2 (RmmAddr.A i j) ++ C3 ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 ++
              A67).toFinset.filter
              (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] N =
            (((suffixFromLast C2 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
              rmmOutSet [2] h) ∪
            rmmTempSet k [3] ∪ rmmTempSet k [4] ∪ rmmTempSet k [5] ∪ rmmTempSet k [6] ∪
            rmmTempSet k [7] ∪ rmmOutSet [] N := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C3, C4, C5, C6, C7, A23, A45, A67]
          have hsub3 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [3])
          have hsub4 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [4])
          have hsub5 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [5])
          have hsub6 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [6])
          have hsub7 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [7])
          have ho1 : rmmOutSetOff [] 0 h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have ho2 : rmmOutSetOff [] h 0 h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have ho3 : rmmOutSetOff [] h h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have hao1 := Finset.union_eq_left.mpr ho1
          have hao2 := Finset.union_eq_left.mpr ho2
          have hao3 := Finset.union_eq_left.mpr ho3
          calc _ = (((suffixFromLast C2 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x =
            true)) ∪
                rmmOutSet [2] h) ∪
              (rmmTempSet k [3] ∪ rmmOutSet [3] h) ∪
              (rmmTempSet k [4] ∪ rmmOutSet [4] h) ∪
              (rmmTempSet k [5] ∪ rmmOutSet [5] h) ∪
              (rmmTempSet k [6] ∪ rmmOutSet [6] h) ∪
              (rmmTempSet k [7] ∪ rmmOutSet [7] h) ∪
              (((rmmOutSet [] N ∪ rmmOutSetOff [] 0 h h) ∪ rmmOutSetOff [] h 0 h) ∪
                rmmOutSetOff [] h h h) := by ac_rfl
            _ = _ := by rw [hsub3, hsub4, hsub5, hsub6, hsub7, hao1, hao2, hao3]
        rw [hsuf_eq]
        have hc2_sub : (((suffixFromLast C2 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [2] h) ⊆ rmmTempSet k [2] :=
          (child_T_subset_tempSet k 2 0 0 0 h (RmmAddr.A i j)).2
        have hS2_card : (((suffixFromLast C2 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [2] h).card = _ := hsufT_base
        generalize (((suffixFromLast C2 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [2] h) = S2 at hc2_sub hS2_card ⊢
        have hsuf_c : (S2 ∪ rmmTempSet k [3] ∪ rmmTempSet k [4] ∪ rmmTempSet k [5] ∪
            rmmTempSet k [6] ∪ rmmTempSet k [7] ∪ rmmOutSet [] N).card =
            S2.card + tempCount h + tempCount h + tempCount h + tempCount h + tempCount h +
              N ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨⟨⟨hdisj_T_outN _ _ hc2_sub, hdisj_T_outN _ _ Finset.Subset.rfl⟩,
              hdisj_T_outN _ _ Finset.Subset.rfl⟩, hdisj_T_outN _ _ Finset.Subset.rfl⟩,
              hdisj_T_outN _ _ Finset.Subset.rfl⟩, hdisj_T_outN _ _ Finset.Subset.rfl⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨⟨hdisj_T_sub hc2_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨hdisj_T_sub hc2_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨hdisj_T_sub hc2_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_sub hc2_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (hdisj_T_sub hc2_sub Finset.Subset.rfl (by decide)),
            rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card,
            rmmOutSet_card]
        rw [hsuf_c, hS2_card]; dsimp only [C0]; rw [hpreT]
        rw [fTemp_succ k hi hj, Nat.mod_eq_of_lt hih, Nat.mod_eq_of_lt hjh]
        have hTh := tempCount_two_mul (Nat.one_le_pow k 2 (by omega))
        have hih1 := hih_rec.1
        dsimp only [h, N] at hN hih hjh hih1 ⊢
        rw [hN, hTh]
        simp only [show ¬ (2 ^ k ≤ j) by omega, show ¬ (2 ^ k ≤ i) by omega, ↓reduceIte]
        have hsq : (2 * 2 ^ k) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
        omega
      · -- `preABCount`
        rw [hpre]
        have h1 := preA_call_B_card k [0] 0 0 0 0 (i := i) (j := j)
        simp only [Nat.zero_add] at h1
        rw [h1, hih_rec.2.1]; rw [preABCount_succ]
        simp [hih, hjh, h]
      · -- `sufABCount`
        rw [hsuf]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
          filter_isAddrB_addLoop, Finset.union_empty, C3, C4, C5, C6, C7, A23, A45, A67]
        have hsub : (suffixFromLast C2 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x = true) ⊆
            rmmBlockB 0 h h := (child_B_subset_block k 2 0 0 0 h _).2
        have heq : ((suffixFromLast C2 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x =
          true)) ∪
            rmmBlockB h h h ∪ rmmBlockB 0 0 h ∪ rmmBlockB h 0 h ∪ rmmBlockB 0 h h ∪
            rmmBlockB h h h =
            rmmBlockB 0 0 h ∪ rmmBlockB 0 h h ∪ rmmBlockB h 0 h ∪ rmmBlockB h h h := by
          have habs := Finset.union_eq_left.mpr hsub
          calc _ = (rmmBlockB 0 h h ∪ ((suffixFromLast C2 (RmmAddr.A i j)).toFinset.filter
                (fun x ↦ isAddrB x = true))) ∪
              (rmmBlockB h h h ∪ rmmBlockB h h h) ∪ rmmBlockB 0 0 h ∪ rmmBlockB h 0 h := by ac_rfl
            _ = _ := by rw [habs, Finset.union_idempotent]; ac_rfl
        rw [heq, hdisj_B_quads, sufABCount_succ]; simp [hih, h]
      · -- `A` coverage
        apply hA_cov_from_sub (rmmBlockA 0 0 h) 0 0 rfl
        · intro a b ha hb hne y hy
          rw [hsuf]; simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
            filter_isAddrA_addLoop, Finset.union_empty, Finset.mem_union, C3, C4, C5, C6, C7,
            A23, A45, A67]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · simp at hne
          · simp [h, hy]
          · simp [h, hy]
          · simp [h, hy]
        · intro y hy
          have hC2_cov := hcall_A_cov 2 0 0 0 h i j hih hjh
          simp only [Nat.zero_add] at hC2_cov
          have hpre2 : (prefixBeforeFirst C0 (RmmAddr.A i j)).toFinset.filter
              (fun x ↦ isAddrA x = true) =
              (prefixBeforeFirst C2 (RmmAddr.A i j)).toFinset.filter
                (fun x ↦ isAddrA x = true) := by
            have := preA_filter_eq_of_same_A k 0 2 0 0 0 0 0 h i j
            simpa only [Nat.zero_add, C0, C2] using this
          rw [← hC2_cov, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact Finset.mem_insert_self _ _
          · rw [Finset.filter_union, ← hpre2, Finset.mem_union] at hy
            apply Finset.mem_insert_of_mem
            rw [hpre, hsuf]
            simp only [List.toFinset_append, Finset.filter_union, Finset.mem_union]
            rcases hy with hs2 | hp0
            · simp [C2, hs2]
            · simp [hp0]
    · -- Quadrant `(i < h, h ≤ j < 2*h)`: first in `C1`, last in `C3`!
      have hj' : j - h < h := by omega
      have hjeq : h + (j - h) = j := by omega
      have hnotC0 : RmmAddr.A i j ∉ C0 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hmemC1 : RmmAddr.A i j ∈ C1 :=
        (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hmemC3 : RmmAddr.A i j ∈ C3 :=
        (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hnotC4 : RmmAddr.A i j ∉ C4 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC5 : RmmAddr.A i j ∉ C5 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC6 : RmmAddr.A i j ∉ C6 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC7 : RmmAddr.A i j ∉ C7 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hpre : prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.A i j) =
          C0 ++ prefixBeforeFirst C1 (RmmAddr.A i j) := by
        rw [show rmmTrace (k + 1) = (C0 ++ C1) ++
              (A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 ++ A67) by
            rw [htr]; simp [List.append_assoc],
          prefixBeforeFirst_append_of_mem_left (by simp [hmemC1]),
          prefixBeforeFirst_append_of_notMem_left hnotC0]
      have hsuf : suffixFromLast (rmmTrace (k + 1)) (RmmAddr.A i j) =
          suffixFromLast C3 (RmmAddr.A i j) ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 ++ A67 := by
        rw [htr]
        rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC7,
          suffixFromLast_append_of_notMem_right hnotC6,
          suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC5,
          suffixFromLast_append_of_notMem_right hnotC4,
          suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ i j),
          suffixFromLast_append_of_mem_right hmemC3]
      have hih_rec := ih hih hj'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpre, hsuf]
        have hpreT := preA_call_T_card k [1] 0 h h 0 (i := i) (j := j - h)
        have hsufT_base := sufA_call_T_card k [3] 0 h h h (i := i) (j := j - h)
        simp only [Nat.zero_add, hjeq] at hpreT hsufT_base
        have hpre_card :
            ((C0 ++ prefixBeforeFirst C1 (RmmAddr.A i j)).toFinset.filter
              (fun x ↦ isAddrT x = true)).card =
            tempCount h + ((prefixBeforeFirst (rmmTrace k) (RmmAddr.A i (j - h))).toFinset.filter
              (fun x ↦ isAddrT x = true)).card := by
          rw [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            Finset.card_union_of_disjoint (hdisj_T_sub Finset.Subset.rfl
              (child_T_subset_tempSet k 1 0 h h 0 _).1 (by decide)), rmmTempSet_card, hpreT]
        have hsuf_eq :
            ((suffixFromLast C3 (RmmAddr.A i j) ++ A23 ++ C4 ++ C5 ++ A45 ++ C6 ++ C7 ++
              A67).toFinset.filter
              (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] N =
            (((suffixFromLast C3 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
              rmmOutSet [3] h) ∪
            rmmOutSet [2] h ∪ rmmTempSet k [4] ∪ rmmTempSet k [5] ∪ rmmTempSet k [6] ∪
            rmmTempSet k [7] ∪ rmmOutSet [] N := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C4, C5, C6, C7, A23, A45, A67]
          have hsub4 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [4])
          have hsub5 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [5])
          have hsub6 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [6])
          have hsub7 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [7])
          have ho1 : rmmOutSetOff [] 0 h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have ho2 : rmmOutSetOff [] h 0 h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have ho3 : rmmOutSetOff [] h h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have hao1 := Finset.union_eq_left.mpr ho1
          have hao2 := Finset.union_eq_left.mpr ho2
          have hao3 := Finset.union_eq_left.mpr ho3
          calc _ = (((suffixFromLast C3 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x =
            true)) ∪
                rmmOutSet [3] h) ∪ rmmOutSet [2] h ∪
              (rmmTempSet k [4] ∪ rmmOutSet [4] h) ∪
              (rmmTempSet k [5] ∪ rmmOutSet [5] h) ∪
              (rmmTempSet k [6] ∪ rmmOutSet [6] h) ∪
              (rmmTempSet k [7] ∪ rmmOutSet [7] h) ∪
              (((rmmOutSet [] N ∪ rmmOutSetOff [] 0 h h) ∪ rmmOutSetOff [] h 0 h) ∪
                rmmOutSetOff [] h h h) := by ac_rfl
            _ = _ := by rw [hsub4, hsub5, hsub6, hsub7, hao1, hao2, hao3]
        rw [hpre_card, hsuf_eq]
        have hc3_sub : (((suffixFromLast C3 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [3] h) ⊆ rmmTempSet k [3] :=
          (child_T_subset_tempSet k 3 0 h h h (RmmAddr.A i j)).2
        have hS3_card : (((suffixFromLast C3 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [3] h).card = _ := hsufT_base
        have ho2_sub := rmmOutSet_subset_rmmTempSet k [2]
        generalize (((suffixFromLast C3 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [3] h) = S3 at hc3_sub hS3_card ⊢
        have hsuf_c : (S3 ∪ rmmOutSet [2] h ∪ rmmTempSet k [4] ∪ rmmTempSet k [5] ∪
            rmmTempSet k [6] ∪ rmmTempSet k [7] ∪ rmmOutSet [] N).card =
            S3.card + h ^ 2 + tempCount h + tempCount h + tempCount h + tempCount h + N ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨⟨⟨hdisj_T_outN _ _ hc3_sub, hdisj_T_outN _ _ ho2_sub⟩,
              hdisj_T_outN _ _ Finset.Subset.rfl⟩, hdisj_T_outN _ _ Finset.Subset.rfl⟩,
              hdisj_T_outN _ _ Finset.Subset.rfl⟩, hdisj_T_outN _ _ Finset.Subset.rfl⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨⟨hdisj_T_sub hc3_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub ho2_sub Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨hdisj_T_sub hc3_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub ho2_sub Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨hdisj_T_sub hc3_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub ho2_sub Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_sub hc3_sub Finset.Subset.rfl (by decide),
              hdisj_T_sub ho2_sub Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (hdisj_T_sub hc3_sub ho2_sub (by decide)),
            rmmOutSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card,
            rmmOutSet_card]
        rw [hsuf_c, hS3_card]
        rw [fTemp_succ k hi hj, Nat.mod_eq_of_lt hih, show j % h = j - h by
          have : j = (j - h) + h := by omega
          conv_lhs => rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hj']
        have hTh := tempCount_two_mul (Nat.one_le_pow k 2 (by omega))
        have hih1 := hih_rec.1
        dsimp only [h, N] at hN hih hjh hih1 ⊢
        rw [hN, hTh]
        simp only [show 2 ^ k ≤ j by omega, show ¬ (2 ^ k ≤ i) by omega, ↓reduceIte]
        have hsq : (2 * 2 ^ k) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
        omega
      · rw [hpre, List.toFinset_append, Finset.filter_union, filter_isAddrB_call]
        have hdisj : Disjoint (rmmBlockB 0 0 h)
            ((prefixBeforeFirst C1 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x = true)) :=
          Disjoint.mono_right (child_B_subset_block k 1 0 h h 0 _).1
            (rmmBlockB_disjoint_of_range (Or.inl (Or.inl (by omega))))
        rw [Finset.card_union_of_disjoint hdisj, rmmBlockB_card]
        have h1 := preA_call_B_card k [1] 0 h h 0 (i := i) (j := j - h)
        simp only [Nat.zero_add, hjeq] at h1
        rw [h1, hih_rec.2.1, preABCount_succ]
        simp [hih, hjh, h]
      · rw [hsuf]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
          filter_isAddrB_addLoop, Finset.union_empty, C4, C5, C6, C7, A23, A45, A67]
        have hsub : (suffixFromLast C3 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x = true) ⊆
            rmmBlockB h h h := (child_B_subset_block k 3 0 h h h _).2
        have heq : ((suffixFromLast C3 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x =
          true)) ∪
            rmmBlockB 0 0 h ∪ rmmBlockB h 0 h ∪ rmmBlockB 0 h h ∪ rmmBlockB h h h =
            rmmBlockB 0 0 h ∪ rmmBlockB 0 h h ∪ rmmBlockB h 0 h ∪ rmmBlockB h h h := by
          have habs := Finset.union_eq_left.mpr hsub
          calc _ = (rmmBlockB h h h ∪ ((suffixFromLast C3 (RmmAddr.A i j)).toFinset.filter
                (fun x ↦ isAddrB x = true))) ∪
              rmmBlockB 0 0 h ∪ rmmBlockB h 0 h ∪ rmmBlockB 0 h h := by ac_rfl
            _ = _ := by rw [habs]; ac_rfl
        rw [heq, hdisj_B_quads, sufABCount_succ]; simp [hih, h]
      · apply hA_cov_from_sub (rmmBlockA 0 h h) 0 h rfl
        · intro a b ha hb hne y hy
          rw [hpre, hsuf]; simp only [List.toFinset_append, Finset.filter_union,
            filter_isAddrA_call, filter_isAddrA_addLoop, Finset.union_empty, Finset.mem_union,
            C0, C4, C5, C6, C7, A23, A45, A67]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · simp [h, hy]
          · simp at hne
          · simp [h, hy]
          · simp [h, hy]
        · intro y hy
          have hC3_cov := hcall_A_cov 3 0 h h h i (j - h) hih hj'
          simp only [Nat.zero_add, hjeq] at hC3_cov
          have hpre3 : (prefixBeforeFirst C1 (RmmAddr.A i j)).toFinset.filter
              (fun x ↦ isAddrA x = true) =
              (prefixBeforeFirst C3 (RmmAddr.A i j)).toFinset.filter
                (fun x ↦ isAddrA x = true) := by
            have := preA_filter_eq_of_same_A k 1 3 0 h h 0 h h i (j - h)
            simpa only [Nat.zero_add, hjeq, C1, C3] using this
          rw [← hC3_cov, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact Finset.mem_insert_self _ _
          · rw [Finset.filter_union, ← hpre3, Finset.mem_union] at hy
            apply Finset.mem_insert_of_mem
            rw [hpre, hsuf]; simp only [List.toFinset_append, Finset.filter_union, Finset.mem_union]
            rcases hy with hs3 | hp1
            · simp [C3, hs3]
            · simp [hp1]
    · -- Quadrant `(h ≤ i < 2*h, j < h)`: first in `C4`, last in `C6`!
      have hi' : i - h < h := by omega
      have hieq : h + (i - h) = i := by omega
      have hnotC0 : RmmAddr.A i j ∉ C0 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC1 : RmmAddr.A i j ∉ C1 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC2 : RmmAddr.A i j ∉ C2 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC3 : RmmAddr.A i j ∉ C3 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hmemC4 : RmmAddr.A i j ∈ C4 :=
        (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hmemC6 : RmmAddr.A i j ∈ C6 :=
        (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hnotC7 : RmmAddr.A i j ∉ C7 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hpre : prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.A i j) =
          C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ prefixBeforeFirst C4 (RmmAddr.A i j) := by
        rw [show rmmTrace (k + 1) = ((C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23) ++ C4) ++
              (C5 ++ A45 ++ C6 ++ C7 ++ A67) by
            rw [htr]; simp [List.append_assoc],
          prefixBeforeFirst_append_of_mem_left (by simp [hmemC4]),
          prefixBeforeFirst_append_of_notMem_left (by
            simp only [List.mem_append, not_or]
            exact ⟨⟨⟨⟨⟨hnotC0, hnotC1⟩, not_mem_rmmAddLoop_A _ _ _ _ _ _ i j⟩, hnotC2⟩, hnotC3⟩,
              not_mem_rmmAddLoop_A _ _ _ _ _ _ i j⟩)]
      have hsuf : suffixFromLast (rmmTrace (k + 1)) (RmmAddr.A i j) =
          suffixFromLast C6 (RmmAddr.A i j) ++ C7 ++ A67 := by
        rw [htr]
        rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ i j),
          suffixFromLast_append_of_notMem_right hnotC7,
          suffixFromLast_append_of_mem_right hmemC6]
      have hih_rec := ih hi' hjh
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpre, hsuf]
        have hpreT := preA_call_T_card k [4] h 0 0 0 (i := i - h) (j := j)
        have hsufT_base := sufA_call_T_card k [6] h 0 0 h (i := i - h) (j := j)
        simp only [Nat.zero_add, hieq] at hpreT hsufT_base
        have hpre_eq :
            (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++
              prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x = true) =
            rmmTempSet k [0] ∪ rmmTempSet k [1] ∪ rmmTempSet k [2] ∪ rmmTempSet k [3] ∪
            ((prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
            rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C0, C1, C2, C3, A01, A23]
          have hsub0 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [0])
          have hsub1 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [1])
          have hsub2 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [2])
          have hsub3 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [3])
          calc _ = (rmmTempSet k [0] ∪ rmmOutSet [0] h) ∪ (rmmTempSet k [1] ∪ rmmOutSet [1] h) ∪
                (rmmTempSet k [2] ∪ rmmOutSet [2] h) ∪ (rmmTempSet k [3] ∪ rmmOutSet [3] h) ∪
                ((prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x =
                  true)) ∪
                rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h := by ac_rfl
            _ = _ := by rw [hsub0, hsub1, hsub2, hsub3]
        have hsuf_eq :
            ((suffixFromLast C6 (RmmAddr.A i j) ++ C7 ++ A67).toFinset.filter
              (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] N =
            (((suffixFromLast C6 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
              rmmOutSet [6] h) ∪ rmmTempSet k [7] ∪ rmmOutSet [] N := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C7, A67]
          have hsub7 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [7])
          have ho3 : rmmOutSetOff [] h h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have hao3 := Finset.union_eq_left.mpr ho3
          calc _ = (((suffixFromLast C6 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x =
            true)) ∪
                rmmOutSet [6] h) ∪ (rmmTempSet k [7] ∪ rmmOutSet [7] h) ∪
                (rmmOutSet [] N ∪ rmmOutSetOff [] h h h) := by ac_rfl
            _ = _ := by rw [hsub7, hao3]
        rw [hpre_eq, hsuf_eq]
        have hc4_sub : ((prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ⊆ rmmTempSet k [4] :=
          (child_T_subset_tempSet k 4 h 0 0 0 (RmmAddr.A i j)).1
        have hc6_sub : (((suffixFromLast C6 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [6] h) ⊆ rmmTempSet k [6] :=
          (child_T_subset_tempSet k 6 h 0 0 h (RmmAddr.A i j)).2
        have hP4_card : ((prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)).card = _ := hpreT
        have hS6_card : (((suffixFromLast C6 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [6] h).card = _ := hsufT_base
        generalize ((prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) = P4 at hc4_sub hP4_card ⊢
        generalize (((suffixFromLast C6 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [6] h) = S6 at hc6_sub hS6_card ⊢
        have hpre_c : (rmmTempSet k [0] ∪ rmmTempSet k [1] ∪ rmmTempSet k [2] ∪ rmmTempSet k [3] ∪
            P4 ∪ rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h).card =
            tempCount h + tempCount h + tempCount h + tempCount h + P4.card + h ^ 2 + h ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨⟨⟨hdisj_T_out _ _ _ _ Finset.Subset.rfl,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩, hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ hc4_sub⟩, hdisj_out_00_0h⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨⟨hdisj_T_out _ _ _ _ Finset.Subset.rfl, hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩, hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ hc4_sub⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨hdisj_T_sub Finset.Subset.rfl hc4_sub (by decide),
              hdisj_T_sub Finset.Subset.rfl hc4_sub (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl hc4_sub (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl hc4_sub (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint
              (hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)),
            rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card,
            rmmOutSetOff_card, rmmOutSetOff_card]
        have hsuf_c : (S6 ∪ rmmTempSet k [7] ∪ rmmOutSet [] N).card =
            S6.card + tempCount h + N ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_outN _ _ hc6_sub, hdisj_T_outN _ _ Finset.Subset.rfl⟩),
            Finset.card_union_of_disjoint (hdisj_T_sub hc6_sub Finset.Subset.rfl (by decide)),
            rmmTempSet_card, rmmOutSet_card]
        rw [hpre_c, hsuf_c, hP4_card, hS6_card]
        rw [fTemp_succ k hi hj, Nat.mod_eq_of_lt hjh, show i % h = i - h by
          have : i = (i - h) + h := by omega
          conv_lhs => rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hi']
        have hTh := tempCount_two_mul (Nat.one_le_pow k 2 (by omega))
        have hih1 := hih_rec.1
        dsimp only [h, N] at hN hih hjh hih1 ⊢
        rw [hN, hTh]
        simp only [show ¬ (2 ^ k ≤ j) by omega, show 2 ^ k ≤ i by omega, ↓reduceIte]
        have hsq : (2 * 2 ^ k) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
        omega
      · rw [hpre]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
          filter_isAddrB_addLoop, Finset.union_empty, C0, C1, C2, C3, A01, A23]
        have hsub : (prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x =
          true) ⊆
            rmmBlockB 0 0 h := (child_B_subset_block k 4 h 0 0 0 _).1
        have heq : rmmBlockB 0 0 h ∪ rmmBlockB h 0 h ∪ rmmBlockB 0 h h ∪ rmmBlockB h h h ∪
            ((prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x = true)) =
            rmmBlockB 0 0 h ∪ rmmBlockB 0 h h ∪ rmmBlockB h 0 h ∪ rmmBlockB h h h := by
          have habs := Finset.union_eq_left.mpr hsub
          calc _ = (rmmBlockB 0 0 h ∪ ((prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter
                (fun x ↦ isAddrB x = true))) ∪
              rmmBlockB 0 h h ∪ rmmBlockB h 0 h ∪ rmmBlockB h h h := by ac_rfl
            _ = _ := by rw [habs]
        rw [heq, hdisj_B_quads, preABCount_succ]; simp [hih, h]
      · rw [hsuf]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
          filter_isAddrB_addLoop, Finset.union_empty, C7, A67]
        have hdisj : Disjoint
            ((suffixFromLast C6 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x = true))
            (rmmBlockB h h h) :=
          Disjoint.mono_left (child_B_subset_block k 6 h 0 0 h _).2
            (rmmBlockB_disjoint_of_range (Or.inl (Or.inl (by omega))))
        rw [Finset.card_union_of_disjoint hdisj, rmmBlockB_card]
        have h1 := sufA_call_B_card k [6] h 0 0 h (i := i - h) (j := j)
        simp only [Nat.zero_add, hieq] at h1
        rw [h1, hih_rec.2.2.1, sufABCount_succ]
        simp [hih, hjh, h, add_comm]
      · apply hA_cov_from_sub (rmmBlockA h 0 h) h 0 rfl
        · intro a b ha hb hne y hy
          rw [hpre, hsuf]; simp only [List.toFinset_append, Finset.filter_union,
            filter_isAddrA_call, filter_isAddrA_addLoop, Finset.union_empty, Finset.mem_union,
            C0, C1, C2, C3, C7, A01, A23, A67]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · simp [h, hy]
          · simp [h, hy]
          · simp at hne
          · simp [h, hy]
        · intro y hy
          have hC6_cov := hcall_A_cov 6 h 0 0 h (i - h) j hi' hjh
          simp only [Nat.zero_add, hieq] at hC6_cov
          have hpre6 : (prefixBeforeFirst C4 (RmmAddr.A i j)).toFinset.filter
              (fun x ↦ isAddrA x = true) =
              (prefixBeforeFirst C6 (RmmAddr.A i j)).toFinset.filter
                (fun x ↦ isAddrA x = true) := by
            have := preA_filter_eq_of_same_A k 4 6 h 0 0 0 0 h (i - h) j
            simpa only [Nat.zero_add, hieq, C4, C6] using this
          rw [← hC6_cov, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact Finset.mem_insert_self _ _
          · rw [Finset.filter_union, ← hpre6, Finset.mem_union] at hy
            apply Finset.mem_insert_of_mem
            rw [hpre, hsuf]; simp only [List.toFinset_append, Finset.filter_union, Finset.mem_union]
            rcases hy with hs6 | hp4
            · simp [C6, hs6]
            · simp [hp4]
    · -- Quadrant `(h ≤ i < 2*h, h ≤ j < 2*h)`: first in `C5`, last in `C7`!
      have hi' : i - h < h := by omega
      have hj' : j - h < h := by omega
      have hieq : h + (i - h) = i := by omega
      have hjeq : h + (j - h) = j := by omega
      have hnotC0 : RmmAddr.A i j ∉ C0 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC1 : RmmAddr.A i j ∉ C1 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC2 : RmmAddr.A i j ∉ C2 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC3 : RmmAddr.A i j ∉ C3 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hnotC4 : RmmAddr.A i j ∉ C4 := fun hm ↦ by have := (mem_rmmCall_A_iff ..).mp hm; omega
      have hmemC5 : RmmAddr.A i j ∈ C5 :=
        (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hmemC7 : RmmAddr.A i j ∈ C7 :=
        (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
      have hpre : prefixBeforeFirst (rmmTrace (k + 1)) (RmmAddr.A i j) =
          C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++ prefixBeforeFirst C5 (RmmAddr.A i j) := by
        rw [show rmmTrace (k + 1) = ((C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4) ++ C5) ++
              (A45 ++ C6 ++ C7 ++ A67) by
            rw [htr]; simp [List.append_assoc],
          prefixBeforeFirst_append_of_mem_left (by simp [hmemC5]),
          prefixBeforeFirst_append_of_notMem_left (by
            simp only [List.mem_append, not_or]
            exact ⟨⟨⟨⟨⟨⟨hnotC0, hnotC1⟩, not_mem_rmmAddLoop_A _ _ _ _ _ _ i j⟩, hnotC2⟩, hnotC3⟩,
              not_mem_rmmAddLoop_A _ _ _ _ _ _ i j⟩, hnotC4⟩)]
      have hsuf : suffixFromLast (rmmTrace (k + 1)) (RmmAddr.A i j) =
          suffixFromLast C7 (RmmAddr.A i j) ++ A67 := by
        rw [htr]
        rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ i j),
          suffixFromLast_append_of_mem_right hmemC7]
      have hih_rec := ih hi' hj'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpre, hsuf]
        have hpreT := preA_call_T_card k [5] h h h 0 (i := i - h) (j := j - h)
        have hsufT_base := sufA_call_T_card k [7] h h h h (i := i - h) (j := j - h)
        simp only [hieq, hjeq] at hpreT hsufT_base
        have hpre_eq :
            (C0 ++ C1 ++ A01 ++ C2 ++ C3 ++ A23 ++ C4 ++
              prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x = true) =
            rmmTempSet k [0] ∪ rmmTempSet k [1] ∪ rmmTempSet k [2] ∪ rmmTempSet k [3] ∪
            rmmTempSet k [4] ∪
            ((prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
            rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
            filter_isAddrT_addLoop, C0, C1, C2, C3, C4, A01, A23]
          have hsub0 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [0])
          have hsub1 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [1])
          have hsub2 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [2])
          have hsub3 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [3])
          calc _ = (rmmTempSet k [0] ∪ rmmOutSet [0] h) ∪ (rmmTempSet k [1] ∪ rmmOutSet [1] h) ∪
                (rmmTempSet k [2] ∪ rmmOutSet [2] h) ∪ (rmmTempSet k [3] ∪ rmmOutSet [3] h) ∪
                rmmTempSet k [4] ∪
                ((prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x =
                  true)) ∪
                rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h := by ac_rfl
            _ = _ := by rw [hsub0, hsub1, hsub2, hsub3]
        have hsuf_eq :
            ((suffixFromLast C7 (RmmAddr.A i j) ++ A67).toFinset.filter
              (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] N =
            (((suffixFromLast C7 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
              rmmOutSet [7] h) ∪ rmmOutSet [6] h ∪ rmmOutSet [] N := by
          simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_addLoop, A67]
          have ho3 : rmmOutSetOff [] h h h ⊆ rmmOutSet [] N := by
            rw [hN, rmmOutSet_quadrants]; intro y hy; simp [hy]
          have hao3 := Finset.union_eq_left.mpr ho3
          calc _ = (((suffixFromLast C7 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrT x =
            true)) ∪
                rmmOutSet [7] h) ∪ rmmOutSet [6] h ∪ (rmmOutSet [] N ∪ rmmOutSetOff [] h h h) := by
                ac_rfl
            _ = _ := by rw [hao3]
        rw [hpre_eq, hsuf_eq]
        have hc5_sub : ((prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ⊆ rmmTempSet k [5] :=
          (child_T_subset_tempSet k 5 h h h 0 (RmmAddr.A i j)).1
        have hc7_sub : (((suffixFromLast C7 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [7] h) ⊆ rmmTempSet k [7] :=
          (child_T_subset_tempSet k 7 h h h h (RmmAddr.A i j)).2
        have hP5_card : ((prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)).card = _ := hpreT
        have hS7_card : (((suffixFromLast C7 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [7] h).card = _ := hsufT_base
        have ho6_sub := rmmOutSet_subset_rmmTempSet k [6]
        generalize ((prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) = P5 at hc5_sub hP5_card ⊢
        generalize (((suffixFromLast C7 (RmmAddr.A i j)).toFinset.filter
            (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [7] h) = S7 at hc7_sub hS7_card ⊢
        have hpre_c : (rmmTempSet k [0] ∪ rmmTempSet k [1] ∪ rmmTempSet k [2] ∪ rmmTempSet k [3] ∪
            rmmTempSet k [4] ∪ P5 ∪ rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h).card =
            tempCount h + tempCount h + tempCount h + tempCount h + tempCount h + P5.card +
              h ^ 2 + h ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨⟨⟨⟨hdisj_T_out _ _ _ _ Finset.Subset.rfl,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩, hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩, hdisj_T_out _ _ _ _ hc5_sub⟩,
              hdisj_out_00_0h⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨⟨⟨hdisj_T_out _ _ _ _ Finset.Subset.rfl,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩, hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩,
              hdisj_T_out _ _ _ _ Finset.Subset.rfl⟩, hdisj_T_out _ _ _ _ hc5_sub⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨⟨hdisj_T_sub Finset.Subset.rfl hc5_sub (by decide),
              hdisj_T_sub Finset.Subset.rfl hc5_sub (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl hc5_sub (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl hc5_sub (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl hc5_sub (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨⟨hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨⟨hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩,
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide),
              hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)⟩),
            Finset.card_union_of_disjoint
              (hdisj_T_sub Finset.Subset.rfl Finset.Subset.rfl (by decide)),
            rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card,
            rmmOutSetOff_card, rmmOutSetOff_card]
        have hsuf_c : (S7 ∪ rmmOutSet [6] h ∪ rmmOutSet [] N).card = S7.card + h ^ 2 + N ^ 2 := by
          rw [Finset.card_union_of_disjoint (by
            simp only [Finset.disjoint_union_left]
            exact ⟨hdisj_T_outN _ _ hc7_sub, hdisj_T_outN _ _ ho6_sub⟩),
            Finset.card_union_of_disjoint (hdisj_T_sub hc7_sub ho6_sub (by decide)),
            rmmOutSet_card, rmmOutSet_card]
        rw [hpre_c, hsuf_c, hP5_card, hS7_card]
        rw [fTemp_succ k hi hj,
          show i % h = i - h by
            have : i = (i - h) + h := by omega
            conv_lhs => rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hi',
          show j % h = j - h by
            have : j = (j - h) + h := by omega
            conv_lhs => rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hj']
        have hTh := tempCount_two_mul (Nat.one_le_pow k 2 (by omega))
        have hih1 := hih_rec.1
        dsimp only [h, N] at hN hih hjh hih1 ⊢
        rw [hN, hTh]
        simp only [show 2 ^ k ≤ j by omega, show 2 ^ k ≤ i by omega, ↓reduceIte]
        have hsq : (2 * 2 ^ k) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
        omega
      · rw [hpre]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
          filter_isAddrB_addLoop, Finset.union_empty, C0, C1, C2, C3, C4, A01, A23]
        have hsub : (prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x =
          true) ⊆
            rmmBlockB h 0 h := (child_B_subset_block k 5 h h h 0 _).1
        have heq : rmmBlockB 0 0 h ∪ rmmBlockB h 0 h ∪ rmmBlockB 0 h h ∪ rmmBlockB h h h ∪
            rmmBlockB 0 0 h ∪
            ((prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter (fun x ↦ isAddrB x = true)) =
            rmmBlockB 0 0 h ∪ rmmBlockB 0 h h ∪ rmmBlockB h 0 h ∪ rmmBlockB h h h := by
          have habs := Finset.union_eq_left.mpr hsub
          calc _ = (rmmBlockB 0 0 h ∪ rmmBlockB 0 0 h) ∪ rmmBlockB 0 h h ∪
              (rmmBlockB h 0 h ∪ ((prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter
                (fun x ↦ isAddrB x = true))) ∪ rmmBlockB h h h := by ac_rfl
            _ = _ := by rw [Finset.union_idempotent, habs]
        rw [heq, hdisj_B_quads, preABCount_succ]; simp [hih, h]
      · rw [hsuf]
        simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_addLoop,
          Finset.union_empty, A67]
        have h1 := sufA_call_B_card k [7] h h h h (i := i - h) (j := j - h)
        simp only [hieq, hjeq] at h1
        rw [h1, hih_rec.2.2.1, sufABCount_succ]
        simp [hih, hjh, h]
      · apply hA_cov_from_sub (rmmBlockA h h h) h h rfl
        · intro a b ha hb hne y hy
          rw [hpre]; simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
            filter_isAddrA_addLoop, Finset.union_empty, Finset.mem_union, C0, C1, C2, C3, C4,
            A01, A23]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · simp [h, hy]
          · simp [h, hy]
          · simp [h, hy]
          · simp at hne
        · intro y hy
          have hC7_cov := hcall_A_cov 7 h h h h (i - h) (j - h) hi' hj'
          simp only [hieq, hjeq] at hC7_cov
          have hpre7 : (prefixBeforeFirst C5 (RmmAddr.A i j)).toFinset.filter
              (fun x ↦ isAddrA x = true) =
              (prefixBeforeFirst C7 (RmmAddr.A i j)).toFinset.filter
                (fun x ↦ isAddrA x = true) := by
            have := preA_filter_eq_of_same_A k 5 7 h h h 0 h h (i - h) (j - h)
            simpa only [hieq, hjeq, C5, C7] using this
          rw [← hC7_cov, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact Finset.mem_insert_self _ _
          · rw [Finset.filter_union, ← hpre7, Finset.mem_union] at hy
            apply Finset.mem_insert_of_mem
            rw [hpre, hsuf]; simp only [List.toFinset_append, Finset.filter_union, Finset.mem_union]
            rcases hy with hs7 | hp5
            · simp [C7, hs7]
            · simp [hp5]

end RmmInputA

end Papers.arxiv_2203_02536
