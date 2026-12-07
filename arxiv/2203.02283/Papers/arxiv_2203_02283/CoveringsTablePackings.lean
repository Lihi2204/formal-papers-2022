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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Papers.arxiv_2203_02283.Bounds
import Papers.arxiv_2203_02283.CoveringsBase
import Papers.arxiv_2203_02283.CoveringsGroups

/-!
# Exact Table Packing Numbers `T_{2,2}(m)`, `T_{3,3}(m)`, `T_{4,4}(m)` (`arXiv:2203.02283`)

This module proves the exact subset packing numbers needed for Roman's Theorem 2.2 equality
regime across Tables 2–4:
1. `packingNumber_2_2_mod_six_five_le`: `3 * T_{2,2}(6k + 5) ≤ C(6k + 5, 2) - 4`.
2. `packingNumber_2_2_2_eq .. packingNumber_2_2_24_eq`: all `T_{2,2}(m)` (`2 ≤ m ≤ 24`).
3. `packingNumber_3_3_{3,4,8,10,14,16}_eq`: remaining `T_{3,3}(m)` values via XOR-`SQS(2^k)`,
   cyclic `SQS(10)`, `Z_7`-halves `SQS(14)`, and `perfect_packing_double`.
4. `packingNumber_4_4_4_eq` and `packingNumber_4_4_5_eq`.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 1. General Packing Upper Bound for `m = 6k + 5` and Vertex Deletion -/

private lemma sum_coverCount_two_eq_mul_card {m : ℕ} {C : Multiset (Finset (Fin m))}
    (hC : IsPacking 2 2 m C) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, coverCount C S = 3 * C.card := by
  rw [isPacking_iff] at hC
  have h1 : ∀ S : Finset (Fin m),
      coverCount C S = (C.filter fun E ↦ S ⊆ E).card := fun _ ↦ coverCount_def C _
  simp_rw [h1]
  have hswap : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, (C.filter fun E ↦ S ⊆ E).card =
      (C.map fun E ↦
        (((Finset.univ : Finset (Fin m)).powersetCard 2).filter fun S ↦ S ⊆ E).card).sum := by
    clear hC h1
    induction C using Multiset.induction_on with
    | empty => simp
    | cons E M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
      have hstep : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
          ((E ::ₘ M).filter fun T ↦ S ⊆ T).card =
            (if S ⊆ E then 1 else 0) + (M.filter fun T ↦ S ⊆ T).card := fun S _ ↦ by
        rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.card_filter]
  rw [hswap]
  have hcon :
      C.map (fun E ↦ (((Finset.univ : Finset (Fin m)).powersetCard 2).filter fun S ↦ S ⊆ E).card) =
        C.map (fun _ ↦ 3) := by
    refine Multiset.map_congr rfl fun E hE ↦ ?_
    have hfe : ((Finset.univ : Finset (Fin m)).powersetCard 2).filter (fun S ↦ S ⊆ E) =
        E.powersetCard 2 := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    rw [hfe, Finset.card_powersetCard, hC.1 E hE]
    decide
  rw [hcon, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma sum_coverCount_two_mem_eq {m : ℕ} {C : Multiset (Finset (Fin m))}
    (hC : IsPacking 2 2 m C) (v : Fin m) :
    ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard 2).filter (fun S ↦ v ∈ S),
        coverCount C S = 2 * (C.filter fun E ↦ v ∈ E).card := by
  rw [isPacking_iff] at hC
  have h1 : ∀ S : Finset (Fin m),
      coverCount C S = (C.filter fun E ↦ S ⊆ E).card := fun _ ↦ coverCount_def C _
  simp_rw [h1]
  have hswap :
      ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard 2).filter (fun S ↦ v ∈ S),
          (C.filter fun E ↦ S ⊆ E).card =
        (C.map fun E ↦ ((((Finset.univ : Finset (Fin m)).powersetCard 2).filter fun S ↦
          v ∈ S).filter fun S ↦ S ⊆ E).card).sum := by
    clear hC h1
    induction C using Multiset.induction_on with
    | empty => simp
    | cons E M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
      have hstep :
          ∀ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard 2).filter (fun S ↦ v ∈ S),
            ((E ::ₘ M).filter fun T ↦ S ⊆ T).card =
              (if S ⊆ E then 1 else 0) + (M.filter fun T ↦ S ⊆ T).card := fun S _ ↦ by
        rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.card_filter]
  rw [hswap]
  have hf_card : (C.filter fun E ↦ v ∈ E).card * 2 =
      (C.map fun E ↦ if v ∈ E then 2 else 0).sum := by
    clear hC h1 hswap
    induction C using Multiset.induction_on with
    | empty => simp
    | cons E M ih =>
      rw [Multiset.filter_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]
      split_ifs <;> simp [Nat.add_mul, Nat.add_comm]
  rw [mul_comm, hf_card]
  congr 1
  refine Multiset.map_congr rfl fun E hE ↦ ?_
  by_cases hvE : v ∈ E
  · simp only [hvE, ↓reduceIte]
    have hbij :
        (E.erase v).card =
          ((((Finset.univ : Finset (Fin m)).powersetCard 2).filter fun S ↦ v ∈ S).filter
            fun S ↦ S ⊆ E).card := by
      refine Finset.card_bij (fun w _ ↦ {v, w}) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwv, hwE⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair hwv.symm⟩, Finset.mem_insert_self _ _⟩,
          Finset.insert_subset_iff.mpr ⟨hvE, Finset.singleton_subset_iff.mpr hwE⟩⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw₁v : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
        have hw₂v : w₂ ≠ v := (Finset.mem_erase.mp hw₂).1
        have hmem : w₁ ∈ ({v, w₂} : Finset (Fin m)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hw₁v
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hS1, hSE⟩
        rcases Finset.mem_filter.mp hS1 with ⟨hS2, hvS⟩
        rcases Finset.mem_powersetCard.mp hS2 with ⟨_, hSc⟩
        have hSc1 : (S.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvS, hSc]
        rcases Finset.card_eq_one.mp hSc1 with ⟨w, hw⟩
        have hwS_erase : w ∈ S.erase v := by rw [hw]; simp
        have hwv : w ≠ v := (Finset.mem_erase.mp hwS_erase).1
        have hwE : w ∈ E.erase v := Finset.mem_erase.mpr
          ⟨hwv, hSE (Finset.erase_subset _ _ hwS_erase)⟩
        refine ⟨w, hwE, ?_⟩
        calc ({v, w} : Finset (Fin m)) = insert v {w} := rfl
          _ = insert v (S.erase v) := by rw [← hw]
          _ = S := Finset.insert_erase hvS
    rw [← hbij, Finset.card_erase_of_mem hvE, hC.1 E hE]
  · simp only [hvE, ↓reduceIte]
    rw [Finset.card_eq_zero]
    ext S
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hS hSE
    exact hvE (hSE hS.2)

/-- For `m = 6k + 5`, any `(2,2)`-packing misses at least `4` pairs, giving
`T_{2,2}(6k + 5) ≤ (C(6k + 5, 2) - 4) / 3`. -/
theorem packingNumber_2_2_mod_six_five_le (k : ℕ) :
    packingNumber 2 2 (6 * k + 5) ≤ ((6 * k + 5).choose 2 - 4) / 3 := by
  rw [packingNumber_le_iff]
  intro C hC
  let m := 6 * k + 5
  let P2 := (Finset.univ : Finset (Fin m)).powersetCard 2
  have hP2c : P2.card = m.choose 2 := by simp [P2]
  have hsum := sum_coverCount_two_eq_mul_card hC
  let miss : Finset (Fin m) → ℕ := fun S ↦ 1 - coverCount C S
  have hle1 : ∀ S ∈ P2, coverCount C S ≤ 1 := fun S hS ↦ by
    rw [isPacking_iff] at hC
    exact hC.2 S (Finset.mem_powersetCard.mp hS).2
  have hsum_miss : ∑ S ∈ P2, miss S = m.choose 2 - 3 * C.card := by
    have hadd : ∑ S ∈ P2, (miss S + coverCount C S) = ∑ _S ∈ P2, 1 :=
      Finset.sum_congr rfl fun S hS ↦ by
        have := hle1 S hS; dsimp [miss]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hP2c, smul_eq_mul, mul_one, hsum] at hadd
    omega
  have h3C_le : 3 * C.card ≤ m.choose 2 := by
    have := mul_card_le_of_isPacking hC
    simpa [m] using this
  have hm_choose_mod : m.choose 2 % 3 = 1 := by
    have hval : m.choose 2 = (6 * k + 5) * (3 * k + 2) := by
      rw [Nat.choose_two_right]
      have hsub : m - 1 = 2 * (3 * k + 2) := by dsimp [m]; omega
      have hmul : m * (m - 1) = 2 * ((6 * k + 5) * (3 * k + 2)) := by
        rw [hsub]; dsimp [m]; ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    rw [hval]
    have : (6 * k + 5) * (3 * k + 2) = 3 * (6 * k ^ 2 + 9 * k + 3) + 1 := by ring
    omega
  have hge4 : 4 ≤ ∑ S ∈ P2, miss S := by
    by_contra hlt4
    have hmod : (∑ S ∈ P2, miss S) % 3 = 1 := by omega
    have hm1 : ∑ S ∈ P2, miss S = 1 := by omega
    have hne : ∃ S₀ ∈ P2, miss S₀ = 1 := by
      by_contra hnone
      push Not at hnone
      have hz : ∑ S ∈ P2, miss S = 0 := Finset.sum_eq_zero fun S hS ↦ by
        have := hnone S hS
        have : miss S ≤ 1 := Nat.sub_le _ _
        omega
      omega
    rcases hne with ⟨S₀, hS₀P2, hmiss₀⟩
    have hS₀c : S₀.card = 2 := (Finset.mem_powersetCard.mp hS₀P2).2
    rcases Finset.card_pos.mp (by omega : 0 < S₀.card) with ⟨x₀, hx₀S₀⟩
    have hmem_P2 : S₀ ∈ P2.filter fun S ↦ x₀ ∈ S := Finset.mem_filter.mpr ⟨hS₀P2, hx₀S₀⟩
    have hge1 : 1 ≤ ∑ S ∈ P2.filter fun S ↦ x₀ ∈ S, miss S := by
      calc 1 = miss S₀ := hmiss₀.symm
        _ ≤ ∑ S ∈ P2.filter fun S ↦ x₀ ∈ S, miss S :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem_P2
    have hle_tot : ∑ S ∈ P2.filter fun S ↦ x₀ ∈ S, miss S ≤ 1 := by
      calc ∑ S ∈ P2.filter fun S ↦ x₀ ∈ S, miss S
          ≤ ∑ S ∈ P2, miss S := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = 1 := hm1
    have hmiss_x₀ : ∑ S ∈ P2.filter fun S ↦ x₀ ∈ S, miss S = 1 := by omega
    have hPx₀_card : (P2.filter fun S ↦ x₀ ∈ S).card = m - 1 := by
      have hm1_card : (Finset.univ.erase x₀ : Finset (Fin m)).card = m - 1 := by simp
      rw [← hm1_card]
      symm
      refine Finset.card_bij (fun y _ ↦ {x₀, y}) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyx, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair hyx.symm⟩, Finset.mem_insert_self _ _⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have hy₁x : y₁ ≠ x₀ := (Finset.mem_erase.mp hy₁).1
        have hmem : y₁ ∈ ({x₀, y₂} : Finset (Fin m)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hy₁x
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSP2, hx₀S⟩
        have hSc : S.card = 2 := (Finset.mem_powersetCard.mp hSP2).2
        have hSc1 : (S.erase x₀).card = 1 := by rw [Finset.card_erase_of_mem hx₀S, hSc]
        rcases Finset.card_eq_one.mp hSc1 with ⟨y, hy⟩
        have hyS_erase : y ∈ S.erase x₀ := by rw [hy]; simp
        refine ⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyS_erase).1, Finset.mem_univ _⟩, ?_⟩
        calc ({x₀, y} : Finset (Fin m)) = insert x₀ {y} := rfl
          _ = insert x₀ (S.erase x₀) := by rw [← hy]
          _ = S := Finset.insert_erase hx₀S
    have hadd_x₀ : ∑ S ∈ P2.filter fun S ↦ x₀ ∈ S, (miss S + coverCount C S) =
        ∑ _S ∈ P2.filter fun S ↦ x₀ ∈ S, 1 := Finset.sum_congr rfl fun S hS ↦ by
      have := hle1 S (Finset.mem_filter.mp hS).1; dsimp [miss]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hPx₀_card, smul_eq_mul, mul_one,
      sum_coverCount_two_mem_eq hC x₀, hmiss_x₀] at hadd_x₀
    dsimp [m] at hadd_x₀
    omega
  have hle_sub : 3 * C.card ≤ m.choose 2 - 4 := by omega
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hle_sub)

private lemma packingNumber_erase_ge {a b m : ℕ} {C : Multiset (Finset (Fin (m + 1)))}
    (hC : IsPacking a b (m + 1) C) (v : Fin (m + 1)) :
    (C.filter fun E ↦ v ∉ E).card ≤ packingNumber a b m := by
  rw [isPacking_iff] at hC
  let f : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb v
  let g : Finset (Fin (m + 1)) → Finset (Fin m) := fun E ↦ Finset.univ.filter fun j ↦ f j ∈ E
  let C' : Multiset (Finset (Fin m)) := (C.filter fun E ↦ v ∉ E).map g
  have hmap : ∀ E, v ∉ E → (g E).map f = E := fun E hvE ↦ by
    ext x
    simp only [g, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hjE, rfl⟩; exact hjE
    · intro hxE
      have hne : x ≠ v := fun h ↦ hvE (h ▸ hxE)
      rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩
      exact ⟨j, hxE, rfl⟩
  have hC' : IsPacking a b m C' := by
    rw [isPacking_iff]
    refine ⟨fun E' hE' ↦ ?_, fun S hSc ↦ ?_⟩
    · rcases Multiset.mem_map.mp hE' with ⟨E, hEf, rfl⟩
      rcases Multiset.mem_filter.mp hEf with ⟨hEC, hvE⟩
      have hcard := Finset.card_map (f := f) (s := g E)
      rw [hmap E hvE] at hcard
      rw [← hcard, hC.1 E hEC]
    · have hS'c : (S.map f).card = a := by rw [Finset.card_map, hSc]
      have hsub : coverCount C' S ≤ coverCount C (S.map f) := by
        rw [coverCount_def, coverCount_def]
        dsimp [C']
        rw [Multiset.filter_map]
        have hle_c : ((C.filter fun E ↦ v ∉ E).filter (fun E ↦ S ⊆ g E)).card ≤
            (C.filter fun E ↦ S.map f ⊆ E).card := by
          refine Multiset.card_le_card ?_
          rw [Multiset.filter_filter]
          refine Multiset.le_iff_count.mpr fun E ↦ ?_
          simp only [Multiset.count_filter]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso; apply h2
            intro y hy
            rcases Finset.mem_map.mp hy with ⟨j, hjS, rfl⟩
            exact (Finset.mem_filter.mp (h1.1 hjS)).2
          · exact Nat.zero_le _
          · exact le_rfl
        change (((C.filter fun E ↦ v ∉ E).filter (fun E ↦ S ⊆ g E)).map g).card ≤
          (C.filter fun E ↦ S.map f ⊆ E).card
        rw [Multiset.card_map]
        exact hle_c
      exact hsub.trans (hC.2 (S.map f) hS'c)
  calc (C.filter fun E ↦ v ∉ E).card = C'.card := (Multiset.card_map _ _).symm
    _ ≤ packingNumber a b m := card_le_packingNumber_of_isPacking hC'

/-! ### 2. Fast Bitmask Checkers for `(2, 2)`-Packings -/

/-- Check that a natural-number bitmask has at most `1` set bit. -/
private def twoOrLessBits (w : ℕ) : Bool :=
  (w == 0) || ((w &&& (w - 1)) == 0)

/-- Pairwise check that any two bitmasks in `masks` share at most `1` set bit. -/
private def checkAllPairsOverlap : List ℕ → Bool
  | [] => true
  | u :: us => (us.all fun v ↦ twoOrLessBits (u &&& v)) && checkAllPairsOverlap us

/-- Executable `(2, 2)`-packing checker on an explicit list of `3`-bit masks. -/
private def checkPackingTwoList (m expected : ℕ) (masks : List ℕ) : Bool :=
  (masks.length == expected) &&
  masks.all (fun u ↦ popcountUpTo u m == 3) &&
  checkAllPairsOverlap masks

private lemma land_eq_zero_testBit {a b j : ℕ} (h : a &&& b = 0) :
    (a.testBit j && b.testBit j) = false := by
  have ht := congrArg (fun x ↦ Nat.testBit x j) h
  simpa [Nat.testBit_land] using ht

private lemma twoOrLessBits_sound :
    ∀ (i j w : ℕ), i < j → twoOrLessBits w = true → w.testBit i = true → w.testBit j = true →
      False := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j w hij htwo hwi hwj
    rcases Bool.or_eq_true _ _ |>.mp htwo with hz | hz
    · have hw0 : w = 0 := beq_iff_eq.mp hz
      subst hw0; simp at hwi
    · have hland : w &&& (w - 1) = 0 := beq_iff_eq.mp hz
      have ht0 : ∀ k, 0 < k → w.testBit 0 = true → w.testBit k = true → False := by
        intro k hk h0 hwk
        have hpos : 0 < w := by
          by_contra hle; have hw0 : w = 0 := by omega
          subst hw0; simp at h0
        have hodd : w % 2 = 1 := by
          have := Nat.testBit_zero w
          rw [h0] at this
          simpa using this.symm
        have hpred : (w - 1) = 2 * (w / 2) := by omega
        have hwdiv : w = 2 * (w / 2) + 1 := by omega
        have htb1 : (w - 1).testBit k = w.testBit k := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
          have hd1 : (w - 1) / 2 = w / 2 := by omega
          rw [← Nat.testBit_div_two (w - 1) k', ← Nat.testBit_div_two w k', hd1]
        have hfalse := land_eq_zero_testBit hland (j := k)
        rw [hwk, htb1, hwk] at hfalse
        simp at hfalse
      rcases eq_or_ne i 0 with rfl | hi0
      · exact ht0 j hij hwi hwj
      · by_cases h0 : w.testBit 0 = true
        · exact ht0 j (by omega) h0 hwj
        · have h0f : w.testBit 0 = false := Bool.eq_false_iff.mpr h0
          have hev : w % 2 = 0 := by
            have := Nat.testBit_zero w
            rw [h0f] at this
            simpa using this.symm
          have hpos : 0 < w := by
            by_contra hle; have hw0 : w = 0 := by omega
            subst hw0; simp at hwi
          have hdiv_pos : 1 ≤ w / 2 := by omega
          have hdiv_land : (w / 2) &&& (w / 2 - 1) = 0 := by
            apply Nat.eq_of_testBit_eq
            intro t
            rw [Nat.zero_testBit]
            have h1 := congrArg (fun x ↦ x.testBit (t + 1)) hland
            rw [Nat.testBit_land] at h1
            have ha : w.testBit (t + 1) = (w / 2).testBit t :=
              (Nat.testBit_div_two w t).symm
            have hb : (w - 1).testBit (t + 1) = (w / 2 - 1).testBit t := by
              rw [← Nat.testBit_div_two (w - 1) t, (by omega : (w - 1) / 2 = w / 2 - 1)]
            rw [Nat.testBit_land, ← ha, ← hb]
            simpa using h1
          have htwo' : twoOrLessBits (w / 2) = true := by
            simp [twoOrLessBits, hdiv_land]
          rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨i', rfl⟩
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
          have ha : (w / 2).testBit i' = true := by
            rw [Nat.testBit_div_two]; exact hwi
          have hb : (w / 2).testBit j' = true := by
            rw [Nat.testBit_div_two]; exact hwj
          exact ih i' (by omega) j' (w / 2) (by omega) htwo' ha hb

private lemma countP_le_one_of_checkAllPairsOverlap {m : ℕ} (S : Finset (Fin m))
    (hSc : S.card = 2) :
    ∀ masks : List ℕ, checkAllPairsOverlap masks = true →
      (masks.countP fun u ↦ decide (S ⊆ maskToFinset m u)) ≤ 1 := by
  intro masks hchk
  induction masks with
  | nil => simp
  | cons u us ih =>
    simp only [checkAllPairsOverlap, Bool.and_eq_true, List.all_eq_true] at hchk
    rcases hchk with ⟨hall, hrest⟩
    rw [List.countP_cons]
    split_ifs with hSu
    · have hzero : us.countP (fun v ↦ decide (S ⊆ maskToFinset m v)) = 0 := by
        rw [List.countP_eq_zero]
        intro v hv hSv
        have hSv' : S ⊆ maskToFinset m v := of_decide_eq_true hSv
        have hSu' : S ⊆ maskToFinset m u := of_decide_eq_true hSu
        rcases Finset.card_eq_two.mp hSc with ⟨a, b, hab, rfl⟩
        have htwo := hall v hv
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
        · have hau : u.testBit a.1 = true :=
            mem_maskToFinset.mp (hSu' (Finset.mem_insert_self _ _))
          have hav : v.testBit a.1 = true :=
            mem_maskToFinset.mp (hSv' (Finset.mem_insert_self _ _))
          have hbu : u.testBit b.1 = true :=
            mem_maskToFinset.mp (hSu' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have hbv : v.testBit b.1 = true :=
            mem_maskToFinset.mp (hSv' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          exact twoOrLessBits_sound a.1 b.1 (u &&& v) hlt htwo
            (by simp [hau, hav]) (by simp [hbu, hbv])
        · have hbu : u.testBit b.1 = true :=
            mem_maskToFinset.mp (hSu' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have hbv : v.testBit b.1 = true :=
            mem_maskToFinset.mp (hSv' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have hau : u.testBit a.1 = true :=
            mem_maskToFinset.mp (hSu' (Finset.mem_insert_self _ _))
          have hav : v.testBit a.1 = true :=
            mem_maskToFinset.mp (hSv' (Finset.mem_insert_self _ _))
          exact twoOrLessBits_sound b.1 a.1 (u &&& v) hlt htwo
            (by simp [hbu, hbv]) (by simp [hau, hav])
      omega
    · simpa using ih hrest

private lemma isPacking_of_checkPackingTwoList {m expected : ℕ} (masks : List ℕ)
    (hchk : checkPackingTwoList m expected masks = true) :
    IsPacking 2 2 m (Multiset.ofList (masks.map (maskToFinset m))) ∧
    (Multiset.ofList (masks.map (maskToFinset m))).card = expected := by
  simp only [checkPackingTwoList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hlen, hpop⟩, hov⟩
  rw [isPacking_iff]
  refine ⟨⟨fun E hE ↦ ?_, fun S hSc ↦ ?_⟩, ?_⟩
  · change E ∈ masks.map (maskToFinset m) at hE
    rcases List.mem_map.mp hE with ⟨u, hu, rfl⟩
    have hpu := hpop u hu
    have : (maskToFinset m u).card = popcountUpTo u m := card_maskToFinset m u
    omega
  · rw [coverCount_def]
    change (Multiset.filter (fun E ↦ S ⊆ E) (Multiset.map (maskToFinset m)
      (Multiset.ofList masks))).card ≤ 2 - 1
    rw [Multiset.filter_map]
    simp only [Multiset.card_map]
    change (Multiset.filter (fun u ↦ S ⊆ maskToFinset m u) (Multiset.ofList masks)).card ≤ 2 - 1
    have hcnt : ((Multiset.ofList masks).filter fun u ↦ S ⊆ maskToFinset m u).card =
        masks.countP fun u ↦ decide (S ⊆ maskToFinset m u) := by
      have hgen : ∀ l : List ℕ, ((Multiset.ofList l).filter fun u ↦ S ⊆ maskToFinset m u).card =
          l.countP fun u ↦ decide (S ⊆ maskToFinset m u) := fun l ↦ by
        induction l with
        | nil => simp
        | cons x xs ih =>
          change ((x ::ₘ Multiset.ofList xs).filter fun u ↦ S ⊆ maskToFinset m u).card = _
          rw [Multiset.filter_cons, List.countP_cons]
          by_cases hx : S ⊆ maskToFinset m x <;>
            simp [hx, List.countP_eq_length_filter, Nat.add_comm]
      exact hgen masks
    rw [hcnt]
    exact countP_le_one_of_checkAllPairsOverlap S hSc masks hov
  · simp [hlen]

/-- Executable cyclic `(2, 2)`-packing checker using `orbitLists` and `checkOneBit`. -/
private def checkPackingTwo (m expected : ℕ) (baseMasks anchors : List ℕ)
    (orbs : List (List ℕ)) : Bool :=
  ((orbs.map List.length).sum == expected) &&
  baseMasks.all (fun u ↦ popcountUpTo u m == 3) &&
  anchors.all fun r ↦ checkOneBit r (orbs.map fun orb ↦ orb.filter fun u ↦ u.testBit r) 2 m

private lemma countP_filter_eq_tp {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter p).countP q = l.countP fun x ↦ p x && q x := by
  induction l with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [List.countP_cons, hp, ih]

private lemma isPacking_of_checkPackingTwo {m expected : ℕ}
    (G : List (Equiv.Perm (Fin m))) (baseMasks anchors : List ℕ)
    (hclosed : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G)
    (hcov : (List.finRange m).all (fun x ↦ G.any fun g ↦ anchors.contains (g x).1) = true)
    (hchk : checkPackingTwo m expected baseMasks anchors (orbitLists G baseMasks) = true) :
    IsPacking 2 2 m (orbitCovering G (baseMasks.map (maskToFinset m))) ∧
    (orbitCovering G (baseMasks.map (maskToFinset m))).card = expected := by
  set orbs := orbitLists G baseMasks
  simp only [checkPackingTwo, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hlen, hcard⟩, hanch⟩
  rw [List.all_eq_true] at hanch
  have hpack : IsPacking 2 2 m (orbitCovering G (baseMasks.map (maskToFinset m))) := by
    rw [isPacking_iff]
    refine ⟨card_mem_orbitCovering (by simpa [List.all_eq_true] using hcard), fun S hS ↦ ?_⟩
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x, hxS⟩
    have hanc_x : ∃ g ∈ G, (g x).1 ∈ anchors := by
      rw [List.all_eq_true] at hcov
      rcases List.any_eq_true.mp (hcov x (List.mem_finRange x)) with ⟨g, hg, hmem⟩
      exact ⟨g, hg, List.contains_iff_mem.mp hmem⟩
    rcases hanc_x with ⟨g, hgG, hgx⟩
    rw [← coverCount_orbitCovering_map G (baseMasks.map (maskToFinset m)) g (hclosed g hgG) S]
    set S' := S.map g.toEmbedding
    set r : Fin m := g x
    have hrS' : r ∈ S' := Finset.mem_map.mpr ⟨x, hxS, rfl⟩
    have herase : (S'.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrS']; simp [S', hS]
    rcases Finset.card_eq_one.mp herase with ⟨i, hi_eq⟩
    have hir : i ≠ r := (Finset.mem_erase.mp (by rw [hi_eq]; simp)).1
    have hS'eq : S' = {r, i} := by
      have : S' = insert r {i} := by rw [← hi_eq, Finset.insert_erase hrS']
      exact this
    have hsub : ∀ u : ℕ, decide (S' ⊆ maskToFinset m u) =
        (u.testBit r.1 && u.testBit i.1) := by
      intro u; rw [hS'eq]
      cases hr : u.testBit r.1 <;> cases hi : u.testBit i.1 <;>
        simp [Finset.insert_subset_iff, hr, hi]
    rw [orbitCovering_eq_sum_orbitLists, coverCount_sum_orbitLists]
    have hcnt : (orbs.map fun orb ↦ orb.countP fun u ↦ decide (S' ⊆ maskToFinset m u)).sum =
        countBitOrbs (orbs.map fun orb ↦ orb.filter fun u ↦ u.testBit r.1) i.1 := by
      simp only [countBitOrbs_def, List.map_map]
      congr 1
      refine List.map_congr_left fun orb _ ↦ ?_
      simp only [Function.comp_apply, countP_filter_eq_tp]
      exact List.countP_congr fun u _ ↦ by rw [hsub u]
    rw [hcnt]
    exact checkOneBit_sound m (hanch r.1 hgx) i.1 i.2 (Fin.val_ne_of_ne hir)
  have hcard' : (orbitCovering G (baseMasks.map (maskToFinset m))).card = expected := by
    rw [card_orbitCovering_eq]; exact hlen
  exact ⟨hpack, hcard'⟩

private lemma count_notBitZero_ofList_masks {m : ℕ} (hpos : 0 < m) (masks : List ℕ) :
    ((Multiset.ofList (masks.map (maskToFinset m))).filter
      fun E ↦ (⟨0, hpos⟩ : Fin m) ∉ E).card =
      masks.countP fun u ↦ !u.testBit 0 := by
  induction masks with
  | nil => simp
  | cons u us ih =>
    have hcons : Multiset.ofList ((u :: us).map (maskToFinset m)) =
        maskToFinset m u ::ₘ Multiset.ofList (us.map (maskToFinset m)) := rfl
    rw [hcons, Multiset.filter_cons, List.countP_cons]
    by_cases hu : u.testBit 0 = true
    · have hm : (⟨0, hpos⟩ : Fin m) ∈ maskToFinset m u := mem_maskToFinset.mpr hu
      simp only [hm, not_true_eq_false, Bool.false_eq_true, ↓reduceIte, hu,
        Bool.not_true, zero_add]
      exact ih
    · have huf : u.testBit 0 = false := Bool.eq_false_iff.mpr hu
      have hm : (⟨0, hpos⟩ : Fin m) ∉ maskToFinset m u := fun h ↦ hu (mem_maskToFinset.mp h)
      simp only [hm, not_false_eq_true, ↓reduceIte, Multiset.card_add, Multiset.card_singleton,
        huf, Bool.not_false, ih, Nat.add_comm]

private lemma count_notBitZero_sum_orbitLists {m : ℕ} (hpos : 0 < m) (orbs : List (List ℕ)) :
    (((orbs.map fun orb ↦ Multiset.ofList (orb.map (maskToFinset m))).sum).filter
      fun E ↦ (⟨0, hpos⟩ : Fin m) ∉ E).card =
      (orbs.map fun orb ↦ orb.countP fun u ↦ !u.testBit 0).sum := by
  induction orbs with
  | nil => simp
  | cons orb orbs ih =>
    simp only [List.map_cons, List.sum_cons, Multiset.filter_add, Multiset.card_add,
      count_notBitZero_ofList_masks hpos orb, ih]

private lemma packingNumber_two_ge_and_erase_ge_of_list {m expected delExpected : ℕ}
    (masks : List ℕ)
    (hchk : checkPackingTwoList (m + 1) expected masks = true)
    (hdel : (masks.countP fun u ↦ !u.testBit 0) = delExpected) :
    expected ≤ packingNumber 2 2 (m + 1) ∧ delExpected ≤ packingNumber 2 2 m := by
  rcases isPacking_of_checkPackingTwoList masks hchk with ⟨hC, hcard⟩
  refine ⟨?_, ?_⟩
  · rw [← hcard]; exact card_le_packingNumber_of_isPacking hC
  · have hfilt : ((Multiset.ofList (masks.map (maskToFinset (m + 1)))).filter
        fun E ↦ (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∉ E).card = delExpected := by
      rw [count_notBitZero_ofList_masks (Nat.succ_pos m), hdel]
    rw [← hfilt]
    exact packingNumber_erase_ge hC ⟨0, Nat.succ_pos m⟩

private lemma packingNumber_two_ge_and_erase_ge_of_orbit {m expected delExpected : ℕ}
    (G : List (Equiv.Perm (Fin (m + 1)))) (baseMasks anchors : List ℕ)
    (hclosed : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G)
    (hcov : (List.finRange (m + 1)).all (fun x ↦ G.any fun g ↦ anchors.contains (g x).1) = true)
    (hchk : checkPackingTwo (m + 1) expected baseMasks anchors (orbitLists G baseMasks) = true)
    (hdel : ((orbitLists G baseMasks).map
      (fun orb ↦ orb.countP fun u ↦ !u.testBit 0)).sum = delExpected) :
    expected ≤ packingNumber 2 2 (m + 1) ∧ delExpected ≤ packingNumber 2 2 m := by
  rcases isPacking_of_checkPackingTwo G baseMasks anchors hclosed hcov hchk with ⟨hC, hcard⟩
  refine ⟨?_, ?_⟩
  · rw [← hcard]; exact card_le_packingNumber_of_isPacking hC
  · have hfilt : ((orbitCovering G (baseMasks.map (maskToFinset (m + 1)))).filter
        fun E ↦ (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∉ E).card = delExpected := by
      rw [orbitCovering_eq_sum_orbitLists,
        count_notBitZero_sum_orbitLists (Nat.succ_pos m), hdel]
    rw [← hfilt]
    exact packingNumber_erase_ge hC ⟨0, Nat.succ_pos m⟩

/-! ### 3. `T_{2,2}(m)` Exact Values for `2 ≤ m ≤ 24` -/

private lemma packingNumber_2_2_le_upper {m u : ℕ}
    (hu : (m * ((m - 1) / 2)) / 3 ≤ u) : packingNumber 2 2 m ≤ u := by
  have h := packingNumber_upper_bound (a := 2) (b := 2) (m := m) (by omega)
  simp only [Nat.choose_one_right, one_mul, Nat.reduceSub, Nat.reduceAdd] at h
  omega

private lemma p5_bounds :
    2 ≤ packingNumber 2 2 5 ∧ 1 ≤ packingNumber 2 2 4 :=
  packingNumber_two_ge_and_erase_ge_of_list [21, 14] (by decide) (by decide)

private lemma sts7_bounds :
    7 ≤ packingNumber 2 2 7 ∧ 4 ≤ packingNumber 2 2 6 :=
  packingNumber_two_ge_and_erase_ge_of_orbit (rotPrefixGroup 7 7 le_rfl)
    [mkMask [0, 1, 3]] [0] (rotPrefixGroup_closed 7 7 le_rfl) (by decide) (by decide) (by decide)

private lemma sts9_bounds :
    12 ≤ packingNumber 2 2 9 ∧ 8 ≤ packingNumber 2 2 8 :=
  packingNumber_two_ge_and_erase_ge_of_list
    [7, 56, 448, 73, 146, 292, 273, 98, 140, 161, 266, 84] (by decide) (by decide)

private lemma p11_bounds :
    17 ≤ packingNumber 2 2 11 ∧ 13 ≤ packingNumber 2 2 10 :=
  packingNumber_two_ge_and_erase_ge_of_list
    [19, 69, 289, 1153, 134, 1034, 98, 770, 524, 276, 1060, 56, 392, 208, 1552, 672, 1344]
    (by decide) (by decide)

private lemma sts13_bounds :
    26 ≤ packingNumber 2 2 13 ∧ 20 ≤ packingNumber 2 2 12 :=
  packingNumber_two_ge_and_erase_ge_of_orbit (rotPrefixGroup 13 13 le_rfl)
    [mkMask [0, 1, 4], mkMask [0, 2, 7]] [0]
    (rotPrefixGroup_closed 13 13 le_rfl) (by decide) (by decide) (by decide)

private lemma sts15_bounds :
    35 ≤ packingNumber 2 2 15 ∧ 28 ≤ packingNumber 2 2 14 :=
  packingNumber_two_ge_and_erase_ge_of_orbit (rotPrefixGroup 15 15 le_rfl)
    [mkMask [0, 1, 4], mkMask [0, 2, 8], mkMask [0, 5, 10]] [0]
    (rotPrefixGroup_closed 15 15 le_rfl) (by decide) (by decide) (by decide)

private lemma p17_bounds :
    44 ≤ packingNumber 2 2 17 ∧ 37 ≤ packingNumber 2 2 16 :=
  packingNumber_two_ge_and_erase_ge_of_list
    [16387, 1029, 4113, 161, 321, 2561, 73729, 262, 522, 146, 2082, 65602, 33794, 12290, 76,
     52, 8324, 33284, 18436, 69636, 65560, 32808, 2184, 16648, 9224, 2128, 1296, 8720, 49168,
     4192, 8480, 66080, 17440, 32960, 1600, 24640, 896, 5248, 82048, 6400, 98560, 20992,
     68608, 43008]
    (by decide) (by decide)

private lemma sts19_bounds :
    57 ≤ packingNumber 2 2 19 ∧ 48 ≤ packingNumber 2 2 18 :=
  packingNumber_two_ge_and_erase_ge_of_orbit (rotPrefixGroup 19 19 le_rfl)
    [mkMask [0, 1, 4], mkMask [0, 2, 9], mkMask [0, 5, 11]] [0]
    (rotPrefixGroup_closed 19 19 le_rfl) (by decide) (by decide) (by decide)

private lemma sts21_bounds :
    70 ≤ packingNumber 2 2 21 ∧ 60 ≤ packingNumber 2 2 20 :=
  packingNumber_two_ge_and_erase_ge_of_orbit (rotPrefixGroup 21 21 le_rfl)
    [mkMask [0, 7, 14], mkMask [0, 1, 3], mkMask [0, 4, 12], mkMask [0, 5, 11]] [0]
    (rotPrefixGroup_closed 21 21 le_rfl) (by decide) (by decide) (by decide)

private lemma p23_bounds :
    83 ≤ packingNumber 2 2 23 ∧ 73 ≤ packingNumber 2 2 22 :=
  packingNumber_two_ge_and_erase_ge_of_list
    [515, 1029, 73, 2097169, 1048609, 4225, 33025, 526337, 270337, 4210689, 524294, 4194314,
     4114, 32802, 2114, 16514, 65794, 263170, 2105346, 1179650, 131084, 65556, 292, 2097220,
     32900, 4612, 18436, 4202500, 1310724, 262168, 1064, 65672, 2312, 524808, 20488, 40968,
     3145736, 524336, 32848, 1048720, 1296, 8720, 4196368, 147472, 8288, 262304, 131616,
     2099232, 4198432, 81952, 131264, 4416, 66112, 4195392, 1065024, 786496, 8576, 2688,
     525440, 6291584, 2097920, 278784, 4325632, 1573120, 17920, 295424, 5243392, 11264, 37888,
     1115136, 2229248, 71680, 1083392, 395264, 1060864, 659456, 2363392, 548864, 2146304,
     229376, 4751360, 4521984, 2686976]
    (by decide) (by decide)

private lemma sts25_bounds :
    100 ≤ packingNumber 2 2 25 ∧ 88 ≤ packingNumber 2 2 24 :=
  packingNumber_two_ge_and_erase_ge_of_orbit (rotPrefixGroup 25 25 le_rfl)
    [mkMask [0, 1, 3], mkMask [0, 4, 11], mkMask [0, 5, 13], mkMask [0, 6, 15]] [0]
    (rotPrefixGroup_closed 25 25 le_rfl) (by decide) (by decide) (by decide)

/-- Exact packing number `T_{2,2}(2) = 0`. -/
theorem packingNumber_2_2_2_eq : packingNumber 2 2 2 = 0 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) (Nat.zero_le _)

/-- Exact packing number `T_{2,2}(3) = 1`. -/
theorem packingNumber_2_2_3_eq : packingNumber 2 2 3 = 1 := by
  refine le_antisymm (packingNumber_2_2_le_upper (by decide)) ?_
  have h : IsPacking 2 2 3 {Finset.univ} := by
    rw [isPacking_iff]
    refine ⟨fun E hE ↦ by rw [Multiset.mem_singleton.mp hE]; decide, fun S _ ↦ ?_⟩
    rw [coverCount_def]
    exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) (by simp)
  simpa using card_le_packingNumber_of_isPacking h

/-- Exact packing number `T_{2,2}(4) = 1`. -/
theorem packingNumber_2_2_4_eq : packingNumber 2 2 4 = 1 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) p5_bounds.2

/-- Exact packing number `T_{2,2}(5) = 2`. -/
theorem packingNumber_2_2_5_eq : packingNumber 2 2 5 = 2 :=
  le_antisymm (le_trans (packingNumber_2_2_mod_six_five_le 0) (by decide)) p5_bounds.1

/-- Exact packing number `T_{2,2}(6) = 4`. -/
theorem packingNumber_2_2_6_eq : packingNumber 2 2 6 = 4 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts7_bounds.2

/-- Exact packing number `T_{2,2}(7) = 7`. -/
theorem packingNumber_2_2_7_eq : packingNumber 2 2 7 = 7 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts7_bounds.1

/-- Exact packing number `T_{2,2}(8) = 8`. -/
theorem packingNumber_2_2_8_eq : packingNumber 2 2 8 = 8 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts9_bounds.2

/-- Exact packing number `T_{2,2}(9) = 12`. -/
theorem packingNumber_2_2_9_eq : packingNumber 2 2 9 = 12 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts9_bounds.1

/-- Exact packing number `T_{2,2}(10) = 13`. -/
theorem packingNumber_2_2_10_eq : packingNumber 2 2 10 = 13 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) p11_bounds.2

/-- Exact packing number `T_{2,2}(11) = 17`. -/
theorem packingNumber_2_2_11_eq : packingNumber 2 2 11 = 17 :=
  le_antisymm (le_trans (packingNumber_2_2_mod_six_five_le 1) (by decide)) p11_bounds.1

/-- Exact packing number `T_{2,2}(12) = 20`. -/
theorem packingNumber_2_2_12_eq : packingNumber 2 2 12 = 20 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts13_bounds.2

/-- Exact packing number `T_{2,2}(13) = 26`. -/
theorem packingNumber_2_2_13_eq : packingNumber 2 2 13 = 26 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts13_bounds.1

/-- Exact packing number `T_{2,2}(14) = 28`. -/
theorem packingNumber_2_2_14_eq : packingNumber 2 2 14 = 28 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts15_bounds.2

/-- Exact packing number `T_{2,2}(15) = 35`. -/
theorem packingNumber_2_2_15_eq : packingNumber 2 2 15 = 35 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts15_bounds.1

/-- Exact packing number `T_{2,2}(16) = 37`. -/
theorem packingNumber_2_2_16_eq : packingNumber 2 2 16 = 37 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) p17_bounds.2

/-- Exact packing number `T_{2,2}(17) = 44`. -/
theorem packingNumber_2_2_17_eq : packingNumber 2 2 17 = 44 :=
  le_antisymm (le_trans (packingNumber_2_2_mod_six_five_le 2) (by decide)) p17_bounds.1

/-- Exact packing number `T_{2,2}(18) = 48`. -/
theorem packingNumber_2_2_18_eq : packingNumber 2 2 18 = 48 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts19_bounds.2

/-- Exact packing number `T_{2,2}(19) = 57`. -/
theorem packingNumber_2_2_19_eq : packingNumber 2 2 19 = 57 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts19_bounds.1

/-- Exact packing number `T_{2,2}(20) = 60`. -/
theorem packingNumber_2_2_20_eq : packingNumber 2 2 20 = 60 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts21_bounds.2

/-- Exact packing number `T_{2,2}(21) = 70`. -/
theorem packingNumber_2_2_21_eq : packingNumber 2 2 21 = 70 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts21_bounds.1

/-- Exact packing number `T_{2,2}(22) = 73`. -/
theorem packingNumber_2_2_22_eq : packingNumber 2 2 22 = 73 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) p23_bounds.2

/-- Exact packing number `T_{2,2}(23) = 83`. -/
theorem packingNumber_2_2_23_eq : packingNumber 2 2 23 = 83 :=
  le_antisymm (le_trans (packingNumber_2_2_mod_six_five_le 3) (by decide)) p23_bounds.1

/-- Exact packing number `T_{2,2}(24) = 88`. -/
theorem packingNumber_2_2_24_eq : packingNumber 2 2 24 = 88 :=
  le_antisymm (packingNumber_2_2_le_upper (by decide)) sts25_bounds.2

/-! ### 4. Algebraic `SQS(2^k)` (`k ≥ 2`) and Exact `T_{3,3}(m)`, `T_{4,4}(m)` -/

private local instance instStdAssocNatXor : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
private local instance instStdCommNatXor : Std.Commutative Nat.xor := ⟨Nat.xor_comm⟩

private lemma xor_fold_eq_zero_iff_eq {α : Type*} [DecidableEq α] (f : α → ℕ)
    {Q S : Finset α} {w : α} (hwS : w ∉ S) (hQ : Q = insert w S) :
    Q.fold Nat.xor 0 f = 0 ↔ f w = S.fold Nat.xor 0 f := by
  rw [hQ, Finset.fold_insert hwS]
  change (f w ^^^ S.fold Nat.xor 0 f) = 0 ↔ f w = S.fold Nat.xor 0 f
  constructor
  · intro h
    calc f w = f w ^^^ (S.fold Nat.xor 0 f ^^^ S.fold Nat.xor 0 f) := by
          rw [Nat.xor_self, Nat.xor_zero]
      _ = (f w ^^^ S.fold Nat.xor 0 f) ^^^ S.fold Nat.xor 0 f := by rw [Nat.xor_assoc]
      _ = S.fold Nat.xor 0 f := by rw [h, Nat.zero_xor]
  · intro h
    rw [h, Nat.xor_self]

private lemma xor_fold_lt_two_pow {k : ℕ} (S : Finset (Fin (2 ^ k))) :
    S.fold Nat.xor 0 (fun x : Fin (2 ^ k) ↦ x.1) < 2 ^ k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.fold_insert has]
    exact Nat.xor_lt_two_pow a.2 ih

/-- Algebraic Boolean quadruple system `SQS(2^k)` via bitwise XOR on `Fin (2^k)`:
for `k ≥ 2`, `4 * T_{3,2}(2^k) = C(2^k, 3)`. -/
theorem four_mul_packingNumber_3_2_two_pow (k : ℕ) :
    4 * packingNumber 3 2 (2 ^ k) = (2 ^ k).choose 3 := by
  let U : Finset (Fin (2 ^ k)) := Finset.univ
  let C : Multiset (Finset (Fin (2 ^ k))) :=
    ((U.powersetCard 4).filter fun Q ↦ Q.fold Nat.xor 0 (fun x ↦ x.1) = 0).val
  have hC : IsPacking 3 2 (2 ^ k) C := by
    rw [isPacking_iff]
    refine ⟨fun Q hQ ↦ ?_, fun S hSc ↦ ?_⟩
    · have hQm :
          Q ∈ (U.powersetCard 4).filter fun Q ↦ Q.fold Nat.xor 0 (fun x ↦ x.1) = 0 := hQ
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQm).1).2
    · let w : Fin (2 ^ k) := ⟨S.fold Nat.xor 0 (fun x ↦ x.1), xor_fold_lt_two_pow S⟩
      rw [coverCount_def]
      change (((U.powersetCard 4).filter
        fun Q ↦ Q.fold Nat.xor 0 (fun x ↦ x.1) = 0).filter fun Q ↦ S ⊆ Q).card ≤ 2 - 1
      by_cases hwS : w ∈ S
      · have hzero :
            (((U.powersetCard 4).filter fun Q ↦ Q.fold Nat.xor 0 (fun x ↦ x.1) = 0).filter
              fun Q ↦ S ⊆ Q).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro Q hQ
          rcases Finset.mem_filter.mp hQ with ⟨hQ1, hSQ⟩
          rcases Finset.mem_filter.mp hQ1 with ⟨hQ4, hfold⟩
          have hQc : Q.card = 4 := (Finset.mem_powersetCard.mp hQ4).2
          have hdiff : (Q \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hSQ, hQc, hSc]
          rcases Finset.card_eq_one.mp hdiff with ⟨d, hd⟩
          have hdQ : d ∈ Q := (Finset.sdiff_subset (s := Q) (t := S)) (by rw [hd]; simp)
          have hdS : d ∉ S := fun h ↦
            (Finset.mem_sdiff.mp (by rw [hd]; exact Finset.mem_singleton_self d)).2 h
          have hQeq : Q = insert d S := by
            ext x; constructor
            · intro hxQ; by_cases hxS : x ∈ S
              · exact Finset.mem_insert_of_mem hxS
              · have : x ∈ Q \ S := Finset.mem_sdiff.mpr ⟨hxQ, hxS⟩
                rw [hd, Finset.mem_singleton] at this; exact this ▸ Finset.mem_insert_self _ _
            · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxS
              · exact hdQ
              · exact hSQ hxS
          have hdw :=
            (xor_fold_eq_zero_iff_eq (fun x : Fin (2 ^ k) ↦ x.1) hdS hQeq).mp hfold
          have : d = w := Fin.ext hdw
          subst this; exact hdS hwS
        omega
      · have hle1 :
            (((U.powersetCard 4).filter fun Q ↦ Q.fold Nat.xor 0 (fun x ↦ x.1) = 0).filter
              fun Q ↦ S ⊆ Q).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro Q₁ hQ₁ Q₂ hQ₂
          have uniq : ∀ Q,
              Q ∈ ((U.powersetCard 4).filter fun Q ↦ Q.fold Nat.xor 0 (fun x ↦ x.1) = 0).filter
                (fun Q ↦ S ⊆ Q) → Q = insert w S := fun Q hQ ↦ by
            rcases Finset.mem_filter.mp hQ with ⟨hQ1, hSQ⟩
            rcases Finset.mem_filter.mp hQ1 with ⟨hQ4, hfold⟩
            have hQc : Q.card = 4 := (Finset.mem_powersetCard.mp hQ4).2
            have hdiff : (Q \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hSQ, hQc, hSc]
            rcases Finset.card_eq_one.mp hdiff with ⟨d, hd⟩
            have hdQ : d ∈ Q := (Finset.sdiff_subset (s := Q) (t := S)) (by rw [hd]; simp)
            have hdS : d ∉ S := fun h ↦
              (Finset.mem_sdiff.mp (by rw [hd]; exact Finset.mem_singleton_self d)).2 h
            have hQeq : Q = insert d S := by
              ext x; constructor
              · intro hxQ; by_cases hxS : x ∈ S
                · exact Finset.mem_insert_of_mem hxS
                · have : x ∈ Q \ S := Finset.mem_sdiff.mpr ⟨hxQ, hxS⟩
                  rw [hd, Finset.mem_singleton] at this; exact this ▸ Finset.mem_insert_self _ _
              · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxS
                · exact hdQ
                · exact hSQ hxS
            have hdw :=
              (xor_fold_eq_zero_iff_eq (fun x : Fin (2 ^ k) ↦ x.1) hdS hQeq).mp hfold
            have : d = w := Fin.ext hdw
            rw [hQeq, this]
          rw [uniq Q₁ hQ₁, uniq Q₂ hQ₂]
        exact hle1
  have hsum : 4 * C.card = (2 ^ k).choose 3 := by
    have hcov1 : ∀ S ∈ U.powersetCard 3, coverCount C S = 1 := fun S hS ↦ by
      have hSc : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
      let w : Fin (2 ^ k) := ⟨S.fold Nat.xor 0 (fun x ↦ x.1), xor_fold_lt_two_pow S⟩
      have hwS : w ∉ S := fun hw ↦ by
        let S' := S.erase w
        have hS'c : S'.card = 2 := by rw [Finset.card_erase_of_mem hw, hSc]
        rcases Finset.card_eq_two.mp hS'c with ⟨a, b, hab, hS'eq⟩
        have hSeq : S = insert w S' := (Finset.insert_erase hw).symm
        have hfold0 : w.1 = S.fold Nat.xor 0 (fun x ↦ x.1) := rfl
        rw [hSeq, Finset.fold_insert (Finset.notMem_erase w S)] at hfold0
        change w.1 = (w.1 ^^^ S'.fold Nat.xor 0 (fun x ↦ x.1)) at hfold0
        have hz : S'.fold Nat.xor 0 (fun x ↦ x.1) = 0 := by
          have h1 : w.1 ^^^ (w.1 ^^^ S'.fold Nat.xor 0 (fun x ↦ x.1)) = w.1 ^^^ w.1 :=
            congrArg (w.1 ^^^ ·) hfold0.symm
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
          exact h1
        rw [hS'eq, Finset.fold_insert (by simp [hab]), Finset.fold_singleton] at hz
        change (a.1 ^^^ (b.1 ^^^ 0)) = 0 at hz
        rw [Nat.xor_zero] at hz
        have : a.1 = b.1 := by
          have h1 : a.1 ^^^ (a.1 ^^^ b.1) = a.1 ^^^ 0 := congrArg (a.1 ^^^ ·) hz
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h1
          exact h1.symm
        exact hab (Fin.ext this)
      have hmem : insert w S ∈ C := by
        rw [Finset.mem_val, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hwS, hSc]⟩,
          (xor_fold_eq_zero_iff_eq (fun x : Fin (2 ^ k) ↦ x.1) hwS rfl).mpr rfl⟩
      have hge1 : 1 ≤ coverCount C S := by
        rw [coverCount_def]
        exact Nat.succ_le_of_lt (Multiset.card_pos_iff_exists_mem.mpr
          ⟨insert w S, Multiset.mem_filter.mpr ⟨hmem, Finset.subset_insert _ _⟩⟩)
      have hle1 : coverCount C S ≤ 1 := by
        rw [isPacking_iff] at hC
        exact hC.2 S hSc
      omega
    have hdbl : ∑ S ∈ U.powersetCard 3, coverCount C S =
        (C.map fun E ↦ (E.powersetCard 3).card).sum := by
      have h1 : ∀ S : Finset (Fin (2 ^ k)), coverCount C S = (C.filter fun E ↦ S ⊆ E).card :=
        fun _ ↦ coverCount_def C _
      simp_rw [h1]
      have hswap : ∑ S ∈ U.powersetCard 3, (C.filter fun E ↦ S ⊆ E).card =
          (C.map fun E ↦ ((U.powersetCard 3).filter fun S ↦ S ⊆ E).card).sum := by
        clear hC hcov1 h1
        induction C using Multiset.induction_on with
        | empty => simp
        | cons E M ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
          have hstep : ∀ S ∈ U.powersetCard 3,
              ((E ::ₘ M).filter fun T ↦ S ⊆ T).card =
                (if S ⊆ E then 1 else 0) + (M.filter fun T ↦ S ⊆ T).card := fun S _ ↦ by
            rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.card_filter]
      rw [hswap]
      congr 1
      refine Multiset.map_congr rfl fun E _ ↦ ?_
      congr 1; ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, h⟩, hSE⟩ ↦ ⟨hSE, h⟩, fun ⟨hSE, h⟩ ↦ ⟨⟨Finset.subset_univ _, h⟩, hSE⟩⟩
    have hcon : C.map (fun E ↦ (E.powersetCard 3).card) = C.map (fun _ ↦ 4) := by
      rw [isPacking_iff] at hC
      exact Multiset.map_congr rfl fun E hE ↦ by
        rw [Finset.card_powersetCard, hC.1 E hE]; decide
    have hlhs : ∑ S ∈ U.powersetCard 3, coverCount C S = (2 ^ k).choose 3 := by
      rw [Finset.sum_congr rfl hcov1, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hdbl, hcon, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm] at hlhs
    exact hlhs
  have hge := card_le_packingNumber_of_isPacking hC
  have hle : packingNumber 3 2 (2 ^ k) ≤ (2 ^ k).choose 3 / 4 := by
    rw [packingNumber_le_iff]
    intro D hD
    have hmul := mul_card_le_of_isPacking hD
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; omega)
  omega

/-- Duplication of `SQS(2^k)` gives `4 * T_{3,3}(2^k) = 2 * C(2^k, 3)`. -/
theorem four_mul_packingNumber_3_3_two_pow (k : ℕ) :
    4 * packingNumber 3 3 (2 ^ k) = 2 * (2 ^ k).choose 3 :=
  perfect_packing_double (four_mul_packingNumber_3_2_two_pow k)

/-- Half-cyclic shift permutation on `Fin 14` acting independently mod `7` on `{0..6}` and
`{7..13}`. -/
private def halvesRot7Perm (s : Fin 7) : Equiv.Perm (Fin 14) where
  toFun x :=
    if h : x.1 < 7 then ⟨(x.1 + s.1) % 7, by omega⟩
    else ⟨7 + (x.1 - 7 + s.1) % 7, by omega⟩
  invFun x :=
    if h : x.1 < 7 then ⟨(x.1 + (7 - s.1)) % 7, by omega⟩
    else ⟨7 + (x.1 - 7 + (7 - s.1)) % 7, by omega⟩
  left_inv x := by
    ext
    by_cases h : x.1 < 7
    · have hm : (x.1 + s.1) % 7 < 7 := Nat.mod_lt _ (by omega)
      simp only [h, ↓reduceDIte, hm, Nat.mod_add_mod]
      have : x.1 + s.1 + (7 - s.1) = x.1 + 7 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · have hm : 7 + (x.1 - 7 + s.1) % 7 < 14 := by omega
      have hnot : ¬ (7 + (x.1 - 7 + s.1) % 7 < 7) := by omega
      simp only [h, ↓reduceDIte, hnot]
      have hs : 7 + (x.1 - 7 + s.1) % 7 - 7 = (x.1 - 7 + s.1) % 7 := by omega
      rw [hs, Nat.mod_add_mod]
      have : x.1 - 7 + s.1 + (7 - s.1) = (x.1 - 7) + 7 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.1 - 7 < 7)]
      omega
  right_inv x := by
    ext
    by_cases h : x.1 < 7
    · have hm : (x.1 + (7 - s.1)) % 7 < 7 := Nat.mod_lt _ (by omega)
      simp only [h, ↓reduceDIte, hm, Nat.mod_add_mod]
      have : x.1 + (7 - s.1) + s.1 = x.1 + 7 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · have hnot : ¬ (7 + (x.1 - 7 + (7 - s.1)) % 7 < 7) := by omega
      simp only [h, ↓reduceDIte, hnot]
      have hs : 7 + (x.1 - 7 + (7 - s.1)) % 7 - 7 = (x.1 - 7 + (7 - s.1)) % 7 := by omega
      rw [hs, Nat.mod_add_mod]
      have : x.1 - 7 + (7 - s.1) + s.1 = (x.1 - 7) + 7 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.1 - 7 < 7)]
      omega

private def group7Halves : List (Equiv.Perm (Fin 14)) :=
  (List.finRange 7).map halvesRot7Perm

private lemma group7Halves_closed :
    ∀ g ∈ group7Halves, ∀ h ∈ group7Halves, g * h ∈ group7Halves := by
  intro g hg h hh
  rcases List.mem_map.mp hg with ⟨s, _, rfl⟩
  rcases List.mem_map.mp hh with ⟨t, _, rfl⟩
  refine List.mem_map.mpr ⟨⟨(s.1 + t.1) % 7, Nat.mod_lt _ (by omega)⟩,
    List.mem_finRange _, ?_⟩
  ext x
  simp only [Equiv.Perm.mul_apply, halvesRot7Perm, Equiv.coe_fn_mk]
  by_cases hxt : x.1 < 7
  · have hmt : (x.1 + t.1) % 7 < 7 := Nat.mod_lt _ (by omega)
    simp only [hxt, ↓reduceDIte, hmt]
    rw [Nat.mod_add_mod, Nat.add_mod x.1 ((s.1 + t.1) % 7) 7, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  · have hnot : ¬ (7 + (x.1 - 7 + t.1) % 7 < 7) := by omega
    simp only [hxt, ↓reduceDIte, hnot]
    have hs : 7 + (x.1 - 7 + t.1) % 7 - 7 = (x.1 - 7 + t.1) % 7 := by omega
    rw [hs, Nat.mod_add_mod]
    congr 1
    rw [Nat.add_mod (x.1 - 7) ((s.1 + t.1) % 7) 7, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega

/-- Exact packing number `T_{3,3}(3) = 0`. -/
theorem packingNumber_3_3_3_eq : packingNumber 3 3 3 = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  rw [packingNumber_le_iff]
  intro C hC
  rw [isPacking_iff] at hC
  by_contra hne
  rcases Multiset.card_pos_iff_exists_mem.mp (Nat.lt_of_not_le hne) with ⟨E, hEC⟩
  have h1 := hC.1 E hEC
  have h2 : E.card ≤ 3 := by simpa using Finset.card_le_univ E
  omega

/-- Exact packing number `T_{3,3}(4) = 2`. -/
theorem packingNumber_3_3_4_eq : packingNumber 3 3 4 = 2 := by
  have h := four_mul_packingNumber_3_3_two_pow 2
  norm_num at h
  omega

/-- Exact packing number `T_{3,3}(8) = 28`. -/
theorem packingNumber_3_3_8_eq : packingNumber 3 3 8 = 28 := by
  have h := four_mul_packingNumber_3_3_two_pow 3
  have hch : (2 ^ 3 : ℕ).choose 3 = 56 := by decide
  rw [hch] at h
  norm_num at h
  omega

/-- Exact packing number `T_{3,3}(10) = 60`. -/
theorem packingNumber_3_3_10_eq : packingNumber 3 3 10 = 60 := by
  have h2 : 30 ≤ packingNumber 3 2 10 :=
    packingNumber_three_ge_of_check (rotPrefixGroup 10 10 le_rfl)
      [mkMask [0, 1, 2, 6], mkMask [0, 2, 4, 7], mkMask [0, 1, 3, 4]] [0]
      (rotPrefixGroup_closed 10 10 le_rfl) (by decide) (by decide)
  have hu : packingNumber 3 2 10 ≤ 30 := by
    rw [packingNumber_le_iff]
    intro C hC
    have := mul_card_le_of_isPacking hC
    have hch : (10 : ℕ).choose 3 = 120 := by decide
    omega
  have hperf : (3 + 1) * packingNumber 3 2 10 = (10 : ℕ).choose 3 := by
    have heq : packingNumber 3 2 10 = 30 := le_antisymm hu h2
    rw [heq]; decide
  have hdbl := perfect_packing_double hperf
  have hch : (10 : ℕ).choose 3 = 120 := by decide
  rw [hch] at hdbl
  omega

/-- Exact packing number `T_{3,3}(14) = 182`. -/
theorem packingNumber_3_3_14_eq : packingNumber 3 3 14 = 182 := by
  have h2 : 91 ≤ packingNumber 3 2 14 :=
    packingNumber_three_ge_of_check group7Halves
      [mkMask [0, 1, 2, 5], mkMask [0, 1, 3, 12], mkMask [0, 2, 8, 10], mkMask [0, 2, 9, 13],
       mkMask [0, 2, 7, 12], mkMask [0, 1, 7, 13], mkMask [0, 3, 7, 9], mkMask [0, 3, 10, 13],
       mkMask [0, 3, 8, 11], mkMask [0, 9, 11, 12], mkMask [7, 8, 9, 11], mkMask [0, 1, 10, 11],
       mkMask [0, 1, 8, 9]]
      [0, 7] group7Halves_closed (by decide) (by decide)
  have hu : packingNumber 3 2 14 ≤ 91 := by
    rw [packingNumber_le_iff]
    intro C hC
    have := mul_card_le_of_isPacking hC
    have hch : (14 : ℕ).choose 3 = 364 := by decide
    omega
  have hperf : (3 + 1) * packingNumber 3 2 14 = (14 : ℕ).choose 3 := by
    have heq : packingNumber 3 2 14 = 91 := le_antisymm hu h2
    rw [heq]; decide
  have hdbl := perfect_packing_double hperf
  have hch : (14 : ℕ).choose 3 = 364 := by decide
  rw [hch] at hdbl
  omega

/-- Exact packing number `T_{3,3}(16) = 280`. -/
theorem packingNumber_3_3_16_eq : packingNumber 3 3 16 = 280 := by
  have h := four_mul_packingNumber_3_3_two_pow 4
  have hch : (2 ^ 4 : ℕ).choose 3 = 560 := by decide
  rw [hch] at h
  norm_num at h
  omega

/-- Exact packing number `T_{4,4}(4) = 0`. -/
theorem packingNumber_4_4_4_eq : packingNumber 4 4 4 = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  rw [packingNumber_le_iff]
  intro C hC
  rw [isPacking_iff] at hC
  by_contra hne
  rcases Multiset.card_pos_iff_exists_mem.mp (Nat.lt_of_not_le hne) with ⟨E, hEC⟩
  have h1 := hC.1 E hEC
  have h2 : E.card ≤ 4 := by simpa using Finset.card_le_univ E
  omega

/-- Exact packing number `T_{4,4}(5) = 3`. -/
theorem packingNumber_4_4_5_eq : packingNumber 4 4 5 = 3 := by
  refine le_antisymm ?_ ?_
  · have h := packingNumber_upper_bound (a := 4) (b := 4) (m := 5) (by omega)
    have hch : (5 - 1 : ℕ).choose (4 - 1) = 4 := by decide
    rw [hch] at h
    norm_num at h
    exact h
  · have hC : IsPacking 4 4 5 (Multiset.replicate 3 (Finset.univ : Finset (Fin 5))) := by
      rw [isPacking_iff]
      refine ⟨fun E hE ↦ by
        rw [Multiset.mem_replicate.mp hE |>.2]; simp,
        fun S _ ↦ by
          rw [coverCount_def]
          exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) (by simp)⟩
    simpa using card_le_packingNumber_of_isPacking hC

end Papers.arxiv_2203_02283
