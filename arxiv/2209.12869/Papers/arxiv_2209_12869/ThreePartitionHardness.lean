module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12869.ThreePartition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith

/-!
# Strong NP-Hardness of 3-PARTITION (Correctness and Main Theorem)

This module completes the strong `NP`-hardness proof of **Definition 11 (Problem `3-PARTITION`)**
(`def:3-part`, `main.tex:931-939`) by establishing soundness and completeness of the carry-free
mixed-radix reduction `threeDMToThreePartition` and concluding `NPHard encThreePartitionUnary
ThreePartition`.
-/

public section

namespace Papers.arxiv_2209_12869

open Cslib.Complexity

/-! ### Item multiplicity helpers for `threeDMToThreePartition` -/

private def allItemsM (q : ℕ) (T : List (ℕ × ℕ × ℕ)) : Multiset ℕ :=
  ((pinItems q T.length ++ socketItems q T ++ tokenItems q T : List ℕ) : Multiset ℕ)

private def sockVal (q : ℕ) (T : List (ℕ × ℕ × ℕ)) (t : Fin T.length) (b : Fin 3) : ℕ :=
  packItem q T.length 11 (T.length - 1 - t.1)
    (3 * q - 1 - (b.1 * q + tripleCoord b.1 T[t])) (2 - b.1)

private def realTok (q k : ℕ) (b : Fin 3) (idx : Fin q) : ℕ :=
  packItem q k 15 0 (b.1 * q + idx.1) 2

private theorem mem_finset_sum_multiset {ι α : Type*} {s : Finset ι} {f : ι → Multiset α} {a : α} :
    a ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, a ∈ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem count_finset_sum_multiset {ι α : Type*} [DecidableEq α]
    {s : Finset ι} {f : ι → Multiset α} (a : α) :
    Multiset.count a (∑ i ∈ s, f i) = ∑ i ∈ s, Multiset.count a (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem count_singleton_eq_zero {a b : ℕ} (h : a ≠ b) :
    Multiset.count a ({b} : Multiset ℕ) = 0 := by
  rw [Multiset.count_singleton, ite_eq_right_iff]
  intro heq; exact absurd heq h

private theorem count_singleton_add_replicate_eq_zero {a b c n : ℕ} (h1 : a ≠ b) (h2 : a ≠ c) :
    Multiset.count a (({b} : Multiset ℕ) + Multiset.replicate n c) = 0 := by
  rw [Multiset.count_add, count_singleton_eq_zero h1, Multiset.count_replicate, zero_add,
    ite_eq_right_iff]
  intro heq; exact absurd heq.symm h2

private theorem mem_allItemsM {q : ℕ} {T : List (ℕ × ℕ × ℕ)} {a : ℕ}
    (ha : a ∈ allItemsM q T) :
    (∃ t < T.length, ∃ idx < 3, a = packItem q T.length 10 t 0 idx) ∨
    (∃ (t : Fin T.length) (b : Fin 3), a = sockVal q T t b) ∨
    (∃ (b : Fin 3) (idx : Fin q),
      a = packItem q T.length 15 0 (b.1 * q + idx.1) 2 ∨
      a = packItem q T.length 15 0 (b.1 * q + idx.1) (if b.1 == 2 then 4 else 1)) := by
  simp only [allItemsM, ← Multiset.coe_add, Multiset.mem_add] at ha
  rcases ha with (ha | ha) | ha
  · left
    rw [pinItems_toMultiset, mem_finset_sum_multiset] at ha
    rcases ha with ⟨t, _, ha⟩
    rw [mem_finset_sum_multiset] at ha
    rcases ha with ⟨idx, _, ha⟩
    exact ⟨t.1, t.2, idx.1, idx.2, Multiset.mem_singleton.mp ha⟩
  · right; left
    rw [socketItems_toMultiset, mem_finset_sum_multiset] at ha
    rcases ha with ⟨t, _, ha⟩
    rw [mem_finset_sum_multiset] at ha
    rcases ha with ⟨b, _, ha⟩
    exact ⟨t, b, Multiset.mem_singleton.mp ha⟩
  · right; right
    rw [tokenItems_toMultiset, mem_finset_sum_multiset] at ha
    rcases ha with ⟨b, _, ha⟩
    rw [mem_finset_sum_multiset] at ha
    rcases ha with ⟨idx, _, ha⟩
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at ha
    rcases ha with rfl | ⟨_, rfl⟩
    · exact ⟨b, idx, Or.inl rfl⟩
    · exact ⟨b, idx, Or.inr rfl⟩

private theorem count_pin_allItemsM {q : ℕ} {T : List (ℕ × ℕ × ℕ)} (hq : 0 < q)
    {t : ℕ} (ht : t < T.length) {a : ℕ} (ha : a < 3) :
    Multiset.count (packItem q T.length 10 t 0 a) (allItemsM q T) = 1 := by
  have hk : 0 < T.length := Nat.zero_lt_of_lt ht
  have hpin : Multiset.count (packItem q T.length 10 t 0 a)
      ((pinItems q T.length : List ℕ) : Multiset ℕ) = 1 := by
    rw [pinItems_toMultiset, count_finset_sum_multiset]
    rw [Finset.sum_eq_single ⟨t, ht⟩]
    · rw [count_finset_sum_multiset, Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro a' _ hne
        refine count_singleton_eq_zero fun hEq ↦ hne (Fin.ext ?_)
        exact (packItem_inj (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hEq).2.2.2.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t' _ hne
      rw [count_finset_sum_multiset]
      refine Finset.sum_eq_zero fun a' _ ↦ count_singleton_eq_zero fun hEq ↦ hne (Fin.ext ?_)
      exact (packItem_inj (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hEq).2.1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsock : Multiset.count (packItem q T.length 10 t 0 a)
      ((socketItems q T : List ℕ) : Multiset ℕ) = 0 := by
    rw [socketItems_toMultiset, count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun b' _ ↦ count_singleton_eq_zero fun hEq ↦ ?_
    have := (packItem_inj (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hEq).1
    omega
  have htok : Multiset.count (packItem q T.length 10 t 0 a)
      ((tokenItems q T : List ℕ) : Multiset ℕ) = 0 := by
    rw [tokenItems_toMultiset, count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun idx' _ ↦ count_singleton_add_replicate_eq_zero
      (fun hEq ↦ by
        have := (packItem_inj (by omega) (by omega) (by omega)
          (by omega) (by nlinarith [b'.2, idx'.2]) (by omega) hEq).1
        omega)
      (fun hEq ↦ by
        have := (packItem_inj (by omega) (by omega) (by omega)
          (by split_ifs <;> omega) (by nlinarith [b'.2, idx'.2]) (by omega) hEq).1
        omega)
  simp only [allItemsM, ← Multiset.coe_add, Multiset.count_add]
  rw [hpin, hsock, htok]

private theorem count_sock_allItemsM {q : ℕ} {T : List (ℕ × ℕ × ℕ)} (hq : 0 < q)
    (t : Fin T.length) (b : Fin 3) :
    Multiset.count (sockVal q T t b) (allItemsM q T) = 1 := by
  have hk : 0 < T.length := Nat.zero_lt_of_lt t.2
  have hpin : Multiset.count (sockVal q T t b)
      ((pinItems q T.length : List ℕ) : Multiset ℕ) = 0 := by
    rw [pinItems_toMultiset, count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun a' _ ↦ count_singleton_eq_zero fun hEq ↦ ?_
    have := (packItem_inj (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hEq).1
    omega
  have hsock : Multiset.count (sockVal q T t b)
      ((socketItems q T : List ℕ) : Multiset ℕ) = 1 := by
    rw [socketItems_toMultiset, count_finset_sum_multiset]
    rw [Finset.sum_eq_single t]
    · rw [count_finset_sum_multiset, Finset.sum_eq_single b]
      · simp [sockVal]
      · intro b' _ hne
        refine count_singleton_eq_zero fun hEq ↦ hne (Fin.ext ?_)
        have h1 := (packItem_inj (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hEq).2.2.2
        omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t' _ hne
      rw [count_finset_sum_multiset]
      refine Finset.sum_eq_zero fun b' _ ↦ count_singleton_eq_zero fun hEq ↦ hne (Fin.ext ?_)
      have h3 := (packItem_inj (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hEq).2.1
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have htok : Multiset.count (sockVal q T t b)
      ((tokenItems q T : List ℕ) : Multiset ℕ) = 0 := by
    rw [tokenItems_toMultiset, count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun idx' _ ↦ count_singleton_add_replicate_eq_zero
      (fun hEq ↦ by
        have := (packItem_inj (by omega) (by omega) (by omega)
          (by omega) (by nlinarith [b'.2, idx'.2]) (by omega) hEq).1
        omega)
      (fun hEq ↦ by
        have := (packItem_inj (by omega) (by omega) (by omega)
          (by split_ifs <;> omega) (by nlinarith [b'.2, idx'.2]) (by omega) hEq).1
        omega)
  simp only [allItemsM, ← Multiset.coe_add, Multiset.count_add]
  rw [hpin, hsock, htok]

private theorem count_realTok_allItemsM {q : ℕ} {T : List (ℕ × ℕ × ℕ)} (hq : 0 < q)
    (hk : 0 < T.length) (b : Fin 3) (idx : Fin q) :
    Multiset.count (realTok q T.length b idx) (allItemsM q T) = 1 := by
  have hpin : Multiset.count (realTok q T.length b idx)
      ((pinItems q T.length : List ℕ) : Multiset ℕ) = 0 := by
    rw [pinItems_toMultiset, count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun a' _ ↦ count_singleton_eq_zero fun hEq ↦ ?_
    have := (packItem_inj (by omega) (by nlinarith [b.2, idx.2]) (by omega)
      (by omega) (by omega) (by omega) hEq).1
    omega
  have hsock : Multiset.count (realTok q T.length b idx)
      ((socketItems q T : List ℕ) : Multiset ℕ) = 0 := by
    rw [socketItems_toMultiset, count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [count_finset_sum_multiset]
    refine Finset.sum_eq_zero fun b' _ ↦ count_singleton_eq_zero fun hEq ↦ ?_
    have := (packItem_inj (by omega) (by nlinarith [b.2, idx.2]) (by omega)
      (by omega) (by omega) (by omega) hEq).1
    omega
  have htok : Multiset.count (realTok q T.length b idx)
      ((tokenItems q T : List ℕ) : Multiset ℕ) = 1 := by
    rw [tokenItems_toMultiset, count_finset_sum_multiset]
    rw [Finset.sum_eq_single b]
    · rw [count_finset_sum_multiset, Finset.sum_eq_single idx]
      · rw [Multiset.count_add, show Multiset.count (realTok q T.length b idx)
            ({packItem q T.length 15 0 (b.1 * q + idx.1) 2} : Multiset ℕ) = 1 from
            Multiset.count_singleton_self _, Multiset.count_replicate]
        have hrep :
            (if packItem q T.length 15 0 (b.1 * q + idx.1) (if b.1 == 2 then 4 else 1) =
                realTok q T.length b idx
              then countCoord b.1 T idx.1 - 1 else 0) = 0 := by
          rw [ite_eq_right_iff]
          intro hEq
          have h1 := (packItem_inj (by split_ifs <;> omega) (by nlinarith [b.2, idx.2])
            (by omega) (by omega) (by nlinarith [b.2, idx.2]) (by omega) hEq).2.2.2
          split_ifs at h1 <;> omega
        rw [hrep]
      · intro idx' _ hne
        refine count_singleton_add_replicate_eq_zero
          (fun hEq ↦ by
            have h2 := (packItem_inj (by omega) (by nlinarith [b.2, idx.2]) (by omega)
              (by omega) (by nlinarith [b.2, idx'.2]) (by omega) hEq).2.2.1
            exact hne (Fin.ext (by omega)))
          (fun hEq ↦ by
            have h1' := (packItem_inj (by omega) (by nlinarith [b.2, idx.2]) (by omega)
              (by split_ifs <;> omega) (by nlinarith [b.2, idx'.2]) (by omega) hEq).2.2.2
            split_ifs at h1' <;> omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hne
      rw [count_finset_sum_multiset]
      refine Finset.sum_eq_zero fun idx' _ ↦ count_singleton_add_replicate_eq_zero
        (fun hEq ↦ by
          have h2 := (packItem_inj (by omega) (by nlinarith [b.2, idx.2]) (by omega)
            (by omega) (by nlinarith [b'.2, idx'.2]) (by omega) hEq).2.2.1
          exact hne (Fin.ext (by nlinarith [idx'.2, idx.2])))
        (fun hEq ↦ by
          have h1' := (packItem_inj (by omega) (by nlinarith [b.2, idx.2]) (by omega)
            (by split_ifs <;> omega) (by nlinarith [b'.2, idx'.2]) (by omega) hEq).2.2.2
          split_ifs at h1' <;> omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [allItemsM, ← Multiset.coe_add, Multiset.count_add]
  rw [hpin, hsock, htok]

/-! ### Soundness and completeness of `threeDMToThreePartition` -/

private theorem bag_struct_of_partition {q : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (hq : 0 < q) (hk : 0 < T.length)
    (hhb : ∀ b < 3, ∀ t ∈ T, tripleCoord b t < q)
    {S : Fin (3 * T.length) → Multiset ℕ}
    (hS_sum : (∑ j : Fin (3 * T.length), S j) = allItemsM q T)
    (hS_spec : ∀ j : Fin (3 * T.length), (S j).card = 3 ∧ (S j).sum = targetB q T.length)
    (m : Fin (3 * T.length)) :
    ∃ (t : Fin T.length) (a b : Fin 3) (tp : ℕ),
      (tp = 2 ∨ tp = if b.1 == 2 then 4 else 1) ∧
      a.1 + (2 - b.1) + tp = 4 ∧
      S m = { packItem q T.length 10 t.1 0 a.1,
              sockVal q T t b,
              packItem q T.length 15 0 (b.1 * q + tripleCoord b.1 T[t]) tp } := by
        let k := T.length
        let allM : Multiset ℕ := allItemsM q T
        let sockVal' (t : Fin k) (b : Fin 3) : ℕ := sockVal q T t b
        have hmem_all : ∀ a ∈ allM,
            (∃ t < k, ∃ idx < 3, a = packItem q k 10 t 0 idx) ∨
            (∃ (t : Fin k) (b : Fin 3), a = sockVal' t b) ∨
            (∃ (b : Fin 3) (idx : Fin q),
              a = packItem q k 15 0 (b.1 * q + idx.1) 2 ∨
              a = packItem q k 15 0 (b.1 * q + idx.1) (if b.1 == 2 then 4 else 1)) :=
          fun _ ha ↦ mem_allItemsM ha
        rcases Multiset.card_eq_three.mp (hS_spec m).1 with ⟨u, v, w, hSm⟩
        have hsub : ∀ z ∈ S m, z ∈ allM := fun z hz ↦ by
          change z ∈ allItemsM q T
          rw [← hS_sum]
          exact Multiset.mem_of_le (Finset.single_le_sum (f := S) (fun _ _ ↦ Multiset.zero_le _)
            (Finset.mem_univ m)) hz
        have hsum_uvw : u + v + w = targetB q k := by
          have := (hS_spec m).2
          rw [hSm] at this
          simpa [add_assoc] using this
        -- Classify each of `u, v, w` into `(c4, c3, c2, c1)` with `c4 ∈ {10, 11, 15}`.
        have hcls : ∀ z ∈ S m, ∃ c4 c3 c2 c1,
            (c4 = 10 ∨ c4 = 11 ∨ c4 = 15) ∧ c3 < k ∧ c2 < 3 * q ∧ c1 ≤ 4 ∧
            z = packItem q k c4 c3 c2 c1 ∧
            (c4 = 10 → ∃ t < k, ∃ a < 3, c3 = t ∧ c2 = 0 ∧ c1 = a) ∧
            (c4 = 11 → ∃ (t : Fin k) (b : Fin 3),
              c3 = k - 1 - t.1 ∧ c2 = 3 * q - 1 - (b.1 * q + tripleCoord b.1 T[t]) ∧
              c1 = 2 - b.1) ∧
            (c4 = 15 → ∃ (b : Fin 3) (idx : Fin q),
              c3 = 0 ∧ c2 = b.1 * q + idx.1 ∧ (c1 = 2 ∨ c1 = if b.1 == 2 then 4 else 1)) := by
          intro z hz
          rcases hmem_all z (hsub z hz) with
            ⟨t, ht, a, ha, rfl⟩ | ⟨t, b, rfl⟩ | ⟨b, idx, rfl | rfl⟩
          · exact ⟨10, t, 0, a, Or.inl rfl, ht, by omega, by omega, rfl,
              fun _ ↦ ⟨t, ht, a, ha, rfl, rfl, rfl⟩,
              fun h ↦ by omega, fun h ↦ by omega⟩
          · exact ⟨11, k - 1 - t.1, 3 * q - 1 - (b.1 * q + tripleCoord b.1 T[t]), 2 - b.1,
              Or.inr (Or.inl rfl), by omega, by omega, by omega, rfl,
              fun h ↦ by omega, fun _ ↦ ⟨t, b, rfl, rfl, rfl⟩, fun h ↦ by omega⟩
          · exact ⟨15, 0, b.1 * q + idx.1, 2, Or.inr (Or.inr rfl), hk,
              by nlinarith [b.2, idx.2], by omega, rfl,
              fun h ↦ by omega, fun h ↦ by omega,
              fun _ ↦ ⟨b, idx, rfl, rfl, Or.inl rfl⟩⟩
          · exact ⟨15, 0, b.1 * q + idx.1, if b.1 == 2 then 4 else 1, Or.inr (Or.inr rfl),
              hk, by nlinarith [b.2, idx.2], by split_ifs <;> omega, rfl,
              fun h ↦ by omega, fun h ↦ by omega,
              fun _ ↦ ⟨b, idx, rfl, rfl, Or.inr rfl⟩⟩
        obtain ⟨u4, u3, u2, u1, hu4, hu3, hu2, hu1, hu_eq, huP, huS, huT⟩ :=
          hcls u (by rw [hSm]; simp)
        obtain ⟨v4, v3, v2, v1, hv4, hv3, hv2, hv1, hv_eq, hvP, hvS, hvT⟩ :=
          hcls v (by rw [hSm]; simp)
        obtain ⟨w4, w3, w2, w1, hw4, hw3, hw2, hw1, hw_eq, hwP, hwS, hwT⟩ :=
          hcls w (by rw [hSm]; simp)
        rw [hu_eq, hv_eq, hw_eq, packItem_add3] at hsum_uvw
        have hdec := packItem_inj (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hsum_uvw
        -- Helper to extract the bag once we know which of `(u, v, w)` is Pin(10), Socket(11),
        -- Token(15).
        have hbuild : ∀ (p3 p2 p1 s3 s2 s1 k3 k2 k1 : ℕ),
            (∃ t < k, ∃ a < 3, p3 = t ∧ p2 = 0 ∧ p1 = a) →
            (∃ (t : Fin k) (b : Fin 3), s3 = k - 1 - t.1 ∧
              s2 = 3 * q - 1 - (b.1 * q + tripleCoord b.1 T[t]) ∧ s1 = 2 - b.1) →
            (∃ (b : Fin 3) (idx : Fin q), k3 = 0 ∧ k2 = b.1 * q + idx.1 ∧
              (k1 = 2 ∨ k1 = if b.1 == 2 then 4 else 1)) →
            p3 + s3 + k3 = k - 1 → p2 + s2 + k2 = 3 * q - 1 → p1 + s1 + k1 = 4 →
            ∃ (t : Fin k) (a b : Fin 3) (tp : ℕ),
              (tp = 2 ∨ tp = if b.1 == 2 then 4 else 1) ∧
              a.1 + (2 - b.1) + tp = 4 ∧
              ({packItem q k 10 p3 p2 p1, packItem q k 11 s3 s2 s1,
                packItem q k 15 k3 k2 k1} : Multiset ℕ) =
              {packItem q k 10 t.1 0 a.1, sockVal' t b,
                packItem q k 15 0 (b.1 * q + tripleCoord b.1 T[t]) tp} := by
          intro p3 p2 p1 s3 s2 s1 k3 k2 k1 hp hs ht h3 h2 h1
          rcases hp with ⟨tp_t, htp_t, a, ha, rfl, rfl, rfl⟩
          rcases hs with ⟨t, b, rfl, rfl, rfl⟩
          rcases ht with ⟨b', idx, rfl, rfl, htp⟩
          have ht_eq : p3 = t.1 := by clear *- h3 t; omega
          subst ht_eq
          have htr_lt : tripleCoord b.1 T[t] < q := hhb b.1 b.2 T[t] (List.getElem_mem t.2)
          have hbq_lt : b.1 * q + tripleCoord b.1 T[t] < 3 * q := by
            have hb3 : b.1 < 3 := b.2
            clear *- hb3 htr_lt hq
            nlinarith
          have helem_eq : b'.1 * q + idx.1 = b.1 * q + tripleCoord b.1 T[t] := by
            clear *- h2 hbq_lt; omega
          have hb_eq : b' = b := Fin.ext (by
            have hiq : idx.1 < q := idx.2
            clear *- hiq htr_lt helem_eq hq
            nlinarith)
          subst hb_eq
          refine ⟨t, ⟨p1, ha⟩, b', k1, htp, h1, ?_⟩
          simp [sockVal', sockVal, helem_eq, k]
        -- Case split on the 6 permutations of `(10, 11, 15)` among `(u4, v4, w4)`.
        have h4 : u4 + v4 + w4 = 36 := hdec.1
        have h3_eq : u3 + v3 + w3 = k - 1 := hdec.2.1
        have h2_eq : u2 + v2 + w2 = 3 * q - 1 := hdec.2.2.1
        have h1_eq : u1 + v1 + w1 = 4 := hdec.2.2.2
        rcases hu4 with rfl | rfl | rfl <;>
          rcases hv4 with rfl | rfl | rfl <;>
          rcases hw4 with rfl | rfl | rfl
        all_goals try (exfalso; revert h4; decide)
        · obtain ⟨t, a, b, tp, h1, h2, h3⟩ := hbuild u3 u2 u1 v3 v2 v1 w3 w2 w1
            (huP rfl) (hvS rfl) (hwT rfl) h3_eq h2_eq h1_eq
          exact ⟨t, a, b, tp, h1, h2, by rw [hSm, hu_eq, hv_eq, hw_eq, h3]⟩
        · obtain ⟨t, a, b, tp, h1, h2, h3⟩ := hbuild u3 u2 u1 w3 w2 w1 v3 v2 v1
            (huP rfl) (hwS rfl) (hvT rfl)
            (by clear *- h3_eq; omega) (by clear *- h2_eq; omega) (by clear *- h1_eq; omega)
          refine ⟨t, a, b, tp, h1, h2, ?_⟩
          rw [hSm, hu_eq, hv_eq, hw_eq, ← h3]
          ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          ac_rfl
        · obtain ⟨t, a, b, tp, h1, h2, h3⟩ := hbuild v3 v2 v1 u3 u2 u1 w3 w2 w1
            (hvP rfl) (huS rfl) (hwT rfl)
            (by clear *- h3_eq; omega) (by clear *- h2_eq; omega) (by clear *- h1_eq; omega)
          refine ⟨t, a, b, tp, h1, h2, ?_⟩
          rw [hSm, hu_eq, hv_eq, hw_eq, ← h3]
          ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          ac_rfl
        · obtain ⟨t, a, b, tp, h1, h2, h3⟩ := hbuild w3 w2 w1 u3 u2 u1 v3 v2 v1
            (hwP rfl) (huS rfl) (hvT rfl)
            (by clear *- h3_eq; omega) (by clear *- h2_eq; omega) (by clear *- h1_eq; omega)
          refine ⟨t, a, b, tp, h1, h2, ?_⟩
          rw [hSm, hu_eq, hv_eq, hw_eq, ← h3]
          ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          ac_rfl
        · obtain ⟨t, a, b, tp, h1, h2, h3⟩ := hbuild v3 v2 v1 w3 w2 w1 u3 u2 u1
            (hvP rfl) (hwS rfl) (huT rfl)
            (by clear *- h3_eq; omega) (by clear *- h2_eq; omega) (by clear *- h1_eq; omega)
          refine ⟨t, a, b, tp, h1, h2, ?_⟩
          rw [hSm, hu_eq, hv_eq, hw_eq, ← h3]
          ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          ac_rfl
        · obtain ⟨t, a, b, tp, h1, h2, h3⟩ := hbuild w3 w2 w1 v3 v2 v1 u3 u2 u1
            (hwP rfl) (hvS rfl) (huT rfl)
            (by clear *- h3_eq; omega) (by clear *- h2_eq; omega) (by clear *- h1_eq; omega)
          refine ⟨t, a, b, tp, h1, h2, ?_⟩
          rw [hSm, hu_eq, hv_eq, hw_eq, ← h3]
          ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          ac_rfl

private theorem threeDMToThreePartition_mp (x : ThreeDMInstance) (hpre : threeDMPreCheck x = true)
    (hpart : (threeDMToThreePartition x).HasPartition) : x ∈ ThreeDM := by
      classical
      rcases threeDMPreCheck_iff.mp hpre with ⟨hq, hqk, htri, _⟩
      rw [mem_ThreeDM_iff]
      refine ⟨hq, htri, ?_⟩
      rw [threeDMToThreePartition_of_preCheck_true hpre, threePartition_hasPartition_iff] at hpart
      set q := x.q
      set T := x.triples
      set k := T.length
      have hk : 0 < k := lt_of_lt_of_le hq hqk
      have hhb : ∀ b < 3, ∀ t ∈ T, tripleCoord b t < q := by
        intro b hb t ht
        have h := htri t ht
        interval_cases b <;> simp [h]
      let allM : Multiset ℕ := allItemsM q T
      let sockVal' (t : Fin k) (b : Fin 3) : ℕ := sockVal q T t b
      let realTok' (b : Fin 3) (idx : Fin q) : ℕ := realTok q k b idx
      have hcount_pin : ∀ t < k, ∀ a < 3, Multiset.count (packItem q k 10 t 0 a) allM = 1 :=
        fun _ ht _ ha ↦ count_pin_allItemsM hq ht ha
      have hcount_sock : ∀ (t : Fin k) (b : Fin 3), Multiset.count (sockVal' t b) allM = 1 :=
        fun t b ↦ count_sock_allItemsM hq t b
      have hcount_realTok : ∀ (b : Fin 3) (idx : Fin q),
          Multiset.count (realTok' b idx) allM = 1 :=
        fun b idx ↦ count_realTok_allItemsM hq hk b idx
      rcases hpart with ⟨S, hS_sum, hS_spec⟩
      change ∑ j : Fin (3 * k), S j = allM at hS_sum
      have hbag_struct : ∀ m : Fin (3 * k),
          ∃ (t : Fin k) (a b : Fin 3) (tp : ℕ),
            (tp = 2 ∨ tp = if b.1 == 2 then 4 else 1) ∧
            a.1 + (2 - b.1) + tp = 4 ∧
            S m = { packItem q k 10 t.1 0 a.1,
                    sockVal' t b,
                    packItem q k 15 0 (b.1 * q + tripleCoord b.1 T[t]) tp } :=
        fun m ↦ bag_struct_of_partition hq hk hhb hS_sum hS_spec m
      -- Extract per-bag parameters `bagT m`, `bagA m`, `bagB m`, `bagP m`.
      let bagT : Fin (3 * k) → Fin k := fun m ↦ (hbag_struct m).choose
      let bagA : Fin (3 * k) → Fin 3 := fun m ↦ (hbag_struct m).choose_spec.choose
      let bagB : Fin (3 * k) → Fin 3 := fun m ↦ (hbag_struct m).choose_spec.choose_spec.choose
      let bagP : Fin (3 * k) → ℕ :=
        fun m ↦ (hbag_struct m).choose_spec.choose_spec.choose_spec.choose
      have hbag_spec : ∀ m : Fin (3 * k),
          (bagP m = 2 ∨ bagP m = if (bagB m).1 == 2 then 4 else 1) ∧
          (bagA m).1 + (2 - (bagB m).1) + bagP m = 4 ∧
          S m = { packItem q k 10 (bagT m).1 0 (bagA m).1,
                  sockVal' (bagT m) (bagB m),
                  packItem q k 15 0 ((bagB m).1 * q + tripleCoord (bagB m).1 T[bagT m])
                    (bagP m) } :=
        fun m ↦ (hbag_struct m).choose_spec.choose_spec.choose_spec.choose_spec
      -- Distinct bags have distinct sockets `(bagT m, bagB m)` and distinct pins `(bagT m, bagA
      -- m)`.
      have hcount_in_S : ∀ z, (∑ m : Fin (3 * k), Multiset.count z (S m)) = Multiset.count z allM :=
        fun z ↦ by rw [← hS_sum, Multiset.count_sum']
      have hsock_unique : ∀ (t : Fin k) (b : Fin 3), ∃! m : Fin (3 * k),
          bagT m = t ∧ bagB m = b := by
        intro t b
        have hcnt1 : (∑ m : Fin (3 * k), Multiset.count (sockVal' t b) (S m)) = 1 :=
          (hcount_in_S _).trans (hcount_sock t b)
        have hterm : ∀ m : Fin (3 * k),
            Multiset.count (sockVal' t b) (S m) = if bagT m = t ∧ bagB m = b then 1 else 0 := by
          intro m
          rw [(hbag_spec m).2.2]
          have hne1 : sockVal' t b ≠ packItem q k 10 (bagT m).1 0 (bagA m).1 := fun hEq ↦ by
            have := (packItem_inj (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) hEq).1
            omega
          have hne3 : sockVal' t b ≠
              packItem q k 15 0 ((bagB m).1 * q + tripleCoord (bagB m).1 T[bagT m]) (bagP m) := by
            intro hEq
            have htp := (hbag_spec m).1
            have := (packItem_inj (by omega) (by omega) (by omega)
              (by rcases htp with h | h <;> (rw [h]; try split_ifs) <;> omega)
              (by
                have h1 := hhb (bagB m).1 (bagB m).2 T[bagT m] (List.getElem_mem (bagT m).2)
                nlinarith [(bagB m).2])
              (by omega) hEq).1
            omega
          have hsock_eq : sockVal' (bagT m) (bagB m) = sockVal' t b ↔ bagT m = t ∧ bagB m = b := by
            constructor
            · intro hEq
              have hdec := packItem_inj (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) hEq
              exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · rintro ⟨h1, h2⟩; rw [h1, h2]
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            hne1, hne3, ↓reduceIte, add_zero, zero_add]
          by_cases h : bagT m = t ∧ bagB m = b
          · simp [h]
          · have hne2 : sockVal' (bagT m) (bagB m) ≠ sockVal' t b := fun hEq ↦ h (hsock_eq.mp hEq)
            simp [h, hne2.symm]
        have hsum_card : (Finset.univ.filter fun m : Fin (3 * k) ↦ bagT m = t ∧
          bagB m = b).card = 1 := by
          rw [Finset.card_filter]; simpa [hterm] using hcnt1
        rcases Finset.card_eq_one.mp hsum_card with ⟨m0, hm0⟩
        refine ⟨m0, ?_, fun m hm ↦ ?_⟩
        · have : m0 ∈ Finset.univ.filter (fun m : Fin (3 * k) ↦ bagT m = t ∧ bagB m = b) := by
            rw [hm0]; simp
          exact (Finset.mem_filter.mp this).2
        · have : m ∈ ({m0} : Finset (Fin (3 * k))) := by rw [← hm0]; simp [hm]
          exact Finset.mem_singleton.mp this
      -- Distinct bags cannot share the same Pin `(bagT m, bagA m)`.
      have hpin_inj : ∀ {m₁ m₂ : Fin (3 * k)},
          bagT m₁ = bagT m₂ → bagA m₁ = bagA m₂ → m₁ = m₂ := by
        intro m₁ m₂ hT hA
        by_contra hne
        have h1 : 1 ≤ Multiset.count (packItem q k 10 (bagT m₁).1 0 (bagA m₁).1) (S m₁) := by
          rw [(hbag_spec m₁).2.2]; simp
        have h2 : 1 ≤ Multiset.count (packItem q k 10 (bagT m₁).1 0 (bagA m₁).1) (S m₂) := by
          have hp_eq : packItem q k 10 (bagT m₁).1 0 (bagA m₁).1 =
              packItem q k 10 (bagT m₂).1 0 (bagA m₂).1 := by rw [hT, hA]
          rw [hp_eq, (hbag_spec m₂).2.2]; simp
        have hsum_ge : 2 ≤ ∑ m : Fin (3 * k),
            Multiset.count (packItem q k 10 (bagT m₁).1 0 (bagA m₁).1) (S m) := by
          have hsub2 : ({m₁, m₂} : Finset (Fin (3 * k))) ⊆ Finset.univ := Finset.subset_univ _
          calc 2 ≤ Multiset.count (packItem q k 10 (bagT m₁).1 0 (bagA m₁).1) (S m₁) +
                   Multiset.count (packItem q k 10 (bagT m₁).1 0 (bagA m₁).1) (S m₂) := by omega
            _ = ∑ m ∈ ({m₁, m₂} : Finset (Fin (3 * k))),
                  Multiset.count (packItem q k 10 (bagT m₁).1 0 (bagA m₁).1) (S m) := by
                  rw [Finset.sum_pair hne]
            _ ≤ _ := Finset.sum_le_sum_of_subset hsub2
        have hcnt1 :=
          (hcount_in_S _).trans (hcount_pin (bagT m₁).1 (bagT m₁).2 (bagA m₁).1 (bagA m₁).2)
        omega
      -- Phase locking: for every `t : Fin k`, the three bags `(t, 0), (t, 1), (t, 2)` either
      -- ALL have `bagP = 2` (REAL) or ALL have `bagP ≠ 2` (DUMMY)!
      let bagOf (t : Fin k) (b : Fin 3) : Fin (3 * k) := (hsock_unique t b).choose
      have hbagOf_spec : ∀ t b, bagT (bagOf t b) = t ∧ bagB (bagOf t b) = b :=
        fun t b ↦ (hsock_unique t b).choose_spec.1
      have hbagOf_eq : ∀ m, bagOf (bagT m) (bagB m) = m := fun m ↦
        ((hsock_unique (bagT m) (bagB m)).choose_spec.2 m ⟨rfl, rfl⟩).symm
      have hphase_lock : ∀ t : Fin k,
          (∀ b : Fin 3, bagP (bagOf t b) = 2) ∨ (∀ b : Fin 3, bagP (bagOf t b) ≠ 2) := by
        intro t
        let m0 := bagOf t ⟨0, by omega⟩
        let m1 := bagOf t ⟨1, by omega⟩
        let m2 := bagOf t ⟨2, by omega⟩
        have hT0 := (hbagOf_spec t ⟨0, by omega⟩).1
        have hT1 := (hbagOf_spec t ⟨1, by omega⟩).1
        have hT2 := (hbagOf_spec t ⟨2, by omega⟩).1
        have hB0 := (hbagOf_spec t ⟨0, by omega⟩).2
        have hB1 := (hbagOf_spec t ⟨1, by omega⟩).2
        have hB2 := (hbagOf_spec t ⟨2, by omega⟩).2
        have hne01 : bagA m0 ≠ bagA m1 := fun h ↦ by
          have := hpin_inj (hT0.trans hT1.symm) h
          have := congrArg bagB this; rw [hB0, hB1] at this; exact absurd this (by simp)
        have hne02 : bagA m0 ≠ bagA m2 := fun h ↦ by
          have := hpin_inj (hT0.trans hT2.symm) h
          have := congrArg bagB this; rw [hB0, hB2] at this; exact absurd this (by simp)
        have hne12 : bagA m1 ≠ bagA m2 := fun h ↦ by
          have := hpin_inj (hT1.trans hT2.symm) h
          have := congrArg bagB this; rw [hB1, hB2] at this; exact absurd this (by simp)
        have hs0 := hbag_spec m0; rw [hB0] at hs0
        have hs1 := hbag_spec m1; rw [hB1] at hs1
        have hs2 := hbag_spec m2; rw [hB2] at hs2
        have hsum0 : (bagA m0).1 + 2 + bagP m0 = 4 := by simpa using hs0.2.1
        have hsum1 : (bagA m1).1 + 1 + bagP m1 = 4 := by simpa using hs1.2.1
        have hsum2 : (bagA m2).1 + bagP m2 = 4 := by simpa using hs2.2.1
        have ha0 : (bagA m0).1 = 0 ∨ (bagA m0).1 = 1 := by
          rcases hs0.1 with h | h <;> simp [h] at hsum0 <;> omega
        have ha1 : (bagA m1).1 = 1 ∨ (bagA m1).1 = 2 := by
          rcases hs1.1 with h | h <;> simp [h] at hsum1 <;> omega
        have ha2 : (bagA m2).1 = 2 ∨ (bagA m2).1 = 0 := by
          rcases hs2.1 with h | h <;> simp [h] at hsum2 <;> omega
        have hne01' : (bagA m0).1 ≠ (bagA m1).1 := fun h ↦ hne01 (Fin.ext h)
        have hne02' : (bagA m0).1 ≠ (bagA m2).1 := fun h ↦ hne02 (Fin.ext h)
        have hne12' : (bagA m1).1 ≠ (bagA m2).1 := fun h ↦ hne12 (Fin.ext h)
        rcases ha0 with h0 | h0
        · left
          have h2 : (bagA m2).1 = 2 := by omega
          have h1 : (bagA m1).1 = 1 := by omega
          intro ⟨b, hb⟩
          interval_cases b
          · change bagP m0 = 2; omega
          · change bagP m1 = 2; omega
          · change bagP m2 = 2; omega
        · right
          have h1 : (bagA m1).1 = 2 := by omega
          have h2 : (bagA m2).1 = 0 := by omega
          intro ⟨b, hb⟩
          interval_cases b
          · change bagP m0 ≠ 2; omega
          · change bagP m1 ≠ 2; omega
          · change bagP m2 ≠ 2; omega
      -- Define the selected triple indices `Sel = { t : Fin k | bagP (bagOf t 0) = 2 }`.
      let Sel : Finset (Fin k) := Finset.univ.filter fun t ↦ bagP (bagOf t ⟨0, by omega⟩) = 2
      have hSel_iff : ∀ (t : Fin k) (b : Fin 3), t ∈ Sel ↔ bagP (bagOf t b) = 2 := by
        intro t b
        simp only [Sel, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hphase_lock t with hall | hnone
        · exact ⟨fun _ ↦ hall b, fun _ ↦ hall ⟨0, by omega⟩⟩
        · exact ⟨fun h ↦ absurd h (hnone ⟨0, by omega⟩), fun h ↦ absurd h (hnone b)⟩
      -- For every coordinate `b : Fin 3` and every `idx : Fin q`, the unique REAL token for
      -- `(b, idx)` lives in a unique bag `bagOf t b`, giving a unique `t ∈ Sel` with
      -- `tripleCoord b T[t] = idx`!
      have hcov_coord : ∀ (b : Fin 3) (idx : Fin q),
          ∃! t : Fin k, t ∈ Sel ∧ tripleCoord b.1 T[t] = idx.1 := by
        intro b idx
        have hcnt1 : (∑ m : Fin (3 * k), Multiset.count (realTok' b idx) (S m)) = 1 :=
          (hcount_in_S _).trans (hcount_realTok b idx)
        have hterm : ∀ m : Fin (3 * k),
            Multiset.count (realTok' b idx) (S m) =
              if bagB m = b ∧ tripleCoord b.1 T[bagT m] = idx.1 ∧ bagP m = 2 then 1 else 0 := by
          intro m
          conv_lhs => rw [(hbag_spec m).2.2]
          have hne1 : realTok' b idx ≠ packItem q k 10 (bagT m).1 0 (bagA m).1 := fun hEq ↦ by
            have := (packItem_inj (by omega) (by nlinarith [b.2, idx.2]) (by omega) (by omega)
              (by omega) (by omega) hEq).1
            omega
          have hne2 : realTok' b idx ≠ sockVal' (bagT m) (bagB m) := fun hEq ↦ by
            have := (packItem_inj (by omega) (by nlinarith [b.2, idx.2]) (by omega) (by omega)
              (by omega) (by omega) hEq).1
            omega
          have htok_eq :
              packItem q k 15 0 ((bagB m).1 * q + tripleCoord (bagB m).1 T[bagT m]) (bagP m) =
                realTok' b idx ↔
              bagB m = b ∧ tripleCoord b.1 T[bagT m] = idx.1 ∧ bagP m = 2 := by
            have htr_lt : tripleCoord (bagB m).1 T[bagT m] < q :=
              hhb (bagB m).1 (bagB m).2 T[bagT m] (List.getElem_mem (bagT m).2)
            have htp := (hbag_spec m).1
            constructor
            · intro hEq
              have hdec := packItem_inj
                (by rcases htp with h | h <;> (rw [h]; try split_ifs) <;> omega)
                (by nlinarith [(bagB m).2, htr_lt]) (by omega) (by omega)
                (by nlinarith [b.2, idx.2]) (by omega) hEq
              have hb_eq : bagB m = b := Fin.ext (by nlinarith [idx.2, htr_lt, hdec.2.2.1])
              refine ⟨hb_eq, ?_, hdec.2.2.2⟩
              rw [hb_eq] at hdec
              nlinarith
            · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]; rfl
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            hne1, hne2, ↓reduceIte, add_zero]
          split_ifs with h1 h2 h3
          · rfl
          · exact absurd (htok_eq.mp h1.symm) h2
          · exact absurd (htok_eq.mpr h3).symm h1
          · rfl
        have hsum_card :
            (Finset.univ.filter fun m : Fin (3 * k) ↦
              bagB m = b ∧ tripleCoord b.1 T[bagT m] = idx.1 ∧ bagP m = 2).card = 1 := by
          rw [Finset.card_filter]; simpa [hterm] using hcnt1
        rcases Finset.card_eq_one.mp hsum_card with ⟨m0, hm0⟩
        have hm0_prop : bagB m0 = b ∧ tripleCoord b.1 T[bagT m0] = idx.1 ∧ bagP m0 = 2 := by
          have : m0 ∈ Finset.univ.filter (fun m : Fin (3 * k) ↦
              bagB m = b ∧ tripleCoord b.1 T[bagT m] = idx.1 ∧ bagP m = 2) := by
            rw [hm0]; simp
          exact (Finset.mem_filter.mp this).2
        refine ⟨bagT m0, ⟨(hSel_iff (bagT m0) b).mpr ?_, hm0_prop.2.1⟩, fun t' ht' ↦ ?_⟩
        · have hm0_eq : bagOf (bagT m0) b = m0 := by rw [← hm0_prop.1, hbagOf_eq m0]
          rw [hm0_eq]; exact hm0_prop.2.2
        · have hm'_mem : bagOf t' b ∈ ({m0} : Finset (Fin (3 * k))) := by
            rw [← hm0, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, (hbagOf_spec t' b).2, ?_, (hSel_iff t' b).mp ht'.1⟩
            simp only [(hbagOf_spec t' b).1]; exact ht'.2
          have hm'_eq := Finset.mem_singleton.mp hm'_mem
          rw [← (hbagOf_spec t' b).1, hm'_eq]
      -- Deduce `Sel.image (tripleCoord b) = Finset.range q` and `Sel.card = q`!
      have him_coord : ∀ b : Fin 3,
          Sel.image (fun t : Fin k ↦ tripleCoord b.1 T[t]) = Finset.range q := by
        intro b
        ext v
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨t, _, rfl⟩; exact hhb b.1 b.2 T[t] (List.getElem_mem t.2)
        · intro hv
          obtain ⟨t, ht, _⟩ := hcov_coord b ⟨v, hv⟩
          exact ⟨t, ht.1, ht.2⟩
      have hinj0 : Set.InjOn (fun t : Fin k ↦ tripleCoord 0 T[t]) Sel := by
        intro t₁ ht₁ t₂ ht₂ hEq
        have hv : tripleCoord 0 T[t₁] < q := hhb 0 (by omega) T[t₁] (List.getElem_mem t₁.2)
        obtain ⟨t₀, _, huniq⟩ := hcov_coord ⟨0, by omega⟩ ⟨tripleCoord 0 T[t₁], hv⟩
        exact (huniq t₁ ⟨ht₁, rfl⟩).trans (huniq t₂ ⟨ht₂, hEq.symm⟩).symm
      have hSel_card : Sel.card = q := by
        have := Finset.card_image_of_injOn hinj0
        rw [him_coord ⟨0, by omega⟩, Finset.card_range] at this
        exact this.symm
      refine ⟨Sel, hSel_card, ?_, ?_, ?_⟩
      · simpa using him_coord ⟨0, by omega⟩
      · simpa using him_coord ⟨1, by omega⟩
      · simpa using him_coord ⟨2, by omega⟩

private theorem threeDMToThreePartition_mpr (x : ThreeDMInstance) (hpre : threeDMPreCheck x = true)
    (hx : x ∈ ThreeDM) : (threeDMToThreePartition x).HasPartition := by
      classical
      rcases threeDMPreCheck_iff.mp hpre with ⟨hq, hqk, htri, _⟩
      set q := x.q
      set T := x.triples
      set k := T.length
      rw [mem_ThreeDM_iff] at hx
      rcases hx with ⟨_, _, Sel, hSel_card, hSel0, hSel1, hSel2⟩
      rw [threeDMToThreePartition_of_preCheck_true hpre, threePartition_hasPartition_iff]
      have hk : 0 < k := lt_of_lt_of_le hq hqk
      have hhb : ∀ b < 3, ∀ t ∈ T, tripleCoord b t < q := by
        intro b hb t ht
        have h := htri t ht
        interval_cases b <;> simp [h]
      let allM : Multiset ℕ := allItemsM q T
      let sockVal' (t : Fin k) (b : Fin 3) : ℕ := sockVal q T t b
      -- Index the `3k` bags by `(t, b) ∈ Fin k × Fin 3` via `m ↦ (m / 3, m % 3)`.
      let S : Fin (3 * k) → Multiset ℕ := fun m ↦
        let t : Fin k := ⟨m.1 / 3, by omega⟩
        let b : Fin 3 := ⟨m.1 % 3, by omega⟩
        let elem := b.1 * q + tripleCoord b.1 T[t]
        if t ∈ Sel then
          { packItem q k 10 t.1 0 b.1, sockVal' t b, packItem q k 15 0 elem 2 }
        else
          let a := (b.1 + 1) % 3
          let dp := if b.1 == 2 then 4 else 1
          { packItem q k 10 t.1 0 a, sockVal' t b, packItem q k 15 0 elem dp }
      refine ⟨S, ?_, fun m ↦ ?_⟩
      · change ∑ m : Fin (3 * k), S m = allM
        have hsplit : (∑ m : Fin (3 * k), S m) =
            (∑ m : Fin (3 * k), ({(
              let t : Fin k := ⟨m.1 / 3, by omega⟩
              let b : Fin 3 := ⟨m.1 % 3, by omega⟩
              if t ∈ Sel then packItem q k 10 t.1 0 b.1
              else packItem q k 10 t.1 0 ((b.1 + 1) % 3))} : Multiset ℕ)) +
            (∑ m : Fin (3 * k), ({sockVal' ⟨m.1 / 3, by omega⟩ ⟨m.1 % 3, by omega⟩} : Multiset ℕ)) +
            (∑ m : Fin (3 * k), ({(
              let t : Fin k := ⟨m.1 / 3, by omega⟩
              let b : Fin 3 := ⟨m.1 % 3, by omega⟩
              let elem := b.1 * q + tripleCoord b.1 T[t]
              if t ∈ Sel then packItem q k 15 0 elem 2
              else packItem q k 15 0 elem (if b.1 == 2 then 4 else 1))} : Multiset ℕ)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only [S]
          by_cases hm : (⟨m.1 / 3, by omega⟩ : Fin k) ∈ Sel
          · simp [hm, Multiset.insert_eq_cons]
          · simp [hm, Multiset.insert_eq_cons]
        rw [hsplit]
        have hall_split : allM =
            ((pinItems q k : List ℕ) : Multiset ℕ) +
            ((socketItems q T : List ℕ) : Multiset ℕ) +
            ((tokenItems q T : List ℕ) : Multiset ℕ) := by
          simp only [allM, allItemsM, k, ← Multiset.coe_add]
        rw [hall_split]
        -- Helper: reindex `∑ m : Fin (3 * k), f (m/3) (m%3)` as `∑ t : Fin k, ∑ b : Fin 3, f t b`.
        let e3k : Fin k × Fin 3 ≃ Fin (3 * k) :=
          { toFun := fun p ↦ ⟨3 * p.1.1 + p.2.1, by omega⟩
            invFun := fun m ↦ (⟨m.1 / 3, by omega⟩, ⟨m.1 % 3, by omega⟩)
            left_inv := fun ⟨⟨t, ht⟩, ⟨b, hb⟩⟩ ↦ by ext <;> dsimp only <;> omega
            right_inv := fun ⟨m, hm⟩ ↦ by ext; dsimp only; omega }
        have hreindex : ∀ (g : Fin k → Fin 3 → Multiset ℕ),
            (∑ m : Fin (3 * k), g ⟨m.1 / 3, by omega⟩ ⟨m.1 % 3, by omega⟩) =
            ∑ t : Fin k, ∑ b : Fin 3, g t b := fun g ↦ by
          rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e3k]
          refine Finset.sum_congr rfl fun ⟨⟨t, ht⟩, ⟨b, hb⟩⟩ _ ↦ ?_
          have h1 : (3 * t + b) / 3 = t := by omega
          have h2 : (3 * t + b) % 3 = b := by omega
          simp [e3k, h1, h2]
        congr 1
        · congr 1
          · -- 1. Pins match `pinItems q k`!
            rw [hreindex (fun t b ↦ ({(if t ∈ Sel then packItem q k 10 t.1 0 b.1
                else packItem q k 10 t.1 0 ((b.1 + 1) % 3))} : Multiset ℕ))]
            rw [pinItems_toMultiset]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases ht : t ∈ Sel
            · simp [ht]
            · simp only [ht, ↓reduceIte, Fin.sum_univ_three]
              simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
              rw [add_comm, ← add_assoc]
          · -- 2. Sockets match `socketItems q T`!
            rw [hreindex (fun t b ↦ ({sockVal' t b} : Multiset ℕ))]
            rw [socketItems_toMultiset]
            rfl
        · -- 3. Tokens match `tokenItems q T`!
          rw [hreindex (fun t b ↦
            ({(if t ∈ Sel then packItem q k 15 0 (b.1 * q + tripleCoord b.1 T[t]) 2
              else packItem q k 15 0 (b.1 * q + tripleCoord b.1 T[t])
                (if b.1 == 2 then 4 else 1))} : Multiset ℕ))]
          rw [Finset.sum_comm, tokenItems_toMultiset]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          -- Group `t : Fin k` by `idx = tripleCoord b T[t]`.
          have him_b : Sel.image (fun t : Fin k ↦ tripleCoord b.1 T[t]) = Finset.range q := by
            rcases b with ⟨b, hb⟩
            interval_cases b
            · simpa using hSel0
            · simpa using hSel1
            · simpa using hSel2
          have hinj_b : Set.InjOn (fun t : Fin k ↦ tripleCoord b.1 T[t]) Sel :=
            Finset.injOn_of_card_image_eq (by rw [him_b, Finset.card_range, hSel_card])
          have hfiber_sum :
              (∑ t : Fin k,
                ({(if t ∈ Sel then packItem q k 15 0 (b.1 * q + tripleCoord b.1 T[t]) 2
                  else packItem q k 15 0 (b.1 * q + tripleCoord b.1 T[t])
                    (if b.1 == 2 then 4 else 1))} : Multiset ℕ)) =
              ∑ idx : Fin q, ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦
                  tripleCoord b.1 T[t] = idx.1),
                ({(if t ∈ Sel then packItem q k 15 0 (b.1 * q + idx.1) 2
                  else packItem q k 15 0 (b.1 * q + idx.1)
                    (if b.1 == 2 then 4 else 1))} : Multiset ℕ) := by
            have hpart : (Finset.univ : Finset (Fin k)) =
                Finset.univ.biUnion fun idx : Fin q ↦
                  Finset.univ.filter (fun t : Fin k ↦ tripleCoord b.1 T[t] = idx.1) := by
              ext t
              simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
              exact ⟨⟨tripleCoord b.1 T[t], hhb b.1 b.2 T[t] (List.getElem_mem t.2)⟩, rfl⟩
            conv_lhs => rw [hpart]
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
              rw [(Finset.mem_filter.mp ht).2]
            · intro idx₁ _ idx₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro t h1 h2
              exact hne (Fin.ext
                ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          rw [hfiber_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          let F := Finset.univ.filter (fun t : Fin k ↦ tripleCoord b.1 T[t] = idx.1)
          have hF_card : F.card = countCoord b.1 T idx.1 := by
            change (Finset.univ.filter (fun t : Fin k ↦ tripleCoord b.1 T[t] = idx.1)).card =
              T.countP fun tr ↦ tripleCoord b.1 tr == idx.1
            have hcnt_fin : ∀ l : List (ℕ × ℕ × ℕ),
                (Finset.univ.filter (fun t : Fin l.length ↦ tripleCoord b.1 l[t] = idx.1)).card =
                l.countP fun tr ↦ tripleCoord b.1 tr == idx.1 := fun l ↦ by
              induction l with
              | nil => simp
              | cons hd tl ih =>
                rw [Finset.card_filter]
                dsimp only [List.length_cons]
                rw [Fin.sum_univ_succ]
                have h0 : (hd :: tl)[(0 : Fin (tl.length + 1))] = hd := rfl
                have hs : ∀ i : Fin tl.length, (hd :: tl)[i.succ] = tl[i] := fun _ ↦ rfl
                simp only [h0, hs, List.countP_cons]
                by_cases hhd : tripleCoord b.1 hd = idx.1
                · simp only [hhd, beq_self_eq_true, ↓reduceIte]
                  rw [← Finset.card_filter, ih]; omega
                · have hb : (tripleCoord b.1 hd == idx.1) = false := beq_false_of_ne hhd
                  simp only [hhd, hb, Bool.false_eq_true, ↓reduceIte, zero_add]
                  rw [← Finset.card_filter, ih]; omega
            exact hcnt_fin T
          -- Exactly one `t₀ ∈ F` belongs to `Sel`!
          have hex : ∃ t₀ ∈ Sel, tripleCoord b.1 T[t₀] = idx.1 := by
            have : idx.1 ∈ Sel.image (fun t : Fin k ↦ tripleCoord b.1 T[t]) := by
              rw [him_b]; exact Finset.mem_range.mpr idx.2
            exact Finset.mem_image.mp this
          rcases hex with ⟨t₀, ht₀Sel, ht₀_eq⟩
          have ht₀F : t₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀_eq⟩
          have hF_split := Finset.add_sum_erase F
            (fun t : Fin k ↦ ({(if t ∈ Sel then packItem q k 15 0 (b.1 * q + idx.1) 2
              else packItem q k 15 0 (b.1 * q + idx.1) (if b.1 == 2 then 4 else 1))} : Multiset ℕ))
            ht₀F
          rw [← hF_split]
          simp only [ht₀Sel, ↓reduceIte]
          congr 1
          have herase : ∀ t ∈ F.erase t₀, t ∉ Sel := fun t ht htSel ↦ by
            have hne := (Finset.mem_erase.mp ht).1
            have hteq := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
            exact hne (hinj_b htSel ht₀Sel (hteq.trans ht₀_eq.symm))
          have hsum_er :
              (∑ t ∈ F.erase t₀,
                ({(if t ∈ Sel then packItem q k 15 0 (b.1 * q + idx.1) 2
                  else packItem q k 15 0 (b.1 * q + idx.1)
                    (if b.1 == 2 then 4 else 1))} : Multiset ℕ)) =
              ∑ _t ∈ F.erase t₀,
                ({packItem q k 15 0 (b.1 * q + idx.1) (if b.1 == 2 then 4 else 1)} : Multiset ℕ) :=
            Finset.sum_congr rfl fun t ht ↦ by simp only [herase t ht, ↓reduceIte]
          rw [hsum_er, Finset.sum_const, Multiset.nsmul_singleton,
            Finset.card_erase_of_mem ht₀F, hF_card]
      · -- Every bag `S m` has cardinality `3` and sum `targetB q k`.
        have hm_lt : m.1 < 3 * k := m.2
        let t : Fin k := ⟨m.1 / 3, by omega⟩
        let b : Fin 3 := ⟨m.1 % 3, by omega⟩
        have htr_lt : tripleCoord b.1 T[t] < q := hhb b.1 b.2 T[t] (List.getElem_mem t.2)
        have hbq_lt : b.1 * q + tripleCoord b.1 T[t] < 3 * q := by nlinarith [b.2, htr_lt]
        have hS_def : S m =
            if t ∈ Sel then
              { packItem q k 10 t.1 0 b.1, sockVal' t b,
                packItem q k 15 0 (b.1 * q + tripleCoord b.1 T[t]) 2 }
            else
              { packItem q k 10 t.1 0 ((b.1 + 1) % 3), sockVal' t b,
                packItem q k 15 0 (b.1 * q + tripleCoord b.1 T[t])
                  (if b.1 == 2 then 4 else 1) } := rfl
        rw [hS_def]
        by_cases htSel : t ∈ Sel
        · simp only [htSel, ↓reduceIte]
          constructor
          · simp [Multiset.insert_eq_cons]
          · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
              sockVal', sockVal]
            rw [← add_assoc]
            exact packItem_add3_eq_targetB rfl (by omega) (by omega) (by omega)
        · simp only [htSel, ↓reduceIte]
          constructor
          · simp [Multiset.insert_eq_cons]
          · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
              sockVal', sockVal]
            rw [← add_assoc]
            refine packItem_add3_eq_targetB rfl (by omega) (by omega) ?_
            have hb3 : b.1 < 3 := b.2
            generalize b.1 = bn at hb3 ⊢
            interval_cases bn <;> decide

/-- **Correctness of the reduction `ThreeDM → ThreePartition`.** -/
theorem threeDMToThreePartition_mem_iff (x : ThreeDMInstance) :
    threeDMToThreePartition x ∈ ThreePartition ↔ x ∈ ThreeDM := by
  by_cases hpre : threeDMPreCheck x = true
  · have hvalid := threeDMToThreePartition_isValid hpre
    rw [mem_ThreePartition_iff, and_iff_right hvalid]
    exact ⟨threeDMToThreePartition_mp x hpre, threeDMToThreePartition_mpr x hpre⟩
  · -- When `threeDMPreCheck x = false`, neither side holds!
    have hpre_f : threeDMPreCheck x = false := Bool.eq_false_iff.mpr hpre
    rw [threeDMToThreePartition_of_preCheck_false hpre_f]
    refine iff_of_false noThreePartitionInstance_not_mem ?_
    intro hx
    apply hpre
    rw [threeDMPreCheck_iff]
    rcases mem_ThreeDM_iff.mp hx with ⟨hq, htri, S, hScard, hS0, hS1, hS2⟩
    have hqk : x.q ≤ x.triples.length := by
      calc x.q = S.card := hScard.symm
        _ ≤ (Finset.univ : Finset (Fin x.triples.length)).card := Finset.card_le_univ S
        _ = x.triples.length := by simp
    refine ⟨hq, hqk, htri, fun idx hidx ↦ ?_⟩
    have hpos_coord : ∀ b < 3,
        S.image (fun i : Fin x.triples.length ↦ tripleCoord b x.triples[i]) = Finset.range x.q →
        0 < countCoord b x.triples idx := by
      intro b _ him
      have : idx ∈ S.image (fun i : Fin x.triples.length ↦ tripleCoord b x.triples[i]) := by
        rw [him]; exact Finset.mem_range.mpr hidx
      rcases Finset.mem_image.mp this with ⟨i, _, hi⟩
      exact countCoord_pos_iff.mpr ⟨x.triples[i], List.getElem_mem i.2, hi⟩
    exact ⟨hpos_coord 0 (by omega) (by simpa using hS0),
           hpos_coord 1 (by omega) (by simpa using hS1),
           hpos_coord 2 (by omega) (by simpa using hS2)⟩

/-- Polynomial-time many-one reduction from unary `ThreeDM` to unary `ThreePartition`. -/
theorem polyTimeReducible_threeDM_threePartition :
    PolyTimeReducible encThreeDMUnary encThreePartitionUnary ThreeDM ThreePartition :=
  ⟨threeDMToThreePartition, computableInPolyTime_threeDMToThreePartition,
    fun x ↦ (threeDMToThreePartition_mem_iff x).symm⟩

/-- **Strong NP-hardness of Problem `3-PARTITION`** (Garey & Johnson 1979; `main.tex:938-939`):
`ThreePartition` under unary encoding `encThreePartitionUnary` is `NP`-hard. -/
theorem threePartition_unary_npHard : NPHard encThreePartitionUnary ThreePartition :=
  threeDM_unary_npHard.trans polyTimeReducible_threeDM_threePartition

end Papers.arxiv_2209_12869
