module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyou Li, Sicheng Zhao, "Combinatorial
   meaning of the number of the even parts in a partition of $n$ into distinct parts",
   arXiv:2207.03661, https://arxiv.org/abs/2207.03661. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.arxiv_2207_03661.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# Section 2: Counting Proof of Theorems 1.5 and 1.6 (`arXiv:2207.03661`)

This module formalizes Section 2 of:

- **Title**: *Combinatorial meaning of the number of the even parts in a partition of $n$ into
  distinct parts*
- **Authors**: Jiyou Li, Sicheng Zhao
- **Source**: `arXiv:2207.03661` (2022)

All proofs run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using the
bijective Euler--Glaisher identity from `PaperLib.Combinatorics.Enumerative.GlaisherBijection`.

## Main declarations

- `Papers.arxiv_2207_03661.distinctAvoidCountInt_eq_sub`,
  `Papers.arxiv_2207_03661.distinctAvoidCount_eq_sum`,
  `Papers.arxiv_2207_03661.distinctAvoidCountInt_eq_sum`,
  `Papers.arxiv_2207_03661.distinctAvoidCountInt_eq_finsum`: Lemma 2.1 expressing
  $N_{\hat{m}}(n)$ as an alternating sum of $N(n - im)$.
- `Papers.arxiv_2207_03661.bPrimeOdd_eq_sum`, `Papers.arxiv_2207_03661.bPrimeEven_eq_sum`,
  `Papers.arxiv_2207_03661.cOdd_eq_sum`, `Papers.arxiv_2207_03661.cEven_eq_sum`: Section 2
  sum decompositions in terms of $N$ and $N_{\hat{m}}$.
- `Papers.arxiv_2207_03661.sum_Icc_neg_one_pow_sub`,
  `Papers.arxiv_2207_03661.bPrimeOdd_eq_cOdd_counting`,
  `Papers.arxiv_2207_03661.bPrimeEven_eq_cEven_counting`,
  `Papers.arxiv_2207_03661.evenPartsInDistincts_eq_sum_avoid`,
  `Papers.arxiv_2207_03661.evenPartsInDistincts_eq_bPrimeDiff_counting`,
  `Papers.arxiv_2207_03661.bPrimeDiff_eq_cDiff_counting`: Section 2 reindexing identities.
- `Papers.arxiv_2207_03661.theorem_1_5_counting`,
  `Papers.arxiv_2207_03661.theorem_1_6_counting`: Section 2 proofs of Theorems 1.5 and 1.6.

## Source correspondence

- `main.tex:219-224`: `distinctAvoidCountInt_eq_sub`, `distinctAvoidCount_eq_sum`,
  `distinctAvoidCountInt_eq_sum`, `distinctAvoidCountInt_eq_finsum`.
- `main.tex:282-298`: `bPrimeOdd_eq_sum`, `bPrimeEven_eq_sum`, `cOdd_eq_sum`, `cEven_eq_sum`.
- `main.tex:300-319`: `sum_Icc_neg_one_pow_sub`, `bPrimeOdd_eq_cOdd_counting`,
  `bPrimeEven_eq_cEven_counting`, `evenPartsInDistincts_eq_sum_avoid`,
  `evenPartsInDistincts_eq_bPrimeDiff_counting`, `bPrimeDiff_eq_cDiff_counting`.
- `main.tex:184-205, 268-319`: `theorem_1_5_counting`, `theorem_1_6_counting`,
  `bOdd_eq_cOdd_of_even_counting`, `bOdd_eq_cEven_of_odd_counting`,
  `bEven_eq_cEven_of_even_counting`, `bEven_eq_cOdd_of_odd_counting`.

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2207_03661

open scoped Finset

/-! ### Lemma 2.1: Recurrence and Alternating Sum for `N_{\hat{m}}(n)` -/

private theorem card_distincts_mem_eq (n m : ℕ) (hm : 0 < m) :
    #((Nat.Partition.distincts n).filter (fun p ↦ m ∈ p.parts)) =
      distinctAvoidCountInt ((n : ℤ) - (m : ℕ)) m := by
  by_cases hmn : m ≤ n
  · have hsub : (n : ℤ) - (m : ℕ) = ((n - m : ℕ) : ℤ) := by omega
    rw [hsub, distinctAvoidCountInt_ofNat, distinctAvoidCount_def]
    let e : {p : n.Partition // p ∈ (Nat.Partition.distincts n).filter (fun p ↦ m ∈ p.parts)} ≃
        {q : (n - m).Partition // q ∈ distinctAvoids (n - m) m} :=
      { toFun p :=
          ⟨{ parts := p.1.parts.erase m
             parts_pos := fun hx ↦ p.1.parts_pos (p.1.parts.erase_subset m hx)
             parts_sum := by
               have hmem : m ∈ p.1.parts := (Finset.mem_filter.mp p.2).2
               have hs : m + (p.1.parts.erase m).sum = n := by
                 simpa [p.1.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hmem)
               omega },
           by
             have hp := Finset.mem_filter.mp p.2
             have hnd : p.1.parts.Nodup := by simpa [Nat.Partition.distincts] using hp.1
             have hnot : m ∉ p.1.parts.erase m := by
               intro hc
               have hpos : 0 < (p.1.parts.erase m).count m := Multiset.count_pos.mpr hc
               have hle : p.1.parts.count m ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd m
               rw [Multiset.count_erase_self] at hpos
               omega
             rw [mem_distinctAvoids]
             exact ⟨by simpa [Nat.Partition.distincts] using hnd.erase m, hnot⟩⟩
        invFun q :=
          ⟨{ parts := m ::ₘ q.1.parts
             parts_pos := fun {x} hx ↦ by
               rcases Multiset.mem_cons.mp hx with rfl | hx
               · exact hm
               · exact q.1.parts_pos hx
             parts_sum := by simp only [Multiset.sum_cons, q.1.parts_sum]; omega },
           by
             have hq := mem_distinctAvoids.mp q.2
             have hnd : q.1.parts.Nodup := by simpa [Nat.Partition.distincts] using hq.1
             rw [Finset.mem_filter]
             refine ⟨?_, Multiset.mem_cons_self m _⟩
             simpa [Nat.Partition.distincts] using Multiset.nodup_cons.mpr ⟨hq.2, hnd⟩⟩
        left_inv p := by
          ext1; apply Nat.Partition.ext; exact Multiset.cons_erase (Finset.mem_filter.mp p.2).2
        right_inv q := by
          ext1; apply Nat.Partition.ext; exact Multiset.erase_cons_head m q.1.parts }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  · have hneg : (n : ℤ) - (m : ℕ) < 0 := by omega
    rw [distinctAvoidCountInt_of_neg hneg]
    have hempty : (Nat.Partition.distincts n).filter (fun p ↦ m ∈ p.parts) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hmem
      exact hmn (p.le_of_mem_parts hmem)
    rw [hempty, Finset.card_empty]

/-- Subtraction recurrence `N_{\hat{m}}(n) = N(n) - N_{\hat{m}}(n - m)` for all `n : ℤ` and
`m > 0`. -/
theorem distinctAvoidCountInt_eq_sub (n : ℤ) (m : ℕ) (hm : 0 < m) :
    (distinctAvoidCountInt n m : ℤ) =
      (distinctCountInt n : ℤ) - (distinctAvoidCountInt (n - m) m : ℤ) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [distinctAvoidCountInt_ofNat, distinctCountInt_ofNat]
    have hsplit :
        #((Nat.Partition.distincts k).filter (fun p ↦ m ∈ p.parts)) +
          #((Nat.Partition.distincts k).filter (fun p ↦ m ∉ p.parts)) =
            #(Nat.Partition.distincts k) :=
      Finset.card_filter_add_card_filter_not (s := Nat.Partition.distincts k)
        (fun p ↦ m ∈ p.parts)
    have hmem := card_distincts_mem_eq k m hm
    have hnot :
        #((Nat.Partition.distincts k).filter (fun p ↦ m ∉ p.parts)) = distinctAvoidCount k m := by
      rw [distinctAvoidCount_def, distinctAvoids_def]
    rw [hmem, hnot, ← distinctCount_def] at hsplit
    omega
  · have hn' : n < 0 := lt_of_not_ge hn
    have hnm : n - m < 0 := by omega
    rw [distinctAvoidCountInt_of_neg hn', distinctCountInt_of_neg hn',
      distinctAvoidCountInt_of_neg hnm]
    norm_num

/-- Finite-range alternating sum formula
`N_{\hat{m}}(n) = ∑ i < n.toNat / m + 1, (-1)^i * N(n - i * m)` for integer-indexed `n` and
`m > 0`. -/
theorem distinctAvoidCountInt_eq_sum (n : ℤ) (m : ℕ) (hm : 0 < m) :
    (distinctAvoidCountInt n m : ℤ) =
      ∑ i ∈ Finset.range (n.toNat / m + 1),
        (-1 : ℤ) ^ i * (distinctCountInt (n - i * m) : ℤ) := by
  have aux : ∀ k : ℕ, ∀ z : ℤ, z.toNat = k →
      (distinctAvoidCountInt z m : ℤ) =
        ∑ i ∈ Finset.range (z.toNat / m + 1),
          (-1 : ℤ) ^ i * (distinctCountInt (z - i * m) : ℤ) := by
    intro k
    induction k using Nat.strongRecOn with | ind k ih =>
    intro z _
    by_cases hzneg : z < 0
    · have hto : z.toNat = 0 := Int.toNat_of_nonpos hzneg.le
      rw [distinctAvoidCountInt_of_neg hzneg, hto, Nat.zero_div, zero_add, Finset.sum_range_one,
        pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero, distinctCountInt_of_neg hzneg,
        Nat.cast_zero]
    · have hz0 : 0 ≤ z := not_lt.mp hzneg
      by_cases hlt : z.toNat < m
      · have hsubneg : z - m < 0 := by omega
        have hdiv : z.toNat / m = 0 := Nat.div_eq_of_lt hlt
        rw [distinctAvoidCountInt_eq_sub z m hm, distinctAvoidCountInt_of_neg hsubneg,
          Nat.cast_zero, sub_zero, hdiv, zero_add, Finset.sum_range_one, pow_zero, one_mul,
          Nat.cast_zero, zero_mul, sub_zero]
      · have hmle : m ≤ z.toNat := not_lt.mp hlt
        have hsub_to : (z - m).toNat = z.toNat - m := by omega
        have hlt_k : (z - m).toNat < k := by omega
        have hdiv : z.toNat / m = (z - m).toNat / m + 1 := by
          rw [hsub_to]
          exact Nat.div_eq_sub_div hm hmle
        have hih := ih (z - m).toNat hlt_k (z - m) rfl
        rw [distinctAvoidCountInt_eq_sub z m hm, hih]
        conv_rhs => rw [hdiv, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero]
        rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have harg : (z - (m : ℤ)) - (i : ℤ) * (m : ℤ) = z - ((i + 1 : ℕ) : ℤ) * (m : ℤ) := by
          push_cast
          ring
        rw [harg, pow_succ', neg_one_mul, neg_mul]
  exact aux n.toNat n rfl

/-- Alternating sum formula `N_{\hat{m}}(n) = ∑ i < n / m + 1, (-1)^i * N(n - i * m)` for `n : ℕ`
and `m > 0`. -/
theorem distinctAvoidCount_eq_sum (n m : ℕ) (hm : 0 < m) :
    (distinctAvoidCount n m : ℤ) =
      ∑ i ∈ Finset.range (n / m + 1), (-1 : ℤ) ^ i * (distinctCount (n - i * m) : ℤ) := by
  have h := distinctAvoidCountInt_eq_sum (n : ℤ) m hm
  rw [distinctAvoidCountInt_ofNat, Int.toNat_natCast] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n / m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have him : i * m ≤ n := le_trans (Nat.mul_le_mul_right m hi_le) (Nat.div_mul_le_self n m)
  have hsub : (n : ℤ) - (i : ℤ) * (m : ℤ) = ((n - i * m : ℕ) : ℤ) := by
    rw [← Nat.cast_mul]; omega
  rw [hsub, distinctCountInt_ofNat]

private theorem distinctCountInt_sub_mul_eq_zero {n : ℤ} {m i : ℕ} (hm : 0 < m)
    (hi : n.toNat / m + 1 ≤ i) :
    distinctCountInt (n - i * m) = 0 := by
  have hlt : n.toNat < (n.toNat / m + 1) * m := by
    have hdiv := Nat.div_add_mod n.toNat m
    have hmod := Nat.mod_lt n.toNat hm
    nlinarith
  have him : n.toNat < i * m := lt_of_lt_of_le hlt (Nat.mul_le_mul_right m hi)
  have hneg : n - (i : ℤ) * (m : ℤ) < 0 := by rw [← Nat.cast_mul]; omega
  exact distinctCountInt_of_neg hneg

private theorem distinctAvoidCountInt_eq_sum_of_le (n : ℤ) (m B : ℕ) (hm : 0 < m)
    (hB : n.toNat / m + 1 ≤ B) :
    (distinctAvoidCountInt n m : ℤ) =
      ∑ i ∈ Finset.range B, (-1 : ℤ) ^ i * (distinctCountInt (n - i * m) : ℤ) := by
  rw [distinctAvoidCountInt_eq_sum n m hm]
  refine Finset.sum_subset (Finset.range_mono hB) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [distinctCountInt_sub_mul_eq_zero hm hi, Nat.cast_zero, mul_zero]

/-- Infinite-index `finsum` alternating sum formula
`N_{\hat{m}}(n) = ∑ᶠ i : ℕ, (-1)^i * N(n - i * m)` for `n : ℤ` and `m > 0`. -/
theorem distinctAvoidCountInt_eq_finsum (n : ℤ) (m : ℕ) (hm : 0 < m) :
    (distinctAvoidCountInt n m : ℤ) =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (distinctCountInt (n - i * m) : ℤ) := by
  rw [distinctAvoidCountInt_eq_sum n m hm]
  symm
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hle
  rw [not_lt] at hle
  rw [Function.mem_support, distinctCountInt_sub_mul_eq_zero hm hle] at hi
  simp at hi

/-! ### Section 2 Sum Formulas in Terms of `N` and `N_{\hat{m}}` -/

private theorem count_mul_le_sum (s : Multiset ℕ) (x : ℕ) : s.count x * x ≤ s.sum := by
  have hle : Multiset.replicate (s.count x) x ≤ s := by
    rw [Multiset.le_iff_count]
    intro y
    rw [Multiset.count_replicate]
    split_ifs with h
    · subst h; exact le_rfl
    · exact Nat.zero_le _
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have hsum := congrArg Multiset.sum ht
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
  omega

private theorem sum_filter_ne_eq (s : Multiset ℕ) (x : ℕ) :
    (s.filter (· ≠ x)).sum + s.count x * x = s.sum := by
  have hfilt : s.filter (· = x) = Multiset.replicate (s.count x) x := by
    ext y
    rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases h : y = x
    · subst h; simp
    · simp [h, Ne.symm h]
  have h := congrArg Multiset.sum (Multiset.filter_add_not (· = x) s)
  rw [Multiset.sum_add, hfilt, Multiset.sum_replicate, smul_eq_mul] at h
  change s.count x * x + (s.filter (· ≠ x)).sum = s.sum at h
  omega

private theorem multiset_replicate_filter_left_inv {a m : ℕ} {s : Multiset ℕ}
    (hc : s.count a = m) : Multiset.replicate m a + s.filter (· ≠ a) = s := by
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases hx : x = a
  · subst hx; simp [hc]
  · simp [hx, Ne.symm hx]

private theorem multiset_replicate_filter_right_inv {a m : ℕ} {s : Multiset ℕ}
    (ha : a ∉ s) : (Multiset.replicate m a + s).filter (· ≠ a) = s := by
  ext x
  rw [Multiset.count_filter, Multiset.count_add, Multiset.count_replicate]
  by_cases hx : x = a
  · subst hx; simp [Multiset.count_eq_zero.mpr ha]
  · simp [hx, Ne.symm hx]

private def fiberEvenPart (n m k : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    HasUniqueEvenPart p ∧ uniqueEvenPart p = 2 * k ∧ p.parts.count (2 * k) = m

private theorem card_fiberEvenPart (n m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    #(fiberEvenPart n m k) = distinctCountInt ((n : ℤ) - (m * (2 * k) : ℕ)) := by
  by_cases hle : m * (2 * k) ≤ n
  · have hsub : (n : ℤ) - (m * (2 * k) : ℕ) = ((n - m * (2 * k) : ℕ) : ℤ) := by omega
    rw [hsub, distinctCountInt_ofNat, distinctCount_def,
      ← Nat.Partition.card_odds_eq_card_distincts_bijective]
    let e : {p : n.Partition // p ∈ fiberEvenPart n m k} ≃
        {q : (n - m * (2 * k)).Partition // q ∈ Nat.Partition.odds (n - m * (2 * k))} :=
      { toFun p :=
          ⟨{ parts := p.1.parts.filter (· ≠ 2 * k)
             parts_pos := fun hx ↦ p.1.parts_pos (Multiset.mem_of_mem_filter hx)
             parts_sum := by
               have hp := (Finset.mem_filter.mp p.2).2
               have hsum := sum_filter_ne_eq p.1.parts (2 * k)
               rw [hp.2.2, p.1.parts_sum] at hsum
               omega },
           by
             have hp := (Finset.mem_filter.mp p.2).2
             simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
               Finset.mem_univ, true_and]
             intro x hx hxe
             rw [Multiset.mem_filter] at hx
             exact hx.2 (hp.2.1 ▸ eq_uniqueEvenPart_of_mem_of_even hp.1 hx.1 hxe)⟩
        invFun q :=
          let p : n.Partition :=
            { parts := Multiset.replicate m (2 * k) + q.1.parts
              parts_pos := fun {x} hx ↦ by
                rcases Multiset.mem_add.mp hx with hx | hx
                · rw [(Multiset.mem_replicate.mp hx).2]; omega
                · exact q.1.parts_pos hx
              parts_sum := by
                rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.1.parts_sum]
                omega }
          ⟨p, by
             have hq : ∀ x ∈ q.1.parts, ¬ Even x := by
               simpa [Nat.Partition.odds, Nat.Partition.restricted] using q.2
             have hnot2k : 2 * k ∉ q.1.parts := fun hc ↦ hq (2 * k) hc (even_two_mul k)
             have hmem2k : 2 * k ∈ p.parts :=
               Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
             have huniq : ∀ x ∈ p.parts, Even x → x = 2 * k := by
               intro x hx hxe
               rcases Multiset.mem_add.mp hx with hx | hx
               · exact (Multiset.mem_replicate.mp hx).2
               · exact absurd hxe (hq x hx)
             have hhas : HasUniqueEvenPart p :=
               hasUniqueEvenPart_iff_exists.mpr ⟨2 * k, hmem2k, even_two_mul k, huniq⟩
             have huep : uniqueEvenPart p = 2 * k :=
               uniqueEvenPart_eq_of hmem2k (even_two_mul k) huniq
             have hcnt : p.parts.count (2 * k) = m := by
               change (Multiset.replicate m (2 * k) + q.1.parts).count (2 * k) = m
               rw [Multiset.count_add, Multiset.count_replicate_self,
                 Multiset.count_eq_zero.mpr hnot2k, add_zero]
             rw [fiberEvenPart, Finset.mem_filter]
             exact ⟨Finset.mem_univ _, hhas, huep, hcnt⟩⟩
        left_inv p := by
          ext1; apply Nat.Partition.ext
          exact multiset_replicate_filter_left_inv (Finset.mem_filter.mp p.2).2.2.2
        right_inv q := by
          ext1; apply Nat.Partition.ext
          have hq : ∀ x ∈ q.1.parts, ¬ Even x := by
            simpa [Nat.Partition.odds, Nat.Partition.restricted] using q.2
          exact multiset_replicate_filter_right_inv fun hc ↦ hq (2 * k) hc (even_two_mul k) }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  · have hneg : (n : ℤ) - (m * (2 * k) : ℕ) < 0 := by omega
    rw [distinctCountInt_of_neg hneg]
    have hempty : fiberEvenPart n m k = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        simp only [fiberEvenPart, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hmul := count_mul_le_sum p.parts (2 * k)
        rw [hp.2.2, p.parts_sum] at hmul
        omega
    rw [hempty, Finset.card_empty]

private theorem card_biUnion_fiberEvenPart (n : ℕ) (S : Finset n.Partition) (f : ℕ → ℕ)
    (hf_pos : ∀ s, 1 ≤ s → 1 ≤ f s)
    (hf_inj : ∀ s₁ s₂, 1 ≤ s₁ → 1 ≤ s₂ → f s₁ = f s₂ → s₁ = s₂)
    (hS : S = (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).biUnion fun x ↦ fiberEvenPart n (f x.1) x.2) :
    #S = ∑ s ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
      distinctCountInt ((n : ℤ) - (f s * (2 * k) : ℕ)) := by
  rw [hS, Finset.card_biUnion]
  · rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_product.mp hx
    exact card_fiberEvenPart n (f x.1) x.2
      (hf_pos x.1 (Finset.mem_Icc.mp hx'.1).1) (Finset.mem_Icc.mp hx'.2).1
  · intro x hx y hy hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpx hpy
    simp only [fiberEvenPart, Finset.mem_filter, Finset.mem_univ, true_and] at hpx hpy
    have hk : x.2 = y.2 := by have : 2 * x.2 = 2 * y.2 := hpx.2.1.symm.trans hpy.2.1; omega
    have hxs : 1 ≤ x.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hx).1).1
    have hys : 1 ≤ y.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hy).1).1
    have hs : x.1 = y.1 := hf_inj x.1 y.1 hxs hys (by rw [← hpx.2.2, hk, hpy.2.2])
    exact hne (Prod.ext hs hk)

/-- Sum decomposition `b_o'(n) = ∑ s ∈ [1, n], ∑ k ∈ [1, n], N(n - (2s - 1) · 2k)`. -/
theorem bPrimeOdd_eq_sum (n : ℕ) :
    bPrimeOdd n =
      ∑ s ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        distinctCountInt ((n : ℤ) - ((2 * s - 1 : ℕ) * (2 * k) : ℕ)) := by
  rw [bPrimeOdd_def]
  refine card_biUnion_fiberEvenPart n (uniqueEvenOddMult n) (fun s ↦ 2 * s - 1)
    (fun s hs ↦ by omega) (fun s₁ s₂ _ _ h ↦ by omega) ?_
  ext p
  simp only [mem_uniqueEvenOddMult_iff_exists, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_Icc, fiberEvenPart, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, heeven, hodd, huniq⟩
    obtain ⟨k, hk_eq⟩ := heeven
    have he2 : e = 2 * k := by omega
    subst he2
    have hk1 : 1 ≤ k := by have := p.parts_pos he; omega
    have hle : 2 * k ≤ n := p.le_of_mem_parts he
    obtain ⟨t, ht⟩ := hodd
    let s := t + 1
    have hcnt : p.parts.count (2 * k) = 2 * s - 1 := by omega
    have hmul : (2 * s - 1) * (2 * k) ≤ n := by
      have hm := count_mul_le_sum p.parts (2 * k); rw [hcnt, p.parts_sum] at hm; exact hm
    have hs_le_prod : s ≤ (2 * s - 1) * (2 * k) :=
      le_trans (by omega : s ≤ 2 * s - 1) (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨(s, k), ⟨⟨by omega, le_trans hs_le_prod hmul⟩, ⟨hk1, by omega⟩⟩,
      hasUniqueEvenPart_iff_exists.mpr ⟨2 * k, he, even_two_mul k, huniq⟩,
      uniqueEvenPart_eq_of he (even_two_mul k) huniq, hcnt⟩
  · rintro ⟨⟨s, k⟩, ⟨⟨hs1, _⟩, ⟨_, _⟩⟩, hp, huep, hcnt⟩
    refine ⟨2 * k, huep ▸ uniqueEvenPart_mem_parts hp, even_two_mul k,
      ⟨s - 1, by rw [hcnt]; omega⟩, fun x hx hxe ↦ ?_⟩
    rw [← huep]
    exact eq_uniqueEvenPart_of_mem_of_even hp hx hxe

/-- Sum decomposition `b_e'(n) = ∑ s ∈ [1, n], ∑ k ∈ [1, n], N(n - 2s · 2k)`. -/
theorem bPrimeEven_eq_sum (n : ℕ) :
    bPrimeEven n =
      ∑ s ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        distinctCountInt ((n : ℤ) - ((2 * s) * (2 * k) : ℕ)) := by
  rw [bPrimeEven_def]
  refine card_biUnion_fiberEvenPart n (uniqueEvenEvenMult n) (fun s ↦ 2 * s)
    (fun s hs ↦ by omega) (fun s₁ s₂ _ _ h ↦ by omega) ?_
  ext p
  simp only [mem_uniqueEvenEvenMult_iff_exists, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_Icc, fiberEvenPart, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, heeven, hcnt_even, huniq⟩
    obtain ⟨k, hk_eq⟩ := heeven
    have he2 : e = 2 * k := by omega
    subst he2
    have hk1 : 1 ≤ k := by have := p.parts_pos he; omega
    have hcnt_pos : 0 < p.parts.count (2 * k) := Multiset.count_pos.mpr he
    obtain ⟨s, hs⟩ := hcnt_even
    have hcnt : p.parts.count (2 * k) = 2 * s := by omega
    have hmul : (2 * s) * (2 * k) ≤ n := by
      have hm := count_mul_le_sum p.parts (2 * k); rw [hcnt, p.parts_sum] at hm; exact hm
    have hs_le_prod : s ≤ (2 * s) * (2 * k) :=
      le_trans (by omega : s ≤ 2 * s) (Nat.le_mul_of_pos_right _ (by omega))
    have hk_le_prod : k ≤ (2 * s) * (2 * k) :=
      le_trans (by omega : k ≤ 2 * k) (Nat.le_mul_of_pos_left _ (by omega))
    refine ⟨(s, k), ⟨⟨by omega, le_trans hs_le_prod hmul⟩, ⟨hk1, le_trans hk_le_prod hmul⟩⟩,
      hasUniqueEvenPart_iff_exists.mpr ⟨2 * k, he, even_two_mul k, huniq⟩,
      uniqueEvenPart_eq_of he (even_two_mul k) huniq, hcnt⟩
  · rintro ⟨⟨s, k⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, hp, huep, hcnt⟩
    refine ⟨2 * k, huep ▸ uniqueEvenPart_mem_parts hp, even_two_mul k,
      by rw [hcnt]; exact even_two_mul s, fun x hx hxe ↦ ?_⟩
    rw [← huep]
    exact eq_uniqueEvenPart_of_mem_of_even hp hx hxe

private def fiberRepeatedPart (n t r : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    HasUniqueRepeatedPart p ∧ uniqueRepeatedPart p = r ∧ p.parts.count r = t

private theorem card_fiberRepeatedPart (n t r : ℕ) (ht : 2 ≤ t) (hr : 1 ≤ r) :
    #(fiberRepeatedPart n t r) = distinctAvoidCountInt ((n : ℤ) - (t * r : ℕ)) r := by
  by_cases hle : t * r ≤ n
  · have hsub : (n : ℤ) - (t * r : ℕ) = ((n - t * r : ℕ) : ℤ) := by omega
    rw [hsub, distinctAvoidCountInt_ofNat, distinctAvoidCount_def]
    let e : {p : n.Partition // p ∈ fiberRepeatedPart n t r} ≃
        {q : (n - t * r).Partition // q ∈ distinctAvoids (n - t * r) r} :=
      { toFun p :=
          ⟨{ parts := p.1.parts.filter (· ≠ r)
             parts_pos := fun hx ↦ p.1.parts_pos (Multiset.mem_of_mem_filter hx)
             parts_sum := by
               have hp := (Finset.mem_filter.mp p.2).2
               have hsum := sum_filter_ne_eq p.1.parts r
               rw [hp.2.2, p.1.parts_sum] at hsum
               omega },
           by
             have hp := (Finset.mem_filter.mp p.2).2
             have hnd : (p.1.parts.filter (· ≠ r)).Nodup := by
               rw [Multiset.nodup_iff_count_le_one]
               intro y
               rw [Multiset.count_filter]
               split_ifs with hy
               · by_contra hgt
                 rw [not_le] at hgt
                 exact hy ((eq_uniqueRepeatedPart_of_two_le_count hp.1 hgt).trans hp.2.1)
               · exact Nat.zero_le 1
             have hnot : r ∉ p.1.parts.filter (· ≠ r) := by simp
             rw [mem_distinctAvoids]
             exact ⟨by simpa [Nat.Partition.distincts] using hnd, hnot⟩⟩
        invFun q :=
          let p : n.Partition :=
            { parts := Multiset.replicate t r + q.1.parts
              parts_pos := fun {x} hx ↦ by
                rcases Multiset.mem_add.mp hx with hx | hx
                · rw [(Multiset.mem_replicate.mp hx).2]; exact hr
                · exact q.1.parts_pos hx
              parts_sum := by
                rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.1.parts_sum]
                omega }
          ⟨p, by
             have hq := mem_distinctAvoids.mp q.2
             have hnd : q.1.parts.Nodup := by simpa [Nat.Partition.distincts] using hq.1
             have hmemr : r ∈ p.parts :=
               Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
             have hcnt : p.parts.count r = t := by
               change (Multiset.replicate t r + q.1.parts).count r = t
               rw [Multiset.count_add, Multiset.count_replicate_self,
                 Multiset.count_eq_zero.mpr hq.2, add_zero]
             have hr2 : 2 ≤ p.parts.count r := hcnt ▸ ht
             have huniq : ∀ y ∈ p.parts, 2 ≤ p.parts.count y → y = r := by
               intro y _ hy2
               by_contra hyr
               change 2 ≤ (Multiset.replicate t r + q.1.parts).count y at hy2
               rw [Multiset.count_add, Multiset.count_replicate,
                 ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hyr), zero_add] at hy2
               have hle1 := Multiset.nodup_iff_count_le_one.mp hnd y
               omega
             have hhas : HasUniqueRepeatedPart p :=
               hasUniqueRepeatedPart_iff_exists.mpr ⟨r, hmemr, hr2, huniq⟩
             have hurp : uniqueRepeatedPart p = r :=
               uniqueRepeatedPart_eq_of hmemr hr2 huniq
             rw [fiberRepeatedPart, Finset.mem_filter]
             exact ⟨Finset.mem_univ _, hhas, hurp, hcnt⟩⟩
        left_inv p := by
          ext1; apply Nat.Partition.ext
          exact multiset_replicate_filter_left_inv (Finset.mem_filter.mp p.2).2.2.2
        right_inv q := by
          ext1; apply Nat.Partition.ext
          exact multiset_replicate_filter_right_inv (mem_distinctAvoids.mp q.2).2 }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  · have hneg : (n : ℤ) - (t * r : ℕ) < 0 := by omega
    rw [distinctAvoidCountInt_of_neg hneg]
    have hempty : fiberRepeatedPart n t r = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        simp only [fiberRepeatedPart, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hmul := count_mul_le_sum p.parts r
        rw [hp.2.2, p.parts_sum] at hmul
        omega
    rw [hempty, Finset.card_empty]

private theorem card_biUnion_fiberRepeatedPart (n : ℕ) (S : Finset n.Partition) (g : ℕ → ℕ)
    (hg_pos : ∀ s, 1 ≤ s → 1 ≤ g s)
    (hg_inj : ∀ s₁ s₂, 1 ≤ s₁ → 1 ≤ s₂ → g s₁ = g s₂ → s₁ = s₂)
    (hS : S = (Finset.Icc 2 n ×ˢ Finset.Icc 1 n).biUnion fun x ↦
        fiberRepeatedPart n x.1 (g x.2)) :
    #S = ∑ t ∈ Finset.Icc 2 n, ∑ s ∈ Finset.Icc 1 n,
      distinctAvoidCountInt ((n : ℤ) - (t * g s : ℕ)) (g s) := by
  rw [hS, Finset.card_biUnion]
  · rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_product.mp hx
    exact card_fiberRepeatedPart n x.1 (g x.2)
      (Finset.mem_Icc.mp hx'.1).1 (hg_pos x.2 (Finset.mem_Icc.mp hx'.2).1)
  · intro x hx y hy hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpx hpy
    simp only [fiberRepeatedPart, Finset.mem_filter, Finset.mem_univ, true_and] at hpx hpy
    have hxs : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hx).2).1
    have hys : 1 ≤ y.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hy).2).1
    have hs : x.2 = y.2 := hg_inj x.2 y.2 hxs hys (hpx.2.1.symm.trans hpy.2.1)
    have ht : x.1 = y.1 := by rw [← hpx.2.2, hs, hpy.2.2]
    exact hne (Prod.ext ht hs)

/-- Sum decomposition `c_o(n) = ∑ t ∈ [2, n], ∑ s ∈ [1, n], N_{\widehat{2s-1}}(n - t · (2s - 1))`.
-/
theorem cOdd_eq_sum (n : ℕ) :
    cOdd n =
      ∑ t ∈ Finset.Icc 2 n, ∑ s ∈ Finset.Icc 1 n,
        distinctAvoidCountInt ((n : ℤ) - (t * (2 * s - 1) : ℕ)) (2 * s - 1) := by
  rw [cOdd_def]
  refine card_biUnion_fiberRepeatedPart n (uniqueRepeatedOdd n) (fun s ↦ 2 * s - 1)
    (fun s hs ↦ by omega) (fun s₁ s₂ _ _ h ↦ by omega) ?_
  ext p
  simp only [mem_uniqueRepeatedOdd_iff_exists, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_Icc, fiberRepeatedPart, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, hr2, hodd, huniq⟩
    obtain ⟨k, hk_eq⟩ := hodd
    let s := k + 1
    have hr_eq : r = 2 * s - 1 := by omega
    subst hr_eq
    let t := p.parts.count (2 * s - 1)
    have hmul : t * (2 * s - 1) ≤ n := by
      have hm := count_mul_le_sum p.parts (2 * s - 1); rw [p.parts_sum] at hm; exact hm
    have ht_le : t ≤ t * (2 * s - 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hs_le : s ≤ t * (2 * s - 1) :=
      le_trans (by omega : s ≤ 2 * s - 1) (Nat.le_mul_of_pos_left _ (by omega))
    refine ⟨(t, s), ⟨⟨hr2, le_trans ht_le hmul⟩, ⟨by omega, le_trans hs_le hmul⟩⟩,
      hasUniqueRepeatedPart_iff_exists.mpr ⟨2 * s - 1, hr, hr2, huniq⟩,
      uniqueRepeatedPart_eq_of hr hr2 huniq, rfl⟩
  · rintro ⟨⟨t, s⟩, ⟨⟨ht2, _⟩, ⟨hs1, _⟩⟩, hp, hurp, hcnt⟩
    refine ⟨2 * s - 1, hurp ▸ uniqueRepeatedPart_mem_parts hp, hcnt ▸ ht2,
      ⟨s - 1, by omega⟩, fun y _ hy2 ↦ ?_⟩
    rw [← hurp]
    exact eq_uniqueRepeatedPart_of_two_le_count hp hy2

/-- Sum decomposition `c_e(n) = ∑ t ∈ [2, n], ∑ s ∈ [1, n], N_{\widehat{2s}}(n - t · 2s)`. -/
theorem cEven_eq_sum (n : ℕ) :
    cEven n =
      ∑ t ∈ Finset.Icc 2 n, ∑ s ∈ Finset.Icc 1 n,
        distinctAvoidCountInt ((n : ℤ) - (t * (2 * s) : ℕ)) (2 * s) := by
  rw [cEven_def]
  refine card_biUnion_fiberRepeatedPart n (uniqueRepeatedEven n) (fun s ↦ 2 * s)
    (fun s hs ↦ by omega) (fun s₁ s₂ _ _ h ↦ by omega) ?_
  ext p
  simp only [mem_uniqueRepeatedEven_iff_exists, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_Icc, fiberRepeatedPart, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, hr2, heven, huniq⟩
    have hrpos : 0 < r := p.parts_pos hr
    obtain ⟨s, hs_eq⟩ := heven
    have hr_eq : r = 2 * s := by omega
    subst hr_eq
    let t := p.parts.count (2 * s)
    have hmul : t * (2 * s) ≤ n := by
      have hm := count_mul_le_sum p.parts (2 * s); rw [p.parts_sum] at hm; exact hm
    have ht_le : t ≤ t * (2 * s) := Nat.le_mul_of_pos_right _ (by omega)
    have hs_le : s ≤ t * (2 * s) :=
      le_trans (by omega : s ≤ 2 * s) (Nat.le_mul_of_pos_left _ (by omega))
    refine ⟨(t, s), ⟨⟨hr2, le_trans ht_le hmul⟩, ⟨by omega, le_trans hs_le hmul⟩⟩,
      hasUniqueRepeatedPart_iff_exists.mpr ⟨2 * s, hr, hr2, huniq⟩,
      uniqueRepeatedPart_eq_of hr hr2 huniq, rfl⟩
  · rintro ⟨⟨t, s⟩, ⟨⟨ht2, _⟩, ⟨_, _⟩⟩, hp, hurp, hcnt⟩
    refine ⟨2 * s, hurp ▸ uniqueRepeatedPart_mem_parts hp, hcnt ▸ ht2,
      even_two_mul s, fun y _ hy2 ↦ ?_⟩
    rw [← hurp]
    exact eq_uniqueRepeatedPart_of_two_le_count hp hy2

/-! ### Reindexing Proofs -/

/-- Alternating coefficient identity: for every `l : ℕ`,
`∑ t ∈ [2, l], (-1)^(l - t) = if 2 ≤ l ∧ Even l then 1 else 0`. -/
theorem sum_Icc_neg_one_pow_sub (l : ℕ) :
    ∑ t ∈ Finset.Icc 2 l, (-1 : ℤ) ^ (l - t) = if 2 ≤ l ∧ Even l then 1 else 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · have hrec :
          ∑ t ∈ Finset.Icc 2 (l + 1), (-1 : ℤ) ^ (l + 1 - t) =
            1 - ∑ t ∈ Finset.Icc 2 l, (-1 : ℤ) ^ (l - t) := by
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ l + 1), Nat.sub_self, pow_zero]
        have hneg :
            ∑ t ∈ Finset.Icc 2 l, (-1 : ℤ) ^ (l + 1 - t) =
              - ∑ t ∈ Finset.Icc 2 l, (-1 : ℤ) ^ (l - t) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have htl : t ≤ l := (Finset.mem_Icc.mp ht).2
          have hsub : l + 1 - t = l - t + 1 := by omega
          rw [hsub, pow_succ', neg_one_mul]
        rw [hneg]
        ring
      rw [hrec, ih]
      rcases Nat.eq_or_lt_of_le hl with rfl | hl2
      · simp
      · by_cases he : Even l <;>
          simp [show 2 ≤ l by omega, show 2 ≤ l + 1 by omega, he, Nat.even_add_one]

private theorem sum_Icc_avoid_eq_sum_even (n m : ℕ) (hm : 0 < m) :
    ∑ t ∈ Finset.Icc 2 n, (distinctAvoidCountInt ((n : ℤ) - (t * m : ℕ)) m : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, (distinctCountInt ((n : ℤ) - ((2 * k) * m : ℕ)) : ℤ) := by
  calc ∑ t ∈ Finset.Icc 2 n, (distinctAvoidCountInt ((n : ℤ) - (t * m : ℕ)) m : ℤ)
      = ∑ t ∈ Finset.Icc 2 n, ∑ i ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ i * (distinctCountInt ((n : ℤ) - ((t + i) * m : ℕ)) : ℤ) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hB : ((n : ℤ) - (t * m : ℕ)).toNat / m + 1 ≤ n + 1 := by
          have h1 : ((n : ℤ) - (t * m : ℕ)).toNat ≤ n := by omega
          exact Nat.succ_le_succ (le_trans (Nat.div_le_self _ _) h1)
        rw [distinctAvoidCountInt_eq_sum_of_le ((n : ℤ) - (t * m : ℕ)) m (n + 1) hm hB]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have harg : ((n : ℤ) - ((t * m : ℕ) : ℤ)) - (i : ℤ) * (m : ℤ) =
            (n : ℤ) - (((t + i) * m : ℕ) : ℤ) := by
          push_cast; ring
        rw [harg]
    _ = ∑ x ∈ (Finset.Icc 2 n ×ˢ Finset.range (n + 1)).filter (fun x ↦ x.1 + x.2 ≤ n),
          (-1 : ℤ) ^ x.2 * (distinctCountInt ((n : ℤ) - ((x.1 + x.2) * m : ℕ)) : ℤ) := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
        rw [Finset.mem_filter] at hnot
        have hx_gt : n < x.1 + x.2 := Nat.lt_of_not_le fun h ↦ hnot ⟨hx, h⟩
        have hmul : n < (x.1 + x.2) * m := lt_of_lt_of_le hx_gt (Nat.le_mul_of_pos_right _ hm)
        have hneg : (n : ℤ) - (((x.1 + x.2) * m : ℕ) : ℤ) < 0 := by omega
        rw [distinctCountInt_of_neg hneg, Nat.cast_zero, mul_zero]
    _ = ∑ y ∈ (Finset.Icc 2 n).sigma (fun l ↦ Finset.Icc 2 l),
          (-1 : ℤ) ^ (y.1 - y.2) * (distinctCountInt ((n : ℤ) - (y.1 * m : ℕ)) : ℤ) := by
        refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.1⟩) (fun y ↦ (y.2, y.1 - y.2))
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_range] at hx
          simp only [Finset.mem_sigma, Finset.mem_Icc]; omega
        · intro y hy
          rcases y with ⟨l, t⟩
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
          omega
        · intro x _; rcases x with ⟨t, i⟩; dsimp only; exact Prod.ext rfl (by omega)
        · intro y hy
          rcases y with ⟨l, t⟩
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
          simp [show t + (l - t) = l by omega]
        · intro x _; rcases x with ⟨t, i⟩; dsimp only; simp [show t + i - t = i by omega]
    _ = ∑ l ∈ Finset.Icc 2 n,
          (if 2 ≤ l ∧ Even l then (distinctCountInt ((n : ℤ) - (l * m : ℕ)) : ℤ) else 0) := by
        rw [← Finset.sum_sigma' (s := Finset.Icc 2 n) (t := fun l ↦ Finset.Icc 2 l)
          (f := fun l t ↦ (-1 : ℤ) ^ (l - t) * (distinctCountInt ((n : ℤ) - (l * m : ℕ)) : ℤ))]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_mul, sum_Icc_neg_one_pow_sub l]
        split_ifs <;> simp
    _ = ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k ≤ n),
          (distinctCountInt ((n : ℤ) - ((2 * k) * m : ℕ)) : ℤ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun l ↦ l / 2) (fun k ↦ 2 * k) ?_ ?_ ?_ ?_ ?_
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
          rcases hl.2 with ⟨_, ⟨t, rfl⟩⟩; omega
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨⟨by omega, hk.2⟩, by omega, even_two_mul k⟩
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_Icc] at hl
          rcases hl.2 with ⟨_, ⟨t, rfl⟩⟩; omega
        · intro k _; omega
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_Icc] at hl
          rcases hl.2 with ⟨_, ⟨t, rfl⟩⟩
          rw [show 2 * ((t + t) / 2) = t + t by omega]
    _ = ∑ k ∈ Finset.Icc 1 n, (distinctCountInt ((n : ℤ) - ((2 * k) * m : ℕ)) : ℤ) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
        rw [Finset.mem_filter] at hnot
        have hk_gt : n < 2 * k := Nat.lt_of_not_le fun h ↦ hnot ⟨hk, h⟩
        have hmul : n < (2 * k) * m := lt_of_lt_of_le hk_gt (Nat.le_mul_of_pos_right _ hm)
        have hneg : (n : ℤ) - (((2 * k) * m : ℕ) : ℤ) < 0 := by omega
        rw [distinctCountInt_of_neg hneg, Nat.cast_zero]

/-- Counting proof of `b_o'(n) = c_o(n)` via alternating-sum reindexing. -/
theorem bPrimeOdd_eq_cOdd_counting (n : ℕ) : bPrimeOdd n = cOdd n := by
  apply Nat.cast_injective (R := ℤ)
  rw [cOdd_eq_sum]
  simp_rw [Nat.cast_sum]
  rw [Finset.sum_comm, bPrimeOdd_eq_sum]
  simp_rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  rw [sum_Icc_avoid_eq_sum_even n (2 * s - 1) (by omega)]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (2 * s - 1) (2 * k)]

/-- Counting proof of `b_e'(n) = c_e(n)` via alternating-sum reindexing. -/
theorem bPrimeEven_eq_cEven_counting (n : ℕ) : bPrimeEven n = cEven n := by
  apply Nat.cast_injective (R := ℤ)
  rw [cEven_eq_sum]
  simp_rw [Nat.cast_sum]
  rw [Finset.sum_comm, bPrimeEven_eq_sum]
  simp_rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  rw [sum_Icc_avoid_eq_sum_even n (2 * s) (by omega)]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (2 * s) (2 * k)]

/-- Sum identity `a(n) = ∑ k ∈ [1, n], N_{\widehat{2k}}(n - 2k)` obtained by grouping even parts
in distinct partitions by their value `2k`. -/
theorem evenPartsInDistincts_eq_sum_avoid (n : ℕ) :
    evenPartsInDistincts n =
      ∑ k ∈ Finset.Icc 1 n, distinctAvoidCountInt ((n : ℤ) - (2 * k : ℕ)) (2 * k) := by
  rw [← card_distinctEvenPartPairs n]
  have hunion :
      distinctEvenPartPairs n =
        (Finset.Icc 1 n).biUnion fun k ↦
          ((Nat.Partition.distincts n).filter (fun p ↦ 2 * k ∈ p.parts)).image (·, 2 * k) := by
    ext x
    simp only [mem_distinctEvenPartPairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨hp, ⟨k, hk⟩, hmem⟩
      have hk1 : 1 ≤ k := by have := x.1.parts_pos hmem; omega
      have hle : 2 * k ≤ n := by have := x.1.le_of_mem_parts hmem; omega
      refine ⟨k, ⟨hk1, by omega⟩, x.1, ⟨hp, ?_⟩, Prod.ext rfl (by omega)⟩
      rw [show 2 * k = x.2 by omega]; exact hmem
    · rintro ⟨k, _, p, ⟨hp, hmem⟩, rfl⟩
      exact ⟨hp, even_two_mul k, hmem⟩
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ (Prod.mk.inj h).1)]
    exact card_distincts_mem_eq n (2 * k) (by omega)
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨p₁, _, rfl⟩
    rcases hx₂ with ⟨p₂, _, heq⟩
    have h2 : 2 * k₂ = 2 * k₁ := congrArg Prod.snd heq
    exact hne (by omega)

private theorem sum_range_two_mul (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * n), f i =
      ∑ s ∈ Finset.Icc 1 n, (f (2 * (s - 1)) + f (2 * s - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    have h1 : 2 * (n + 1 - 1) = 2 * n := by omega
    have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h1, h2]
    ring

/-- Counting proof of `a(n) = b'(n)` via the alternating sum for `N_{\widehat{2k}}(n - 2k)`. -/
theorem evenPartsInDistincts_eq_bPrimeDiff_counting (n : ℕ) :
    (evenPartsInDistincts n : ℤ) = bPrimeDiff n := by
  rw [evenPartsInDistincts_eq_sum_avoid n, Nat.cast_sum]
  have havoid :
      ∑ k ∈ Finset.Icc 1 n, (distinctAvoidCountInt ((n : ℤ) - (2 * k : ℕ)) (2 * k) : ℤ) =
        ∑ k ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          ((distinctCountInt ((n : ℤ) - ((2 * s - 1 : ℕ) * (2 * k) : ℕ)) : ℤ) -
            (distinctCountInt ((n : ℤ) - ((2 * s) * (2 * k) : ℕ)) : ℤ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hB : ((n : ℤ) - (2 * k : ℕ)).toNat / (2 * k) + 1 ≤ 2 * n := by
      have h1 : ((n : ℤ) - (2 * k : ℕ)).toNat ≤ n := by omega
      exact le_trans (Nat.succ_le_succ (le_trans (Nat.div_le_self _ _) h1)) (by omega)
    rw [distinctAvoidCountInt_eq_sum_of_le ((n : ℤ) - (2 * k : ℕ)) (2 * k) (2 * n) (by omega) hB,
      sum_range_two_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hp1 : (-1 : ℤ) ^ (2 * (s - 1)) = 1 := (even_two_mul (s - 1)).neg_one_pow
    have hp2 : (-1 : ℤ) ^ (2 * s - 1) = -1 := Odd.neg_one_pow ⟨s - 1, by omega⟩
    have ha1 : ((n : ℤ) - (2 * k : ℕ)) - ((2 * (s - 1) : ℕ) : ℤ) * ((2 * k : ℕ) : ℤ) =
        (n : ℤ) - (((2 * s - 1 : ℕ) * (2 * k) : ℕ) : ℤ) := by
      rw [← Nat.cast_mul]
      have hnat : 2 * k + 2 * (s - 1) * (2 * k) = (2 * s - 1) * (2 * k) := by
        calc 2 * k + 2 * (s - 1) * (2 * k) = (1 + 2 * (s - 1)) * (2 * k) := by ring
          _ = (2 * s - 1) * (2 * k) := by rw [show 1 + 2 * (s - 1) = 2 * s - 1 by omega]
      omega
    have ha2 : ((n : ℤ) - (2 * k : ℕ)) - ((2 * s - 1 : ℕ) : ℤ) * ((2 * k : ℕ) : ℤ) =
        (n : ℤ) - (((2 * s) * (2 * k) : ℕ) : ℤ) := by
      rw [← Nat.cast_mul]
      have hnat : 2 * k + (2 * s - 1) * (2 * k) = (2 * s) * (2 * k) := by
        calc 2 * k + (2 * s - 1) * (2 * k) = (1 + (2 * s - 1)) * (2 * k) := by ring
          _ = (2 * s) * (2 * k) := by rw [show 1 + (2 * s - 1) = 2 * s by omega]
      omega
    rw [hp1, one_mul, hp2, neg_one_mul, ha1, ha2, ← sub_eq_add_neg]
  rw [havoid, Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib]
  rw [bPrimeDiff_def, bPrimeOdd_eq_sum, bPrimeEven_eq_sum]
  simp_rw [Nat.cast_sum]

/-- Counting proof of `b'(n) = c(n)`. -/
theorem bPrimeDiff_eq_cDiff_counting (n : ℕ) : bPrimeDiff n = cDiff n := by
  rw [bPrimeDiff_def, cDiff_def, bPrimeOdd_eq_cOdd_counting, bPrimeEven_eq_cEven_counting]

/-! ### Main Identities via Counting -/

/-- Counting proof of `a(n) = (-1)^n b(n) = c(n)` for all `n : ℕ`. -/
theorem theorem_1_5_counting (n : ℕ) :
    (evenPartsInDistincts n : ℤ) = (-1 : ℤ) ^ n * bDiff n ∧ (-1 : ℤ) ^ n * bDiff n = cDiff n :=
  ⟨by rw [evenPartsInDistincts_eq_bPrimeDiff_counting, neg_one_pow_mul_bDiff_eq_bPrimeDiff],
   by rw [neg_one_pow_mul_bDiff_eq_bPrimeDiff, bPrimeDiff_eq_cDiff_counting]⟩

/-- Counting proof of `b_o(n) = c_o(n)` when `n` is even. -/
theorem bOdd_eq_cOdd_of_even_counting {n : ℕ} (hn : Even n) : bOdd n = cOdd n := by
  rw [bOdd_eq_of_even hn, bPrimeOdd_eq_cOdd_counting]

/-- Counting proof of `b_o(n) = c_e(n)` when `n` is odd. -/
theorem bOdd_eq_cEven_of_odd_counting {n : ℕ} (hn : Odd n) : bOdd n = cEven n := by
  rw [bOdd_eq_of_odd hn, bPrimeEven_eq_cEven_counting]

/-- Counting proof of `b_e(n) = c_e(n)` when `n` is even. -/
theorem bEven_eq_cEven_of_even_counting {n : ℕ} (hn : Even n) : bEven n = cEven n := by
  rw [bEven_eq_of_even hn, bPrimeEven_eq_cEven_counting]

/-- Counting proof of `b_e(n) = c_o(n)` when `n` is odd. -/
theorem bEven_eq_cOdd_of_odd_counting {n : ℕ} (hn : Odd n) : bEven n = cOdd n := by
  rw [bEven_eq_of_odd hn, bPrimeOdd_eq_cOdd_counting]

/-- Counting proof of the parity-split identities `(b_o(n), b_e(n)) = (c_o(n), c_e(n))` for even
`n` and `(c_e(n), c_o(n))` for odd `n`. -/
theorem theorem_1_6_counting (n : ℕ) :
    bOdd n = (if Even n then cOdd n else cEven n) ∧
      bEven n = (if Even n then cEven n else cOdd n) := by
  rcases Nat.even_or_odd n with hn | hn
  · simp [hn, bOdd_eq_cOdd_of_even_counting hn, bEven_eq_cEven_of_even_counting hn]
  · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    simp [hnot, bOdd_eq_cEven_of_odd_counting hn, bEven_eq_cOdd_of_odd_counting hn]

end Papers.arxiv_2207_03661
