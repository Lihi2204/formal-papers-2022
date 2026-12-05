module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, "Bressoud-Subbarao type weighted partition identities for a
   generalized divisor function", arXiv:2210.03457, https://arxiv.org/abs/2210.03457. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats

import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Andrews–Garvan–Liang / Dixit–Maji Weighted Partition Identities

This module formalizes the polynomial and commutative-ring weighted partition identities from
`arXiv:2210.03457v1` (building on the Andrews–Garvan–Liang and Dixit–Maji identity)
unconditionally under standard Lean axioms via formal power series over $\mathbb{Z}[X]$:

- **Formal power series proof (`PowerSeriesProof`)**:
  Establishes the identity over $\mathbb{Z}[X]$ by comparing coefficients of the truncated series
  `fTrunc` and `gTrunc` against the Euler-type product $\prod_{a=1}^N (1 - X q^a)$.
- **Commutative-ring identities (`Papers.arxiv_2210_03457`)**:
  Specializes the $\mathbb{Z}[X]$ identity to any element $c$ of an arbitrary commutative ring
  $R$, cancels $X - 1$ in the integral domain $\mathbb{Z}[X]$ before evaluation to obtain the
  geometric-sum form, and multiplies by $c$ to obtain the shifted interval form over
  `Finset.Icc 1 p.smallestPart`.

## Main declarations

- `Papers.arxiv_2210_03457.sum_distincts_pow_smallestPart_sub_one_eq`:
  polynomial weighted partition identity over any commutative ring `R`.
- `Papers.arxiv_2210_03457.sum_distincts_geom_smallestPart_eq`:
  geometric-sum weighted partition identity over any commutative ring `R`.
- `Papers.arxiv_2210_03457.sum_distincts_Icc_pow_eq`:
  $c$-multiplied weighted partition identity over `Finset.Icc 1 p.smallestPart`.

## Source correspondence

Source file: `main.tex` (`arXiv:2210.03457v1`):

- : `Papers.arxiv_2210_03457.sum_distincts_geom_smallestPart_eq`.
- :
  `Papers.arxiv_2210_03457.sum_distincts_pow_smallestPart_sub_one_eq`.
- : `Papers.arxiv_2210_03457.sum_distincts_Icc_pow_eq`.
-/

public section

namespace Papers.arxiv_2210_03457

open Nat.Partition
open scoped Finset Polynomial

/-! ### Section 1: Formal Power Series Proof of the Andrews–Garvan–Liang Identity -/

section PowerSeriesProof

private def tailSubsets (m n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc (m + 1) n).powerset.filter fun s ↦ ∑ x ∈ s, x = n

private noncomputable def eGt (m : ℕ) : PowerSeries ℤ[X] :=
  PowerSeries.mk fun n ↦ ∑ s ∈ tailSubsets m n, (-1 : ℤ[X]) ^ s.card

private theorem coeff_eGt (m n : ℕ) :
    PowerSeries.coeff n (eGt m) = ∑ s ∈ tailSubsets m n, (-1 : ℤ[X]) ^ s.card :=
  PowerSeries.coeff_mk n _

private theorem coeff_eGt_zero (m : ℕ) : PowerSeries.coeff 0 (eGt m) = 1 := by
  rw [coeff_eGt]
  have hsub : tailSubsets m 0 = {∅} := by
    ext s
    simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
      Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ 0), Finset.subset_empty]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
  rw [hsub, Finset.sum_singleton, Finset.card_empty, pow_zero]

private theorem coeff_eGt_eq_zero_of_le {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    PowerSeries.coeff n (eGt m) = 0 := by
  rw [coeff_eGt]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset,
    Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ n), Finset.subset_empty] at hs
  rcases hs with ⟨rfl, hsum⟩
  simp only [Finset.sum_empty] at hsum
  omega

private theorem one_sub_X_pow_mul_eGt (m : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ[X]) ^ (m + 1)) * eGt (m + 1) = eGt m := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_eGt (m + 1) n, coeff_eGt m n]
  by_cases hmn : m + 1 ≤ n
  · simp only [hmn, ↓reduceIte, coeff_eGt]
    rw [← Finset.sum_filter_add_sum_filter_not (tailSubsets m n) (fun s ↦ m + 1 ∉ s)]
    have hnot : (tailSubsets m n).filter (fun s ↦ m + 1 ∉ s) = tailSubsets (m + 1) n := by
      ext s
      simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
        Finset.mem_Icc]
      refine ⟨fun ⟨⟨hsub, hsum⟩, hnotin⟩ ↦ ⟨fun a ha ↦ ?_, hsum⟩,
        fun ⟨hsub, hsum⟩ ↦ ⟨⟨fun a ha ↦ ?_, hsum⟩, fun hmem ↦ ?_⟩⟩
      · have := hsub ha; have : a ≠ m + 1 := fun heq ↦ hnotin (heq ▸ ha); omega
      · have := hsub ha; omega
      · have := hsub hmem; omega
    have hmem : ∑ s ∈ (tailSubsets m n).filter (fun s ↦ ¬ m + 1 ∉ s), (-1 : ℤ[X]) ^ s.card =
        - ∑ t ∈ tailSubsets (m + 1) (n - (m + 1)), (-1 : ℤ[X]) ^ t.card := by
      rw [← Finset.sum_neg_distrib]; symm
      refine Finset.sum_bij (fun t _ ↦ insert (m + 1) t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc, not_not] at ht ⊢
        have hnotin : m + 1 ∉ t := fun h ↦ by have := ht.1 h; omega
        refine ⟨⟨fun a ha ↦ ?_, ?_⟩, Finset.mem_insert_self _ _⟩
        · rcases Finset.mem_insert.mp ha with rfl | hat
          · omega
          · have := ht.1 hat; omega
        · rw [Finset.sum_insert hnotin, ht.2]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc] at ht₁ ht₂
        have h1 : m + 1 ∉ t₁ := fun h ↦ by have := ht₁.1 h; omega
        have h2 : m + 1 ∉ t₂ := fun h ↦ by have := ht₂.1 h; omega
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
          congrArg (fun s : Finset ℕ ↦ s.erase (m + 1)) heq
      · intro s hs
        simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc, not_not] at hs
        obtain ⟨⟨hsub, hsum⟩, hm_in⟩ := hs
        refine ⟨s.erase (m + 1), ?_, Finset.insert_erase hm_in⟩
        simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc]
        have herase_sum : ∑ x ∈ s.erase (m + 1), x = n - (m + 1) := by
          have hadd := Finset.add_sum_erase s (fun x ↦ x) hm_in
          omega
        refine ⟨fun a ha ↦ ?_, herase_sum⟩
        obtain ⟨hne, has⟩ := Finset.mem_erase.mp ha
        have ha_ge := (hsub has).1
        have ha_le : a ≤ ∑ x ∈ s.erase (m + 1), x :=
          Finset.single_le_sum (f := fun x ↦ x) (fun _ _ ↦ Nat.zero_le _) ha
        omega
      · intro t ht
        simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc] at ht
        have hnotin : m + 1 ∉ t := fun h ↦ by have := ht.1 h; omega
        rw [Finset.card_insert_of_notMem hnotin, pow_succ]; ring
    rw [hnot, hmem, sub_eq_add_neg]
  · simp only [hmn, ↓reduceIte, sub_zero]
    have he1 : Finset.Icc (m + 2) n = ∅ := Finset.Icc_eq_empty (by omega)
    have he2 : Finset.Icc (m + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    simp [tailSubsets, he1, he2]

private theorem prod_one_sub_X_pow_mul_eGt (N : ℕ) :
    (∏ a ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ[X]) ^ a)) * eGt N = eGt 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos N), mul_assoc, one_sub_X_pow_mul_eGt, ih]

private theorem coeff_eGt_zero_eq_coeff_prod {N n : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n (eGt 0) =
      PowerSeries.coeff n
        (∏ a ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ[X]) ^ a)) := by
  rw [← prod_one_sub_X_pow_mul_eGt N, PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rw [coeff_eGt_zero, mul_one]
  · intro ⟨i, j⟩ hij hne
    have hsum : i + j = n := Finset.mem_antidiagonal.mp hij
    have hj_pos : 1 ≤ j := by
      by_contra hj0; exact hne (Prod.ext (by omega) (by omega))
    rw [coeff_eGt_eq_zero_of_le hj_pos (by omega), mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hnot

private theorem coeff_eGt_zero_eq_sum_distincts {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (eGt 0) =
      - ∑ p ∈ distincts n, (-1 : ℤ[X]) ^ (p.parts.card - 1) := by
  rw [coeff_eGt, ← Finset.sum_neg_distrib]; symm
  refine Finset.sum_bij (fun p _ ↦ p.parts.toFinset) ?_ ?_ ?_ ?_
  · intro p hp
    rw [distincts, Finset.mem_filter] at hp
    simp only [tailSubsets, zero_add, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_Icc, Multiset.mem_toFinset]
    refine ⟨fun a ha ↦ ⟨p.parts_pos ha, p.le_of_mem_parts ha⟩, ?_⟩
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp.2,
      Multiset.map_id', p.parts_sum]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [distincts, Finset.mem_filter] at hp₁ hp₂
    apply Nat.Partition.ext
    have hval := congrArg Finset.val heq
    rwa [Multiset.toFinset_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp₁.2,
      Multiset.dedup_eq_self.mpr hp₂.2] at hval
  · intro s hs
    simp only [tailSubsets, zero_add, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_Icc] at hs
    let p : n.Partition :=
      { parts := s.val
        parts_pos := fun ha ↦ (hs.1 ha).1
        parts_sum := by have := hs.2; rwa [Finset.sum_eq_multiset_sum, Multiset.map_id'] at this }
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.nodup⟩, s.val_toFinset⟩
  · intro p hp
    rw [distincts, Finset.mem_filter] at hp
    have hcard_pos : 0 < p.parts.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨p.smallestPart, smallestPart_mem_parts hn p⟩
    rw [Multiset.toFinset_card_of_nodup hp.2]
    conv_rhs => rw [← Nat.sub_add_cancel hcard_pos, pow_succ]
    ring

private theorem coeff_X_pow_mul_eGt_eq_sum_distincts {m n : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ[X]) ^ m * eGt m) =
      ∑ p ∈ (distincts n).filter (fun p ↦ p.smallestPart = m),
        (-1 : ℤ[X]) ^ (p.parts.card - 1) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hmn : m ≤ n
  · simp only [hmn, ↓reduceIte, coeff_eGt]; symm
    refine Finset.sum_bij (fun p _ ↦ p.parts.toFinset.erase m) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, distincts] at hp
      obtain ⟨⟨_, hnodup⟩, hmin⟩ := hp
      obtain ⟨hm_mem, hm_le⟩ := (smallestPart_eq_iff (by omega : 0 < m)).mp hmin
      have hsum_all : ∑ x ∈ p.parts.toFinset, x = n := by
        rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
          Multiset.map_id', p.parts_sum]
      have herase_sum : ∑ x ∈ p.parts.toFinset.erase m, x = n - m := by
        have hadd := Finset.add_sum_erase p.parts.toFinset (fun x ↦ x)
          (Multiset.mem_toFinset.mpr hm_mem)
        omega
      simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
        Finset.mem_Icc]
      refine ⟨fun a ha ↦ ?_, herase_sum⟩
      obtain ⟨hne, hap⟩ := Finset.mem_erase.mp ha
      have ha_ge := hm_le a (Multiset.mem_toFinset.mp hap)
      have ha_le : a ≤ ∑ x ∈ p.parts.toFinset.erase m, x :=
        Finset.single_le_sum (f := fun x ↦ x) (fun _ _ ↦ Nat.zero_le _) ha
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, distincts] at hp₁ hp₂
      have hm₁ := ((smallestPart_eq_iff (by omega : 0 < m)).mp hp₁.2).1
      have hm₂ := ((smallestPart_eq_iff (by omega : 0 < m)).mp hp₂.2).1
      have hfin : p₁.parts.toFinset = p₂.parts.toFinset := by
        rw [← Finset.insert_erase (Multiset.mem_toFinset.mpr hm₁),
          ← Finset.insert_erase (Multiset.mem_toFinset.mpr hm₂), heq]
      apply Nat.Partition.ext
      have hval := congrArg Finset.val hfin
      rwa [Multiset.toFinset_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp₁.1.2,
        Multiset.dedup_eq_self.mpr hp₂.1.2] at hval
    · intro t ht
      simp only [tailSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
        Finset.mem_Icc] at ht
      have hnotin : m ∉ t := fun h ↦ by have := ht.1 h; omega
      let s : Finset ℕ := insert m t
      have hs_sum : s.val.sum = n := by
        have h1 : ∑ x ∈ s, x = n := by rw [Finset.sum_insert hnotin, ht.2]; omega
        rwa [Finset.sum_eq_multiset_sum, Multiset.map_id'] at h1
      let p : n.Partition :=
        { parts := s.val
          parts_pos := fun ha ↦ by
            rcases Finset.mem_insert.mp ha with rfl | hat
            · omega
            · have := (ht.1 hat).1; omega
          parts_sum := hs_sum }
      have hp_mem : p ∈ (distincts n).filter (fun p ↦ p.smallestPart = m) := by
        simp only [Finset.mem_filter, distincts, Finset.mem_univ, true_and]
        refine ⟨s.nodup, (smallestPart_eq_iff (by omega : 0 < m)).mpr
          ⟨Finset.mem_insert_self m t, fun a ha ↦ ?_⟩⟩
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact le_rfl
        · have := (ht.1 hat).1; omega
      refine ⟨p, hp_mem, ?_⟩
      change s.val.toFinset.erase m = t
      rw [s.val_toFinset, Finset.erase_insert hnotin]
    · intro p hp
      simp only [Finset.mem_filter, distincts] at hp
      have hm_mem := ((smallestPart_eq_iff (by omega : 0 < m)).mp hp.2).1
      rw [Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr hm_mem),
        Multiset.toFinset_card_of_nodup hp.1.2]
  · simp only [hmn, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hle := smallestPart_le p; have := (Finset.mem_filter.mp hp).2; omega

private noncomputable def fTrunc (N : ℕ) (u : PowerSeries ℤ[X]) : PowerSeries ℤ[X] :=
  ∑ m ∈ Finset.range (N + 1), (u * PowerSeries.X) ^ m * eGt m

private theorem one_sub_mul_fTrunc (N : ℕ) (u : PowerSeries ℤ[X]) :
    (1 - u * PowerSeries.X) * fTrunc N u =
      fTrunc N (u * PowerSeries.X) - (u * PowerSeries.X) ^ (N + 1) * eGt N := by
  have hdiff : fTrunc N u - fTrunc N (u * PowerSeries.X) =
      (u * PowerSeries.X) * ∑ k ∈ Finset.range N, (u * PowerSeries.X) ^ k * eGt k := by
    rw [fTrunc, fTrunc, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, one_mul, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfactor :
        (u * PowerSeries.X) ^ (k + 1) * eGt (k + 1) -
            (u * PowerSeries.X * PowerSeries.X) ^ (k + 1) * eGt (k + 1) =
          (u * PowerSeries.X) ^ (k + 1) * ((1 - PowerSeries.X ^ (k + 1)) * eGt (k + 1)) := by
      ring
    rw [hfactor, one_sub_X_pow_mul_eGt]; ring
  have htop : (u * PowerSeries.X) * fTrunc N u =
      (u * PowerSeries.X) * (∑ k ∈ Finset.range N, (u * PowerSeries.X) ^ k * eGt k) +
        (u * PowerSeries.X) ^ (N + 1) * eGt N := by
    rw [fTrunc, Finset.sum_range_succ, mul_add]; ring
  calc (1 - u * PowerSeries.X) * fTrunc N u
      = fTrunc N u - u * PowerSeries.X * fTrunc N u := by ring
    _ = fTrunc N (u * PowerSeries.X) + (fTrunc N u - fTrunc N (u * PowerSeries.X)) -
          u * PowerSeries.X * fTrunc N u := by ring
    _ = fTrunc N (u * PowerSeries.X) - (u * PowerSeries.X) ^ (N + 1) * eGt N := by
        rw [hdiff, htop]; ring

private theorem coeff_one_sub_mul_fTrunc {N n : ℕ} (hnN : n ≤ N) (u : PowerSeries ℤ[X]) :
    PowerSeries.coeff n ((1 - u * PowerSeries.X) * fTrunc N u) =
      PowerSeries.coeff n (fTrunc N (u * PowerSeries.X)) := by
  rw [one_sub_mul_fTrunc, map_sub]
  have hrem : (u * PowerSeries.X) ^ (N + 1) * eGt N =
      PowerSeries.X ^ (N + 1) * (u ^ (N + 1) * eGt N) := by ring
  rw [hrem, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ N + 1 ≤ n), sub_zero]

private theorem coeff_mul_congr_of_le {R : Type*} [CommSemiring R] (P S₁ S₂ : PowerSeries R)
    {N : ℕ} (h : ∀ k ≤ N, PowerSeries.coeff k S₁ = PowerSeries.coeff k S₂)
    {n : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n (P * S₁) = PowerSeries.coeff n (P * S₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [h ij.2 (by have := Finset.mem_antidiagonal.mp hij; omega)]

private theorem coeff_prod_mul_fTrunc (N r : ℕ) {n : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n
        ((∏ a ∈ Finset.Icc 1 r,
          (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * (PowerSeries.X : PowerSeries ℤ[X]) ^ a)) *
          fTrunc N (PowerSeries.C (Polynomial.X : ℤ[X]))) =
      PowerSeries.coeff n
        (fTrunc N
          (PowerSeries.C (Polynomial.X : ℤ[X]) *
            (PowerSeries.X : PowerSeries ℤ[X]) ^ r)) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    have hassoc :
        (∏ a ∈ Finset.Icc 1 (r + 1),
            (1 - PowerSeries.C (Polynomial.X : ℤ[X]) *
              (PowerSeries.X : PowerSeries ℤ[X]) ^ a)) *
          fTrunc N (PowerSeries.C (Polynomial.X : ℤ[X])) =
        (1 - (PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ r) * PowerSeries.X) *
          ((∏ a ∈ Finset.Icc 1 r,
              (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ a)) *
            fTrunc N (PowerSeries.C (Polynomial.X : ℤ[X]))) := by
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos r)]; ring
    rw [hassoc, coeff_mul_congr_of_le _ _ _ (fun k hk ↦ ih hk) hnN,
      coeff_one_sub_mul_fTrunc hnN, mul_assoc, ← pow_succ]

private theorem coeff_prod_mul_fTrunc_top {N n : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n
        ((∏ a ∈ Finset.Icc 1 N,
          (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * (PowerSeries.X : PowerSeries ℤ[X]) ^ a)) *
          fTrunc N (PowerSeries.C (Polynomial.X : ℤ[X]))) =
      PowerSeries.coeff n (eGt 0) := by
  rw [coeff_prod_mul_fTrunc N N hnN, fTrunc, Finset.sum_range_succ', pow_zero, one_mul, map_add,
    map_sum]
  suffices hzero : ∑ k ∈ Finset.range N, PowerSeries.coeff n
      ((PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ N * PowerSeries.X) ^ (k + 1) *
        eGt (k + 1)) = 0 by rw [hzero, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hpow :
      (PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ N * PowerSeries.X) ^ (k + 1) *
          eGt (k + 1) =
        PowerSeries.X ^ ((N + 1) * (k + 1)) *
          (PowerSeries.C (Polynomial.X : ℤ[X]) ^ (k + 1) * eGt (k + 1)) := by
    rw [mul_assoc, ← pow_succ, mul_pow, ← pow_mul]; ring
  have hgt : ¬ (N + 1) * (k + 1) ≤ n := by
    have : N + 1 ≤ (N + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k); omega
  rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_right hgt]

private theorem coeff_fTrunc_eq_distincts_sum {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    PowerSeries.coeff n (fTrunc N (PowerSeries.C (Polynomial.X : ℤ[X]))) =
      ∑ p ∈ distincts n,
        (-1 : ℤ[X]) ^ (p.parts.card - 1) * (Polynomial.X ^ p.smallestPart - 1) := by
  rw [fTrunc, Finset.sum_range_succ', pow_zero, one_mul, map_add, map_sum,
    coeff_eGt_zero_eq_sum_distincts hn]
  have htail :
      ∑ k ∈ Finset.range N, PowerSeries.coeff n
          ((PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X) ^ (k + 1) * eGt (k + 1)) =
        ∑ p ∈ distincts n,
          (-1 : ℤ[X]) ^ (p.parts.card - 1) * Polynomial.X ^ p.smallestPart := by
    have hcongr :
        ∑ k ∈ Finset.range N, PowerSeries.coeff n
            ((PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X) ^ (k + 1) * eGt (k + 1)) =
          ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ (distincts n).filter (fun p ↦ p.smallestPart = m),
            (-1 : ℤ[X]) ^ (p.parts.card - 1) * (Polynomial.X : ℤ[X]) ^ p.smallestPart := by
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := Finset.mem_Icc.mp hm; omega⟩) fun k _ ↦ ?_
      have hterm :
          (PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X) ^ (k + 1) * eGt (k + 1) =
            PowerSeries.C ((Polynomial.X : ℤ[X]) ^ (k + 1)) *
              (PowerSeries.X ^ (k + 1) * eGt (k + 1)) := by rw [mul_pow, ← map_pow, mul_assoc]
      rw [hterm, PowerSeries.coeff_C_mul,
        coeff_X_pow_mul_eGt_eq_sum_distincts (Nat.succ_pos k), Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2, mul_comm]
    rw [hcongr]
    exact Finset.sum_fiberwise_of_maps_to
      (f := fun p : n.Partition ↦
        (-1 : ℤ[X]) ^ (p.parts.card - 1) * Polynomial.X ^ p.smallestPart)
      fun p _ ↦ Finset.mem_Icc.mpr ⟨smallestPart_pos hn p, (smallestPart_le p).trans hnN⟩
  rw [htail, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

private noncomputable def gFactor (N a : ℕ) : PowerSeries ℤ[X] :=
  1 + ∑ k ∈ Finset.Icc 1 N,
    PowerSeries.C (((Polynomial.X : ℤ[X]) - 1) * Polynomial.X ^ (k - 1)) *
      (PowerSeries.X : PowerSeries ℤ[X]) ^ (k * a)

private noncomputable def gTrunc (N : ℕ) : PowerSeries ℤ[X] :=
  ∏ a ∈ Finset.Icc 1 N, gFactor N a

private theorem coeff_one_sub_mul_gFactor (N : ℕ) {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n
        ((1 - PowerSeries.C (Polynomial.X : ℤ[X]) *
            (PowerSeries.X : PowerSeries ℤ[X]) ^ a) * gFactor N a) =
      PowerSeries.coeff n (1 - (PowerSeries.X : PowerSeries ℤ[X]) ^ a) := by
  have hgeom : gFactor N a = 1 + PowerSeries.C ((Polynomial.X : ℤ[X]) - 1) * PowerSeries.X ^ a *
      ∑ j ∈ Finset.range N, (PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ a) ^ j := by
    rw [gFactor, Finset.mul_sum]; congr 1
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr
        ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hka : k * a = a + (k - 1) * a := by
      calc k * a = (k - 1 + 1) * a := by rw [Nat.sub_add_cancel hk1]
        _ = a + (k - 1) * a := by ring
    rw [map_mul, map_pow, hka, pow_add, mul_pow, ← pow_mul]; ring
  have hprod :
      (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * (PowerSeries.X : PowerSeries ℤ[X]) ^ a) *
          gFactor N a =
        (1 - PowerSeries.X ^ a) - PowerSeries.X ^ ((N + 1) * a) *
          ((PowerSeries.C (Polynomial.X : ℤ[X]) - 1) *
            PowerSeries.C (Polynomial.X : ℤ[X]) ^ N) := by
    rw [hgeom, mul_add, mul_one]
    have hmul :
        (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ a) *
            (PowerSeries.C ((Polynomial.X : ℤ[X]) - 1) * PowerSeries.X ^ a *
              ∑ j ∈ Finset.range N,
                (PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ a) ^ j) =
          PowerSeries.C ((Polynomial.X : ℤ[X]) - 1) * PowerSeries.X ^ a *
            ((1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ a) *
              ∑ j ∈ Finset.range N,
                (PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ a) ^ j) := by ring
    rw [hmul, mul_comm (1 - _), geom_sum_mul_neg, map_sub, map_one, mul_pow, ← pow_mul]
    have hna : a + a * N = (N + 1) * a := by ring
    calc (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ a) +
          (PowerSeries.C (Polynomial.X : ℤ[X]) - 1) * PowerSeries.X ^ a *
            (1 - PowerSeries.C (Polynomial.X : ℤ[X]) ^ N * PowerSeries.X ^ (a * N))
        = (1 - PowerSeries.X ^ a) - (PowerSeries.X ^ a * PowerSeries.X ^ (a * N)) *
            ((PowerSeries.C (Polynomial.X : ℤ[X]) - 1) *
              PowerSeries.C (Polynomial.X : ℤ[X]) ^ N) := by ring
      _ = (1 - PowerSeries.X ^ a) - PowerSeries.X ^ ((N + 1) * a) *
            ((PowerSeries.C (Polynomial.X : ℤ[X]) - 1) *
              PowerSeries.C (Polynomial.X : ℤ[X]) ^ N) := by rw [← pow_add, hna]
  have hgt : ¬ (N + 1) * a ≤ n := by
    have : N + 1 ≤ (N + 1) * a := Nat.le_mul_of_pos_right _ ha; omega
  rw [hprod, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right hgt, sub_zero]

private theorem coeff_prod_congr_of_le {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (F G : ι → PowerSeries R) {N : ℕ}
    (h : ∀ i ∈ s, ∀ k ≤ N, PowerSeries.coeff k (F i) = PowerSeries.coeff k (G i))
    {n : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n (∏ i ∈ s, F i) = PowerSeries.coeff n (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      coeff_mul_congr_of_le (F a) _ _ (fun k hk ↦
        ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) hk) hnN,
      mul_comm (F a), mul_comm (G a)]
    exact coeff_mul_congr_of_le _ (F a) (G a) (h a (Finset.mem_insert_self a s)) hnN

private theorem coeff_prod_mul_gTrunc_top {N n : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n
        ((∏ a ∈ Finset.Icc 1 N,
          (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * (PowerSeries.X : PowerSeries ℤ[X]) ^ a)) *
          gTrunc N) =
      PowerSeries.coeff n (eGt 0) := by
  rw [gTrunc, ← Finset.prod_mul_distrib]
  refine (coeff_prod_congr_of_le (Finset.Icc 1 N)
    (fun a ↦ (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * PowerSeries.X ^ a) * gFactor N a)
    (fun a ↦ 1 - (PowerSeries.X : PowerSeries ℤ[X]) ^ a)
    (fun a ha _ hk ↦ coeff_one_sub_mul_gFactor N (Finset.mem_Icc.mp ha).1 hk) hnN).trans
    (coeff_eGt_zero_eq_coeff_prod hnN).symm

private theorem coeff_gFactor {N a m : ℕ} (ha : 1 ≤ a) (hmN : m ≤ N) :
    PowerSeries.coeff m (gFactor N a) =
      if m = 0 then 1
      else if a ∣ m then ((Polynomial.X : ℤ[X]) - 1) * Polynomial.X ^ (m / a - 1) else 0 := by
  rw [gFactor, map_add, map_sum, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [↓reduceIte, add_eq_left]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hpos : 0 < k * a := Nat.mul_pos (Finset.mem_Icc.mp hk).1 ha
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hpos.ne, mul_zero]
  · simp only [hm.ne', ↓reduceIte, zero_add]
    by_cases hdvd : a ∣ m
    · simp only [hdvd, ↓reduceIte]
      rw [Finset.sum_eq_single (m / a)]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_left (Nat.div_mul_cancel hdvd).symm, mul_one]
      · intro k _ hk_ne
        have hmul_ne : m ≠ k * a := fun heq ↦ hk_ne (by rw [heq, Nat.mul_div_cancel _ ha])
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hmul_ne, mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hm hdvd) ha, (Nat.div_le_self m a).trans hmN⟩) hnot
    · simp only [hdvd, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hmul_ne : m ≠ k * a := fun heq ↦ hdvd ⟨k, by rw [heq, mul_comm]⟩
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hmul_ne, mul_zero]

private theorem coeff_gTrunc_eq_partition_sum {N n : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n (gTrunc N) =
      ∑ p : n.Partition,
        (Polynomial.X : ℤ[X]) ^ (p.largestPart - p.numDistinctParts) *
          (Polynomial.X - 1) ^ p.numDistinctParts := by
  have hprod_sum : PowerSeries.coeff n (gTrunc N) =
      ∑ p' : n.Partition, ((Polynomial.X : ℤ[X]) - 1) ^ p'.numDistinctParts *
        Polynomial.X ^ (p'.parts.card - p'.numDistinctParts) := by
    rw [gTrunc, PowerSeries.coeff_prod]; symm
    refine Finset.sum_of_injOn toFinsuppAntidiag (toFinsuppAntidiag_injective n).injOn ?_ ?_ ?_
    · exact fun p' _ ↦ Finset.mem_of_subset
        (Finset.finsuppAntidiag_mono (Finset.Icc_subset_Icc_right hnN) n)
        p'.toFinsuppAntidiag_mem_finsuppAntidiag
    · intro g hg hnot
      rw [Finset.mem_finsuppAntidiag] at hg
      by_contra hprod_ne; apply hnot
      rw [Finset.coe_univ, Set.image_univ, Set.mem_range]
      have hdvd_all : ∀ a ∈ Finset.Icc 1 N, a ∣ g a := by
        intro a ha
        rcases Nat.eq_zero_or_pos (g a) with hga0 | hgapos
        · simp [hga0]
        · have hfactor_ne : PowerSeries.coeff (g a) (gFactor N a) ≠ 0 :=
            fun h0 ↦ hprod_ne (Finset.prod_eq_zero ha h0)
          have hga_le : g a ≤ N := by
            have hle_n : g a ≤ (Finset.Icc 1 N).sum g :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
            rw [hg.1] at hle_n; exact hle_n.trans hnN
          rw [coeff_gFactor (Finset.mem_Icc.mp ha).1 hga_le,
            ite_eq_right hgapos.ne'] at hfactor_ne
          by_contra hndvd
          exact hfactor_ne (ite_eq_right hndvd)
      let l : Multiset ℕ := ∑ a ∈ Finset.Icc 1 N, Multiset.replicate (g a / a) a
      have hl_sum : l.sum = n := by
        rw [Multiset.sum_sum, ← hg.1]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel (hdvd_all a ha)]
      refine ⟨ofSums n l hl_sum, ?_⟩
      ext m; change (ofSums n l hl_sum).parts.count m * m = g m
      by_cases hm : m ∈ Finset.Icc 1 N
      · have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
        rw [count_ofSums_of_ne_zero hl_sum hm_pos.ne', Multiset.count_sum',
          Finset.sum_eq_single m]
        · rw [Multiset.count_replicate_self, Nat.div_mul_cancel (hdvd_all m hm)]
        · exact fun a _ hne ↦ by rw [Multiset.count_replicate, ite_eq_right hne]
        · exact fun hnotMem ↦ absurd hm hnotMem
      · have hgm : g m = 0 := by
          by_contra hne0; exact hm (hg.2 (Finsupp.mem_support_iff.mpr hne0))
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp [hgm]
        · rw [count_ofSums_of_ne_zero hl_sum hm_pos.ne', Multiset.count_sum']
          have hcnt : ∑ a ∈ Finset.Icc 1 N, (Multiset.replicate (g a / a) a).count m = 0 :=
            Finset.sum_eq_zero fun a ha ↦ by
              rw [Multiset.count_replicate, ite_eq_right (fun heq : a = m ↦ hm (heq ▸ ha))]
          rw [hcnt, zero_mul, hgm]
    · intro p' _
      have hsub : p'.parts.toFinset ⊆ Finset.Icc 1 N := fun a ha ↦ by
        have hamem := Multiset.mem_toFinset.mp ha
        exact Finset.mem_Icc.mpr ⟨p'.parts_pos hamem, (p'.le_of_mem_parts hamem).trans hnN⟩
      have hprod_red :
          ∏ a ∈ Finset.Icc 1 N, PowerSeries.coeff (p'.toFinsuppAntidiag a) (gFactor N a) =
            ∏ a ∈ p'.parts.toFinset,
              ((Polynomial.X : ℤ[X]) - 1) * Polynomial.X ^ (p'.parts.count a - 1) := by
        rw [← Finset.prod_subset hsub]
        · refine Finset.prod_congr rfl fun a ha ↦ ?_
          have hamem := Multiset.mem_toFinset.mp ha
          have ha_pos := p'.parts_pos hamem
          have hcnt_pos : 1 ≤ p'.parts.count a := Multiset.one_le_count_iff_mem.mpr hamem
          have hga : p'.toFinsuppAntidiag a = p'.parts.count a * a := rfl
          have hga_pos : 0 < p'.parts.count a * a := Nat.mul_pos hcnt_pos ha_pos
          have hga_le : p'.parts.count a * a ≤ N := by
            have hp_ant :=
              Finset.mem_finsuppAntidiag.mp p'.toFinsuppAntidiag_mem_finsuppAntidiag
            have hle_n :
                p'.toFinsuppAntidiag a ≤ (Finset.Icc 1 n).sum p'.toFinsuppAntidiag :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_Icc.mpr ⟨ha_pos, p'.le_of_mem_parts hamem⟩)
            rw [hp_ant.1] at hle_n; exact hle_n.trans hnN
          rw [hga, coeff_gFactor ha_pos hga_le, ite_eq_right hga_pos.ne',
            ite_eq_left (dvd_mul_left a (p'.parts.count a)), Nat.mul_div_cancel _ ha_pos]
        · intro a haIcc hnotMem
          have hcnt0 := Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hnotMem)
          have hga0 : p'.toFinsuppAntidiag a = 0 := by
            change p'.parts.count a * a = 0; rw [hcnt0, zero_mul]
          rw [hga0, coeff_gFactor (Finset.mem_Icc.mp haIcc).1 (Nat.zero_le N), ite_eq_left rfl]
      rw [hprod_red, Finset.prod_mul_distrib, Finset.prod_const, ← numDistinctParts_def,
        Finset.prod_pow_eq_pow_sum]
      congr 2
      have hc1 : p'.numDistinctParts = ∑ _a ∈ p'.parts.toFinset, 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, numDistinctParts_def]
      have hsum_sub :
          ∑ a ∈ p'.parts.toFinset, (p'.parts.count a - 1) + p'.numDistinctParts =
            p'.parts.card := by
        rw [hc1, ← Finset.sum_add_distrib, ← Multiset.toFinset_sum_count_eq p'.parts]
        exact Finset.sum_congr rfl fun x hx ↦
          Nat.sub_add_cancel (Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hx))
      omega
  rw [hprod_sum]
  refine Fintype.sum_equiv
    ⟨conjugate, conjugate, conjugate_conjugate, conjugate_conjugate⟩ _ _ fun p' ↦ ?_
  change ((Polynomial.X : ℤ[X]) - 1) ^ p'.numDistinctParts *
      Polynomial.X ^ (p'.parts.card - p'.numDistinctParts) =
    Polynomial.X ^ (p'.conjugate.largestPart - p'.conjugate.numDistinctParts) *
      (Polynomial.X - 1) ^ p'.conjugate.numDistinctParts
  rw [largestPart_conjugate, numDistinctParts_conjugate, mul_comm]

private theorem coeff_eq_of_coeff_mul_eq {R : Type*} [CommRing R] (P S₁ S₂ : PowerSeries R)
    (hP0 : PowerSeries.coeff 0 P = 1) {N : ℕ}
    (hmul : ∀ k ≤ N, PowerSeries.coeff k (P * S₁) = PowerSeries.coeff k (P * S₂)) :
    ∀ n ≤ N, PowerSeries.coeff n S₁ = PowerSeries.coeff n S₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnN
    have hdiff : PowerSeries.coeff n (P * (S₁ - S₂)) = 0 := by
      rw [mul_sub, map_sub, hmul n hnN, sub_self]
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)] at hdiff
    · rwa [hP0, one_mul, map_sub, sub_eq_zero] at hdiff
    · intro ⟨i, j⟩ hij hne
      have hsum : i + j = n := Finset.mem_antidiagonal.mp hij
      have hlt : j < n := by
        by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      rw [map_sub, ih j hlt (by omega), sub_self, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot

private theorem sum_distincts_pow_smallestPart_sub_one_eq_poly {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : ℤ[X]) ^ (p.parts.card - 1) * ((Polynomial.X : ℤ[X]) ^ p.smallestPart - 1) =
      ∑ p : n.Partition,
        (Polynomial.X : ℤ[X]) ^ (p.largestPart - p.numDistinctParts) *
          ((Polynomial.X : ℤ[X]) - 1) ^ p.numDistinctParts := by
  let P : PowerSeries ℤ[X] := ∏ a ∈ Finset.Icc 1 n,
    (1 - PowerSeries.C (Polynomial.X : ℤ[X]) * (PowerSeries.X : PowerSeries ℤ[X]) ^ a)
  have hP0 : PowerSeries.coeff 0 P = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
    refine Finset.prod_eq_one fun a ha ↦ ?_
    have ha_pos := (Finset.mem_Icc.mp ha).1
    rw [map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega : a ≠ 0), mul_zero, sub_zero]
  have hcoeff := coeff_eq_of_coeff_mul_eq P
    (fTrunc n (PowerSeries.C (Polynomial.X : ℤ[X]))) (gTrunc n) hP0
    (fun k hk ↦ (coeff_prod_mul_fTrunc_top hk).trans (coeff_prod_mul_gTrunc_top hk).symm) n le_rfl
  rwa [coeff_fTrunc_eq_distincts_sum hn le_rfl, coeff_gTrunc_eq_partition_sum le_rfl] at hcoeff

end PowerSeriesProof

/-! ### Section 2: Andrews–Garvan–Liang / Dixit–Maji Identities Over Commutative Rings -/

/-- **Andrews–Garvan–Liang / Dixit–Maji polynomial partition identity**: over any commutative ring
`R`, for any `c : R` and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} \bigl(c^{s(\pi)} - 1\bigr)
  = \sum_{\pi \in \mathcal{P}(n)} c^{\ell(\pi) - \nu_d(\pi)} (c - 1)^{\nu_d(\pi)}.$$ -/
theorem sum_distincts_pow_smallestPart_sub_one_eq {R : Type*} [CommRing R] (c : R) {n : ℕ}
    (hn : 0 < n) :
    ∑ p ∈ distincts n, (-1 : R) ^ (p.parts.card - 1) * (c ^ p.smallestPart - 1) =
      ∑ p : n.Partition,
        c ^ (p.largestPart - p.numDistinctParts) * (c - 1) ^ p.numDistinctParts := by
  have heval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) c)
    (sum_distincts_pow_smallestPart_sub_one_eq_poly hn)
  simpa only [map_sum, map_mul, map_sub, map_pow, map_neg, map_one, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X] using heval

/-- **Andrews–Garvan–Liang / Dixit–Maji geometric-sum partition identity**: over any commutative
ring `R`, for any `c : R` and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} \sum_{j=0}^{s(\pi) - 1} c^j
  = \sum_{\pi \in \mathcal{P}(n)} c^{\ell(\pi) - \nu_d(\pi)} (c - 1)^{\nu_d(\pi) - 1}.$$ -/
theorem sum_distincts_geom_smallestPart_eq {R : Type*} [CommRing R] (c : R) {n : ℕ}
    (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : R) ^ (p.parts.card - 1) * (∑ j ∈ Finset.range p.smallestPart, c ^ j) =
      ∑ p : n.Partition,
        c ^ (p.largestPart - p.numDistinctParts) * (c - 1) ^ (p.numDistinctParts - 1) := by
  have hpoly :
      ∑ p ∈ distincts n, (-1 : ℤ[X]) ^ (p.parts.card - 1) *
          (∑ j ∈ Finset.range p.smallestPart, (Polynomial.X : ℤ[X]) ^ j) =
        ∑ p : n.Partition, (Polynomial.X : ℤ[X]) ^ (p.largestPart - p.numDistinctParts) *
          ((Polynomial.X : ℤ[X]) - 1) ^ (p.numDistinctParts - 1) := by
    have hX1_ne : (Polynomial.X : ℤ[X]) - 1 ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)
    refine mul_right_cancel₀ hX1_ne ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    have hlhs :
        ∑ p ∈ distincts n, (-1 : ℤ[X]) ^ (p.parts.card - 1) *
            (∑ j ∈ Finset.range p.smallestPart, (Polynomial.X : ℤ[X]) ^ j) *
            ((Polynomial.X : ℤ[X]) - 1) =
          ∑ p ∈ distincts n, (-1 : ℤ[X]) ^ (p.parts.card - 1) *
            ((Polynomial.X : ℤ[X]) ^ p.smallestPart - 1) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc, geom_sum_mul]
    have hrhs :
        ∑ p : n.Partition, (Polynomial.X : ℤ[X]) ^ (p.largestPart - p.numDistinctParts) *
            ((Polynomial.X : ℤ[X]) - 1) ^ (p.numDistinctParts - 1) *
            ((Polynomial.X : ℤ[X]) - 1) =
          ∑ p : n.Partition, (Polynomial.X : ℤ[X]) ^ (p.largestPart - p.numDistinctParts) *
            ((Polynomial.X : ℤ[X]) - 1) ^ p.numDistinctParts :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (numDistinctParts_pos hn p)]
    rw [hlhs, hrhs, sum_distincts_pow_smallestPart_sub_one_eq_poly hn]
  have heval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) c) hpoly
  simpa only [map_sum, map_mul, map_sub, map_pow, map_neg, map_one, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X] using heval

/-- **$c$-multiplied Andrews–Garvan–Liang / Dixit–Maji identity**: over any commutative ring `R`,
for any `c : R` and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} \sum_{j=1}^{s(\pi)} c^j
  = \sum_{\pi \in \mathcal{P}(n)} c^{\ell(\pi) - \nu_d(\pi) + 1} (c - 1)^{\nu_d(\pi) - 1}.$$ -/
theorem sum_distincts_Icc_pow_eq {R : Type*} [CommRing R] (c : R) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : R) ^ (p.parts.card - 1) * (∑ j ∈ Finset.Icc 1 p.smallestPart, c ^ j) =
      ∑ p : n.Partition,
        c ^ (p.largestPart - p.numDistinctParts + 1) * (c - 1) ^ (p.numDistinctParts - 1) := by
  have hmul := congrArg (c * ·) (sum_distincts_geom_smallestPart_eq c hn)
  rw [Finset.mul_sum, Finset.mul_sum] at hmul
  refine Eq.trans ?_ (Eq.trans hmul ?_)
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hshift : ∑ j ∈ Finset.Icc 1 p.smallestPart, c ^ j =
        c * ∑ j ∈ Finset.range p.smallestPart, c ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      conv_lhs => rw [← Nat.sub_add_cancel hj1]
      rw [pow_add, pow_one, mul_comm]
    rw [hshift]; ring
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [pow_add, pow_one]; ring

end Papers.arxiv_2210_03457
