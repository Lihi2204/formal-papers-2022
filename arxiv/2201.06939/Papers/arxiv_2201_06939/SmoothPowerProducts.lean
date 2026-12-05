module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Teja Somu, Vidyanshu Mishra, "On Power
   Values of Sum of Divisors function in Arithmetic Progressions", arXiv:2201.06939 (v1),
   https://arxiv.org/abs/2201.06939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2201_06939.GroupThresholds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Papers.arxiv_2201_06939.SubgroupSubsequence

/-!
# Smooth $k$-th Power Subset Products

This module formalizes the smooth $k$-th power subset-product extraction lemma from Section 2 of
Sai Teja Somu and Vidyanshu Mishra, *"On Power Values of Sum of Divisors function in Arithmetic
Progressions"* (`arXiv:2201.06939v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_06939.exists_nonempty_subset_prod_eq_pow_and_card_modEq`: for coprime
  $k \ge 2$ and $t \ge 1$ and any nonempty finite set $S \subseteq \mathbb{N}$, every finite set
  $A$ of positive integers all of whose prime factors belong to $S$ with
  $|A| \ge \mathrm{smoothProductThreshold}\ k\ t\ |S|$ contains a nonempty subset $A' \subseteq A$
  whose product is a perfect $k$-th power and whose cardinality satisfies $|A'| \equiv 1 \pmod t$.

## Source correspondence

`main.tex` (Section 2, lines 133–144):
- Lemma 3 (`NewLemma3`, lines 133–144): `exists_nonempty_subset_prod_eq_pow_and_card_modEq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06939

open scoped BigOperators ArithmeticFunction.Omega

/-- For coprime $k \ge 2$ and $t \ge 1$ and a nonempty finite set $S$ of natural numbers, any
finite set $A$ of positive integers all of whose prime factors belong to $S$ with $|A|$ at least
`smoothProductThreshold k t S.card` contains a nonempty subset $A' \subseteq A$ whose product is
a perfect $k$-th power and whose cardinality satisfies $|A'| \equiv 1 \pmod t$. -/
theorem exists_nonempty_subset_prod_eq_pow_and_card_modEq
    {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hkt : k.Coprime t)
    {S A : Finset ℕ} (hS_ne : S.Nonempty)
    (hA_pos : ∀ a ∈ A, 1 ≤ a)
    (hA_smooth : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → p ∈ S)
    (hA_card : smoothProductThreshold k t S.card ≤ A.card) :
    ∃ A' ⊆ A, A'.Nonempty ∧ (∃ y : ℕ, y ^ k = ∏ a ∈ A', a) ∧ A'.card ≡ 1 [MOD t] := by
  classical
  have hk0 : NeZero k := ⟨by omega⟩; have ht0 : NeZero t := ⟨by omega⟩
  let G := Multiplicative ((Fin S.card → ZMod k) × ZMod t)
  have hG_card : Fintype.card G = k ^ S.card * t := by
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ (Fin S.card → ZMod k) × ZMod t),
      Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]
  have hG_nontriv : Nontrivial G := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hG_card]
    have h1 : 2 ≤ k ^ S.card := calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ S.card := Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hS_ne.card_pos)
    exact lt_of_lt_of_le (by norm_num) (le_trans h1 (Nat.le_mul_of_pos_right _ ht))
  have hG_cf : ArithmeticFunction.cardFactors (Fintype.card G) =
      S.card * ArithmeticFunction.cardFactors k + ArithmeticFunction.cardFactors t := by
    rw [hG_card, ArithmeticFunction.cardFactors_mul (pow_ne_zero _ (by omega)) (by omega),
      ArithmeticFunction.cardFactors_pow]
  have hG_lam : maxElementOrder G = k * t := by
    apply le_antisymm
    · rw [maxElementOrder_def]
      refine Finset.sup_le fun g _ =>
        Nat.le_of_dvd (by positivity) (orderOf_dvd_iff_pow_eq_one.mpr ?_)
      apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]; ext j <;> simp [nsmul_eq_mul]
    · obtain ⟨p₀, hp₀⟩ := hS_ne
      let j₀ : Fin S.card := S.equivFin ⟨p₀, hp₀⟩
      let g₀ : G := Multiplicative.ofAdd (fun _ : Fin S.card => (1 : ZMod k), (1 : ZMod t))
      have hdvd : k * t ∣ orderOf g₀ := by
        apply hkt.mul_dvd_of_dvd_of_dvd
        · have hpow := congrArg Multiplicative.toAdd (pow_orderOf_eq_one g₀)
          rw [toAdd_pow, toAdd_one] at hpow; dsimp only [g₀, toAdd_ofAdd] at hpow
          have h1 := congrFun (congrArg Prod.fst hpow) j₀
          simp only [nsmul_eq_mul, Prod.fst_zero, Pi.zero_apply] at h1
          change (orderOf g₀ : ZMod k) * 1 = 0 at h1; rw [mul_one] at h1
          exact (ZMod.natCast_eq_zero_iff _ _).mp h1
        · have hpow := congrArg Multiplicative.toAdd (pow_orderOf_eq_one g₀)
          rw [toAdd_pow, toAdd_one] at hpow; dsimp only [g₀, toAdd_ofAdd] at hpow
          have h2 := congrArg Prod.snd hpow
          simp only [nsmul_eq_mul, Prod.snd_zero] at h2
          change (orderOf g₀ : ZMod t) * 1 = 0 at h2; rw [mul_one] at h2
          exact (ZMod.natCast_eq_zero_iff _ _).mp h2
      exact le_trans (Nat.le_of_dvd (orderOf_pos g₀) hdvd) (orderOf_le_maxElementOrder g₀)
  have hthresh_eq : matomakiSubseqThreshold G = smoothProductThreshold k t S.card := by
    rw [matomakiSubseqThreshold_def, smoothProductThreshold_def, hG_lam, hG_cf]
    congr 1; congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let elemOf : ℕ → G := fun a =>
    Multiplicative.ofAdd (fun j : Fin S.card => (a.factorization (eS j).1 : ZMod k), (1 : ZMod t))
  by_cases hex1 : ∃ a ∈ A, elemOf a = 1
  · obtain ⟨a, haA, ha1⟩ := hex1
    have ha1' := congrArg Multiplicative.toAdd ha1; rw [toAdd_ofAdd, toAdd_one] at ha1'
    have ht1 : t = 1 := Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 t).mp (by
      simpa using congrArg Prod.snd ha1'))
    have hdvd_all : ∀ p : ℕ, k ∣ a.factorization p := fun p => by
      by_cases hpS : p ∈ S
      · let j : Fin S.card := S.equivFin ⟨p, hpS⟩
        have h1 := congrFun (congrArg Prod.fst ha1') j
        change (a.factorization (eS j).1 : ZMod k) = 0 at h1
        rw [show (eS j).1 = p by simp [eS, j]] at h1
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      · by_cases hp : p.Prime
        · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hpS (hA_smooth a haA p hp h))]
          exact dvd_zero k
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact dvd_zero k
    have ha_ne0 : a ≠ 0 := by have := hA_pos a haA; omega
    let y : ℕ := ∏ p ∈ a.primeFactors, p ^ (a.factorization p / k)
    have hy_pow : y ^ k = a := by
      rw [← Finset.prod_pow]
      have hpow : ∀ p ∈ a.primeFactors,
          (p ^ (a.factorization p / k)) ^ k = p ^ (a.factorization p) :=
        fun p _ => by rw [← pow_mul, Nat.div_mul_cancel (hdvd_all p)]
      rw [Finset.prod_congr rfl hpow]; exact Nat.prod_factorization_pow_eq_self ha_ne0
    refine ⟨{a}, Finset.singleton_subset_iff.mpr haA, Finset.singleton_nonempty a,
      ⟨y, by simpa using hy_pow⟩, by simp [ht1, Nat.modEq_one]⟩
  · push Not at hex1
    have hAL_ne : ∀ g ∈ A.toList.map elemOf, g ≠ 1 := fun g hg => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg; exact hex1 a (Finset.mem_toList.mp ha)
    have hAL_len : matomakiSubseqThreshold G ≤ (A.toList.map elemOf).length := by
      rw [hthresh_eq, List.length_map, Finset.length_toList]; exact hA_card
    obtain ⟨H, _, hH⟩ := exists_nontrivial_subgroup_sublist_prod_eq_of_le
      (A.toList.map elemOf) hAL_ne hAL_len
    obtain ⟨L₁, hL₁_ne, hL₁_sub, hL₁_H, _⟩ := hH 1 H.one_mem
    obtain ⟨e, heL₁⟩ := List.exists_mem_of_ne_nil L₁ hL₁_ne
    have heH : e ∈ H := hL₁_H e heL₁
    obtain ⟨a₀, _, he_eq⟩ := List.mem_map.mp (hL₁_sub.subset heL₁); rw [← he_eq] at heH
    obtain ⟨m, hm_k, hm_t⟩ := Nat.chineseRemainder hkt 0 1
    let target : G := Multiplicative.ofAdd (0, (1 : ZMod t))
    have hpow_eq : (elemOf a₀) ^ m = target := by
      apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, Prod.smul_mk]
      ext j
      · have hm0 : (m : ZMod k) = 0 :=
          (ZMod.natCast_eq_zero_iff m k).mpr (Nat.modEq_zero_iff_dvd.mp hm_k)
        simp [nsmul_eq_mul, hm0]
      · simp only [nsmul_eq_mul, mul_one]
        simpa using (ZMod.natCast_eq_natCast_iff m 1 t).mpr hm_t
    have htarget_H : target ∈ H := hpow_eq ▸ H.pow_mem heH m
    obtain ⟨L, hL_ne, hL_sub, _, hL_prod⟩ := hH target htarget_H
    obtain ⟨L₀, hL₀_sub, hL₀_map⟩ := List.sublist_map_iff.mp hL_sub
    have hL₀_ne : L₀ ≠ [] := fun hnil => by
      rw [hnil, List.map_nil] at hL₀_map; exact hL_ne hL₀_map
    have hL₀_nodup : L₀.Nodup := hL₀_sub.nodup (Finset.nodup_toList A)
    let A' := L₀.toFinset
    have hA'_sub : A' ⊆ A := fun a ha =>
      Finset.mem_toList.mp (hL₀_sub.subset (List.mem_toFinset.mp ha))
    have hA'_ne : A'.Nonempty := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L₀ hL₀_ne; exact ⟨a, List.mem_toFinset.mpr ha⟩
    have hmap_prod : ∀ xs : List ℕ, (xs.map elemOf).prod =
        Multiplicative.ofAdd
          (fun j : Fin S.card => ((xs.map (fun a => a.factorization (eS j).1)).sum : ZMod k),
            (xs.length : ZMod t)) := fun xs => by
      induction xs with
      | nil => simp; rfl
      | cons a xs ih =>
        rw [List.map_cons, List.prod_cons, ih]
        apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
        ext j <;> simp [add_comm]
    rw [hL₀_map, hmap_prod] at hL_prod
    have hL_prod' := congrArg Multiplicative.toAdd hL_prod
    rw [toAdd_ofAdd, toAdd_ofAdd] at hL_prod'
    have hcard_mod : A'.card ≡ 1 [MOD t] := by
      rw [List.toFinset_card_of_nodup hL₀_nodup, ← ZMod.natCast_eq_natCast_iff]
      simpa using congrArg Prod.snd hL_prod'
    let P := ∏ a ∈ A', a
    have hP_ne0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha => by
      have := hA_pos a (hA'_sub ha); omega
    have hP_dvd : ∀ p : ℕ, k ∣ P.factorization p := fun p => by
      by_cases hpS : p ∈ S
      · let j : Fin S.card := S.equivFin ⟨p, hpS⟩
        have heS : (eS j).1 = p := by simp [eS, j]
        have hj0 : (L₀.map (fun a => (a.factorization p : ZMod k))).sum = 0 := by
          simpa [heS] using congrFun (congrArg Prod.fst hL_prod') j
        have hsum_cast : (((L₀.map (fun a => a.factorization p)).sum : ℕ) : ZMod k) = 0 := by
          rw [Nat.cast_list_sum, List.map_map]; simpa [Function.comp_def] using hj0
        have hsum_eq : (L₀.map (fun a => a.factorization p)).sum =
            ∑ a ∈ A', a.factorization p := by rw [← List.sum_toFinset _ hL₀_nodup]
        have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ),
            (∑ x ∈ s, f x) p = ∑ x ∈ s, f x p := fun s f => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hxs ih => rw [Finset.sum_insert hxs, Finsupp.add_apply, ih,
              Finset.sum_insert hxs]
        have hP_fac : P.factorization p = ∑ a ∈ A', a.factorization p := by
          rw [Nat.factorization_prod (fun a ha => by have := hA_pos a (hA'_sub ha); omega),
            hsum_apply]
        rw [hP_fac, ← hsum_eq]; exact (ZMod.natCast_eq_zero_iff _ _).mp hsum_cast
      · by_cases hp : p.Prime
        · have hP_ndvd : ¬ p ∣ P := fun hdvd => by
            have hdvd_mem : ∀ s : Finset ℕ, p ∣ ∏ x ∈ s, x → ∃ x ∈ s, p ∣ x := fun s hs => by
              induction s using Finset.induction_on with
              | empty => simp [hp.ne_one] at hs
              | insert x s hxs ih =>
                rw [Finset.prod_insert hxs] at hs
                rcases hp.dvd_mul.mp hs with hpx | hps
                · exact ⟨x, Finset.mem_insert_self _ _, hpx⟩
                · obtain ⟨b, hbs, hpb⟩ := ih hps; exact ⟨b, Finset.mem_insert_of_mem hbs, hpb⟩
            obtain ⟨a, haA', hpa⟩ := hdvd_mem A' hdvd
            exact hpS (hA_smooth a (hA'_sub haA') p hp hpa)
          rw [Nat.factorization_eq_zero_of_not_dvd hP_ndvd]; exact dvd_zero k
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact dvd_zero k
    let y : ℕ := ∏ p ∈ P.primeFactors, p ^ (P.factorization p / k)
    have hy_pow : y ^ k = P := by
      rw [← Finset.prod_pow]
      have hpow : ∀ p ∈ P.primeFactors,
          (p ^ (P.factorization p / k)) ^ k = p ^ (P.factorization p) :=
        fun p _ => by rw [← pow_mul, Nat.div_mul_cancel (hP_dvd p)]
      rw [Finset.prod_congr rfl hpow]; exact Nat.prod_factorization_pow_eq_self hP_ne0
    exact ⟨A', hA'_sub, hA'_ne, ⟨y, hy_pow⟩, hcard_mod⟩

end Papers.arxiv_2201_06939
