module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filip Gawron and Maciej Ulas,
"Signs behaviour of sums of weighted numbers of partitions", arXiv:2202.05221 (v1),
https://arxiv.org/abs/2202.05221v1. Original paper copyright (c) 2022 Filip Gawron and Maciej Ulas,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05221.Defs
public import Papers.arxiv_2202_05221.EulerDeriv

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Eventual Sign Periodicity for Two-Element Coprime Part Sets

This module formalizes the explicit part-length counts, $A$-partition polynomial formulas,
eventual sign-periodicity theorems, and alternating-sign counterexample for two-element coprime
part sets $A = \{a, b\}$ at the end of Section 3 (`main.tex` lines 418--470) of *"Signs behaviour
of sums of weighted numbers of partitions"* by Filip Gawron and Maciej Ulas (`arXiv:2202.05221v1`).

## Main declarations

- **Explicit formulas for $A = \{a, b\}$ ($0 < a < b$)**:
  - `Papers.arxiv_2202_05221.partLengthCount_pair`: explicit formula for $c_{\{a,b\}}(i, n)$.
  - `Papers.arxiv_2202_05221.partPoly_pair`: monomial-sum expansion of $f_{\{a,b\},n}(t)$.
  - `Papers.arxiv_2202_05221.iterate_eulerDeriv_partPoly_pair`: expansion of
    $\delta^{(k)}(f_{\{a,b\},n})(t)$.
- **Eventual sign periodicity and counterexample to universal alternation**:
  - `Papers.arxiv_2202_05221.eventuallyPeriodic_sign_partSignedMoment_pair_zero`,
    `Papers.arxiv_2202_05221.eventually_sign_partSignedMoment_pair_zero`: eventual sign periodicity
    of $S_{\{a,b\}, 0}(n)$ with period $2 a b$ when $0 < a < b$ and $\gcd(a, b) = 1$.
  - `Papers.arxiv_2202_05221.eventuallyPeriodic_sign_partSignedMoment_pair_pos`,
    `Papers.arxiv_2202_05221.eventually_sign_partSignedMoment_pair_pos`: eventual sign periodicity
    of $S_{\{a,b\}, k}(n)$ with period $2 a (b - a)$ when $k > 0$, $0 < a < b$, and $\gcd(a, b)
    = 1$.
  - `Papers.arxiv_2202_05221.exists_infinitely_many_neg_alternating_pair`: infinitely many
    $n \in \mathbb{N}$ satisfying $(-1)^n S_{\{2,3\}, k}(n) < 0$ for every $k \in \mathbb{N}$.

## Source correspondence

- Section 3 (`\label{sec3}`, lines 418--470 of `main.tex`, Theorem 3.9):
  `Papers.arxiv_2202_05221.exists_infinitely_many_neg_alternating_pair`,
  `Papers.arxiv_2202_05221.partLengthCount_pair`, `Papers.arxiv_2202_05221.partPoly_pair`,
  `Papers.arxiv_2202_05221.iterate_eulerDeriv_partPoly_pair`,
  `Papers.arxiv_2202_05221.eventuallyPeriodic_sign_partSignedMoment_pair_zero`,
  `Papers.arxiv_2202_05221.eventually_sign_partSignedMoment_pair_zero`,
  `Papers.arxiv_2202_05221.eventuallyPeriodic_sign_partSignedMoment_pair_pos`,
  `Papers.arxiv_2202_05221.eventually_sign_partSignedMoment_pair_pos`.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2202_05221

/-! ### Two-element part sets $A = \{a, b\}$ and eventual sign periodicity -/

private lemma parts_eq_replicate_pair {a b i n : ℕ} (hab : a < b) {p : n.Partition}
    (hp : p ∈ restrictedPartsSet {a, b} i n) :
    p.parts =
      Multiset.replicate (p.parts.count a) a + Multiset.replicate (p.parts.count b) b := by
  rw [mem_restrictedPartsSet] at hp
  ext z
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hza : a = z
  · subst hza; simp [hab.ne']
  · by_cases hzb : b = z
    · subst hzb; simp [hza]
    · simp only [hza, hzb, ↓reduceIte, add_zero]
      refine Multiset.count_eq_zero.mpr fun hz ↦ ?_
      rcases hp.1 z hz with rfl | rfl
      · exact hza rfl
      · exact hzb rfl

/-- Explicit formula for the part-length refined partition count $c_{\{a,b\}}(i, n)$ when
$0 < a < b$: $c_{\{a,b\}}(i, n) = 1$ if $i a \le n \le i b$ and $(b - a) \mid (n - i a)$, and $0$
otherwise. -/
theorem partLengthCount_pair {a b : ℕ} (ha : 0 < a) (hab : a < b) (i n : ℕ) :
    partLengthCount {a, b} i n =
      if i * a ≤ n ∧ n ≤ i * b ∧ (b - a) ∣ (n - i * a) then 1 else 0 := by
  have hd : 0 < b - a := Nat.sub_pos_of_lt hab
  have hmem_imp : ∀ p ∈ restrictedPartsSet {a, b} i n,
      (i * a ≤ n ∧ n ≤ i * b ∧ (b - a) ∣ (n - i * a)) ∧
        p.parts.count b = (n - i * a) / (b - a) ∧
        p.parts.count a = i - (n - i * a) / (b - a) := by
    intro p hp
    have hrep := parts_eq_replicate_pair hab hp
    rw [mem_restrictedPartsSet] at hp
    set x := p.parts.count a
    set y := p.parts.count b
    have hcard : x + y = i := by
      have hc := hp.2
      rw [hrep, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hc
      exact hc
    have hsum : x * a + y * b = n := by
      have hs := p.parts_sum
      rw [hrep, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
        smul_eq_mul, smul_eq_mul] at hs
      exact hs
    have hia : i * a ≤ n := by nlinarith
    have hib : n ≤ i * b := by nlinarith
    have hsub : n - i * a = (b - a) * y := by
      zify [hia, hab.le]
      have hcardZ : (x : ℤ) + y = i := by exact_mod_cast hcard
      have hsumZ : (x : ℤ) * a + y * b = n := by exact_mod_cast hsum
      nlinarith
    have hy : y = (n - i * a) / (b - a) := by rw [hsub, Nat.mul_div_cancel_left _ hd]
    exact ⟨⟨hia, hib, y, hsub⟩, hy, by omega⟩
  split_ifs with hcond
  · rcases hcond with ⟨hia, hib, hdvd⟩
    set y := (n - i * a) / (b - a)
    set x := i - y
    have hy_mul : y * (b - a) = n - i * a := Nat.div_mul_cancel hdvd
    have hy_le : y ≤ i := by
      refine Nat.le_of_mul_le_mul_right ?_ hd
      zify [hia, hib, hab.le] at hy_mul ⊢
      nlinarith
    have hcard : x + y = i := by omega
    have hsum : x * a + y * b = n := by
      zify [hy_le, hia, hab.le] at hy_mul ⊢
      nlinarith
    let m : Multiset ℕ := Multiset.replicate x a + Multiset.replicate y b
    let p₀ : n.Partition :=
      { parts := m
        parts_pos := fun {z} hz ↦ by
          rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hz
          rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        parts_sum := by
          simp only [m, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hsum] }
    have hp₀_parts : p₀.parts = m := rfl
    have hp₀ : p₀ ∈ restrictedPartsSet {a, b} i n := by
      rw [mem_restrictedPartsSet, hp₀_parts]
      refine ⟨fun z hz ↦ ?_, by simp only [m, Multiset.card_add, Multiset.card_replicate, hcard]⟩
      rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hz
      rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have huniq : restrictedPartsSet {a, b} i n = {p₀} := by
      ext p
      rw [Finset.mem_singleton]
      refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ hp₀⟩
      obtain ⟨_, hy', hx'⟩ := hmem_imp p hp
      exact Nat.Partition.ext (by rw [parts_eq_replicate_pair hab hp, hx', hy', hp₀_parts])
    rw [partLengthCount_def, huniq, Finset.card_singleton]
  · rw [partLengthCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun p hp ↦ hcond (hmem_imp p hp).1

/-- Explicit monomial-sum expansion of the $\{a,b\}$-partition polynomial $f_{\{a,b\},n}(t)$ for
$0 < a < b$. -/
theorem partPoly_pair (R : Type*) [Semiring R] {a b : ℕ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    partPoly R {a, b} n =
      ∑ j ∈ (Finset.range (n + 1)).filter
          (fun j ↦ j * a ≤ n ∧ n ≤ j * b ∧ (b - a) ∣ (n - j * a)),
        (Polynomial.X : Polynomial R) ^ j := by
  rw [partPoly_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partLengthCount_pair ha hab j n]
  split_ifs
  · simp [Polynomial.monomial_one_right_eq_X_pow]
  · simp

/-- Explicit expansion of $\delta^{(k)}(f_{\{a,b\},n})(t)$ for $0 < a < b$. -/
theorem iterate_eulerDeriv_partPoly_pair (R : Type*) [CommSemiring R] {a b : ℕ}
    (ha : 0 < a) (hab : a < b) (k n : ℕ) :
    (eulerDeriv R)^[k] (partPoly R {a, b} n) =
      ∑ j ∈ (Finset.range (n + 1)).filter
          (fun j ↦ j * a ≤ n ∧ n ≤ j * b ∧ (b - a) ∣ (n - j * a)),
        Polynomial.C ((j : R) ^ k) * (Polynomial.X : Polynomial R) ^ j := by
  rw [partPoly_pair R ha hab n, iterate_eulerDeriv_sum]
  exact Finset.sum_congr rfl fun j _ ↦ iterate_eulerDeriv_X_pow k j

private def pairIdxSet (a b n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun j ↦ j * a ≤ n ∧ n ≤ j * b ∧ (b - a) ∣ (n - j * a))

private lemma mem_pairIdxSet {a b n j : ℕ} (ha : 0 < a) :
    j ∈ pairIdxSet a b n ↔ j * a ≤ n ∧ n ≤ j * b ∧ (b - a) ∣ (n - j * a) := by
  rw [pairIdxSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hja : j ≤ j * a := Nat.le_mul_of_pos_right j ha
  omega

private lemma partSignedMoment_pair_eq_sum {a b : ℕ} (ha : 0 < a) (hab : a < b) (k n : ℕ) :
    partSignedMoment {a, b} k n =
      ∑ j ∈ pairIdxSet a b n, (-1 : ℤ) ^ j * (j : ℤ) ^ k := by
  rw [partSignedMoment_def, pairIdxSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partLengthCount_pair ha hab j n]
  split_ifs <;> simp

private lemma coprime_sub_right {a b : ℕ} (hab : a < b) (hcop : Nat.Coprime a b) :
    Nat.Coprime a (b - a) := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  refine Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.gcd_dvd_left a (b - a)) ?_)
  have hadd := Nat.dvd_add (Nat.gcd_dvd_left a (b - a)) (Nat.gcd_dvd_right a (b - a))
  rwa [Nat.add_sub_of_le hab.le] at hadd

private lemma dvd_sub_of_mem_pairIdxSet {a b n i j : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hi : i ∈ pairIdxSet a b n) (hj : j ∈ pairIdxSet a b n)
    (hij : i ≤ j) : (b - a) ∣ (j - i) := by
  rw [mem_pairIdxSet ha] at hi hj
  obtain ⟨u, hu⟩ := hi.2.2
  obtain ⟨v, hv⟩ := hj.2.2
  have hia_le : i * a ≤ j * a := Nat.mul_le_mul_right a hij
  have hja_le : j * a ≤ n := hj.1
  have hvu : v ≤ u := Nat.le_of_mul_le_mul_left (by omega) (Nat.sub_pos_of_lt hab)
  have hsub : (j - i) * a = (b - a) * (u - v) := by
    rw [Nat.sub_mul, Nat.mul_sub_left_distrib]; omega
  exact (coprime_sub_right hab hcop).symm.dvd_of_dvd_mul_right ⟨u - v, hsub⟩

private lemma exists_mem_pairIdxSet_near_top {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hn : a * b ≤ n) :
    ∃ j ∈ pairIdxSet a b n, n / a < j + (b - a) := by
  set d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a d + (d : ℤ) * Nat.gcdB a d := by
    have hg := Nat.gcd_eq_gcd_ab a d
    rwa [(coprime_sub_right hab hcop).gcd_eq_one, Nat.cast_one] at hg
  let x : ℤ := -(n % a : ℤ) * Nat.gcdA a d
  let c : ℤ := x % (d : ℤ)
  let qz : ℤ := x / (d : ℤ)
  have hc0 : 0 ≤ c := Int.emod_nonneg x hdZ.ne'
  have hcd : c < d := Int.emod_lt_of_pos x hdZ
  have hc_eq : c = x - (d : ℤ) * qz := Int.emod_def x d
  let t : ℕ := c.toNat
  have htZ : (t : ℤ) = c := Int.toNat_of_nonneg hc0
  have ht : t < d := by zify; linarith
  have hb_le_q : b ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn)
  have ht_le_q : t ≤ n / a := by omega
  let j := n / a - t
  have hdiv : (n / a) * a + n % a = n := by rw [mul_comm]; exact Nat.div_add_mod n a
  refine ⟨j, (mem_pairIdxSet ha).mpr ⟨?_, ?_, ?_⟩, by omega⟩
  · exact (Nat.mul_le_mul_right a (Nat.sub_le _ _)).trans (Nat.div_mul_le_self n a)
  · have hmod : n % a < a := Nat.mod_lt n ha
    have hmul_b : ((n / a - b) + a + 1) * b ≤ j * b := Nat.mul_le_mul_right b (by omega)
    have hqb : (n / a - b) + b = n / a := Nat.sub_add_cancel hb_le_q
    have hma : (n / a - b) * a ≤ (n / a - b) * b := Nat.mul_le_mul_left _ hab.le
    exact le_of_lt (calc n < ((n / a - b) + b) * a + a := by rw [hqb]; omega
      _ = (n / a - b) * a + a * b + a := by ring
      _ ≤ (n / a - b) * b + a * b + b := by omega
      _ = ((n / a - b) + a + 1) * b := by ring
      _ ≤ j * b := hmul_b)
  · have hjt : j + t = n / a := Nat.sub_add_cancel ht_le_q
    have hsub : n - j * a = n % a + t * a := by
      have heq : j * a + (n % a + t * a) = n := by
        calc j * a + (n % a + t * a) = (j + t) * a + n % a := by ring
          _ = n := by rw [hjt, hdiv]
      omega
    rw [hsub]
    refine Int.ofNat_dvd.mp ⟨(n % a : ℤ) * Nat.gcdB a d - qz * a, ?_⟩
    push_cast
    rw [htZ, hc_eq]
    dsimp [x]
    linear_combination (n % a : ℤ) * hbez

private def jMax (a b n : ℕ) : ℕ :=
  if h : (pairIdxSet a b n).Nonempty then (pairIdxSet a b n).max' h else 0

private def jMin (a b n : ℕ) : ℕ :=
  if h : (pairIdxSet a b n).Nonempty then (pairIdxSet a b n).min' h else 0

private def pairLen (a b n : ℕ) : ℕ :=
  (jMax a b n - jMin a b n) / (b - a) + 1

private lemma pairIdxSet_nonempty {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hn : a * b ≤ n) : (pairIdxSet a b n).Nonempty :=
  let ⟨j, hj, _⟩ := exists_mem_pairIdxSet_near_top ha hab hcop hn; ⟨j, hj⟩

private lemma jMax_mem {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b)
    (hn : a * b ≤ n) : jMax a b n ∈ pairIdxSet a b n := by
  have hne := pairIdxSet_nonempty ha hab hcop hn
  rw [jMax, dite_eq_left hne]; exact Finset.max'_mem _ hne

private lemma le_jMax {a b n j : ℕ} (hj : j ∈ pairIdxSet a b n) : j ≤ jMax a b n := by
  have hne : (pairIdxSet a b n).Nonempty := ⟨j, hj⟩
  rw [jMax, dite_eq_left hne]; exact Finset.le_max' _ j hj

private lemma jMax_near_top {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b)
    (hn : a * b ≤ n) : n / a < jMax a b n + (b - a) := by
  obtain ⟨j, hj, htop⟩ := exists_mem_pairIdxSet_near_top ha hab hcop hn
  have hle := le_jMax hj; omega

private lemma jMax_eq_of_near_top {a b n j : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hj : j ∈ pairIdxSet a b n) (htop : n / a < j + (b - a)) :
    jMax a b n = j := by
  have hne : (pairIdxSet a b n).Nonempty := ⟨j, hj⟩
  rw [jMax, dite_eq_left hne]
  refine le_antisymm (Finset.max'_le _ _ _ fun i hi ↦ ?_) (Finset.le_max' _ j hj)
  by_contra! hji
  have hd_le := Nat.le_of_dvd (Nat.sub_pos_of_lt hji)
    (dvd_sub_of_mem_pairIdxSet ha hab hcop hj hi hji.le)
  have hi_le : i ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr ((mem_pairIdxSet ha).mp hi).1
  omega

private lemma jMin_mem {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b)
    (hn : a * b ≤ n) : jMin a b n ∈ pairIdxSet a b n := by
  have hne := pairIdxSet_nonempty ha hab hcop hn
  rw [jMin, dite_eq_left hne]; exact Finset.min'_mem _ hne

private lemma jMin_le {a b n j : ℕ} (hj : j ∈ pairIdxSet a b n) : jMin a b n ≤ j := by
  have hne : (pairIdxSet a b n).Nonempty := ⟨j, hj⟩
  rw [jMin, dite_eq_left hne]; exact Finset.min'_le _ j hj

private lemma jMin_pos {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b)
    (hn : a * b ≤ n) : 0 < jMin a b n := by
  have hmem := (mem_pairIdxSet ha).mp (jMin_mem ha hab hcop hn)
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos ha (ha.trans hab)) hn
  rcases eq_or_ne (jMin a b n) 0 with h0 | hne
  · exfalso; rw [h0, zero_mul] at hmem; omega
  · exact Nat.pos_of_ne_zero hne

private lemma jMin_near_bot {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b)
    (hn : a * b ≤ n) : jMin a b n * b < n + (b - a) * b := by
  by_contra! hge
  have hmem := (mem_pairIdxSet ha).mp (jMin_mem ha hab hcop hn)
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos ha (ha.trans hab)) hn
  have hd_lt : b - a < jMin a b n := lt_of_mul_lt_mul_right (by omega) (Nat.zero_le b)
  let i := jMin a b n - (b - a)
  have hi_add : i + (b - a) = jMin a b n := Nat.sub_add_cancel hd_lt.le
  have hi_mem : i ∈ pairIdxSet a b n := by
    rw [mem_pairIdxSet ha]
    refine ⟨(Nat.mul_le_mul_right a (Nat.sub_le _ _)).trans hmem.1, ?_, ?_⟩
    · have hmul : i * b + (b - a) * b = jMin a b n * b := by rw [← add_mul, hi_add]
      omega
    · obtain ⟨u, hu⟩ := hmem.2.2
      have h1 : i * a + (b - a) * a = jMin a b n * a := by rw [← add_mul, hi_add]
      have h2 : jMin a b n * a ≤ n := hmem.1
      exact ⟨u + a, by rw [Nat.mul_add]; omega⟩
  have hmin := jMin_le hi_mem
  have hd_pos : 0 < b - a := Nat.sub_pos_of_lt hab
  omega

private lemma jMin_eq_of_near_bot {a b n j : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hj : j ∈ pairIdxSet a b n) (hbot : j * b < n + (b - a) * b) :
    jMin a b n = j := by
  have hne : (pairIdxSet a b n).Nonempty := ⟨j, hj⟩
  rw [jMin, dite_eq_left hne]
  refine le_antisymm (Finset.min'_le _ j hj) (Finset.le_min' _ _ _ fun i hi ↦ ?_)
  by_contra! hij
  have hd_le := Nat.le_of_dvd (Nat.sub_pos_of_lt hij)
    (dvd_sub_of_mem_pairIdxSet ha hab hcop hi hj hij.le)
  have hmul : (i + (b - a)) * b ≤ j * b := Nat.mul_le_mul_right b (by omega)
  have hi_b : n ≤ i * b := ((mem_pairIdxSet ha).mp hi).2.1
  rw [add_mul] at hmul; omega

private lemma jMin_le_jMax {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b)
    (hn : a * b ≤ n) : jMin a b n ≤ jMax a b n :=
  jMin_le (jMax_mem ha hab hcop hn)

private lemma jMax_eq_jMin_add {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b)
    (hn : a * b ≤ n) :
    jMax a b n = jMin a b n + (pairLen a b n - 1) * (b - a) := by
  have hle := jMin_le_jMax ha hab hcop hn
  have hdvd := dvd_sub_of_mem_pairIdxSet ha hab hcop
    (jMin_mem ha hab hcop hn) (jMax_mem ha hab hcop hn) hle
  rw [pairLen, Nat.add_sub_cancel, Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hle]

private lemma pairIdxSet_eq_image {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hn : a * b ≤ n) :
    pairIdxSet a b n =
      (Finset.range (pairLen a b n)).image (fun r ↦ jMin a b n + r * (b - a)) := by
  have hd : 0 < b - a := Nat.sub_pos_of_lt hab
  have hmin_mem := (mem_pairIdxSet ha).mp (jMin_mem ha hab hcop hn)
  have hmax_mem := (mem_pairIdxSet ha).mp (jMax_mem ha hab hcop hn)
  have hjmax_eq := jMax_eq_jMin_add ha hab hcop hn
  ext j
  rw [Finset.mem_image]
  refine ⟨fun hj ↦ ?_, ?_⟩
  · have hmin_le := jMin_le hj
    have hle_max := le_jMax hj
    have hdvd := dvd_sub_of_mem_pairIdxSet ha hab hcop (jMin_mem ha hab hcop hn) hj hmin_le
    refine ⟨(j - jMin a b n) / (b - a), ?_, ?_⟩
    · rw [Finset.mem_range, pairLen]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · rw [Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hmin_le]
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_range, pairLen] at hr
    have hr_le : r ≤ pairLen a b n - 1 := by rw [pairLen]; omega
    have hj_le_max : jMin a b n + r * (b - a) ≤ jMax a b n := by
      rw [hjmax_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr_le) _
    have hja_le : (jMin a b n + r * (b - a)) * a ≤ n :=
      (Nat.mul_le_mul_right a hj_le_max).trans hmax_mem.1
    rw [mem_pairIdxSet ha]
    refine ⟨hja_le, hmin_mem.2.1.trans (Nat.mul_le_mul_right b (Nat.le_add_right _ _)), ?_⟩
    obtain ⟨u, hu⟩ := hmin_mem.2.2
    have hmin_a : jMin a b n * a ≤ n := hmin_mem.1
    have h1 : (jMin a b n + r * (b - a)) * a = jMin a b n * a + (b - a) * (r * a) := by ring
    rw [h1] at hja_le ⊢
    have hra_le : r * a ≤ u := Nat.le_of_mul_le_mul_left (by omega) hd
    exact ⟨u - r * a, by rw [Nat.mul_sub]; omega⟩

private lemma jMax_add_mul_left {a b n : ℕ} (m : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hn : a * b ≤ n) :
    jMax a b (n + a * m) = jMax a b n + m := by
  have hmem := (mem_pairIdxSet ha).mp (jMax_mem ha hab hcop hn)
  have htop := jMax_near_top ha hab hcop hn
  refine jMax_eq_of_near_top ha hab hcop ((mem_pairIdxSet ha).mpr ⟨?_, ?_, ?_⟩) ?_
  · have : (jMax a b n + m) * a = jMax a b n * a + a * m := by ring
    omega
  · have h1 : (jMax a b n + m) * b = jMax a b n * b + b * m := by ring
    have h2 : a * m ≤ b * m := Nat.mul_le_mul_right m hab.le
    omega
  · have h1 : (n + a * m) - (jMax a b n + m) * a = n - jMax a b n * a := by
      have : (jMax a b n + m) * a = jMax a b n * a + a * m := by ring
      omega
    rw [h1]; exact hmem.2.2
  · rw [Nat.add_mul_div_left _ _ ha]; omega

private lemma jMin_add_two_mul {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hn : a * b ≤ n) :
    jMin a b (n + 2 * a * b) = jMin a b n + 2 * a := by
  have hmem := (mem_pairIdxSet ha).mp (jMin_mem ha hab hcop hn)
  have hbot := jMin_near_bot ha hab hcop hn
  refine jMin_eq_of_near_bot ha hab hcop ((mem_pairIdxSet ha).mpr ⟨?_, ?_, ?_⟩) ?_
  · have h1 : (jMin a b n + 2 * a) * a = jMin a b n * a + 2 * a * a := by ring
    have h2 : 2 * a * a ≤ 2 * a * b := Nat.mul_le_mul_left (2 * a) hab.le
    omega
  · have : (jMin a b n + 2 * a) * b = jMin a b n * b + 2 * a * b := by ring
    omega
  · obtain ⟨u, hu⟩ := hmem.2.2
    have h1 : (jMin a b n + 2 * a) * a = jMin a b n * a + 2 * a * a := by ring
    have h2 : 2 * a * a + (b - a) * (2 * a) = 2 * a * b := by zify [hab.le]; ring
    have hja : jMin a b n * a ≤ n := hmem.1
    exact ⟨u + 2 * a, by rw [Nat.mul_add]; omega⟩
  · have : (jMin a b n + 2 * a) * b = jMin a b n * b + 2 * a * b := by ring
    omega

private lemma pairLen_add_two_mul {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hn : a * b ≤ n) :
    pairLen a b (n + 2 * a * b) = pairLen a b n + 2 := by
  have hle := jMin_le_jMax ha hab hcop hn
  have hd : 0 < b - a := Nat.sub_pos_of_lt hab
  have hm : n + 2 * a * b = n + a * (2 * b) := by ring
  rw [pairLen, hm, jMax_add_mul_left (2 * b) ha hab hcop hn, ← hm,
    jMin_add_two_mul ha hab hcop hn]
  have hsub : (jMax a b n + 2 * b) - (jMin a b n + 2 * a) =
      (jMax a b n - jMin a b n) + (b - a) * 2 := by omega
  rw [hsub, Nat.add_mul_div_left _ _ hd, pairLen]

private lemma int_sign_neg_one_pow (m : ℕ) : Int.sign ((-1 : ℤ) ^ m) = (-1 : ℤ) ^ m := by
  rcases Nat.even_or_odd m with hm | hm <;> rw [hm.neg_one_pow] <;> rfl

private lemma int_sign_neg_one_pow_mul_of_pos (m : ℕ) {x : ℤ} (hx : 0 < x) :
    Int.sign ((-1 : ℤ) ^ m * x) = (-1 : ℤ) ^ m := by
  rw [Int.sign_mul, int_sign_neg_one_pow, Int.sign_eq_one_of_pos hx, mul_one]

private lemma neg_one_pow_even_step {jMin d L r : ℕ} (hd : Even d) :
    (-1 : ℤ) ^ (jMin + r * d) = (-1 : ℤ) ^ (jMin + (L - 1) * d) := by
  obtain ⟨m, rfl⟩ := hd
  rw [pow_add, pow_add]
  have h1 : r * (m + m) = 2 * (r * m) := by ring
  have h2 : (L - 1) * (m + m) = 2 * ((L - 1) * m) := by ring
  rw [h1, h2, pow_mul, pow_mul]; norm_num

private lemma neg_one_pow_odd_step {jMin d L r : ℕ} (hd : Odd d) (hr : r < L) :
    (-1 : ℤ) ^ (jMin + r * d) =
      (-1 : ℤ) ^ (jMin + (L - 1) * d) * (-1 : ℤ) ^ (L - 1 - r) := by
  have h1 : (-1 : ℤ) ^ (jMin + r * d) = (-1 : ℤ) ^ jMin * (-1 : ℤ) ^ r := by
    rw [pow_add, mul_comm r d, pow_mul, hd.neg_one_pow]
  have h2 : (-1 : ℤ) ^ (jMin + (L - 1) * d) = (-1 : ℤ) ^ jMin * (-1 : ℤ) ^ (L - 1) := by
    rw [pow_add, mul_comm (L - 1) d, pow_mul, hd.neg_one_pow]
  have hpowL : (-1 : ℤ) ^ (L - 1) = (-1 : ℤ) ^ (L - 1 - r) * (-1 : ℤ) ^ r := by
    conv_lhs => rw [show L - 1 = (L - 1 - r) + r by omega]
    exact pow_add _ _ _
  rw [h1, h2, hpowL]
  calc (-1 : ℤ) ^ jMin * (-1 : ℤ) ^ r
      = (-1 : ℤ) ^ jMin * (((-1 : ℤ) * (-1 : ℤ)) ^ (L - 1 - r) * (-1 : ℤ) ^ r) := by norm_num
    _ = (-1 : ℤ) ^ jMin * ((-1 : ℤ) ^ (L - 1 - r) * (-1 : ℤ) ^ r) * (-1 : ℤ) ^ (L - 1 - r) := by
        rw [mul_pow]; ring

private lemma partSignedMoment_pair_eq_sum_range {a b k n : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hn : a * b ≤ n) :
    partSignedMoment {a, b} k n =
      ∑ r ∈ Finset.range (pairLen a b n),
        (-1 : ℤ) ^ (jMin a b n + r * (b - a)) * ((jMin a b n + r * (b - a) : ℕ) : ℤ) ^ k := by
  have hd : 0 < b - a := Nat.sub_pos_of_lt hab
  rw [partSignedMoment_pair_eq_sum ha hab k n, pairIdxSet_eq_image ha hab hcop hn]
  exact Finset.sum_image fun r₁ _ r₂ _ h ↦ Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)

private lemma alternating_tail_sum_pos {u : ℕ → ℤ} (hu0 : 0 < u 0) (hmono : StrictMono u) :
    ∀ L : ℕ, 1 ≤ L → 0 < ∑ r ∈ Finset.range L, (-1 : ℤ) ^ (L - 1 - r) * u r := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL
    rcases eq_or_lt_of_le hL with rfl | hL1
    · simp [hu0]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hL1) with rfl | hL2
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
        exact hmono Nat.zero_lt_one
      · set M := L - 2
        have hLM : L = M + 2 := by omega
        have hih := ih M (by omega) (by omega)
        rw [hLM, Finset.sum_range_succ, Finset.sum_range_succ]
        have hcongr :
            (∑ r ∈ Finset.range M, (-1 : ℤ) ^ (M + 2 - 1 - r) * u r) =
              ∑ r ∈ Finset.range M, (-1 : ℤ) ^ (M - 1 - r) * u r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          rw [show M + 2 - 1 - r = (M - 1 - r) + 2 by omega, pow_add]; ring
        have hstep : u M < u (M + 1) := hmono (Nat.lt_succ_self M)
        rw [hcongr, show M + 2 - 1 - M = 1 by omega, show M + 2 - 1 - (M + 1) = 0 by omega]
        linarith

private lemma alternating_tail_sum_one :
    ∀ L : ℕ, 1 ≤ L →
      (∑ r ∈ Finset.range L, (-1 : ℤ) ^ (L - 1 - r)) = if Even L then 0 else 1 := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL
    rcases eq_or_lt_of_le hL with rfl | hL1
    · decide
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hL1) with rfl | hL2
      · decide
      · set M := L - 2
        have hLM : L = M + 2 := by omega
        have hih := ih M (by omega) (by omega)
        rw [hLM, Finset.sum_range_succ, Finset.sum_range_succ]
        have hcongr :
            (∑ r ∈ Finset.range M, (-1 : ℤ) ^ (M + 2 - 1 - r)) =
              ∑ r ∈ Finset.range M, (-1 : ℤ) ^ (M - 1 - r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          rw [show M + 2 - 1 - r = (M - 1 - r) + 2 by omega, pow_add]; ring
        have heven : Even (M + 2) ↔ Even M := by simp [Nat.even_add]
        rw [hcongr, hih, show M + 2 - 1 - M = 1 by omega, show M + 2 - 1 - (M + 1) = 0 by omega]
        simp only [heven]; ring

private lemma sign_partSignedMoment_pair_pos {k a b n : ℕ} (hk : 0 < k) (ha : 0 < a)
    (hab : a < b) (hcop : Nat.Coprime a b) (hn : a * b ≤ n) :
    Int.sign (partSignedMoment {a, b} k n) = (-1 : ℤ) ^ jMax a b n := by
  have hd : 0 < b - a := Nat.sub_pos_of_lt hab
  have hjmax_eq := jMax_eq_jMin_add ha hab hcop hn
  have hjmin_pos := jMin_pos ha hab hcop hn
  have hL : 1 ≤ pairLen a b n := Nat.le_add_left 1 _
  rw [partSignedMoment_pair_eq_sum_range ha hab hcop hn]
  rcases Nat.even_or_odd (b - a) with hd_even | hd_odd
  · have hrew :
        (∑ r ∈ Finset.range (pairLen a b n),
            (-1 : ℤ) ^ (jMin a b n + r * (b - a)) * ((jMin a b n + r * (b - a) : ℕ) : ℤ) ^ k) =
          (-1 : ℤ) ^ jMax a b n *
            ∑ r ∈ Finset.range (pairLen a b n), ((jMin a b n + r * (b - a) : ℕ) : ℤ) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [neg_one_pow_even_step (L := pairLen a b n) hd_even, ← hjmax_eq]
    rw [hrew]
    refine int_sign_neg_one_pow_mul_of_pos _
      (Finset.sum_pos (fun r _ ↦ by positivity) (Finset.nonempty_range_iff.mpr (by omega)))
  · have hrew :
        (∑ r ∈ Finset.range (pairLen a b n),
            (-1 : ℤ) ^ (jMin a b n + r * (b - a)) * ((jMin a b n + r * (b - a) : ℕ) : ℤ) ^ k) =
          (-1 : ℤ) ^ jMax a b n *
            ∑ r ∈ Finset.range (pairLen a b n),
              (-1 : ℤ) ^ (pairLen a b n - 1 - r) *
                ((jMin a b n + r * (b - a) : ℕ) : ℤ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [neg_one_pow_odd_step hd_odd hr, ← hjmax_eq, mul_assoc]
    rw [hrew]
    refine int_sign_neg_one_pow_mul_of_pos _ ?_
    refine alternating_tail_sum_pos (by simp only [zero_mul, add_zero]; positivity)
      (fun r₁ r₂ hr ↦ ?_) _ hL
    have hlt : jMin a b n + r₁ * (b - a) < jMin a b n + r₂ * (b - a) :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hr hd) _
    exact_mod_cast Nat.pow_lt_pow_left hlt hk.ne'

private lemma sign_partSignedMoment_pair_zero {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hn : a * b ≤ n) :
    Int.sign (partSignedMoment {a, b} 0 n) =
      if Even (b - a) then (-1 : ℤ) ^ jMax a b n
      else if Even (pairLen a b n) then 0
      else (-1 : ℤ) ^ jMax a b n := by
  have hjmax_eq := jMax_eq_jMin_add ha hab hcop hn
  have hL : 1 ≤ pairLen a b n := Nat.le_add_left 1 _
  rw [partSignedMoment_pair_eq_sum_range ha hab hcop hn]
  simp only [pow_zero, mul_one]
  rcases Nat.even_or_odd (b - a) with hd_even | hd_odd
  · rw [ite_eq_left hd_even]
    have hrew :
        (∑ r ∈ Finset.range (pairLen a b n), (-1 : ℤ) ^ (jMin a b n + r * (b - a))) =
          (-1 : ℤ) ^ jMax a b n * (pairLen a b n : ℤ) := by
      calc (∑ r ∈ Finset.range (pairLen a b n), (-1 : ℤ) ^ (jMin a b n + r * (b - a)))
          = ∑ _r ∈ Finset.range (pairLen a b n), (-1 : ℤ) ^ jMax a b n :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [neg_one_pow_even_step (L := pairLen a b n) hd_even, ← hjmax_eq]
        _ = (-1 : ℤ) ^ jMax a b n * (pairLen a b n : ℤ) := by simp [mul_comm]
    rw [hrew]
    exact int_sign_neg_one_pow_mul_of_pos _ (by positivity)
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hd_odd)]
    have hrew :
        (∑ r ∈ Finset.range (pairLen a b n), (-1 : ℤ) ^ (jMin a b n + r * (b - a))) =
          (-1 : ℤ) ^ jMax a b n *
            ∑ r ∈ Finset.range (pairLen a b n), (-1 : ℤ) ^ (pairLen a b n - 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [neg_one_pow_odd_step hd_odd hr, ← hjmax_eq]
    rw [hrew, alternating_tail_sum_one _ hL]
    split_ifs <;> simp [int_sign_neg_one_pow]

/-- For coprime positive integers $0 < a < b$, the sign sequence
$(\mathrm{sign}(S_{\{a,b\}, 0}(n)))_{n \in \mathbb{N}}$ is eventually periodic with period
$2 a b$. -/
theorem eventuallyPeriodic_sign_partSignedMoment_pair_zero {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    ∃ N : ℕ, ∀ n ≥ N,
      Int.sign (partSignedMoment {a, b} 0 (n + 2 * a * b)) =
        Int.sign (partSignedMoment {a, b} 0 n) := by
  refine ⟨a * b, fun n hn ↦ ?_⟩
  have hn' : a * b ≤ n + 2 * a * b := hn.trans (Nat.le_add_right _ _)
  have hm : n + 2 * a * b = n + a * (2 * b) := by ring
  rw [sign_partSignedMoment_pair_zero ha hab hcop hn',
    sign_partSignedMoment_pair_zero ha hab hcop hn,
    pairLen_add_two_mul ha hab hcop hn, hm, jMax_add_mul_left (2 * b) ha hab hcop hn]
  have hpow : (-1 : ℤ) ^ (jMax a b n + 2 * b) = (-1 : ℤ) ^ jMax a b n := by
    rw [pow_add, pow_mul]; norm_num
  have heven : Even (pairLen a b n + 2) ↔ Even (pairLen a b n) := by simp [Nat.even_add]
  simp only [hpow, heven]

/-- `Filter.Eventually` form of eventual sign periodicity with period $2 a b$ for
$S_{\{a,b\}, 0}(n)$ when $0 < a < b$ and $\gcd(a, b) = 1$. -/
theorem eventually_sign_partSignedMoment_pair_zero {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    ∀ᶠ n in Filter.atTop,
      Int.sign (partSignedMoment {a, b} 0 (n + 2 * a * b)) =
        Int.sign (partSignedMoment {a, b} 0 n) :=
  Filter.eventually_atTop.mpr (eventuallyPeriodic_sign_partSignedMoment_pair_zero ha hab hcop)

/-- For $k > 0$ and coprime positive integers $0 < a < b$, the sign sequence
$(\mathrm{sign}(S_{\{a,b\}, k}(n)))_{n \in \mathbb{N}}$ is eventually periodic with period
$2 a (b - a)$. -/
theorem eventuallyPeriodic_sign_partSignedMoment_pair_pos {k a b : ℕ} (hk : 0 < k) (ha : 0 < a)
    (hab : a < b) (hcop : Nat.Coprime a b) :
    ∃ N : ℕ, ∀ n ≥ N,
      Int.sign (partSignedMoment {a, b} k (n + 2 * a * (b - a))) =
        Int.sign (partSignedMoment {a, b} k n) := by
  refine ⟨a * b, fun n hn ↦ ?_⟩
  have hn' : a * b ≤ n + 2 * a * (b - a) := hn.trans (Nat.le_add_right _ _)
  have hm : n + 2 * a * (b - a) = n + a * (2 * (b - a)) := by ring
  rw [sign_partSignedMoment_pair_pos hk ha hab hcop hn',
    sign_partSignedMoment_pair_pos hk ha hab hcop hn,
    hm, jMax_add_mul_left (2 * (b - a)) ha hab hcop hn, pow_add, pow_mul]
  norm_num

/-- `Filter.Eventually` form of eventual sign periodicity with period $2 a (b - a)$ for
$S_{\{a,b\}, k}(n)$ when $k > 0$, $0 < a < b$, and $\gcd(a, b) = 1$. -/
theorem eventually_sign_partSignedMoment_pair_pos {k a b : ℕ} (hk : 0 < k) (ha : 0 < a)
    (hab : a < b) (hcop : Nat.Coprime a b) :
    ∀ᶠ n in Filter.atTop,
      Int.sign (partSignedMoment {a, b} k (n + 2 * a * (b - a))) =
        Int.sign (partSignedMoment {a, b} k n) :=
  Filter.eventually_atTop.mpr (eventuallyPeriodic_sign_partSignedMoment_pair_pos hk ha hab hcop)

/-- For every $k \in \mathbb{N}$, the alternating inequality $(-1)^n S_{A,k}(n) \ge 0$ fails
infinitely often for $A = \{2, 3\}$: for every $N \in \mathbb{N}$ there exists $n \ge N$ with
$(-1)^n S_{\{2,3\}, k}(n) < 0$. -/
theorem exists_infinitely_many_neg_alternating_pair (k : ℕ) :
    ∀ N : ℕ, ∃ n ≥ N, (-1 : ℤ) ^ n * partSignedMoment {2, 3} k n < 0 := by
  intro N
  let m := N + 1
  let n := 12 * m + 2
  have ha : 0 < 2 := by decide
  have hab : 2 < 3 := by decide
  have hcop : Nat.Coprime 2 3 := by decide
  have hn6 : 2 * 3 ≤ n := by omega
  have hjmax : jMax 2 3 n = 6 * m + 1 :=
    jMax_eq_of_near_top ha hab hcop ((mem_pairIdxSet ha).mpr ⟨by omega, by omega, ⟨0, by omega⟩⟩)
      (by omega)
  have hjmin : jMin 2 3 n = 4 * m + 1 :=
    jMin_eq_of_near_bot ha hab hcop
      ((mem_pairIdxSet ha).mpr ⟨by omega, by omega, ⟨4 * m, by omega⟩⟩) (by omega)
  have hlen : pairLen 2 3 n = 2 * m + 1 := by rw [pairLen, hjmax, hjmin]; omega
  have hpow_jmax : (-1 : ℤ) ^ jMax 2 3 n = -1 := by
    rw [hjmax]; exact Odd.neg_one_pow ⟨3 * m, by ring⟩
  have hsgn : Int.sign (partSignedMoment {2, 3} k n) = -1 := by
    rcases eq_zero_or_pos k with rfl | hk
    · rw [sign_partSignedMoment_pair_zero ha hab hcop hn6, hlen, hpow_jmax]
      simp [Nat.not_even_iff_odd.mpr ⟨m, rfl⟩]
    · rw [sign_partSignedMoment_pair_pos hk ha hab hcop hn6, hpow_jmax]
  refine ⟨n, by omega, ?_⟩
  rw [Even.neg_one_pow ⟨6 * m + 1, by dsimp [n]; ring⟩, one_mul]
  simpa using hsgn

end Papers.arxiv_2202_05221
