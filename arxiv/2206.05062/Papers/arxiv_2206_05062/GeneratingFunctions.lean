module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Distinct Partitions and
   Some q-Binomial Summation Identities", arXiv:2206.05062 (v1),
   https://arxiv.org/abs/2206.05062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2206_05062.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Bivariate Generating Functions and Distinct Partition Identities (`arXiv:2206.05062v1`)

Constructs the bivariate generating functions in `PowerSeries (R⟦X⟧)` for $P(n, m, p)$ and
$Q(n, m, p)$ and proves all Section 3 summation identities of `arXiv:2206.05062v1`.

## Main declarations
- `Papers.«arxiv-2206.05062».partGenSeries`: bivariate generating series of $P(n, m, p)$.
- `Papers.«arxiv-2206.05062».distinctPartGenSeries`: bivariate generating series of $Q(n, m, p)$.
- `Papers.«arxiv-2206.05062».prod_one_sub_mul_partGenSeries`: cleared-denominator product
  identity for $P(n, m, p)$.
- `Papers.«arxiv-2206.05062».distinctPartGenSeries_eq_prod`: product identity for $Q(n, m, p)$.
- `Papers.«arxiv-2206.05062».boundedExactPartCount_eq_sum`: quadratic $P$/$Q$ convolution
  for $P(n, m, p)$.
- `Papers.«arxiv-2206.05062».boundedExactPartCount_succ_eq_sum_boundedAtMostDistinctPartCount`:
  convolution expression for $P(n + m, m, p + 1)$ via $Q^*$.
- `Papers.«arxiv-2206.05062».exactPartCount_add_eq_sum_maxDistinctPartCount`:
  recurrence expressing $P(n + p, p)$ via $Q_{\mathrm{most}}$.
- `Papers.«arxiv-2206.05062».partCount_eq_sum_distinctPartCount`:
  recurrence $P(n) = \sum_{k=0}^{\lfloor n/2 \rfloor} Q(n - 2k) P(k)$.
- `Papers.«arxiv-2206.05062».boundedExactDistinctPartCount_eq_sum`: alternating quadratic
  convolution for $Q(n, m, p)$.
- `Papers.«arxiv-2206.05062».boundedAtMostDistinctPartCount_eq_sum_boundedExactPartCount`:
  alternating convolution expression for $Q^*(n, m, p)$.
- `Papers.«arxiv-2206.05062».distinctPartCount_eq_sum_partCount`:
  alternating double-sum expression for $Q(n)$.
- `Papers.«arxiv-2206.05062».sum_boundedExactDistinctPartCount_mul_boundedExactPartCount_third`:
  cubic $Q$/$P$ summation identity with cosine weights.
- `Papers.«arxiv-2206.05062».sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_third`:
  dual cubic $P$/$Q$ summation identity with cosine weights.
- `Papers.«arxiv-2206.05062».sum_boundedExactDistinctPartCount_mul_boundedExactPartCount_fourth`:
  quartic-to-quadratic $Q$/$P$ identity.
- `Papers.«arxiv-2206.05062».sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_fourth`:
  dual quartic-to-quadratic $P$/$Q$ identity.
- `Papers.«arxiv-2206.05062».sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_eq_delta`:
  alternating orthogonality of $P$ and $Q$.

## Source correspondence
- `main.tex` (`arXiv:2206.05062v1`): Section 3, Equations
  (3.2)–(3.3) (`\label{gen1}`, `\label{gen2}`), Theorem 3.1 (`\label{theorem1}`, Eq. (3.4)),
  Theorem 3.2 (`\label{theorem2}`, Eq. (3.9)), Equations (3.12)–(3.13), Theorem 3.3
  (`\label{theorem3}`, Eq. (3.14)), Equations (3.18)–(3.19), Theorem 3.4 (`\label{theorem6}`,
  Eq. (3.20)), Theorem 3.5 (`\label{theorem7}`, Eq. (3.25)), Theorem 3.6 (`\label{theorem8}`,
  Eq. (3.29)), Theorem 3.7 (`\label{theorem9}`, Eq. (3.31)), and Theorem 3.8 (`\label{simple}`,
  Eq. (3.33)).
-/

public section

namespace Papers.arxiv_2206_05062

open Finset
open scoped PowerSeries

/-! ### Bivariate Generating Functions (`main.tex` Eqs. (3.2)–(3.3)) -/

/-- Bivariate formal power series $\sum_{m=0}^\infty \sum_{n=0}^\infty P(n, m, p) X^n Y^m$ in
`PowerSeries (R⟦X⟧)` enumerating partitions into $m$ parts each at most $p$. -/
noncomputable def partGenSeries (R : Type*) [Semiring R] (p : ℕ) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun m ↦ PowerSeries.mk fun n ↦ (boundedExactPartCount n m p : R)

/-- Definitional unfolding of `partGenSeries`. -/
theorem partGenSeries_def (R : Type*) [Semiring R] (p : ℕ) :
    partGenSeries R p =
      PowerSeries.mk fun m ↦ PowerSeries.mk fun n ↦ (boundedExactPartCount n m p : R) := by
  ext m n; simp [partGenSeries]

/-- Coefficient of $Y^m$ in `partGenSeries R p`. -/
@[simp]
theorem coeff_partGenSeries (R : Type*) [Semiring R] (p m : ℕ) :
    PowerSeries.coeff m (partGenSeries R p) =
      PowerSeries.mk fun n ↦ (boundedExactPartCount n m p : R) :=
  PowerSeries.coeff_mk m _

/-- Coefficient of $X^n Y^m$ in `partGenSeries R p`. -/
theorem coeff_coeff_partGenSeries (R : Type*) [Semiring R] (p m n : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m (partGenSeries R p)) =
      (boundedExactPartCount n m p : R) := by
  simp

/-- Bivariate formal power series $\sum_{m=0}^\infty \sum_{n=0}^\infty Q(n, m, p) X^n Y^m$ in
`PowerSeries (R⟦X⟧)` enumerating partitions into $m$ distinct parts each at most $p$. -/
noncomputable def distinctPartGenSeries (R : Type*) [Semiring R] (p : ℕ) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun m ↦ PowerSeries.mk fun n ↦ (boundedExactDistinctPartCount n m p : R)

/-- Definitional unfolding of `distinctPartGenSeries`. -/
theorem distinctPartGenSeries_def (R : Type*) [Semiring R] (p : ℕ) :
    distinctPartGenSeries R p =
      PowerSeries.mk fun m ↦ PowerSeries.mk fun n ↦ (boundedExactDistinctPartCount n m p : R) := by
  ext m n; simp [distinctPartGenSeries]

/-- Coefficient of $Y^m$ in `distinctPartGenSeries R p`. -/
@[simp]
theorem coeff_distinctPartGenSeries (R : Type*) [Semiring R] (p m : ℕ) :
    PowerSeries.coeff m (distinctPartGenSeries R p) =
      PowerSeries.mk fun n ↦ (boundedExactDistinctPartCount n m p : R) :=
  PowerSeries.coeff_mk m _

/-- Coefficient of $X^n Y^m$ in `distinctPartGenSeries R p`. -/
theorem coeff_coeff_distinctPartGenSeries (R : Type*) [Semiring R] (p m n : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m (distinctPartGenSeries R p)) =
      (boundedExactDistinctPartCount n m p : R) := by
  simp

/-! ### Pascal-Like Recurrences and Product Formulas (`main.tex` Eqs. (3.2)–(3.3)) -/

private lemma card_split_mem {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    #{x ∈ S | ¬ P x} + #{x ∈ S | P x} = #S := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_filter] at hx1 hx2; exact hx1.2 hx2.2

private lemma boundedExactPartCount_succ_right (n m p : ℕ) :
    boundedExactPartCount n m (p + 1) =
      boundedExactPartCount n m p +
        if 1 ≤ m ∧ p + 1 ≤ n then boundedExactPartCount (n - (p + 1)) (m - 1) (p + 1) else 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · by_cases hpn : p + 1 ≤ n
    · have hcond : 1 ≤ m ∧ p + 1 ≤ n := ⟨Nat.one_le_iff_ne_zero.mpr hm0, hpn⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, boundedExactPartCount_def,
        boundedExactPartCount_def, boundedExactPartCount_def]
      let S : Finset (Nat.Partition n) :=
        {μ : Nat.Partition n | μ.parts.card = m ∧ ∀ x ∈ μ.parts, x ≤ p + 1}
      have hsplit := card_split_mem S (fun μ ↦ p + 1 ∈ μ.parts)
      have hnot : #{μ ∈ S | ¬ p + 1 ∈ μ.parts} =
          #{μ : Nat.Partition n | μ.parts.card = m ∧ ∀ x ∈ μ.parts, x ≤ p} := by
        congr 1; ext μ
        simp only [S, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨⟨hc, hle⟩, hmem⟩ ↦ ⟨hc, fun x hx ↦ ?_⟩,
          fun ⟨hc, hle⟩ ↦ ⟨⟨hc, fun x hx ↦ Nat.le_succ_of_le (hle x hx)⟩, fun hmem ↦ by
            have := hle _ hmem; omega⟩⟩
        have := hle x hx
        have hne : x ≠ p + 1 := fun heq ↦ hmem (heq ▸ hx)
        omega
      have hhas : #{μ ∈ S | p + 1 ∈ μ.parts} =
          #{ν : Nat.Partition (n - (p + 1)) |
            ν.parts.card = m - 1 ∧ ∀ x ∈ ν.parts, x ≤ p + 1} := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun μ ↦
              have hμ := mem_filter.mp μ.2
              have hS := mem_filter.mp hμ.1
              have hcons := Multiset.cons_erase hμ.2
              have hsum : (μ.1.parts.erase (p + 1)).sum = n - (p + 1) := by
                have hs := congrArg Multiset.sum hcons
                rw [Multiset.sum_cons, μ.1.parts_sum] at hs
                omega
              have hcard : (μ.1.parts.erase (p + 1)).card = m - 1 := by
                have hc := congrArg Multiset.card hcons
                rw [Multiset.card_cons, hS.2.1] at hc
                omega
              ⟨{ parts := μ.1.parts.erase (p + 1)
                 parts_pos := fun hx ↦ μ.1.parts_pos (Multiset.mem_of_mem_erase hx)
                 parts_sum := hsum },
               mem_filter.mpr ⟨mem_univ _, hcard, fun x hx ↦
                 hS.2.2 x (Multiset.mem_of_mem_erase hx)⟩⟩
            invFun := fun ν ↦
              have hν := mem_filter.mp ν.2
              have hsum : ((p + 1) ::ₘ ν.1.parts).sum = n := by
                rw [Multiset.sum_cons, ν.1.parts_sum]
                omega
              ⟨{ parts := (p + 1) ::ₘ ν.1.parts
                 parts_pos := fun hx ↦ by
                   rcases Multiset.mem_cons.mp hx with rfl | hx'
                   · omega
                   · exact ν.1.parts_pos hx'
                 parts_sum := hsum },
               mem_filter.mpr
                 ⟨mem_filter.mpr ⟨mem_univ _,
                    by rw [Multiset.card_cons, hν.2.1]; omega,
                    fun x hx ↦ by
                      rcases Multiset.mem_cons.mp hx with rfl | hx'
                      · exact le_rfl
                      · exact hν.2.2 x hx'⟩,
                  Multiset.mem_cons_self _ _⟩⟩
            left_inv := fun μ ↦ by
              apply Subtype.ext; apply Nat.Partition.ext
              exact Multiset.cons_erase (mem_filter.mp μ.2).2
            right_inv := fun ν ↦ by
              apply Subtype.ext; apply Nat.Partition.ext
              exact Multiset.erase_cons_head (p + 1) ν.1.parts }
      rw [← hsplit, hnot, hhas]
    · have hcond : ¬ (1 ≤ m ∧ p + 1 ≤ n) := fun h ↦ hpn h.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, add_zero, boundedExactPartCount_def,
        boundedExactPartCount_def]
      congr 1; ext μ
      simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]
      intro _
      refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ Nat.le_succ_of_le (h x hx)⟩
      have := Nat.Partition.le_of_mem_parts hx
      omega

private lemma boundedExactDistinctPartCount_succ_right (n m p : ℕ) :
    boundedExactDistinctPartCount n m (p + 1) =
      boundedExactDistinctPartCount n m p +
        if 1 ≤ m ∧ p + 1 ≤ n then boundedExactDistinctPartCount (n - (p + 1)) (m - 1) p else 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · by_cases hpn : p + 1 ≤ n
    · have hcond : 1 ≤ m ∧ p + 1 ≤ n := ⟨Nat.one_le_iff_ne_zero.mpr hm0, hpn⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, boundedExactDistinctPartCount_def,
        boundedExactDistinctPartCount_def, boundedExactDistinctPartCount_def]
      let S : Finset (Nat.Partition n) :=
        {μ ∈ Nat.Partition.distincts n | μ.parts.card = m ∧ ∀ x ∈ μ.parts, x ≤ p + 1}
      have hsplit := card_split_mem S (fun μ ↦ p + 1 ∈ μ.parts)
      have hnot : #{μ ∈ S | ¬ p + 1 ∈ μ.parts} =
          #{μ ∈ Nat.Partition.distincts n | μ.parts.card = m ∧ ∀ x ∈ μ.parts, x ≤ p} := by
        congr 1; ext μ
        simp only [S, mem_filter]
        refine ⟨fun ⟨⟨hd, hc, hle⟩, hmem⟩ ↦ ⟨hd, hc, fun x hx ↦ ?_⟩,
          fun ⟨hd, hc, hle⟩ ↦ ⟨⟨hd, hc, fun x hx ↦ Nat.le_succ_of_le (hle x hx)⟩, fun hmem ↦ by
            have := hle _ hmem; omega⟩⟩
        have := hle x hx
        have hne : x ≠ p + 1 := fun heq ↦ hmem (heq ▸ hx)
        omega
      have hhas : #{μ ∈ S | p + 1 ∈ μ.parts} =
          #{ν ∈ Nat.Partition.distincts (n - (p + 1)) |
            ν.parts.card = m - 1 ∧ ∀ x ∈ ν.parts, x ≤ p} := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun μ ↦
              have hμ := mem_filter.mp μ.2
              have hS := mem_filter.mp hμ.1
              have hnodup : μ.1.parts.Nodup := (mem_filter.mp hS.1).2
              have hcons := Multiset.cons_erase hμ.2
              have hsum : (μ.1.parts.erase (p + 1)).sum = n - (p + 1) := by
                have hs := congrArg Multiset.sum hcons
                rw [Multiset.sum_cons, μ.1.parts_sum] at hs
                omega
              have hcard : (μ.1.parts.erase (p + 1)).card = m - 1 := by
                have hc := congrArg Multiset.card hcons
                rw [Multiset.card_cons, hS.2.1] at hc
                omega
              have hnotmem : p + 1 ∉ μ.1.parts.erase (p + 1) :=
                Multiset.Nodup.notMem_erase hnodup
              ⟨{ parts := μ.1.parts.erase (p + 1)
                 parts_pos := fun hx ↦ μ.1.parts_pos (Multiset.mem_of_mem_erase hx)
                 parts_sum := hsum },
               mem_filter.mpr
                 ⟨mem_filter.mpr ⟨mem_univ _, hnodup.erase _⟩,
                  hcard, fun x hx ↦ by
                    have hle := hS.2.2 x (Multiset.mem_of_mem_erase hx)
                    have hne : x ≠ p + 1 := fun heq ↦ hnotmem (heq ▸ hx)
                    omega⟩⟩
            invFun := fun ν ↦
              have hν := mem_filter.mp ν.2
              have hnodup : ν.1.parts.Nodup := (mem_filter.mp hν.1).2
              have hnotmem : p + 1 ∉ ν.1.parts := fun hmem ↦ by
                have := hν.2.2 _ hmem; omega
              have hsum : ((p + 1) ::ₘ ν.1.parts).sum = n := by
                rw [Multiset.sum_cons, ν.1.parts_sum]
                omega
              ⟨{ parts := (p + 1) ::ₘ ν.1.parts
                 parts_pos := fun hx ↦ by
                   rcases Multiset.mem_cons.mp hx with rfl | hx'
                   · omega
                   · exact ν.1.parts_pos hx'
                 parts_sum := hsum },
               mem_filter.mpr
                 ⟨mem_filter.mpr
                    ⟨mem_filter.mpr ⟨mem_univ _, Multiset.nodup_cons.mpr ⟨hnotmem, hnodup⟩⟩,
                     by rw [Multiset.card_cons, hν.2.1]; omega,
                     fun x hx ↦ by
                       rcases Multiset.mem_cons.mp hx with rfl | hx'
                       · exact le_rfl
                       · exact Nat.le_succ_of_le (hν.2.2 x hx')⟩,
                  Multiset.mem_cons_self _ _⟩⟩
            left_inv := fun μ ↦ by
              apply Subtype.ext; apply Nat.Partition.ext
              exact Multiset.cons_erase (mem_filter.mp μ.2).2
            right_inv := fun ν ↦ by
              apply Subtype.ext; apply Nat.Partition.ext
              exact Multiset.erase_cons_head (p + 1) ν.1.parts }
      rw [← hsplit, hnot, hhas]
    · have hcond : ¬ (1 ≤ m ∧ p + 1 ≤ n) := fun h ↦ hpn h.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, add_zero, boundedExactDistinctPartCount_def,
        boundedExactDistinctPartCount_def]
      congr 1; ext μ
      simp only [mem_filter, and_congr_right_iff]
      intro _ _
      refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ Nat.le_succ_of_le (h x hx)⟩
      have := Nat.Partition.le_of_mem_parts hx
      omega

private lemma partGenSeries_zero (R : Type*) [Semiring R] : partGenSeries R 0 = 1 := by
  ext m n
  simp only [coeff_coeff_partGenSeries, boundedExactPartCount_zero_right, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, PowerSeries.coeff_one]
  split_ifs with h1 h2 h2 <;> simp_all

private lemma distinctPartGenSeries_zero (R : Type*) [Semiring R] :
    distinctPartGenSeries R 0 = 1 := by
  ext m n
  simp only [coeff_coeff_distinctPartGenSeries, boundedExactDistinctPartCount_zero_right,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, PowerSeries.coeff_one]
  split_ifs with h1 h2 h2 <;> simp_all

private lemma coeff_succ_X_mul {A : Type*} [Semiring A] (F : PowerSeries A) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.X * F) = PowerSeries.coeff m F := by
  simp

private lemma coeff_X_pow_mul_ite {A : Type*} [Semiring A] (k n : ℕ) (F : PowerSeries A) :
    PowerSeries.coeff n (PowerSeries.X ^ k * F) =
      if k ≤ n then PowerSeries.coeff (n - k) F else 0 := by
  by_cases h : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, PowerSeries.coeff_X_pow_mul]
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr fun h' ↦ by have := Finset.mem_antidiagonal.mp hx; omega, zero_mul]

private lemma one_sub_mul_partGenSeries_succ (R : Type*) [Ring R] (p : ℕ) :
    (1 - PowerSeries.C (PowerSeries.X ^ (p + 1)) * PowerSeries.X) * partGenSeries R (p + 1) =
      partGenSeries R p := by
  ext m n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    simp
  | succ m =>
    rw [coeff_succ_X_mul, map_sub, coeff_X_pow_mul_ite, coeff_coeff_partGenSeries,
      coeff_coeff_partGenSeries, coeff_coeff_partGenSeries, boundedExactPartCount_succ_right]
    simp only [le_add_iff_nonneg_left, zero_le, true_and, Nat.add_sub_cancel]
    split_ifs with hpn <;> push_cast
    · exact add_sub_cancel_right _ _
    · simp

private lemma distinctPartGenSeries_succ (R : Type*) [Semiring R] (p : ℕ) :
    distinctPartGenSeries R (p + 1) =
      (1 + PowerSeries.C (PowerSeries.X ^ (p + 1)) * PowerSeries.X) *
        distinctPartGenSeries R p := by
  ext m n
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    simp
  | succ m =>
    rw [coeff_succ_X_mul, map_add, coeff_X_pow_mul_ite,
      coeff_coeff_distinctPartGenSeries, coeff_coeff_distinctPartGenSeries,
      coeff_coeff_distinctPartGenSeries, boundedExactDistinctPartCount_succ_right]
    simp only [le_add_iff_nonneg_left, zero_le, true_and, Nat.add_sub_cancel]
    split_ifs with hpn <;> push_cast
    · rfl
    · simp

/-- Cleared-denominator bivariate generating function identity for $P(n, m, p)$ over any
commutative ring `R`:
$\left(\prod_{j=1}^p (1 - z q^j)\right) \sum_{n, m \ge 0} P(n, m, p) q^n z^m = 1$. -/
theorem prod_one_sub_mul_partGenSeries (R : Type*) [CommRing R] (p : ℕ) :
    (∏ j ∈ Finset.Icc 1 p, (1 - PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X)) *
      partGenSeries R p = 1 := by
  induction p with
  | zero =>
    simp [partGenSeries_zero]
  | succ p ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 p), mul_assoc,
      one_sub_mul_partGenSeries_succ, ih]

/-- Bivariate product identity for the distinct-partition generating function over any
commutative semiring `R`:
$\sum_{n, m \ge 0} Q(n, m, p) q^n z^m = \prod_{j=1}^p (1 + z q^j)$. -/
theorem distinctPartGenSeries_eq_prod (R : Type*) [CommSemiring R] (p : ℕ) :
    distinctPartGenSeries R p =
      ∏ j ∈ Finset.Icc 1 p, (1 + PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X) := by
  induction p with
  | zero =>
    simp [distinctPartGenSeries_zero]
  | succ p ih =>
    rw [distinctPartGenSeries_succ, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 p), mul_comm]

/-! ### Bivariate Substitution and Cauchy Product Extraction -/

private noncomputable def expandRingHom (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    R⟦X⟧ →+* R⟦X⟧ :=
  (PowerSeries.expand r hr (R := R)).toRingHom

private noncomputable def bivarSub {R : Type*} [CommRing R] (c : R) (r : ℕ) (hr : r ≠ 0) :
    PowerSeries (R⟦X⟧) →+* PowerSeries (R⟦X⟧) :=
  (expandRingHom (R⟦X⟧) r hr).comp
    ((PowerSeries.rescale (PowerSeries.C c)).comp (PowerSeries.map (expandRingHom R r hr)))

private lemma coeff_coeff_bivarSub {R : Type*} [CommRing R]
    (c : R) (r : ℕ) (hr : r ≠ 0) (F : PowerSeries (R⟦X⟧)) (n m : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m (bivarSub c r hr F)) =
      if r ∣ n ∧ r ∣ m then
        c ^ (m / r) * PowerSeries.coeff (n / r) (PowerSeries.coeff (m / r) F)
      else 0 := by
  change PowerSeries.coeff n
    (PowerSeries.coeff m (PowerSeries.expand r hr (R := R⟦X⟧)
      (PowerSeries.rescale (PowerSeries.C c)
        (PowerSeries.map (expandRingHom R r hr) F)))) = _
  rw [PowerSeries.coeff_expand]
  split_ifs with hm hn hn
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, ← map_pow, PowerSeries.coeff_C_mul]
    change c ^ (m / r) * PowerSeries.coeff n (PowerSeries.expand r hr (R := R) _) = _
    rw [PowerSeries.coeff_expand, ite_eq_left_iff.mpr fun h ↦ absurd hn.1 h]
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, ← map_pow, PowerSeries.coeff_C_mul]
    change c ^ (m / r) * PowerSeries.coeff n (PowerSeries.expand r hr (R := R) _) = _
    rw [PowerSeries.coeff_expand, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h, hm⟩ hn, mul_zero]
  · exact absurd hn.2 hm
  · rfl

private lemma bivarSub_C_X_pow_mul_X {R : Type*} [CommRing R]
    (c : R) (r : ℕ) (hr : r ≠ 0) (j : ℕ) :
    bivarSub c r hr (PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X) =
      PowerSeries.C (PowerSeries.C c * PowerSeries.X ^ (r * j)) * PowerSeries.X ^ r := by
  have h1 : PowerSeries.map (expandRingHom R r hr)
      (PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X) =
      PowerSeries.C (PowerSeries.X ^ (r * j)) * PowerSeries.X := by
    rw [map_mul, PowerSeries.map_C, PowerSeries.map_X]
    change PowerSeries.C (PowerSeries.expand r hr (R := R) (PowerSeries.X ^ j)) *
      PowerSeries.X = _
    rw [map_pow, PowerSeries.expand_X, ← pow_mul]
  have h2 : PowerSeries.rescale (PowerSeries.C c)
      (PowerSeries.C (PowerSeries.X ^ (r * j)) * PowerSeries.X) =
      PowerSeries.C (PowerSeries.C c * PowerSeries.X ^ (r * j)) * PowerSeries.X := by
    rw [map_mul, PowerSeries.rescale_X, map_mul]
    have hrc : PowerSeries.rescale (PowerSeries.C c)
        (PowerSeries.C (PowerSeries.X ^ (r * j))) = PowerSeries.C (PowerSeries.X ^ (r * j)) := by
      ext k
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hrc]
    ring
  change PowerSeries.expand r hr (R := R⟦X⟧)
    (PowerSeries.rescale (PowerSeries.C c)
      (PowerSeries.map (expandRingHom R r hr)
        (PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X))) = _
  rw [h1, h2, map_mul, PowerSeries.expand_C, PowerSeries.expand_X]

private lemma bivarSub_one_sub {R : Type*} [CommRing R]
    (c : R) (r : ℕ) (hr : r ≠ 0) (j : ℕ) :
    bivarSub c r hr (1 - PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X) =
      1 - PowerSeries.C (PowerSeries.C c * PowerSeries.X ^ (r * j)) * PowerSeries.X ^ r := by
  rw [map_sub, map_one, bivarSub_C_X_pow_mul_X]

private lemma bivarSub_one_add {R : Type*} [CommRing R]
    (c : R) (r : ℕ) (hr : r ≠ 0) (j : ℕ) :
    bivarSub c r hr (1 + PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X) =
      1 + PowerSeries.C (PowerSeries.C c * PowerSeries.X ^ (r * j)) * PowerSeries.X ^ r := by
  rw [map_add, map_one, bivarSub_C_X_pow_mul_X]

private lemma range_succ_eq_Icc_zero (n : ℕ) : Finset.range (n + 1) = Finset.Icc 0 n := by
  ext x; simp only [mem_range, mem_Icc]; omega

private lemma sum_Icc_reflect {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 0 n, f k = ∑ k ∈ Finset.Icc 0 n, f (n - k) := by
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le n k⟩)
    (fun a ha b hb h ↦ by
      have := (mem_Icc.mp ha).2; have := (mem_Icc.mp hb).2; omega)
    (fun k hk ↦ ⟨n - k, mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le n k⟩, by
      have := (mem_Icc.mp hk).2; omega⟩)
    (fun k hk ↦ by
      have := (mem_Icc.mp hk).2
      rw [Nat.sub_sub_self this])

private lemma coeff_coeff_mul {R : Type*} [Semiring R] (F G : PowerSeries (R⟦X⟧)) (n m : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m (F * G)) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 m,
        PowerSeries.coeff (n - k) (PowerSeries.coeff (m - l) F) *
          PowerSeries.coeff k (PowerSeries.coeff l G) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a F * PowerSeries.coeff b G) m,
    range_succ_eq_Icc_zero,
    sum_Icc_reflect m (fun x ↦ PowerSeries.coeff x F * PowerSeries.coeff (m - x) G),
    map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Nat.sub_sub_self (mem_Icc.mp hl).2, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (PowerSeries.coeff (m - l) F) *
        PowerSeries.coeff b (PowerSeries.coeff l G)) n,
    range_succ_eq_Icc_zero,
    sum_Icc_reflect n
      (fun x ↦ PowerSeries.coeff x (PowerSeries.coeff (m - l) F) *
        PowerSeries.coeff (n - x) (PowerSeries.coeff l G))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.sub_sub_self (mem_Icc.mp hk).2]

private lemma sum_Icc_ite_dvd {α : Type*} [AddCommMonoid α] (n r : ℕ) (hr : r ≠ 0) (g : ℕ → α) :
    ∑ k ∈ Finset.Icc 0 n, (if r ∣ k then g k else 0) =
      ∑ k' ∈ Finset.Icc 0 (n / r), g (r * k') := by
  rw [← Finset.sum_filter]
  symm
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  refine Finset.sum_bij (fun k' _ ↦ r * k')
    (fun k' hk' ↦ mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.zero_le _, by
        have h := (Nat.le_div_iff_mul_le hrpos).mp (mem_Icc.mp hk').2
        rwa [mul_comm]⟩,
       dvd_mul_right r k'⟩)
    (fun a _ b _ hab ↦ Nat.eq_of_mul_eq_mul_left hrpos hab)
    (fun k hk ↦ by
      obtain ⟨hkIcc, q, rfl⟩ := mem_filter.mp hk
      exact ⟨q, mem_Icc.mpr ⟨Nat.zero_le _,
        (Nat.le_div_iff_mul_le hrpos).mpr (by
          have h := (mem_Icc.mp hkIcc).2
          rwa [mul_comm])⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma coeff_coeff_mul_bivarSub {R : Type*} [CommRing R]
    (F G : PowerSeries (R⟦X⟧)) (c : R) (r : ℕ) (hr : r ≠ 0) (n m : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m (F * bivarSub c r hr G)) =
      ∑ k ∈ Finset.Icc 0 (n / r), ∑ l ∈ Finset.Icc 0 (m / r),
        c ^ l * PowerSeries.coeff (n - r * k) (PowerSeries.coeff (m - r * l) F) *
          PowerSeries.coeff k (PowerSeries.coeff l G) := by
  rw [coeff_coeff_mul]
  have hinner : ∀ k ∈ Finset.Icc 0 n,
      (∑ l ∈ Finset.Icc 0 m,
        PowerSeries.coeff (n - k) (PowerSeries.coeff (m - l) F) *
          PowerSeries.coeff k (PowerSeries.coeff l (bivarSub c r hr G))) =
      if r ∣ k then
        ∑ l' ∈ Finset.Icc 0 (m / r),
          c ^ l' * PowerSeries.coeff (n - k) (PowerSeries.coeff (m - r * l') F) *
            PowerSeries.coeff (k / r) (PowerSeries.coeff l' G)
      else 0 := by
    intro k _
    by_cases hk : r ∣ k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      have hterm : ∀ l ∈ Finset.Icc 0 m,
          PowerSeries.coeff (n - k) (PowerSeries.coeff (m - l) F) *
            PowerSeries.coeff k (PowerSeries.coeff l (bivarSub c r hr G)) =
          if r ∣ l then
            c ^ (l / r) * PowerSeries.coeff (n - k) (PowerSeries.coeff (m - l) F) *
              PowerSeries.coeff (k / r) (PowerSeries.coeff (l / r) G)
          else 0 := by
        intro l _
        rw [coeff_coeff_bivarSub]
        by_cases hl : r ∣ l
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, hl⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd hl h]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hl,
            ite_eq_right_iff.mpr fun h ↦ absurd h hl, mul_zero]
      rw [Finset.sum_congr rfl hterm, sum_Icc_ite_dvd m r hr]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [coeff_coeff_bivarSub, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk, mul_zero]
  rw [Finset.sum_congr rfl hinner, sum_Icc_ite_dvd n r hr]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr)]

private noncomputable def prodOneSubSeries (R : Type*) [CommRing R] (p : ℕ) :
    PowerSeries (R⟦X⟧) :=
  ∏ j ∈ Finset.Icc 1 p, (1 - PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X)

private lemma prodOneSubSeries_mul_partGenSeries (R : Type*) [CommRing R] (p : ℕ) :
    prodOneSubSeries R p * partGenSeries R p = 1 :=
  prod_one_sub_mul_partGenSeries R p

private lemma bivarSub_prodOneSubSeries_mul_partGenSeries {R : Type*} [CommRing R]
    (c : R) (r : ℕ) (hr : r ≠ 0) (p : ℕ) :
    bivarSub c r hr (prodOneSubSeries R p) * bivarSub c r hr (partGenSeries R p) = 1 := by
  rw [← map_mul, prodOneSubSeries_mul_partGenSeries, map_one]

/-! ### Bivariate Convolution Theorems -/

/-- Quadratic $Q$/$P$ convolution identity:
$P(n, m, p) = \sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{l=0}^{\lfloor m/2 \rfloor}
Q(n - 2k, m - 2l, p) P(k, l, p)$. -/
theorem boundedExactPartCount_eq_sum (n m p : ℕ) :
    boundedExactPartCount n m p =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2),
        boundedExactDistinctPartCount (n - 2 * k) (m - 2 * l) p *
          boundedExactPartCount k l p := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  let P := partGenSeries ℤ p
  let Q := distinctPartGenSeries ℤ p
  have hprod : prodOneSubSeries ℤ p * Q = bivarSub (1 : ℤ) 2 h2 (prodOneSubSeries ℤ p) := by
    dsimp only [Q, prodOneSubSeries]
    rw [distinctPartGenSeries_eq_prod, ← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [bivarSub_one_sub]
    simp only [map_one, one_mul]
    have hpow : (PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X : PowerSeries (ℤ⟦X⟧)) ^ 2 =
        PowerSeries.C (PowerSeries.X ^ (2 * j)) * PowerSeries.X ^ 2 := by
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j 2]
    linear_combination -hpow
  have hseries : P = Q * bivarSub (1 : ℤ) 2 h2 P := by
    calc
      P = P * (bivarSub (1 : ℤ) 2 h2 (prodOneSubSeries ℤ p) *
            bivarSub (1 : ℤ) 2 h2 P) := by
            rw [bivarSub_prodOneSubSeries_mul_partGenSeries, mul_one]
      _ = (prodOneSubSeries ℤ p * Q) * P * bivarSub (1 : ℤ) 2 h2 P := by rw [← hprod]; ring
      _ = (prodOneSubSeries ℤ p * P) * (Q * bivarSub (1 : ℤ) 2 h2 P) := by ring
      _ = Q * bivarSub (1 : ℤ) 2 h2 P := by rw [prodOneSubSeries_mul_partGenSeries, one_mul]
  have hcoeff := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F)) hseries
  rw [coeff_coeff_partGenSeries, coeff_coeff_mul_bivarSub] at hcoeff
  simp only [P, Q, coeff_coeff_distinctPartGenSeries, coeff_coeff_partGenSeries, one_pow,
    one_mul] at hcoeff
  exact_mod_cast hcoeff

private lemma mul_two_le_of_le_div {l m : ℕ} (h : l ≤ m / 2) : 2 * l ≤ m := by omega
private lemma mul_three_le_of_le_div {l m : ℕ} (h : l ≤ m / 3) : 3 * l ≤ m := by omega
private lemma mul_four_le_of_le_div {l m : ℕ} (h : l ≤ m / 4) : 4 * l ≤ m := by omega

/-- Alternating quadratic $P$/$Q$ convolution identity:
$Q(n, m, p) = \sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{l=0}^{\lfloor m/2 \rfloor}
(-1)^l P(n - 2k, m - 2l, p) Q(k, l, p)$. -/
theorem boundedExactDistinctPartCount_eq_sum (n m p : ℕ) :
    (boundedExactDistinctPartCount n m p : ℤ) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2),
        (-1 : ℤ) ^ l * (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℤ) *
          (boundedExactDistinctPartCount k l p : ℤ) := by
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have h2 : (2 : ℕ) ≠ 0 := by decide
  let P := partGenSeries ℂ p
  let Q := distinctPartGenSeries ℂ p
  have hprod : bivarSub Complex.I 1 h1 (prodOneSubSeries ℂ p) * bivarSub Complex.I 1 h1 Q =
      bivarSub 1 2 h2 Q := by
    dsimp only [Q, prodOneSubSeries]
    rw [distinctPartGenSeries_eq_prod, ← map_mul, ← Finset.prod_mul_distrib, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_mul, bivarSub_one_sub, bivarSub_one_add, bivarSub_one_add]
    simp only [one_mul, map_one]
    have hI : (PowerSeries.C (PowerSeries.C Complex.I * PowerSeries.X ^ j) *
        PowerSeries.X ^ 1 : PowerSeries (ℂ⟦X⟧)) ^ 2 =
        -(PowerSeries.C (PowerSeries.X ^ (2 * j)) * PowerSeries.X ^ 2) := by
      rw [pow_one, mul_pow, ← map_pow, mul_pow, ← map_pow, Complex.I_sq, map_neg, map_one,
        ← pow_mul, mul_comm j 2, neg_one_mul, map_neg]
      ring
    linear_combination -hI
  have hseries : bivarSub Complex.I 1 h1 Q = bivarSub Complex.I 1 h1 P * bivarSub 1 2 h2 Q := by
    calc
      bivarSub Complex.I 1 h1 Q =
          (bivarSub Complex.I 1 h1 P * bivarSub Complex.I 1 h1 (prodOneSubSeries ℂ p)) *
            bivarSub Complex.I 1 h1 Q := by
            rw [mul_comm (bivarSub Complex.I 1 h1 P),
              bivarSub_prodOneSubSeries_mul_partGenSeries, one_mul]
      _ = bivarSub Complex.I 1 h1 P *
            (bivarSub Complex.I 1 h1 (prodOneSubSeries ℂ p) * bivarSub Complex.I 1 h1 Q) := by
          ring
      _ = bivarSub Complex.I 1 h1 P * bivarSub 1 2 h2 Q := by rw [hprod]
  have hcoeff := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F)) hseries
  rw [coeff_coeff_bivarSub, coeff_coeff_mul_bivarSub] at hcoeff
  simp only [P, Q, Nat.one_dvd, and_self, ↓reduceIte, Nat.div_one,
    coeff_coeff_distinctPartGenSeries, coeff_coeff_bivarSub, coeff_coeff_partGenSeries, one_pow,
    one_mul] at hcoeff
  have hmul := congrArg ((-Complex.I) ^ m * ·) hcoeff
  have hIinv : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, ← sq, Complex.I_sq, neg_neg]
  have hIsq : (-Complex.I) ^ 2 = -1 := by
    rw [neg_sq, Complex.I_sq]
  have hlhs : (-Complex.I) ^ m * (Complex.I ^ m * (boundedExactDistinctPartCount n m p : ℂ)) =
      (boundedExactDistinctPartCount n m p : ℂ) := by
    rw [← mul_assoc, ← mul_pow, hIinv, one_pow, one_mul]
  rw [hlhs, Finset.mul_sum] at hmul
  have hrhs :
      (∑ k ∈ Finset.Icc 0 (n / 2), (-Complex.I) ^ m *
        ∑ l ∈ Finset.Icc 0 (m / 2),
          (Complex.I ^ (m - 2 * l) *
            (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ)) *
            (boundedExactDistinctPartCount k l p : ℂ)) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2),
        (-1 : ℂ) ^ l * (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ) *
          (boundedExactDistinctPartCount k l p : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have h2l : 2 * l ≤ m := mul_two_le_of_le_div (mem_Icc.mp hl).2
    have hm_eq : (-Complex.I) ^ m = (-Complex.I) ^ (2 * l + (m - 2 * l)) := by
      rw [Nat.add_sub_of_le h2l]
    have hpow : (-Complex.I) ^ m * Complex.I ^ (m - 2 * l) = (-1 : ℂ) ^ l := by
      rw [hm_eq, pow_add, pow_mul, hIsq, mul_assoc, ← mul_pow, hIinv, one_pow, mul_one]
    calc
      (-Complex.I) ^ m *
          ((Complex.I ^ (m - 2 * l) * (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ)) *
            (boundedExactDistinctPartCount k l p : ℂ))
        = ((-Complex.I) ^ m * Complex.I ^ (m - 2 * l)) *
            (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ) *
            (boundedExactDistinctPartCount k l p : ℂ) := by ring
      _ = (-1 : ℂ) ^ l * (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ) *
            (boundedExactDistinctPartCount k l p : ℂ) := by rw [hpow]
  rw [hrhs] at hmul
  exact Int.cast_injective (α := ℂ) (by push_cast; exact hmul)

private lemma exp_pi_I_div_three_cube :
    Complex.exp (Real.pi * Complex.I / 3) ^ 3 = -1 := by
  rw [← Complex.exp_nat_mul]
  have harg : (3 : ℕ) * (Real.pi * Complex.I / 3) = Real.pi * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma exp_pi_I_div_three_sq :
    Complex.exp (Real.pi * Complex.I / 3) ^ 2 = Complex.exp (Real.pi * Complex.I / 3) - 1 := by
  set ω := Complex.exp (Real.pi * Complex.I / 3)
  have h3 : (ω + 1) * (ω ^ 2 - ω + 1) = 0 := by
    have hcub := exp_pi_I_div_three_cube
    linear_combination hcub
  have hne : ω + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hωre : ω.re = Real.cos (Real.pi / 3) := by
      have : Real.pi * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [show ω = Complex.exp (Real.pi * Complex.I / 3) from rfl, this,
        Complex.exp_ofReal_mul_I_re]
    simp [hωre, Real.cos_pi_div_three] at hre
    linarith
  have hquad : ω ^ 2 - ω + 1 = 0 := (mul_eq_zero.mp h3).resolve_left hne
  linear_combination hquad

private lemma exp_pi_I_div_three_pow (r : ℕ) :
    Complex.exp (Real.pi * Complex.I / 3) ^ r =
      Complex.exp ((r : ℝ) * Real.pi * Complex.I / 3) := by
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma third_root_phase_extract (n m p : ℕ) (F G H : ℕ → ℕ → ℕ → ℕ)
    (hcoeff :
      ∑ k ∈ Finset.Icc 0 (n / 3), ∑ l ∈ Finset.Icc 0 (m / 3),
        (Complex.exp (Real.pi * Complex.I / 3) ^ (m - 3 * l) *
          (F (n - 3 * k) (m - 3 * l) p : ℂ)) * (G k l p : ℂ) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 m,
        (Complex.exp (Real.pi * Complex.I / 3) ^ 2) ^ l *
          (H (n - k) (m - l) p : ℂ) * (G k l p : ℂ)) :
    ∑ k ∈ Finset.Icc 0 (n / 3), ∑ l ∈ Finset.Icc 0 (m / 3),
        (-1 : ℝ) ^ l * (F (n - 3 * k) (m - 3 * l) p : ℝ) * (G k l p : ℝ) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 m,
        Real.cos ((2 * (l : ℝ) - (m : ℝ)) / 3 * Real.pi) *
          (H (n - k) (m - l) p : ℝ) * (G k l p : ℝ) := by
  let ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
  let α : ℂ := Complex.exp (-(m : ℝ) * Real.pi * Complex.I / 3)
  have hmul := congrArg (α * ·) hcoeff
  rw [Finset.mul_sum, Finset.mul_sum] at hmul
  have hlhs :
      (∑ k ∈ Finset.Icc 0 (n / 3), α *
        ∑ l ∈ Finset.Icc 0 (m / 3),
          (ω ^ (m - 3 * l) * (F (n - 3 * k) (m - 3 * l) p : ℂ)) * (G k l p : ℂ)) =
      ∑ k ∈ Finset.Icc 0 (n / 3), ∑ l ∈ Finset.Icc 0 (m / 3),
        (-1 : ℂ) ^ l * (F (n - 3 * k) (m - 3 * l) p : ℂ) * (G k l p : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have h3l : 3 * l ≤ m := mul_three_le_of_le_div (mem_Icc.mp hl).2
    have hphase : α * ω ^ (m - 3 * l) = (-1 : ℂ) ^ l := by
      dsimp only [α, ω]
      rw [exp_pi_I_div_three_pow, ← Complex.exp_add]
      have hcast : ((m - 3 * l : ℕ) : ℝ) = (m : ℝ) - 3 * (l : ℝ) := by
        rw [Nat.cast_sub h3l]; push_cast; ring
      have harg : -(m : ℝ) * Real.pi * Complex.I / 3 +
          ((m - 3 * l : ℕ) : ℝ) * Real.pi * Complex.I / 3 =
          -((l : ℕ) * (Real.pi * Complex.I)) := by
        rw [hcast]; push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← inv_pow, inv_neg,
        inv_one]
    calc
      α * ((ω ^ (m - 3 * l) * (F (n - 3 * k) (m - 3 * l) p : ℂ)) * (G k l p : ℂ))
        = (α * ω ^ (m - 3 * l)) * (F (n - 3 * k) (m - 3 * l) p : ℂ) * (G k l p : ℂ) := by ring
      _ = (-1 : ℂ) ^ l * (F (n - 3 * k) (m - 3 * l) p : ℂ) * (G k l p : ℂ) := by rw [hphase]
  have hrhs :
      (∑ k ∈ Finset.Icc 0 n, α *
        ∑ l ∈ Finset.Icc 0 m,
          (ω ^ 2) ^ l * (H (n - k) (m - l) p : ℂ) * (G k l p : ℂ)) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 m,
        Complex.exp (((2 * (l : ℝ) - (m : ℝ)) / 3 * Real.pi : ℝ) * Complex.I) *
          (H (n - k) (m - l) p : ℂ) * (G k l p : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hphase : α * (ω ^ 2) ^ l =
        Complex.exp (((2 * (l : ℝ) - (m : ℝ)) / 3 * Real.pi : ℝ) * Complex.I) := by
      dsimp only [α, ω]
      rw [← pow_mul, exp_pi_I_div_three_pow, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      α * ((ω ^ 2) ^ l * (H (n - k) (m - l) p : ℂ) * (G k l p : ℂ))
        = (α * (ω ^ 2) ^ l) * (H (n - k) (m - l) p : ℂ) * (G k l p : ℂ) := by ring
      _ = Complex.exp (((2 * (l : ℝ) - (m : ℝ)) / 3 * Real.pi : ℝ) * Complex.I) *
            (H (n - k) (m - l) p : ℂ) * (G k l p : ℂ) := by rw [hphase]
  rw [hlhs, hrhs] at hmul
  have hre := congrArg Complex.re hmul
  have hneg_re : ∀ l : ℕ, ((-1 : ℂ) ^ l).re = (-1 : ℝ) ^ l := fun l ↦ by
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.mul_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, hneg_re] at hre
  exact hre

/-- Cubic $Q$/$P$ convolution identity with cosine weights (cast to `ℝ`):
$\sum_{k=0}^{\lfloor n/3 \rfloor} \sum_{l=0}^{\lfloor m/3 \rfloor} (-1)^l Q(n - 3k, m - 3l, p)
P(k, l, p) = \sum_{k=0}^n \sum_{l=0}^m \cos\left(\frac{2l - m}{3}\pi\right)
P(n - k, m - l, p) P(k, l, p)$. -/
theorem sum_boundedExactDistinctPartCount_mul_boundedExactPartCount_third (n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 3), ∑ l ∈ Finset.Icc 0 (m / 3),
        (-1 : ℝ) ^ l * (boundedExactDistinctPartCount (n - 3 * k) (m - 3 * l) p : ℝ) *
          (boundedExactPartCount k l p : ℝ) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 m,
        Real.cos ((2 * (l : ℝ) - (m : ℝ)) / 3 * Real.pi) *
          (boundedExactPartCount (n - k) (m - l) p : ℝ) *
          (boundedExactPartCount k l p : ℝ) := by
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have h3 : (3 : ℕ) ≠ 0 := by decide
  let ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
  let P := partGenSeries ℂ p
  let Q := distinctPartGenSeries ℂ p
  have hprod : prodOneSubSeries ℂ p * bivarSub (ω ^ 2) 1 h1 (prodOneSubSeries ℂ p) *
      bivarSub ω 1 h1 Q = bivarSub 1 3 h3 (prodOneSubSeries ℂ p) := by
    dsimp only [Q, prodOneSubSeries]
    rw [distinctPartGenSeries_eq_prod, map_prod, map_prod, map_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [bivarSub_one_sub, bivarSub_one_add, bivarSub_one_sub]
    simp only [one_mul, map_one, pow_one]
    let u : PowerSeries (ℂ⟦X⟧) := PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X
    have hu3 : u ^ 3 = PowerSeries.C (PowerSeries.X ^ (3 * j)) * PowerSeries.X ^ 3 := by
      dsimp only [u]; rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j 3]
    have hω : PowerSeries.C (PowerSeries.C ω * PowerSeries.X ^ j) * PowerSeries.X =
        PowerSeries.C (PowerSeries.C ω) * u := by
      dsimp only [u]; rw [map_mul, mul_assoc]
    have hω2 : PowerSeries.C (PowerSeries.C (ω ^ 2) * PowerSeries.X ^ j) * PowerSeries.X =
        PowerSeries.C (PowerSeries.C (ω ^ 2)) * u := by
      dsimp only [u]; rw [map_mul, mul_assoc]
    rw [hω, hω2, ← hu3]
    have hc3 : (PowerSeries.C (PowerSeries.C ω) : PowerSeries (ℂ⟦X⟧)) ^ 3 = -1 := by
      rw [← map_pow, ← map_pow, exp_pi_I_div_three_cube, map_neg, map_one, map_neg, map_one]
    have hc2 : (PowerSeries.C (PowerSeries.C (ω ^ 2)) : PowerSeries (ℂ⟦X⟧)) =
        PowerSeries.C (PowerSeries.C ω) ^ 2 := by
      rw [← map_pow, ← map_pow]
    have hcquad : (PowerSeries.C (PowerSeries.C ω) : PowerSeries (ℂ⟦X⟧)) ^ 2 =
        PowerSeries.C (PowerSeries.C ω) - 1 := by
      rw [← map_pow, ← map_pow, exp_pi_I_div_three_sq, map_sub, map_one, map_sub, map_one]
    rw [hc2]
    linear_combination (u ^ 3 - u ^ 2) * hc3 + (u ^ 2 - u) * hcquad
  have hseries : bivarSub ω 1 h1 Q * bivarSub 1 3 h3 P = P * bivarSub (ω ^ 2) 1 h1 P := by
    calc
      bivarSub ω 1 h1 Q * bivarSub 1 3 h3 P =
          (prodOneSubSeries ℂ p * P) *
            (bivarSub (ω ^ 2) 1 h1 (prodOneSubSeries ℂ p) * bivarSub (ω ^ 2) 1 h1 P) *
            (bivarSub ω 1 h1 Q * bivarSub 1 3 h3 P) := by
            rw [prodOneSubSeries_mul_partGenSeries, bivarSub_prodOneSubSeries_mul_partGenSeries,
              mul_one, one_mul]
      _ = (prodOneSubSeries ℂ p * bivarSub (ω ^ 2) 1 h1 (prodOneSubSeries ℂ p) *
            bivarSub ω 1 h1 Q) *
            (P * bivarSub (ω ^ 2) 1 h1 P * bivarSub 1 3 h3 P) := by ring
      _ = bivarSub 1 3 h3 (prodOneSubSeries ℂ p) *
            (P * bivarSub (ω ^ 2) 1 h1 P * bivarSub 1 3 h3 P) := by rw [hprod]
      _ = (P * bivarSub (ω ^ 2) 1 h1 P) *
            (bivarSub 1 3 h3 (prodOneSubSeries ℂ p) * bivarSub 1 3 h3 P) := by ring
      _ = P * bivarSub (ω ^ 2) 1 h1 P := by
            rw [bivarSub_prodOneSubSeries_mul_partGenSeries, mul_one]
  have hcoeff := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F)) hseries
  rw [coeff_coeff_mul_bivarSub, coeff_coeff_mul_bivarSub] at hcoeff
  simp only [P, Q, coeff_coeff_bivarSub, Nat.one_dvd, and_self, ↓reduceIte, Nat.div_one,
    coeff_coeff_distinctPartGenSeries, coeff_coeff_partGenSeries, one_pow, one_mul] at hcoeff
  exact third_root_phase_extract n m p
    boundedExactDistinctPartCount boundedExactPartCount boundedExactPartCount hcoeff

/-- Dual cubic $P$/$Q$ convolution identity with cosine weights (cast to `ℝ`):
$\sum_{k=0}^{\lfloor n/3 \rfloor} \sum_{l=0}^{\lfloor m/3 \rfloor} (-1)^l P(n - 3k, m - 3l, p)
Q(k, l, p) = \sum_{k=0}^n \sum_{l=0}^m \cos\left(\frac{2l - m}{3}\pi\right)
Q(n - k, m - l, p) Q(k, l, p)$. -/
theorem sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_third (n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 3), ∑ l ∈ Finset.Icc 0 (m / 3),
        (-1 : ℝ) ^ l * (boundedExactPartCount (n - 3 * k) (m - 3 * l) p : ℝ) *
          (boundedExactDistinctPartCount k l p : ℝ) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 m,
        Real.cos ((2 * (l : ℝ) - (m : ℝ)) / 3 * Real.pi) *
          (boundedExactDistinctPartCount (n - k) (m - l) p : ℝ) *
          (boundedExactDistinctPartCount k l p : ℝ) := by
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have h3 : (3 : ℕ) ≠ 0 := by decide
  let ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
  let P := partGenSeries ℂ p
  let Q := distinctPartGenSeries ℂ p
  have hprod : bivarSub ω 1 h1 (prodOneSubSeries ℂ p) * (Q * bivarSub (ω ^ 2) 1 h1 Q) =
      bivarSub 1 3 h3 Q := by
    dsimp only [Q, prodOneSubSeries]
    rw [distinctPartGenSeries_eq_prod, map_prod, map_prod, map_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [bivarSub_one_sub, bivarSub_one_add, bivarSub_one_add]
    simp only [one_mul, map_one, pow_one]
    let u : PowerSeries (ℂ⟦X⟧) := PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X
    have hu3 : u ^ 3 = PowerSeries.C (PowerSeries.X ^ (3 * j)) * PowerSeries.X ^ 3 := by
      dsimp only [u]; rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j 3]
    have hω : PowerSeries.C (PowerSeries.C ω * PowerSeries.X ^ j) * PowerSeries.X =
        PowerSeries.C (PowerSeries.C ω) * u := by
      dsimp only [u]; rw [map_mul, mul_assoc]
    have hω2 : PowerSeries.C (PowerSeries.C (ω ^ 2) * PowerSeries.X ^ j) * PowerSeries.X =
        PowerSeries.C (PowerSeries.C (ω ^ 2)) * u := by
      dsimp only [u]; rw [map_mul, mul_assoc]
    rw [hω, hω2, ← hu3]
    have hc3 : (PowerSeries.C (PowerSeries.C ω) : PowerSeries (ℂ⟦X⟧)) ^ 3 = -1 := by
      rw [← map_pow, ← map_pow, exp_pi_I_div_three_cube, map_neg, map_one, map_neg, map_one]
    have hc2 : (PowerSeries.C (PowerSeries.C (ω ^ 2)) : PowerSeries (ℂ⟦X⟧)) =
        PowerSeries.C (PowerSeries.C ω) ^ 2 := by
      rw [← map_pow, ← map_pow]
    have hcquad : (PowerSeries.C (PowerSeries.C ω) : PowerSeries (ℂ⟦X⟧)) ^ 2 =
        PowerSeries.C (PowerSeries.C ω) - 1 := by
      rw [← map_pow, ← map_pow, exp_pi_I_div_three_sq, map_sub, map_one, map_sub, map_one]
    rw [hc2]
    linear_combination -(u ^ 3 + u ^ 2) * hc3 + (u ^ 2 + u) * hcquad
  have hseries : bivarSub ω 1 h1 P * bivarSub 1 3 h3 Q = Q * bivarSub (ω ^ 2) 1 h1 Q := by
    calc
      bivarSub ω 1 h1 P * bivarSub 1 3 h3 Q =
          bivarSub ω 1 h1 P *
            (bivarSub ω 1 h1 (prodOneSubSeries ℂ p) * (Q * bivarSub (ω ^ 2) 1 h1 Q)) := by
            rw [hprod]
      _ = (bivarSub ω 1 h1 (prodOneSubSeries ℂ p) * bivarSub ω 1 h1 P) *
            (Q * bivarSub (ω ^ 2) 1 h1 Q) := by ring
      _ = Q * bivarSub (ω ^ 2) 1 h1 Q := by
            rw [bivarSub_prodOneSubSeries_mul_partGenSeries, one_mul]
  have hcoeff := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F)) hseries
  rw [coeff_coeff_mul_bivarSub, coeff_coeff_mul_bivarSub] at hcoeff
  simp only [P, Q, coeff_coeff_bivarSub, Nat.one_dvd, and_self, ↓reduceIte, Nat.div_one,
    coeff_coeff_distinctPartGenSeries, coeff_coeff_partGenSeries, one_pow, one_mul] at hcoeff
  exact third_root_phase_extract n m p
    boundedExactPartCount boundedExactDistinctPartCount boundedExactDistinctPartCount hcoeff

/-- Quartic-to-quadratic $Q$/$P$ convolution identity (in `ℤ`):
$\sum_{k=0}^{\lfloor n/4 \rfloor} \sum_{l=0}^{\lfloor m/4 \rfloor} Q(n - 4k, m - 4l, p) P(k, l, p)
= \sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{l=0}^{\lfloor m/2 \rfloor} (-1)^l
P(n - 2k, m - 2l, p) P(k, l, p)$. -/
theorem sum_boundedExactDistinctPartCount_mul_boundedExactPartCount_fourth (n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 4), ∑ l ∈ Finset.Icc 0 (m / 4),
        (boundedExactDistinctPartCount (n - 4 * k) (m - 4 * l) p : ℤ) *
          (boundedExactPartCount k l p : ℤ) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2),
        (-1 : ℤ) ^ l * (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℤ) *
          (boundedExactPartCount k l p : ℤ) := by
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have h4 : (4 : ℕ) ≠ 0 := by decide
  let P := partGenSeries ℂ p
  let Q := distinctPartGenSeries ℂ p
  have hprod : bivarSub Complex.I 1 h1 (prodOneSubSeries ℂ p) *
      bivarSub 1 2 h2 (prodOneSubSeries ℂ p) * bivarSub Complex.I 1 h1 Q =
      bivarSub 1 4 h4 (prodOneSubSeries ℂ p) := by
    dsimp only [Q, prodOneSubSeries]
    rw [distinctPartGenSeries_eq_prod, map_prod, map_prod, map_prod, map_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [bivarSub_one_sub, bivarSub_one_sub, bivarSub_one_add, bivarSub_one_sub]
    simp only [one_mul, map_one, pow_one]
    let u : PowerSeries (ℂ⟦X⟧) := PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X
    have hu2 : u ^ 2 = PowerSeries.C (PowerSeries.X ^ (2 * j)) * PowerSeries.X ^ 2 := by
      dsimp only [u]; rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j 2]
    have hu4 : u ^ 4 = PowerSeries.C (PowerSeries.X ^ (4 * j)) * PowerSeries.X ^ 4 := by
      dsimp only [u]; rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j 4]
    have hI : PowerSeries.C (PowerSeries.C Complex.I * PowerSeries.X ^ j) * PowerSeries.X =
        PowerSeries.C (PowerSeries.C Complex.I) * u := by
      dsimp only [u]; rw [map_mul, mul_assoc]
    rw [hI, ← hu2, ← hu4]
    have hc2 : (PowerSeries.C (PowerSeries.C Complex.I) : PowerSeries (ℂ⟦X⟧)) ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]
    linear_combination (u ^ 4 - u ^ 2) * hc2
  have hseries : bivarSub Complex.I 1 h1 Q * bivarSub 1 4 h4 P =
      bivarSub Complex.I 1 h1 P * bivarSub 1 2 h2 P := by
    calc
      bivarSub Complex.I 1 h1 Q * bivarSub 1 4 h4 P =
          (bivarSub Complex.I 1 h1 (prodOneSubSeries ℂ p) * bivarSub Complex.I 1 h1 P) *
            (bivarSub 1 2 h2 (prodOneSubSeries ℂ p) * bivarSub 1 2 h2 P) *
            (bivarSub Complex.I 1 h1 Q * bivarSub 1 4 h4 P) := by
            rw [bivarSub_prodOneSubSeries_mul_partGenSeries,
              bivarSub_prodOneSubSeries_mul_partGenSeries, mul_one, one_mul]
      _ = (bivarSub Complex.I 1 h1 (prodOneSubSeries ℂ p) *
            bivarSub 1 2 h2 (prodOneSubSeries ℂ p) * bivarSub Complex.I 1 h1 Q) *
            (bivarSub Complex.I 1 h1 P * bivarSub 1 2 h2 P * bivarSub 1 4 h4 P) := by ring
      _ = bivarSub 1 4 h4 (prodOneSubSeries ℂ p) *
            (bivarSub Complex.I 1 h1 P * bivarSub 1 2 h2 P * bivarSub 1 4 h4 P) := by rw [hprod]
      _ = (bivarSub Complex.I 1 h1 P * bivarSub 1 2 h2 P) *
            (bivarSub 1 4 h4 (prodOneSubSeries ℂ p) * bivarSub 1 4 h4 P) := by ring
      _ = bivarSub Complex.I 1 h1 P * bivarSub 1 2 h2 P := by
            rw [bivarSub_prodOneSubSeries_mul_partGenSeries, mul_one]
  have hcoeff := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F)) hseries
  rw [coeff_coeff_mul_bivarSub, coeff_coeff_mul_bivarSub] at hcoeff
  simp only [P, Q, coeff_coeff_bivarSub, Nat.one_dvd, and_self, ↓reduceIte, Nat.div_one,
    coeff_coeff_distinctPartGenSeries, coeff_coeff_partGenSeries, one_pow, one_mul] at hcoeff
  have hmul := congrArg ((-Complex.I) ^ m * ·) hcoeff
  rw [Finset.mul_sum, Finset.mul_sum] at hmul
  have hIinv : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, ← sq, Complex.I_sq, neg_neg]
  have hIsq : (-Complex.I) ^ 2 = -1 := by
    rw [neg_sq, Complex.I_sq]
  have hlhs :
      (∑ k ∈ Finset.Icc 0 (n / 4), (-Complex.I) ^ m *
        ∑ l ∈ Finset.Icc 0 (m / 4),
          (Complex.I ^ (m - 4 * l) *
            (boundedExactDistinctPartCount (n - 4 * k) (m - 4 * l) p : ℂ)) *
            (boundedExactPartCount k l p : ℂ)) =
      ∑ k ∈ Finset.Icc 0 (n / 4), ∑ l ∈ Finset.Icc 0 (m / 4),
        (boundedExactDistinctPartCount (n - 4 * k) (m - 4 * l) p : ℂ) *
          (boundedExactPartCount k l p : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have h4l : 4 * l ≤ m := mul_four_le_of_le_div (mem_Icc.mp hl).2
    have hm_eq : (-Complex.I) ^ m = (-Complex.I) ^ (4 * l + (m - 4 * l)) := by
      rw [Nat.add_sub_of_le h4l]
    have hpow : (-Complex.I) ^ m * Complex.I ^ (m - 4 * l) = 1 := by
      rw [hm_eq, pow_add, show 4 * l = 2 * (2 * l) by ring, pow_mul, hIsq, pow_mul, neg_one_sq,
        one_pow, one_mul, ← mul_pow, hIinv, one_pow]
    calc
      (-Complex.I) ^ m *
          ((Complex.I ^ (m - 4 * l) *
            (boundedExactDistinctPartCount (n - 4 * k) (m - 4 * l) p : ℂ)) *
            (boundedExactPartCount k l p : ℂ))
        = ((-Complex.I) ^ m * Complex.I ^ (m - 4 * l)) *
            (boundedExactDistinctPartCount (n - 4 * k) (m - 4 * l) p : ℂ) *
            (boundedExactPartCount k l p : ℂ) := by ring
      _ = (boundedExactDistinctPartCount (n - 4 * k) (m - 4 * l) p : ℂ) *
            (boundedExactPartCount k l p : ℂ) := by rw [hpow, one_mul]
  have hrhs :
      (∑ k ∈ Finset.Icc 0 (n / 2), (-Complex.I) ^ m *
        ∑ l ∈ Finset.Icc 0 (m / 2),
          (Complex.I ^ (m - 2 * l) *
            (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ)) *
            (boundedExactPartCount k l p : ℂ)) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2),
        (-1 : ℂ) ^ l * (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ) *
          (boundedExactPartCount k l p : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have h2l : 2 * l ≤ m := mul_two_le_of_le_div (mem_Icc.mp hl).2
    have hm_eq : (-Complex.I) ^ m = (-Complex.I) ^ (2 * l + (m - 2 * l)) := by
      rw [Nat.add_sub_of_le h2l]
    have hpow : (-Complex.I) ^ m * Complex.I ^ (m - 2 * l) = (-1 : ℂ) ^ l := by
      rw [hm_eq, pow_add, pow_mul, hIsq, mul_assoc, ← mul_pow, hIinv, one_pow, mul_one]
    calc
      (-Complex.I) ^ m *
          ((Complex.I ^ (m - 2 * l) *
            (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ)) *
            (boundedExactPartCount k l p : ℂ))
        = ((-Complex.I) ^ m * Complex.I ^ (m - 2 * l)) *
            (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ) *
            (boundedExactPartCount k l p : ℂ) := by ring
      _ = (-1 : ℂ) ^ l * (boundedExactPartCount (n - 2 * k) (m - 2 * l) p : ℂ) *
            (boundedExactPartCount k l p : ℂ) := by rw [hpow]
  rw [hlhs, hrhs] at hmul
  exact Int.cast_injective (α := ℂ) (by push_cast; exact hmul)

private lemma exp_pi_I_div_four_sq :
    Complex.exp (Real.pi * Complex.I / 4) ^ 2 = Complex.I := by
  rw [← Complex.exp_nat_mul]
  have harg : (2 : ℕ) * (Real.pi * Complex.I / 4) = Real.pi / 2 * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

private lemma exp_pi_I_div_four_pow_four :
    Complex.exp (Real.pi * Complex.I / 4) ^ 4 = -1 := by
  calc
    Complex.exp (Real.pi * Complex.I / 4) ^ 4 =
        (Complex.exp (Real.pi * Complex.I / 4) ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [exp_pi_I_div_four_sq]
    _ = -1 := Complex.I_sq

/-- Dual quartic-to-quadratic $P$/$Q$ convolution identity (in `ℤ`):
$\sum_{k=0}^{\lfloor n/4 \rfloor} \sum_{l=0}^{\lfloor m/4 \rfloor} (-1)^l P(n - 4k, m - 4l, p)
Q(k, l, p) = \sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{l=0}^{\lfloor m/2 \rfloor}
Q(n - 2k, m - 2l, p) Q(k, l, p)$. -/
theorem sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_fourth (n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 4), ∑ l ∈ Finset.Icc 0 (m / 4),
        (-1 : ℤ) ^ l * (boundedExactPartCount (n - 4 * k) (m - 4 * l) p : ℤ) *
          (boundedExactDistinctPartCount k l p : ℤ) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2),
        (boundedExactDistinctPartCount (n - 2 * k) (m - 2 * l) p : ℤ) *
          (boundedExactDistinctPartCount k l p : ℤ) := by
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have h4 : (4 : ℕ) ≠ 0 := by decide
  let ζ : ℂ := Complex.exp (Real.pi * Complex.I / 4)
  let P := partGenSeries ℂ p
  let Q := distinctPartGenSeries ℂ p
  have hprod : bivarSub ζ 1 h1 (prodOneSubSeries ℂ p) *
      (bivarSub ζ 1 h1 Q * bivarSub Complex.I 2 h2 Q) = bivarSub 1 4 h4 Q := by
    dsimp only [Q, prodOneSubSeries]
    rw [distinctPartGenSeries_eq_prod, map_prod, map_prod, map_prod, map_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [bivarSub_one_sub, bivarSub_one_add, bivarSub_one_add, bivarSub_one_add]
    simp only [one_mul, map_one, pow_one]
    let u : PowerSeries (ℂ⟦X⟧) := PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X
    have hu2 : u ^ 2 = PowerSeries.C (PowerSeries.X ^ (2 * j)) * PowerSeries.X ^ 2 := by
      dsimp only [u]; rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j 2]
    have hu4 : u ^ 4 = PowerSeries.C (PowerSeries.X ^ (4 * j)) * PowerSeries.X ^ 4 := by
      dsimp only [u]; rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j 4]
    have hζ : PowerSeries.C (PowerSeries.C ζ * PowerSeries.X ^ j) * PowerSeries.X =
        PowerSeries.C (PowerSeries.C ζ) * u := by
      dsimp only [u]; rw [map_mul, mul_assoc]
    have hI2 :
        PowerSeries.C (PowerSeries.C Complex.I * PowerSeries.X ^ (2 * j)) * PowerSeries.X ^ 2 =
          PowerSeries.C (PowerSeries.C Complex.I) * u ^ 2 := by
      rw [hu2, map_mul, mul_assoc]
    rw [hζ, hI2, ← hu4]
    have hcζ2 : (PowerSeries.C (PowerSeries.C ζ) : PowerSeries (ℂ⟦X⟧)) ^ 2 =
        PowerSeries.C (PowerSeries.C Complex.I) := by
      rw [← map_pow, ← map_pow, exp_pi_I_div_four_sq]
    have hcI2 : (PowerSeries.C (PowerSeries.C Complex.I) : PowerSeries (ℂ⟦X⟧)) ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]
    linear_combination (-u ^ 2 - PowerSeries.C (PowerSeries.C Complex.I) * u ^ 4) * hcζ2 -
      u ^ 4 * hcI2
  have hseries : bivarSub ζ 1 h1 P * bivarSub 1 4 h4 Q =
      bivarSub ζ 1 h1 Q * bivarSub Complex.I 2 h2 Q := by
    calc
      bivarSub ζ 1 h1 P * bivarSub 1 4 h4 Q =
          bivarSub ζ 1 h1 P *
            (bivarSub ζ 1 h1 (prodOneSubSeries ℂ p) *
              (bivarSub ζ 1 h1 Q * bivarSub Complex.I 2 h2 Q)) := by
            rw [hprod]
      _ = (bivarSub ζ 1 h1 (prodOneSubSeries ℂ p) * bivarSub ζ 1 h1 P) *
            (bivarSub ζ 1 h1 Q * bivarSub Complex.I 2 h2 Q) := by ring
      _ = bivarSub ζ 1 h1 Q * bivarSub Complex.I 2 h2 Q := by
            rw [bivarSub_prodOneSubSeries_mul_partGenSeries, one_mul]
  have hcoeff := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F)) hseries
  rw [coeff_coeff_mul_bivarSub, coeff_coeff_mul_bivarSub] at hcoeff
  simp only [P, Q, coeff_coeff_bivarSub, Nat.one_dvd, and_self, ↓reduceIte, Nat.div_one,
    coeff_coeff_distinctPartGenSeries, coeff_coeff_partGenSeries, one_pow, one_mul] at hcoeff
  have hmul := congrArg ((ζ ^ 7) ^ m * ·) hcoeff
  rw [Finset.mul_sum, Finset.mul_sum] at hmul
  have hζ4 : ζ ^ 4 = -1 := exp_pi_I_div_four_pow_four
  have hζ8 : ζ ^ 7 * ζ = 1 := by
    calc
      ζ ^ 7 * ζ = (ζ ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hζ4]
      _ = 1 := by norm_num
  have hζ7_4 : (ζ ^ 7) ^ 4 = -1 := by
    calc
      (ζ ^ 7) ^ 4 = (ζ ^ 4) ^ 7 := by ring
      _ = (-1) ^ 7 := by rw [hζ4]
      _ = -1 := by norm_num
  have hζ7_2I : (ζ ^ 7) ^ 2 * Complex.I = 1 := by
    have hζ2 : ζ ^ 2 = Complex.I := exp_pi_I_div_four_sq
    calc
      (ζ ^ 7) ^ 2 * Complex.I = (ζ ^ 7) ^ 2 * ζ ^ 2 := by rw [hζ2]
      _ = (ζ ^ 7 * ζ) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hζ8]
      _ = 1 := one_pow 2
  have hlhs :
      (∑ k ∈ Finset.Icc 0 (n / 4), (ζ ^ 7) ^ m *
        ∑ l ∈ Finset.Icc 0 (m / 4),
          (ζ ^ (m - 4 * l) *
            (boundedExactPartCount (n - 4 * k) (m - 4 * l) p : ℂ)) *
            (boundedExactDistinctPartCount k l p : ℂ)) =
      ∑ k ∈ Finset.Icc 0 (n / 4), ∑ l ∈ Finset.Icc 0 (m / 4),
        (-1 : ℂ) ^ l * (boundedExactPartCount (n - 4 * k) (m - 4 * l) p : ℂ) *
          (boundedExactDistinctPartCount k l p : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have h4l : 4 * l ≤ m := mul_four_le_of_le_div (mem_Icc.mp hl).2
    have hm_eq : (ζ ^ 7) ^ m = (ζ ^ 7) ^ (4 * l + (m - 4 * l)) := by
      rw [Nat.add_sub_of_le h4l]
    have hpow : (ζ ^ 7) ^ m * ζ ^ (m - 4 * l) = (-1 : ℂ) ^ l := by
      rw [hm_eq, pow_add, pow_mul, hζ7_4, mul_assoc, ← mul_pow, hζ8, one_pow, mul_one]
    calc
      (ζ ^ 7) ^ m *
          ((ζ ^ (m - 4 * l) *
            (boundedExactPartCount (n - 4 * k) (m - 4 * l) p : ℂ)) *
            (boundedExactDistinctPartCount k l p : ℂ))
        = ((ζ ^ 7) ^ m * ζ ^ (m - 4 * l)) *
            (boundedExactPartCount (n - 4 * k) (m - 4 * l) p : ℂ) *
            (boundedExactDistinctPartCount k l p : ℂ) := by ring
      _ = (-1 : ℂ) ^ l * (boundedExactPartCount (n - 4 * k) (m - 4 * l) p : ℂ) *
            (boundedExactDistinctPartCount k l p : ℂ) := by rw [hpow]
  have hrhs :
      (∑ k ∈ Finset.Icc 0 (n / 2), (ζ ^ 7) ^ m *
        ∑ l ∈ Finset.Icc 0 (m / 2),
          Complex.I ^ l * (ζ ^ (m - 2 * l) *
            (boundedExactDistinctPartCount (n - 2 * k) (m - 2 * l) p : ℂ)) *
            (boundedExactDistinctPartCount k l p : ℂ)) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2),
        (boundedExactDistinctPartCount (n - 2 * k) (m - 2 * l) p : ℂ) *
          (boundedExactDistinctPartCount k l p : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have h2l : 2 * l ≤ m := mul_two_le_of_le_div (mem_Icc.mp hl).2
    have hm_eq : (ζ ^ 7) ^ m = (ζ ^ 7) ^ (2 * l + (m - 2 * l)) := by
      rw [Nat.add_sub_of_le h2l]
    have hpow : (ζ ^ 7) ^ m * Complex.I ^ l * ζ ^ (m - 2 * l) = 1 := by
      calc
        (ζ ^ 7) ^ m * Complex.I ^ l * ζ ^ (m - 2 * l)
          = ((ζ ^ 7) ^ 2) ^ l * (ζ ^ 7) ^ (m - 2 * l) * Complex.I ^ l * ζ ^ (m - 2 * l) := by
              rw [hm_eq, pow_add, pow_mul]
        _ = ((ζ ^ 7) ^ 2 * Complex.I) ^ l * (ζ ^ 7 * ζ) ^ (m - 2 * l) := by
              rw [mul_pow, mul_pow]; ring
        _ = 1 ^ l * 1 ^ (m - 2 * l) := by rw [hζ7_2I, hζ8]
        _ = 1 := by rw [one_pow, one_pow, mul_one]
    calc
      (ζ ^ 7) ^ m *
          (Complex.I ^ l * (ζ ^ (m - 2 * l) *
            (boundedExactDistinctPartCount (n - 2 * k) (m - 2 * l) p : ℂ)) *
            (boundedExactDistinctPartCount k l p : ℂ))
        = ((ζ ^ 7) ^ m * Complex.I ^ l * ζ ^ (m - 2 * l)) *
            (boundedExactDistinctPartCount (n - 2 * k) (m - 2 * l) p : ℂ) *
            (boundedExactDistinctPartCount k l p : ℂ) := by ring
      _ = (boundedExactDistinctPartCount (n - 2 * k) (m - 2 * l) p : ℂ) *
            (boundedExactDistinctPartCount k l p : ℂ) := by rw [hpow, one_mul]
  rw [hlhs, hrhs] at hmul
  exact Int.cast_injective (α := ℂ) (by push_cast; exact hmul)

/-- Alternating orthogonality between $P(n, m, p)$ and $Q(n, m, p)$ (in `ℤ`):
$\sum_{k=0}^n \sum_{l=0}^m (-1)^l P(n - k, m - l, p) Q(k, l, p) = \delta_{n, 0} \delta_{m, 0}$. -/
theorem sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_eq_delta (n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 m,
        (-1 : ℤ) ^ l * (boundedExactPartCount (n - k) (m - l) p : ℤ) *
          (boundedExactDistinctPartCount k l p : ℤ) =
      if n = 0 ∧ m = 0 then 1 else 0 := by
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  let P := partGenSeries ℤ p
  let Q := distinctPartGenSeries ℤ p
  have hsubQ : bivarSub (-1 : ℤ) 1 h1 Q =
      ∏ j ∈ Finset.Icc 1 p, (1 - PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X) := by
    dsimp only [Q]; rw [distinctPartGenSeries_eq_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [bivarSub_one_add]
    simp only [map_neg, map_one, neg_mul, one_mul, pow_one, ← sub_eq_add_neg]
  have hseries : P * bivarSub (-1 : ℤ) 1 h1 Q = 1 := by
    rw [hsubQ, mul_comm]
    exact prod_one_sub_mul_partGenSeries ℤ p
  have hcoeff := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F)) hseries
  rw [coeff_coeff_mul_bivarSub] at hcoeff
  simp only [P, Q, Nat.div_one, one_mul, coeff_coeff_partGenSeries,
    coeff_coeff_distinctPartGenSeries] at hcoeff
  rw [hcoeff, PowerSeries.coeff_one]
  split_ifs <;> simp_all

/-! ### Corollaries for $P^*$, $Q^*$, $P_{\mathrm{most}}$, and $Q_{\mathrm{most}}$ -/

private lemma sum_Icc_half_interchange {α : Type*} [AddCommMonoid α] (n m : ℕ)
    (g : ℕ → ℕ → ℕ → α) :
    (∑ h ∈ Finset.Icc 0 m, ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (h / 2),
        g k l (h - 2 * l)) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2), ∑ j ∈ Finset.Icc 0 (m - 2 * l),
        g k l j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrewrite : ∀ h ∈ Finset.Icc 0 m,
      (∑ l ∈ Finset.Icc 0 (h / 2), g k l (h - 2 * l)) =
        ∑ l ∈ Finset.Icc 0 (m / 2), if 2 * l ≤ h then g k l (h - 2 * l) else 0 := by
    intro h hh
    have hhm : h ≤ m := (mem_Icc.mp hh).2
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun l _ ↦ l)
      (fun l hl ↦ by
        have h2l : 2 * l ≤ h := mul_two_le_of_le_div (mem_Icc.mp hl).2
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, h2l⟩)
      (fun _ _ _ _ h ↦ h)
      (fun l hl ↦ by
        obtain ⟨_, h2l⟩ := mem_filter.mp hl
        exact ⟨l, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have h2lm : 2 * l ≤ m := mul_two_le_of_le_div (mem_Icc.mp hl).2
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ ↦ 2 * l + j)
    (fun j hj ↦ mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.zero_le _, by have := (mem_Icc.mp hj).2; omega⟩, Nat.le_add_right _ _⟩)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
    (fun h hh ↦ by
      obtain ⟨hhIcc, h2lh⟩ := mem_filter.mp hh
      have := (mem_Icc.mp hhIcc).2
      exact ⟨h - 2 * l, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, Nat.add_sub_of_le h2lh⟩)
    (fun j _ ↦ by rw [Nat.add_sub_cancel_left])

/-- Quadratic $Q^*$/$P$ convolution identity:
$P(n + m, m, p + 1) = \sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{l=0}^{\lfloor m/2 \rfloor}
Q^*(n - 2k, m - 2l, p) P(k, l, p)$. -/
theorem boundedExactPartCount_succ_eq_sum_boundedAtMostDistinctPartCount (n m p : ℕ) :
    boundedExactPartCount (n + m) m (p + 1) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2),
        boundedAtMostDistinctPartCount (n - 2 * k) (m - 2 * l) p *
          boundedExactPartCount k l p := by
  rw [← boundedAtMostPartCount_eq_boundedExactPartCount_succ,
    boundedAtMostPartCount_eq_sum_boundedExactPartCount]
  simp_rw [boundedExactPartCount_eq_sum n _ p]
  rw [sum_Icc_half_interchange n m (fun k l j ↦
    boundedExactDistinctPartCount (n - 2 * k) j p * boundedExactPartCount k l p)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul, boundedAtMostDistinctPartCount_eq_sum_boundedExactDistinctPartCount]

/-- Recurrence expressing $P(n + p, p)$ via $Q_{\mathrm{most}}$:
$P(n + p, p) = \sum_{k=0}^{\lfloor n/2 \rfloor} Q_{\mathrm{most}}(n - 2k, p) P(p + k, p)$. -/
theorem exactPartCount_add_eq_sum_maxDistinctPartCount (n p : ℕ) :
    exactPartCount (n + p) p =
      ∑ k ∈ Finset.Icc 0 (n / 2),
        maxDistinctPartCount (n - 2 * k) p * exactPartCount (p + k) p := by
  rw [← maxPartCount_eq_exactPartCount_add, maxPartCount_eq_boundedExactPartCount_succ, two_mul,
    boundedExactPartCount_succ_eq_sum_boundedAtMostDistinctPartCount]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn2 : k ≤ n / 2 := (mem_Icc.mp hk).2
  have hkn : k ≤ n := le_trans hkn2 (Nat.div_le_self n 2)
  have hinner :
      (∑ l ∈ Finset.Icc 0 (n / 2),
        boundedAtMostDistinctPartCount (n - 2 * k) (n - 2 * l) p *
          boundedExactPartCount k l p) =
      ∑ l ∈ Finset.Icc 0 (n / 2),
        maxDistinctPartCount (n - 2 * k) p * boundedExactPartCount k l p := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlk : l ≤ k
    · have hle : n - 2 * k ≤ n - 2 * l := by omega
      rw [boundedAtMostDistinctPartCount_eq_maxDistinctPartCount_of_le hle]
    · push Not at hlk
      rw [boundedExactPartCount_eq_zero_of_lt hlk, mul_zero, mul_zero]
  rw [hinner, ← Finset.mul_sum]
  have hsumP :
      (∑ l ∈ Finset.Icc 0 (n / 2), boundedExactPartCount k l p) =
        ∑ l ∈ Finset.Icc 0 k, boundedExactPartCount k l p := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hkn2) fun l _ hlnot ↦ ?_
    have hlt : k < l := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hlnot
      rcases hlnot with h0 | hgt
      · exact absurd (Nat.zero_le l) (not_le.mpr h0)
      · exact hgt
    exact boundedExactPartCount_eq_zero_of_lt hlt p
  rw [hsumP, ← maxPartCount_eq_sum_boundedExactPartCount, maxPartCount_eq_exactPartCount_add,
    add_comm k p]

/-- Partition recurrence $P(n) = \sum_{k=0}^{\lfloor n/2 \rfloor} Q(n - 2k) P(k)$. -/
theorem partCount_eq_sum_distinctPartCount (n : ℕ) :
    partCount n =
      ∑ k ∈ Finset.Icc 0 (n / 2), distinctPartCount (n - 2 * k) * partCount k := by
  have h := exactPartCount_add_eq_sum_maxDistinctPartCount n n
  rw [exactPartCount_add_eq_partCount le_rfl] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn2 : k ≤ n / 2 := (mem_Icc.mp hk).2
  have hkn : k ≤ n := le_trans hkn2 (Nat.div_le_self n 2)
  rw [maxDistinctPartCount_eq_distinctPartCount_of_le (Nat.sub_le n (2 * k)),
    exactPartCount_add_eq_partCount hkn]

/-- Alternating $Q^*$/$P$/$Q$ convolution identity (in `ℤ`):
$Q^*(n, m, p) = \sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{l=0}^{\lfloor m/2 \rfloor}
(-1)^l P(n + m - 2(k + l), m - 2l, p + 1) Q(k, l, p)$. -/
theorem boundedAtMostDistinctPartCount_eq_sum_boundedExactPartCount (n m p : ℕ) :
    (boundedAtMostDistinctPartCount n m p : ℤ) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (m / 2),
        (-1 : ℤ) ^ l *
          (boundedExactPartCount (n + m - 2 * (k + l)) (m - 2 * l) (p + 1) : ℤ) *
          (boundedExactDistinctPartCount k l p : ℤ) := by
  rw [boundedAtMostDistinctPartCount_eq_sum_boundedExactDistinctPartCount, Nat.cast_sum]
  simp_rw [boundedExactDistinctPartCount_eq_sum n _ p]
  rw [sum_Icc_half_interchange n m (fun k l j ↦
    (-1 : ℤ) ^ l * (boundedExactPartCount (n - 2 * k) j p : ℤ) *
      (boundedExactDistinctPartCount k l p : ℤ))]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have h2k : 2 * k ≤ n := mul_two_le_of_le_div (mem_Icc.mp hk).2
  have h2l : 2 * l ≤ m := mul_two_le_of_le_div (mem_Icc.mp hl).2
  have hsub : (n - 2 * k) + (m - 2 * l) = n + m - 2 * (k + l) := by omega
  have hfactor :
      (∑ j ∈ Finset.Icc 0 (m - 2 * l),
        (-1 : ℤ) ^ l * (boundedExactPartCount (n - 2 * k) j p : ℤ) *
          (boundedExactDistinctPartCount k l p : ℤ)) =
      (-1 : ℤ) ^ l *
        (∑ j ∈ Finset.Icc 0 (m - 2 * l),
          (boundedExactPartCount (n - 2 * k) j p : ℤ)) *
        (boundedExactDistinctPartCount k l p : ℤ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hfactor, ← Nat.cast_sum, ← boundedAtMostPartCount_eq_sum_boundedExactPartCount,
    boundedAtMostPartCount_eq_boundedExactPartCount_succ, hsub]

/-- Alternating double-sum formula for distinct partitions (in `ℤ`):
$Q(n) = \sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{l=0}^{\lfloor n/2 \rfloor}
(-1)^l P(n - 2k) Q(k, l)$. -/
theorem distinctPartCount_eq_sum_partCount (n : ℕ) :
    (distinctPartCount n : ℤ) =
      ∑ k ∈ Finset.Icc 0 (n / 2), ∑ l ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ l * (partCount (n - 2 * k) : ℤ) * (exactDistinctPartCount k l : ℤ) := by
  have h := boundedAtMostDistinctPartCount_eq_sum_boundedExactPartCount n n n
  rw [boundedAtMostDistinctPartCount_eq_maxDistinctPartCount_of_le le_rfl,
    maxDistinctPartCount_eq_distinctPartCount_of_le le_rfl] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have h2k : 2 * k ≤ n := mul_two_le_of_le_div (mem_Icc.mp hk).2
  have h2l : 2 * l ≤ n := mul_two_le_of_le_div (mem_Icc.mp hl).2
  have hkn : k ≤ n := by omega
  by_cases hlk : l ≤ k
  · have harg : n + n - 2 * (k + l) = (n - 2 * k) + (n - 2 * l) := by omega
    have hle1 : n - 2 * k ≤ n - 2 * l := by omega
    rw [harg, ← boundedAtMostPartCount_eq_boundedExactPartCount_succ,
      boundedAtMostPartCount_eq_maxPartCount_of_le hle1,
      maxPartCount_eq_partCount_of_le (Nat.sub_le n (2 * k)),
      boundedExactDistinctPartCount_eq_exactDistinctPartCount_of_le hkn]
  · push Not at hlk
    rw [boundedExactDistinctPartCount_eq_zero_of_lt hlk,
      exactDistinctPartCount_eq_zero_of_lt hlk]
    simp

end Papers.arxiv_2206_05062
