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

public import Papers.arxiv_2210_03457.BressoudSubbaraoSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Bressoud–Subbarao Weighted Partition Identity for the Generalized Divisor Function

This module formalizes with standard Lean axioms the two-variable generalized divisor function
$\sigma_{z,c}(n) = \sum_{d \mid n} d^z c^d$ for $z, c \in \mathbb{C}$ and the combinatorial
Bressoud–Subbarao weighted partition identities over partitions into distinct parts from
Agarwal, Bhoria, Eyyunni, and Maji (`arXiv:2210.03457v1`), building on the interval cancellation
theorem proved in `Papers.arxiv_2210_03457.BressoudSubbaraoSet`:

- **Generalized divisor function**: Defines `Papers.arxiv_2210_03457.generalizedDivisorSum`
  with its definitional equation, `@[simp, grind =]` evaluations at `n = 0` and `n = 1`, vanishing
  at `c = 0` for `n > 0`, prime evaluation, and specializations at `c = 1` to
  `ArithmeticFunction.sigma k n` and `n.divisors.card`.
- **Master identity and complex-exponent identity**: Proves the additive-group double-counting
  identity `Papers.arxiv_2210_03457.sum_distincts_Icc_smallestPart_shift` and deduces the
  two-variable complex identity `Papers.arxiv_2210_03457.sum_distincts_generalizedDivisorSum`
  and its integer-exponent specialization
  `Papers.arxiv_2210_03457.sum_distincts_zpow_generalizedDivisorSum`.
- **Classical specializations and witnesses**: Deduces the divisor power sum identity
  `Papers.arxiv_2210_03457.sum_distincts_pow_eq_sigma`, the Uchimura–Bressoud–Subbarao
  divisor-count identity `Papers.arxiv_2210_03457.sum_distincts_smallestPart_eq_card_divisors`,
  the single-part-size reformulation
  `Papers.arxiv_2210_03457.card_distinctPartSizes_one_eq_sum_distincts`, and concrete
  benchmark evaluations at `n = 6` (`Papers.arxiv_2210_03457.bressoud_subbarao_six_witness`).

## Main declarations

- `Papers.arxiv_2210_03457.generalizedDivisorSum`,
  `Papers.arxiv_2210_03457.generalizedDivisorSum_def`,
  `Papers.arxiv_2210_03457.generalizedDivisorSum_zero`,
  `Papers.arxiv_2210_03457.generalizedDivisorSum_one`,
  `Papers.arxiv_2210_03457.generalizedDivisorSum_zero_right`,
  `Papers.arxiv_2210_03457.generalizedDivisorSum_prime`,
  `Papers.arxiv_2210_03457.generalizedDivisorSum_natCast_one`,
  `Papers.arxiv_2210_03457.generalizedDivisorSum_zero_one`
- `Papers.arxiv_2210_03457.sum_distincts_Icc_smallestPart_shift`,
  `Papers.arxiv_2210_03457.sum_distincts_generalizedDivisorSum`,
  `Papers.arxiv_2210_03457.sum_distincts_zpow_generalizedDivisorSum`,
  `Papers.arxiv_2210_03457.sum_distincts_pow_eq_sigma`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_eq_card_divisors`,
  `Papers.arxiv_2210_03457.card_distinctPartSizes_one_eq_sum_distincts`,
  `Papers.arxiv_2210_03457.bressoud_subbarao_six_witness`

## Source correspondence

Source file: `main.tex` (`arXiv:2210.03457v1`):

- Equation :
  `Papers.arxiv_2210_03457.generalizedDivisorSum` and its evaluation lemmas.
- Equation  and Theorem :
  `Papers.arxiv_2210_03457.sum_distincts_Icc_smallestPart_shift` and
  `Papers.arxiv_2210_03457.sum_distincts_generalizedDivisorSum`.
- Equation :
  `Papers.arxiv_2210_03457.sum_distincts_zpow_generalizedDivisorSum`.
- Equation : `Papers.arxiv_2210_03457.sum_distincts_pow_eq_sigma`.
- Equation : `Papers.arxiv_2210_03457.sum_distincts_smallestPart_eq_card_divisors`.
- Equation :
  `Papers.arxiv_2210_03457.card_distinctPartSizes_one_eq_sum_distincts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_03457

open scoped Finset
open Nat.Partition

/-! ### Generalized Divisor Function -/

/-- The two-variable generalized divisor function
$\sigma_{z,c}(n) = \sum_{d \mid n} d^z c^d$ for complex parameters `z, c : ℂ` and `n : ℕ`, equal
to `0` when `n = 0` since `(0 : ℕ).divisors = ∅`. -/
noncomputable def generalizedDivisorSum (z c : ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (d : ℂ) ^ z * c ^ d

/-- Definitional unfolding of `generalizedDivisorSum`. -/
theorem generalizedDivisorSum_def (z c : ℂ) (n : ℕ) :
    generalizedDivisorSum z c n = ∑ d ∈ n.divisors, (d : ℂ) ^ z * c ^ d := by
  rfl

/-- Evaluation of `generalizedDivisorSum` at `n = 0`. -/
@[simp, grind =]
theorem generalizedDivisorSum_zero (z c : ℂ) : generalizedDivisorSum z c 0 = 0 := by
  simp [generalizedDivisorSum_def]

/-- Evaluation of `generalizedDivisorSum` at `n = 1`. -/
@[simp, grind =]
theorem generalizedDivisorSum_one (z c : ℂ) : generalizedDivisorSum z c 1 = c := by
  simp [generalizedDivisorSum_def]

/-- For every positive integer `n`, evaluating `generalizedDivisorSum z c n` at `c = 0` gives `0`
because every divisor `d` of `n` is positive. -/
theorem generalizedDivisorSum_zero_right (z : ℂ) {n : ℕ} (hn : 0 < n) :
    generalizedDivisorSum z 0 n = 0 := by
  rw [generalizedDivisorSum_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
  simp [zero_pow hd_pos.ne']

/-- Evaluation of `generalizedDivisorSum` at a prime `p`: $\sigma_{z,c}(p) = c + p^z c^p$. -/
theorem generalizedDivisorSum_prime (z c : ℂ) {p : ℕ} (hp : Nat.Prime p) :
    generalizedDivisorSum z c p = c + (p : ℂ) ^ z * c ^ p := by
  rw [generalizedDivisorSum_def, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp

/-- At `c = 1` and natural exponent `k : ℕ`, `generalizedDivisorSum (k : ℂ) 1 n` coincides with
the classical divisor power sum `ArithmeticFunction.sigma k n`. -/
theorem generalizedDivisorSum_natCast_one (k n : ℕ) :
    generalizedDivisorSum (k : ℂ) 1 n = (ArithmeticFunction.sigma k n : ℂ) := by
  rw [generalizedDivisorSum_def, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [Complex.cpow_natCast, one_pow, mul_one, Nat.cast_pow]

/-- At `z = 0` and `c = 1`, `generalizedDivisorSum 0 1 n` equals the number of positive divisors
of `n`. -/
theorem generalizedDivisorSum_zero_one (n : ℕ) :
    generalizedDivisorSum 0 1 n = (n.divisors.card : ℂ) := by
  simp [generalizedDivisorSum_def]

/-! ### Master Identity, Generalized Divisor Sum Identity, and Specializations -/

/-- **Additive-group Bressoud–Subbarao master identity**: for any additive commutative group `M`,
function `f : ℕ → M`, and positive integer `n`,
$$\sum_{p \in \mathcal{D}(n)} (-1)^{\#(p) - 1}
  \sum_{j=1}^{s(p)} f(\ell(p) - s(p) + j) = \sum_{d \mid n} f(d).$$ -/
theorem sum_distincts_Icc_smallestPart_shift {M : Type*} [AddCommGroup M] (f : ℕ → M)
    {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : ℤ) ^ (p.parts.card - 1) •
          ∑ j ∈ Finset.Icc 1 p.smallestPart, f (p.largestPart - p.smallestPart + j) =
      ∑ d ∈ n.divisors, f d := by
  have hinner : ∀ p ∈ distincts n,
      ∑ j ∈ Finset.Icc 1 p.smallestPart, f (p.largestPart - p.smallestPart + j) =
        ∑ N ∈ (Finset.Icc 1 n).filter (fun N ↦ p ∈ bressoudSubbaraoSet n N), f N :=
    fun p hp ↦ by
      rw [← image_largestPart_sub_smallestPart_add_Icc hp,
        Finset.sum_image fun j₁ _ j₂ _ h ↦ Nat.add_left_cancel h]
  calc ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) •
          ∑ j ∈ Finset.Icc 1 p.smallestPart, f (p.largestPart - p.smallestPart + j)
      = ∑ p ∈ distincts n, ∑ N ∈ Finset.Icc 1 n,
          if p ∈ bressoudSubbaraoSet n N then (-1 : ℤ) ^ (p.parts.card - 1) • f N else 0 :=
        Finset.sum_congr rfl fun p hp ↦ by rw [hinner p hp, Finset.smul_sum, Finset.sum_filter]
    _ = ∑ N ∈ Finset.Icc 1 n, ∑ p ∈ distincts n,
          if p ∈ bressoudSubbaraoSet n N then (-1 : ℤ) ^ (p.parts.card - 1) • f N else 0 :=
        Finset.sum_comm
    _ = ∑ N ∈ Finset.Icc 1 n,
          (∑ p ∈ bressoudSubbaraoSet n N, (-1 : ℤ) ^ (p.parts.card - 1)) • f N :=
        Finset.sum_congr rfl fun N _ ↦ by
          have hfilt : (distincts n).filter (fun p ↦ p ∈ bressoudSubbaraoSet n N) =
              bressoudSubbaraoSet n N := Finset.ext fun p ↦ by
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hp ↦ (mem_bressoudSubbaraoSet.mp hp).1
          rw [← Finset.sum_filter, hfilt, Finset.sum_smul]
    _ = ∑ N ∈ (Finset.Icc 1 n).filter (· ∣ n), f N := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun N hN ↦ ?_
        rw [sum_bressoudSubbaraoSet_neg_one_pow hn (Finset.mem_Icc.mp hN).1]
        by_cases hdiv : N ∣ n <;> simp [hdiv]
    _ = ∑ d ∈ n.divisors, f d := Finset.sum_congr (Finset.ext fun d ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, hn.ne'⟩,
          fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, hd⟩⟩)
        fun _ _ ↦ rfl

/-- **Two-variable Bressoud–Subbarao weighted partition identity for complex exponents**: for any
`c, z : ℂ` and positive integer `n`,
$$\sum_{p \in \mathcal{D}(n)} (-1)^{\#(p) - 1}
  \sum_{j=1}^{s(p)} (\ell(p) - s(p) + j)^z c^{\ell(p) - s(p) + j} = \sigma_{z,c}(n).$$ -/
theorem sum_distincts_generalizedDivisorSum (c z : ℂ) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : ℂ) ^ (p.parts.card - 1) *
          ∑ j ∈ Finset.Icc 1 p.smallestPart,
            ((p.largestPart - p.smallestPart + j : ℕ) : ℂ) ^ z *
              c ^ (p.largestPart - p.smallestPart + j) =
      generalizedDivisorSum z c n := by
  rw [generalizedDivisorSum_def,
    ← sum_distincts_Icc_smallestPart_shift (fun d : ℕ ↦ (d : ℂ) ^ z * c ^ d) hn]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **Integer-exponent one-variable Bressoud–Subbarao weighted partition identity**: for any
`z : ℤ`, `c : ℂ`, and positive integer `n`,
$$\sum_{p \in \mathcal{D}(n)} (-1)^{\#(p) - 1}
  \sum_{j=1}^{s(p)} (\ell(p) - s(p) + j)^z c^{\ell(p) - s(p) + j} = \sigma_{z,c}(n).$$ -/
theorem sum_distincts_zpow_generalizedDivisorSum (z : ℤ) (c : ℂ) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : ℂ) ^ (p.parts.card - 1) *
          ∑ j ∈ Finset.Icc 1 p.smallestPart,
            ((p.largestPart - p.smallestPart + j : ℕ) : ℂ) ^ z *
              c ^ (p.largestPart - p.smallestPart + j) =
      generalizedDivisorSum (z : ℂ) c n := by
  rw [← sum_distincts_generalizedDivisorSum c (z : ℂ) hn]
  exact Finset.sum_congr rfl fun p _ ↦
    congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [Complex.cpow_intCast])

/-- **Bressoud–Subbarao weighted partition identity for the divisor power sum**: for any natural
exponent `z : ℕ` and positive integer `n`,
$$\sum_{p \in \mathcal{D}(n)} (-1)^{\#(p) - 1}
  \sum_{j=1}^{s(p)} (\ell(p) - s(p) + j)^z = \sigma_z(n).$$ -/
theorem sum_distincts_pow_eq_sigma (z : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : ℤ) ^ (p.parts.card - 1) *
          ∑ j ∈ Finset.Icc 1 p.smallestPart,
            ((p.largestPart - p.smallestPart + j : ℕ) : ℤ) ^ z =
      (ArithmeticFunction.sigma z n : ℤ) := by
  have h := sum_distincts_Icc_smallestPart_shift (fun d : ℕ ↦ ((d : ℤ) ^ z)) hn
  rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
  exact (Finset.sum_congr rfl fun p _ ↦ by rw [zsmul_eq_mul, Int.cast_id]).trans
    (h.trans (Finset.sum_congr rfl fun d _ ↦ by rw [Nat.cast_pow]))

/-- **Uchimura–Bressoud–Subbarao smallest-part divisor-count identity**: for any positive integer
`n`, the alternating sum of the smallest part over partitions of `n` into distinct parts equals the
number of positive divisors of `n`. -/
theorem sum_distincts_smallestPart_eq_card_divisors {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ) =
      (n.divisors.card : ℤ) := by
  have h := sum_distincts_pow_eq_sigma 0 hn
  simp only [pow_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one, ArithmeticFunction.sigma_apply] at h
  exact h

/-- **Single-part-size partition reformulation of the divisor-count identity**: for any positive
integer `n`, the number of partitions of `n` into a single part size equals
$\sum_{p \in \mathcal{D}(n)} (-1)^{\#(p) - 1} s(p)$. -/
theorem card_distinctPartSizes_one_eq_sum_distincts {n : ℕ} (hn : 0 < n) :
    ((distinctPartSizes n 1).card : ℤ) =
      ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ) := by
  rw [card_distinctPartSizes_one, sum_distincts_smallestPart_eq_card_divisors hn]

private lemma card_distincts_six : (distincts 6).card = 4 := by
  let distinctSubsets : Finset (Finset ℕ) :=
    (Finset.Icc 1 6).powerset.filter fun S ↦ ∑ x ∈ S, x = 6
  have hcard : (distincts 6).card = distinctSubsets.card := by
    refine Finset.card_bij (fun p _ ↦ p.parts.toFinset) ?_ ?_ ?_
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦ ?_, ?_⟩
      · have hmem := Multiset.mem_toFinset.mp hx
        exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, p.le_of_mem_parts hmem⟩
      · have hnodup : p.parts.Nodup := (Finset.mem_filter.mp hp).2
        have hval : p.parts.toFinset.val = p.parts := Multiset.dedup_eq_self.mpr hnodup
        simpa [Finset.sum_eq_multiset_sum] using (congrArg Multiset.sum hval).trans p.parts_sum
    · intro p₁ hp₁ p₂ hp₂ h
      apply Nat.Partition.ext
      rw [← Multiset.dedup_eq_self.mpr (Finset.mem_filter.mp hp₁).2,
        ← Multiset.dedup_eq_self.mpr (Finset.mem_filter.mp hp₂).2]
      exact congrArg Finset.val h
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have hpos : ∀ x ∈ S, 0 < x := fun x hx ↦ (Finset.mem_Icc.mp (hS.1 hx)).1
      refine ⟨⟨S.val, fun hx ↦ hpos _ hx, by simpa using hS.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.nodup⟩, by simp⟩
  rw [hcard]
  decide

/-- Concrete benchmark evaluations at `n = 6` verifying non-vacuity of `distincts 6`, nontrivial
multi-element signed cancellation in `bressoudSubbaraoSet 6 4` and `bressoudSubbaraoSet 6 3`, and
explicit values of the divisor-count, sum-of-divisors, and two-variable generalized divisor
identities. -/
theorem bressoud_subbarao_six_witness :
    (distincts 6).card = 4 ∧ (6 : ℕ).divisors.card = 4 ∧ (bressoudSubbaraoSet 6 4).card = 2 ∧
      (∑ p ∈ bressoudSubbaraoSet 6 4, (-1 : ℤ) ^ (p.parts.card - 1) = 0) ∧
      (bressoudSubbaraoSet 6 3).card = 3 ∧
      (∑ p ∈ bressoudSubbaraoSet 6 3, (-1 : ℤ) ^ (p.parts.card - 1) = 1) ∧
      (∑ p ∈ distincts 6, (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ) = 4) ∧
      (∑ p ∈ distincts 6, (-1 : ℤ) ^ (p.parts.card - 1) *
          ∑ j ∈ Finset.Icc 1 p.smallestPart,
            ((p.largestPart - p.smallestPart + j : ℕ) : ℤ) ^ 1 = 12) ∧
      generalizedDivisorSum 1 2 6 = 418 := by
  have hw := bressoudSubbaraoSet_six_witness
  refine ⟨card_distincts_six, by decide, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ?_, ?_, ?_⟩
  · rw [sum_distincts_smallestPart_eq_card_divisors (by omega)]; decide
  · rw [sum_distincts_pow_eq_sigma 1 (by omega), ArithmeticFunction.sigma_apply]; decide
  · have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
    rw [generalizedDivisorSum_def, hdiv6]
    norm_num [Complex.cpow_one]

end Papers.arxiv_2210_03457
