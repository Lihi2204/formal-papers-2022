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

public import Papers.arxiv_2210_03457.AndrewsGarvanLiang
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Coefficient-Transfer Master Identities and Power-Weighted Partition Reductions

This module builds on `Papers.arxiv_2210_03457.AndrewsGarvanLiang` to formalize under standard
Lean axioms the coefficient-transfer master identities, complex-power and commutative-ring
specializations, boundary counterexamples at $k = 0$, and $k = 1, 2$ divisor reductions from
`arXiv:2210.03457v1`:

- **Coefficient-transfer master identities (`Papers.arxiv_2210_03457`)**:
  Evaluates the $\mathbb{Z}[X]$ Andrews–Garvan–Liang polynomial identities along an arbitrary
  additive group-valued sequence $f : \mathbb{N} \to M$, establishing the $f(0) = 0$ full-range
  transfer, the unrestricted positive-index transfer filtered by $j < \ell(\pi)$, and the
  interval-sum transfer separating $\nu_d(\pi) \ge 2$ from $\sum_{d \mid n} f(d)$.
- **Complex-exponent identities, $k = 0$ counterexamples, and $k = 1, 2$ reductions**:
  Specializes the coefficient-transfer identities to $(m : \mathbb{C})^k c^m$ (for
  $\mathrm{Re}(k) > 0$ on the literal range $0 \le j \le \nu_d(\pi)$, and for all
  $k \in \mathbb{C}$ on the positive-base range $j < \ell(\pi)$) and to positive natural
  exponents over any commutative ring, records explicit $n = 1, k = 0$ counterexamples to the
  unfiltered complex formulas, and evaluates the $k = 1$ and $k = 2$ cases in terms of $d(n)$,
  $\sigma_1(n)$, and $p^{(2)}(n)$.

## Main declarations

- `Papers.arxiv_2210_03457.sum_distincts_smallestPart_apply_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_apply_eq_filter_lt`,
  `Papers.arxiv_2210_03457.sum_distincts_Icc_smallestPart_apply_eq`:
  additive-group coefficient-transfer master identities.
- `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_mul_pow_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_mul_pow_eq_filter_lt`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_pow_mul_pow_eq`:
  smallest-part power-and-geometric weighted partition identities.
- `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_eq_filter_lt`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_pow_eq`:
  $c = 1$ specializations.
- `Papers.arxiv_2210_03457.d_on_agl_counterexample_at_zero`,
  `Papers.arxiv_2210_03457.ffw_exponent_zero_counterexample`:
  concrete $n = 1, k = 0$ counterexamples for the unfiltered complex-power formulas.
- `Papers.arxiv_2210_03457.sum_partition_alternating_largestPart_sub_eq_card_divisors`,
  `Papers.arxiv_2210_03457.sum_neg_one_pow_numDistinctParts_choose_mul_sq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_sq_eq`:
  $k = 1$ and $k = 2$ divisor and two-distinct-part-sizes reductions.

## Source correspondence

Source file: `main.tex` (`arXiv:2210.03457v1`):

- :
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_apply_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_apply_eq_filter_lt`.
- :
  `Papers.arxiv_2210_03457.sum_distincts_Icc_smallestPart_apply_eq`.
- , :
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_mul_pow_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_mul_pow_eq_filter_lt`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_pow_mul_pow_eq`,
  `Papers.arxiv_2210_03457.d_on_agl_counterexample_at_zero`.
- , :
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_eq_filter_lt`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_pow_eq`,
  `Papers.arxiv_2210_03457.ffw_exponent_zero_counterexample`.
- :
  `Papers.arxiv_2210_03457.sum_partition_alternating_largestPart_sub_eq_card_divisors`.
- : `Papers.arxiv_2210_03457.sum_neg_one_pow_numDistinctParts_choose_mul_sq`.
- : `Papers.arxiv_2210_03457.sum_distincts_smallestPart_sq_eq`.

## Formalization Notes

Statement discrepancies and formalization notes:

- In  and , the source states the identities unconditionally for all complex
  numbers $k \in \mathbb{C}$, deriving them for real $k > 0$ via the operator
  $D^k = (c \frac{d}{dc})^k$ (which annihilates $c^0$ constant terms) and appealing to analytic
  continuation in $k$. Whenever a partition $\pi$ satisfies $\ell(\pi) = \nu_d(\pi)$ (for example,
  $\pi = (1)$ at $n = 1$), the $j = \nu_d(\pi)$ summand on the right-hand side has base
  $\ell(\pi) - j = 0$. Under the standard convention $0^0 = 1$, the literal right-hand sum differs
  from the left-hand side at $k = 0$
  (`Papers.arxiv_2210_03457.d_on_agl_counterexample_at_zero`,
  `Papers.arxiv_2210_03457.ffw_exponent_zero_counterexample`), and $0^k$ is only continuous at
  $0^+$ for $\mathrm{Re}(k) > 0$. Accordingly, we formalize the literal range
  $0 \le j \le \nu_d(\pi)$ under `0 < k.re`
  (`Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_mul_pow_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_eq`), the positive-integer exponent
  case over any commutative ring under `0 < k`
  (`Papers.arxiv_2210_03457.sum_distincts_smallestPart_pow_mul_pow_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_pow_eq`), and the entire analytic
  continuation over all $k \in \mathbb{C}$ by restricting the inner sum to positive bases
  $j < \ell(\pi)$
  (`Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_mul_pow_eq_filter_lt`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cpow_eq_filter_lt`).
-/

public section

namespace Papers.arxiv_2210_03457

open Nat.Partition
open scoped Finset Polynomial

/-! ### Section 1: General Coefficient-Transfer Master Identities -/

section CoeffTransfer

private noncomputable def liftPolyCoeff {M : Type*} [AddCommGroup M] (f : ℕ → M) : ℤ[X] →+ M where
  toFun P := P.sum fun m a ↦ a • f m
  map_zero' := Polynomial.sum_zero_index _
  map_add' P Q := Polynomial.sum_add_index P Q _ (fun _ ↦ zero_smul ℤ _)
    (fun _ a₁ a₂ ↦ add_smul a₁ a₂ _)

private theorem liftPolyCoeff_C_mul_X_pow {M : Type*} [AddCommGroup M] (f : ℕ → M) (a : ℤ)
    (m : ℕ) :
    liftPolyCoeff f (Polynomial.C a * (Polynomial.X : ℤ[X]) ^ m) = a • f m := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.sum_monomial_index a (fun k b ↦ b • f k) (zero_smul ℤ (f m))

private theorem liftPolyCoeff_C {M : Type*} [AddCommGroup M] (f : ℕ → M) (a : ℤ) :
    liftPolyCoeff f (Polynomial.C a) = a • f 0 := by
  simpa using liftPolyCoeff_C_mul_X_pow f a 0

private theorem X_pow_sub_mul_X_sub_one_pow (ℓ v : ℕ) (hv : v ≤ ℓ) :
    (Polynomial.X : ℤ[X]) ^ (ℓ - v) * ((Polynomial.X : ℤ[X]) - 1) ^ v =
      ∑ j ∈ Finset.range (v + 1),
        Polynomial.C ((-1 : ℤ) ^ j * (v.choose j : ℤ)) * (Polynomial.X : ℤ[X]) ^ (ℓ - j) := by
  have hexp : ((Polynomial.X : ℤ[X]) - 1) ^ v = ((-1 : ℤ[X]) + Polynomial.X) ^ v := by ring
  rw [hexp, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : ℓ - v + (v - j) = ℓ - j := by omega
  rw [map_mul, map_pow, map_neg, map_one, map_natCast]
  calc (Polynomial.X : ℤ[X]) ^ (ℓ - v) *
        ((-1) ^ j * Polynomial.X ^ (v - j) * (v.choose j : ℤ[X]))
      = (-1 : ℤ[X]) ^ j * (v.choose j : ℤ[X]) *
          ((Polynomial.X : ℤ[X]) ^ (ℓ - v) * Polynomial.X ^ (v - j)) := by ring
    _ = (-1 : ℤ[X]) ^ j * (v.choose j : ℤ[X]) * (Polynomial.X : ℤ[X]) ^ (ℓ - j) := by
          rw [← pow_add, hsub]

private theorem largestPart_eq_of_replicate_div {n d : ℕ} {p : n.Partition} (hd : d ∈ n.divisors)
    (hparts : p.parts = Multiset.replicate (n / d) d) : p.largestPart = d := by
  obtain ⟨hd_dvd, hn⟩ := Nat.mem_divisors.mp hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) hd_pos
  rw [largestPart_eq_iff hd_pos, hparts]
  exact ⟨Multiset.mem_replicate.mpr ⟨hq_pos.ne', rfl⟩,
    fun a ha ↦ by rw [(Multiset.mem_replicate.mp ha).2]⟩

private theorem sum_distinctPartSizes_one_largestPart_apply {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (n : ℕ) :
    ∑ p ∈ distinctPartSizes n 1, f p.largestPart = ∑ d ∈ n.divisors, f d := by
  refine Finset.sum_bij (fun p _ ↦ p.largestPart) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨d, hd, hparts⟩ := mem_distinctPartSizes_one_iff.mp hp
    rwa [largestPart_eq_of_replicate_div hd hparts]
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨d₁, hd₁, hparts₁⟩ := mem_distinctPartSizes_one_iff.mp hp₁
    obtain ⟨d₂, hd₂, hparts₂⟩ := mem_distinctPartSizes_one_iff.mp hp₂
    rw [largestPart_eq_of_replicate_div hd₁ hparts₁,
      largestPart_eq_of_replicate_div hd₂ hparts₂] at heq
    subst heq; exact Nat.Partition.ext (hparts₁.trans hparts₂.symm)
  · intro d hd
    obtain ⟨hd_dvd, hn⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
    let p : n.Partition :=
      { parts := Multiset.replicate (n / d) d
        parts_pos := fun ha ↦ (Multiset.mem_replicate.mp ha).2 ▸ hd_pos
        parts_sum := by rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel hd_dvd] }
    exact ⟨p, mem_distinctPartSizes_one_iff.mpr ⟨d, hd, rfl⟩,
      largestPart_eq_of_replicate_div hd rfl⟩

end CoeffTransfer

/-- **Coefficient-transfer identity for `smallestPart` (`f 0 = 0`)**: for any additive commutative
group `M`, any sequence `f : ℕ → M` with `f 0 = 0`, and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} \cdot f(s(\pi))
  = \sum_{\pi \in \mathcal{P}(n)} \sum_{j=0}^{\nu_d(\pi)}
      (-1)^j \binom{\nu_d(\pi)}{j} \cdot f(\ell(\pi) - j).$$ -/
theorem sum_distincts_smallestPart_apply_eq {M : Type*} [AddCommGroup M] (f : ℕ → M)
    (hf0 : f 0 = 0) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) • f p.smallestPart =
      ∑ p : n.Partition,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          ((-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ)) • f (p.largestPart - j) := by
  have hpoly := congrArg (liftPolyCoeff f)
    (sum_distincts_pow_smallestPart_sub_one_eq (Polynomial.X : ℤ[X]) hn)
  rw [map_sum, map_sum] at hpoly
  refine Eq.trans ?_ (Eq.trans hpoly ?_)
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hterm :
        (-1 : ℤ[X]) ^ (p.parts.card - 1) * ((Polynomial.X : ℤ[X]) ^ p.smallestPart - 1) =
          Polynomial.C ((-1 : ℤ) ^ (p.parts.card - 1)) * (Polynomial.X : ℤ[X]) ^ p.smallestPart -
            Polynomial.C ((-1 : ℤ) ^ (p.parts.card - 1)) := by
      rw [map_pow, map_neg, map_one]; ring
    rw [hterm, map_sub, liftPolyCoeff_C_mul_X_pow, liftPolyCoeff_C, hf0, smul_zero, sub_zero]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [X_pow_sub_mul_X_sub_one_pow p.largestPart p.numDistinctParts
      (numDistinctParts_le_largestPart p), map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ liftPolyCoeff_C_mul_X_pow f _ _

/-- **Unrestricted coefficient-transfer identity for `smallestPart` (filtered by
`j < p.largestPart`)**: for any additive commutative group `M`, any sequence `f : ℕ → M` (without
assuming `f 0 = 0`), and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} \cdot f(s(\pi))
  = \sum_{\pi \in \mathcal{P}(n)} \sum_{\substack{0 \le j \le \nu_d(\pi) \\ j < \ell(\pi)}}
      (-1)^j \binom{\nu_d(\pi)}{j} \cdot f(\ell(\pi) - j).$$ -/
theorem sum_distincts_smallestPart_apply_eq_filter_lt {M : Type*} [AddCommGroup M] (f : ℕ → M)
    {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) • f p.smallestPart =
      ∑ p : n.Partition,
        ∑ j ∈ (Finset.range (p.numDistinctParts + 1)).filter (· < p.largestPart),
          ((-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ)) • f (p.largestPart - j) := by
  let g : ℕ → M := fun m ↦ if m = 0 then 0 else f m
  have hmain := sum_distincts_smallestPart_apply_eq g rfl hn
  refine Eq.trans ?_ (Eq.trans hmain ?_)
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [g, (smallestPart_pos hn p).ne', ↓reduceIte]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : j < p.largestPart
    · simp only [g, hlt, ↓reduceIte]
      split_ifs <;> [omega; rfl]
    · simp only [g, hlt, ↓reduceIte, (by omega : p.largestPart - j = 0), smul_zero]

/-- **Coefficient-transfer identity for interval sums over `1 .. p.smallestPart`**: for any
additive commutative group `M`, any sequence `f : ℕ → M`, and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} \sum_{j=1}^{s(\pi)} f(j)
  = \sum_{\substack{\pi \in \mathcal{P}(n) \\ \nu_d(\pi) \ge 2}}
      \sum_{j=0}^{\nu_d(\pi) - 1} (-1)^j \binom{\nu_d(\pi) - 1}{j} \cdot f(\ell(\pi) - j)
    + \sum_{d \mid n} f(d).$$ -/
theorem sum_distincts_Icc_smallestPart_apply_eq {M : Type*} [AddCommGroup M] (f : ℕ → M)
    {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : ℤ) ^ (p.parts.card - 1) • ∑ j ∈ Finset.Icc 1 p.smallestPart, f j =
      (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ 2 ≤ p.numDistinctParts),
        ∑ j ∈ Finset.range p.numDistinctParts,
          ((-1 : ℤ) ^ j * ((p.numDistinctParts - 1).choose j : ℤ)) • f (p.largestPart - j)) +
        ∑ d ∈ n.divisors, f d := by
  have hpoly := congrArg (liftPolyCoeff f) (sum_distincts_Icc_pow_eq (Polynomial.X : ℤ[X]) hn)
  rw [map_sum, map_sum] at hpoly
  have hlhs :
      ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) • ∑ j ∈ Finset.Icc 1 p.smallestPart, f j =
        ∑ p ∈ distincts n, liftPolyCoeff f ((-1 : ℤ[X]) ^ (p.parts.card - 1) *
          ∑ j ∈ Finset.Icc 1 p.smallestPart, (Polynomial.X : ℤ[X]) ^ j) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (-1 : ℤ[X]) ^ (p.parts.card - 1) * (Polynomial.X : ℤ[X]) ^ j =
        Polynomial.C ((-1 : ℤ) ^ (p.parts.card - 1)) * (Polynomial.X : ℤ[X]) ^ j := by
      rw [map_pow, map_neg, map_one]
    rw [hc, liftPolyCoeff_C_mul_X_pow]
  have hrhs_all :
      ∑ p : n.Partition, liftPolyCoeff f
          ((Polynomial.X : ℤ[X]) ^ (p.largestPart - p.numDistinctParts + 1) *
            ((Polynomial.X : ℤ[X]) - 1) ^ (p.numDistinctParts - 1)) =
        ∑ p : n.Partition, ∑ j ∈ Finset.range p.numDistinctParts,
          ((-1 : ℤ) ^ j * ((p.numDistinctParts - 1).choose j : ℤ)) • f (p.largestPart - j) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hv_pos := numDistinctParts_pos hn p
    have hv_le := numDistinctParts_le_largestPart p
    rw [(by omega : p.largestPart - p.numDistinctParts + 1 =
        p.largestPart - (p.numDistinctParts - 1)),
      X_pow_sub_mul_X_sub_one_pow p.largestPart (p.numDistinctParts - 1) (by omega),
      Nat.sub_add_cancel hv_pos, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ liftPolyCoeff_C_mul_X_pow f _ _
  rw [hlhs, hpoly, hrhs_all, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : n.Partition ↦ 2 ≤ p.numDistinctParts)]
  congr 1
  have hfilter_eq :
      Finset.univ.filter (fun p : n.Partition ↦ ¬ 2 ≤ p.numDistinctParts) =
        distinctPartSizes n 1 := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_distinctPartSizes]
    have := numDistinctParts_pos hn p; omega
  rw [hfilter_eq, ← sum_distinctPartSizes_one_largestPart_apply f n]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [mem_distinctPartSizes.mp hp]; simp

/-! ### Section 2: Power-Weighted Partition Identities and $k = 0$ Counterexamples -/

/-- **Smallest-part complex-power and geometric weighted partition identity (`0 < k.re`)**:
for any `k : ℂ` with `0 < k.re`, any `c : ℂ`, and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^k c^{s(\pi)}
  = \sum_{\pi \in \mathcal{P}(n)} \sum_{j=0}^{\nu_d(\pi)}
      (-1)^j \binom{\nu_d(\pi)}{j} (\ell(\pi) - j)^k c^{\ell(\pi) - j}.$$ -/
theorem sum_distincts_smallestPart_cpow_mul_pow_eq {k : ℂ} (hk : 0 < k.re) (c : ℂ) {n : ℕ}
    (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ k * c ^ p.smallestPart =
      ∑ p : n.Partition,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
            ((p.largestPart - j : ℕ) : ℂ) ^ k * c ^ (p.largestPart - j) := by
  have hk0 : k ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Complex.zero_re] at hk)
  have hf0 : ((0 : ℕ) : ℂ) ^ k * c ^ (0 : ℕ) = 0 := by
    rw [Nat.cast_zero, Complex.zero_cpow hk0, zero_mul]
  have h := sum_distincts_smallestPart_apply_eq (fun m : ℕ ↦ (m : ℂ) ^ k * c ^ m) hf0 hn
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_mul,
    Int.cast_natCast] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
    (h.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- **Entire analytic continuation of the smallest-part complex-power weighted partition
identity**: for **all** `k c : ℂ` and any positive integer `n`, restricting the inner sum to
positive bases `j < p.largestPart` yields an identity valid on all of `ℂ`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^k c^{s(\pi)}
  = \sum_{\pi \in \mathcal{P}(n)} \sum_{\substack{0 \le j \le \nu_d(\pi) \\ j < \ell(\pi)}}
      (-1)^j \binom{\nu_d(\pi)}{j} (\ell(\pi) - j)^k c^{\ell(\pi) - j}.$$ -/
theorem sum_distincts_smallestPart_cpow_mul_pow_eq_filter_lt (k c : ℂ) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ k * c ^ p.smallestPart =
      ∑ p : n.Partition,
        ∑ j ∈ (Finset.range (p.numDistinctParts + 1)).filter (· < p.largestPart),
          (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
            ((p.largestPart - j : ℕ) : ℂ) ^ k * c ^ (p.largestPart - j) := by
  have h := sum_distincts_smallestPart_apply_eq_filter_lt (fun m : ℕ ↦ (m : ℂ) ^ k * c ^ m) hn
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_mul,
    Int.cast_natCast] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
    (h.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- **Smallest-part natural-power and geometric weighted partition identity**: over any
commutative ring `R`, for any positive natural exponent `0 < k`, any `c : R`, and any positive
integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^k c^{s(\pi)}
  = \sum_{\pi \in \mathcal{P}(n)} \sum_{j=0}^{\nu_d(\pi)}
      (-1)^j \binom{\nu_d(\pi)}{j} (\ell(\pi) - j)^k c^{\ell(\pi) - j}.$$ -/
theorem sum_distincts_smallestPart_pow_mul_pow_eq {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k)
    (c : R) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n,
        (-1 : R) ^ (p.parts.card - 1) * (p.smallestPart : R) ^ k * c ^ p.smallestPart =
      ∑ p : n.Partition,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          (-1 : R) ^ j * (p.numDistinctParts.choose j : R) *
            ((p.largestPart - j : ℕ) : R) ^ k * c ^ (p.largestPart - j) := by
  have hf0 : ((0 : ℕ) : R) ^ k * c ^ (0 : ℕ) = 0 := by
    rw [Nat.cast_zero, zero_pow hk.ne', zero_mul]
  have h := sum_distincts_smallestPart_apply_eq (fun m : ℕ ↦ (m : R) ^ k * c ^ m) hf0 hn
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_mul,
    Int.cast_natCast] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
    (h.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- **Fokkink–Fokkink–Wang complex-power generalization (`0 < k.re`)**: for any `k : ℂ` with
`0 < k.re` and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^k
  = \sum_{\pi \in \mathcal{P}(n)} \sum_{j=0}^{\nu_d(\pi)}
      (-1)^j \binom{\nu_d(\pi)}{j} (\ell(\pi) - j)^k.$$ -/
theorem sum_distincts_smallestPart_cpow_eq {k : ℂ} (hk : 0 < k.re) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n, (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ k =
      ∑ p : n.Partition,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
            ((p.largestPart - j : ℕ) : ℂ) ^ k := by
  simpa only [one_pow, mul_one] using sum_distincts_smallestPart_cpow_mul_pow_eq hk (1 : ℂ) hn

/-- **Entire analytic continuation of the Fokkink–Fokkink–Wang complex-power identity**: for
**all** `k : ℂ` and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^k
  = \sum_{\pi \in \mathcal{P}(n)} \sum_{\substack{0 \le j \le \nu_d(\pi) \\ j < \ell(\pi)}}
      (-1)^j \binom{\nu_d(\pi)}{j} (\ell(\pi) - j)^k.$$ -/
theorem sum_distincts_smallestPart_cpow_eq_filter_lt (k : ℂ) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n, (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ k =
      ∑ p : n.Partition,
        ∑ j ∈ (Finset.range (p.numDistinctParts + 1)).filter (· < p.largestPart),
          (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
            ((p.largestPart - j : ℕ) : ℂ) ^ k := by
  simpa only [one_pow, mul_one] using
    sum_distincts_smallestPart_cpow_mul_pow_eq_filter_lt k (1 : ℂ) hn

/-- **Fokkink–Fokkink–Wang natural-power generalization**: over any commutative ring `R`, for any
positive natural exponent `0 < k` and any positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^k
  = \sum_{\pi \in \mathcal{P}(n)} \sum_{j=0}^{\nu_d(\pi)}
      (-1)^j \binom{\nu_d(\pi)}{j} (\ell(\pi) - j)^k.$$ -/
theorem sum_distincts_smallestPart_pow_eq {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k) {n : ℕ}
    (hn : 0 < n) :
    ∑ p ∈ distincts n, (-1 : R) ^ (p.parts.card - 1) * (p.smallestPart : R) ^ k =
      ∑ p : n.Partition,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          (-1 : R) ^ j * (p.numDistinctParts.choose j : R) *
            ((p.largestPart - j : ℕ) : R) ^ k := by
  simpa only [one_pow, mul_one] using sum_distincts_smallestPart_pow_mul_pow_eq hk (1 : R) hn

/-- **Boundary counterexample at $k = 0$ for the unfiltered two-parameter identity**: at `n = 1`,
`k = 0`, and `c = 1`, the literal left-hand side of
`sum_distincts_smallestPart_cpow_mul_pow_eq` evaluates to `1`, whereas the unfiltered right-hand
side over `j ∈ Finset.range (p.numDistinctParts + 1)` evaluates to `0` because the `j = 1` summand
has `(0 : ℂ) ^ (0 : ℂ) = 1`, so the two sides are unequal. -/
theorem d_on_agl_counterexample_at_zero :
    (∑ p ∈ distincts 1,
      (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) *
        (1 : ℂ) ^ p.smallestPart = 1) ∧
    (∑ p : (1 : ℕ).Partition,
      ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) * (1 : ℂ) ^ (p.largestPart - j) = 0) ∧
    (∑ p ∈ distincts 1,
      (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) *
        (1 : ℂ) ^ p.smallestPart ≠
    ∑ p : (1 : ℕ).Partition,
      ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) * (1 : ℂ) ^ (p.largestPart - j)) := by
  have hdist : distincts 1 = {indiscrete 1} := by
    ext p
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim p (indiscrete 1), fun h ↦ by
      rw [h, indiscrete_parts one_ne_zero]; exact Multiset.nodup_singleton 1⟩
  have hlhs : ∑ p ∈ distincts 1,
      (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) *
        (1 : ℂ) ^ p.smallestPart = 1 := by
    rw [hdist, Finset.sum_singleton, indiscrete_parts one_ne_zero, Multiset.card_singleton,
      smallestPart_indiscrete]; simp
  have hrhs : ∑ p : (1 : ℕ).Partition,
      ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) * (1 : ℂ) ^ (p.largestPart - j) = 0 := by
    rw [Fintype.sum_unique, Subsingleton.elim (default : (1 : ℕ).Partition) (indiscrete 1),
      numDistinctParts_indiscrete Nat.one_pos, largestPart_indiscrete, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; exact one_ne_zero⟩

/-- **Boundary counterexample at $k = 0$ for the unfiltered $c = 1$ identity**: at `n = 1` and
`k = 0`, the literal left-hand side of `sum_distincts_smallestPart_cpow_eq` equals `1`, whereas
the unfiltered right-hand side equals `0`, so the two sides are unequal. -/
theorem ffw_exponent_zero_counterexample :
    (∑ p ∈ distincts 1, (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) = 1) ∧
    (∑ p : (1 : ℕ).Partition,
      ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) = 0) ∧
    (∑ p ∈ distincts 1, (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) ≠
    ∑ p : (1 : ℕ).Partition,
      ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ)) := by
  simpa only [one_pow, mul_one] using d_on_agl_counterexample_at_zero

/-! ### Section 3: $k = 1$ and $k = 2$ Divisor and Partition Reductions -/

/-- **$k = 1$ alternating partition-sum evaluation**: for every positive integer `n`, the $k = 1$
right-hand sum over all partitions of `n` reduces to the number of divisors $d(n)$,
$$\sum_{\pi \in \mathcal{P}(n)} \sum_{j=0}^{\nu_d(\pi)}
    (-1)^j \binom{\nu_d(\pi)}{j} (\ell(\pi) - j) = d(n).$$ -/
theorem sum_partition_alternating_largestPart_sub_eq_card_divisors {n : ℕ} (hn : 0 < n) :
    ∑ p : n.Partition,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * ((p.largestPart - j : ℕ) : ℤ) =
      (n.divisors.card : ℤ) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : n.Partition ↦ p.numDistinctParts = 1)]
  have h1 :
      ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.numDistinctParts = 1),
          ∑ j ∈ Finset.range (p.numDistinctParts + 1),
            (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * ((p.largestPart - j : ℕ) : ℤ) =
        (n.divisors.card : ℤ) := by
    rw [← distinctPartSizes_def, ← card_distinctPartSizes_one]
    have hinner : ∀ p ∈ distinctPartSizes n 1,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * ((p.largestPart - j : ℕ) : ℤ) =
          1 := fun p hp ↦ by
      have hv1 : p.numDistinctParts = 1 := mem_distinctPartSizes.mp hp
      have hℓ1 : 1 ≤ p.largestPart := hv1 ▸ numDistinctParts_le_largestPart p
      rw [hv1, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_one,
        Nat.choose_self, Nat.cast_sub hℓ1]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 :
      ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ ¬ p.numDistinctParts = 1),
          ∑ j ∈ Finset.range (p.numDistinctParts + 1),
            (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * ((p.largestPart - j : ℕ) : ℤ) =
        0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hv_pos := numDistinctParts_pos hn p
    have hv_le := numDistinctParts_le_largestPart p
    have hdeg : (Polynomial.X : ℤ[X]).natDegree < p.numDistinctParts := by
      rw [Polynomial.natDegree_X]; omega
    refine Eq.trans ?_
      (Polynomial.sum_neg_one_pow_choose_mul_eval_sub_of_natDegree_lt hdeg (p.largestPart : ℤ))
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hv_le),
      Polynomial.eval_X]
  rw [h1, h2, add_zero]

/-- **Alternating quadratic binomial evaluation on `numDistinctParts`**: for every positive
integer `n` and every partition `p : n.Partition`,
$$\sum_{j=0}^{\nu_d(p)} (-1)^j \binom{\nu_d(p)}{j} j^2 =
  \begin{cases}
    -1, & \nu_d(p) = 1, \\
    2, & \nu_d(p) = 2, \\
    0, & \nu_d(p) > 2.
  \end{cases}$$ -/
theorem sum_neg_one_pow_numDistinctParts_choose_mul_sq {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * (j : ℤ) ^ 2 =
      if p.numDistinctParts = 1 then -1 else if p.numDistinctParts = 2 then 2 else 0 := by
  have hv_pos := numDistinctParts_pos hn p
  by_cases hv1 : p.numDistinctParts = 1
  · simp [hv1, Finset.sum_range_succ]
  · by_cases hv2 : p.numDistinctParts = 2
    · simp [hv2, Finset.sum_range_succ]
    · simp only [hv1, hv2, ↓reduceIte]
      have hdeg : ((Polynomial.X : ℤ[X]) ^ 2).natDegree < p.numDistinctParts :=
        (Polynomial.natDegree_X_pow_le 2).trans_lt (by omega)
      refine Eq.trans ?_ (Polynomial.sum_neg_one_pow_choose_mul_eval_sub_of_natDegree_lt hdeg 0)
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.eval_pow, Polynomial.eval_X]

/-- **$k = 2$ smallest-part weighted partition evaluation**: for every positive integer `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^2
  = 2\sigma_1(n) - d(n) + 2 p^{(2)}(n).$$ -/
theorem sum_distincts_smallestPart_sq_eq {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ) ^ 2 =
      2 * (ArithmeticFunction.sigma 1 n : ℤ) - (n.divisors.card : ℤ) +
        2 * ((distinctPartSizes n 2).card : ℤ) := by
  rw [sum_distincts_smallestPart_pow_eq (by omega : 0 < 2) hn,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : n.Partition ↦ p.numDistinctParts = 1)]
  have h1 :
      ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.numDistinctParts = 1),
          ∑ j ∈ Finset.range (p.numDistinctParts + 1),
            (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * ((p.largestPart - j : ℕ) : ℤ) ^ 2 =
        2 * (ArithmeticFunction.sigma 1 n : ℤ) - (n.divisors.card : ℤ) := by
    rw [← distinctPartSizes_def]
    have hinner : ∀ p ∈ distinctPartSizes n 1,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * ((p.largestPart - j : ℕ) : ℤ) ^ 2 =
          2 * (p.largestPart : ℤ) - 1 := fun p hp ↦ by
      have hv1 : p.numDistinctParts = 1 := mem_distinctPartSizes.mp hp
      have hℓ1 : 1 ≤ p.largestPart := hv1 ▸ numDistinctParts_le_largestPart p
      rw [hv1, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_one,
        Nat.choose_self, Nat.cast_sub hℓ1]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      sum_largestPart_distinctPartSizes_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_distinctPartSizes_one]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun p : n.Partition ↦ ¬ p.numDistinctParts = 1))
    (fun p : n.Partition ↦ p.numDistinctParts = 2)]
  have hfilter2 :
      (Finset.univ.filter (fun p : n.Partition ↦ ¬ p.numDistinctParts = 1)).filter
          (fun p : n.Partition ↦ p.numDistinctParts = 2) = distinctPartSizes n 2 := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_distinctPartSizes]; omega
  have h2 :
      ∑ p ∈ distinctPartSizes n 2,
          ∑ j ∈ Finset.range (p.numDistinctParts + 1),
            (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * ((p.largestPart - j : ℕ) : ℤ) ^ 2 =
        2 * ((distinctPartSizes n 2).card : ℤ) := by
    have hinner : ∀ p ∈ distinctPartSizes n 2,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * ((p.largestPart - j : ℕ) : ℤ) ^ 2 =
          2 := fun p hp ↦ by
      have hv2 : p.numDistinctParts = 2 := mem_distinctPartSizes.mp hp
      have hℓ2 : 2 ≤ p.largestPart := hv2 ▸ numDistinctParts_le_largestPart p
      rw [hv2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_one,
        Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self,
        Nat.cast_sub (by omega : 1 ≤ p.largestPart), Nat.cast_sub hℓ2]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 :
      ∑ p ∈ (Finset.univ.filter (fun p : n.Partition ↦ ¬ p.numDistinctParts = 1)).filter
            (fun p : n.Partition ↦ ¬ p.numDistinctParts = 2),
          ∑ j ∈ Finset.range (p.numDistinctParts + 1),
            (-1 : ℤ) ^ j * (p.numDistinctParts.choose j : ℤ) * ((p.largestPart - j : ℕ) : ℤ) ^ 2 =
        0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hv_pos := numDistinctParts_pos hn p
    have hv_le := numDistinctParts_le_largestPart p
    have hdeg : ((Polynomial.X : ℤ[X]) ^ 2).natDegree < p.numDistinctParts :=
      (Polynomial.natDegree_X_pow_le 2).trans_lt (by omega)
    refine Eq.trans ?_
      (Polynomial.sum_neg_one_pow_choose_mul_eval_sub_of_natDegree_lt hdeg (p.largestPart : ℤ))
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hv_le),
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hfilter2, h1, h2, h3, add_zero]

end Papers.arxiv_2210_03457
