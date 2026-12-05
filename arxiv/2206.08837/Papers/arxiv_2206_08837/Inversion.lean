module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank,
   "Moment Generating Stirling Numbers and Applications", arXiv:2206.08837,
   https://arxiv.org/abs/2206.08837. Original paper copyright (c) 2022 Ludwig Frank,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2206_08837.Basic

/-!
# Moment Generating Stirling Numbers: Second-Parameter Summations and Binomial Inversions

Second-parameter summations, binomial-power expansions, alternating sums, binomial inversions,
and integer-shift expansions from Section 2.1 (lines 201--307) of Ludwig Frank,
*Moment Generating Stirling Numbers and Applications* (`arXiv:2206.08837`).

## Main declarations

- `add_pow_eq_sum_ringChoose_mul_momentStirlingSecond`,
  `Real.add_pow_eq_sum_choose_mul_momentStirlingSecond`,
  `add_pow_eq_sum_choose_mul_momentStirlingSecond`,
  `add_pow_eq_sum_int_ringChoose_mul_momentStirlingSecond_sub`,
  `mul_add_pow_eq_sum_choose_mul_momentStirlingSecond`.
- `sum_alternating_momentStirlingSecond`, `sum_alternating_momentStirlingSecond_one`,
  `sum_alternating_momentStirlingSecond_range_pred`,
  `sum_alternating_zpow_momentStirlingSecond_range`, `sum_neg_one_pow_mul_momentStirlingSecond`,
  `sum_alternating_momentStirlingSecond_zero`,
  `sum_Icc_alternating_ringChoose_mul_momentStirlingSecond`,
  `sum_Icc_alternating_ringChoose_mul_momentStirlingSecond_zero`.
- `momentStirlingSecond_add_natCast`, `momentStirlingSecond_mul_natCast_eq_sum`,
  `momentStirlingSecond_mul_natCast_of_le`.

## Source correspondence

Source file: `main.tex`, Section 2.1 (lines 201--307):

- `\label{a7a}`, line 219, `\label{a7a2}`:
  `add_pow_eq_sum_choose_mul_momentStirlingSecond`,
  `add_pow_eq_sum_ringChoose_mul_momentStirlingSecond`,
  `Real.add_pow_eq_sum_choose_mul_momentStirlingSecond`,
  `add_pow_eq_sum_int_ringChoose_mul_momentStirlingSecond_sub`,
  `mul_add_pow_eq_sum_choose_mul_momentStirlingSecond`.
- `\label{a24}`--`\label{a28}`, `\label{Interpretation}`:
  `sum_alternating_momentStirlingSecond`, `sum_alternating_momentStirlingSecond_one`,
  `sum_alternating_momentStirlingSecond_range_pred`,
  `sum_alternating_zpow_momentStirlingSecond_range`, `sum_neg_one_pow_mul_momentStirlingSecond`,
  `sum_alternating_momentStirlingSecond_zero`,
  `sum_Icc_alternating_ringChoose_mul_momentStirlingSecond`,
  `sum_Icc_alternating_ringChoose_mul_momentStirlingSecond_zero`,
  `momentStirlingSecond_add_natCast`, `momentStirlingSecond_mul_natCast_of_le`,
  `momentStirlingSecond_mul_natCast_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset
open Polynomial

private lemma sum_Icc_eq_sum_range_aux {M : Type*} [AddCommMonoid M] (f : ℕ → M) {j l : ℕ}
    (hjl : j ≤ l) :
    ∑ r ∈ Finset.Icc j l, f r = ∑ m ∈ Finset.range (l - j + 1), f (j + m) := by
  refine Finset.sum_nbij' (fun r ↦ r - j) (fun m ↦ j + m) ?_ ?_ ?_ ?_ fun r hr ↦ ?_
  · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega)
  · intro m hm; have := Finset.mem_range.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r hr; have := (Finset.mem_Icc.mp hr).1; omega
  · intro m _; omega
  · rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hr).1]

/-! ### Summations over the second parameter -/

private lemma smeval_descPochhammer_int_eq_eval {R : Type*} [CommRing R] (x : R) (r : ℕ) :
    (descPochhammer ℤ r).smeval x = (descPochhammer R r).eval x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      smeval_sub, smeval_X, smeval_natCast]; simp

private lemma add_pow_eq_sum_of_factorial_mul_eq_eval {R : Type*} [CommRing R] (i : ℕ) (x k : R)
    (c : ℕ → R) (hc : ∀ r, (r.factorial : R) * c r = (descPochhammer R r).eval x) :
    (x + k) ^ i = ∑ r ∈ Finset.range (i + 1), c r * momentStirlingSecond i r k := by
  symm
  calc
    ∑ r ∈ Finset.range (i + 1), c r * momentStirlingSecond i r k
        = ∑ r ∈ Finset.range (i + 1), c r * ∑ s ∈ Finset.range (i + 1),
            (i.choose s : R) * k ^ (i - s) * momentStirlingSecond s r 0 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [momentStirlingSecond_eq_sum_pow_mul_zero_param]
    _ = ∑ s ∈ Finset.range (i + 1), (i.choose s : R) * k ^ (i - s) *
          ∑ r ∈ Finset.range (i + 1), (Nat.stirlingSecond s r : R) * ((r.factorial : R) * c r) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [momentStirlingSecond_zero_param]; ring
    _ = ∑ s ∈ Finset.range (i + 1), (i.choose s : R) * k ^ (i - s) * x ^ s := by
      refine Finset.sum_congr rfl fun s hs ↦ congrArg (((i.choose s : R) * k ^ (i - s)) * ·) ?_
      simp_rw [hc]
      have hsub :
          ∑ r ∈ Finset.range (i + 1), (Nat.stirlingSecond s r : R) * (descPochhammer R r).eval x =
            ∑ r ∈ Finset.range (s + 1),
              (Nat.stirlingSecond s r : R) * (descPochhammer R r).eval x := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hs; omega))
          fun r _ hrs ↦ ?_
        have hlt : s < r := by simp only [Finset.mem_range, not_lt] at hrs; omega
        simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
      rw [hsub]
      simpa [Polynomial.eval_finsetSum] using
        (congrArg (Polynomial.eval x) (X_pow_eq_sum_stirlingSecond_descPochhammer R s)).symm
    _ = (x + k) ^ i := by rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Generalized binomial power expansion $(x + k)^i = \sum_{r=0}^{i} \binom{x}{r}\, b_{i, r, k}$
for any $x, k \in R$ in a commutative binomial ring $R$. -/
theorem add_pow_eq_sum_ringChoose_mul_momentStirlingSecond {R : Type*} [CommRing R]
    [BinomialRing R] (i : ℕ) (x k : R) :
    (x + k) ^ i = ∑ r ∈ Finset.range (i + 1), Ring.choose x r * momentStirlingSecond i r k := by
  refine add_pow_eq_sum_of_factorial_mul_eq_eval i x k (fun r ↦ Ring.choose x r) fun r ↦ ?_
  rw [← smeval_descPochhammer_int_eq_eval, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul]

/-- Real-argument binomial power expansion $(x + k)^i = \sum_{r=0}^{i} \binom{x}{r}\, b_{i, r, k}$
for all $i \in \mathbb{N}$ and $x, k \in \mathbb{R}$. -/
theorem Real.add_pow_eq_sum_choose_mul_momentStirlingSecond (i : ℕ) (x k : ℝ) :
    (x + k) ^ i = ∑ r ∈ Finset.range (i + 1), Ring.choose x r * momentStirlingSecond i r k :=
  add_pow_eq_sum_ringChoose_mul_momentStirlingSecond i x k

section SecondParameterCommRing

variable {R : Type*} [CommRing R]

/-- Shifted power expansion $(n + k)^i = \sum_{r=0}^{i} \binom{n}{r}\, b_{i, r, k}$ for any
$i, n \in \mathbb{N}$ and $k \in R$ in a commutative ring $R$. -/
theorem add_pow_eq_sum_choose_mul_momentStirlingSecond (i n : ℕ) (k : R) :
    ((n : R) + k) ^ i =
      ∑ r ∈ Finset.range (i + 1), (n.choose r : R) * momentStirlingSecond i r k :=
  add_pow_eq_sum_of_factorial_mul_eq_eval i (n : R) k (fun r ↦ (n.choose r : R)) fun r ↦ by
    rw [← smeval_descPochhammer_int_eq_eval, descPochhammer_smeval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- Shifted integer-offset expansion
$(n + k)^i = \sum_{r=0}^{i} \binom{n + l}{r}\, b_{i, r, k - l}$ for all $i, n \in \mathbb{N}$,
$l \in \mathbb{Z}$, and $k \in R$ in any commutative ring $R$. -/
theorem add_pow_eq_sum_int_ringChoose_mul_momentStirlingSecond_sub (i n : ℕ) (l : ℤ) (k : R) :
    ((n : R) + k) ^ i = ∑ r ∈ Finset.range (i + 1),
      ((Ring.choose ((n : ℤ) + l) r : ℤ) : R) * momentStirlingSecond i r (k - (l : R)) := by
  have hc : ∀ r, (r.factorial : R) * ((Ring.choose ((n : ℤ) + l) r : ℤ) : R) =
      (descPochhammer R r).eval ((n : R) + (l : R)) := fun r ↦ by
    have hz := Ring.descPochhammer_eq_factorial_smul_choose ((n : ℤ) + l) r
    rw [nsmul_eq_mul, smeval_descPochhammer_int_eq_eval] at hz
    have hmap := congrArg (Int.castRingHom R) hz.symm
    rw [map_mul, map_natCast, eq_intCast] at hmap
    exact hmap.trans (by simp)
  rw [show (n : R) + k = ((n : R) + (l : R)) + (k - (l : R)) by ring]
  exact add_pow_eq_sum_of_factorial_mul_eq_eval i ((n : R) + (l : R)) (k - (l : R)) _ hc

/-- Scaled-integer expansion
$(l n + k)^i = \sum_{r=0}^{i} \binom{n}{r}\, b_{i, r, (l - 1) n + k}$ for $i, n, l \in \mathbb{N}$
and $k \in R$ in any commutative ring $R$. -/
theorem mul_add_pow_eq_sum_choose_mul_momentStirlingSecond (i n l : ℕ) (k : R) :
    ((l : R) * (n : R) + k) ^ i = ∑ r ∈ Finset.range (i + 1),
      (n.choose r : R) * momentStirlingSecond i r (((l : R) - 1) * (n : R) + k) := by
  rw [show (l : R) * (n : R) + k = (n : R) + (((l : R) - 1) * (n : R) + k) by ring,
    add_pow_eq_sum_choose_mul_momentStirlingSecond]

/-- Alternating partial-row sum
$\sum_{r=0}^{j} (-1)^{j - r}\, b_{i, r, k} = b_{i, j + 1, k - 1} + (-1)^j (k - 1)^i$ over any
commutative ring $R$. -/
theorem sum_alternating_momentStirlingSecond (i j : ℕ) (k : R) :
    ∑ r ∈ Finset.range (j + 1), (-1 : R) ^ (j - r) * momentStirlingSecond i r k =
      momentStirlingSecond i (j + 1) (k - 1) + (-1 : R) ^ j * (k - 1) ^ i := by
  induction j with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero, pow_zero, one_mul, momentStirlingSecond_zero_right,
      momentStirlingSecond_one_right]; ring
  | succ j ih =>
    rw [Finset.sum_range_succ _ (j + 1), Nat.sub_self, pow_zero, one_mul]
    have hneg : ∑ r ∈ Finset.range (j + 1), (-1 : R) ^ (j + 1 - r) * momentStirlingSecond i r k =
        -(∑ r ∈ Finset.range (j + 1), (-1 : R) ^ (j - r) * momentStirlingSecond i r k) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hlt := Finset.mem_range.mp hr
      rw [(by omega : j + 1 - r = (j - r) + 1), pow_succ]; ring
    have hstep := momentStirlingSecond_add_one i (j + 1) (k - 1)
    rw [sub_add_cancel] at hstep; rw [hneg, ih, hstep, pow_succ (-1 : R) j]; ring

/-- Alternating partial-row sum at $k = 1$: for $i \ge 1$ and all $j \in \mathbb{N}$,
$\sum_{r=0}^{j} (-1)^{j - r}\, b_{i, r, 1} = b_{i, j + 1, 0}$. -/
theorem sum_alternating_momentStirlingSecond_one {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    ∑ r ∈ Finset.range (j + 1), (-1 : R) ^ (j - r) * momentStirlingSecond i r 1 =
      momentStirlingSecond i (j + 1) 0 := by
  have h := sum_alternating_momentStirlingSecond i j (1 : R)
  rwa [sub_self, zero_pow (by omega : i ≠ 0), mul_zero, add_zero] at h

/-- Truncated alternating row sum for $i \ge 1$:
$\sum_{r=0}^{i - 1} (-1)^{i - 1 - r}\, b_{i, r, k} = i! + (-1)^{i - 1} (k - 1)^i$ over any
commutative ring $R$. -/
theorem sum_alternating_momentStirlingSecond_range_pred {i : ℕ} (hi : 1 ≤ i) (k : R) :
    ∑ r ∈ Finset.range i, (-1 : R) ^ (i - 1 - r) * momentStirlingSecond i r k =
      (i.factorial : R) + (-1 : R) ^ (i - 1) * (k - 1) ^ i := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h := sum_alternating_momentStirlingSecond (i' + 1) i' k
  rw [momentStirlingSecond_self] at h; simpa using h

/-- Full alternating row sum $\sum_{r=0}^{i} (-1)^r\, b_{i, r, k} = (k - 1)^i$ over any
commutative ring $R$. -/
theorem sum_neg_one_pow_mul_momentStirlingSecond (i : ℕ) (k : R) :
    ∑ r ∈ Finset.range (i + 1), (-1 : R) ^ r * momentStirlingSecond i r k = (k - 1) ^ i := by
  have h := congrArg ((-1 : R) ^ i * ·) (sum_alternating_momentStirlingSecond i i k)
  rw [momentStirlingSecond_eq_zero_of_lt i.lt_succ_self, zero_add, Finset.mul_sum, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h
  refine Eq.trans ?_ h; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← mul_assoc, ← pow_add, (by omega : i + (i - r) = 2 * (i - r) + r), pow_add, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- Alternating row sum at $k = 0$: $\sum_{r=0}^{i} (-1)^{i - r}\, b_{i, r, 0} = 1$ over any
commutative ring $R$. -/
theorem sum_alternating_momentStirlingSecond_zero (i : ℕ) :
    ∑ r ∈ Finset.range (i + 1), (-1 : R) ^ (i - r) * momentStirlingSecond i r 0 = 1 := by
  have h := sum_alternating_momentStirlingSecond i i (0 : R)
  rwa [momentStirlingSecond_eq_zero_of_lt i.lt_succ_self, zero_add, zero_sub, ← mul_pow,
    neg_one_mul, neg_neg, one_pow] at h

private def intRingChooseZeroSum (i j : ℕ) (k : ℤ) : ℤ :=
  ∑ r ∈ Finset.Icc j i,
    (-1 : ℤ) ^ (i - r) * Ring.choose ((r : ℤ) + k - 1) (r - j) * momentStirlingSecond i r (0 : ℤ)

private lemma intRingChooseZeroSum_add_one (i j : ℕ) (k : ℤ) :
    intRingChooseZeroSum i j (k + 1) =
      intRingChooseZeroSum i j k + intRingChooseZeroSum i (j + 1) k := by
  dsimp only [intRingChooseZeroSum]
  have hsplit : ∀ r ∈ Finset.Icc j i, (-1 : ℤ) ^ (i - r) *
      Ring.choose ((r : ℤ) + (k + 1) - 1) (r - j) * momentStirlingSecond i r (0 : ℤ) =
        (-1 : ℤ) ^ (i - r) * Ring.choose ((r : ℤ) + k - 1) (r - j) *
          momentStirlingSecond i r (0 : ℤ) + if j + 1 ≤ r then (-1 : ℤ) ^ (i - r) *
            Ring.choose ((r : ℤ) + k - 1) (r - (j + 1)) * momentStirlingSecond i r (0 : ℤ)
          else 0 := fun r hr ↦ by
    have hjr : j ≤ r := (Finset.mem_Icc.mp hr).1
    split_ifs with hj1r
    · rw [(by omega : r - j = (r - (j + 1)) + 1),
        show (r : ℤ) + (k + 1) - 1 = ((r : ℤ) + k - 1) + 1 by ring, Ring.choose_succ_succ]; ring
    · obtain rfl : r = j := by omega
      simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
    show (Finset.Icc j i).filter (fun r ↦ j + 1 ≤ r) = Finset.Icc (j + 1) i by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]

private lemma intRingChooseZeroSum_neg_natCast (i j : ℕ) :
    intRingChooseZeroSum i j (-(j : ℤ)) = momentStirlingSecond i j (-(j : ℤ)) := by
  dsimp only [intRingChooseZeroSum]
  have hrhs := momentStirlingSecond_sub_natCast i j (0 : ℤ)
  rw [zero_sub, neg_zero] at hrhs; rw [hrhs]
  rcases lt_or_ge i j with hlt | hji
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, momentStirlingSecond_eq_zero_of_lt hlt,
      mul_zero]
  · have hterm : ∀ r ∈ Finset.Icc j i, (-1 : ℤ) ^ (i - r) *
        Ring.choose ((r : ℤ) + -(j : ℤ) - 1) (r - j) * momentStirlingSecond i r (0 : ℤ) =
          if r = j then (-1 : ℤ) ^ (i + j) * momentStirlingSecond i j (0 : ℤ) else 0 :=
      fun r hr ↦ by
        rcases Finset.mem_Icc.mp hr with ⟨hjr, _⟩
        rcases eq_or_ne r j with rfl | hne
        · simp only [↓reduceIte, Nat.sub_self, Ring.choose_zero_right, mul_one]
          rw [show i + r = 2 * r + (i - r) by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
        · simp only [hne, ↓reduceIte]
          rw [show (r : ℤ) + -(j : ℤ) - 1 = ((r - j - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast,
            Nat.choose_eq_zero_of_lt (by omega : r - j - 1 < r - j), Nat.cast_zero, mul_zero,
            zero_mul]
    rw [Finset.sum_congr rfl hterm]; simp [Finset.sum_ite_eq', Finset.mem_Icc, hji]

private lemma intRingChooseZeroSum_eq (i j : ℕ) (k : ℤ) :
    intRingChooseZeroSum i j k = momentStirlingSecond i j k := by
  suffices ∀ d j : ℕ, i + 1 - j ≤ d → ∀ x : ℤ,
      intRingChooseZeroSum i j x = momentStirlingSecond i j x from this (i + 1 - j) j le_rfl k
  intro d; induction d with
  | zero =>
    intro j hd x; have hlt : i < j := by omega
    simp [intRingChooseZeroSum, Finset.Icc_eq_empty_of_lt hlt,
      momentStirlingSecond_eq_zero_of_lt hlt]
  | succ d ih =>
    intro j hd x; rcases lt_or_ge i j with hlt | hji
    · simp [intRingChooseZeroSum, Finset.Icc_eq_empty_of_lt hlt,
        momentStirlingSecond_eq_zero_of_lt hlt]
    · have hstep (y : ℤ) : intRingChooseZeroSum i j (y + 1) - momentStirlingSecond i j (y + 1) =
          intRingChooseZeroSum i j y - momentStirlingSecond i j y := by
        rw [intRingChooseZeroSum_add_one, momentStirlingSecond_add_one,
          ih (j + 1) (by omega) y]; ring
      have hup (n : ℕ) : intRingChooseZeroSum i j (-(j : ℤ) + n) -
          momentStirlingSecond i j (-(j : ℤ) + n) = 0 := by
        induction n with
        | zero => simp [intRingChooseZeroSum_neg_natCast]
        | succ n ihn => rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hstep]; exact ihn
      have hdn (n : ℕ) : intRingChooseZeroSum i j (-(j : ℤ) - n) -
          momentStirlingSecond i j (-(j : ℤ) - n) = 0 := by
        induction n with
        | zero => simp [intRingChooseZeroSum_neg_natCast]
        | succ n ihn =>
          have hs := hstep (-(j : ℤ) - ((n + 1 : ℕ) : ℤ))
          rw [show -(j : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) - (n : ℤ) by push_cast; ring] at hs
          linarith
      rcases le_or_gt (-(j : ℤ)) x with hle | hgt
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
        linarith [hup n, congrArg (fun z ↦ intRingChooseZeroSum i j z -
          momentStirlingSecond i j z) (by omega : x = -(j : ℤ) + n)]
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(j : ℤ) - x)
        linarith [hdn n, congrArg (fun z ↦ intRingChooseZeroSum i j z -
          momentStirlingSecond i j z) (by omega : x = -(j : ℤ) - n)]

private lemma sum_Icc_int_ringChoose_involution {i j l : ℕ} (hjl : j ≤ l) (hli : l ≤ i) (k : ℤ) :
    ∑ r ∈ Finset.Icc j l, (-1 : ℤ) ^ (i - r) * Ring.choose ((r : ℤ) + k - 1) (r - j) *
        ((-1 : ℤ) ^ (i - l) * Ring.choose ((l : ℤ) + k - 1) (l - r)) =
      if l = j then 1 else 0 := by
  have hprod : ∀ r ∈ Finset.Icc j l,
      (-1 : ℤ) ^ (i - r) * Ring.choose ((r : ℤ) + k - 1) (r - j) *
          ((-1 : ℤ) ^ (i - l) * Ring.choose ((l : ℤ) + k - 1) (l - r)) =
        Ring.choose ((l : ℤ) + k - 1) (l - j) *
          ((1 : ℤ) ^ (r - j) * (-1 : ℤ) ^ (l - j - (r - j)) * ((l - j).choose (r - j) : ℤ)) :=
    fun r hr ↦ by
      rcases Finset.mem_Icc.mp hr with ⟨hjr, hrl⟩
      have hsmul := Ring.choose_smul_choose ((l : ℤ) + k - 1) (by omega : l - r ≤ l - j)
      have hchoose : (l - j).choose (l - r) = (l - j).choose (r - j) := by
        rw [← Nat.choose_symm (by omega : l - r ≤ l - j), (by omega : l - j - (l - r) = r - j)]
      rw [(by omega : (l : ℤ) + k - 1 - ((l - r : ℕ) : ℤ) = (r : ℤ) + k - 1),
        (by omega : l - j - (l - r) = r - j), hchoose, nsmul_eq_mul] at hsmul
      have hpow : (-1 : ℤ) ^ (i - r) * (-1 : ℤ) ^ (i - l) = (-1 : ℤ) ^ (l - j - (r - j)) := by
        rw [← pow_add, (by omega : (i - r) + (i - l) = 2 * (i - l) + (l - j - (r - j))),
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [show (-1 : ℤ) ^ (i - r) * Ring.choose ((r : ℤ) + k - 1) (r - j) *
          ((-1 : ℤ) ^ (i - l) * Ring.choose ((l : ℤ) + k - 1) (l - r)) =
        ((-1 : ℤ) ^ (i - r) * (-1 : ℤ) ^ (i - l)) *
          (Ring.choose ((l : ℤ) + k - 1) (l - r) * Ring.choose ((r : ℤ) + k - 1) (r - j)) by ring,
        hpow, ← hsmul, one_pow]; ring
  rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, sum_Icc_eq_sum_range_aux _ hjl]
  simp only [Nat.add_sub_cancel_left]
  rw [← add_pow (1 : ℤ) (-1 : ℤ) (l - j)]
  rcases eq_or_ne l j with rfl | hne
  · simp
  · simp [hne, zero_pow (by omega : l - j ≠ 0)]

private lemma sum_Icc_int_ringChoose_mul_momentStirlingSecond (i j : ℕ) (k : ℤ) :
    ∑ r ∈ Finset.Icc j i,
        (-1 : ℤ) ^ (i - r) * Ring.choose ((r : ℤ) + k - 1) (r - j) * momentStirlingSecond i r k =
      momentStirlingSecond i j 0 := by
  rcases lt_or_ge i j with hlt | hji
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, momentStirlingSecond_eq_zero_of_lt hlt]
  · have hexp : ∀ r ∈ Finset.Icc j i,
        (-1 : ℤ) ^ (i - r) * Ring.choose ((r : ℤ) + k - 1) (r - j) * momentStirlingSecond i r k =
          ∑ l ∈ Finset.Icc j i, momentStirlingSecond i l (0 : ℤ) *
            (if r ≤ l then (-1 : ℤ) ^ (i - r) * Ring.choose ((r : ℤ) + k - 1) (r - j) *
              ((-1 : ℤ) ^ (i - l) * Ring.choose ((l : ℤ) + k - 1) (l - r)) else 0) := fun r hr ↦ by
      rcases Finset.mem_Icc.mp hr with ⟨hjr, hri⟩
      rw [← intRingChooseZeroSum_eq i r k, intRingChooseZeroSum, Finset.mul_sum,
        show Finset.Icc r i = (Finset.Icc j i).filter (fun l ↦ r ≤ l) by
          ext l; simp only [Finset.mem_Icc, Finset.mem_filter]; omega,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hinner : ∀ l ∈ Finset.Icc j i,
        (∑ r ∈ Finset.Icc j i, momentStirlingSecond i l (0 : ℤ) *
          (if r ≤ l then (-1 : ℤ) ^ (i - r) * Ring.choose ((r : ℤ) + k - 1) (r - j) *
            ((-1 : ℤ) ^ (i - l) * Ring.choose ((l : ℤ) + k - 1) (l - r)) else 0)) =
          momentStirlingSecond i l (0 : ℤ) * (if l = j then 1 else 0) := fun l hl ↦ by
      rcases Finset.mem_Icc.mp hl with ⟨hjl, hli⟩
      rw [← Finset.mul_sum]; refine congrArg (momentStirlingSecond i l (0 : ℤ) * ·) ?_
      rw [← Finset.sum_filter, show (Finset.Icc j i).filter (fun r ↦ r ≤ l) = Finset.Icc j l by
        ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
        sum_Icc_int_ringChoose_involution hjl hli k]
    rw [Finset.sum_congr rfl hinner]; simp [Finset.sum_ite_eq', Finset.mem_Icc, hji]

/-- Binomial-inversion identity
$\sum_{r=j}^{i} (-1)^{i - r} \binom{r + k - 1}{r - j}\, b_{i, r, k} = b_{i, j, 0}$ for all
$i, j \in \mathbb{N}$ and $k \in \mathbb{Z}$ over any commutative ring $R$. -/
theorem sum_Icc_alternating_ringChoose_mul_momentStirlingSecond (i j : ℕ) (k : ℤ) :
    ∑ r ∈ Finset.Icc j i, (-1 : R) ^ (i - r) * ((Ring.choose ((r : ℤ) + k - 1) (r - j) : ℤ) : R) *
        momentStirlingSecond i r (k : R) = momentStirlingSecond i j 0 := by
  have hmap := congrArg (Int.castRingHom R) (sum_Icc_int_ringChoose_mul_momentStirlingSecond i j k)
  have hrhs := RingHom.map_momentStirlingSecond (Int.castRingHom R) i j (0 : ℤ)
  rw [map_zero] at hrhs; rw [← hrhs, ← hmap, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmr := RingHom.map_momentStirlingSecond (Int.castRingHom R) i r k
  simp only [map_mul, map_pow, map_neg, map_one, hmr, eq_intCast]

/-- Dual binomial-inversion identity
$\sum_{r=j}^{i} (-1)^{i - r} \binom{r + k - 1}{r - j}\, b_{i, r, 0} = b_{i, j, k}$ for all
$i, j \in \mathbb{N}$ and $k \in \mathbb{Z}$ over any commutative ring $R$. -/
theorem sum_Icc_alternating_ringChoose_mul_momentStirlingSecond_zero (i j : ℕ) (k : ℤ) :
    ∑ r ∈ Finset.Icc j i, (-1 : R) ^ (i - r) * ((Ring.choose ((r : ℤ) + k - 1) (r - j) : ℤ) : R) *
        momentStirlingSecond i r 0 = momentStirlingSecond i j (k : R) := by
  have hmap := congrArg (Int.castRingHom R) (intRingChooseZeroSum_eq i j k)
  dsimp only [intRingChooseZeroSum] at hmap
  have hrhs := RingHom.map_momentStirlingSecond (Int.castRingHom R) i j k
  rw [← eq_intCast (Int.castRingHom R) k, ← hrhs, ← hmap, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmr := RingHom.map_momentStirlingSecond (Int.castRingHom R) i r (0 : ℤ)
  rw [map_zero] at hmr; simp only [map_mul, map_pow, map_neg, map_one, hmr, eq_intCast]

/-- Parameter shift $b_{i, j, k_1 + k_2} = \sum_{r=0}^{k_2} \binom{k_2}{r}\, b_{i, j + r, k_1}$
for $k_2 \in \mathbb{N}$ and $k_1 \in R$ in any commutative ring $R$. -/
theorem momentStirlingSecond_add_natCast (i j : ℕ) (k₁ : R) (k₂ : ℕ) :
    momentStirlingSecond i j (k₁ + (k₂ : R)) =
      ∑ r ∈ Finset.range (k₂ + 1), (k₂.choose r : R) * momentStirlingSecond i (j + r) k₁ := by
  induction k₂ generalizing j with
  | zero => simp
  | succ k₂ ih =>
    rw [show k₁ + ((k₂ + 1 : ℕ) : R) = (k₁ + (k₂ : R)) + 1 by push_cast; ring,
      momentStirlingSecond_add_one, ih j, ih (j + 1)]
    have h1 : ∑ r ∈ Finset.range (k₂ + 1), (k₂.choose r : R) * momentStirlingSecond i (j + r) k₁ =
        ∑ r ∈ Finset.range k₂,
          (k₂.choose (r + 1) : R) * momentStirlingSecond i (j + (r + 1)) k₁ +
            momentStirlingSecond i j k₁ := by
      rw [Finset.sum_range_succ' _ k₂, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
    have h2 : ∑ r ∈ Finset.range (k₂ + 1),
        (k₂.choose r : R) * momentStirlingSecond i (j + 1 + r) k₁ =
          (∑ r ∈ Finset.range k₂, (k₂.choose r : R) * momentStirlingSecond i (j + (r + 1)) k₁) +
            momentStirlingSecond i (j + (k₂ + 1)) k₁ := by
      rw [Finset.sum_range_succ _ k₂, Nat.choose_self, Nat.cast_one, one_mul,
        show j + 1 + k₂ = j + (k₂ + 1) by omega]
      exact congrArg (· + _) (Finset.sum_congr rfl fun r _ ↦ by
        rw [show j + 1 + r = j + (r + 1) by omega])
    have h3 : ∑ r ∈ Finset.range (k₂ + 2),
        (((k₂ + 1).choose r : ℕ) : R) * momentStirlingSecond i (j + r) k₁ =
          (∑ r ∈ Finset.range k₂, ((k₂.choose r : R) + (k₂.choose (r + 1) : R)) *
            momentStirlingSecond i (j + (r + 1)) k₁ + momentStirlingSecond i j k₁) +
            momentStirlingSecond i (j + (k₂ + 1)) k₁ := by
      rw [Finset.sum_range_succ _ (k₂ + 1), Nat.choose_self, Nat.cast_one, one_mul,
        Finset.sum_range_succ' _ k₂, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
      congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
    rw [h1, h2, h3]; simp_rw [add_mul, Finset.sum_add_distrib]; abel

/-- Unrestricted-index integer-multiple reduction for all $i, j, k \in \mathbb{N}$ and $l \ge 1$:
$b_{i, j, l k} = \sum_{r=0}^{(l - 1) k} \binom{(l - 1) k}{r}\, b_{i, j + r, k}$. -/
theorem momentStirlingSecond_mul_natCast_eq_sum (i j k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    momentStirlingSecond i j ((l * k : ℕ) : R) = ∑ r ∈ Finset.range ((l - 1) * k + 1),
      (((l - 1) * k).choose r : R) * momentStirlingSecond i (j + r) (k : R) := by
  have hmul : (l * k : ℕ) = k + (l - 1) * k := by
    calc l * k = (1 + (l - 1)) * k := by rw [Nat.add_sub_of_le hl]
      _ = k + (l - 1) * k := by ring
  rw [hmul, Nat.cast_add, momentStirlingSecond_add_natCast]

/-- Integer-multiple third-parameter reduction for $j \le i$ and $l > 1$:
$b_{i, j, l k} = \sum_{r=0}^{\min(i - j, (l - 1) k)} \binom{(l - 1) k}{r}\, b_{i, j + r, k}$. -/
theorem momentStirlingSecond_mul_natCast_of_le {i j : ℕ} (hji : j ≤ i) (k : ℕ) {l : ℕ}
    (hl : 1 < l) : momentStirlingSecond i j ((l * k : ℕ) : R) =
      ∑ r ∈ Finset.range (min (i - j) ((l - 1) * k) + 1),
        (((l - 1) * k).choose r : R) * momentStirlingSecond i (j + r) (k : R) := by
  rw [momentStirlingSecond_mul_natCast_eq_sum i j k hl.le]; symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr1 hr2 ↦ ?_
  have hr_le : r ≤ (l - 1) * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
  have hr_gt : i - j < r := by simp only [Finset.mem_range, not_lt] at hr2; omega
  have hij : i < j + r := by
    have h := Nat.add_lt_add_left hr_gt j; rwa [Nat.add_sub_of_le hji] at h
  rw [momentStirlingSecond_eq_zero_of_lt hij, mul_zero]

end SecondParameterCommRing

/-- Integer-exponent (`zpow`) form of the truncated alternating row sum over any field $F$, valid
for all $i \in \mathbb{N}$ including $i = 0$:
$\sum_{r=0}^{i - 1} (-1)^{i - 1 - r}\, b_{i, r, k} = i! + (-1)^{i - 1} (k - 1)^i$. -/
theorem sum_alternating_zpow_momentStirlingSecond_range {F : Type*} [Field F] (i : ℕ) (k : F) :
    ∑ r ∈ Finset.range i, (-1 : F) ^ ((i : ℤ) - 1 - (r : ℤ)) * momentStirlingSecond i r k =
      (i.factorial : F) + (-1 : F) ^ ((i : ℤ) - 1) * (k - 1) ^ i := by
  cases i with
  | zero => norm_num
  | succ i =>
    have h := sum_alternating_momentStirlingSecond (i + 1) i k
    rw [momentStirlingSecond_self] at h
    rw [(by omega : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ)), zpow_natCast, ← h]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [(by omega : (i : ℤ) - (r : ℤ) = ((i - r : ℕ) : ℤ)), zpow_natCast]

end Papers.arxiv_2206_08837
