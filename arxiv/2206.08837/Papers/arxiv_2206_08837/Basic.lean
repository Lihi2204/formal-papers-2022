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

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Moment Generating Stirling Numbers: Definitions, Recurrences, and First-Parameter Sums

First part of Section 2.1 (*Definitions and Basic Concepts*, lines 65--200) of Ludwig Frank,
*Moment Generating Stirling Numbers and Applications* (`arXiv:2206.08837`): moment generating
Stirling numbers of the second kind $b_{i, j, k}$, boundary values, ordinary Stirling
specialization, triangular recurrences, real nonnegativity, diagonal/symmetry corollaries,
Hsu--Shiue and degenerate weighted Stirling scaling, and first-parameter summations / convolutions.

## Main declarations

- `momentStirlingSecond`, `momentStirlingSecond_def`, `RingHom.map_momentStirlingSecond`,
  `momentStirlingSecond_eq_sum_reflect`.
- `momentStirlingSecond_zero_left_of_pos`, `momentStirlingSecond_zero_succ`,
  `momentStirlingSecond_zero_zero`, `momentStirlingSecond_zero_right`,
  `momentStirlingSecond_zero_param`, `momentStirlingSecond_zero_param_eq_card_surjective`,
  `momentStirlingSecond_one_right`.
- `momentStirlingSecond_add_one`, `momentStirlingSecond_succ_succ`,
  `momentStirlingSecond_succ_succ_eq_add_one`, `momentStirlingSecond_nonneg`,
  `momentStirlingSecond_eq_zero_of_lt`, `momentStirlingSecond_self`,
  `momentStirlingSecond_succ_self`, `succ_mul_momentStirlingSecond_one`,
  `momentStirlingSecond_one_left`, `momentStirlingSecond_sub_natCast`,
  `momentStirlingSecond_two_mul_neg_eq_zero_of_odd`.
- `hsuShiueStirling`, `degenerateWeightedStirling`, `factorial_mul_hsuShiueStirling_zero_one`,
  `hsuShiueStirling_zero_one_eq_div`, `degenerateWeightedStirling_zero_eq_div`.
- `momentStirlingSecond_succ_right_eq_sum`, `momentStirlingSecond_add_one_eq_sum`,
  `momentStirlingSecond_succ_succ_eq_sum_add`, `momentStirlingSecond_succ_succ_eq_sum_Icc`,
  `momentStirlingSecond_succ_succ_eq_sum_Icc_add_one`, `momentStirlingSecond_add_add`,
  `momentStirlingSecond_add_zero_param`, `momentStirlingSecond_zero_param_eq_sum_pow_mul_neg`,
  `momentStirlingSecond_add_param`, `momentStirlingSecond_eq_sum_pow_mul_zero_param`,
  `succ_mul_momentStirlingSecond_add_one`, `mul_momentStirlingSecond_sub_one_add_one`.

## Source correspondence

Source file: `main.tex`, Section 2.1 (lines 65--200):

- `\label{a1}`, lines 76--83: `momentStirlingSecond`, `momentStirlingSecond_def`,
  `RingHom.map_momentStirlingSecond`, `momentStirlingSecond_eq_sum_reflect`, `hsuShiueStirling`,
  `degenerateWeightedStirling`, `degenerateDescFactorial_eq_sum_hsuShiueStirling`,
  `factorial_mul_hsuShiueStirling_zero_one`, `hsuShiueStirling_zero_one_eq_div`,
  `factorial_mul_degenerateWeightedStirling_zero`, `degenerateWeightedStirling_zero_eq_div`.
- `\label{lemma1}` (`\label{a2}`--`\label{a6}`, line 98),
  line 119, `\label{a13}`--`\label{a16}`, `\label{n2}`:
  `momentStirlingSecond_zero_left_of_pos`, `momentStirlingSecond_zero_succ`,
  `momentStirlingSecond_zero_zero`, `momentStirlingSecond_zero_right`,
  `momentStirlingSecond_zero_param`, `momentStirlingSecond_zero_param_eq_card_surjective`,
  `momentStirlingSecond_one_right`, `momentStirlingSecond_add_one`,
  `momentStirlingSecond_succ_succ`, `momentStirlingSecond_succ_succ_eq_add_one`,
  `momentStirlingSecond_nonneg`, `momentStirlingSecond_one_zero_neg_one`,
  `momentStirlingSecond_eq_zero_of_lt`, `momentStirlingSecond_self`,
  `two_mul_momentStirlingSecond_succ_self`, `momentStirlingSecond_succ_self`,
  `succ_mul_momentStirlingSecond_one`, `momentStirlingSecond_one_left`,
  `momentStirlingSecond_sub_natCast`, `momentStirlingSecond_two_mul_neg_eq_zero_of_odd`.
- `\label{a10}`, `\label{a17}`--
  `\label{a21}`, `\label{a23}`:
  `momentStirlingSecond_succ_right_eq_sum`, `momentStirlingSecond_add_one_eq_sum`,
  `momentStirlingSecond_succ_succ_eq_sum_add`, `momentStirlingSecond_succ_succ_eq_sum_Icc`,
  `momentStirlingSecond_succ_succ_eq_sum_Icc_add_one`, `momentStirlingSecond_add_add`,
  `momentStirlingSecond_add_zero_param`, `momentStirlingSecond_zero_param_eq_sum_pow_mul_neg`,
  `momentStirlingSecond_eq_sum_pow_mul_zero_param`, `momentStirlingSecond_add_param`,
  `succ_mul_momentStirlingSecond_add_one`, `mul_momentStirlingSecond_sub_one_add_one`.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset
open Polynomial

/-! ### Definition and ring-homomorphism naturality -/

/-- For integers $i, j \ge 0$ and parameter $k$ in a commutative ring $R$, the moment generating
Stirling number of the second kind is
$b_{i, j, k} = \sum_{r=0}^{j} \binom{j}{r} (-1)^{j - r} (r + k)^i$. -/
def momentStirlingSecond {R : Type*} [CommRing R] (i j : ℕ) (k : R) : R :=
  ∑ r ∈ Finset.range (j + 1), (j.choose r : R) * (-1 : R) ^ (j - r) * ((r : R) + k) ^ i

/-- Explicit alternating-sum unfolding of `momentStirlingSecond`. -/
theorem momentStirlingSecond_def {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    momentStirlingSecond i j k =
      ∑ r ∈ Finset.range (j + 1), (j.choose r : R) * (-1 : R) ^ (j - r) * ((r : R) + k) ^ i := rfl

/-- Ring homomorphisms preserve moment generating Stirling numbers of the second kind. -/
theorem RingHom.map_momentStirlingSecond {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (i j : ℕ) (k : R) : f (momentStirlingSecond i j k) = momentStirlingSecond i j (f k) := by
  simp [momentStirlingSecond_def]

/-- Index-reflected sieve form $\sum_{r=0}^{j} \binom{j}{r} (-1)^r (k + j - r)^i = b_{i, j, k}$
over any commutative ring $R$. -/
theorem momentStirlingSecond_eq_sum_reflect {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    ∑ r ∈ Finset.range (j + 1), (j.choose r : R) * (-1 : R) ^ r * (k + (j : R) - (r : R)) ^ i =
      momentStirlingSecond i j k := by
  rw [momentStirlingSecond_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simp only [Nat.add_sub_cancel]; rw [Nat.choose_symm hrj, Nat.cast_sub hrj]; ring

/-! ### Elementary boundary values and ordinary Stirling specialization -/

section BoundaryValues

variable {R : Type*} [CommRing R]

/-- Vanishing $b_{0, j, k} = 0$ whenever $j > 0$. -/
theorem momentStirlingSecond_zero_left_of_pos {j : ℕ} (hj : 0 < j) (k : R) :
    momentStirlingSecond 0 j k = 0 := by
  rw [momentStirlingSecond_def]
  have hsum : ∑ r ∈ Finset.range (j + 1),
      (j.choose r : R) * (-1 : R) ^ (j - r) * ((r : R) + k) ^ 0 =
        ∑ r ∈ Finset.range (j + 1), (1 : R) ^ r * (-1 : R) ^ (j - r) * (j.choose r : R) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, ← add_pow (1 : R) (-1 : R) j]; simp [zero_pow hj.ne']

@[simp, grind =] theorem momentStirlingSecond_zero_succ (j : ℕ) (k : R) :
    momentStirlingSecond 0 (j + 1) k = 0 :=
  momentStirlingSecond_zero_left_of_pos (Nat.succ_pos j) k

/-- Base evaluation $b_{0, 0, k} = 1$. -/
@[grind =] theorem momentStirlingSecond_zero_zero (k : R) : momentStirlingSecond 0 0 k = 1 := by
  simp [momentStirlingSecond_def]

/-- Zeroth-column evaluation $b_{i, 0, k} = k^i$. -/
@[simp, grind =] theorem momentStirlingSecond_zero_right (i : ℕ) (k : R) :
    momentStirlingSecond i 0 k = k ^ i := by simp [momentStirlingSecond_def]

/-- At parameter $k = 0$, $b_{i, j, 0} = S(i, j)\, j!$ in any commutative ring $R$. -/
theorem momentStirlingSecond_zero_param (i j : ℕ) :
    momentStirlingSecond i j (0 : R) = (Nat.stirlingSecond i j : R) * (j.factorial : R) := by
  have hint : momentStirlingSecond i j (0 : ℤ) =
      (Nat.stirlingSecond i j : ℤ) * (j.factorial : ℤ) := by
    rw [momentStirlingSecond_def]
    have h := (Nat.factorial_mul_stirlingSecond_eq_alternating_sum i j).symm
    push_cast at h; exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (h.trans (mul_comm _ _))
  have hmap := RingHom.map_momentStirlingSecond (Int.castRingHom R) i j 0
  rw [map_zero] at hmap; rw [← hmap, hint]; simp

/-- For finite types $\alpha, \beta$ with $|\alpha| = i$ and $|\beta| = j$, $b_{i, j, 0}$ in
$\mathbb{Z}$ equals the number of surjective functions $\alpha \to \beta$. -/
theorem momentStirlingSecond_zero_param_eq_card_surjective {α β : Type*} [Fintype α] [Fintype β]
    [Fintype {f : α → β // Function.Surjective f}] {i j : ℕ} (hα : Fintype.card α = i)
    (hβ : Fintype.card β = j) :
    momentStirlingSecond i j (0 : ℤ) = (Fintype.card {f : α → β // Function.Surjective f} : ℤ) := by
  subst hα hβ; rw [momentStirlingSecond_zero_param, Fintype.card_surjective]; push_cast; ring

/-- First-column evaluation $b_{i, 1, k} = (k + 1)^i - k^i$. -/
theorem momentStirlingSecond_one_right (i : ℕ) (k : R) :
    momentStirlingSecond i 1 k = (k + 1) ^ i - k ^ i := by
  rw [momentStirlingSecond_def, Finset.sum_range_succ, Finset.sum_range_one]; simp; ring

end BoundaryValues

/-! ### Triangular recurrences, real nonnegativity, and diagonal/symmetry corollaries -/

section RecurrencesAndCorollaries

variable {R : Type*} [CommRing R]

/-- Parameter-shift recurrence $b_{i, j, k + 1} = b_{i, j, k} + b_{i, j + 1, k}$. -/
theorem momentStirlingSecond_add_one (i j : ℕ) (k : R) :
    momentStirlingSecond i j (k + 1) =
      momentStirlingSecond i j k + momentStirlingSecond i (j + 1) k := by
  rw [momentStirlingSecond_def i (j + 1) k, Finset.sum_range_succ' _ (j + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_zero, zero_add,
    Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add, add_mul]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ x ∈ Finset.range (j + 1),
      (j.choose x : R) * (-1 : R) ^ (j - x) * ((x : R) + 1 + k) ^ i =
        momentStirlingSecond i j (k + 1) := by
    rw [momentStirlingSecond_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ x ∈ Finset.range (j + 1),
      (j.choose (x + 1) : R) * (-1 : R) ^ (j - x) * ((x : R) + 1 + k) ^ i) +
        (-1 : R) ^ (j + 1) * k ^ i = -momentStirlingSecond i j k := by
    rw [Finset.sum_range_succ _ j, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
      add_zero, momentStirlingSecond_def, Finset.sum_range_succ' _ j]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_zero, zero_add,
      Nat.cast_add]
    have hneg : ∑ x ∈ Finset.range j,
        (j.choose (x + 1) : R) * (-1 : R) ^ (j - x) * ((x : R) + 1 + k) ^ i =
          -(∑ x ∈ Finset.range j,
            (j.choose (x + 1) : R) * (-1 : R) ^ (j - (x + 1)) * ((x : R) + 1 + k) ^ i) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hlt := Finset.mem_range.mp hx
      rw [(by omega : j - x = (j - (x + 1)) + 1), pow_succ]; ring
    rw [hneg, pow_succ]; ring
  change momentStirlingSecond i j (k + 1) = momentStirlingSecond i j k +
    ((∑ x ∈ Finset.range (j + 1), (j.choose x : R) * (-1 : R) ^ (j - x) * ((x : R) + 1 + k) ^ i +
      ∑ x ∈ Finset.range (j + 1),
        (j.choose (x + 1) : R) * (-1 : R) ^ (j - x) * ((x : R) + 1 + k) ^ i) +
      (-1 : R) ^ (j + 1) * k ^ i)
  rw [h1, add_assoc (momentStirlingSecond i j (k + 1)), h2]; ring

/-- Triangular recurrence
$b_{i + 1, j + 1, k} = (j + 1)\, b_{i, j, k} + (j + 1 + k)\, b_{i, j + 1, k}$. -/
theorem momentStirlingSecond_succ_succ (i j : ℕ) (k : R) :
    momentStirlingSecond (i + 1) (j + 1) k = (j + 1 : R) * momentStirlingSecond i j k +
      ((j : R) + 1 + k) * momentStirlingSecond i (j + 1) k := by
  have hsplit : ∀ r ∈ Finset.range (j + 2),
      (((j + 1).choose r : ℕ) : R) * (-1 : R) ^ (j + 1 - r) * ((r : R) + k) ^ (i + 1) =
        ((j : R) + 1 + k) *
          ((((j + 1).choose r : ℕ) : R) * (-1 : R) ^ (j + 1 - r) * ((r : R) + k) ^ i) -
        (((j + 1 - r) * (j + 1).choose r : ℕ) : R) * (-1 : R) ^ (j + 1 - r) *
          ((r : R) + k) ^ i := fun r hr ↦ by
    have hrle : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [pow_succ, Nat.cast_mul, Nat.cast_sub hrle, Nat.cast_add, Nat.cast_one]; ring
  rw [momentStirlingSecond_def (i + 1) (j + 1) k, Finset.sum_congr rfl hsplit,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← momentStirlingSecond_def i (j + 1) k]
  have hfirst : -(∑ r ∈ Finset.range (j + 2), (((j + 1 - r) * (j + 1).choose r : ℕ) : R) *
      (-1 : R) ^ (j + 1 - r) * ((r : R) + k) ^ i) = (j + 1 : R) * momentStirlingSecond i j k := by
    rw [Finset.sum_range_succ _ (j + 1), Nat.sub_self, zero_mul, Nat.cast_zero, zero_mul,
      zero_mul, add_zero, momentStirlingSecond_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have habs : (j + 1 - r) * (j + 1).choose r = (j + 1) * j.choose r := by
      have hcm := Nat.choose_mul (by omega : 1 ≤ j + 1 - r) (n := j + 1)
      simp only [Nat.choose_one_right, show j + 1 - 1 = j from rfl,
        show j + 1 - r - 1 = j - r by omega] at hcm
      rw [← Nat.choose_symm (by omega : r ≤ j + 1), mul_comm, hcm, Nat.choose_symm hrj]
    rw [habs, (by omega : j + 1 - r = (j - r) + 1), pow_succ]; push_cast; ring
  rw [sub_eq_add_neg, hfirst]; ring

/-- Shifted recurrence $b_{i + 1, j + 1, k} = (j + 1)\, b_{i, j, k + 1} + k\, b_{i, j + 1, k}$. -/
theorem momentStirlingSecond_succ_succ_eq_add_one (i j : ℕ) (k : R) :
    momentStirlingSecond (i + 1) (j + 1) k =
      (j + 1 : R) * momentStirlingSecond i j (k + 1) + k * momentStirlingSecond i (j + 1) k := by
  rw [momentStirlingSecond_succ_succ, momentStirlingSecond_add_one]; ring

private lemma momentStirlingSecond_add_param_aux (i j : ℕ) (k₁ k₂ : R) :
    momentStirlingSecond i j (k₁ + k₂) =
      ∑ r ∈ Finset.range (i + 1),
        (i.choose r : R) * k₁ ^ (i - r) * momentStirlingSecond r j k₂ := by
  rw [momentStirlingSecond_def]
  have hexp : ∀ s ∈ Finset.range (j + 1),
      (j.choose s : R) * (-1 : R) ^ (j - s) * ((s : R) + (k₁ + k₂)) ^ i =
        ∑ r ∈ Finset.range (i + 1), (i.choose r : R) * k₁ ^ (i - r) *
          ((j.choose s : R) * (-1 : R) ^ (j - s) * ((s : R) + k₂) ^ r) := fun s _ ↦ by
    rw [show (s : R) + (k₁ + k₂) = ((s : R) + k₂) + k₁ by ring, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, ← momentStirlingSecond_def]

/-- For real $k \ge 0$ and all $i, j \in \mathbb{N}$, $b_{i, j, k} \ge 0$. -/
theorem momentStirlingSecond_nonneg (i j : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ momentStirlingSecond i j k := by
  have h := momentStirlingSecond_add_param_aux i j k (0 : ℝ)
  rw [add_zero] at h; rw [h]
  exact Finset.sum_nonneg fun _ _ ↦ by rw [momentStirlingSecond_zero_param]; positivity

/-- Negative-parameter sign witness $b_{1, 0, -1} = -1$ over $\mathbb{R}$. -/
theorem momentStirlingSecond_one_zero_neg_one : momentStirlingSecond 1 0 (-1 : ℝ) = -1 := by simp

/-- Moment generating Stirling numbers of the second kind vanish above the diagonal ($i < j$). -/
theorem momentStirlingSecond_eq_zero_of_lt {i j : ℕ} (h : i < j) (k : R) :
    momentStirlingSecond i j k = 0 := by
  induction i generalizing j with
  | zero => exact momentStirlingSecond_zero_left_of_pos h k
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [momentStirlingSecond_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_of_succ_lt h)]; ring

/-- Main-diagonal evaluation $b_{i, i, k} = i!$. -/
@[simp, grind =] theorem momentStirlingSecond_self (i : ℕ) (k : R) :
    momentStirlingSecond i i k = (i.factorial : R) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [momentStirlingSecond_succ_succ, ih, momentStirlingSecond_eq_zero_of_lt i.lt_succ_self,
      Nat.factorial_succ]; push_cast; ring

/-- Cleared-denominator subdiagonal formula $2\, b_{i + 1, i, k} = (i + 1)!\, (i + 2k)$ over any
commutative ring $R$. -/
theorem two_mul_momentStirlingSecond_succ_self (i : ℕ) (k : R) :
    2 * momentStirlingSecond (i + 1) i k = ((i + 1).factorial : R) * ((i : R) + 2 * k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [momentStirlingSecond_succ_succ (i + 1) i k, mul_add,
      show 2 * ((i + 1 : R) * momentStirlingSecond (i + 1) i k) =
        (i + 1 : R) * (2 * momentStirlingSecond (i + 1) i k) by ring,
      ih, momentStirlingSecond_self, Nat.factorial_succ (i + 1)]; push_cast; ring

/-- Subdiagonal closed form $b_{i + 1, i, k} = (i + 1)!\, \frac{i + 2k}{2}$ over any field of
characteristic zero. -/
theorem momentStirlingSecond_succ_self {F : Type*} [Field F] [CharZero F] (i : ℕ) (k : F) :
    momentStirlingSecond (i + 1) i k = ((i + 1).factorial : F) * (((i : F) + 2 * k) / 2) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
  rw [two_mul_momentStirlingSecond_succ_self]; field_simp

/-- Evaluation $(j + 1)\, b_{i, j, 1} = b_{i + 1, j + 1, 0}$ relating parameters $1$ and $0$. -/
theorem succ_mul_momentStirlingSecond_one (i j : ℕ) :
    (j + 1 : R) * momentStirlingSecond i j 1 = momentStirlingSecond (i + 1) (j + 1) 0 := by
  simpa using (momentStirlingSecond_succ_succ_eq_add_one i j (0 : R)).symm

/-- First-row evaluation $b_{1, j, k}$: $1$ at $j = 1$, $k$ at $j = 0$, and $0$ for $j > 1$. -/
theorem momentStirlingSecond_one_left (j : ℕ) (k : R) :
    momentStirlingSecond 1 j k = if j = 1 then 1 else if j = 0 then k else 0 := by
  rcases j with _ | _ | j
  · simp
  · rw [momentStirlingSecond_one_right]; simp
  · simp [momentStirlingSecond_eq_zero_of_lt (by omega : 1 < j + 2)]

/-- Reflection identity $b_{i, j, k - j} = (-1)^{i + j}\, b_{i, j, -k}$ over any commutative
ring. -/
theorem momentStirlingSecond_sub_natCast (i j : ℕ) (k : R) :
    momentStirlingSecond i j (k - (j : R)) =
      (-1 : R) ^ (i + j) * momentStirlingSecond i j (-k) := by
  rw [← momentStirlingSecond_eq_sum_reflect i j (k - (j : R)), momentStirlingSecond_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hbase : k - (j : R) + (j : R) - (r : R) = (-1 : R) * ((r : R) + -k) := by ring
  have hpow : (-1 : R) ^ (i + j) * (-1 : R) ^ (j - r) = (-1 : R) ^ r * (-1 : R) ^ i := by
    rw [← pow_add, (by omega : i + j + (j - r) = 2 * (j - r) + (r + i)), pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul, pow_add]
  rw [hbase, mul_pow,
    show (j.choose r : R) * (-1 : R) ^ r * ((-1 : R) ^ i * ((r : R) + -k) ^ i) =
      (j.choose r : R) * ((-1 : R) ^ r * (-1 : R) ^ i) * ((r : R) + -k) ^ i by ring, ← hpow]; ring

/-- Odd-degree central vanishing $b_{i, 2k, -k} = 0$ for odd $i$ and $k \in \mathbb{N}$ over any
commutative ring $R$. -/
theorem momentStirlingSecond_two_mul_neg_eq_zero_of_odd {i : ℕ} (hi : Odd i) (k : ℕ) :
    momentStirlingSecond i (2 * k) (-(k : R)) = 0 := by
  have hint : momentStirlingSecond i (2 * k) (-(k : ℤ)) = 0 := by
    have h := momentStirlingSecond_sub_natCast i (2 * k) (k : ℤ)
    have hodd : Odd (i + 2 * k) := by obtain ⟨m, rfl⟩ := hi; exact ⟨m + k, by ring⟩
    rw [show (k : ℤ) - ((2 * k : ℕ) : ℤ) = -(k : ℤ) by push_cast; ring, Odd.neg_one_pow hodd] at h
    linarith
  have hmap := RingHom.map_momentStirlingSecond (Int.castRingHom R) i (2 * k) (-(k : ℤ))
  rw [map_neg, map_natCast] at hmap; rw [← hmap, hint, map_zero]

end RecurrencesAndCorollaries

/-! ### Hsu--Shiue generalized Stirling numbers and degenerate weighted Stirling numbers -/

section HsuShiueAndDegenerateWeighted

variable {R : Type*} [CommRing R]

/-- Hsu and Shiue's generalized Stirling number $S(n, j; \alpha, \beta, r)$ over a commutative
ring $R$, defined recursively by $S(0, 0) = 1$, $S(0, j + 1) = 0$,
$S(n + 1, 0) = (r - n\alpha)\, S(n, 0)$, and
$S(n + 1, j + 1) = S(n, j) + ((j + 1)\beta - n\alpha + r)\, S(n, j + 1)$. -/
def hsuShiueStirling : ℕ → ℕ → R → R → R → R
  | 0, 0, _, _, _ => 1
  | 0, _ + 1, _, _, _ => 0
  | n + 1, 0, a, b, r => (r - (n : R) * a) * hsuShiueStirling n 0 a b r
  | n + 1, j + 1, a, b, r =>
    hsuShiueStirling n j a b r +
      (((j + 1 : ℕ) : R) * b - (n : R) * a + r) * hsuShiueStirling n (j + 1) a b r

/-- Recursive unfolding of `hsuShiueStirling`. -/
theorem hsuShiueStirling_def (n j : ℕ) (a b r : R) : hsuShiueStirling n j a b r = match n, j with
    | 0, 0 => 1 | 0, _ + 1 => 0 | n + 1, 0 => (r - (n : R) * a) * hsuShiueStirling n 0 a b r
    | n + 1, j + 1 => hsuShiueStirling n j a b r +
        (((j + 1 : ℕ) : R) * b - (n : R) * a + r) * hsuShiueStirling n (j + 1) a b r := by
  cases n <;> cases j <;> rfl

@[simp, grind =] theorem hsuShiueStirling_zero_zero (a b r : R) :
    hsuShiueStirling 0 0 a b r = 1 := rfl
@[simp, grind =] theorem hsuShiueStirling_zero_succ (j : ℕ) (a b r : R) :
    hsuShiueStirling 0 (j + 1) a b r = 0 := rfl
@[simp, grind =] theorem hsuShiueStirling_succ_zero (n : ℕ) (a b r : R) :
    hsuShiueStirling (n + 1) 0 a b r = (r - (n : R) * a) * hsuShiueStirling n 0 a b r := rfl
@[simp, grind =] theorem hsuShiueStirling_succ_succ (n j : ℕ) (a b r : R) :
    hsuShiueStirling (n + 1) (j + 1) a b r = hsuShiueStirling n j a b r +
      (((j + 1 : ℕ) : R) * b - (n : R) * a + r) * hsuShiueStirling n (j + 1) a b r := rfl

private lemma hsuShiueStirling_eq_zero_of_lt {n j : ℕ} (h : n < j) (a b r : R) :
    hsuShiueStirling n j a b r = 0 := by
  induction n generalizing j with
  | zero => obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [hsuShiueStirling_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_of_succ_lt h)]; ring

/-- Hsu and Shiue's defining generalized factorial basis expansion
$(x \mid \alpha)_n = \sum_{j=0}^{n} S(n, j; \alpha, \beta, r)\, (x - r \mid \beta)_j$. -/
theorem degenerateDescFactorial_eq_sum_hsuShiueStirling (n : ℕ) (a b r x : R) :
    degenerateDescFactorial a x n = ∑ j ∈ Finset.range (n + 1),
      hsuShiueStirling n j a b r * degenerateDescFactorial b (x - r) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, ih, Finset.sum_mul]
    have hstep (j : ℕ) :
        hsuShiueStirling n j a b r * degenerateDescFactorial b (x - r) j * (x - (n : R) * a) =
          hsuShiueStirling n j a b r * degenerateDescFactorial b (x - r) (j + 1) +
            ((j : R) * b - (n : R) * a + r) * hsuShiueStirling n j a b r *
              degenerateDescFactorial b (x - r) j := by rw [degenerateDescFactorial_succ]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have htop : (((n + 1 : ℕ) : R) * b - (n : R) * a + r) * hsuShiueStirling n (n + 1) a b r *
        degenerateDescFactorial b (x - r) (n + 1) = 0 := by
      rw [hsuShiueStirling_eq_zero_of_lt n.lt_succ_self]; ring
    have hshift :
        ∑ j ∈ Finset.range (n + 1), ((j : R) * b - (n : R) * a + r) *
            hsuShiueStirling n j a b r * degenerateDescFactorial b (x - r) j =
          (r - (n : R) * a) * hsuShiueStirling n 0 a b r * degenerateDescFactorial b (x - r) 0 +
            ∑ j ∈ Finset.range (n + 1), (((j + 1 : ℕ) : R) * b - (n : R) * a + r) *
              hsuShiueStirling n (j + 1) a b r * degenerateDescFactorial b (x - r) (j + 1) := by
      rw [← add_zero (∑ j ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.cast_zero, zero_mul, zero_sub]
      rw [add_comm (∑ k ∈ Finset.range (n + 1), _)]; congr 2; ring
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [hsuShiueStirling_succ_zero, degenerateDescFactorial_zero, mul_one,
      hsuShiueStirling_succ_succ, add_mul, Finset.sum_add_distrib]; ring

/-- Howard's degenerate weighted Stirling number
$S(n, j, \lambda \mid \theta) = S(n, j; \theta, 1, \lambda)$ over a commutative ring $R$. -/
def degenerateWeightedStirling (n j : ℕ) (lam theta : R) : R := hsuShiueStirling n j theta 1 lam

/-- Unfolding identity for `degenerateWeightedStirling`. -/
theorem degenerateWeightedStirling_def (n j : ℕ) (lam theta : R) :
    degenerateWeightedStirling n j lam theta = hsuShiueStirling n j theta 1 lam := rfl

/-- Over any commutative ring $R$, the Hsu--Shiue generalized Stirling number at parameter triple
$(\alpha, \beta, r) = (0, 1, k)$ satisfies $j!\, S(i, j; 0, 1, k) = b_{i, j, k}$. -/
theorem factorial_mul_hsuShiueStirling_zero_one (i j : ℕ) (k : R) :
    (j.factorial : R) * hsuShiueStirling i j 0 1 k = momentStirlingSecond i j k := by
  induction i generalizing j with
  | zero => cases j <;> simp
  | succ i ih =>
    cases j with
    | zero =>
      have h0 := ih 0
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, momentStirlingSecond_zero_right] at h0
      simp [h0, pow_succ]; ring
    | succ j =>
      rw [hsuShiueStirling_succ_succ, mul_add, Nat.factorial_succ, Nat.cast_mul,
        show (((j + 1 : ℕ) : R) * (j.factorial : R)) * hsuShiueStirling i j 0 1 k =
          (j + 1 : R) * ((j.factorial : R) * hsuShiueStirling i j 0 1 k) by push_cast; ring,
        ih j, ← Nat.cast_mul, ← Nat.factorial_succ,
        show ((((j + 1 : ℕ) : R) : R) * 1 - (i : R) * 0 + k) *
            hsuShiueStirling i (j + 1) 0 1 k =
          ((j : R) + 1 + k) * hsuShiueStirling i (j + 1) 0 1 k by push_cast; ring,
        ← mul_assoc, mul_comm (((j + 1).factorial : R)) ((j : R) + 1 + k), mul_assoc,
        ih (j + 1), momentStirlingSecond_succ_succ]

/-- Over any field $F$ of characteristic zero (in particular $\mathbb{R}$),
$S(i, j; 0, 1, k) = b_{i, j, k} / j!$. -/
theorem hsuShiueStirling_zero_one_eq_div {F : Type*} [Field F] [CharZero F] (i j : ℕ) (k : F) :
    hsuShiueStirling i j 0 1 k = momentStirlingSecond i j k / (j.factorial : F) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr j.factorial_ne_zero), mul_comm,
    factorial_mul_hsuShiueStirling_zero_one]

/-- Over any commutative ring $R$, the degenerate weighted Stirling number at $\theta = 0$
satisfies $j!\, S(i, j, k \mid 0) = b_{i, j, k}$. -/
theorem factorial_mul_degenerateWeightedStirling_zero (i j : ℕ) (k : R) :
    (j.factorial : R) * degenerateWeightedStirling i j k 0 = momentStirlingSecond i j k :=
  factorial_mul_hsuShiueStirling_zero_one i j k

/-- Over any field $F$ of characteristic zero (in particular $\mathbb{R}$), the degenerate weighted
Stirling number at $\theta = 0$ satisfies $S(i, j, k \mid 0) = b_{i, j, k} / j!$. -/
theorem degenerateWeightedStirling_zero_eq_div {F : Type*} [Field F] [CharZero F]
    (i j : ℕ) (k : F) :
    degenerateWeightedStirling i j k 0 = momentStirlingSecond i j k / (j.factorial : F) :=
  hsuShiueStirling_zero_one_eq_div i j k

end HsuShiueAndDegenerateWeighted

/-! ### Summations over the first parameter and convolution identities -/

section FirstParameterSums

variable {R : Type*} [CommRing R]

/-- Binomial-shift summation $b_{i, j, k + 1} = \sum_{r=0}^{i} \binom{i}{r}\, b_{r, j, k}$. -/
theorem momentStirlingSecond_add_one_eq_sum (i j : ℕ) (k : R) :
    momentStirlingSecond i j (k + 1) =
      ∑ r ∈ Finset.range (i + 1), (i.choose r : R) * momentStirlingSecond r j k := by
  rw [add_comm k 1, momentStirlingSecond_add_param_aux]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Column-step summation $b_{i, j + 1, k} = \sum_{r=0}^{i - 1} \binom{i}{r}\, b_{r, j, k}$
(summed over `Finset.range i`, valid for all $i \ge 0$). -/
theorem momentStirlingSecond_succ_right_eq_sum (i j : ℕ) (k : R) :
    momentStirlingSecond i (j + 1) k =
      ∑ r ∈ Finset.range i, (i.choose r : R) * momentStirlingSecond r j k := by
  have h1 := momentStirlingSecond_add_one i j k
  have h2 := momentStirlingSecond_add_one_eq_sum i j k
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h2
  linear_combination h2 - h1

/-- Hybrid recurrence-sum identity
$b_{i + 1, j + 1, k} = (j + 1) \sum_{r=0}^{i} \binom{i}{r}\, b_{r, j, k} + k\, b_{i, j + 1, k}$. -/
theorem momentStirlingSecond_succ_succ_eq_sum_add (i j : ℕ) (k : R) :
    momentStirlingSecond (i + 1) (j + 1) k =
      (j + 1 : R) * ∑ r ∈ Finset.range (i + 1), (i.choose r : R) * momentStirlingSecond r j k +
        k * momentStirlingSecond i (j + 1) k := by
  rw [momentStirlingSecond_succ_succ_eq_add_one, momentStirlingSecond_add_one_eq_sum]

private lemma momentStirlingSecond_succ_succ_eq_sum_Icc_of_step (i j : ℕ) (k k' c : R)
    (hstep : ∀ m : ℕ, momentStirlingSecond (m + 2) (j + 1) k = (j + 1 : R) *
      momentStirlingSecond (m + 1) j k' + c * momentStirlingSecond (m + 1) (j + 1) k) :
    momentStirlingSecond (i + 1) (j + 1) k =
      (j + 1 : R) * ∑ r ∈ Finset.Icc j i, momentStirlingSecond r j k' * c ^ (i - r) := by
  induction i with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      rw [momentStirlingSecond_eq_zero_of_lt (by omega : 1 < j + 2),
        Finset.Icc_eq_empty (by omega : ¬(j + 1 ≤ 0))]; simp
  | succ i ih =>
    rcases lt_trichotomy (i + 1) j with hlt | rfl | hgt
    · rw [momentStirlingSecond_eq_zero_of_lt (by omega : i + 2 < j + 1),
        Finset.Icc_eq_empty (by omega : ¬(j ≤ i + 1))]; simp
    · rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one,
        momentStirlingSecond_self, momentStirlingSecond_self, Nat.factorial_succ]; push_cast; ring
    · have hji : j ≤ i := Nat.le_of_lt_succ hgt
      rw [hstep i, ih, Finset.sum_Icc_succ_top (Nat.le_succ_of_le hji), mul_add, Nat.sub_self,
        pow_zero, mul_one, ← mul_assoc, mul_comm c (j + 1 : R), mul_assoc, Finset.mul_sum]
      have hpow : ∑ r ∈ Finset.Icc j i, c * (momentStirlingSecond r j k' * c ^ (i - r)) =
          ∑ r ∈ Finset.Icc j i, momentStirlingSecond r j k' * c ^ (i + 1 - r) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hri : r ≤ i := (Finset.mem_Icc.mp hr).2
        rw [(by omega : i + 1 - r = (i - r) + 1), pow_succ]; ring
      rw [hpow]; ring

/-- Geometric-weight column recurrence
$b_{i + 1, j + 1, k} = (j + 1) \sum_{r=j}^{i} b_{r, j, k}\, (j + k + 1)^{i - r}$. -/
theorem momentStirlingSecond_succ_succ_eq_sum_Icc (i j : ℕ) (k : R) :
    momentStirlingSecond (i + 1) (j + 1) k = (j + 1 : R) *
      ∑ r ∈ Finset.Icc j i, momentStirlingSecond r j k * ((j : R) + k + 1) ^ (i - r) :=
  momentStirlingSecond_succ_succ_eq_sum_Icc_of_step i j k k ((j : R) + k + 1) fun m ↦ by
    rw [momentStirlingSecond_succ_succ (m + 1) j k]; ring

/-- Shifted geometric-weight column recurrence
$b_{i + 1, j + 1, k} = (j + 1) \sum_{r=j}^{i} b_{r, j, k + 1}\, k^{i - r}$. -/
theorem momentStirlingSecond_succ_succ_eq_sum_Icc_add_one (i j : ℕ) (k : R) :
    momentStirlingSecond (i + 1) (j + 1) k =
      (j + 1 : R) * ∑ r ∈ Finset.Icc j i, momentStirlingSecond r j (k + 1) * k ^ (i - r) :=
  momentStirlingSecond_succ_succ_eq_sum_Icc_of_step i j k (k + 1) k fun m ↦
    momentStirlingSecond_succ_succ_eq_add_one (m + 1) j k

/-- Binomial convolution identity
$b_{i, j_1 + j_2, k_1 + k_2} = \sum_{r=0}^{i} \binom{i}{r}\, b_{r, j_1, k_1}\, b_{i - r, j_2, k_2}$
over any commutative ring $R$. -/
theorem momentStirlingSecond_add_add (i j₁ j₂ : ℕ) (k₁ k₂ : R) :
    momentStirlingSecond i (j₁ + j₂) (k₁ + k₂) = ∑ r ∈ Finset.range (i + 1),
      (i.choose r : R) * momentStirlingSecond r j₁ k₁ * momentStirlingSecond (i - r) j₂ k₂ := by
  induction j₂ generalizing k₂ with
  | zero =>
    rw [add_zero, add_comm k₁ k₂, momentStirlingSecond_add_param_aux]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [momentStirlingSecond_zero_right]; ring
  | succ j₂ ih =>
    have hstep1 : momentStirlingSecond i (j₁ + (j₂ + 1)) (k₁ + k₂) =
        momentStirlingSecond i (j₁ + j₂) (k₁ + (k₂ + 1)) -
          momentStirlingSecond i (j₁ + j₂) (k₁ + k₂) := by
      rw [← add_assoc j₁ j₂ 1, ← add_assoc k₁ k₂ 1]
      linear_combination -(momentStirlingSecond_add_one i (j₁ + j₂) (k₁ + k₂))
    rw [hstep1, ih (k₂ + 1), ih k₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdiff : momentStirlingSecond (i - r) j₂ (k₂ + 1) - momentStirlingSecond (i - r) j₂ k₂ =
        momentStirlingSecond (i - r) (j₂ + 1) k₂ := by
      linear_combination momentStirlingSecond_add_one (i - r) j₂ k₂
    rw [← mul_sub, hdiff]

/-- Opposite-parameter convolution
$b_{i, j_1 + j_2, 0} = \sum_{r=0}^{i} \binom{i}{r}\, b_{r, j_1, k}\, b_{i - r, j_2, -k}$. -/
theorem momentStirlingSecond_add_zero_param (i j₁ j₂ : ℕ) (k : R) :
    momentStirlingSecond i (j₁ + j₂) 0 = ∑ r ∈ Finset.range (i + 1),
      (i.choose r : R) * momentStirlingSecond r j₁ k * momentStirlingSecond (i - r) j₂ (-k) := by
  simpa using momentStirlingSecond_add_add i j₁ j₂ k (-k)

/-- Expansion $b_{i, j, 0} = \sum_{r=0}^{i} \binom{i}{r}\, k^r\, b_{i - r, j, -k}$. -/
theorem momentStirlingSecond_zero_param_eq_sum_pow_mul_neg (i j : ℕ) (k : R) :
    momentStirlingSecond i j 0 = ∑ r ∈ Finset.range (i + 1),
      (i.choose r : R) * k ^ r * momentStirlingSecond (i - r) j (-k) := by
  simpa using momentStirlingSecond_add_zero_param i 0 j k

/-- Expansion $b_{i, j, k_1 + k_2} = \sum_{r=0}^{i} \binom{i}{r}\, k_1^{i - r}\, b_{r, j, k_2}$. -/
theorem momentStirlingSecond_add_param (i j : ℕ) (k₁ k₂ : R) :
    momentStirlingSecond i j (k₁ + k₂) = ∑ r ∈ Finset.range (i + 1),
      (i.choose r : R) * k₁ ^ (i - r) * momentStirlingSecond r j k₂ :=
  momentStirlingSecond_add_param_aux i j k₁ k₂

/-- Expansion $b_{i, j, k} = \sum_{r=0}^{i} \binom{i}{r}\, k^{i - r}\, b_{r, j, 0}$. -/
theorem momentStirlingSecond_eq_sum_pow_mul_zero_param (i j : ℕ) (k : R) :
    momentStirlingSecond i j k = ∑ r ∈ Finset.range (i + 1),
      (i.choose r : R) * k ^ (i - r) * momentStirlingSecond r j 0 := by
  simpa using momentStirlingSecond_add_param i j k 0

/-- Identity $(j + 1)\, b_{i, j, k + 1} =
\sum_{r=0}^{i} \binom{i}{r}\, k^{i - r}\, b_{r + 1, j + 1, 0}$. -/
theorem succ_mul_momentStirlingSecond_add_one (i j : ℕ) (k : R) :
    (j + 1 : R) * momentStirlingSecond i j (k + 1) = ∑ r ∈ Finset.range (i + 1),
      (i.choose r : R) * k ^ (i - r) * momentStirlingSecond (r + 1) (j + 1) 0 := by
  rw [momentStirlingSecond_add_param i j k 1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← succ_mul_momentStirlingSecond_one r j]; ring

/-- For $j \ge 1$,
$j\, b_{i, j - 1, k + 1} = \sum_{r=0}^{i} \binom{i}{r}\, k^{i - r}\, b_{r + 1, j, 0}$. -/
theorem mul_momentStirlingSecond_sub_one_add_one (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (k : R) :
    (j : R) * momentStirlingSecond i (j - 1) (k + 1) = ∑ r ∈ Finset.range (i + 1),
      (i.choose r : R) * k ^ (i - r) * momentStirlingSecond (r + 1) j 0 := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
  simpa using succ_mul_momentStirlingSecond_add_one i j' k

end FirstParameterSums

end Papers.arxiv_2206_08837
