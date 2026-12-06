module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Do algebraic numbers follow Khinchin's Law?", arXiv:2208.14359 (v1),
   https://arxiv.org/abs/2208.14359v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14359.ApproximationSpeed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Hurwitz-Type Examples for Conjecture C3: `tanh (1 / m)` and `e = exp 1`

Formalizes the unconditional proofs of Conjecture C3 (`UnreachableKhinchinSpeedAt`) and linear
partial-quotient growth (`HasLinearPartialQuotientBound`) for Lambert's hyperbolic tangent
continued fractions and Euler's number `e = exp 1` from Sections 4 and 6 of Sibbertsen, Lampert,
Müller, and Taktikos (*Do algebraic numbers follow Khinchin's Law?*, `arXiv:2208.14359v1`) in
standard Lean axioms:

1. **Lambert's continued fraction for `tanh (1 / m)`** (`m ≥ 1`): proves
   `Real.tanh (1 / m) = [0; m, 3m, 5m, …]` (`tanh_one_div_eq_infEvalInt`) via the hypergeometric
   ratio recurrence on `lambertSeries k x`, derives `Irrational (Real.tanh (1 / m))`, exact
   partial quotients `(2 * k + 1) * m`, `HasLinearPartialQuotientBound`,
   `UnreachableKhinchinSpeedAt`, and unboundedness of partial-quotient arithmetic means
   (`not_hasBoundedArithmeticMeans_tanh_one_div`).
2. **Euler's continued fraction for `e = exp 1`**: proves `Real.exp 1 = [2; 1, 2, 1, 1, 4, …]`
   (`exp_one_eq_infEvalInt`) via Cohn's three-integral recurrence (`eulerU`, `eulerV`, `eulerW`),
   derives `Irrational (Real.exp 1)`, exact partial quotients `partialQuotient_exp_one`,
   `HasLinearPartialQuotientBound`, `UnreachableKhinchinSpeedAt`, `StrongKhinchinBoundedAwayAt`,
   `LangClassicalSpeedAt`, Adams' (1966) exact approximation speed
   `B(n)^2 * (log B(n) / log (log B(n)))` (`adams_speed_lower_bound_exp_one` and
   `adams_speed_sharpness_exp_one`), and `¬ HasBoundedArithmeticMeans (Real.exp 1)`.
3. **Separation and domain witnesses**:
   `exists_hasLinearPartialQuotientBound_not_hasBoundedArithmeticMeans`,
   `tanh_one_approximationSpeed_witness`, and `exp_one_approximationSpeed_witness`.

## Main declarations

- `lambertDigits`, `tanh_one_div_eq_infEvalInt`, `irrational_tanh_one_div`,
  `partialQuotient_tanh_one_div`, `hasLinearPartialQuotientBound_tanh_one_div`,
  `unreachableKhinchinSpeedAt_tanh_one_div`, `not_hasBoundedArithmeticMeans_tanh_one_div`
- `eulerDigits`, `exp_one_eq_infEvalInt`, `irrational_exp_one`, `partialQuotient_exp_one`,
  `hasLinearPartialQuotientBound_exp_one`, `unreachableKhinchinSpeedAt_exp_one`,
  `strongKhinchinBoundedAwayAt_exp_one`, `langClassicalSpeedAt_exp_one`,
  `adams_speed_lower_bound_exp_one`, `adams_speed_sharpness_exp_one`,
  `not_hasBoundedArithmeticMeans_exp_one`
- `exists_hasLinearPartialQuotientBound_not_hasBoundedArithmeticMeans`,
  `tanh_one_approximationSpeed_witness`, `exp_one_approximationSpeed_witness`

## Source correspondence

- Section 2, item 7 (`arXiv:2208.14359v1`): separation witness
  `exists_hasLinearPartialQuotientBound_not_hasBoundedArithmeticMeans`.
- Section 4 (`arXiv:2208.14359v1`): `strongKhinchinBoundedAwayAt_exp_one`,
  `langClassicalSpeedAt_exp_one`.
- Section 6 (`arXiv:2208.14359v1`): `tanh_one_div_eq_infEvalInt`,
  `unreachableKhinchinSpeedAt_tanh_one_div`, `exp_one_eq_infEvalInt`,
  `unreachableKhinchinSpeedAt_exp_one`, `adams_speed_lower_bound_exp_one`,
  `adams_speed_sharpness_exp_one`.

## Formalization Notes

See `README.md#formalization-notes`. In particular, Section 6 states Lambert's continued
fraction for `tanh z` (`a_0 = z, a_n = z^2, b_n = 2n + 1`) as regular for all natural numbers
`z = m`, whereas regular continued fractions require unit partial numerators `a_n = 1` and
reciprocals `z = 1 / m` (`[0; m, 3m, 5m, …]`, formalized in `tanh_one_div_eq_infEvalInt`), while
`Real.tanh 2` satisfies `(Real.tanh 2).partialQuotient 0 = 1 ≠ 2` and
`19 ≤ (Real.tanh 2).partialQuotient 1` (`tanh_two_erratum_counterexample`).
-/

public section

open Filter GenContFract MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2208_14359

/-! ### 1. Lambert's Continued Fraction for `tanh(1 / m)` and C3 -/

private def oddProd (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, (2 * i + 1)

private lemma oddProd_succ (n : ℕ) : oddProd (n + 1) = (2 * n + 1) * oddProd n := by
  simp [oddProd, Finset.prod_range_succ, mul_comm]

private lemma oddProd_pos (n : ℕ) : 0 < oddProd n := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih => rw [oddProd_succ]; exact Nat.mul_pos (by omega) ih

private lemma two_mul_factorial_eq (n : ℕ) : (2 * n)! = 2 ^ n * n ! * oddProd n := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      ih, oddProd_succ, pow_succ, Nat.factorial_succ n]
    ring

private lemma two_mul_add_one_factorial_eq (n : ℕ) :
    (2 * n + 1)! = 2 ^ n * n ! * oddProd (n + 1) := by
  rw [Nat.factorial_succ, two_mul_factorial_eq, oddProd_succ]; ring

private noncomputable def lambertTerm (k : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  x ^ (2 * j + k) / ((2 ^ j * j ! * oddProd (k + j) : ℕ) : ℝ)

private noncomputable def lambertSeries (k : ℕ) (x : ℝ) : ℝ := ∑' j : ℕ, lambertTerm k x j

private lemma summable_lambertTerm (k : ℕ) (x : ℝ) : Summable (lambertTerm k x) := by
  have hdom : Summable (fun j : ℕ ↦ |x| ^ k * ((|x| ^ 2) ^ j / (j ! : ℝ))) :=
    (Real.summable_pow_div_factorial (|x| ^ 2)).mul_left (|x| ^ k)
  refine Summable.of_norm_bounded hdom fun j ↦ ?_
  have hden_ge : (j ! : ℝ) ≤ ((2 ^ j * j ! * oddProd (k + j) : ℕ) : ℝ) := by
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    have h2 : 1 ≤ oddProd (k + j) := oddProd_pos (k + j)
    exact_mod_cast (calc j ! = 1 * j ! * 1 := by ring
      _ ≤ 2 ^ j * j ! * oddProd (k + j) := by gcongr)
  have hden_pos : (0 : ℝ) < j ! := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hden_nn : (0 : ℝ) ≤ ((2 ^ j * j ! * oddProd (k + j) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [lambertTerm, Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hden_nn]
  calc |x| ^ (2 * j + k) / ((2 ^ j * j ! * oddProd (k + j) : ℕ) : ℝ)
      ≤ |x| ^ (2 * j + k) / (j ! : ℝ) := div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = |x| ^ k * ((|x| ^ 2) ^ j / (j ! : ℝ)) := by rw [pow_add, pow_mul]; ring

private lemma lambertSeries_zero (x : ℝ) : lambertSeries 0 x = Real.cosh x := by
  rw [lambertSeries, Real.cosh_eq_tsum]
  congr 1 with j; rw [lambertTerm, add_zero, zero_add, two_mul_factorial_eq]

private lemma lambertSeries_one (x : ℝ) : lambertSeries 1 x = Real.sinh x := by
  rw [lambertSeries, Real.sinh_eq_tsum]
  congr 1 with j; rw [lambertTerm, add_comm 1 j, two_mul_add_one_factorial_eq]

private lemma lambertSeries_pos {k : ℕ} {x : ℝ} (hx : 0 < x) : 0 < lambertSeries k x := by
  have h0 : 0 < lambertTerm k x 0 := by
    rw [lambertTerm, Nat.mul_zero, zero_add, add_zero, pow_zero, Nat.factorial_zero, one_mul,
      one_mul]
    exact div_pos (pow_pos hx k) (Nat.cast_pos.mpr (oddProd_pos k))
  exact h0.trans_le ((summable_lambertTerm k x).le_tsum 0 fun j _ ↦ by
    rw [lambertTerm]; exact div_nonneg (pow_nonneg hx.le _) (Nat.cast_nonneg _))

private lemma lambertSeries_rec (k : ℕ) (x : ℝ) :
    x * lambertSeries k x =
      (2 * (k : ℝ) + 1) * lambertSeries (k + 1) x + x * lambertSeries (k + 2) x := by
  have h0 : Summable (fun j ↦ x * lambertTerm k x j) := (summable_lambertTerm k x).mul_left x
  have h1 : Summable (fun j ↦ (2 * (k : ℝ) + 1) * lambertTerm (k + 1) x j) :=
    (summable_lambertTerm (k + 1) x).mul_left _
  have h1s : Summable (fun j ↦ (2 * (k : ℝ) + 1) * lambertTerm (k + 1) x (j + 1)) :=
    h1.comp_injective Nat.succ_injective
  have h2 : Summable (fun j ↦ x * lambertTerm (k + 2) x j) :=
    (summable_lambertTerm (k + 2) x).mul_left x
  rw [lambertSeries, lambertSeries, lambertSeries, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left, h0.tsum_eq_zero_add, h1.tsum_eq_zero_add, add_assoc, ← h1s.tsum_add h2]
  have hbase : x * lambertTerm k x 0 = (2 * (k : ℝ) + 1) * lambertTerm (k + 1) x 0 := by
    rw [lambertTerm, lambertTerm, Nat.mul_zero, zero_add, zero_add, pow_zero, Nat.factorial_zero,
      one_mul, add_zero, add_zero, one_mul, oddProd_succ]
    have hp : (oddProd k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (oddProd_pos k).ne'
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; rw [pow_succ']; field_simp [hp, h2k]
  have hstep : ∀ j : ℕ,
      x * lambertTerm k x (j + 1) =
        (2 * (k : ℝ) + 1) * lambertTerm (k + 1) x (j + 1) + x * lambertTerm (k + 2) x j :=
    fun j ↦ by
      rw [lambertTerm, lambertTerm, lambertTerm]
      have hd1 : ((2 ^ (j + 1) * (j + 1)! * oddProd (k + (j + 1)) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _))
          (oddProd_pos _)).ne'
      have hd2 : ((2 ^ (j + 1) * (j + 1)! * oddProd (k + 1 + (j + 1)) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _))
          (oddProd_pos _)).ne'
      have hd3 : ((2 ^ j * j ! * oddProd (k + 2 + j) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _))
          (oddProd_pos _)).ne'
      have hodd : oddProd (k + 1 + (j + 1)) = (2 * (k + j + 1) + 1) * oddProd (k + (j + 1)) := by
        rw [show k + 1 + (j + 1) = (k + j + 1) + 1 by omega,
          show k + (j + 1) = k + j + 1 by omega, oddProd_succ]
      have hodd2 : oddProd (k + 2 + j) = oddProd (k + 1 + (j + 1)) := by congr 1; omega
      have hx1 : x * x ^ (2 * (j + 1) + k) = x ^ (2 * j + k + 3) := by
        rw [← pow_succ']; congr 1; omega
      have hx2 : x ^ (2 * (j + 1) + (k + 1)) = x ^ (2 * j + k + 3) := by congr 1; omega
      have hx3 : x * x ^ (2 * j + (k + 2)) = x ^ (2 * j + k + 3) := by
        rw [← pow_succ']; congr 1
      rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', hx1, hx2, hx3, div_add_div _ _ hd2 hd3,
        div_eq_div_iff hd1 (mul_ne_zero hd2 hd3)]
      have hoddR : (oddProd (k + 1 + (j + 1)) : ℝ) =
          (2 * ((k : ℝ) + (j : ℝ) + 1) + 1) * (oddProd (k + (j + 1)) : ℝ) := by
        exact_mod_cast hodd
      have hodd2R : (oddProd (k + 2 + j) : ℝ) = (oddProd (k + 1 + (j + 1)) : ℝ) := by
        exact_mod_cast hodd2
      have hfacR : ((j + 1)! : ℝ) = ((j : ℝ) + 1) * (j ! : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hpow2R : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := pow_succ' 2 j
      push_cast; rw [hodd2R, hoddR, hfacR, hpow2R]; ring
  rw [hbase]; congr 1; exact tsum_congr hstep

/-- 1-indexed partial-quotient sequence `(2 * k - 1) * m` (`m, 3m, 5m, …`) for
`Real.tanh (1 / m)`. -/
def lambertDigits (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (2 * k + 1) * m

theorem lambertDigits_def (m n : ℕ) :
    lambertDigits m n = match n with | 0 => 0 | k + 1 => (2 * k + 1) * m := by cases n <;> rfl

@[simp, grind =] theorem lambertDigits_zero (m : ℕ) : lambertDigits m 0 = 0 := by rfl

@[simp, grind =] theorem lambertDigits_succ (m k : ℕ) :
    lambertDigits m (k + 1) = (2 * k + 1) * m := by rfl

/-- **Lambert's continued fraction for `tanh (1 / m)`**: for every `m ≥ 1`,
`Real.tanh (1 / m) = [0; m, 3m, 5m, …]`. -/
theorem tanh_one_div_eq_infEvalInt {m : ℕ} (hm : 1 ≤ m) :
    Real.tanh (1 / (m : ℝ)) = GenContFract.infEvalInt 0 (lambertDigits m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  let r : ℕ → ℝ := fun k ↦ lambertSeries (k + 1) (1 / (m : ℝ)) / lambertSeries k (1 / (m : ℝ))
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ (div_pos (lambertSeries_pos hx) (lambertSeries_pos hx)).le
  have hr_rec : ∀ k, r k = GenContFract.gaussBranch (lambertDigits m (k + 1) : ℝ) (r (k + 1)) := by
    intro k
    have hrec := lambertSeries_rec k (1 / (m : ℝ))
    have hk0 := (lambertSeries_pos (k := k) hx).ne'
    have hk1 := (lambertSeries_pos (k := k + 1) hx).ne'
    rw [GenContFract.gaussBranch_eq_inv, lambertDigits_succ]
    push_cast; dsimp [r]
    have hden_pos : 0 < (2 * (k : ℝ) + 1) * (m : ℝ) +
        lambertSeries (k + 2) (1 / (m : ℝ)) / lambertSeries (k + 1) (1 / (m : ℝ)) :=
      add_pos (by positivity) (div_pos (lambertSeries_pos hx) (lambertSeries_pos hx))
    have hmul1 :
        (lambertSeries (k + 1) (1 / (m : ℝ)) / lambertSeries k (1 / (m : ℝ))) *
          ((2 * (k : ℝ) + 1) * (m : ℝ) +
            lambertSeries (k + 2) (1 / (m : ℝ)) / lambertSeries (k + 1) (1 / (m : ℝ))) = 1 := by
      field_simp [hm_pos.ne', hk0, hk1]
      have hmul := congrArg (· * (m : ℝ)) hrec
      have hm1 : (1 / (m : ℝ)) * lambertSeries k (1 / (m : ℝ)) * (m : ℝ) =
          lambertSeries k (1 / (m : ℝ)) := by field_simp [hm_pos.ne']
      have hm2 : (1 / (m : ℝ)) * lambertSeries (k + 2) (1 / (m : ℝ)) * (m : ℝ) =
          lambertSeries (k + 2) (1 / (m : ℝ)) := by field_simp [hm_pos.ne']
      linarith
    exact eq_inv_of_mul_eq_one_left hmul1
  have ha : ∀ i, 1 ≤ i → 1 ≤ lambertDigits m i := fun i hi ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [lambertDigits_succ]; exact Nat.mul_pos (by omega) hm
  rw [← eq_infEvalInt_zero_of_gaussBranch_rec ha hr_nn hr_rec]
  simp [r, Real.tanh_eq_sinh_div_cosh, lambertSeries_zero, lambertSeries_one]

/-- `Real.tanh (1 / m)` is irrational for every `m ≥ 1`. -/
theorem irrational_tanh_one_div {m : ℕ} (hm : 1 ≤ m) : Irrational (Real.tanh (1 / (m : ℝ))) := by
  rw [tanh_one_div_eq_infEvalInt hm]
  exact GenContFract.irrational_infEvalInt 0 fun i hi ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact Nat.mul_pos (by omega) hm

/-- Exact partial quotients of `Real.tanh (1 / m)` (`m ≥ 1`). -/
theorem partialQuotient_tanh_one_div {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (Real.tanh (1 / (m : ℝ))).partialQuotient k = (2 * k + 1) * m := by
  rw [tanh_one_div_eq_infEvalInt hm]
  exact partialQuotient_infEvalInt 0 (fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact Nat.mul_pos (by omega) hm) k

/-- `Real.tanh (1 / m)` satisfies `HasLinearPartialQuotientBound` for every `m ≥ 1`. -/
theorem hasLinearPartialQuotientBound_tanh_one_div {m : ℕ} (hm : 1 ≤ m) :
    HasLinearPartialQuotientBound (Real.tanh (1 / (m : ℝ))) := by
  rw [hasLinearPartialQuotientBound_iff]
  refine ⟨irrational_tanh_one_div hm, 2 * (m : ℝ) + 1, by positivity, fun n ↦ ?_⟩
  rw [partialQuotient_tanh_one_div hm n]; push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Conjecture C3 holds unconditionally for Lambert's `tanh (1 / m)`** (`m ≥ 1`). -/
theorem unreachableKhinchinSpeedAt_tanh_one_div {m : ℕ} (hm : 1 ≤ m) :
    UnreachableKhinchinSpeedAt (Real.tanh (1 / (m : ℝ))) := by
  refine unreachableKhinchinSpeedAt_of_linear_growth_and_subseq
    (hasLinearPartialQuotientBound_tanh_one_div hm) (d := 1) le_rfl 0 (c := 1) zero_lt_one
    fun j ↦ ?_
  simp only [one_mul, add_zero]
  rw [partialQuotient_tanh_one_div hm j]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- `Real.tanh (1 / m)` (`m ≥ 1`) satisfies `HasLinearPartialQuotientBound` yet does *not* have
bounded partial-quotient arithmetic means (`HasBoundedArithmeticMeans`). -/
theorem not_hasBoundedArithmeticMeans_tanh_one_div {m : ℕ} (hm : 1 ≤ m) :
    ¬ HasBoundedArithmeticMeans (Real.tanh (1 / (m : ℝ))) := by
  rw [hasBoundedArithmeticMeans_iff]
  rintro ⟨M, _, hM⟩
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hlt := hM (N + 1) (by omega)
  have hodd : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum : ∑ j ∈ Finset.range (N + 1), ((Real.tanh (1 / (m : ℝ))).partialQuotient j : ℝ) =
      (m : ℝ) * (((N : ℝ) + 1) ^ 2) := by
    have hrw : ∑ j ∈ Finset.range (N + 1),
        ((Real.tanh (1 / (m : ℝ))).partialQuotient j : ℝ) =
        ∑ j ∈ Finset.range (N + 1), ((2 * (j : ℝ) + 1) * (m : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [partialQuotient_tanh_one_div hm j]; push_cast; ring
    rw [hrw, ← Finset.sum_mul, hodd N]; ring
  have hmean_ge : ((N : ℝ) + 1) ≤
      (∑ j ∈ Finset.range (N + 1), ((Real.tanh (1 / (m : ℝ))).partialQuotient j : ℝ)) /
        ((N + 1 : ℕ) : ℝ) := by
    rw [hsum]
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    rw [div_eq_mul_inv, show (m : ℝ) * ((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 1)⁻¹ =
        (m : ℝ) * ((N : ℝ) + 1) by field_simp [hNpos.ne']]
    nlinarith
  linarith

/-- **Section 6 erratum witness for `Real.tanh 2`**: `(Real.tanh 2).partialQuotient 0 = 1 ≠ 2`,
`(Real.tanh 2).partialQuotient 1 ≥ 19 ≠ 3`, and `Real.tanh 2 ≠ [0; 2, 6, 10, …]`, showing that
for `z = 2`, neither the regular continued fraction of `Real.tanh 2` nor its Jones–Thron
continued fraction (`a_n = 2 ^ 2 = 4 ≠ 1`) is `[0; m, 3m, 5m, …]`; rather the regular continued
fraction with partial quotients `(2 * k + 1) * m` is `Real.tanh (1 / m)`
(`tanh_one_div_eq_infEvalInt`). Moreover `2 + Real.tanh (1 / 2) > 2 > 1 > Real.tanh 2`. -/
theorem tanh_two_erratum_counterexample :
    (Real.tanh 2).partialQuotient 0 = 1 ∧ (Real.tanh 2).partialQuotient 0 ≠ 2 ∧
      19 ≤ (Real.tanh 2).partialQuotient 1 ∧
      Real.tanh 2 ≠ GenContFract.infEvalInt 0 (lambertDigits 2) ∧
      Real.tanh 2 < 2 + Real.tanh (1 / 2) := by
  have hexp1 : (5 : ℝ) / 2 < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, one_pow] at hsum
    have h3 : (3 : ℕ)! = 6 := by decide
    rw [h3] at hsum; norm_num at hsum; linarith
  have hexp4 : (39 : ℝ) < Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : ((5 : ℝ) / 2) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    rw [h4]
    linarith [show (39 : ℝ) < ((5 : ℝ) / 2) ^ 4 by norm_num]
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hexp_neg : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
  have hexp2_sq : Real.exp 2 ^ 2 = Real.exp 4 := by
    rw [sq, ← Real.exp_add]; norm_num
  have htanh_eq : Real.tanh 2 = (Real.exp 4 - 1) / (Real.exp 4 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp_neg]
    field_simp [hexp_pos.ne']
    rw [hexp2_sq]; ring
  have htanh_gt : (19 : ℝ) / 20 < Real.tanh 2 := by
    rw [htanh_eq, lt_div_iff₀ (by linarith)]; linarith
  have htanh_lt_one : Real.tanh 2 < 1 := by
    rw [htanh_eq, div_lt_one (by linarith)]; linarith
  have htanh_pos : 0 < Real.tanh 2 := by linarith
  have htanh_mem : Real.tanh 2 ∈ Ico (0 : ℝ) 1 := ⟨htanh_pos.le, htanh_lt_one⟩
  have hinv_gt : 1 < (Real.tanh 2)⁻¹ := (one_lt_inv₀ htanh_pos).mpr htanh_lt_one
  have hinv_lt : (Real.tanh 2)⁻¹ < 2 := by
    rw [inv_lt_comm₀ htanh_pos zero_lt_two]; linarith
  have hfl : ⌊(Real.tanh 2)⁻¹⌋ = 1 := by
    rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
  have hx1_pos : 0 < Int.fract (Real.tanh 2)⁻¹ := by
    rw [Int.fract, hfl]; push_cast; linarith
  have hx1_lt : Int.fract (Real.tanh 2)⁻¹ < 1 / 19 := by
    rw [Int.fract, hfl]
    have hlt2019 : (Real.tanh 2)⁻¹ < 20 / 19 := by
      rw [inv_lt_comm₀ htanh_pos (by norm_num)]; linarith
    push_cast; linarith
  have hstream0 : GenContFract.IntFractPair.stream (Real.tanh 2) 0 =
      some ⟨0, Real.tanh 2⟩ := by
    rw [GenContFract.IntFractPair.stream_zero, GenContFract.IntFractPair.of]
    have hfl0 : ⌊Real.tanh 2⌋ = 0 := by
      rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
    rw [hfl0, Int.fract_eq_self.mpr htanh_mem]
  have hstream1 : GenContFract.IntFractPair.stream (Real.tanh 2) 1 =
      some ⟨1, Int.fract (Real.tanh 2)⁻¹⟩ := by
    rw [GenContFract.IntFractPair.stream, hstream0]
    simp [htanh_pos.ne', GenContFract.IntFractPair.of, hfl]
  have hstream2 : GenContFract.IntFractPair.stream (Real.tanh 2) 2 =
      some ⟨⌊(Int.fract (Real.tanh 2)⁻¹)⁻¹⌋,
        Int.fract (Int.fract (Real.tanh 2)⁻¹)⁻¹⟩ := by
    rw [GenContFract.IntFractPair.stream, hstream1]
    simp [hx1_pos.ne', GenContFract.IntFractPair.of]
  have hpq0 : (Real.tanh 2).partialQuotient 0 = 1 := by
    have hs := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hstream1
    rw [Real.partialQuotient_def, GenContFract.partDen_eq_s_b hs]
    norm_num
  have hpq1_ge : 19 ≤ (Real.tanh 2).partialQuotient 1 := by
    have hs := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hstream2
    rw [Real.partialQuotient_def, GenContFract.partDen_eq_s_b hs]
    have h19 : (19 : ℝ) ≤ (Int.fract (Real.tanh 2)⁻¹)⁻¹ :=
      (lt_inv_comm₀ (by norm_num) hx1_pos).mpr (by simpa using hx1_lt) |>.le
    have h19z : (19 : ℤ) ≤ ⌊(Int.fract (Real.tanh 2)⁻¹)⁻¹⌋ :=
      Int.le_floor.mpr (by exact_mod_cast h19)
    dsimp only
    exact Nat.le_floor (by exact_mod_cast h19z)
  have hpq2 : (GenContFract.infEvalInt 0 (lambertDigits 2)).partialQuotient 0 = 2 :=
    partialQuotient_infEvalInt 0 (fun i hi ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; rw [lambertDigits_succ]; omega) 0
  have hne_cf : Real.tanh 2 ≠ GenContFract.infEvalInt 0 (lambertDigits 2) := fun h ↦ by
    have := congrArg (fun x : ℝ ↦ x.partialQuotient 0) h
    rw [hpq0, hpq2] at this
    omega
  have htanh_half_pos : 0 < Real.tanh (1 / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsinh : 0 < Real.sinh (1 / 2) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have h2 : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    exact div_pos hsinh (Real.cosh_pos _)
  exact ⟨hpq0, by omega, hpq1_ge, hne_cf, by linarith⟩

/-! ### 2. Euler's Number `e = exp 1` via Cohn's Three-Integral Recurrence and C3 -/

private noncomputable def eulerU (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n / (n ! : ℝ) * Real.exp x

private noncomputable def eulerV (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ n / (n ! : ℝ) * Real.exp x

private noncomputable def eulerW (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ (n + 1) / (n ! : ℝ) * Real.exp x

private lemma euler_integrand_pos_pos {a b n : ℕ} :
    0 < ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b / (n ! : ℝ) * Real.exp x := by
  refine intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun x hx ↦ ?_)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num; positivity⟩
  have h0 : 0 ≤ x := hx.1.le
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  positivity

private lemma eulerU_pos (n : ℕ) : 0 < eulerU n := euler_integrand_pos_pos
private lemma eulerV_pos (n : ℕ) : 0 < eulerV n := euler_integrand_pos_pos
private lemma eulerW_pos (n : ℕ) : 0 < eulerW n := euler_integrand_pos_pos

private lemma eulerU_eq_add (n : ℕ) : eulerU n = eulerV n + eulerW n := by
  have hv : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (n + 1) * (1 - x) ^ n / (n ! : ℝ) * Real.exp x) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hw : IntervalIntegrable
      (fun x : ℝ ↦ x ^ n * (1 - x) ^ (n + 1) / (n ! : ℝ) * Real.exp x) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [eulerU, eulerV, eulerW, ← intervalIntegral.integral_add hv hw]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [pow_succ, pow_succ]; ring

private lemma eulerV_eq_add (n : ℕ) : eulerV n = eulerW n + eulerU (n + 1) := by
  let F : ℝ → ℝ := fun x ↦ x ^ (n + 1) * (1 - x) ^ (n + 1) / ((n + 1)! : ℝ) * Real.exp x
  let f' : ℝ → ℝ := fun x ↦
    x ^ n * (1 - x) ^ (n + 1) / (n ! : ℝ) * Real.exp x -
      x ^ (n + 1) * (1 - x) ^ n / (n ! : ℝ) * Real.exp x +
      x ^ (n + 1) * (1 - x) ^ (n + 1) / ((n + 1)! : ℝ) * Real.exp x
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f' x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (1 - x) ^ n * (-1)) x := by
      have hc := (hasDerivAt_pow (n + 1) (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
      simpa [Function.comp_def] using hc
    have hprod : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) * (1 - t) ^ (n + 1) / ((n + 1)! : ℝ))
        ((((n + 1 : ℕ) : ℝ) * x ^ n * (1 - x) ^ (n + 1) +
          x ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (1 - x) ^ n * (-1))) / ((n + 1)! : ℝ)) x :=
      (h1.mul h2).div_const _
    convert hprod.mul (Real.hasDerivAt_exp x) using 1
    have hfac : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by exact_mod_cast Nat.factorial_succ n
    have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [f']; rw [hfac, pow_succ x n, pow_succ (1 - x) n]; push_cast
    field_simp [hfac_ne, hn1_ne]; ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by simp [F]
  rw [hF1, hF0, sub_zero] at hint_eq
  have hw : IntervalIntegrable
      (fun x : ℝ ↦ x ^ n * (1 - x) ^ (n + 1) / (n ! : ℝ) * Real.exp x) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hv : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (n + 1) * (1 - x) ^ n / (n ! : ℝ) * Real.exp x) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hu : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (n + 1) * (1 - x) ^ (n + 1) / ((n + 1)! : ℝ) * Real.exp x) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hlin : (∫ x in (0 : ℝ)..1, f' x) = eulerW n - eulerV n + eulerU (n + 1) := by
    dsimp [f']
    rw [intervalIntegral.integral_add (hw.sub hv) hu, intervalIntegral.integral_sub hw hv]
    rfl
  linarith

private lemma eulerW_eq_add (n : ℕ) :
    eulerW n = (2 * (n : ℝ) + 2) * eulerU (n + 1) + eulerV (n + 1) := by
  let F : ℝ → ℝ := fun x ↦ x ^ (n + 1) * (1 - x) ^ (n + 2) / ((n + 1)! : ℝ) * Real.exp x
  let f' : ℝ → ℝ := fun x ↦
    x ^ n * (1 - x) ^ (n + 1) / (n ! : ℝ) * Real.exp x -
      (2 * (n : ℝ) + 2) * (x ^ (n + 1) * (1 - x) ^ (n + 1) / ((n + 1)! : ℝ) * Real.exp x) -
      x ^ (n + 2) * (1 - x) ^ (n + 1) / ((n + 1)! : ℝ) * Real.exp x
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f' x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n + 2))
        (((n + 2 : ℕ) : ℝ) * (1 - x) ^ (n + 1) * (-1)) x := by
      have hc := (hasDerivAt_pow (n + 2) (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
      simpa [Function.comp_def] using hc
    have hprod : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) * (1 - t) ^ (n + 2) / ((n + 1)! : ℝ))
        ((((n + 1 : ℕ) : ℝ) * x ^ n * (1 - x) ^ (n + 2) +
          x ^ (n + 1) * (((n + 2 : ℕ) : ℝ) * (1 - x) ^ (n + 1) * (-1))) / ((n + 1)! : ℝ)) x :=
      (h1.mul h2).div_const _
    convert hprod.mul (Real.hasDerivAt_exp x) using 1
    have hfac : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by exact_mod_cast Nat.factorial_succ n
    have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [f']; rw [hfac, pow_succ x (n + 1), pow_succ x n, pow_succ (1 - x) (n + 1)]
    push_cast; field_simp [hfac_ne, hn1_ne]; ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by simp [F]
  rw [hF1, hF0, sub_zero] at hint_eq
  have hw : IntervalIntegrable
      (fun x : ℝ ↦ x ^ n * (1 - x) ^ (n + 1) / (n ! : ℝ) * Real.exp x) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hu : IntervalIntegrable (fun x : ℝ ↦
      (2 * (n : ℝ) + 2) * (x ^ (n + 1) * (1 - x) ^ (n + 1) / ((n + 1)! : ℝ) * Real.exp x))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hv : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (n + 2) * (1 - x) ^ (n + 1) / ((n + 1)! : ℝ) * Real.exp x) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hlin : (∫ x in (0 : ℝ)..1, f' x) =
      eulerW n - (2 * (n : ℝ) + 2) * eulerU (n + 1) - eulerV (n + 1) := by
    dsimp [f']
    rw [intervalIntegral.integral_sub (hw.sub hu) hv, intervalIntegral.integral_sub hw hu,
      intervalIntegral.integral_const_mul]
    rfl
  linarith

private lemma eulerU_zero : eulerU 0 = Real.exp 1 - 1 := by
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ Real.hasDerivAt_exp x) (Continuous.intervalIntegrable Real.continuous_exp 0 1)
  simpa [eulerU] using heq

private lemma eulerV_zero : eulerV 0 = 1 := by
  let F : ℝ → ℝ := fun x ↦ (x - 1) * Real.exp x
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (x * Real.exp x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    exact (h1.mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)
  simpa [eulerV, F] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)

private lemma eulerW_zero : eulerW 0 = Real.exp 1 - 2 := by
  linarith [eulerU_eq_add 0, eulerU_zero, eulerV_zero]

private noncomputable def eulerSeq : ℕ → ℝ
  | 0 => eulerV 0
  | 1 => eulerW 0
  | n + 2 =>
    match n % 3 with
    | 0 => eulerU (n / 3 + 1)
    | 1 => eulerV (n / 3 + 1)
    | _ => eulerW (n / 3 + 1)

private lemma eulerSeq_eq_mod (m : ℕ) :
    (m % 3 = 0 → eulerSeq m = eulerV (m / 3)) ∧
    (m % 3 = 1 → eulerSeq m = eulerW (m / 3)) ∧
    (m % 3 = 2 → eulerSeq m = eulerU (m / 3 + 1)) := by
  rcases m with _ | _ | n
  · simp [eulerSeq]
  · simp [eulerSeq]
  · simp only [eulerSeq]
    rcases hn : n % 3 with _ | _ | _ | k
    · exact ⟨fun h ↦ by omega, fun h ↦ by omega,
        fun _ ↦ by simp [show (n + 2) / 3 = n / 3 by omega]⟩
    · exact ⟨fun _ ↦ by simp [show (n + 2) / 3 = n / 3 + 1 by omega],
        fun h ↦ by omega, fun h ↦ by omega⟩
    · exact ⟨fun h ↦ by omega,
        fun _ ↦ by simp [show (n + 2) / 3 = n / 3 + 1 by omega], fun h ↦ by omega⟩
    · omega

private lemma eulerSeq_pos (m : ℕ) : 0 < eulerSeq m := by
  have hm := eulerSeq_eq_mod m
  by_cases h0 : m % 3 = 0
  · rw [hm.1 h0]; exact eulerV_pos _
  · by_cases h1 : m % 3 = 1
    · rw [hm.2.1 h1]; exact eulerW_pos _
    · have hlt : m % 3 < 3 := Nat.mod_lt m (by omega)
      rw [hm.2.2 (by omega)]; exact eulerU_pos _

/-- 1-indexed partial-quotient sequence `[0; 1, 2, 1, 1, 4, 1, 1, 6, …]` of `e - 2`. -/
def eulerDigits : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n % 3 = 1 then 2 * (n / 3 + 1) else 1

theorem eulerDigits_def (n : ℕ) :
    eulerDigits n =
      match n with | 0 => 0 | k + 1 => if k % 3 = 1 then 2 * (k / 3 + 1) else 1 := by
  cases n <;> rfl

@[simp, grind =] theorem eulerDigits_zero : eulerDigits 0 = 0 := by rfl

@[simp, grind =] theorem eulerDigits_succ (n : ℕ) :
    eulerDigits (n + 1) = if n % 3 = 1 then 2 * (n / 3 + 1) else 1 := by rfl

private lemma eulerSeq_rec (m : ℕ) :
    eulerSeq m = (eulerDigits (m + 1) : ℝ) * eulerSeq (m + 1) + eulerSeq (m + 2) := by
  have hm0 := eulerSeq_eq_mod m
  have hm1 := eulerSeq_eq_mod (m + 1)
  have hm2 := eulerSeq_eq_mod (m + 2)
  rcases Nat.lt_trichotomy (m % 3) 1 with _ | h1 | _
  · rw [hm0.1 (by omega), hm1.2.1 (by omega), hm2.2.2 (by omega),
      show (m + 1) / 3 = m / 3 by omega, show (m + 2) / 3 = m / 3 by omega, eulerDigits_succ]
    split_ifs
    · omega
    · simpa [one_mul] using eulerV_eq_add (m / 3)
  · rw [hm0.2.1 h1, hm1.2.2 (by omega), hm2.1 (by omega),
      show (m + 1) / 3 = m / 3 by omega, show (m + 2) / 3 = m / 3 + 1 by omega, eulerDigits_succ]
    split_ifs
    push_cast
    simpa [show (2 : ℝ) * ((m / 3 : ℕ) + 1) = 2 * ((m / 3 : ℕ) : ℝ) + 2 by ring] using
      eulerW_eq_add (m / 3)
  · have hlt : m % 3 < 3 := Nat.mod_lt m (by omega)
    rw [hm0.2.2 (by omega), hm1.1 (by omega), hm2.2.1 (by omega),
      show (m + 1) / 3 = m / 3 + 1 by omega, show (m + 2) / 3 = m / 3 + 1 by omega,
      eulerDigits_succ]
    split_ifs
    · omega
    · simpa [one_mul] using eulerU_eq_add (m / 3 + 1)

/-- **Euler's continued fraction for `e = exp 1`**:
`Real.exp 1 = [2; 1, 2, 1, 1, 4, 1, 1, 6, …]`. -/
theorem exp_one_eq_infEvalInt :
    Real.exp 1 = GenContFract.infEvalInt 2 eulerDigits := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ eulerDigits i := fun i hi ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; rw [eulerDigits_succ]; split_ifs <;> omega
  let r : ℕ → ℝ := fun m ↦ eulerSeq (m + 1) / eulerSeq m
  have hr_nn : ∀ m, 0 ≤ r m := fun m ↦ (div_pos (eulerSeq_pos _) (eulerSeq_pos _)).le
  have hr_rec : ∀ m, r m = GenContFract.gaussBranch (eulerDigits (m + 1) : ℝ) (r (m + 1)) := by
    intro m
    have hrec := eulerSeq_rec m
    have hm0 := (eulerSeq_pos m).ne'
    have hm1 := (eulerSeq_pos (m + 1)).ne'
    have hden_pos : 0 < (eulerDigits (m + 1) : ℝ) + eulerSeq (m + 2) / eulerSeq (m + 1) := by
      have ha1 : (1 : ℝ) ≤ eulerDigits (m + 1) := by exact_mod_cast ha (m + 1) (by omega)
      have hdiv : 0 < eulerSeq (m + 2) / eulerSeq (m + 1) :=
        div_pos (eulerSeq_pos _) (eulerSeq_pos _)
      linarith
    rw [GenContFract.gaussBranch_eq_inv]; dsimp [r]
    have hmul1 : (eulerSeq (m + 1) / eulerSeq m) *
        ((eulerDigits (m + 1) : ℝ) + eulerSeq (m + 2) / eulerSeq (m + 1)) = 1 := by
      field_simp [hm0, hm1]; linarith
    exact eq_inv_of_mul_eq_one_left hmul1
  have hr0 := eq_infEvalInt_zero_of_gaussBranch_rec ha hr_nn hr_rec
  have hr0_val : r 0 = Real.exp 1 - 2 := by simp [r, eulerSeq, eulerV_zero, eulerW_zero]
  rw [GenContFract.infEvalInt_eq_add 2 ha, ← hr0, hr0_val]; norm_num

/-- Irrationality of `Real.exp 1` derived from Euler's continued fraction. -/
theorem irrational_exp_one : Irrational (Real.exp 1) := by
  rw [exp_one_eq_infEvalInt]
  exact GenContFract.irrational_infEvalInt 2 fun i hi ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; rw [eulerDigits_succ]; split_ifs <;> omega

/-- Exact partial quotients of `Real.exp 1`:
`a_{k+1}(e) = if k % 3 = 1 then 2 * (k / 3 + 1) else 1`. -/
theorem partialQuotient_exp_one (k : ℕ) :
    (Real.exp 1).partialQuotient k = if k % 3 = 1 then 2 * (k / 3 + 1) else 1 := by
  rw [exp_one_eq_infEvalInt]
  have ha : ∀ i, 1 ≤ i → 1 ≤ eulerDigits i := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi; rw [eulerDigits_succ]; split_ifs <;> omega
  simpa [eulerDigits_succ] using partialQuotient_infEvalInt 2 ha k

/-- `Real.exp 1` satisfies `HasLinearPartialQuotientBound`. -/
theorem hasLinearPartialQuotientBound_exp_one : HasLinearPartialQuotientBound (Real.exp 1) := by
  rw [hasLinearPartialQuotientBound_iff]
  refine ⟨irrational_exp_one, 3, by norm_num, fun n ↦ ?_⟩
  rw [partialQuotient_exp_one n]
  split_ifs
  · exact_mod_cast (by have := Nat.div_le_self n 3; omega : 2 * (n / 3 + 1) < 3 * (n + 1))
  · exact_mod_cast (by omega : (1 : ℕ) < 3 * (n + 1))

/-- **Conjecture C3 holds unconditionally for Euler's number `e = exp 1`**. -/
theorem unreachableKhinchinSpeedAt_exp_one : UnreachableKhinchinSpeedAt (Real.exp 1) := by
  refine unreachableKhinchinSpeedAt_of_linear_growth_and_subseq
    hasLinearPartialQuotientBound_exp_one (d := 3) (by omega) 1 (c := 2) (by norm_num) fun j ↦ ?_
  rw [partialQuotient_exp_one (3 * j + 1)]
  split_ifs
  · rw [show (3 * j + 1) / 3 = j by omega]; push_cast; linarith
  · omega

/-- Theorem 5 of Lang (1995, p. 76): `Real.exp 1` satisfies `StrongKhinchinBoundedAwayAt`. -/
theorem strongKhinchinBoundedAwayAt_exp_one : StrongKhinchinBoundedAwayAt (Real.exp 1) :=
  unreachableKhinchinSpeedAt_exp_one.strongKhinchinBoundedAwayAt

/-- `Real.exp 1` satisfies `LangClassicalSpeedAt`. -/
theorem langClassicalSpeedAt_exp_one : LangClassicalSpeedAt (Real.exp 1) :=
  unreachableKhinchinSpeedAt_exp_one.langClassicalSpeedAt

/-- `Real.exp 1` satisfies `HasLinearPartialQuotientBound` yet does *not* satisfy
`HasBoundedArithmeticMeans`. -/
theorem not_hasBoundedArithmeticMeans_exp_one : ¬ HasBoundedArithmeticMeans (Real.exp 1) := by
  rw [hasBoundedArithmeticMeans_iff]
  rintro ⟨M, _, hM⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * M)
  let N : ℕ := 3 * (K + 1)
  have hlt := hM N (by omega)
  have hsub : ∑ j ∈ Finset.range (K + 1), ((Real.exp 1).partialQuotient (3 * j + 1) : ℝ) ≤
      ∑ i ∈ Finset.range N, ((Real.exp 1).partialQuotient i : ℝ) := by
    have hinj : ∀ j ∈ Finset.range (K + 1), 3 * j + 1 ∈ Finset.range N := fun j hj ↦ by
      rw [Finset.mem_range] at hj ⊢; omega
    calc ∑ j ∈ Finset.range (K + 1), ((Real.exp 1).partialQuotient (3 * j + 1) : ℝ)
        = ∑ i ∈ (Finset.range (K + 1)).image (fun j ↦ 3 * j + 1),
            ((Real.exp 1).partialQuotient i : ℝ) := by
          symm
          exact Finset.sum_image fun _ _ _ _ h ↦ by omega
      _ ≤ ∑ i ∈ Finset.range N, ((Real.exp 1).partialQuotient i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi; exact hinj j hj)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hsum_sub : ∑ j ∈ Finset.range (K + 1), ((Real.exp 1).partialQuotient (3 * j + 1) : ℝ) =
      ((K : ℝ) + 1) * ((K : ℝ) + 2) := by
    have htri : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hrw : ∑ j ∈ Finset.range (K + 1), ((Real.exp 1).partialQuotient (3 * j + 1) : ℝ) =
        ∑ j ∈ Finset.range (K + 1), (2 * ((j : ℝ) + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [partialQuotient_exp_one (3 * j + 1)]
        split_ifs
        · rw [show (3 * j + 1) / 3 = j by omega]; push_cast; ring
        · omega
    rw [hrw, ← Finset.mul_sum, htri (K + 1)]; push_cast; ring
  have hmean_ge : ((K : ℝ) + 2) / 3 ≤
      (∑ i ∈ Finset.range N, ((Real.exp 1).partialQuotient i : ℝ)) / (N : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 1 ≤ N))]
    have hN_cast : (N : ℝ) = 3 * ((K : ℝ) + 1) := by dsimp [N]; push_cast; ring
    rw [hN_cast]; linarith [hsub, hsum_sub]
  linarith

private lemma monotoneOn_div_log :
    MonotoneOn (fun u : ℝ ↦ u / Real.log u) (Ici (Real.exp 1)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1)) ?_ ?_ ?_
  · refine continuousOn_id.div (continuousOn_id.log fun u hu ↦ ?_) fun u hu ↦ ?_
    · exact ((Real.exp_pos 1).trans_le hu).ne'
    · have hlog : 1 ≤ Real.log u := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
      linarith
  · intro u hu
    have hu_mem : Real.exp 1 ≤ u := interior_subset hu
    have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu_mem
    have hlog_ge : 1 ≤ Real.log u := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu_mem
    exact ((differentiableAt_id).div (Real.differentiableAt_log hu_pos.ne')
      (by linarith)).differentiableWithinAt
  · intro u hu
    have hu_mem : Real.exp 1 ≤ u := interior_subset hu
    have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu_mem
    have hlog_ge : 1 ≤ Real.log u := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu_mem
    have hd : HasDerivAt (fun t : ℝ ↦ t / Real.log t)
        ((1 * Real.log u - u * u⁻¹) / (Real.log u) ^ 2) u :=
      (hasDerivAt_id u).div (Real.hasDerivAt_log hu_pos.ne') (by linarith)
    rw [hd.deriv, one_mul, mul_inv_cancel₀ hu_pos.ne']
    exact div_nonneg (by linarith) (sq_nonneg _)

private lemma factorial_mul_pow_le_factorial {m k : ℕ} (hmk : m ≤ k) :
    m ! * m ^ (k - m) ≤ k ! := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmk
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · simp
    · have hk : m ≤ k := Nat.lt_succ_iff.mp hlt
      rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ, ← mul_assoc, Nat.factorial_succ,
        mul_comm (k + 1)]
      exact Nat.mul_le_mul (ih hk) (by omega)

private lemma exp_one_two_pow_mul_factorial_le_den (j : ℕ) :
    2 ^ j * j ! ≤ ((Real.exp 1).convergent (3 * j)).den := by
  induction j with
  | zero => exact ((Real.exp 1).convergent 0).pos
  | succ j ih =>
    have hmul := irrational_exp_one.partialQuotient_mul_den_convergent_le (3 * j + 1)
    rw [partialQuotient_exp_one (3 * j + 1), ite_eq_left (by omega),
      show (3 * j + 1) / 3 = j by omega] at hmul
    have hm1 : ((Real.exp 1).convergent (3 * j)).den ≤
        ((Real.exp 1).convergent (3 * j + 1)).den :=
      Real.monotone_den_convergent (Real.exp 1) (by omega)
    have hm2 : ((Real.exp 1).convergent (3 * j + 2)).den ≤
        ((Real.exp 1).convergent (3 * (j + 1))).den :=
      Real.monotone_den_convergent (Real.exp 1) (by omega)
    calc 2 ^ (j + 1) * (j + 1)!
        = 2 * (j + 1) * (2 ^ j * j !) := by rw [pow_succ', Nat.factorial_succ]; ring
      _ ≤ 2 * (j + 1) * ((Real.exp 1).convergent (3 * j)).den := by gcongr
      _ ≤ 2 * (j + 1) * ((Real.exp 1).convergent (3 * j + 1)).den := by gcongr
      _ ≤ ((Real.exp 1).convergent (3 * j + 2)).den := hmul
      _ ≤ ((Real.exp 1).convergent (3 * (j + 1))).den := hm2

private lemma exp_one_den_le_pow (k : ℕ) :
    ((Real.exp 1).convergent k).den ≤ (k + 3) ^ k := by
  have hgen : ∀ n : ℕ, n ≤ k → ((Real.exp 1).convergent n).den ≤ (k + 3) ^ n := fun n hn ↦ by
    induction n with
    | zero =>
      have h0 : (((Real.exp 1).convergent 0).den : ℝ) = 1 := by
        rw [Real.den_convergent, GenContFract.zeroth_den_eq_one]
      have h0n : ((Real.exp 1).convergent 0).den = 1 := by exact_mod_cast h0
      rw [h0n, pow_zero]
    | succ n ih =>
      have hup := irrational_exp_one.den_convergent_succ_le_partialQuotient_add_one_mul n
      have hpq_le : (Real.exp 1).partialQuotient n + 1 ≤ k + 3 := by
        rw [partialQuotient_exp_one n]
        have hdiv : n / 3 ≤ n := Nat.div_le_self n 3
        split_ifs <;> omega
      calc ((Real.exp 1).convergent (n + 1)).den
          ≤ ((Real.exp 1).partialQuotient n + 1) * ((Real.exp 1).convergent n).den := hup
        _ ≤ (k + 3) * (k + 3) ^ n := Nat.mul_le_mul hpq_le (ih (by omega))
        _ = (k + 3) ^ (n + 1) := by rw [pow_succ']
  exact hgen k le_rfl

private lemma exp_one_den_log_bounds {k : ℕ} (hk : 36 ≤ k) :
    Real.exp (Real.exp 1) ≤ (((Real.exp 1).convergent k).den : ℝ) ∧
      ((k / 3 : ℕ) : ℝ) / 6 * Real.log ((k / 3 : ℕ) : ℝ) ≤
        Real.log (((Real.exp 1).convergent k).den : ℝ) ∧
      Real.log (((Real.exp 1).convergent k).den : ℝ) ≤ (k : ℝ) ^ 3 := by
  set j : ℕ := k / 3
  set h : ℕ := j / 2
  have hj12 : 12 ≤ j := by omega
  have hh6 : 6 ≤ h := by omega
  have hpow_le : h ^ h ≤ ((Real.exp 1).convergent k).den := by
    have h1 : h ^ h ≤ h ^ (j - h) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : h ^ (j - h) ≤ j ! := by
      have hfac := factorial_mul_pow_le_factorial (show h ≤ j by omega)
      have hpos : 1 ≤ h ! := Nat.factorial_pos h
      calc h ^ (j - h) ≤ h ! * h ^ (j - h) := Nat.le_mul_of_pos_left _ hpos
        _ ≤ j ! := hfac
    have h3 : j ! ≤ 2 ^ j * j ! := Nat.le_mul_of_pos_left _ (by positivity)
    have h4 : 2 ^ j * j ! ≤ ((Real.exp 1).convergent (3 * j)).den :=
      exp_one_two_pow_mul_factorial_le_den j
    have h5 : ((Real.exp 1).convergent (3 * j)).den ≤ ((Real.exp 1).convergent k).den :=
      Real.monotone_den_convergent (Real.exp 1) (by omega)
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hexp_le : Real.exp (Real.exp 1) ≤ (((Real.exp 1).convergent k).den : ℝ) := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr he3
    have h2 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by gcongr
    have h36 : (36 : ℕ) ≤ h ^ h := by
      calc 36 = 6 ^ 2 := by decide
        _ ≤ 6 ^ 6 := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ h ^ h :=
          (Nat.pow_le_pow_left hh6 _).trans (Nat.pow_le_pow_right (by omega) hh6)
    have h36r : (36 : ℝ) ≤ (((Real.exp 1).convergent k).den : ℝ) := by
      exact_mod_cast h36.trans hpow_le
    linarith [show (3 : ℝ) ^ (3 : ℕ) = 27 by norm_num]
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hlog_ge : (j : ℝ) / 6 * Real.log (j : ℝ) ≤
      Real.log (((Real.exp 1).convergent k).den : ℝ) := by
    have hj_hh_nat : j ≤ h ^ 2 := by
      have h_le : j ≤ 2 * h + 1 := by omega
      rw [sq]
      nlinarith
    have hj_hh : (j : ℝ) ≤ (h : ℝ) ^ 2 := by exact_mod_cast hj_hh_nat
    have hj_3h : (j : ℝ) ≤ 3 * (h : ℝ) := by exact_mod_cast (by omega : j ≤ 3 * h)
    have hlogj_2h : Real.log (j : ℝ) ≤ 2 * Real.log (h : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log hj_pos hj_hh
    have hlog_pow : (h : ℝ) * Real.log (h : ℝ) ≤
        Real.log (((Real.exp 1).convergent k).den : ℝ) := by
      simpa [Real.log_pow] using
        Real.log_le_log (by positivity : (0 : ℝ) < (h : ℝ) ^ h) (by exact_mod_cast hpow_le)
    have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j))
    have hmul_le : ((j : ℝ) / 3) * (Real.log (j : ℝ) / 2) ≤ (h : ℝ) * Real.log (h : ℝ) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) hh_pos.le
    linarith [show ((j : ℝ) / 3) * (Real.log (j : ℝ) / 2) =
      (j : ℝ) / 6 * Real.log (j : ℝ) by ring]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog_le : Real.log (((Real.exp 1).convergent k).den : ℝ) ≤ (k : ℝ) ^ 3 := by
    have hq_pos : (0 : ℝ) < ((Real.exp 1).convergent k).den :=
      Nat.cast_pos.mpr ((Real.exp 1).convergent k).pos
    have h1 : Real.log (((Real.exp 1).convergent k).den : ℝ) ≤
        Real.log (((k + 3 : ℕ) : ℝ) ^ k) :=
      Real.log_le_log hq_pos (by exact_mod_cast exp_one_den_le_pow k)
    have h2 : Real.log ((k : ℝ) + 3) ≤ (k : ℝ) ^ 2 := by
      have hl : Real.log ((k : ℝ) + 3) ≤ (k : ℝ) + 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 3)]
      have hk2_nat : k + 2 ≤ k ^ 2 := by rw [sq]; nlinarith
      have hk2 : (k : ℝ) + 2 ≤ (k : ℝ) ^ 2 := by exact_mod_cast hk2_nat
      exact hl.trans hk2
    calc Real.log (((Real.exp 1).convergent k).den : ℝ)
        ≤ (k : ℝ) * Real.log ((k : ℝ) + 3) := by simpa [Real.log_pow] using h1
      _ ≤ (k : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2 hk_pos.le
      _ = (k : ℝ) ^ 3 := by ring
  exact ⟨hexp_le, hlog_ge, hlog_le⟩

/-- **Adams' (1966) approximation-speed lower bound for `e = exp 1`**: for every rational
sequence `A n / B n → Real.exp 1` (`0 < B n`), there exists `c > 0` such that
`c ≤ |Real.exp 1 - A n / B n| * B n ^ 2 * (log (B n) / log (log (B n)))` eventually. -/
theorem adams_speed_lower_bound_exp_one :
    ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
      Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 (Real.exp 1)) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        c ≤ |Real.exp 1 - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 *
          (Real.log (B n : ℝ) / Real.log (Real.log (B n : ℝ))) := by
  intro A B hB hlim
  have hB_top : Tendsto B atTop atTop :=
    tendsto_den_atTop_of_irrational_tendsto_div irrational_exp_one hB hlim
  let δ : ℝ := (Finset.range 36).inf' ⟨0, Finset.mem_range.mpr (by decide)⟩
    fun k ↦ |Real.exp 1 - ((Real.exp 1).convergent k : ℝ)|
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ ↦
    abs_pos.mpr (sub_ne_zero.mpr (irrational_exp_one.ne_rat ((Real.exp 1).convergent k)))
  have hev_close : ∀ᶠ n in atTop, |Real.exp 1 - (A n : ℝ) / (B n : ℝ)| < δ := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim δ hδ)] with n hn
    simpa [Real.dist_eq, abs_sub_comm] using hn
  have hev_B : ∀ᶠ n in atTop, Real.exp (Real.exp 1) < (B n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hB_top).eventually_gt_atTop (Real.exp (Real.exp 1))
  refine ⟨1 / 108, by norm_num, ?_⟩
  filter_upwards [hev_close, hev_B] with n hclose hBn
  have hB_pos : (0 : ℝ) < B n := Nat.cast_pos.mpr (hB n)
  have hlogB_gt : Real.exp 1 < Real.log (B n : ℝ) := by rwa [Real.lt_log_iff_exp_lt hB_pos]
  have hloglogB_gt : 1 < Real.log (Real.log (B n : ℝ)) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hlogB_gt
  have hloglogB_pos : 0 < Real.log (Real.log (B n : ℝ)) := zero_lt_one.trans hloglogB_gt
  have hlog_div_ge1 : 1 ≤ Real.log (B n : ℝ) / Real.log (Real.log (B n : ℝ)) := by
    rw [one_le_div hloglogB_pos]
    have hlt := Real.log_le_sub_one_of_pos ((Real.exp_pos 1).trans hlogB_gt)
    linarith
  let r : ℚ := (A n : ℚ) / (B n : ℚ)
  have hr_cast : (r : ℝ) = (A n : ℝ) / (B n : ℝ) := by
    simp [r, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  have hr_den_le : r.den ≤ B n := by
    have hdvd : (r.den : ℤ) ∣ (B n : ℤ) := by
      dsimp [r]
      rw [← Int.cast_natCast (B n), Rat.intCast_div_eq_divInt]
      exact Rat.den_dvd (A n) (B n : ℤ)
    exact_mod_cast Int.le_of_dvd (Int.natCast_pos.mpr (hB n)) hdvd
  have hr_den_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  by_cases hleg : |Real.exp 1 - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2)
  · obtain ⟨k, hk_eq⟩ := Real.exists_rat_eq_convergent hleg
    have hk_ge : 36 ≤ k := by
      by_contra hk_lt
      have hδ_le : δ ≤ |Real.exp 1 - ((Real.exp 1).convergent k : ℝ)| :=
        Finset.inf'_le (f := fun j ↦ |Real.exp 1 - ((Real.exp 1).convergent j : ℝ)|)
          (Finset.mem_range.mpr (Nat.lt_of_not_le hk_lt))
      rw [← hr_cast, hk_eq] at hclose; linarith
    obtain ⟨hqk_exp, hlog_ge, hlog_le⟩ := exp_one_den_log_bounds hk_ge
    set qk := ((Real.exp 1).convergent k).den
    set j := k / 3
    have hj12 : 12 ≤ j := by omega
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hlogj_pos : 0 < Real.log (j : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < j))
    have hqk_pos : (0 : ℝ) < qk := Nat.cast_pos.mpr ((Real.exp 1).convergent k).pos
    have hqk_le_B : (qk : ℝ) ≤ B n := by
      dsimp [qk]; rw [← hk_eq]; exact_mod_cast hr_den_le
    have hlog_qk_exp : Real.exp 1 ≤ Real.log (qk : ℝ) := by rwa [Real.le_log_iff_exp_le hqk_pos]
    have hlog_qk_le_B : Real.log (qk : ℝ) ≤ Real.log (B n : ℝ) := Real.log_le_log hqk_pos hqk_le_B
    have hmono_log : Real.log (qk : ℝ) / Real.log (Real.log (qk : ℝ)) ≤
        Real.log (B n : ℝ) / Real.log (Real.log (B n : ℝ)) :=
      monotoneOn_div_log hlog_qk_exp hlogB_gt.le hlog_qk_le_B
    have hk_j2_nat : k ≤ j ^ 2 := by
      have h_le : k ≤ 3 * j + 2 := by omega
      rw [sq]
      nlinarith
    have hk_j2 : (k : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast hk_j2_nat
    have hlog_log_ub : Real.log (Real.log (qk : ℝ)) ≤ 6 * Real.log (j : ℝ) := by
      have h1 : Real.log (Real.log (qk : ℝ)) ≤ Real.log ((k : ℝ) ^ 3) :=
        Real.log_le_log ((Real.exp_pos 1).trans_le hlog_qk_exp) hlog_le
      have h2 : Real.log (k : ℝ) ≤ 2 * Real.log (j : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity : (0 : ℝ) < k) hk_j2
      have h3 : Real.log ((k : ℝ) ^ 3) = 3 * Real.log (k : ℝ) := by simp
      linarith
    have hlog_log_pos : 0 < Real.log (Real.log (qk : ℝ)) := by
      have h1 : 1 ≤ Real.log (Real.log (qk : ℝ)) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlog_qk_exp
      linarith
    have hratio_ge : (j : ℝ) / 36 ≤ Real.log (qk : ℝ) / Real.log (Real.log (qk : ℝ)) := by
      rw [le_div_iff₀ hlog_log_pos]
      calc (j : ℝ) / 36 * Real.log (Real.log (qk : ℝ))
          ≤ (j : ℝ) / 36 * (6 * Real.log (j : ℝ)) := by gcongr
        _ = (j : ℝ) / 6 * Real.log (j : ℝ) := by ring
        _ ≤ Real.log (qk : ℝ) := hlog_ge
    have hpq_ub : ((Real.exp 1).partialQuotient k : ℝ) + 2 ≤ 3 * (j : ℝ) := by
      rw [partialQuotient_exp_one k]
      have hj_def : j = k / 3 := rfl
      have hk_div : 3 * j ≤ k := Nat.mul_div_le k 3
      split_ifs <;> exact_mod_cast (by omega)
    have hdiv_ge : (1 : ℝ) / 108 ≤
        (Real.log (qk : ℝ) / Real.log (Real.log (qk : ℝ))) /
          (((Real.exp 1).partialQuotient k : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc ((Real.exp 1).partialQuotient k : ℝ) + 2 ≤ 3 * (j : ℝ) := hpq_ub
        _ = 108 * ((j : ℝ) / 36) := by ring
        _ ≤ 108 * (Real.log (qk : ℝ) / Real.log (Real.log (qk : ℝ))) := by gcongr
        _ = (Real.log (qk : ℝ) / Real.log (Real.log (qk : ℝ))) * 108 := by ring
    have hconv_lb :=
      irrational_exp_one.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent k
    have hsq_lb : 1 / (((Real.exp 1).partialQuotient k : ℝ) + 2) ≤
        |Real.exp 1 - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 := by
      have ha2_pos : (0 : ℝ) < ((Real.exp 1).partialQuotient k : ℝ) + 2 := by positivity
      have h1 : 1 / (((Real.exp 1).partialQuotient k : ℝ) + 2) <
          |Real.exp 1 - ((Real.exp 1).convergent k : ℝ)| * (qk : ℝ) ^ 2 :=
        calc 1 / (((Real.exp 1).partialQuotient k : ℝ) + 2)
            = (1 / ((((Real.exp 1).partialQuotient k : ℝ) + 2) * (qk : ℝ) ^ 2)) * (qk : ℝ) ^ 2 :=
              by field_simp [ha2_pos.ne', hqk_pos.ne']
          _ < |Real.exp 1 - ((Real.exp 1).convergent k : ℝ)| * (qk : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right hconv_lb (by positivity)
      dsimp [qk] at h1
      rw [← hk_eq, hr_cast] at h1
      have hsq : (r.den : ℝ) ^ 2 ≤ (B n : ℝ) ^ 2 := pow_le_pow_left₀ hr_den_pos.le
        (by exact_mod_cast hr_den_le) 2
      exact h1.le.trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
    calc (1 : ℝ) / 108
        ≤ (Real.log (qk : ℝ) / Real.log (Real.log (qk : ℝ))) /
            (((Real.exp 1).partialQuotient k : ℝ) + 2) := hdiv_ge
      _ = 1 / (((Real.exp 1).partialQuotient k : ℝ) + 2) *
            (Real.log (qk : ℝ) / Real.log (Real.log (qk : ℝ))) := by ring
      _ ≤ (|Real.exp 1 - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2) *
            (Real.log (B n : ℝ) / Real.log (Real.log (B n : ℝ))) :=
          mul_le_mul hsq_lb hmono_log (div_nonneg ((Real.exp_pos 1).trans_le hlog_qk_exp).le
            hlog_log_pos.le) (by positivity)
  · have hfar : 1 / (2 * (r.den : ℝ) ^ 2) ≤ |Real.exp 1 - (r : ℝ)| := le_of_not_gt hleg
    have hsq : (r.den : ℝ) ^ 2 ≤ (B n : ℝ) ^ 2 := pow_le_pow_left₀ hr_den_pos.le
      (by exact_mod_cast hr_den_le) 2
    have hfarB : (1 : ℝ) / 2 ≤ |Real.exp 1 - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 := by
      have h1 : 1 / (2 * (B n : ℝ) ^ 2) ≤ |Real.exp 1 - (A n : ℝ) / (B n : ℝ)| := by
        rw [← hr_cast]; exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hfar
      calc (1 : ℝ) / 2 = (1 / (2 * (B n : ℝ) ^ 2)) * (B n : ℝ) ^ 2 := by field_simp [hB_pos.ne']
        _ ≤ |Real.exp 1 - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 := by gcongr
    calc (1 : ℝ) / 108 ≤ 1 / 2 := by norm_num
      _ = 1 / 2 * 1 := by ring
      _ ≤ (|Real.exp 1 - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2) *
            (Real.log (B n : ℝ) / Real.log (Real.log (B n : ℝ))) :=
          mul_le_mul hfarB hlog_div_ge1 zero_le_one (by positivity)

/-- **Sharpness of Adams' (1966) speed for `e = exp 1`**: along the convergent subsequence
`k = 3 * j + 1`, `|Real.exp 1 - e.convergent k| * q_k ^ 2 * (log q_k / log (log q_k))` is
eventually bounded above by `8`. -/
theorem adams_speed_sharpness_exp_one :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      |Real.exp 1 - ((Real.exp 1).convergent (3 * j + 1) : ℝ)| *
          (((Real.exp 1).convergent (3 * j + 1)).den : ℝ) ^ 2 *
          (Real.log (((Real.exp 1).convergent (3 * j + 1)).den : ℝ) /
            Real.log (Real.log (((Real.exp 1).convergent (3 * j + 1)).den : ℝ))) ≤ C := by
  refine ⟨8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 36] with j hj
  set k : ℕ := 3 * j + 1
  set q : ℕ := ((Real.exp 1).convergent k).den
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr ((Real.exp 1).convergent k).pos
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
  have herr := irrational_exp_one.abs_sub_convergent_le_one_div_partialQuotient_mul_sq k
  have hpq : (Real.exp 1).partialQuotient k = 2 * (j + 1) := by
    rw [partialQuotient_exp_one k, ite_eq_left (by omega), show k / 3 = j by omega]
  have hsq_ub : |Real.exp 1 - ((Real.exp 1).convergent k : ℝ)| * (q : ℝ) ^ 2 ≤
      1 / (2 * ((j : ℝ) + 1)) := by
    rw [hpq] at herr
    calc |Real.exp 1 - ((Real.exp 1).convergent k : ℝ)| * (q : ℝ) ^ 2
        ≤ (1 / ((2 * (j + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2)) * (q : ℝ) ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right herr (sq_nonneg _)
      _ = 1 / (2 * ((j : ℝ) + 1)) := by push_cast; field_simp [hq_pos.ne']
  have hq_ub : (q : ℝ) ≤ (4 * (j : ℝ)) ^ (4 * j) := by
    have hk_le : k + 3 ≤ 4 * j := by omega
    have hk_exp : k ≤ 4 * j := by omega
    have h1 : q ≤ (k + 3) ^ k := exp_one_den_le_pow k
    have h2 : (k + 3) ^ k ≤ (4 * j) ^ (4 * j) :=
      (Nat.pow_le_pow_left hk_le k).trans (Nat.pow_le_pow_right (by omega) hk_exp)
    exact_mod_cast h1.trans h2
  have hlog_ub : Real.log (q : ℝ) ≤ 8 * (j : ℝ) * Real.log (j : ℝ) := by
    have h1 : Real.log (q : ℝ) ≤ Real.log ((4 * (j : ℝ)) ^ (4 * j)) :=
      Real.log_le_log hq_pos hq_ub
    have h4j_j2_nat : 4 * j ≤ j ^ 2 := by rw [sq]; nlinarith
    have h4j_j2 : 4 * (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast h4j_j2_nat
    have h2 : Real.log (4 * (j : ℝ)) ≤ 2 * Real.log (j : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity : (0 : ℝ) < 4 * j) h4j_j2
    calc Real.log (q : ℝ)
        ≤ (4 * (j : ℝ)) * Real.log (4 * (j : ℝ)) := by simpa [Real.log_pow] using h1
      _ ≤ (4 * (j : ℝ)) * (2 * Real.log (j : ℝ)) := by gcongr
      _ = 8 * (j : ℝ) * Real.log (j : ℝ) := by ring
  have hk36 : 36 ≤ 3 * j := by omega
  have hlog_ge_block : (j : ℝ) / 6 ≤ Real.log (q : ℝ) := by
    obtain ⟨_, hlog_3j, _⟩ := exp_one_den_log_bounds hk36
    rw [show 3 * j / 3 = j by omega] at hlog_3j
    have hq_mono : (((Real.exp 1).convergent (3 * j)).den : ℝ) ≤ q := by
      exact_mod_cast Real.monotone_den_convergent (Real.exp 1) (by omega : 3 * j ≤ k)
    have hq3j_pos : (0 : ℝ) < ((Real.exp 1).convergent (3 * j)).den :=
      Nat.cast_pos.mpr ((Real.exp 1).convergent (3 * j)).pos
    have hj_exp : Real.exp 1 ≤ (j : ℝ) := by
      have hj36 : (36 : ℝ) ≤ j := by exact_mod_cast hj
      linarith [Real.exp_one_lt_d9]
    have hlogj_ge1 : 1 ≤ Real.log (j : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hj_exp
    calc (j : ℝ) / 6 = (j : ℝ) / 6 * 1 := by ring
      _ ≤ (j : ℝ) / 6 * Real.log (j : ℝ) := by gcongr
      _ ≤ Real.log (((Real.exp 1).convergent (3 * j)).den : ℝ) := hlog_3j
      _ ≤ Real.log (q : ℝ) := Real.log_le_log hq3j_pos hq_mono
  have hlog_log_lb : Real.log (j : ℝ) / 2 ≤ Real.log (Real.log (q : ℝ)) := by
    have hj6_pos : 0 < (j : ℝ) / 6 := by positivity
    have h1 : Real.log ((j : ℝ) / 6) ≤ Real.log (Real.log (q : ℝ)) :=
      Real.log_le_log hj6_pos hlog_ge_block
    have h36j_nat : 36 * j ≤ j ^ 2 := by rw [sq]; nlinarith
    have h36j : (36 : ℝ) * (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast h36j_nat
    have hj_sq : (j : ℝ) ≤ ((j : ℝ) / 6) ^ 2 := by linarith
    have h2 : Real.log (j : ℝ) ≤ 2 * Real.log ((j : ℝ) / 6) := by
      simpa [Real.log_pow] using Real.log_le_log hj_pos hj_sq
    linarith
  have hlog_ratio : Real.log (q : ℝ) / Real.log (Real.log (q : ℝ)) ≤ 16 * (j : ℝ) := by
    have hden_pos : 0 < Real.log (Real.log (q : ℝ)) := by linarith
    calc Real.log (q : ℝ) / Real.log (Real.log (q : ℝ))
        ≤ (8 * (j : ℝ) * Real.log (j : ℝ)) / (Real.log (j : ℝ) / 2) :=
          div_le_div₀ (by positivity) hlog_ub (by positivity) hlog_log_lb
      _ = 16 * (j : ℝ) := by field_simp [hlogj_pos.ne']; norm_num
  calc |Real.exp 1 - ((Real.exp 1).convergent k : ℝ)| * (q : ℝ) ^ 2 *
        (Real.log (q : ℝ) / Real.log (Real.log (q : ℝ)))
      ≤ (1 / (2 * ((j : ℝ) + 1))) * (16 * (j : ℝ)) := by
        refine mul_le_mul hsq_ub hlog_ratio ?_ (by positivity)
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast ((Real.exp 1).convergent k).pos))
          (by linarith)
    _ = 8 * ((j : ℝ) / ((j : ℝ) + 1)) := by
        field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]; ring
    _ ≤ 8 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
    _ = 8 := by ring

/-! ### 3. Separation and Domain-Authentic Witnesses -/

/-- Witness showing that `HasLinearPartialQuotientBound` (`b_n < K * n`) does *not* imply
bounded arithmetic means `HasBoundedArithmeticMeans`. -/
theorem exists_hasLinearPartialQuotientBound_not_hasBoundedArithmeticMeans :
    ∃ a : ℝ, HasLinearPartialQuotientBound a ∧ ¬ HasBoundedArithmeticMeans a :=
  ⟨Real.tanh 1,
    by simpa using hasLinearPartialQuotientBound_tanh_one_div (m := 1) le_rfl,
    by simpa using not_hasBoundedArithmeticMeans_tanh_one_div (m := 1) le_rfl⟩

/-- Comprehensive witness at `tanh 1`: satisfies `UnreachableKhinchinSpeedAt`,
`StrongKhinchinBoundedAwayAt`, `LangClassicalSpeedAt`, `HasLinearPartialQuotientBound`,
fails Lévy's uniform error bound, and has unbounded partial-quotient arithmetic means. -/
theorem tanh_one_approximationSpeed_witness :
    UnreachableKhinchinSpeedAt (Real.tanh 1) ∧ StrongKhinchinBoundedAwayAt (Real.tanh 1) ∧
      LangClassicalSpeedAt (Real.tanh 1) ∧ HasLinearPartialQuotientBound (Real.tanh 1) ∧
      ¬ HasBoundedArithmeticMeans (Real.tanh 1) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
        |empiricalPrefixProb (Real.tanh 1) n s - Real.logb 2 (1 + s)| ≤
          C * (0.7 : ℝ) ^ (n + 1) := by
  have htanh : Real.tanh 1 = Real.tanh (1 / (1 : ℕ)) := by norm_num
  rw [htanh]
  exact ⟨unreachableKhinchinSpeedAt_tanh_one_div le_rfl,
    (unreachableKhinchinSpeedAt_tanh_one_div le_rfl).strongKhinchinBoundedAwayAt,
    (unreachableKhinchinSpeedAt_tanh_one_div le_rfl).langClassicalSpeedAt,
    hasLinearPartialQuotientBound_tanh_one_div le_rfl,
    not_hasBoundedArithmeticMeans_tanh_one_div le_rfl,
    not_levy_error_bound_empirical_of_hasLinearPartialQuotientBound
      (hasLinearPartialQuotientBound_tanh_one_div le_rfl)⟩

/-- Comprehensive witness at `e = exp 1`: satisfies `UnreachableKhinchinSpeedAt`,
`StrongKhinchinBoundedAwayAt`, `LangClassicalSpeedAt`, `HasLinearPartialQuotientBound`,
fails Lévy's uniform error bound, and has unbounded partial-quotient arithmetic means. -/
theorem exp_one_approximationSpeed_witness :
    UnreachableKhinchinSpeedAt (Real.exp 1) ∧ StrongKhinchinBoundedAwayAt (Real.exp 1) ∧
      LangClassicalSpeedAt (Real.exp 1) ∧ HasLinearPartialQuotientBound (Real.exp 1) ∧
      ¬ HasBoundedArithmeticMeans (Real.exp 1) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
        |empiricalPrefixProb (Real.exp 1) n s - Real.logb 2 (1 + s)| ≤
          C * (0.7 : ℝ) ^ (n + 1) :=
  ⟨unreachableKhinchinSpeedAt_exp_one, strongKhinchinBoundedAwayAt_exp_one,
    langClassicalSpeedAt_exp_one, hasLinearPartialQuotientBound_exp_one,
    not_hasBoundedArithmeticMeans_exp_one,
    not_levy_error_bound_empirical_of_hasLinearPartialQuotientBound
      hasLinearPartialQuotientBound_exp_one⟩

end Papers.arxiv_2208_14359
