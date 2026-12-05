module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, "A note on class number of
   certain real cyclotomic field", arXiv:2205.07016 (v1), https://arxiv.org/abs/2205.07016.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07016.ContinuedFractionFamily
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import Papers.arxiv_2205_07016.HilbertClassFieldLift
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import Mathlib.Tactic

/-!
# Diophantine Non-Solvability and Sound Class-Number Criteria

Formalization in Lean with standard Lean axioms of Sections 3 and 4 of Om Prakash,
*"A note on the class number of certain real cyclotomic fields"* (`arXiv:2205.07016v1`):

- **Section 3 (Diophantine non-solvability, `Lemma \ref{l1}`)**: polynomial cancellation
  identities `(1 + F.p n)^2 - q^2 d(n) = 2(F.p n + 1)` and
  `(F.p n - 1)^2 - q^2 d(n) = -2(F.p n - 1)`, the structural prime-`d(n)` obstruction
  theorems `p_sub_one_le_q_sq_of_prime_d` and `not_q_sq_mul_prime_lt_of_prime_d`, the sharp
  conditional criterion `no_norm_pm_of_lt` (guarding `0 ≤ x₀` via `|x₀|` in Case 2 so squaring
  is sound), `no_norm_pm_prime_of_lt`, and the asymptotic prime consequence
  `eventually_no_norm_pm_prime`.
- **Section 4 (Non-principality and class-number lower bounds)**: prime-splitting criterion
  `one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one` (valid for every prime `p` with
  `legendreSym p d = 1`), the family specializations
  `one_lt_classNumber_quadraticAlgebra_family_of_lt` and
  `eventually_one_lt_classNumber_quadraticAlgebra_family`, the real cyclotomic lower bounds
  `one_lt_classNumber_realCyclotomic_of_prime_d` (prime `d`, using explicit Diophantine
  non-solvability), `one_lt_classNumber_realCyclotomic_of_two_pow_lt` (squarefree `d` with
  `2^(ω(d) - 1) < h(ℚ(√d))`), and `one_lt_classNumber_realCyclotomic_of_pow_lt` (direct
  power-bound criterion `q^2 * p^(2^(ω(d) - 1)) < 2(p(n) - 1)` for odd prime `p`), together
  with joint non-vacuity `diophantine_repairs_nonempty`.
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

open IsDedekindDomain NumberField QuadraticAlgebra
open scoped NumberField

/-! ### Section 3: Polynomial Cancellation Identities and Diophantine Non-Solvability -/

/-- Polynomial cancellation identity for `(1 + F.p n) ^ 2 - (F.q : ℤ) ^ 2 * (F.d n : ℤ)` for
`1 ≤ n`: the Pell relation `(F.p n) ^ 2 - (F.d n : ℤ) * (F.q : ℤ) ^ 2 = 1` reduces the
difference to `2 * (F.p n + 1)`. -/
theorem one_add_p_sq_sub_q_sq_mul_d (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    (1 + F.p n) ^ 2 - (F.q : ℤ) ^ 2 * (F.d n : ℤ) = 2 * (F.p n + 1) := by
  linear_combination F.pell_eq hn

/-- Polynomial cancellation identity for `(F.p n - 1) ^ 2 - (F.q : ℤ) ^ 2 * (F.d n : ℤ)` for
`1 ≤ n`: the Pell relation `(F.p n) ^ 2 - (F.d n : ℤ) * (F.q : ℤ) ^ 2 = 1` reduces the
difference to `-2 * (F.p n - 1)`. -/
theorem p_sub_one_sq_sub_q_sq_mul_d (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    (F.p n - 1) ^ 2 - (F.q : ℤ) ^ 2 * (F.d n : ℤ) = -2 * (F.p n - 1) := by
  linear_combination F.pell_eq hn

private lemma two_le_p (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) : 2 ≤ F.p n := by
  have hq := F.q_pos
  have hz := F.z_pos hn
  have hR := F.R_pos
  have hp_def : F.p n = (F.q : ℤ) * (F.z n : ℤ) + F.R := rfl
  nlinarith

/-- **Structural Pell obstruction for prime `d(n)`.** Whenever `F.d n` is prime (`n ≥ 1`),
`F.d n` divides `F.p n - 1` or `F.p n + 1` in `(F.p n)^2 - 1 = d(n) q^2`, forcing
`F.p n - 1 ≤ q^2` and hence `n = 1`. -/
theorem p_sub_one_le_q_sq_of_prime_d (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    (hd_prime : (F.d n).Prime) :
    n = 1 ∧ F.p n - 1 ≤ (F.q : ℤ) ^ 2 := by
  have hp_ge : 2 ≤ F.p n := two_le_p F hn
  have hd_pos : (0 : ℤ) < (F.d n : ℤ) := by exact_mod_cast hd_prime.pos
  have hfac : (F.p n - 1) * (F.p n + 1) = (F.d n : ℤ) * (F.q : ℤ) ^ 2 := by
    linear_combination F.pell_eq hn
  have hd_int : Prime (F.d n : ℤ) := Nat.prime_iff_prime_int.mp hd_prime
  have hdvd : (F.d n : ℤ) ∣ (F.p n - 1) * (F.p n + 1) :=
    ⟨(F.q : ℤ) ^ 2, hfac⟩
  have hle : F.p n - 1 ≤ (F.q : ℤ) ^ 2 := by
    rcases hd_int.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hq2 : (F.q : ℤ) ^ 2 = k * (F.p n + 1) := by
        apply mul_left_cancel₀ hd_pos.ne'
        calc (F.d n : ℤ) * (F.q : ℤ) ^ 2
            = (F.p n - 1) * (F.p n + 1) := hfac.symm
          _ = ((F.d n : ℤ) * k) * (F.p n + 1) := by rw [hk]
          _ = (F.d n : ℤ) * (k * (F.p n + 1)) := by ring
      have hk_pos : 1 ≤ k := by nlinarith
      nlinarith
    · have hq2 : (F.q : ℤ) ^ 2 = (F.p n - 1) * k := by
        apply mul_left_cancel₀ hd_pos.ne'
        calc (F.d n : ℤ) * (F.q : ℤ) ^ 2
            = (F.p n - 1) * (F.p n + 1) := hfac.symm
          _ = (F.p n - 1) * ((F.d n : ℤ) * k) := by rw [hk]
          _ = (F.d n : ℤ) * ((F.p n - 1) * k) := by ring
      have hk_pos : 1 ≤ k := by nlinarith
      nlinarith
  refine ⟨?_, hle⟩
  by_contra! hne
  have hn2 : 2 ≤ n := by omega
  have hp_diff : F.p n - F.p 1 = 2 * (F.q : ℤ) ^ 2 * ((n : ℤ) - 1) := by
    rw [F.p_linear hn, F.p_linear le_rfl]
    ring
  have hp1 : 2 ≤ F.p 1 := two_le_p F le_rfl
  have hq1 : (1 : ℤ) ≤ (F.q : ℤ) ^ 2 := by
    have hq := F.q_pos
    nlinarith
  have hnZ : (1 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hmul : (F.q : ℤ) ^ 2 * 1 ≤ (F.q : ℤ) ^ 2 * ((n : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left hnZ (sq_nonneg _)
  linarith

/-- **Prime-`d(n)` obstruction to `q^2 * p < 2 * (p(n) - 1)`.** When `F.d n` is prime (`n ≥ 1`),
the Diophantine inequality `q^2 * p < 2 * (p(n) - 1)` cannot hold for any `p ≥ 2`. -/
theorem not_q_sq_mul_prime_lt_of_prime_d (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    (hd_prime : (F.d n).Prime) {p : ℕ} (hp : 2 ≤ p) :
    ¬ ((F.q : ℤ) ^ 2 * (p : ℤ) < 2 * (F.p n - 1)) := by
  have hle := (p_sub_one_le_q_sq_of_prime_d F hn hd_prime).2
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hmul : (F.q : ℤ) ^ 2 * 2 ≤ (F.q : ℤ) ^ 2 * (p : ℤ) :=
    mul_le_mul_of_nonneg_left hpZ (sq_nonneg _)
  linarith

private lemma y_ne_zero_of_sq_sub_eq {d p s x y : ℤ} (hp_nsq : ¬ IsSquare p) (hp_pos : 0 < p)
    (hs : s = 1 ∨ s = -1) (h : x ^ 2 - d * y ^ 2 = s * p) : y ≠ 0 := by
  rintro rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h
  rcases hs with rfl | rfl
  · exact hp_nsq ⟨x, by simpa [sq] using h.symm⟩
  · have : 0 ≤ x ^ 2 := sq_nonneg x
    omega

private lemma two_mul_p_sub_one_mul_sq_le (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    {M s x0 y0 : ℤ} (hM : 0 ≤ M) (hs : s = 1 ∨ s = -1)
    (hx0_nn : 0 ≤ x0) (hy0_ge : 1 ≤ y0)
    (heq0 : x0 ^ 2 - (F.d n : ℤ) * y0 ^ 2 = s * M)
    (hy0_le_abs : y0 ≤ |x0 * (F.q : ℤ) - F.p n * y0|) :
    2 * (F.p n - 1) * y0 ^ 2 ≤ (F.q : ℤ) ^ 2 * M := by
  set y' : ℤ := x0 * (F.q : ℤ) - F.p n * y0
  have hp_ge2 : 2 ≤ F.p n := two_le_p F hn
  have hq_nn : (0 : ℤ) ≤ (F.q : ℤ) := Nat.cast_nonneg _
  have hQ2M_nn : 0 ≤ (F.q : ℤ) ^ 2 * M := by positivity
  rcases le_or_gt 0 y' with hy' | hy'
  · rw [abs_of_nonneg hy'] at hy0_le_abs
    have hlin : (1 + F.p n) * y0 ≤ x0 * (F.q : ℤ) := by
      dsimp [y'] at hy0_le_abs
      linarith
    have hLHS_nn : 0 ≤ (1 + F.p n) * y0 := by nlinarith
    have hsq : ((1 + F.p n) * y0) ^ 2 ≤ (x0 * (F.q : ℤ)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self hLHS_nn hlin
    have hsub : ((1 + F.p n) ^ 2 - (F.q : ℤ) ^ 2 * (F.d n : ℤ)) * y0 ^ 2 ≤
        (F.q : ℤ) ^ 2 * s * M := by
      calc ((1 + F.p n) ^ 2 - (F.q : ℤ) ^ 2 * (F.d n : ℤ)) * y0 ^ 2
          = ((1 + F.p n) * y0) ^ 2 - ((F.d n : ℤ) * y0 ^ 2) * (F.q : ℤ) ^ 2 := by ring
        _ ≤ (x0 * (F.q : ℤ)) ^ 2 - ((F.d n : ℤ) * y0 ^ 2) * (F.q : ℤ) ^ 2 := by linarith
        _ = (F.q : ℤ) ^ 2 * (x0 ^ 2 - (F.d n : ℤ) * y0 ^ 2) := by ring
        _ = (F.q : ℤ) ^ 2 * s * M := by rw [heq0]; ring
    rw [one_add_p_sq_sub_q_sq_mul_d F hn] at hsub
    have hs_le : (F.q : ℤ) ^ 2 * s * M ≤ (F.q : ℤ) ^ 2 * M := by
      rcases hs with rfl | rfl
      · rw [mul_one]
      · have heq : (F.q : ℤ) ^ 2 * (-1) * M = -((F.q : ℤ) ^ 2 * M) := by ring
        rw [heq]
        linarith
    have hy0_sq_nn : 0 ≤ y0 ^ 2 := sq_nonneg y0
    nlinarith
  · rw [abs_of_neg hy'] at hy0_le_abs
    have hlin : x0 * (F.q : ℤ) ≤ (F.p n - 1) * y0 := by
      dsimp [y'] at hy0_le_abs
      linarith
    have hLHS_nn : 0 ≤ x0 * (F.q : ℤ) := mul_nonneg hx0_nn hq_nn
    have hsq : (x0 * (F.q : ℤ)) ^ 2 ≤ ((F.p n - 1) * y0) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self hLHS_nn hlin
    have hsub : (F.q : ℤ) ^ 2 * s * M ≤
        ((F.p n - 1) ^ 2 - (F.q : ℤ) ^ 2 * (F.d n : ℤ)) * y0 ^ 2 := by
      calc (F.q : ℤ) ^ 2 * s * M
          = (F.q : ℤ) ^ 2 * (x0 ^ 2 - (F.d n : ℤ) * y0 ^ 2) := by rw [heq0]; ring
        _ = (x0 * (F.q : ℤ)) ^ 2 - ((F.d n : ℤ) * y0 ^ 2) * (F.q : ℤ) ^ 2 := by ring
        _ ≤ ((F.p n - 1) * y0) ^ 2 - ((F.d n : ℤ) * y0 ^ 2) * (F.q : ℤ) ^ 2 := by linarith
        _ = ((F.p n - 1) ^ 2 - (F.q : ℤ) ^ 2 * (F.d n : ℤ)) * y0 ^ 2 := by ring
    rw [p_sub_one_sq_sub_q_sq_mul_d F hn] at hsub
    have hs_le : -(F.q : ℤ) ^ 2 * s * M ≤ (F.q : ℤ) ^ 2 * M := by
      rcases hs with rfl | rfl
      · have heq : -(F.q : ℤ) ^ 2 * 1 * M = -((F.q : ℤ) ^ 2 * M) := by ring
        rw [heq]
        linarith
      · have heq : -(F.q : ℤ) ^ 2 * (-1) * M = (F.q : ℤ) ^ 2 * M := by ring
        rw [heq]
    linarith

private lemma exists_min_norm_pm_bound (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    {p : ℕ} (hp_nsq : ¬ IsSquare p) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsol : ∃ x y : ℤ, x ^ 2 - (F.d n : ℤ) * y ^ 2 = s * (p : ℤ)) :
    ∃ x0 y0 : ℤ, 0 ≤ x0 ∧ 1 ≤ y0 ∧
      x0 ^ 2 - (F.d n : ℤ) * y0 ^ 2 = s * (p : ℤ) ∧
      2 * (F.p n - 1) * y0 ^ 2 ≤ (F.q : ℤ) ^ 2 * (p : ℤ) := by
  classical
  obtain ⟨x, y, hxy⟩ := hsol
  have hp_pos_nat : 0 < p := Nat.pos_of_ne_zero fun h ↦ hp_nsq ⟨0, by simp [h]⟩
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos_nat
  have hp_nsq_int : ¬ IsSquare (p : ℤ) := by
    rintro ⟨u, hu⟩
    refine hp_nsq ⟨u.natAbs, ?_⟩
    have hZ : (u.natAbs : ℤ) * u.natAbs = (p : ℤ) := by
      calc (u.natAbs : ℤ) * u.natAbs = |u| * |u| := by simp
        _ = u ^ 2 := by rw [← sq, sq_abs]
        _ = u * u := sq u
        _ = (p : ℤ) := hu.symm
    exact_mod_cast hZ.symm
  have hy_ne : y ≠ 0 := y_ne_zero_of_sq_sub_eq hp_nsq_int hp_pos hs hxy
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ x₁ : ℤ,
      x₁ ^ 2 - (F.d n : ℤ) * (k : ℤ) ^ 2 = s * (p : ℤ) :=
    ⟨y.natAbs, Int.natAbs_pos.mpr hy_ne, x, by simpa [sq_abs] using hxy⟩
  set y0_nat : ℕ := Nat.find hex
  have hy0_spec := Nat.find_spec hex
  obtain ⟨x₁, hx₁⟩ := hy0_spec.2
  set x0 : ℤ := |x₁|
  set y0 : ℤ := (y0_nat : ℤ)
  have hx0_nn : 0 ≤ x0 := abs_nonneg x₁
  have hy0_ge : 1 ≤ y0 := by change (1 : ℤ) ≤ (y0_nat : ℤ); exact_mod_cast hy0_spec.1
  have heq0 : x0 ^ 2 - (F.d n : ℤ) * y0 ^ 2 = s * (p : ℤ) := by
    simpa [x0, y0, sq_abs] using hx₁
  let x' : ℤ := F.p n * x0 - (F.d n : ℤ) * (F.q : ℤ) * y0
  let y' : ℤ := x0 * (F.q : ℤ) - F.p n * y0
  have heq' : x' ^ 2 - (F.d n : ℤ) * y' ^ 2 = s * (p : ℤ) := by
    have hmul : x' ^ 2 - (F.d n : ℤ) * y' ^ 2 =
        ((F.p n) ^ 2 - (F.d n : ℤ) * (F.q : ℤ) ^ 2) * (x0 ^ 2 - (F.d n : ℤ) * y0 ^ 2) := by
      dsimp [x', y']
      ring
    rw [hmul, F.pell_eq hn, one_mul, heq0]
  have hy'_ne : y' ≠ 0 := y_ne_zero_of_sq_sub_eq hp_nsq_int hp_pos hs heq'
  have hy0_le_abs : y0 ≤ |y'| := by
    have hmin : y0_nat ≤ y'.natAbs :=
      Nat.find_min' hex ⟨Int.natAbs_pos.mpr hy'_ne, x', by simpa [sq_abs] using heq'⟩
    calc y0 = (y0_nat : ℤ) := rfl
      _ ≤ (y'.natAbs : ℤ) := by exact_mod_cast hmin
      _ = |y'| := Int.natCast_natAbs y'
  exact ⟨x0, y0, hx0_nn, hy0_ge, heq0,
    two_mul_p_sub_one_mul_sq_le F hn (Int.natCast_nonneg p) hs hx0_nn hy0_ge heq0 hy0_le_abs⟩

private lemma no_norm_mul_sign_of_lt (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    {p : ℕ} (hp_nsq : ¬ IsSquare p) (hlt : (F.q : ℤ) ^ 2 * (p : ℤ) < 2 * (F.p n - 1))
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ x y : ℤ, x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ s * (p : ℤ) := by
  intro x y hsol
  obtain ⟨_, y0, _, hy0_ge, _, hbound⟩ :=
    exists_min_norm_pm_bound F hn hp_nsq hs ⟨x, y, hsol⟩
  have hp_ge2 : 2 ≤ F.p n := two_le_p F hn
  have hy0_sq_ge : 1 ≤ y0 ^ 2 := by
    rw [sq]
    exact one_le_mul_of_one_le_of_one_le hy0_ge hy0_ge
  have h2p : 2 * (F.p n - 1) ≤ 2 * (F.p n - 1) * y0 ^ 2 :=
    le_mul_of_one_le_right (by linarith) hy0_sq_ge
  linarith

/-- Diophantine non-solvability criterion under a linear Pell bound: for any `F : CFFamily`,
`1 ≤ n`, and nonsquare `p : ℕ` with `(F.q : ℤ) ^ 2 * (p : ℤ) < 2 * (F.p n - 1)`, the
equations `x ^ 2 - (F.d n : ℤ) * y ^ 2 = ±(p : ℤ)` have no integer solutions `x, y : ℤ`. -/
theorem no_norm_pm_of_lt (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    {p : ℕ} (hp_nsq : ¬ IsSquare p)
    (hlt : (F.q : ℤ) ^ 2 * (p : ℤ) < 2 * (F.p n - 1)) :
    ∀ x y : ℤ,
      x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
      x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ -(p : ℤ) := by
  intro x y
  refine ⟨?_, ?_⟩
  · simpa using no_norm_mul_sign_of_lt F hn hp_nsq hlt (Or.inl rfl) x y
  · simpa using no_norm_mul_sign_of_lt F hn hp_nsq hlt (Or.inr rfl) x y

/-- Specialization of `no_norm_pm_of_lt` to a prime `p`. -/
theorem no_norm_pm_prime_of_lt (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    {p : ℕ} (hp : p.Prime)
    (hlt : (F.q : ℤ) ^ 2 * (p : ℤ) < 2 * (F.p n - 1)) :
    ∀ x y : ℤ,
      x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
      x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ -(p : ℤ) :=
  no_norm_pm_of_lt F hn hp.prime.not_isSquare hlt

/-- Asymptotic Diophantine non-solvability along a continued-fraction family: for every
`F : CFFamily` and prime `p : ℕ`, there exists `N ≥ 1` such that for all `n ≥ N`, the equations
`x ^ 2 - (F.d n : ℤ) * y ^ 2 = ±(p : ℤ)` have no integer solutions `x, y : ℤ`. -/
theorem eventually_no_norm_pm_prime (F : CFFamily) {p : ℕ} (hp : p.Prime) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ x y : ℤ,
      x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
      x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ -(p : ℤ) := by
  refine ⟨p + 1, by omega, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hp_diff : F.p n - F.p 1 = 2 * (F.q : ℤ) ^ 2 * ((n : ℤ) - 1) := by
    rw [F.p_linear hn1, F.p_linear le_rfl]
    ring
  have hp1 : 2 ≤ F.p 1 := two_le_p F le_rfl
  have hnp : (p : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hlt : (F.q : ℤ) ^ 2 * (p : ℤ) < 2 * (F.p n - 1) := by
    have hmul : (F.q : ℤ) ^ 2 * (p : ℤ) ≤ (F.q : ℤ) ^ 2 * ((n : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hnp (sq_nonneg (F.q : ℤ))
    have hp_ge : 2 + 2 * ((F.q : ℤ) ^ 2 * (p : ℤ)) ≤ F.p n := by
      calc (2 : ℤ) + 2 * ((F.q : ℤ) ^ 2 * (p : ℤ))
          ≤ F.p 1 + 2 * ((F.q : ℤ) ^ 2 * ((n : ℤ) - 1)) := by linarith
        _ = F.p n := by linear_combination -hp_diff
    have hq2p_nn : (0 : ℤ) ≤ (F.q : ℤ) ^ 2 * (p : ℤ) := by positivity
    linarith
  exact no_norm_pm_prime_of_lt F hn1 hp hlt

/-! ### Section 4: Non-Principality and Real Cyclotomic Class-Number Lower Bounds -/

private lemma not_isSquare_rat_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) :
    ¬ IsSquare (d : ℚ) := by
  rw [show (d : ℚ) = ((d : ℤ) : ℚ) by norm_cast, Rat.isSquare_intCast_iff]
  rintro ⟨k, hk⟩
  have hsq : (k * k) % 4 = 0 ∨ (k * k) % 4 = 1 := by
    have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [Int.mul_emod, h]
  have hdZ : (d : ℤ) % 4 = 3 := by omega
  omega

/-- Prime-splitting class-number lower bound for real quadratic fields: if `d : ℕ` is
squarefree, nonsquare, and satisfies `d % 4 ≠ 1`, if `p : ℕ` is a prime with
`legendreSym p (d : ℤ) = 1`, and if `x ^ 2 - (d : ℤ) * y ^ 2 = ±(p : ℤ)` has no integer
solutions, then `1 < NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0)`. -/
theorem one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one
    (d : ℕ) [Fact (¬ IsSquare (d : ℚ))] (hdsf : Squarefree d) (hd4 : d % 4 ≠ 1)
    {p : ℕ} [Fact p.Prime] (hleg : legendreSym p (d : ℤ) = 1)
    (hno : ∀ x y : ℤ,
      x ^ 2 - (d : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
      x ^ 2 - (d : ℤ) * y ^ 2 ≠ -(p : ℤ)) :
    1 < NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  have hnsq_int : ¬ IsSquare (d : ℤ) := by
    have h := (Rat.isSquare_intCast_iff (z := (d : ℤ))).not.mp Fact.out
    simpa using h
  let _ : Fact (¬ IsSquare (d : ℤ)) := ⟨hnsq_int⟩
  have hsf_int : Squarefree (d : ℤ) := Int.squarefree_natAbs.mp (by simpa using hdsf)
  have hd4_int : (d : ℤ) % 4 ≠ 1 := by omega
  have hne : ((d : ℤ) : ZMod p) ≠ 0 :=
    (legendreSym.eq_zero_iff p (d : ℤ)).not.mp (by rw [hleg]; norm_num)
  obtain ⟨r0, hr0⟩ := (legendreSym.eq_one_iff p hne).mp hleg
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective r0
  have hdvd : (p : ℤ) ∣ r ^ 2 - (d : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, hr, hr0, sq, sub_self]
  let K := QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0
  let θ : 𝓞 K := integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (d : ℤ)))
  let 𝔓 : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), θ - r}
  have hnorm : Ideal.absNorm 𝔓 = p :=
    QuadraticAlgebra.absNorm_span_natCast_integralSqrt_sub hsf_int hd4_int hdvd
  have hpos : 0 < NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    NumberField.classNumber_pos _
  by_contra! hle
  have h1 : NumberField.classNumber K = 1 := by
    change NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1
    omega
  have hpid : IsPrincipalIdealRing (𝓞 K) := NumberField.classNumber_eq_one_iff.mp h1
  obtain ⟨z, hz⟩ := hpid.principal 𝔓
  rw [Ideal.submodule_span_eq] at hz
  rw [hz, Ideal.absNorm_span_singleton] at hnorm
  let e := QuadraticAlgebra.ringOfIntegersEquiv hsf_int hd4_int
  let w : QuadraticAlgebra ℤ (d : ℤ) 0 := e z
  have hnorm_w : Algebra.norm ℤ z = w.re ^ 2 - (d : ℤ) * w.im ^ 2 := by
    have hz_eq : z = e.symm w := (e.symm_apply_apply z).symm
    rw [hz_eq, QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]
  rw [hnorm_w] at hnorm
  rcases Int.natAbs_eq_iff.mp hnorm with hpos_eq | hneg_eq
  · exact (hno w.re w.im).1 hpos_eq
  · exact (hno w.re w.im).2 hneg_eq

/-- Quadratic class-number lower bound along a continued-fraction family: for `F : CFFamily`
and `1 ≤ n` with `F.d n` squarefree and nonsquare, if a prime `p : ℕ` satisfies
`legendreSym p (F.d n : ℤ) = 1` and `(F.q : ℤ) ^ 2 * (p : ℤ) < 2 * (F.p n - 1)`, then
`1 < NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0)`. -/
theorem one_lt_classNumber_quadraticAlgebra_family_of_lt
    (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    [Fact (¬ IsSquare (F.d n : ℚ))] (hdsf : Squarefree (F.d n))
    {p : ℕ} [Fact p.Prime] (hleg : legendreSym p (F.d n : ℤ) = 1)
    (hlt : (F.q : ℤ) ^ 2 * (p : ℤ) < 2 * (F.p n - 1)) :
    1 < NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0) :=
  one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one (F.d n) hdsf
    (by have := F.d_mod_four hn; omega) hleg (no_norm_pm_prime_of_lt F hn Fact.out hlt)

/-- Asymptotic quadratic class-number lower bound along a continued-fraction family: for every
`F : CFFamily` and prime `p : ℕ`, there exists `N ≥ 1` such that every `n ≥ N` with `F.d n`
squarefree, nonsquare, and `legendreSym p (F.d n : ℤ) = 1` satisfies
`1 < NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0)`. -/
theorem eventually_one_lt_classNumber_quadraticAlgebra_family
    (F : CFFamily) {p : ℕ} [Fact p.Prime] :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → Squarefree (F.d n) →
      legendreSym p (F.d n : ℤ) = 1 →
      ∀ [Fact (¬ IsSquare (F.d n : ℚ))],
        1 < NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0) := by
  obtain ⟨N, hN1, hno⟩ := eventually_no_norm_pm_prime F (Fact.out : p.Prime)
  refine ⟨N, hN1, fun n hn hdsf hleg _ ↦ ?_⟩
  exact one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one (F.d n) hdsf
    (by have := F.d_mod_four (by omega : 1 ≤ n); omega) hleg (hno n hn)

/-- Real cyclotomic class-number lower bound for prime radicands: when `1 ≤ n`, `F.d n` is
prime, `p : ℕ` is prime with `legendreSym p (F.d n : ℤ) = 1`, and
`x ^ 2 - (F.d n : ℤ) * y ^ 2 = ±(p : ℤ)` has no integer solutions, the maximal real subfield
of `CyclotomicField (4 * F.d n) ℚ` has class number greater than `1`. -/
theorem one_lt_classNumber_realCyclotomic_of_prime_d
    (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) (hd_prime : (F.d n).Prime)
    {p : ℕ} [Fact p.Prime] (hleg : legendreSym p (F.d n : ℤ) = 1)
    (hno : ∀ x y : ℤ,
      x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
      x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ -(p : ℤ)) :
    1 < NumberField.classNumber
      (NumberField.maximalRealSubfield (CyclotomicField (4 * F.d n) ℚ)) := by
  have hd4 := F.d_mod_four hn
  let _ : Fact (¬ IsSquare (F.d n : ℚ)) := ⟨not_isSquare_rat_of_mod_four_eq_three hd4⟩
  have hlt_quad : 1 < NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0) :=
    one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one (F.d n) hd_prime.squarefree
      (by omega) hleg hno
  have hdvd := classNumber_quadraticAlgebra_dvd_realCyclotomic_of_prime (F.d n) hd_prime hd4
  have hpos : 0 < NumberField.classNumber
      (NumberField.maximalRealSubfield (CyclotomicField (4 * F.d n) ℚ)) :=
    NumberField.classNumber_pos _
  have hle := Nat.le_of_dvd hpos hdvd
  omega

/-- Real cyclotomic class-number lower bound for squarefree radicands: when `1 ≤ n`, `F.d n`
is squarefree and nonsquare, and `2 ^ ((F.d n).primeFactors.card - 1)` is strictly less than
`NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0)`, the maximal real subfield of
`CyclotomicField (4 * F.d n) ℚ` has class number greater than `1`. -/
theorem one_lt_classNumber_realCyclotomic_of_two_pow_lt
    (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    [Fact (¬ IsSquare (F.d n : ℚ))] (hdsf : Squarefree (F.d n))
    (hlt : 2 ^ ((F.d n).primeFactors.card - 1) <
      NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0)) :
    1 < NumberField.classNumber
      (NumberField.maximalRealSubfield (CyclotomicField (4 * F.d n) ℚ)) :=
  one_lt_classNumber_realCyclotomic_of_lt (F.d n) (F.two_le_d hn) hdsf (F.d_mod_four hn) hlt

private lemma im_ne_zero_of_span_singleton_eq_splitPrime_pow
    (d : ℕ) [Fact (¬ IsSquare (d : ℤ))]
    (hsf_int : Squarefree (d : ℤ)) (hd4_int : (d : ℤ) % 4 ≠ 1)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hne : ((d : ℤ) : ZMod p) ≠ 0)
    {r : ℤ} (hdvd : (p : ℤ) ∣ r ^ 2 - (d : ℤ)) {k : ℕ} (hk : 1 ≤ k) :
    let K := QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0
    let θ : 𝓞 K := integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (d : ℤ)))
    let 𝔓 : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), θ - r}
    let e := QuadraticAlgebra.ringOfIntegersEquiv hsf_int hd4_int
    ∀ z : 𝓞 K, 𝔓 ^ k = Ideal.span {z} → (e z).im ≠ 0 := by
  intro K θ 𝔓 e z hz him0
  have hp_prime : p.Prime := Fact.out
  let 𝔓' : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), θ + r}
  have hdvd' : (p : ℤ) ∣ (-r) ^ 2 - (d : ℤ) := by simpa using hdvd
  have h𝔓_max : 𝔓.IsMaximal :=
    QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub hsf_int hd4_int hdvd
  have h𝔓'_max : 𝔓'.IsMaximal := by
    have h := QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub hsf_int hd4_int hdvd'
    have hsub : θ - ((-r : ℤ) : 𝓞 K) = θ + (r : 𝓞 K) := by push_cast; ring
    simpa [𝔓', hsub] using h
  have h𝔓_ne : 𝔓 ≠ 𝔓' := by
    intro hEq
    have hdiv :=
      (QuadraticAlgebra.span_natCast_integralSqrt_sub_eq_span_natCast_integralSqrt_add_iff
        hsf_int hd4_int hdvd).mp hEq
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf_int hd4_int] at hdiv
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_int.dvd_or_dvd hdiv with h4 | hd
    · have hp_dvd4 : p ∣ 2 ^ 2 := by exact_mod_cast h4
      rcases (Nat.dvd_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow hp_dvd4) with h1 | h2
      · exact hp_prime.ne_one h1
      · exact hp2 h2
    · exact hne ((ZMod.intCast_zmod_eq_zero_iff_dvd (d : ℤ) p).mpr hd)
  set x : ℤ := (e z).re
  have hez : e z = algebraMap ℤ (QuadraticAlgebra ℤ (d : ℤ) 0) x := by
    ext <;> simp [x, him0]
  have hz_int : z = (x : 𝓞 K) := by simpa using congrArg e.symm hez
  have hnorm_lhs : Ideal.absNorm (𝔓 ^ k) = p ^ k := by
    rw [map_pow, QuadraticAlgebra.absNorm_span_natCast_integralSqrt_sub hsf_int hd4_int hdvd]
  have hnorm_rhs : Ideal.absNorm (Ideal.span {z}) = x.natAbs ^ 2 := by
    rw [hz_int, Ideal.absNorm_span_singleton]
    have hzx : (x : 𝓞 K) = e.symm ⟨x, 0⟩ := by rw [← map_intCast e.symm x]; rfl
    rw [hzx, QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]
    simp [sq, Int.natAbs_mul]
  have hpow_eq : x.natAbs ^ 2 = p ^ k := by rw [← hnorm_rhs, ← hz, hnorm_lhs]
  obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp ⟨x.natAbs, by rw [← sq, hpow_eq]⟩
  have h2j : 2 * j = k := by
    apply Nat.pow_right_injective hp_prime.two_le
    calc p ^ (2 * j) = (p ^ j) ^ 2 := by ring
      _ = x.natAbs ^ 2 := by rw [hj_eq]
      _ = p ^ k := hpow_eq
  have hj_pos : 1 ≤ j := by omega
  have hspan_x : Ideal.span {z} = (Ideal.span {(p : 𝓞 K)}) ^ j := by
    rw [hz_int]
    have hxp : (x : 𝓞 K) = ((p : 𝓞 K) ^ j) ∨ (x : 𝓞 K) = -((p : 𝓞 K) ^ j) := by
      rcases Int.natAbs_eq_iff.mp hj_eq with hx | hx
      · left; simpa using congrArg (Int.cast (R := 𝓞 K)) hx
      · right; simpa using congrArg (Int.cast (R := 𝓞 K)) hx
    rcases hxp with hxp | hxp
    · rw [hxp, Ideal.span_singleton_pow]
    · rw [hxp, Ideal.span_singleton_neg, Ideal.span_singleton_pow]
  have h𝔓_mul : 𝔓 * 𝔓' = Ideal.span {(p : 𝓞 K)} :=
    QuadraticAlgebra.span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add
      hsf_int hd4_int hdvd
  have hpow_ideals : 𝔓 ^ j * 𝔓 ^ j = 𝔓 ^ j * 𝔓' ^ j := by
    calc 𝔓 ^ j * 𝔓 ^ j = 𝔓 ^ (j + j) := (pow_add 𝔓 j j).symm
      _ = 𝔓 ^ k := by rw [show j + j = k by omega]
      _ = Ideal.span {z} := hz
      _ = (Ideal.span {(p : 𝓞 K)}) ^ j := hspan_x
      _ = (𝔓 * 𝔓') ^ j := by rw [h𝔓_mul]
      _ = 𝔓 ^ j * 𝔓' ^ j := mul_pow 𝔓 𝔓' j
  have h𝔓_ne_bot : 𝔓 ≠ ⊥ := by
    intro hbot
    have h0 : Ideal.absNorm 𝔓 = 0 := Ideal.absNorm_eq_zero_iff.mpr hbot
    rw [QuadraticAlgebra.absNorm_span_natCast_integralSqrt_sub hsf_int hd4_int hdvd] at h0
    exact hp_prime.ne_zero h0
  have hj_eq_ideals : 𝔓 ^ j = 𝔓' ^ j :=
    mul_left_cancel₀ (pow_ne_zero j h𝔓_ne_bot) hpow_ideals
  have hle_𝔓' : 𝔓 ^ j ≤ 𝔓' := hj_eq_ideals ▸ Ideal.pow_le_self (by omega : j ≠ 0)
  have : 𝔓'.IsPrime := h𝔓'_max.isPrime
  have hle_prim : 𝔓 ≤ 𝔓' := (Ideal.IsPrime.pow_le_iff (by omega : j ≠ 0)).mp hle_𝔓'
  exact h𝔓_ne (h𝔓_max.eq_of_le h𝔓'_max.ne_top hle_prim)

private lemma two_pow_lt_classNumber_quadraticAlgebra_of_pow_lt
    (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    [Fact (¬ IsSquare (F.d n : ℚ))] (hdsf : Squarefree (F.d n))
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hleg : legendreSym p (F.d n : ℤ) = 1)
    (hlt : (F.q : ℤ) ^ 2 * (p : ℤ) ^ (2 ^ ((F.d n).primeFactors.card - 1)) <
      2 * (F.p n - 1)) :
    2 ^ ((F.d n).primeFactors.card - 1) <
      NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hnsq_int : ¬ IsSquare (F.d n : ℤ) := by
    have h := (Rat.isSquare_intCast_iff (z := (F.d n : ℤ))).not.mp Fact.out
    simpa using h
  let _ : Fact (¬ IsSquare (F.d n : ℤ)) := ⟨hnsq_int⟩
  have hsf_int : Squarefree (F.d n : ℤ) := Int.squarefree_natAbs.mp (by simpa using hdsf)
  have hd4_int : (F.d n : ℤ) % 4 ≠ 1 := by have := F.d_mod_four hn; omega
  have hne : ((F.d n : ℤ) : ZMod p) ≠ 0 :=
    (legendreSym.eq_zero_iff p (F.d n : ℤ)).not.mp (by rw [hleg]; norm_num)
  obtain ⟨r0, hr0⟩ := (legendreSym.eq_one_iff p hne).mp hleg
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective r0
  have hdvd : (p : ℤ) ∣ r ^ 2 - (F.d n : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, hr, hr0, sq, sub_self]
  let K := QuadraticAlgebra ℚ ((F.d n : ℤ) : ℚ) 0
  let θ : 𝓞 K := integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (F.d n : ℤ)))
  let 𝔓 : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), θ - r}
  let e := QuadraticAlgebra.ringOfIntegersEquiv hsf_int hd4_int
  have hnorm𝔓 : Ideal.absNorm 𝔓 = p :=
    QuadraticAlgebra.absNorm_span_natCast_integralSqrt_sub hsf_int hd4_int hdvd
  have h𝔓_ne_bot : 𝔓 ≠ ⊥ := by
    intro hbot
    have h0 : Ideal.absNorm 𝔓 = 0 := Ideal.absNorm_eq_zero_iff.mpr hbot
    rw [hnorm𝔓] at h0
    exact hp_prime.ne_zero h0
  have h𝔓_nz : 𝔓 ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
  set m : ℕ := 2 ^ ((F.d n).primeFactors.card - 1)
  have hk_eq : NumberField.classNumber K =
      NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0) := by
    have hcast : ((F.d n : ℤ) : ℚ) = (F.d n : ℚ) := Int.cast_natCast (F.d n)
    congr!
  by_contra! hle
  set k : ℕ := NumberField.classNumber K
  have hk_pos : 1 ≤ k := NumberField.classNumber_pos K
  have hk_le : k ≤ m := hk_eq ▸ hle
  have hk_princ : (𝔓 ^ k).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem h𝔓_nz k)]
    have h1 : ClassGroup.mk0 ⟨𝔓, h𝔓_nz⟩ ^ Fintype.card (ClassGroup (𝓞 K)) = 1 := pow_card_eq_one
    change ClassGroup.mk0 ⟨𝔓, h𝔓_nz⟩ ^ k = 1 at h1
    rwa [← map_pow, SubmonoidClass.mk_pow] at h1
  obtain ⟨zInit, hzInit⟩ := hk_princ.principal
  rw [Ideal.submodule_span_eq] at hzInit
  have him_ne : ∀ z : 𝓞 K, 𝔓 ^ k = Ideal.span {z} → (e z).im ≠ 0 :=
    im_ne_zero_of_span_singleton_eq_splitPrime_pow (F.d n) hsf_int hd4_int hp2 hne hdvd hk_pos
  have hex : ∃ y : ℕ, ∃ z : 𝓞 K, 𝔓 ^ k = Ideal.span {z} ∧ (e z).im.natAbs = y :=
    ⟨(e zInit).im.natAbs, zInit, hzInit, rfl⟩
  let y0_nat : ℕ := Nat.find hex
  obtain ⟨z1, hz1, hy1_nat⟩ := Nat.find_spec hex
  have hy1_ne : (e z1).im ≠ 0 := him_ne z1 hz1
  let z0 : 𝓞 K := if 0 ≤ (e z1).im then z1 else -z1
  have hz0 : 𝔓 ^ k = Ideal.span {z0} := by
    dsimp only [z0]; split_ifs
    · exact hz1
    · rw [Ideal.span_singleton_neg]; exact hz1
  have hy0_eq : (e z0).im = (y0_nat : ℤ) := by
    dsimp only [z0, y0_nat]; split_ifs with h
    · rw [← hy1_nat, Int.natAbs_of_nonneg h]
    · rw [map_neg, QuadraticAlgebra.im_neg, ← hy1_nat, Int.ofNat_natAbs_of_nonpos (by omega)]
  set w : QuadraticAlgebra ℤ (F.d n : ℤ) 0 := e z0
  set x0 : ℤ := |w.re|
  set y0 : ℤ := w.im
  have hx0_nn : 0 ≤ x0 := abs_nonneg w.re
  have hy0_ge : 1 ≤ y0 := by
    have hy0_ne : y0 ≠ 0 := him_ne z0 hz0
    have hnn : 0 ≤ y0 := by rw [hy0_eq]; exact Int.natCast_nonneg _
    omega
  let uAlg : QuadraticAlgebra ℤ (F.d n : ℤ) 0 :=
    if 0 ≤ w.re then ⟨F.p n, -(F.q : ℤ)⟩ else ⟨F.p n, (F.q : ℤ)⟩
  have huAlg : IsUnit uAlg := by
    have hpell := F.pell_eq hn
    dsimp only [uAlg]; split_ifs
    · refine ⟨⟨⟨F.p n, -(F.q : ℤ)⟩, ⟨F.p n, (F.q : ℤ)⟩, ?_, ?_⟩, rfl⟩ <;>
        (ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]) <;>
        [linear_combination hpell; ring; linear_combination hpell; ring]
    · exact F.isUnit_zsqrtd hn
  let u : 𝓞 K := e.symm uAlg
  have hu : IsUnit u := RingHom.isUnit_map (RingEquiv.toRingHom e.symm.toRingEquiv) huAlg
  let z' : 𝓞 K := z0 * u
  have hz' : 𝔓 ^ k = Ideal.span {z'} := by rw [hz0, Ideal.span_singleton_mul_right_unit hu z0]
  have him' : (e z').im = -(x0 * (F.q : ℤ) - F.p n * y0) := by
    have heu : e u = uAlg := e.apply_symm_apply uAlg
    rw [show z' = z0 * u from rfl, map_mul, heu, QuadraticAlgebra.im_mul]
    dsimp only [uAlg, x0, y0]; split_ifs with hre
    · rw [abs_of_nonneg hre]; ring
    · rw [abs_of_neg (by omega)]; ring
  have hy0_le_abs : y0 ≤ |x0 * (F.q : ℤ) - F.p n * y0| := by
    have hmin : y0_nat ≤ (e z').im.natAbs := Nat.find_min' hex ⟨z', hz', rfl⟩
    rw [him', Int.natAbs_neg] at hmin
    have h1 : (y0_nat : ℤ) ≤ ((x0 * (F.q : ℤ) - F.p n * y0).natAbs : ℤ) := by exact_mod_cast hmin
    rw [Int.natCast_natAbs] at h1
    calc y0 = (y0_nat : ℤ) := hy0_eq
      _ ≤ |x0 * (F.q : ℤ) - F.p n * y0| := h1
  have hnorm_eq : (x0 ^ 2 - (F.d n : ℤ) * y0 ^ 2).natAbs = p ^ k := by
    have h1 : Ideal.absNorm (𝔓 ^ k) = p ^ k := by rw [map_pow, hnorm𝔓]
    have hz0_eq : z0 = e.symm w := (e.symm_apply_apply z0).symm
    have h2 : Ideal.absNorm (Ideal.span {z0}) = (x0 ^ 2 - (F.d n : ℤ) * y0 ^ 2).natAbs := by
      rw [Ideal.absNorm_span_singleton, hz0_eq, QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]
      simp [x0, y0, sq_abs]
    rw [← hz0, h1] at h2; exact h2.symm
  have hpm : (∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      x0 ^ 2 - (F.d n : ℤ) * y0 ^ 2 = s * ((p ^ k : ℕ) : ℤ)) := by
    rcases Int.natAbs_eq_iff.mp hnorm_eq with hpos_eq | hneg_eq
    · exact ⟨1, Or.inl rfl, by simpa using hpos_eq⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hneg_eq⟩
  obtain ⟨s, hs, heq0⟩ := hpm
  have hbound := two_mul_p_sub_one_mul_sq_le F hn (Int.natCast_nonneg (p ^ k)) hs
    hx0_nn hy0_ge heq0 hy0_le_abs
  have hp_ge2 : 2 ≤ F.p n := two_le_p F hn
  have hy0_sq_ge : 1 ≤ y0 ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hy0_ge hy0_ge
  have h2p : 2 * (F.p n - 1) ≤ 2 * (F.p n - 1) * y0 ^ 2 :=
    le_mul_of_one_le_right (by linarith) hy0_sq_ge
  have hpow_le : ((p ^ k : ℕ) : ℤ) ≤ (p : ℤ) ^ m := by
    push_cast; exact_mod_cast Nat.pow_le_pow_right hp_prime.pos hk_le
  have hqpow_le : (F.q : ℤ) ^ 2 * ((p ^ k : ℕ) : ℤ) ≤ (F.q : ℤ) ^ 2 * (p : ℤ) ^ m :=
    mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
  linarith

/-- **Direct power-bound real cyclotomic criterion.** For squarefree `d(n)` (`n ≥ 1`), an odd
prime `p` with `legendreSym p (F.d n) = 1`, and
`q^2 * p^(2^(ω(d(n)) - 1)) < 2 * (p(n) - 1)`, the quadratic class number exceeds
`2^(ω(d(n)) - 1)`, yielding `1 < classNumber (ℚ(ζ_{4 d(n)})⁺)`. -/
theorem one_lt_classNumber_realCyclotomic_of_pow_lt
    (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    [Fact (¬ IsSquare (F.d n : ℚ))] (hdsf : Squarefree (F.d n))
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hleg : legendreSym p (F.d n : ℤ) = 1)
    (hlt : (F.q : ℤ) ^ 2 * (p : ℤ) ^ (2 ^ ((F.d n).primeFactors.card - 1)) <
      2 * (F.p n - 1)) :
    1 < NumberField.classNumber
      (NumberField.maximalRealSubfield (CyclotomicField (4 * F.d n) ℚ)) :=
  one_lt_classNumber_realCyclotomic_of_two_pow_lt F hn hdsf
    (two_pow_lt_classNumber_quadraticAlgebra_of_pow_lt F hn hdsf hp2 hleg hlt)

private def f21 : CFFamily where
  a := [21]
  a_pos := by decide
  a_symm := by decide
  odd_len := by decide
  q_odd := by decide

private lemma f21_d_one : f21.d 1 = 443 := by
  have h := f21.d_eq (n := 1) le_rfl
  rw [show f21.alpha = 1764 by decide, show f21.beta = -1760 by decide,
    show f21.gamma = 439 by decide] at h
  omega

private lemma f21_no_norm_pm_seven :
    ∀ x y : ℤ,
      x ^ 2 - (f21.d 1 : ℤ) * y ^ 2 ≠ (7 : ℤ) ∧
      x ^ 2 - (f21.d 1 : ℤ) * y ^ 2 ≠ -(7 : ℤ) := by
  have hp : f21.p 1 = 442 := by
    rw [f21.p_linear le_rfl, show f21.q = 21 by decide, show f21.mu = -21 by decide,
      show f21.R = 1 by decide]
    norm_num
  have hq : f21.q = 21 := by decide
  have hnsq7 : ¬ IsSquare (7 : ℕ) := (by norm_num : Nat.Prime 7).not_isSquare
  have hsign : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ x y : ℤ, x ^ 2 - (f21.d 1 : ℤ) * y ^ 2 ≠ s * (7 : ℤ) := by
    intro s hs x y hsol
    obtain ⟨x0, y0, hx0, hy0, heq0, hbound⟩ :=
      exists_min_norm_pm_bound f21 le_rfl hnsq7 hs ⟨x, y, hsol⟩
    rw [f21_d_one] at heq0
    rw [hp, hq] at hbound
    norm_num at heq0 hbound
    have hy0_sq : y0 ^ 2 ≤ 3 := by linarith
    have hy0_eq : y0 = 1 := by nlinarith
    rw [hy0_eq] at heq0
    norm_num at heq0
    have hx_le : x0 ≤ 22 := by rcases hs with rfl | rfl <;> nlinarith
    rcases hs with rfl | rfl <;> interval_cases x0 <;> omega
  intro x y
  exact ⟨by simpa using hsign 1 (Or.inl rfl) x y, by simpa using hsign (-1) (Or.inr rfl) x y⟩

/-- Joint non-vacuity of the Diophantine non-solvability and class-number criteria: witnesses
that the hypotheses and conclusions of `no_norm_pm_prime_of_lt` /
`one_lt_classNumber_quadraticAlgebra_family_of_lt` (`(t2One, 10, 5)`, `d = 399`),
`one_lt_classNumber_realCyclotomic_of_prime_d` (`(f21, 1, 7)`, `d = 443` prime), and
`one_lt_classNumber_realCyclotomic_of_pow_lt` (`(t2One, 15, 5)`, `d = 899 = 29 * 31` composite
squarefree) are jointly inhabited on genuine `CFFamily` instances. -/
theorem diophantine_repairs_nonempty :
    (∃ (F : CFFamily) (n p : ℕ),
      1 ≤ n ∧ Squarefree (F.d n) ∧
        ∃ (_ : Fact p.Prime) (_ : Fact (¬ IsSquare (F.d n : ℚ))),
          legendreSym p (F.d n : ℤ) = 1 ∧
          (F.q : ℤ) ^ 2 * (p : ℤ) < 2 * (F.p n - 1) ∧
          (∀ x y : ℤ,
            x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
            x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ -(p : ℤ)) ∧
          1 < NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0)) ∧
    (∃ (F : CFFamily) (n p : ℕ),
      1 ≤ n ∧ (F.d n).Prime ∧
        ∃ _ : Fact p.Prime,
          legendreSym p (F.d n : ℤ) = 1 ∧
          (∀ x y : ℤ,
            x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
            x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ -(p : ℤ)) ∧
          1 < NumberField.classNumber
            (NumberField.maximalRealSubfield (CyclotomicField (4 * F.d n) ℚ))) ∧
    (∃ (F : CFFamily) (n p : ℕ),
      1 ≤ n ∧ ¬ (F.d n).Prime ∧ Squarefree (F.d n) ∧
        ∃ (_ : Fact p.Prime) (_ : Fact (¬ IsSquare (F.d n : ℚ))),
          p ≠ 2 ∧ legendreSym p (F.d n : ℤ) = 1 ∧
          (F.q : ℤ) ^ 2 * (p : ℤ) ^ (2 ^ ((F.d n).primeFactors.card - 1)) <
            2 * (F.p n - 1) ∧
          1 < NumberField.classNumber
            (NumberField.maximalRealSubfield (CyclotomicField (4 * F.d n) ℚ))) := by
  let inst5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let inst7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hd399 : t2One.d 10 = 399 := by rw [t2One_d_eq (by omega)]; norm_num
  have hsf399 : Squarefree (t2One.d 10) := by
    have h7_19 : Squarefree (7 * 19) :=
      (Nat.squarefree_mul (by decide : Nat.Coprime 7 19)).mpr
        ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩
    rw [hd399, show (399 : ℕ) = 3 * (7 * 19) by rfl]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 (7 * 19))).mpr
      ⟨Nat.prime_three.squarefree, h7_19⟩
  let instNsq399 : Fact (¬ IsSquare (t2One.d 10 : ℚ)) :=
    ⟨not_isSquare_rat_of_mod_four_eq_three (t2One.d_mod_four (by omega))⟩
  have hleg399 : @legendreSym 5 inst5 (t2One.d 10 : ℤ) = 1 := by
    rw [hd399, Nat.cast_ofNat, @legendreSym.eq_one_iff 5 inst5 _ (by decide)]
    exact ⟨2, by decide⟩
  have hlt399 : (t2One.q : ℤ) ^ 2 * (5 : ℤ) < 2 * (t2One.p 10 - 1) := by
    rw [t2One_q_eq, t2One_p_eq (by omega)]
    norm_num
  have hno399 := no_norm_pm_prime_of_lt t2One (by omega) Nat.prime_five hlt399
  have hquad399 := @one_lt_classNumber_quadraticAlgebra_family_of_lt t2One 10 (by omega)
    instNsq399 hsf399 5 inst5 hleg399 hlt399
  have hp443 : (f21.d 1).Prime := by rw [f21_d_one]; norm_num
  have hleg443 : @legendreSym 7 inst7 (f21.d 1 : ℤ) = 1 := by
    rw [f21_d_one, Nat.cast_ofNat, @legendreSym.eq_one_iff 7 inst7 _ (by decide)]
    exact ⟨3, by decide⟩
  have hcyc443 := @one_lt_classNumber_realCyclotomic_of_prime_d f21 1 le_rfl hp443 7 inst7
    hleg443 f21_no_norm_pm_seven
  have hd899 : t2One.d 15 = 899 := by rw [t2One_d_eq (by omega)]; norm_num
  have hp29 : Nat.Prime 29 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hnp899 : ¬ (t2One.d 15).Prime := by
    rw [hd899, show (899 : ℕ) = 29 * 31 by rfl]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  have hsf899 : Squarefree (t2One.d 15) := by
    rw [hd899, show (899 : ℕ) = 29 * 31 by rfl]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 29 31)).mpr
      ⟨hp29.squarefree, hp31.squarefree⟩
  let instNsq899 : Fact (¬ IsSquare (t2One.d 15 : ℚ)) :=
    ⟨not_isSquare_rat_of_mod_four_eq_three (t2One.d_mod_four (by omega))⟩
  have hleg899 : @legendreSym 5 inst5 (t2One.d 15 : ℤ) = 1 := by
    rw [hd899, Nat.cast_ofNat, @legendreSym.eq_one_iff 5 inst5 _ (by decide)]
    exact ⟨2, by decide⟩
  have hcard899 : (t2One.d 15).primeFactors.card = 2 := by
    rw [hd899, show (899 : ℕ) = 29 * 31 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
      hp29.primeFactors, hp31.primeFactors, ← Finset.insert_eq, Finset.card_pair (by norm_num)]
  have hlt899 : (t2One.q : ℤ) ^ 2 * (5 : ℤ) ^ (2 ^ ((t2One.d 15).primeFactors.card - 1)) <
      2 * (t2One.p 15 - 1) := by
    rw [hcard899, t2One_q_eq, t2One_p_eq (by omega)]
    norm_num
  have hcyc899 := @one_lt_classNumber_realCyclotomic_of_pow_lt t2One 15 (by omega)
    instNsq899 hsf899 5 inst5 (by decide) hleg899 hlt899
  exact ⟨⟨t2One, 10, 5, by omega, hsf399, inst5, instNsq399, hleg399, hlt399, hno399, hquad399⟩,
    ⟨f21, 1, 7, le_rfl, hp443, inst7, hleg443, f21_no_norm_pm_seven, hcyc443⟩,
    ⟨t2One, 15, 5, by omega, hnp899, hsf899, inst5, instNsq899, by decide, hleg899, hlt899,
      hcyc899⟩⟩

end Papers.arxiv_2205_07016
