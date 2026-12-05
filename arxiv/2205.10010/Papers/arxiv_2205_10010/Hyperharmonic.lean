module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate hyperharmonic numbers", arXiv:2205.10010, https://arxiv.org/abs/2205.10010.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10010.Defs
public import PaperLib.NumberTheory.Bernoulli.QHyperharmonic.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Degenerate Harmonic and Hyperharmonic Numbers, Recurrences, and Formal Generating Functions

Definitions, algebraic properties, recurrence relations, and formal power-series generating
functions for degenerate harmonic numbers $H_{n,\lambda}$, Conway--Guy hyperharmonic numbers
$H_n^{(r)}$ (via canonical `Harmonic.hyperharmonic`), and degenerate hyperharmonic numbers
$H_{n,\lambda}^{(r)}$ (via canonical `PowerSeries.compDegLog`) from Section 1 of Taekyun Kim and
Dae San Kim, *Some identities on degenerate hyperharmonic numbers* (`arXiv:2205.10010`).

## Main declarations

- `Papers.arxiv_2205_10010.degHarmonic`, `Papers.arxiv_2205_10010.degHarmonic_def`,
  `Papers.arxiv_2205_10010.degHarmonic_eq_sum_choose`,
  `Papers.arxiv_2205_10010.mul_degHarmonic_eq_one_sub`,
  `Papers.arxiv_2205_10010.degHarmonicSeries`,
  `Papers.arxiv_2205_10010.neg_compDegLog_neg_X_mul_invOneSub`,
  `Papers.arxiv_2205_10010.neg_log_neg_X_mul_invOneSub`: degenerate harmonic numbers
  $H_{n,\lambda}$, binomial expansion `(6)`, closed formula for $\lambda H_{n,\lambda}$, and
  formal generating functions `(5)` and `(7)`.
- `Papers.arxiv_2205_10010.hyperHarmonic_eq_choose_mul_sub`,
  `Papers.arxiv_2205_10010.neg_log_neg_X_mul_invOneSubPow`: Conway--Guy hyperharmonic numbers
  `Harmonic.hyperharmonic r n` ($H_n^{(r)}$), explicit binomial-harmonic formula `(10)`, and
  formal generating function `(11)`.
- `Papers.arxiv_2205_10010.degHyperHarmonic`,
  `Papers.arxiv_2205_10010.degHyperHarmonic_succ_zero_eq_degenerateDescFactorial`,
  `Papers.arxiv_2205_10010.degHyperHarmonicSeries`,
  `Papers.arxiv_2205_10010.neg_compDegLog_neg_X_mul_invOneSubPow`: degenerate hyperharmonic
  numbers $H_{n,\lambda}^{(r)}$, formal generating function `(13)` for all $r \ge 0$, and the
  explicit $r = 0$ formula (unlabelled $r = 0$ equation, line 130 of `main.tex`).

## Source correspondence

- `main.tex`, Section 1 (Equations `(4)`--`(7)`, `(9)`--`(13)`,
  and the unlabelled $r = 0$ equation on line 130).

## Formalization Notes

None for Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2205_10010

open Finset PowerSeries
open scoped PowerSeries
open PaperLib

/-! ### Degenerate harmonic numbers -/

section DegHarmonic

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
private lemma descPochhammer_eval_succ_left_h (a : A) (k : ℕ) :
    (descPochhammer A (k + 1)).eval a = a * (descPochhammer A k).eval (a - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_succ]
    ring

omit [Algebra ℚ A] in
private lemma coeff_mul_invOneSub_one (f : A⟦X⟧) (n : ℕ) :
    coeff n (f * (invOneSubPow A 1).val) = ∑ k ∈ Finset.range (n + 1), coeff k f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos A 1 zero_lt_one]

/-- The $n$-th degenerate harmonic number
$H_{n,\lambda} = \sum_{k=1}^{n} (-1)^{k-1} [X^k]\log_\lambda(1 + X)$, which equals
$\sum_{k=1}^{n} \frac{1}{\lambda} \binom{\lambda}{k} (-1)^{k-1}$ for $\lambda \ne 0$ and
reduces continuously to $H_n$ at $\lambda = 0$. -/
noncomputable def degHarmonic (lam : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range n, (-1 : A) ^ k * coeff (k + 1) (PowerSeries.compDegLog lam)

/-- Unfolding identity for `degHarmonic`. -/
theorem degHarmonic_def (lam : A) (n : ℕ) :
    degHarmonic lam n =
      ∑ k ∈ Finset.range n, (-1 : A) ^ k * coeff (k + 1) (PowerSeries.compDegLog lam) := rfl

@[simp, grind =]
theorem degHarmonic_zero_right (lam : A) : degHarmonic lam 0 = 0 := by
  simp [degHarmonic_def]

/-- Step recursion $H_{n+1,\lambda} = H_{n,\lambda} + (-1)^n [X^{n+1}]\log_\lambda(1 + X)$. -/
theorem degHarmonic_succ (lam : A) (n : ℕ) :
    degHarmonic lam (n + 1) =
      degHarmonic lam n + (-1 : A) ^ n * coeff (n + 1) (PowerSeries.compDegLog lam) :=
  Finset.sum_range_succ _ n

@[simp, grind =]
theorem degHarmonic_one_right (lam : A) : degHarmonic lam 1 = 1 := by
  rw [degHarmonic_succ, degHarmonic_zero_right]; simp

/-- At $\lambda = 0$, `degHarmonic 0 n` reduces to the classical harmonic number $H_n$. -/
@[simp, grind =]
theorem degHarmonic_zero_left (n : ℕ) :
    degHarmonic (0 : A) n = algebraMap ℚ A (harmonic n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degHarmonic_succ, ih, harmonic_succ, map_add, PowerSeries.compDegLog_zero, coeff_log]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1
    have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by rw [add_assoc, pow_add]; norm_num
    rw [hpow, ← show algebraMap ℚ A ((-1 : ℚ) ^ n) = (-1 : A) ^ n by simp, ← map_mul]
    congr 1
    push_cast; field_simp
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num

/-- Formula in terms of binomial coefficients (Equation `(6)` of `arXiv:2205.10010`):
for $\lambda \ne 0$ in a characteristic-$0$ field $F$,
$H_{n,\lambda} = \sum_{k=1}^{n} \frac{1}{\lambda} \binom{\lambda}{k} (-1)^{k-1}$. -/
theorem degHarmonic_eq_sum_choose {F : Type*} [Field F] [CharZero F] {lam : F} (hlam : lam ≠ 0)
    (n : ℕ) :
    degHarmonic lam n =
      ∑ k ∈ Finset.Icc 1 n, lam⁻¹ * Ring.choose lam k * (-1 : F) ^ (k - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degHarmonic_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    congr 1
    have h := congrArg (coeff (n + 1)) (C_mul_compDegLog_eq_oneAddPow_sub_one lam)
    rw [coeff_C_mul, map_sub, oneAddPow_X_eq_binomialSeries, binomialSeries_coeff, smul_eq_mul,
      mul_one, coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero n),
      sub_zero] at h
    have h' : coeff (n + 1) (PowerSeries.compDegLog lam) = lam⁻¹ * Ring.choose lam (n + 1) :=
      (eq_inv_mul_iff_mul_eq₀ hlam).mpr h
    rw [h', Nat.add_sub_cancel]
    ring

/-- Telescoping closed form for $\lambda H_{n,\lambda}$ over any commutative $\mathbb{Q}$-algebra
$A$: $\lambda H_{n,\lambda} = 1 - (-1)^n \frac{(\lambda - 1)^{\underline{n}}}{n!}$. -/
theorem mul_degHarmonic_eq_one_sub (lam : A) (n : ℕ) :
    lam * degHarmonic lam n =
      1 - (-1 : A) ^ n * (algebraMap ℚ A (1 / (n.factorial : ℚ)) *
        (descPochhammer A n).eval (lam - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degHarmonic_succ, mul_add, ih]
    have hterm : lam * ((-1 : A) ^ n * coeff (n + 1) (PowerSeries.compDegLog lam)) =
        (-1 : A) ^ n * (algebraMap ℚ A (1 / ((n + 1).factorial : ℚ)) *
          (descPochhammer A (n + 1)).eval lam) := by
      rw [coeff_compDegLog_succ_eq_descPochhammer, descPochhammer_eval_succ_left_h]; ring
    have hpas : (descPochhammer A (n + 1)).eval lam =
        (descPochhammer A (n + 1)).eval (lam - 1) +
          ((n + 1 : ℕ) : A) * (descPochhammer A n).eval (lam - 1) := by
      have h := Ring.descPochhammer_succ_succ_smeval (lam - 1) n
      simp only [sub_add_cancel] at h
      have h' : ∀ m : ℕ, ∀ x : A,
          (descPochhammer ℤ m).smeval x = (descPochhammer A m).eval x := fun m x ↦ by
        induction m with
        | zero => simp
        | succ r ihr =>
          rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
            Polynomial.eval_mul, ihr, Polynomial.smeval_sub, Polynomial.smeval_X,
            Polynomial.smeval_natCast]; simp
      rw [h' (n + 1) lam, h' n (lam - 1), h' (n + 1) (lam - 1)] at h
      rw [h, nsmul_eq_mul, add_comm]
    have hfac : algebraMap ℚ A (1 / ((n + 1).factorial : ℚ)) * ((n + 1 : ℕ) : A) =
        algebraMap ℚ A (1 / (n.factorial : ℚ)) := by
      rw [show ((n + 1 : ℕ) : A) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) by simp, ← map_mul]
      congr 1
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
    rw [hterm, hpas, mul_add, mul_add, ← mul_assoc (algebraMap ℚ A (1 / ((n + 1).factorial : ℚ))),
      hfac, pow_succ]
    ring

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degHarmonic`. -/
@[simp]
theorem map_degHarmonic {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) (lam : A) (n : ℕ) :
    f (degHarmonic lam n) = degHarmonic (f lam) n := by
  simp only [degHarmonic_def, map_sum, map_mul, map_pow, map_neg, map_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← coeff_map f (k + 1) (PowerSeries.compDegLog lam), PowerSeries.map_compDegLog]

/-- Formal generating series
$\sum_{n=0}^{\infty} H_{n,\lambda} X^n \in A\llbracket X \rrbracket$. -/
noncomputable def degHarmonicSeries (lam : A) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ degHarmonic lam n

/-- Unfolding identity for `degHarmonicSeries`. -/
theorem degHarmonicSeries_def (lam : A) :
    degHarmonicSeries lam = PowerSeries.mk fun n ↦ degHarmonic lam n := rfl

/-- Coefficient formula for `degHarmonicSeries`. -/
@[simp, grind =]
theorem coeff_degHarmonicSeries (lam : A) (n : ℕ) :
    coeff n (degHarmonicSeries lam) = degHarmonic lam n := by
  rw [degHarmonicSeries_def, coeff_mk]

/-- Formal generating function of degenerate harmonic numbers (Equation `(7)` of
`arXiv:2205.10010`): $-\frac{1}{1 - X} \log_\lambda(1 - X) = \sum_{n=1}^{\infty} H_{n,\lambda} X^n$
in $A\llbracket X \rrbracket$. -/
theorem neg_compDegLog_neg_X_mul_invOneSub (lam : A) :
    -PowerSeries.rescale (-1 : A) (PowerSeries.compDegLog lam) * (invOneSubPow A 1).val =
      degHarmonicSeries lam := by
  ext n
  rw [coeff_mul_invOneSub_one, coeff_degHarmonicSeries, degHarmonic_def]
  have h0 : coeff 0 (-PowerSeries.rescale (-1 : A) (PowerSeries.compDegLog lam)) = 0 := by
    rw [map_neg, coeff_rescale, PowerSeries.coeff_compDegLog_zero]; simp
  rw [Finset.sum_range_succ' _ n, h0, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [coeff_rescale, pow_succ]

/-- Classical generating function of harmonic numbers (Equation `(5)` of `arXiv:2205.10010`):
$-\frac{1}{1 - X} \log(1 - X) = \sum_{n=1}^{\infty} H_n X^n$ in $A\llbracket X \rrbracket$. -/
theorem neg_log_neg_X_mul_invOneSub :
    -PowerSeries.rescale (-1 : A) (PowerSeries.log A) * (invOneSubPow A 1).val =
      PowerSeries.mk fun n ↦ algebraMap ℚ A (harmonic n) := by
  have h := neg_compDegLog_neg_X_mul_invOneSub (0 : A)
  rw [PowerSeries.compDegLog_zero] at h
  refine h.trans (PowerSeries.ext fun n ↦ ?_)
  rw [coeff_degHarmonicSeries, coeff_mk, degHarmonic_zero_left]

end DegHarmonic

/-! ### Conway--Guy hyperharmonic numbers and degenerate hyperharmonic numbers -/

section Hyperharmonic

/-- Conway--Guy closed-form identity (Equation `(10)` of `arXiv:2205.10010`): for all
$n \in \mathbb{N}$ and $r \ge 1$,
$H_n^{(r)} = \binom{n + r - 1}{r - 1}(H_{n + r - 1} - H_{r - 1})$. -/
theorem hyperHarmonic_eq_choose_mul_sub (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Harmonic.hyperharmonic r n =
      ((n + r - 1).choose (r - 1) : ℚ) * (harmonic (n + r - 1) - harmonic (r - 1)) :=
  Harmonic.hyperharmonic_eq_choose_mul_sub_harmonic hr n

/-- The $n$-th degenerate hyperharmonic number $H_{n,\lambda}^{(r)}$ in a commutative
$\mathbb{Q}$-algebra $A$ (Equations `(12)` and the unlabelled $r = 0$ formula on line 130 of
`main.tex`): $H_{0,\lambda}^{(r)} = 0$, $H_{n,\lambda}^{(0)} = (-1)^{n-1} [X^n]\log_\lambda(1 + X)$
($n \ge 1$), and $H_{n,\lambda}^{(r)} = \sum_{k=1}^{n} H_{k,\lambda}^{(r-1)}$ for $r \ge 1$. -/
noncomputable def degHyperHarmonic {A : Type*} [CommRing A] [Algebra ℚ A]
    (lam : A) : ℕ → ℕ → A
  | 0, _ => 0
  | n + 1, 0 => (-1 : A) ^ n * coeff (n + 1) (PowerSeries.compDegLog lam)
  | n + 1, r + 1 => ∑ k ∈ Finset.Icc 1 (n + 1), degHyperHarmonic lam k r

section DegHyperHarmonicAPI

variable {A : Type*} [CommRing A] [Algebra ℚ A]

@[simp, grind =]
theorem degHyperHarmonic_zero_left (lam : A) (r : ℕ) : degHyperHarmonic lam 0 r = 0 := by
  cases r <;> rfl

@[simp, grind =]
theorem degHyperHarmonic_succ_zero (lam : A) (n : ℕ) :
    degHyperHarmonic lam (n + 1) 0 =
      (-1 : A) ^ n * coeff (n + 1) (PowerSeries.compDegLog lam) := rfl

/-- Summation recurrence $H_{n,\lambda}^{(r+1)} = \sum_{k=1}^{n} H_{k,\lambda}^{(r)}$ for all
$n, r \in \mathbb{N}$. -/
theorem degHyperHarmonic_succ_right (lam : A) (n r : ℕ) :
    degHyperHarmonic lam n (r + 1) = ∑ k ∈ Finset.Icc 1 n, degHyperHarmonic lam k r := by
  cases n with
  | zero => simp
  | succ n => rfl

@[simp, grind =]
theorem degHyperHarmonic_one_right (lam : A) (n : ℕ) :
    degHyperHarmonic lam n 1 = degHarmonic lam n := by
  rw [degHyperHarmonic_succ_right]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, degHarmonic_succ,
      degHyperHarmonic_succ_zero]

/-- Pascal-type recurrence
$H_{n+1,\lambda}^{(r+1)} = H_{n,\lambda}^{(r+1)} + H_{n+1,\lambda}^{(r)}$. -/
theorem degHyperHarmonic_succ_succ (lam : A) (n r : ℕ) :
    degHyperHarmonic lam (n + 1) (r + 1) =
      degHyperHarmonic lam n (r + 1) + degHyperHarmonic lam (n + 1) r := by
  rw [degHyperHarmonic_succ_right, Finset.sum_Icc_succ_top (Nat.succ_pos n),
    degHyperHarmonic_succ_right]

/-- At $\lambda = 0$, `degHyperHarmonic 0 n r` reduces to the classical hyperharmonic number
$H_n^{(r)}$. -/
@[simp, grind =]
theorem degHyperHarmonic_zero_left_eq_hyperHarmonic (n r : ℕ) :
    degHyperHarmonic (0 : A) n r = algebraMap ℚ A (Harmonic.hyperharmonic r n) := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => simp [Harmonic.hyperharmonic_zero_right]
    | succ n =>
      have h1 : degHyperHarmonic (0 : A) (n + 1) 0 =
          (-1 : A) ^ n * coeff (n + 1) (PowerSeries.log A) := by
        rw [degHyperHarmonic_succ_zero, PowerSeries.compDegLog_zero]
      rw [h1, Harmonic.hyperharmonic_zero_left,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero n), coeff_log]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by rw [add_assoc, pow_add]; norm_num
      rw [hpow, ← show algebraMap ℚ A ((-1 : ℚ) ^ n) = (-1 : A) ^ n by simp, ← map_mul]
      congr 1
      push_cast; field_simp
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  | succ r ih =>
    rw [degHyperHarmonic_succ_right, Harmonic.hyperharmonic_succ_left, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ ih k

/-- Explicit formula at $r = 0$ (unlabelled $r = 0$ formula, line 130 of `main.tex`): for nonzero
$\lambda$ in a characteristic-$0$ field $F$ and $k \ge 1$,
$H_{k,\lambda}^{(0)} = \frac{1}{k!} \lambda^{k-1} (-1)^{k-1} (1)_{k, 1/\lambda}$. -/
theorem degHyperHarmonic_succ_zero_eq_degenerateDescFactorial {F : Type*} [Field F] [CharZero F]
    {lam : F} (hlam : lam ≠ 0) (k : ℕ) :
    degHyperHarmonic lam (k + 1) 0 =
      lam ^ k * (-1 : F) ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) /
        ((k + 1).factorial : F) := by
  rw [degHyperHarmonic_succ_zero, coeff_compDegLog_eq_degenerateDescFactorial hlam k]
  ring

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degHyperHarmonic`. -/
@[simp]
theorem map_degHyperHarmonic {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B)
    (lam : A) (n r : ℕ) :
    f (degHyperHarmonic lam n r) = degHyperHarmonic (f lam) n r := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [degHyperHarmonic_succ_zero, map_mul, map_pow, map_neg, map_one]
      rw [← coeff_map f (n + 1) (PowerSeries.compDegLog lam), PowerSeries.map_compDegLog]
  | succ r ih =>
    rw [degHyperHarmonic_succ_right, degHyperHarmonic_succ_right, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ ih k

/-- Formal generating series
$\sum_{n=0}^{\infty} H_{n,\lambda}^{(r)} X^n \in A\llbracket X \rrbracket$. -/
noncomputable def degHyperHarmonicSeries (lam : A) (r : ℕ) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ degHyperHarmonic lam n r

/-- Unfolding identity for `degHyperHarmonicSeries`. -/
theorem degHyperHarmonicSeries_def (lam : A) (r : ℕ) :
    degHyperHarmonicSeries lam r = PowerSeries.mk fun n ↦ degHyperHarmonic lam n r := rfl

@[simp, grind =]
theorem coeff_degHyperHarmonicSeries (lam : A) (r n : ℕ) :
    coeff n (degHyperHarmonicSeries lam r) = degHyperHarmonic lam n r := by
  rw [degHyperHarmonicSeries_def, coeff_mk]

/-- Formal generating function of degenerate hyperharmonic numbers (Equation `(13)` of
`arXiv:2205.10010`): $-\frac{\log_\lambda(1 - X)}{(1 - X)^r} =
\sum_{n=1}^{\infty} H_{n,\lambda}^{(r)} X^n$ in $A\llbracket X \rrbracket$ for all $r \ge 0$. -/
theorem neg_compDegLog_neg_X_mul_invOneSubPow (lam : A) (r : ℕ) :
    -PowerSeries.rescale (-1 : A) (PowerSeries.compDegLog lam) * (invOneSubPow A r).val =
      degHyperHarmonicSeries lam r := by
  induction r with
  | zero =>
    rw [invOneSubPow_zero, Units.val_one, mul_one]
    ext n
    cases n with
    | zero =>
      rw [coeff_degHyperHarmonicSeries, degHyperHarmonic_zero_left, map_neg,
        coeff_rescale, PowerSeries.coeff_compDegLog_zero]
      simp
    | succ n =>
      rw [map_neg, coeff_rescale, coeff_degHyperHarmonicSeries,
        degHyperHarmonic_succ_zero, pow_succ]
      ring
  | succ r ih =>
    rw [invOneSubPow_add, Units.val_mul, ← mul_assoc, ih]
    ext n
    rw [coeff_mul_invOneSub_one, coeff_degHyperHarmonicSeries]
    clear ih
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn, degHyperHarmonic_succ_succ, coeff_degHyperHarmonicSeries]

/-- Formal generating function of Conway--Guy hyperharmonic numbers (Equation `(11)` of
`arXiv:2205.10010`). -/
theorem neg_log_neg_X_mul_invOneSubPow (r : ℕ) :
    -PowerSeries.rescale (-1 : A) (PowerSeries.log A) * (invOneSubPow A r).val =
      PowerSeries.mk fun n ↦ algebraMap ℚ A (Harmonic.hyperharmonic r n) := by
  have h := neg_compDegLog_neg_X_mul_invOneSubPow (0 : A) r
  rw [PowerSeries.compDegLog_zero] at h
  refine h.trans (PowerSeries.ext fun n ↦ ?_)
  rw [coeff_degHyperHarmonicSeries, coeff_mk, degHyperHarmonic_zero_left_eq_hyperHarmonic]

end DegHyperHarmonicAPI

end Hyperharmonic

end Papers.arxiv_2205_10010
