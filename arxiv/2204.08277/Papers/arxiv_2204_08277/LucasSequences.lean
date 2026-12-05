module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ce Xu and Jianqiang Zhao, "A Note on Sun's Conjectures on Apéry-like Sums Involving Lucas
Sequences and Harmonic Numbers", arXiv:2204.08277 (v1), https://arxiv.org/abs/2204.08277. Original
paper copyright (c) 2022 Ce Xu and Jianqiang Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4 (with an erratum repair in Theorem 1.1); no endorsement
by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Lucas Numbers, Lucas Sequences, and Harmonic Numbers

This module connects the classical Lucas numbers $L_n = \mathrm{lucasV}(1, -1)_n$, the general
Lucas sequence $v_n(A, B) = \mathrm{lucasV}(A, B)_n$, and the harmonic numbers $H_n$ from
Section 1 of Xu--Zhao (`arXiv:2204.08277v1`) to `LinearRecurrence.lucasV`, `Real.goldenRatio`,
and `harmonic`.

## Main declarations

- `Papers.arxiv_2204_08277.lucasV_map`, `Papers.arxiv_2204_08277.lucasV_intCast`:
  ring-homomorphism functoriality for `LinearRecurrence.lucasV`.
- `Papers.arxiv_2204_08277.lucasNumber_zero`,
  `Papers.arxiv_2204_08277.lucasNumber_one`,
  `Papers.arxiv_2204_08277.lucasNumber_rec`,
  `Papers.arxiv_2204_08277.lucasNumber_eq_add_pow`,
  `Papers.arxiv_2204_08277.lucasNumber_eq_goldenRatio`: defining recurrence and Binet
  formula for the classical Lucas numbers $L_n$.
- `Papers.arxiv_2204_08277.lucasV_int_zero`,
  `Papers.arxiv_2204_08277.lucasV_int_one`,
  `Papers.arxiv_2204_08277.lucasV_int_rec`,
  `Papers.arxiv_2204_08277.lucasV_int_eq_add_pow_complex`,
  `Papers.arxiv_2204_08277.lucasV_int_eq_add_pow_real`: defining recurrence and Binet
  formula for $v_n(A, B)$ over $\mathbb{C}$ and $\mathbb{R}$.
- `Papers.arxiv_2204_08277.lucasV_three_one_eq_lucasNumber_two_mul`,
  `Papers.arxiv_2204_08277.lucasV_three_one_eq_goldenRatio`,
  `Papers.arxiv_2204_08277.lucasV_four_one_eq_real`,
  `Papers.arxiv_2204_08277.lucasV_four_two_eq_real`,
  `Papers.arxiv_2204_08277.lucasV_five_five_eq_real`: explicit Binet representations of
  $v_n(3, 1)$, $v_n(4, 1)$, $v_n(4, 2)$, and $v_n(5, 5)$.
- `Papers.arxiv_2204_08277.harmonic_zero_real`,
  `Papers.arxiv_2204_08277.harmonic_eq_sum_Icc_real`: harmonic number base value $H_0 = 0$
  and sum representation $H_n = \sum_{k=1}^n 1/k$.

## Source correspondence

- `main.tex` (Section 1, Introduction):
  - Classical Lucas numbers $L_n$ and Binet formula
  - General Lucas sequence $v_n(A, B)$ and Binet formula $v_n(A, B) = \alpha^n + \beta^n$
  - Special cases $v_n(3, 1) = L_{2n}$, $v_n(4, 1)$, $v_n(4, 2)$, $v_n(5, 5)$
  - Harmonic numbers $H_0 = 0$ and $H_n = \sum_{k=1}^n 1 / k$
-/

public section

namespace Papers.arxiv_2204_08277

open LinearRecurrence

/-! ### Functoriality and Classical Lucas Numbers -/

section LucasBasics

/-- Functoriality of `LinearRecurrence.lucasV` under commutative ring homomorphisms. -/
theorem lucasV_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p q : R) (n : ℕ) :
    f (lucasV p q n) = lucasV (f p) (f q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [map_ofNat]
  | one => simp
  | more k ih0 ih1 => simp only [lucasV_add_two, map_sub, map_mul, ih0, ih1]

/-- Integer-cast compatibility for `LinearRecurrence.lucasV` over a commutative ring `R`. -/
theorem lucasV_intCast {R : Type*} [CommRing R] (A B : ℤ) (n : ℕ) :
    ((lucasV A B n : ℤ) : R) = lucasV (A : R) (B : R) n := by
  simpa using lucasV_map (Int.castRingHom R) A B n

/-- Initial value $L_0 = 2$ for the classical Lucas numbers. -/
theorem lucasNumber_zero : lucasV (1 : ℤ) (-1) 0 = 2 :=
  lucasV_zero 1 (-1)

/-- Initial value $L_1 = 1$ for the classical Lucas numbers. -/
theorem lucasNumber_one : lucasV (1 : ℤ) (-1) 1 = 1 :=
  lucasV_one 1 (-1)

/-- Recurrence $L_{n+1} = L_n + L_{n-1}$ for $n \ge 1$. -/
theorem lucasNumber_rec {n : ℕ} (hn : 1 ≤ n) :
    lucasV (1 : ℤ) (-1) (n + 1) =
      lucasV (1 : ℤ) (-1) n + lucasV (1 : ℤ) (-1) (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, lucasV_add_two]
  ring

/-- Binet formula for classical Lucas numbers:
$L_n = \bigl(\frac{1 + \sqrt{5}}{2}\bigr)^n + \bigl(\frac{1 - \sqrt{5}}{2}\bigr)^n$. -/
theorem lucasNumber_eq_add_pow (n : ℕ) :
    ((lucasV (1 : ℤ) (-1) n : ℤ) : ℝ) =
      ((1 + Real.sqrt 5) / 2) ^ n + ((1 - Real.sqrt 5) / 2) ^ n := by
  have hsum : (1 + Real.sqrt 5) / 2 + (1 - Real.sqrt 5) / 2 = (1 : ℝ) := by ring
  have hprod : (1 + Real.sqrt 5) / 2 * ((1 - Real.sqrt 5) / 2) = (-1 : ℝ) := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h := lucasV_eq_add_pow ((1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) n
  rw [hsum, hprod] at h
  rw [lucasV_intCast (R := ℝ), Int.cast_one, Int.cast_neg, Int.cast_one]
  exact h

/-- Classical Lucas numbers in terms of `Real.goldenRatio` and `Real.goldenConj`:
$L_n = \phi^n + \psi^n$. -/
theorem lucasNumber_eq_goldenRatio (n : ℕ) :
    ((lucasV (1 : ℤ) (-1) n : ℤ) : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n :=
  lucasNumber_eq_add_pow n

end LucasBasics

/-! ### General Lucas Sequence $v_n(A, B)$ and Explicit Examples -/

section GeneralLucas

/-- Initial value $v_0(A, B) = 2$. -/
theorem lucasV_int_zero (A B : ℤ) : lucasV A B 0 = 2 :=
  lucasV_zero A B

/-- Initial value $v_1(A, B) = A$. -/
theorem lucasV_int_one (A B : ℤ) : lucasV A B 1 = A :=
  lucasV_one A B

/-- Recurrence $v_{n+1}(A, B) = A v_n(A, B) - B v_{n-1}(A, B)$ for $n \ge 1$. -/
theorem lucasV_int_rec (A B : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    lucasV A B (n + 1) = A * lucasV A B n - B * lucasV A B (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, lucasV_add_two]

/-- Complex Binet formula: for any integers $A, B$ and any square root $r \in \mathbb{C}$ of
$A^2 - 4B$, $v_n(A, B) = \alpha^n + \beta^n$ where $\alpha = (A + r)/2$ and $\beta = (A - r)/2$. -/
theorem lucasV_int_eq_add_pow_complex (A B : ℤ) {r : ℂ} (hr : r ^ 2 = (A : ℂ) ^ 2 - 4 * (B : ℂ))
    (n : ℕ) :
    ((lucasV A B n : ℤ) : ℂ) = (((A : ℂ) + r) / 2) ^ n + (((A : ℂ) - r) / 2) ^ n := by
  have hsum : ((A : ℂ) + r) / 2 + ((A : ℂ) - r) / 2 = (A : ℂ) := by ring
  have hprod : ((A : ℂ) + r) / 2 * (((A : ℂ) - r) / 2) = (B : ℂ) := by
    linear_combination -hr / 4
  have h := lucasV_eq_add_pow (((A : ℂ) + r) / 2) (((A : ℂ) - r) / 2) n
  rw [hsum, hprod] at h
  rw [lucasV_intCast (R := ℂ)]
  exact h

/-- Real Binet formula when the discriminant $A^2 - 4B \ge 0$:
$v_n(A, B) = \bigl(\frac{A + \sqrt{A^2 - 4B}}{2}\bigr)^n +
\bigl(\frac{A - \sqrt{A^2 - 4B}}{2}\bigr)^n$. -/
theorem lucasV_int_eq_add_pow_real {A B : ℤ} (hΔ : 4 * B ≤ A ^ 2) (n : ℕ) :
    ((lucasV A B n : ℤ) : ℝ) =
      (((A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 4 * (B : ℝ))) / 2) ^ n +
        (((A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 4 * (B : ℝ))) / 2) ^ n := by
  have hΔR : (0 : ℝ) ≤ (A : ℝ) ^ 2 - 4 * (B : ℝ) := by
    have h1 : (4 * (B : ℝ) ≤ (A : ℝ) ^ 2) := by exact_mod_cast hΔ
    linarith
  have hsq : Real.sqrt ((A : ℝ) ^ 2 - 4 * (B : ℝ)) ^ 2 = (A : ℝ) ^ 2 - 4 * (B : ℝ) :=
    Real.sq_sqrt hΔR
  have hsum : ((A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 4 * (B : ℝ))) / 2 +
      ((A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 4 * (B : ℝ))) / 2 = (A : ℝ) := by ring
  have hprod : ((A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 4 * (B : ℝ))) / 2 *
      (((A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 4 * (B : ℝ))) / 2) = (B : ℝ) := by
    nlinarith
  have h := lucasV_eq_add_pow
    (((A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 - 4 * (B : ℝ))) / 2)
    (((A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 - 4 * (B : ℝ))) / 2) n
  rw [hsum, hprod] at h
  rw [lucasV_intCast (R := ℝ)]
  exact h

/-- Integer identity $v_n(3, 1) = L_{2n}$. -/
theorem lucasV_three_one_eq_lucasNumber_two_mul (n : ℕ) :
    lucasV (3 : ℤ) 1 n = lucasV (1 : ℤ) (-1) (2 * n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [show 2 * (k + 2) = (2 * k + 2) + 2 by omega]
    have hl2 := lucasV_add_two (1 : ℤ) (-1) (2 * k + 2)
    have hl1 := lucasV_add_two (1 : ℤ) (-1) (2 * k + 1)
    have hl0 := lucasV_add_two (1 : ℤ) (-1) (2 * k)
    rw [lucasV_add_two, ih0, ih1, show 2 * (k + 1) = 2 * k + 2 by omega,
      show (2 * k + 2) + 2 = 2 * k + 4 by omega]
    linarith

/-- Explicit Binet formula $v_n(3, 1) = \phi^{2n} + \phi^{-2n}$. -/
theorem lucasV_three_one_eq_goldenRatio (n : ℕ) :
    ((lucasV (3 : ℤ) 1 n : ℤ) : ℝ) =
      Real.goldenRatio ^ (2 * n) + (Real.goldenRatio⁻¹) ^ (2 * n) := by
  have h1 : Real.goldenRatio ^ 2 + (Real.goldenRatio⁻¹) ^ 2 = (3 : ℝ) := by
    have hsq := Real.goldenRatio_sq
    rw [Real.inv_goldenRatio]
    have hcsq := Real.goldenConj_sq
    have hsum := Real.goldenRatio_add_goldenConj
    linarith
  have h2 : Real.goldenRatio ^ 2 * (Real.goldenRatio⁻¹) ^ 2 = (1 : ℝ) := by
    rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow]
  have h := lucasV_eq_add_pow (Real.goldenRatio ^ 2) ((Real.goldenRatio⁻¹) ^ 2) n
  rw [h1, h2, ← pow_mul, ← pow_mul] at h
  rw [lucasV_intCast (R := ℝ), Int.cast_ofNat, Int.cast_one]
  exact h

/-- Explicit `zpow` form $v_n(3, 1) = \phi^{2n} + \phi^{-(2n)}$. -/
theorem lucasV_three_one_eq_zpow (n : ℕ) :
    ((lucasV (3 : ℤ) 1 n : ℤ) : ℝ) =
      Real.goldenRatio ^ (2 * n : ℤ) + Real.goldenRatio ^ (-(2 * n : ℤ)) := by
  rw [lucasV_three_one_eq_goldenRatio, zpow_neg, inv_pow,
    show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

/-- Explicit Binet formula $v_n(4, 1) = (2 - \sqrt{3})^n + (2 + \sqrt{3})^n$. -/
theorem lucasV_four_one_eq_real (n : ℕ) :
    ((lucasV (4 : ℤ) 1 n : ℤ) : ℝ) =
      (2 - Real.sqrt 3) ^ n + (2 + Real.sqrt 3) ^ n := by
  have h1 : (2 - Real.sqrt 3) + (2 + Real.sqrt 3) = (4 : ℝ) := by ring
  have h2 : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = (1 : ℝ) := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h := lucasV_eq_add_pow (2 - Real.sqrt 3) (2 + Real.sqrt 3) n
  rw [h1, h2] at h
  rw [lucasV_intCast (R := ℝ), Int.cast_ofNat, Int.cast_one]
  exact h

/-- Explicit Binet formula $v_n(4, 2) = (2 - \sqrt{2})^n + (2 + \sqrt{2})^n$. -/
theorem lucasV_four_two_eq_real (n : ℕ) :
    ((lucasV (4 : ℤ) 2 n : ℤ) : ℝ) =
      (2 - Real.sqrt 2) ^ n + (2 + Real.sqrt 2) ^ n := by
  have h1 : (2 - Real.sqrt 2) + (2 + Real.sqrt 2) = (4 : ℝ) := by ring
  have h2 : (2 - Real.sqrt 2) * (2 + Real.sqrt 2) = (2 : ℝ) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h := lucasV_eq_add_pow (2 - Real.sqrt 2) (2 + Real.sqrt 2) n
  rw [h1, h2] at h
  rw [lucasV_intCast (R := ℝ), Int.cast_ofNat, Int.cast_ofNat]
  exact h

/-- Explicit Binet formula $v_n(5, 5) = (\sqrt{5}\phi)^n + (\sqrt{5}\phi^{-1})^n$. -/
theorem lucasV_five_five_eq_real (n : ℕ) :
    ((lucasV (5 : ℤ) 5 n : ℤ) : ℝ) =
      (Real.sqrt 5 * Real.goldenRatio) ^ n + (Real.sqrt 5 * Real.goldenRatio⁻¹) ^ n := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt 5 * Real.goldenRatio + Real.sqrt 5 * Real.goldenRatio⁻¹ = (5 : ℝ) := by
    rw [Real.inv_goldenRatio, Real.goldenRatio, Real.goldenConj]
    nlinarith
  have h2 : (Real.sqrt 5 * Real.goldenRatio) * (Real.sqrt 5 * Real.goldenRatio⁻¹) = (5 : ℝ) := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ Real.goldenRatio_ne_zero, mul_one, ← sq, hsq]
  have h := lucasV_eq_add_pow (Real.sqrt 5 * Real.goldenRatio) (Real.sqrt 5 * Real.goldenRatio⁻¹) n
  rw [h1, h2] at h
  rw [lucasV_intCast (R := ℝ), Int.cast_ofNat]
  exact h

end GeneralLucas

/-! ### Harmonic Numbers -/

section HarmonicNumbers

/-- Base value $H_0 = 0$ for the harmonic numbers in $\mathbb{R}$. -/
theorem harmonic_zero_real : (harmonic 0 : ℝ) = 0 := by simp

/-- Real-valued expression $H_n = \sum_{k=1}^n 1 / k$ matching the paper's convention
($H_0 = 0$). -/
theorem harmonic_eq_sum_Icc_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Rat.cast_inv, Rat.cast_natCast, one_div]

end HarmonicNumbers

end Papers.arxiv_2204_08277
