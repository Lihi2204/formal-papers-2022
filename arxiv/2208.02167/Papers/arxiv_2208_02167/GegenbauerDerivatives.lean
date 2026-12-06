module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02167.GegenbauerIdentities

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Chebyshev Polynomials $G_{n,d}$, $H_{n,d}$, and $(d-1)$-th Derivative Identities

Develops the explicit polynomials $G_{n,d}$ (`GPoly`) and $H_{n,d}$
(`HPoly`), their trigonometric evaluations on $[-1, 1]$, the first-difference
relation $G_{n,d} - G_{n-1,d} = H_{n,d}$ for $n \ge 1$, the $n = 0$ discrepancy for $H_{0,d}$,
and the formal power-series proof of the $(d-1)$-th derivative identities
$G_{0,d}^{(d-1)} = h_{0,d}$, $H_{n,d}^{(d-1)} = h_{n,d}$ ($n \ge 1$), and
$G_{n,d}^{(d-1)} = \sum_{m=0}^n h_{m,d}$.

## Main declarations

* `GPoly`, `GPoly_def`, `HPoly`,
  `HPoly_def`.
* `GPoly_eval_cos`, `HPoly_eval_cos`,
  `GPoly_sub_eq_HPoly`.
* `HPoly_zero_even_eq_zero`, `HPoly_zero_odd_eq_two_mul_GPoly_zero`.
* `iterate_derivative_GPoly_zero`, `iterate_derivative_HPoly`,
  `iterate_derivative_GPoly`.

## Source correspondence

* `main.tex` (Section 2):
  - Eq. (2.2) (`main.tex` line 311): `GPoly`, `GPoly_eval_cos`.
  - Eq. (2.5) (`main.tex` line 382): `HPoly`, `HPoly_eval_cos`,
    `GPoly_sub_eq_HPoly`.
  - `H_{n,d}^{(d-1)} = h_{n,d}` (`n ≥ 1`): `iterate_derivative_HPoly`,
    `iterate_derivative_GPoly_zero`, `iterate_derivative_GPoly`.

-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2208_02167

section PolynomialsGAndH

/-- Explicit polynomial form of $G_{n,d}(u)$:
for even $d = 2k$, $(-1)^{k-1} (1 - X^2)^{k-1} (T_{n+1}(X) + T_n(X))$;
for odd $d = 2k+1$, $(-1)^k (1 - X^2)^k (U_n(X) + U_{n-1}(X))$. -/
@[expose]
def GPoly (d n : ℕ) : ℝ[X] :=
  if Even d then
    Polynomial.C ((-1 : ℝ) ^ (d / 2 - 1)) * (1 - X ^ 2) ^ (d / 2 - 1) *
      (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) + Polynomial.Chebyshev.T ℝ (n : ℤ))
  else
    Polynomial.C ((-1 : ℝ) ^ ((d - 1) / 2)) * (1 - X ^ 2) ^ ((d - 1) / 2) *
      (Polynomial.Chebyshev.U ℝ (n : ℤ) + Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1))

/-- Definitional unfolding of `GPoly`. -/
theorem GPoly_def (d n : ℕ) :
    GPoly d n =
      if Even d then
        Polynomial.C ((-1 : ℝ) ^ (d / 2 - 1)) * (1 - X ^ 2) ^ (d / 2 - 1) *
          (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) + Polynomial.Chebyshev.T ℝ (n : ℤ))
      else
        Polynomial.C ((-1 : ℝ) ^ ((d - 1) / 2)) * (1 - X ^ 2) ^ ((d - 1) / 2) *
          (Polynomial.Chebyshev.U ℝ (n : ℤ) + Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)) := rfl

/-- Explicit polynomial form of $H_{n,d}(u)$:
for even $d = 2k$, $0$ if $n = 0$ and $2(-1)^k (1 - X^2)^k U_{n-1}(X)$ if $n \ge 1$;
for odd $d = 2k+1$, $2(-1)^k (1 - X^2)^k T_n(X)$. -/
@[expose]
def HPoly (d n : ℕ) : ℝ[X] :=
  if Even d then
    if n = 0 then 0
    else Polynomial.C (2 * (-1 : ℝ) ^ (d / 2)) * (1 - X ^ 2) ^ (d / 2) *
      Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)
  else
    Polynomial.C (2 * (-1 : ℝ) ^ ((d - 1) / 2)) * (1 - X ^ 2) ^ ((d - 1) / 2) *
      Polynomial.Chebyshev.T ℝ (n : ℤ)

/-- Definitional unfolding of `HPoly`. -/
theorem HPoly_def (d n : ℕ) :
    HPoly d n =
      if Even d then
        if n = 0 then 0
        else Polynomial.C (2 * (-1 : ℝ) ^ (d / 2)) * (1 - X ^ 2) ^ (d / 2) *
          Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)
      else
        Polynomial.C (2 * (-1 : ℝ) ^ ((d - 1) / 2)) * (1 - X ^ 2) ^ ((d - 1) / 2) *
          Polynomial.Chebyshev.T ℝ (n : ℤ) := rfl

/-- Trigonometric evaluation of `GPoly d n` at `Real.cos θ` for `2 ≤ d`:
`G_{n,d}(cos θ) = (-1)^⌊(d-1)/2⌋ * 2 cos(θ/2) (sin θ)^{d-2} * (cos((n+1/2)θ) / sin((n+1/2)θ))`.
-/
theorem GPoly_eval_cos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (θ : ℝ) :
    (GPoly d n).eval (Real.cos θ) =
      (-1 : ℝ) ^ ((d - 1) / 2) * 2 * Real.cos (θ / 2) * (Real.sin θ) ^ (d - 2) *
        if Even d then Real.cos (((n : ℝ) + 1 / 2) * θ)
        else Real.sin (((n : ℝ) + 1 / 2) * θ) := by
  have h1c : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  by_cases hev : Even d
  · obtain ⟨k, rfl⟩ := hev
    have hk : 1 ≤ k := by omega
    have hdiv1 : (k + k) / 2 - 1 = k - 1 := by omega
    have hdiv2 : (k + k - 1) / 2 = k - 1 := by omega
    have hexp : 2 * (k - 1) = k + k - 2 := by omega
    have hk_ev : Even (k + k) := ⟨k, rfl⟩
    simp only [GPoly_def, hk_ev, ↓reduceIte, hdiv1, hdiv2]
    simp only [eval_mul, eval_add, eval_sub, eval_one, eval_pow, eval_C, eval_X,
      Polynomial.Chebyshev.T_real_cos]
    rw [h1c, ← pow_mul, hexp]
    have htrig : Real.cos ((((n + 1 : ℕ) : ℤ) : ℝ) * θ) + Real.cos (((n : ℤ) : ℝ) * θ) =
        2 * Real.cos (θ / 2) * Real.cos (((n : ℝ) + 1 / 2) * θ) := by
      have h := Real.cos_add_cos ((((n + 1 : ℕ) : ℤ) : ℝ) * θ) (((n : ℤ) : ℝ) * θ)
      rw [show ((((n + 1 : ℕ) : ℤ) : ℝ) * θ + ((n : ℤ) : ℝ) * θ) / 2 =
          ((n : ℝ) + 1 / 2) * θ by push_cast; ring,
        show ((((n + 1 : ℕ) : ℤ) : ℝ) * θ - ((n : ℤ) : ℝ) * θ) / 2 = θ / 2 by
          push_cast; ring] at h
      linarith
    rw [htrig]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := Nat.not_even_iff_odd.mp hev
    have hk : 1 ≤ k := by omega
    have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
    simp only [GPoly_def, hev, ↓reduceIte, hdiv]
    simp only [eval_mul, eval_add, eval_sub, eval_one, eval_pow, eval_C, eval_X]
    rw [h1c, ← pow_mul, show 2 * k + 1 - 2 = 2 * k - 1 by omega,
      show (Real.sin θ) ^ (2 * k) = (Real.sin θ) ^ (2 * k - 1) * Real.sin θ by
        rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]]
    have hU1 := Polynomial.Chebyshev.U_real_cos (n := (n : ℤ)) (θ := θ)
    have hU2 := Polynomial.Chebyshev.U_real_cos (n := (n : ℤ) - 1) (θ := θ)
    have hsin_sum :
        Real.sin ((((n : ℤ) : ℝ) + 1) * θ) + Real.sin ((((n : ℤ) - 1 : ℤ) + 1 : ℝ) * θ) =
        2 * Real.cos (θ / 2) * Real.sin (((n : ℝ) + 1 / 2) * θ) := by
      have h := Real.sin_add_sin ((((n : ℤ) : ℝ) + 1) * θ) ((((n : ℤ) - 1 : ℤ) + 1 : ℝ) * θ)
      rw [show ((((n : ℤ) : ℝ) + 1) * θ + (((n : ℤ) - 1 : ℤ) + 1 : ℝ) * θ) / 2 =
          ((n : ℝ) + 1 / 2) * θ by push_cast; ring,
        show ((((n : ℤ) : ℝ) + 1) * θ - (((n : ℤ) - 1 : ℤ) + 1 : ℝ) * θ) / 2 = θ / 2 by
          push_cast; ring] at h
      linarith
    have hcomb : Real.sin θ *
        ((Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ) +
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (Real.cos θ)) =
        2 * Real.cos (θ / 2) * Real.sin (((n : ℝ) + 1 / 2) * θ) := by
      push_cast at hU1 hU2 hsin_sum
      linear_combination hU1 + hU2 + hsin_sum
    calc (-1 : ℝ) ^ k * ((Real.sin θ) ^ (2 * k - 1) * Real.sin θ) *
          ((Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ) +
            (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (Real.cos θ))
        = (-1 : ℝ) ^ k * (Real.sin θ) ^ (2 * k - 1) *
          (Real.sin θ * ((Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ) +
            (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (Real.cos θ))) := by ring
      _ = (-1 : ℝ) ^ k * (Real.sin θ) ^ (2 * k - 1) *
          (2 * Real.cos (θ / 2) * Real.sin (((n : ℝ) + 1 / 2) * θ)) := by rw [hcomb]
      _ = _ := by ring

/-- Trigonometric evaluation of `HPoly d n` at `Real.cos θ` for `2 ≤ d`:
`H_{n,d}(cos θ) = 2 (-1)^⌊(d-1)/2⌋ (sin θ)^{d-1} * (-sin(nθ) / cos(nθ))`. -/
theorem HPoly_eval_cos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (θ : ℝ) :
    (HPoly d n).eval (Real.cos θ) =
      2 * (-1 : ℝ) ^ ((d - 1) / 2) * (Real.sin θ) ^ (d - 1) *
        if Even d then -Real.sin ((n : ℝ) * θ) else Real.cos ((n : ℝ) * θ) := by
  have h1c : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  by_cases hev : Even d
  · obtain ⟨k, rfl⟩ := hev
    have hk : 1 ≤ k := by omega
    have hdiv1 : (k + k) / 2 = k := by omega
    have hdiv2 : (k + k - 1) / 2 = k - 1 := by omega
    have hk_ev : Even (k + k) := ⟨k, rfl⟩
    simp only [HPoly_def, hk_ev, ↓reduceIte, hdiv1, hdiv2]
    rcases n with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_mul, eval_sub, eval_one,
        eval_pow, eval_C, eval_X]
      have hsign : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      rw [h1c, ← pow_mul, show k + k - 1 = 2 * k - 1 by omega,
        show (Real.sin θ) ^ (2 * k) = (Real.sin θ) ^ (2 * k - 1) * Real.sin θ by
          rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega],
        hsign]
      have hU := Polynomial.Chebyshev.U_real_cos (n := (m : ℤ)) (θ := θ)
      push_cast at hU ⊢
      calc 2 * -(-1 : ℝ) ^ (k - 1) * ((Real.sin θ) ^ (2 * k - 1) * Real.sin θ) *
            (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ)
          = 2 * -(-1 : ℝ) ^ (k - 1) * (Real.sin θ) ^ (2 * k - 1) *
            ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ) := by ring
        _ = 2 * -(-1 : ℝ) ^ (k - 1) * (Real.sin θ) ^ (2 * k - 1) *
            Real.sin (((m : ℝ) + 1) * θ) := by rw [hU]
        _ = _ := by ring
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := Nat.not_even_iff_odd.mp hev
    have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
    simp only [HPoly_def, hev, ↓reduceIte, hdiv]
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_C, eval_X,
      Polynomial.Chebyshev.T_real_cos, Nat.add_sub_cancel]
    rw [h1c, ← pow_mul]; push_cast; ring

/-- First-difference identity `GPoly d n - GPoly d (n - 1) = HPoly d n` for `2 ≤ d` and `1 ≤ n`. -/
theorem GPoly_sub_eq_HPoly {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    GPoly d n - GPoly d (n - 1) = HPoly d n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hev : Even d
  · obtain ⟨k, rfl⟩ := hev
    have hk : 1 ≤ k := by omega
    have hk_ev : Even (k + k) := ⟨k, rfl⟩
    simp only [GPoly_def, HPoly_def, hk_ev, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
      show (k + k) / 2 = k by omega]
    have hTdiff : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) -
        Polynomial.Chebyshev.T ℝ (m : ℤ) =
        -2 * (1 - X ^ 2) * Polynomial.Chebyshev.U ℝ (m : ℤ) := by
      have h1 := Polynomial.Chebyshev.one_sub_X_sq_mul_U_eq_pol_in_T ℝ (m : ℤ)
      have h2 := Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)
      have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have hm2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
      rw [hm1, hm2] at h1 h2
      linear_combination 2 * h1 - h2
    have hTsub :
        (Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) + Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)) -
        (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) + Polynomial.Chebyshev.T ℝ (m : ℤ)) =
        Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ (m : ℤ) := by ring
    rw [← mul_sub, hTsub, hTdiff]
    have hpow : (1 - X ^ 2 : ℝ[X]) ^ k = (1 - X ^ 2) ^ (k - 1) * (1 - X ^ 2) := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hsign : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow, hsign, map_mul, map_neg, map_ofNat]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := Nat.not_even_iff_odd.mp hev
    simp only [GPoly_def, HPoly_def, hev, ↓reduceIte, ← mul_sub]
    have hUsub :
        (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) +
          Polynomial.Chebyshev.U ℝ (((m + 1 : ℕ) : ℤ) - 1)) -
        (Polynomial.Chebyshev.U ℝ (m : ℤ) + Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1)) =
        Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1) := by
      rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega]; ring
    have h2T := Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ ((m : ℤ) - 1)
    rw [show ((m : ℤ) - 1) + 2 = ((m + 1 : ℕ) : ℤ) by omega] at h2T
    rw [hUsub, ← h2T, map_mul, map_ofNat]; ring

/-- At `n = 0` and even `d`, `HPoly d 0 = 0`
(so `(HPoly d 0)^{(d-1)} = 0 ≠ (d-1)! = hPoly d 0`). -/
theorem HPoly_zero_even_eq_zero {d : ℕ} (hd : Even d) : HPoly d 0 = 0 := by
  simp [HPoly_def, hd]

/-- At `n = 0` and odd `d`, `HPoly d 0 = C 2 * GPoly d 0`
(so `(HPoly d 0)^{(d-1)} = 2 * (d-1)! ≠ (d-1)! = hPoly d 0`). -/
theorem HPoly_zero_odd_eq_two_mul_GPoly_zero {d : ℕ} (hd : Odd d) :
    HPoly d 0 = C 2 * GPoly d 0 := by
  have hnot : ¬Even d := Nat.not_even_iff_odd.mpr hd
  simp only [HPoly_def, GPoly_def, hnot, ↓reduceIte]
  simp only [Nat.cast_zero, zero_sub, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.U_zero,
    Polynomial.Chebyshev.U_neg_one, add_zero, mul_one, map_mul, map_ofNat]
  ring

end PolynomialsGAndH

section DerivativePowerSeries

private def psD (A : PowerSeries ℝ[X]) : PowerSeries ℝ[X] :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n A).derivative

private lemma coeff_psD (A : PowerSeries ℝ[X]) (n : ℕ) :
    PowerSeries.coeff n (psD A) = (PowerSeries.coeff n A).derivative :=
  PowerSeries.coeff_mk n _

private lemma psD_add (A B : PowerSeries ℝ[X]) : psD (A + B) = psD A + psD B := by
  ext n : 1; simp [coeff_psD, map_add]

private lemma psD_sub (A B : PowerSeries ℝ[X]) : psD (A - B) = psD A - psD B := by
  ext n : 1; simp [coeff_psD, map_sub]

private lemma psD_mul (A B : PowerSeries ℝ[X]) : psD (A * B) = psD A * B + A * psD B := by
  ext n : 1
  rw [coeff_psD, PowerSeries.coeff_mul, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ij _ ↦ ?_
  rw [derivative_mul, coeff_psD, coeff_psD]

private lemma psD_pow (A : PowerSeries ℝ[X]) (k : ℕ) :
    psD (A ^ k) = (k : PowerSeries ℝ[X]) * A ^ (k - 1) * psD A := by
  induction k with
  | zero => ext n : 1; simp [coeff_psD, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, psD_mul, ih, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ A m, Nat.cast_succ]
      push_cast; ring

private lemma psD_iterate_coeff (m : ℕ) (A : PowerSeries ℝ[X]) (n : ℕ) :
    PowerSeries.coeff n (psD^[m] A) = Polynomial.derivative^[m] (PowerSeries.coeff n A) := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_psD, ih]

private def psQ : PowerSeries ℝ[X] :=
  1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2

private lemma psD_psQ : psD psQ = -(PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) := by
  ext n : 1
  rw [coeff_psD, map_neg, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | k
  · simp [psQ, PowerSeries.coeff_X]
  · simp [psQ, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  · simp only [psQ, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow, Nat.succ_ne_zero, ↓reduceIte]
    cases k <;> simp

private lemma psQ_mul_coeff (A : PowerSeries ℝ[X]) (n : ℕ) :
    PowerSeries.coeff n (psQ * A) =
      PowerSeries.coeff n A -
        (if 1 ≤ n then 2 * X * PowerSeries.coeff (n - 1) A else 0) +
        (if 2 ≤ n then PowerSeries.coeff (n - 2) A else 0) := by
  rw [psQ, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  rcases n with _ | _ | k
  · simp [PowerSeries.coeff_zero_X_mul]
  · simp [PowerSeries.coeff_succ_X_mul]
  · simp only [PowerSeries.coeff_succ_X_mul, show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega,
      ↓reduceIte, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]

private lemma psQ_pow_mul_gegenbauer_eq_one (k : ℕ) (hk : 1 ≤ k) :
    psQ ^ k * PowerSeries.mk (fun n ↦ Polynomial.gegenbauerPoly ℝ (k : ℝ) n) = 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [pow_one]
      ext n : 1
      rw [psQ_mul_coeff, PowerSeries.coeff_one]
      rcases n with _ | _ | j
      · simp
      · simp [Polynomial.gegenbauerPoly_one, map_ofNat]
      · simp only [show 1 ≤ j + 2 by omega, show 2 ≤ j + 2 by omega, ↓reduceIte,
          show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega,
          PowerSeries.coeff_mk, Nat.succ_ne_zero, Nat.zero_add, Nat.cast_one,
          Polynomial.gegenbauerPoly_one_eq_chebyshevU]
        have hU := Polynomial.Chebyshev.U_add_two ℝ (j : ℤ)
        rw [show (j : ℤ) + 2 = ((j + 2 : ℕ) : ℤ) by omega,
          show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega] at hU
        linear_combination hU
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hprev := ih hm1
      set G1 : PowerSeries ℝ[X] :=
        PowerSeries.mk fun n ↦ Polynomial.gegenbauerPoly ℝ ((m + 1 : ℕ) : ℝ) n
      set G2 : PowerSeries ℝ[X] :=
        PowerSeries.mk fun n ↦ Polynomial.gegenbauerPoly ℝ ((m + 2 : ℕ) : ℝ) n
      have hDG1 : psD G1 = PowerSeries.C (C (2 * ((m + 1 : ℕ) : ℝ))) * PowerSeries.X * G2 := by
        ext n : 1
        rw [coeff_psD, mul_assoc, PowerSeries.coeff_C_mul]
        cases n with
        | zero => simp [G1, PowerSeries.coeff_zero_X_mul]
        | succ n =>
          simp only [G1, G2, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
            Polynomial.derivative_gegenbauerPoly]
          congr 2; push_cast; ring
      have hD0 : psD (psQ ^ (m + 1) * G1) = 0 := by
        rw [hprev]
        ext n : 1; simp [coeff_psD, PowerSeries.coeff_one]; split_ifs <;> simp
      rw [psD_mul, psD_pow, psD_psQ, hDG1, Nat.add_sub_cancel] at hD0
      have hmulQ : psQ *
          (((m + 1 : ℕ) : PowerSeries ℝ[X]) * psQ ^ m *
              -(PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) * G1 +
            psQ ^ (m + 1) * (PowerSeries.C (C (2 * ((m + 1 : ℕ) : ℝ))) *
              PowerSeries.X * G2)) = 0 := by
        rw [hD0, mul_zero]
      have hcast : PowerSeries.C (C (2 * ((m + 1 : ℕ) : ℝ))) =
          PowerSeries.C (2 : ℝ[X]) * ((m + 1 : ℕ) : PowerSeries ℝ[X]) := by
        rw [map_mul, map_ofNat, C_eq_natCast, map_mul, map_ofNat, map_natCast]
      have hfactor : PowerSeries.C (2 : ℝ[X]) * ((m + 1 : ℕ) : PowerSeries ℝ[X]) *
          PowerSeries.X * (psQ ^ (m + 2) * G2 - psQ ^ (m + 1) * G1) = 0 := by
        rw [hcast] at hmulQ
        have hpow1 : psQ * psQ ^ m = psQ ^ (m + 1) := (pow_succ' _ _).symm
        have hpow2 : psQ * psQ ^ (m + 1) = psQ ^ (m + 2) := (pow_succ' _ _).symm
        linear_combination hmulQ +
          PowerSeries.C (2 : ℝ[X]) * ((m + 1 : ℕ) : PowerSeries ℝ[X]) * PowerSeries.X * G1 *
            hpow1 -
          PowerSeries.C (2 : ℝ[X]) * ((m + 1 : ℕ) : PowerSeries ℝ[X]) * PowerSeries.X * G2 *
            hpow2
      rw [hprev] at hfactor
      have hXcancel : ∀ F : PowerSeries ℝ[X],
          PowerSeries.C (2 : ℝ[X]) * ((m + 1 : ℕ) : PowerSeries ℝ[X]) * PowerSeries.X * F = 0 →
          F = 0 := by
        intro F hF
        ext n : 1
        have hc := congrArg (PowerSeries.coeff (n + 1)) hF
        rw [show PowerSeries.C (2 : ℝ[X]) * ((m + 1 : ℕ) : PowerSeries ℝ[X]) *
              PowerSeries.X * F =
            PowerSeries.C (C (2 * ((m + 1 : ℕ) : ℝ))) * (PowerSeries.X * F) by
            rw [hcast]; ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_zero] at hc
        have hne : (C (2 * ((m + 1 : ℕ) : ℝ)) : ℝ[X]) ≠ 0 := by
          rw [Ne, C_eq_zero]; positivity
        exact (mul_eq_zero.mp hc).resolve_left hne
      exact sub_eq_zero.mp (hXcancel _ hfactor)

private lemma psQ_pow_mul_hPoly_eq {d : ℕ} (hd : 1 ≤ d) :
    psQ ^ d * PowerSeries.mk (fun n ↦ hPoly d n) =
      PowerSeries.C (C (((d - 1)! : ℕ) : ℝ)) * (1 - PowerSeries.X ^ 2) ^ d := by
  set Gd : PowerSeries ℝ[X] := PowerSeries.mk fun n ↦ Polynomial.gegenbauerPoly ℝ (d : ℝ) n
  have hH_eq : PowerSeries.mk (fun n ↦ hPoly d n) =
      PowerSeries.C (C (((d - 1)! : ℕ) : ℝ)) * (1 - PowerSeries.X ^ 2) ^ d * Gd := by
    ext n : 1
    rw [PowerSeries.coeff_mk, hPoly_def, mul_assoc, PowerSeries.coeff_C_mul]
    congr 1
    rw [sub_eq_add_neg, add_comm 1 (-(PowerSeries.X ^ 2)), add_pow, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrew : (-(PowerSeries.X ^ 2) : PowerSeries ℝ[X]) ^ j * (1 : PowerSeries ℝ[X]) ^ (d - j) *
          ((Nat.choose d j : ℕ) : PowerSeries ℝ[X]) * Gd =
        PowerSeries.C (C ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ))) *
          (PowerSeries.X ^ (2 * j) * Gd) := by
      rw [one_pow, mul_one,
        show -(PowerSeries.X ^ 2 : PowerSeries ℝ[X]) = (-1) * PowerSeries.X ^ 2 by ring,
        mul_pow, ← pow_mul, map_mul, map_pow, map_neg, map_one, C_eq_natCast,
        map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hrew, PowerSeries.coeff_C_mul]
    congr 1
    by_cases hle : 2 * j ≤ n
    · have hnonneg : 0 ≤ (n : ℤ) - 2 * (j : ℤ) := by omega
      have htoNat : ((n : ℤ) - 2 * (j : ℤ)).toNat = n - 2 * j := by omega
      rw [gegenbauerZ_of_nonneg _ hnonneg, htoNat]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * j := ⟨n - 2 * j, by omega⟩
      rw [Nat.add_sub_cancel, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
    · rw [gegenbauerZ_of_neg _ (by omega), PowerSeries.coeff_mul]
      symm
      refine sum_eq_zero fun ij hij ↦ ?_
      have := Finset.mem_antidiagonal.mp hij
      rw [PowerSeries.coeff_X_pow]
      simp only [show ij.1 ≠ 2 * j by omega, ↓reduceIte, zero_mul]
  have hrearr : psQ ^ d *
      (PowerSeries.C (C (((d - 1)! : ℕ) : ℝ)) * (1 - PowerSeries.X ^ 2) ^ d * Gd) =
      PowerSeries.C (C (((d - 1)! : ℕ) : ℝ)) * (1 - PowerSeries.X ^ 2) ^ d *
        (psQ ^ d * Gd) := by ring
  rw [hH_eq, hrearr, psQ_pow_mul_gegenbauer_eq_one d hd, mul_one]

private def psA (d : ℕ) : PowerSeries ℝ[X] :=
  PowerSeries.mk fun n ↦ if n = 0 then GPoly d 0 else HPoly d n

private lemma psQ_mul_psA {d : ℕ} (hd : 2 ≤ d) :
    psQ * psA d =
      if Even d then
        PowerSeries.C (C ((-1 : ℝ) ^ (d / 2 - 1)) * (1 - X ^ 2) ^ (d / 2 - 1) * (X + 1)) *
          (1 - PowerSeries.X) ^ 2
      else
        PowerSeries.C (C ((-1 : ℝ) ^ ((d - 1) / 2)) * (1 - X ^ 2) ^ ((d - 1) / 2)) *
          (1 - PowerSeries.X ^ 2) := by
  by_cases hev : Even d
  · obtain ⟨k, rfl⟩ := hev
    have hk : 1 ≤ k := by omega
    have hk_ev : Even (k + k) := ⟨k, rfl⟩
    simp only [hk_ev, ↓reduceIte, show (k + k) / 2 - 1 = k - 1 by omega]
    set P : ℝ[X] := C ((-1 : ℝ) ^ (k - 1)) * (1 - X ^ 2) ^ (k - 1)
    ext n : 1
    rw [psQ_mul_coeff, show (1 - PowerSeries.X : PowerSeries ℝ[X]) ^ 2 =
        1 - PowerSeries.C (2 : ℝ[X]) * PowerSeries.X + PowerSeries.X ^ 2 by
      rw [sub_sq, one_pow, mul_one, map_ofNat]]
    rcases n with _ | _ | _ | j
    · simp only [psA, PowerSeries.coeff_mk, ↓reduceIte, show ¬(1 ≤ 0) by omega,
        show ¬(2 ≤ 0) by omega, sub_zero, add_zero, GPoly_def, hk_ev,
        show (k + k) / 2 - 1 = k - 1 by omega, Nat.zero_add, Nat.cast_one, Nat.cast_zero,
        Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_zero]
      simp [P]
    · simp only [psA, PowerSeries.coeff_mk, Nat.one_ne_zero, ↓reduceIte, le_refl,
        show ¬(2 ≤ 1) by omega, Nat.sub_self, add_zero, HPoly_def, GPoly_def, hk_ev,
        show (k + k) / 2 = k by omega,
        Nat.zero_add, Nat.cast_one, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
        Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_zero, mul_one]
      have hcoeff : PowerSeries.coeff 1 (PowerSeries.C (P * (X + 1)) *
          (1 - PowerSeries.C (2 : ℝ[X]) * PowerSeries.X + PowerSeries.X ^ 2)) =
          -(2 * (P * (X + 1))) := by
        rw [PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
        simp; ring
      rw [hcoeff]
      have hpow : (1 - X ^ 2 : ℝ[X]) ^ k = (1 - X ^ 2) ^ (k - 1) * (1 - X ^ 2) := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hsign : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      dsimp only [P]
      rw [hpow, hsign, map_mul, map_neg, map_ofNat]; ring
    · simp only [psA, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        show 1 ≤ 2 by omega, show 2 ≤ 2 by omega, show 2 - 1 = 1 by omega, Nat.sub_self,
        HPoly_def, GPoly_def, hk_ev, show (k + k) / 2 = k by omega,
        Nat.zero_add, Nat.cast_one, Nat.cast_zero,
        Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_zero,
        Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_zero, mul_one]
      have hcoeff : PowerSeries.coeff 2 (PowerSeries.C (P * (X + 1)) *
          (1 - PowerSeries.C (2 : ℝ[X]) * PowerSeries.X + PowerSeries.X ^ 2)) =
          P * (X + 1) := by
        rw [PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
        simp
      rw [hcoeff]
      dsimp only [P]; ring
    · simp only [psA, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        show 1 ≤ j + 3 by omega, show 2 ≤ j + 3 by omega,
        show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
        HPoly_def, hk_ev, show (k + k) / 2 = k by omega,
        show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
      have hcoeff : PowerSeries.coeff (j + 3) (PowerSeries.C (P * (X + 1)) *
          (1 - PowerSeries.C (2 : ℝ[X]) * PowerSeries.X + PowerSeries.X ^ 2)) = 0 := by
        rw [PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
        simp
      rw [hcoeff]
      have hU := Polynomial.Chebyshev.U_add_two ℝ (j : ℤ)
      rw [show (j : ℤ) + 2 = ((j + 2 : ℕ) : ℤ) by omega,
        show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega] at hU
      have hU_mul :
          C (2 * (-1 : ℝ) ^ k) * (1 - X ^ 2) ^ k * Polynomial.Chebyshev.U ℝ ((j + 2 : ℕ) : ℤ) -
          2 * X * (C (2 * (-1 : ℝ) ^ k) * (1 - X ^ 2) ^ k *
            Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ)) +
          C (2 * (-1 : ℝ) ^ k) * (1 - X ^ 2) ^ k * Polynomial.Chebyshev.U ℝ (j : ℤ) =
          C (2 * (-1 : ℝ) ^ k) * (1 - X ^ 2) ^ k *
            (Polynomial.Chebyshev.U ℝ ((j + 2 : ℕ) : ℤ) -
              (2 * X * Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ) -
                Polynomial.Chebyshev.U ℝ (j : ℤ))) := by ring
      rw [hU_mul, ← hU, sub_self, mul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := Nat.not_even_iff_odd.mp hev
    simp only [hev, ↓reduceIte, show (2 * k + 1 - 1) / 2 = k by omega]
    set P : ℝ[X] := C ((-1 : ℝ) ^ k) * (1 - X ^ 2) ^ k
    ext n : 1
    rw [psQ_mul_coeff]
    rcases n with _ | _ | _ | j
    · simp only [psA, PowerSeries.coeff_mk, ↓reduceIte, show ¬(1 ≤ 0) by omega,
        show ¬(2 ≤ 0) by omega, sub_zero, add_zero, GPoly_def, hev,
        show (2 * k + 1 - 1) / 2 = k by omega, Nat.cast_zero, zero_sub,
        Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_neg_one, add_zero, mul_one]
      simp [P]
    · simp only [psA, PowerSeries.coeff_mk, ↓reduceIte, le_refl,
        show ¬(2 ≤ 1) by omega, Nat.sub_self, add_zero, HPoly_def, GPoly_def, hev,
        show (2 * k + 1 - 1) / 2 = k by omega, Nat.cast_zero, zero_sub,
        Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_neg_one, add_zero, mul_one]
      have hcoeff : PowerSeries.coeff 1 (PowerSeries.C P * (1 - PowerSeries.X ^ 2)) = 0 := by
        rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]; simp
      rw [ite_eq_right (fun h ↦ absurd h Nat.one_ne_zero), hcoeff,
        show ((1 : ℕ) : ℤ) = 1 by rfl, Polynomial.Chebyshev.T_one, map_mul, map_ofNat]
      ring
    · simp only [psA, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        show 1 ≤ 2 by omega, show 2 ≤ 2 by omega, show 2 - 1 = 1 by omega, Nat.sub_self,
        HPoly_def, GPoly_def, hev, show (2 * k + 1 - 1) / 2 = k by omega,
        Nat.cast_one, Nat.cast_zero, zero_sub, Polynomial.Chebyshev.T_one,
        Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_neg_one, add_zero, mul_one]
      have hcoeff : PowerSeries.coeff 2 (PowerSeries.C P * (1 - PowerSeries.X ^ 2)) = -P := by
        rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]; simp
      have hT2 : Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ) = 2 * X ^ 2 - 1 := by
        have h := Polynomial.Chebyshev.T_add_two ℝ 0
        simp only [zero_add, Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_zero] at h
        have h' : Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ) = 2 * X * X - 1 := by exact_mod_cast h
        rw [h']; ring
      rw [hcoeff, hT2, map_mul, map_ofNat]; dsimp only [P]; ring
    · simp only [psA, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        show 1 ≤ j + 3 by omega, show 2 ≤ j + 3 by omega,
        show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
        HPoly_def, hev, show (2 * k + 1 - 1) / 2 = k by omega]
      have hcoeff : PowerSeries.coeff (j + 3) (PowerSeries.C P * (1 - PowerSeries.X ^ 2)) = 0 := by
        rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]; simp
      rw [hcoeff]
      have hT := Polynomial.Chebyshev.T_add_two ℝ ((j + 1 : ℕ) : ℤ)
      rw [show ((j + 1 : ℕ) : ℤ) + 2 = ((j + 3 : ℕ) : ℤ) by omega,
        show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by omega] at hT
      have hT_mul :
          C (2 * (-1 : ℝ) ^ k) * (1 - X ^ 2) ^ k * Polynomial.Chebyshev.T ℝ ((j + 3 : ℕ) : ℤ) -
          2 * X * (C (2 * (-1 : ℝ) ^ k) * (1 - X ^ 2) ^ k *
            Polynomial.Chebyshev.T ℝ ((j + 2 : ℕ) : ℤ)) +
          C (2 * (-1 : ℝ) ^ k) * (1 - X ^ 2) ^ k *
            Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ) =
          C (2 * (-1 : ℝ) ^ k) * (1 - X ^ 2) ^ k *
            (Polynomial.Chebyshev.T ℝ ((j + 3 : ℕ) : ℤ) -
              (2 * X * Polynomial.Chebyshev.T ℝ ((j + 2 : ℕ) : ℤ) -
                Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ))) := by ring
      rw [hT_mul, ← hT, sub_self, mul_zero]

private lemma psQ_mul_psD_iterate (A : PowerSeries ℝ[X]) (m : ℕ) :
    psQ * psD^[m] A -
        ((m : PowerSeries ℝ[X]) * PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) *
          (if m = 0 then 0 else psD^[m - 1] A) =
      psD^[m] (psQ * A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply' psD m A, Function.iterate_succ_apply' psD m (psQ * A),
      ← ih, psD_sub, psD_mul, psD_psQ, Nat.add_sub_cancel]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hD_zero : psD 0 = 0 := by ext n : 1; simp [coeff_psD]
    have hD2X : psD (PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) = 0 := by
      ext n : 1
      rw [coeff_psD, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      rcases n with _ | _ | _ <;> simp
    have hDnat : ∀ r : ℕ, psD (r : PowerSeries ℝ[X]) = 0 := fun r ↦ by
      ext n : 1
      rw [coeff_psD, show (r : PowerSeries ℝ[X]) = PowerSeries.C (r : ℝ[X]) by simp,
        PowerSeries.coeff_C]
      split_ifs <;> simp
    cases m with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, ↓reduceIte, sub_zero,
        Nat.zero_add, Nat.cast_one, one_mul, hD_zero]
      ring
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hDc : psD (((m' + 1 : ℕ) : PowerSeries ℝ[X]) *
          PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) = 0 := by
        rw [mul_assoc, psD_mul, hDnat, hD2X, zero_mul, mul_zero, add_zero]
      rw [psD_mul, hDc, zero_mul, zero_add,
        ← Function.iterate_succ_apply' psD m',
        Nat.cast_succ]
      push_cast; ring

private lemma psQ_pow_mul_psD_iterate (A : PowerSeries ℝ[X]) (m : ℕ) :
    psQ ^ (m + 1) * psD^[m] A =
      ∑ j ∈ range (m + 1),
        (((m ! / j ! : ℕ) : PowerSeries ℝ[X]) *
          (PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) ^ (m - j) * psQ ^ j) *
        psD^[j] (psQ * A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := psQ_mul_psD_iterate A (m + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep
    have hmul : psQ ^ (m + 2) * psD^[m + 1] A =
        ((m + 1 : ℕ) : PowerSeries ℝ[X]) * (PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) *
          (psQ ^ (m + 1) * psD^[m] A) +
        psQ ^ (m + 1) * psD^[m + 1] (psQ * A) := by
      have hpow : psQ ^ (m + 2) = psQ ^ (m + 1) * psQ := pow_succ psQ (m + 1)
      rw [hpow, mul_assoc]
      linear_combination psQ ^ (m + 1) * hstep
    rw [hmul, ih, Finset.mul_sum, Finset.sum_range_succ _ (m + 1)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hdiv : (m + 1) * (m ! / j !) = (m + 1)! / j ! := by
        rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hjm)]
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ, ← hdiv]
      push_cast; ring
    · rw [Nat.sub_self, pow_zero, Nat.div_self (Nat.factorial_pos _), Nat.cast_one, one_mul,
        one_mul]

private lemma taylor_scaled_eval (P : ℝ[X]) (m : ℕ) (hdeg : P.natDegree ≤ m) (u r : ℝ) :
    (∑ j ∈ range (m + 1),
        (((m ! / j ! : ℕ) : ℝ) * (2 * r) ^ (m - j) * (1 - 2 * u * r + r ^ 2) ^ j) *
          (Polynomial.derivative^[j] P).eval u) * (2 * r) ^ m =
      (m ! : ℝ) * (2 * r) ^ (2 * m) * P.eval ((1 + r ^ 2) / (2 * r)) := by
  by_cases hr : r = 0
  · subst hr
    cases m with
    | zero =>
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg]
      simp
    | succ m =>
      simp [zero_pow (Nat.succ_ne_zero _)]
  · have h2r : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr
    have hshift : u + (1 - 2 * u * r + r ^ 2) / (2 * r) = (1 + r ^ 2) / (2 * r) := by
      field_simp [h2r]; ring
    have htay := Polynomial.taylor_eval u P ((1 - 2 * u * r + r ^ 2) / (2 * r))
    rw [add_comm ((1 - 2 * u * r + r ^ 2) / (2 * r)) u, hshift] at htay
    have hsum : (Polynomial.taylor u P).eval ((1 - 2 * u * r + r ^ 2) / (2 * r)) =
        ∑ j ∈ range (m + 1),
          ((Polynomial.derivative^[j] P).eval u / (j ! : ℝ)) *
            ((1 - 2 * u * r + r ^ 2) / (2 * r)) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (n := m + 1)
        (by rw [Polynomial.natDegree_taylor]; omega)]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.taylor_coeff]
      have hev : (j ! : ℝ) * (Polynomial.hasseDeriv j P).eval u =
          (Polynomial.derivative^[j] P).eval u := by
        have h := congrArg (Polynomial.eval u)
          (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := j)) P)
        simpa [Polynomial.eval_smul, nsmul_eq_mul] using h
      have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      rw [← hev, mul_div_cancel_left₀ _ hjf]
    rw [← htay, hsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hdiv : ((m ! / j ! : ℕ) : ℝ) = (m ! : ℝ) / (j ! : ℝ) :=
      Nat.cast_div (Nat.factorial_dvd_factorial hjm) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
    rw [hdiv, div_pow, show (2 * r) ^ (2 * m) = (2 * r) ^ (m - j) * (2 * r) ^ j * (2 * r) ^ m by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hjm, ← two_mul m]]
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    field_simp [hjf, h2r]

private lemma iterate_derivative_natDegree (p : ℝ[X]) :
    Polynomial.derivative^[p.natDegree] p =
      Polynomial.C (((p.natDegree ! : ℕ) : ℝ) * p.leadingCoeff) := by
  ext m
  rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
  split_ifs with hm
  · subst hm; rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul, Polynomial.coeff_natDegree]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]

private lemma natDegree_one_sub_X_sq : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
  rw [sub_eq_add_neg, add_comm]
  exact (natDegree_add_eq_left_of_natDegree_lt (by simp)).trans (by simp)

private lemma leadingCoeff_one_sub_X_sq : (1 - X ^ 2 : ℝ[X]).leadingCoeff = -1 := by
  rw [Polynomial.leadingCoeff, natDegree_one_sub_X_sq, coeff_sub, coeff_one, coeff_X_pow]
  simp

private lemma iterate_derivative_GPoly_zero_aux {d : ℕ} (hd : 2 ≤ d) :
    Polynomial.derivative^[d - 1] (GPoly d 0) = Polynomial.C (((d - 1)! : ℕ) : ℝ) := by
  by_cases hev : Even d
  · obtain ⟨k, rfl⟩ := hev
    have hk : 1 ≤ k := by omega
    have hk_ev : Even (k + k) := ⟨k, rfl⟩
    simp only [GPoly_def, hk_ev, ↓reduceIte, show (k + k) / 2 - 1 = k - 1 by omega,
      Nat.zero_add, Nat.cast_one, Nat.cast_zero, Polynomial.Chebyshev.T_one,
      Polynomial.Chebyshev.T_zero]
    set P : ℝ[X] := (1 - X ^ 2) ^ (k - 1) * (X + 1)
    have hdeg : P.natDegree = 2 * k - 1 := by
      have h2 : ((1 - X ^ 2 : ℝ[X]) ^ (k - 1)).natDegree = 2 * (k - 1) := by
        rw [natDegree_pow, natDegree_one_sub_X_sq]; ring
      have h3 : (X + 1 : ℝ[X]).natDegree = 1 := by
        rw [show (1 : ℝ[X]) = C 1 by simp]; exact natDegree_X_add_C 1
      have hne1 : ((1 - X ^ 2 : ℝ[X]) ^ (k - 1)) ≠ 0 := by
        refine pow_ne_zero _ fun h0 ↦ ?_
        have := congrArg (eval (0 : ℝ)) h0; simp at this
      have hne2 : (X + 1 : ℝ[X]) ≠ 0 := by
        rw [show (1 : ℝ[X]) = C 1 by simp]; exact Polynomial.X_add_C_ne_zero 1
      rw [show P = (1 - X ^ 2) ^ (k - 1) * (X + 1) from rfl, natDegree_mul hne1 hne2, h2, h3]
      omega
    have hlc : P.leadingCoeff = (-1 : ℝ) ^ (k - 1) := by
      have hlcX1 : (X + 1 : ℝ[X]).leadingCoeff = 1 := by
        rw [show (1 : ℝ[X]) = C 1 by simp]; exact leadingCoeff_X_add_C 1
      rw [show P = (1 - X ^ 2) ^ (k - 1) * (X + 1) from rfl, leadingCoeff_mul, leadingCoeff_pow,
        leadingCoeff_one_sub_X_sq, hlcX1, mul_one]
    have hiter : Polynomial.derivative^[2 * k - 1] P =
        Polynomial.C ((((2 * k - 1)! : ℕ) : ℝ) * (-1 : ℝ) ^ (k - 1)) := by
      have h := iterate_derivative_natDegree P
      rwa [hdeg, hlc] at h
    rw [mul_assoc, show k + k - 1 = 2 * k - 1 by omega, Polynomial.iterate_derivative_C_mul,
      hiter, ← map_mul]
    congr 1
    calc (-1 : ℝ) ^ (k - 1) * ((((2 * k - 1)! : ℕ) : ℝ) * (-1 : ℝ) ^ (k - 1))
        = (((2 * k - 1)! : ℕ) : ℝ) * ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1)) := by ring
      _ = (((2 * k - 1)! : ℕ) : ℝ) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := Nat.not_even_iff_odd.mp hev
    simp only [GPoly_def, hev, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_zero, zero_sub, Polynomial.Chebyshev.U_zero,
      Polynomial.Chebyshev.U_neg_one, add_zero, mul_one]
    rw [show 2 * k / 2 = k by omega]
    set P : ℝ[X] := (1 - X ^ 2) ^ k
    have hdeg : P.natDegree = 2 * k := by
      rw [show P = (1 - X ^ 2) ^ k from rfl, natDegree_pow, natDegree_one_sub_X_sq]; ring
    have hlc : P.leadingCoeff = (-1 : ℝ) ^ k := by
      rw [show P = (1 - X ^ 2) ^ k from rfl, leadingCoeff_pow, leadingCoeff_one_sub_X_sq]
    have hiter : Polynomial.derivative^[2 * k] P =
        Polynomial.C ((((2 * k)! : ℕ) : ℝ) * (-1 : ℝ) ^ k) := by
      have h := iterate_derivative_natDegree P
      rwa [hdeg, hlc] at h
    rw [Polynomial.iterate_derivative_C_mul, hiter, ← map_mul]
    congr 1
    calc (-1 : ℝ) ^ k * ((((2 * k)! : ℕ) : ℝ) * (-1 : ℝ) ^ k)
        = (((2 * k)! : ℕ) : ℝ) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by ring
      _ = (((2 * k)! : ℕ) : ℝ) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma psQ_pow_mul_psD_psA {d : ℕ} (hd : 2 ≤ d) :
    psQ ^ d * psD^[d - 1] (psA d) =
      PowerSeries.C (C (((d - 1)! : ℕ) : ℝ)) * (1 - PowerSeries.X ^ 2) ^ d := by
  have h1 := psQ_pow_mul_psD_iterate (psA d) (d - 1)
  rw [show d - 1 + 1 = d by omega] at h1
  rw [h1, psQ_mul_psA hd]
  let lhs : PowerSeries ℝ[X] :=
    ∑ j ∈ range d,
      ((((d - 1)! / j ! : ℕ) : PowerSeries ℝ[X]) *
        (PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) ^ (d - 1 - j) * psQ ^ j) *
      psD^[j]
        (if Even d then
          PowerSeries.C (C ((-1 : ℝ) ^ (d / 2 - 1)) * (1 - X ^ 2) ^ (d / 2 - 1) * (X + 1)) *
            (1 - PowerSeries.X) ^ 2
        else
          PowerSeries.C (C ((-1 : ℝ) ^ ((d - 1) / 2)) * (1 - X ^ 2) ^ ((d - 1) / 2)) *
            (1 - PowerSeries.X ^ 2))
  let rhs : PowerSeries ℝ[X] :=
    PowerSeries.C (C (((d - 1)! : ℕ) : ℝ)) * (1 - PowerSeries.X ^ 2) ^ d
  change lhs = rhs
  set P : ℝ[X] :=
    if Even d then
      C ((-1 : ℝ) ^ (d / 2 - 1)) * (1 - X ^ 2) ^ (d / 2 - 1) * (X + 1)
    else
      C ((-1 : ℝ) ^ ((d - 1) / 2)) * (1 - X ^ 2) ^ ((d - 1) / 2)
  set S : PowerSeries ℝ[X] :=
    if Even d then (1 - PowerSeries.X) ^ 2 else 1 - PowerSeries.X ^ 2
  have hPS : (if Even d then
        PowerSeries.C (C ((-1 : ℝ) ^ (d / 2 - 1)) * (1 - X ^ 2) ^ (d / 2 - 1) * (X + 1)) *
          (1 - PowerSeries.X) ^ 2
      else
        PowerSeries.C (C ((-1 : ℝ) ^ ((d - 1) / 2)) * (1 - X ^ 2) ^ ((d - 1) / 2)) *
          (1 - PowerSeries.X ^ 2)) = PowerSeries.C P * S := by
    by_cases hev : Even d <;> simp [P, S, hev]
  have hDS : psD S = 0 := by
    ext n : 1; rw [coeff_psD]
    by_cases hev : Even d
    · simp only [S, hev, ↓reduceIte, sub_sq, one_pow, mul_one, map_add, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      have h2X : PowerSeries.coeff n (2 * PowerSeries.X : PowerSeries ℝ[X]) =
          if n = 1 then 2 else 0 := by
        rw [show (2 : PowerSeries ℝ[X]) * PowerSeries.X =
          PowerSeries.C (2 : ℝ[X]) * PowerSeries.X by rw [map_ofNat], PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X]
        cases n <;> simp
      rw [h2X]; rcases n with _ | _ | _ | _ <;> simp
    · simp only [S, hev, ↓reduceIte, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      rcases n with _ | _ | _ | _ <;> simp
  have hD_CS : ∀ j : ℕ,
      psD^[j] (PowerSeries.C P * S) = PowerSeries.C (Polynomial.derivative^[j] P) * S := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, psD_mul, hDS, mul_zero,
        add_zero]
      congr 1
      ext n : 1; rw [coeff_psD, PowerSeries.coeff_C, PowerSeries.coeff_C]
      split_ifs <;> simp
  have hlhs_eq : lhs = (∑ j ∈ range d,
      (((d - 1)! / j ! : ℕ) : PowerSeries ℝ[X]) *
        (PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) ^ (d - 1 - j) * psQ ^ j *
        PowerSeries.C (Polynomial.derivative^[j] P)) * S := by
    dsimp only [lhs]; rw [hPS, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hD_CS j]; ring
  let Qp : Polynomial ℝ[X] := 1 - Polynomial.C (2 * X) * Polynomial.X + Polynomial.X ^ 2
  let Sp : Polynomial ℝ[X] := if Even d then (1 - Polynomial.X) ^ 2 else 1 - Polynomial.X ^ 2
  let Lp : Polynomial ℝ[X] :=
    (∑ j ∈ range d,
      (((d - 1)! / j ! : ℕ) : Polynomial ℝ[X]) *
        (Polynomial.C (2 : ℝ[X]) * Polynomial.X) ^ (d - 1 - j) * Qp ^ j *
        Polynomial.C (Polynomial.derivative^[j] P)) * Sp
  let Rp : Polynomial ℝ[X] :=
    Polynomial.C (C (((d - 1)! : ℕ) : ℝ)) * (1 - Polynomial.X ^ 2) ^ d
  have hQcoe : (Qp : PowerSeries ℝ[X]) = psQ := by
    simp [Qp, psQ, Polynomial.coe_C, Polynomial.coe_X]
  have hScoe : (Sp : PowerSeries ℝ[X]) = S := by
    by_cases hev : Even d <;> simp [Sp, S, hev, Polynomial.coe_X]
  have hL_coe : (Lp : PowerSeries ℝ[X]) = lhs := by
    rw [hlhs_eq]
    have hsum_coe : ((∑ j ∈ range d,
        (((d - 1)! / j ! : ℕ) : Polynomial ℝ[X]) *
          (Polynomial.C (2 : ℝ[X]) * Polynomial.X) ^ (d - 1 - j) * Qp ^ j *
          Polynomial.C (Polynomial.derivative^[j] P) : Polynomial ℝ[X]) : PowerSeries ℝ[X]) =
        ∑ j ∈ range d,
          (((d - 1)! / j ! : ℕ) : PowerSeries ℝ[X]) *
            (PowerSeries.C (2 : ℝ[X]) * PowerSeries.X) ^ (d - 1 - j) * psQ ^ j *
            PowerSeries.C (Polynomial.derivative^[j] P) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_mul, map_mul, map_natCast, map_pow, map_pow]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, hQcoe]
    rw [Polynomial.coe_mul, hsum_coe, hScoe]
  have hR_coe : (Rp : PowerSeries ℝ[X]) = rhs := by
    dsimp only [Rp, rhs]
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  rw [← hL_coe, ← hR_coe]
  congr 1
  have hdegP : P.natDegree ≤ d - 1 := by
    by_cases hev : Even d
    · simp only [P, hev, ↓reduceIte]
      obtain ⟨k, hk⟩ := hev
      have hk1 : 1 ≤ k := by omega
      have hdiv : d / 2 - 1 = k - 1 := by omega
      rw [hdiv]
      refine natDegree_mul_le.trans ?_
      have hX1 : (X + 1 : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      have hpow : ((1 - X ^ 2 : ℝ[X]) ^ (k - 1)).natDegree ≤ 2 * (k - 1) :=
        natDegree_pow_le.trans (by rw [natDegree_one_sub_X_sq, Nat.mul_comm])
      have hc : (C ((-1 : ℝ) ^ (k - 1)) * (1 - X ^ 2) ^ (k - 1)).natDegree ≤ 2 * (k - 1) :=
        (natDegree_C_mul_le _ _).trans hpow
      omega
    · simp only [P, hev, ↓reduceIte]
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
      have hdiv : (d - 1) / 2 = k := by omega
      rw [hdiv]
      have hpow : ((1 - X ^ 2 : ℝ[X]) ^ k).natDegree ≤ 2 * k :=
        natDegree_pow_le.trans (by rw [natDegree_one_sub_X_sq, Nat.mul_comm])
      refine (natDegree_C_mul_le _ _).trans (hpow.trans (by omega))
  suffices hmap : ∀ u : ℝ, Lp.map (Polynomial.evalRingHom u) = Rp.map (Polynomial.evalRingHom u) by
    ext n m
    have hfun : Lp.coeff n = Rp.coeff n := by
      apply Polynomial.funext; intro u
      have hu := congrArg (fun q : ℝ[X] ↦ q.coeff n) (hmap u)
      simpa [Polynomial.coeff_map] using hu
    rw [hfun]
  intro u
  apply Polynomial.funext
  intro r
  by_cases hr : r = 0
  · subst hr
    simp only [Lp, Rp, Qp, Sp, Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_natCast, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.coe_evalRingHom,
      mul_zero, zero_pow two_ne_zero, sub_zero, add_zero, one_pow, mul_one]
    have hSp0 : ((if Even d then (1 - Polynomial.X : Polynomial ℝ[X]) ^ 2
        else 1 - Polynomial.X ^ 2).map (Polynomial.evalRingHom u)).eval 0 = 1 := by
      split_ifs <;> simp
    rw [hSp0, mul_one, Finset.sum_eq_single (d - 1)]
    · rw [Nat.sub_self, pow_zero, mul_one, Nat.div_self (Nat.factorial_pos _), Nat.cast_one,
        one_mul]
      have hP_eq : P = GPoly d 0 := by
        by_cases hev : Even d <;> simp [P, GPoly_def, hev]
      rw [hP_eq, iterate_derivative_GPoly_zero_aux hd, eval_C]
    · intro j hj _
      have hlt : j < d - 1 := by have := mem_range.mp hj; omega
      simp [show d - 1 - j ≠ 0 by omega]
    · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
  · have h2r : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr
    have h2rp : (2 * r) ^ (d - 1) ≠ 0 := pow_ne_zero _ h2r
    apply mul_right_cancel₀ h2rp
    have hevL : (Lp.map (Polynomial.evalRingHom u)).eval r =
        (∑ j ∈ range d,
          (((d - 1)! / j ! : ℕ) : ℝ) * (2 * r) ^ (d - 1 - j) * (1 - 2 * u * r + r ^ 2) ^ j *
            (Polynomial.derivative^[j] P).eval u) *
        (if Even d then (1 - r) ^ 2 else 1 - r ^ 2) := by
      simp only [Lp, Qp, Sp, Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_natCast, Polynomial.eval_mul, Polynomial.eval_finsetSum,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.coe_evalRingHom,
        Polynomial.eval_ofNat]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine sum_congr rfl fun j _ ↦ ?_; ring
      · split_ifs <;> simp
    have hevR : (Rp.map (Polynomial.evalRingHom u)).eval r =
        (((d - 1)! : ℕ) : ℝ) * (1 - r ^ 2) ^ d := by
      simp [Rp]
    rw [hevL, hevR, mul_right_comm]
    have htay := taylor_scaled_eval P (d - 1) hdegP u r
    rw [show d - 1 + 1 = d by omega] at htay
    rw [htay]
    have h1sub : 1 - ((1 + r ^ 2) / (2 * r)) ^ 2 = -((1 - r ^ 2) ^ 2 / (4 * r ^ 2)) := by
      field_simp [h2r]; ring
    have hadd1 : (1 + r ^ 2) / (2 * r) + 1 = (1 + r) ^ 2 / (2 * r) := by
      field_simp [h2r]; ring
    by_cases hev : Even d
    · obtain ⟨k, rfl⟩ := hev
      have hk : 1 ≤ k := by omega
      have hk_ev : Even (k + k) := ⟨k, rfl⟩
      simp only [P, hk_ev, ↓reduceIte, show (k + k) / 2 - 1 = k - 1 by omega,
        eval_mul, eval_add, eval_sub, eval_one, eval_pow, eval_C, eval_X, h1sub, hadd1]
      have hneg_pow : (-((1 - r ^ 2) ^ 2 / (4 * r ^ 2))) ^ (k - 1) =
          (-1 : ℝ) ^ (k - 1) * ((1 - r ^ 2) ^ (2 * (k - 1)) / (2 * r) ^ (2 * (k - 1))) := by
        rw [neg_eq_neg_one_mul, mul_pow, div_pow, ← pow_mul,
          show 4 * r ^ 2 = (2 * r) ^ 2 by ring, ← pow_mul]
      rw [hneg_pow]
      have hpow1 : (2 * r) ^ (2 * (k + k - 1)) =
          (2 * r) ^ (2 * (k - 1)) * (2 * r) * (2 * r) ^ (k + k - 1) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      have hpow2 : (1 - r ^ 2) ^ (k + k) =
          (1 - r ^ 2) ^ (2 * (k - 1)) * ((1 + r) ^ 2 * (1 - r) ^ 2) := by
        rw [show (1 + r) ^ 2 * (1 - r) ^ 2 = (1 - r ^ 2) ^ 2 by ring, ← pow_add]
        congr 1; omega
      have hsign_sq : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hpow1, hpow2]
      have h2rk : (2 * r) ^ (2 * (k - 1)) ≠ 0 := pow_ne_zero _ h2r
      apply mul_right_cancel₀ (mul_ne_zero h2rk h2r)
      calc (((k + k - 1)! : ℕ) : ℝ) *
              ((2 * r) ^ (2 * (k - 1)) * (2 * r) * (2 * r) ^ (k + k - 1)) *
              ((-1 : ℝ) ^ (k - 1) *
                ((-1 : ℝ) ^ (k - 1) * ((1 - r ^ 2) ^ (2 * (k - 1)) / (2 * r) ^ (2 * (k - 1)))) *
                ((1 + r) ^ 2 / (2 * r))) * (1 - r) ^ 2 * ((2 * r) ^ (2 * (k - 1)) * (2 * r))
          = (((k + k - 1)! : ℕ) : ℝ) * (2 * r) ^ (2 * (k - 1)) * (2 * r) *
              (2 * r) ^ (k + k - 1) * ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1)) *
              (((1 - r ^ 2) ^ (2 * (k - 1)) / (2 * r) ^ (2 * (k - 1))) * (2 * r) ^ (2 * (k - 1))) *
              (((1 + r) ^ 2 / (2 * r)) * (2 * r)) * (1 - r) ^ 2 := by ring
        _ = (((k + k - 1)! : ℕ) : ℝ) *
              ((1 - r ^ 2) ^ (2 * (k - 1)) * ((1 + r) ^ 2 * (1 - r) ^ 2)) *
              (2 * r) ^ (k + k - 1) * ((2 * r) ^ (2 * (k - 1)) * (2 * r)) := by
              rw [hsign_sq, div_mul_cancel₀ _ h2rk, div_mul_cancel₀ _ h2r]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := Nat.not_even_iff_odd.mp hev
      simp only [P, hev, ↓reduceIte, Nat.add_sub_cancel,
        eval_mul, eval_sub, eval_one, eval_pow, eval_C, eval_X, h1sub]
      rw [show 2 * k / 2 = k by omega]
      have hneg_pow : (-((1 - r ^ 2) ^ 2 / (4 * r ^ 2))) ^ k =
          (-1 : ℝ) ^ k * ((1 - r ^ 2) ^ (2 * k) / (2 * r) ^ (2 * k)) := by
        rw [neg_eq_neg_one_mul, mul_pow, div_pow, ← pow_mul,
          show 4 * r ^ 2 = (2 * r) ^ 2 by ring, ← pow_mul]
      rw [hneg_pow]
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hpow1 : (2 * r) ^ (2 * (2 * k)) = (2 * r) ^ (2 * k) * (2 * r) ^ (2 * k) := by
        rw [← pow_add, ← two_mul (2 * k)]
      have hpow2 : (1 - r ^ 2) ^ (2 * k + 1) = (1 - r ^ 2) ^ (2 * k) * (1 - r ^ 2) :=
        pow_succ _ _
      rw [hpow1, hpow2]
      have h2rk : (2 * r) ^ (2 * k) ≠ 0 := pow_ne_zero _ h2r
      apply mul_right_cancel₀ h2rk
      calc (((2 * k)! : ℕ) : ℝ) * ((2 * r) ^ (2 * k) * (2 * r) ^ (2 * k)) *
              ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ((1 - r ^ 2) ^ (2 * k) / (2 * r) ^ (2 * k)))) *
              (1 - r ^ 2) * (2 * r) ^ (2 * k)
          = (((2 * k)! : ℕ) : ℝ) * (2 * r) ^ (2 * k) * (2 * r) ^ (2 * k) *
              ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              (((1 - r ^ 2) ^ (2 * k) / (2 * r) ^ (2 * k)) * (2 * r) ^ (2 * k)) *
              (1 - r ^ 2) := by ring
        _ = (((2 * k)! : ℕ) : ℝ) * ((1 - r ^ 2) ^ (2 * k) * (1 - r ^ 2)) *
              (2 * r) ^ (2 * k) * (2 * r) ^ (2 * k) := by
              rw [hsign, div_mul_cancel₀ _ h2rk]; ring

private lemma psQ_isUnit : IsUnit psQ := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hc : PowerSeries.constantCoeff psQ = 1 := by
    simp [psQ, PowerSeries.constantCoeff_X]
  rw [hc]; exact isUnit_one

private lemma psD_iterate_psA_eq_hPoly {d : ℕ} (hd : 2 ≤ d) :
    psD^[d - 1] (psA d) = PowerSeries.mk (fun n ↦ hPoly d n) := by
  have h1 := psQ_pow_mul_psD_psA hd
  have h2 := psQ_pow_mul_hPoly_eq (by omega : 1 ≤ d)
  have hu : IsUnit (psQ ^ d) := psQ_isUnit.pow d
  exact hu.mul_left_cancel (h1.trans h2.symm)

/-- The `(d - 1)`-th derivative of `GPoly d 0` equals `hPoly d 0 = (d - 1)!` for `2 ≤ d`. -/
theorem iterate_derivative_GPoly_zero {d : ℕ} (hd : 2 ≤ d) :
    Polynomial.derivative^[d - 1] (GPoly d 0) = hPoly d 0 := by
  have h := congrArg (PowerSeries.coeff 0) (psD_iterate_psA_eq_hPoly hd)
  simpa [psD_iterate_coeff, psA] using h

/-- **Derivative identity for $H_{n,d}$**: for `2 ≤ d` and `1 ≤ n`,
`Polynomial.derivative^[d - 1] (HPoly d n) = hPoly d n`. -/
theorem iterate_derivative_HPoly {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    Polynomial.derivative^[d - 1] (HPoly d n) = hPoly d n := by
  have h := congrArg (PowerSeries.coeff n) (psD_iterate_psA_eq_hPoly hd)
  simpa [psD_iterate_coeff, psA, show n ≠ 0 by omega] using h

/-- **Derivative identity for $G_{n,d}$**: for `2 ≤ d` and any `n : ℕ`,
`Polynomial.derivative^[d - 1] (GPoly d n) = ∑ m ∈ range (n + 1), hPoly d m`. -/
theorem iterate_derivative_GPoly {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Polynomial.derivative^[d - 1] (GPoly d n) = ∑ m ∈ Finset.range (n + 1), hPoly d m := by
  have hit_add : ∀ (m : ℕ) (p q : ℝ[X]),
      Polynomial.derivative^[m] (p + q) =
        Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
    intro m
    induction m with
    | zero => intro p q; rfl
    | succ m ih =>
      intro p q
      simp only [Function.iterate_succ_apply', derivative_add, ih]
  induction n with
  | zero =>
    rw [range_one, sum_singleton, iterate_derivative_GPoly_zero hd]
  | succ n ih =>
    have hsplit : GPoly d (n + 1) = GPoly d n + HPoly d (n + 1) := by
      have h := GPoly_sub_eq_HPoly hd (by omega : 1 ≤ n + 1)
      rw [Nat.add_sub_cancel] at h
      linear_combination h
    rw [hsplit, hit_add, ih, iterate_derivative_HPoly hd (by omega),
      Finset.sum_range_succ _ (n + 1)]

end DerivativePowerSeries

end Papers.arxiv_2208_02167

end
