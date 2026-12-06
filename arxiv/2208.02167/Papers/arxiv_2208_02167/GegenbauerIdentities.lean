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

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gegenbauer Polynomial Conventions, Normalized Shift, and `h_{n,d}` Generating Function

Develops the integer-indexed Gegenbauer polynomials `gegenbauerZ`, normalized polynomials
$Z_n^\lambda$ (`normalizedGegenbauer`), weight normalization constants $c_\lambda$
(`gegenbauerNormConst`), weighted orthogonality, the Szegő shift identity, and the polynomials
$h_{n,d}$ and $f_{n,d}$ with their generating function and uniform bounds.

## Main declarations

* `gegenbauerZ`, `normalizedGegenbauer`,
  `gegenbauerNormConst`, `gegenbauerNormConst_pos`,
  `gegenbauerNormConst_nat`, `gegenbauerNormConst_half`,
  `integral_gegenbauerWeight_eq_inv_normConst`,
  `gegenbauer_orthogonality_Z`, `gegenbauer_shift_sub`,
  `normalizedGegenbauer_eq_gegenbauerZ_sub`.
* `hPoly`, `fPoly`, `hPoly_eq_fPoly_sub`,
  `hPoly_eq_sum_normalizedGegenbauer`, `hPoly_two_eq_chebyshevU`,
  `hPoly_zero`, `hPoly_eval_neg`, `natDegree_hPoly`,
  `abs_eval_hPoly_le`, `hasSum_hPoly_mul_pow`,
  `tsum_hPoly_mul_pow`.

## Source correspondence

* `main.tex` (Section 2 and Section 3):
  - Gegenbauer conventions ($c_\lambda$, $Z_n^\lambda$, $C_n^\lambda = 0$ for $n < 0$, Szegő shift):
    `gegenbauerZ`, `normalizedGegenbauer`,
    `gegenbauerNormConst`, `integral_gegenbauerWeight_eq_inv_normConst`,
    `gegenbauer_orthogonality_Z`, `gegenbauer_shift_sub`.
  - Lemma 2.3 ($h_{n,d}$ and $f_{n,d}$, `main.tex` lines 388–405): `hPoly`, `fPoly`,
    `hPoly_eq_fPoly_sub`, `hPoly_eq_sum_normalizedGegenbauer`.
  - Lemma 2.4 (Eq. (2.8), `main.tex` line 446): `hasSum_hPoly_mul_pow`,
    `tsum_hPoly_mul_pow`.
  - Orthogonality (Eq. (3.7), `main.tex` line 708): `gegenbauer_orthogonality_Z`.

-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2208_02167

section GegenbauerConventions

/-- Integer-indexed classical Gegenbauer polynomial: equals `Polynomial.gegenbauerPoly ℝ lam n`
for `0 ≤ n` and `0` for `n < 0`. -/
@[expose]
def gegenbauerZ (lam : ℝ) (n : ℤ) : ℝ[X] :=
  if 0 ≤ n then Polynomial.gegenbauerPoly ℝ lam n.toNat else 0

/-- Definitional unfolding of `gegenbauerZ`. -/
theorem gegenbauerZ_def (lam : ℝ) (n : ℤ) :
    gegenbauerZ lam n = if 0 ≤ n then Polynomial.gegenbauerPoly ℝ lam n.toNat else 0 := rfl

/-- Evaluation of `gegenbauerZ` at a cast natural index `(n : ℤ)`. -/
@[grind =]
theorem gegenbauerZ_ofNat (lam : ℝ) (n : ℕ) :
    gegenbauerZ lam (n : ℤ) = Polynomial.gegenbauerPoly ℝ lam n := by
  simp [gegenbauerZ_def]

@[simp, grind =]
theorem gegenbauerZ_of_nonneg (lam : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    gegenbauerZ lam n = Polynomial.gegenbauerPoly ℝ lam n.toNat := by
  simp [gegenbauerZ_def, hn]

@[simp, grind =]
theorem gegenbauerZ_of_neg (lam : ℝ) {n : ℤ} (hn : n < 0) :
    gegenbauerZ lam n = 0 := by
  simp [gegenbauerZ_def, not_le.mpr hn]

/-- `gegenbauerZ` at index `0` equals the constant polynomial `1`. -/
@[grind =]
theorem gegenbauerZ_zero (lam : ℝ) : gegenbauerZ lam 0 = 1 := by
  simp

/-- Normalized Gegenbauer polynomial $Z_n^\lambda(t) = \frac{n + \lambda}{\lambda} C_n^\lambda(t)$
for integer `n` (vanishing for `n < 0`). -/
@[expose]
def normalizedGegenbauer (lam : ℝ) (n : ℤ) : ℝ[X] :=
  Polynomial.C (((n : ℝ) + lam) / lam) * gegenbauerZ lam n

/-- Definitional unfolding of `normalizedGegenbauer`. -/
theorem normalizedGegenbauer_def (lam : ℝ) (n : ℤ) :
    normalizedGegenbauer lam n = Polynomial.C (((n : ℝ) + lam) / lam) * gegenbauerZ lam n := rfl

/-- `normalizedGegenbauer` at a cast natural index `(n : ℤ)`. -/
@[grind =]
theorem normalizedGegenbauer_ofNat (lam : ℝ) (n : ℕ) :
    normalizedGegenbauer lam (n : ℤ) =
      Polynomial.C (((n : ℝ) + lam) / lam) * Polynomial.gegenbauerPoly ℝ lam n := by
  simp [normalizedGegenbauer_def]

@[simp, grind =]
theorem normalizedGegenbauer_of_nonneg (lam : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    normalizedGegenbauer lam n =
      Polynomial.C (((n : ℝ) + lam) / lam) * Polynomial.gegenbauerPoly ℝ lam n.toNat := by
  simp [normalizedGegenbauer_def, hn]

@[simp, grind =]
theorem normalizedGegenbauer_of_neg (lam : ℝ) {n : ℤ} (hn : n < 0) :
    normalizedGegenbauer lam n = 0 := by
  simp [normalizedGegenbauer_def, hn]

/-- Evaluation of `normalizedGegenbauer lam (n : ℤ)` at `t : ℝ`. -/
@[grind =]
theorem eval_normalizedGegenbauer_ofNat (lam : ℝ) (n : ℕ) (t : ℝ) :
    (normalizedGegenbauer lam (n : ℤ)).eval t =
      (((n : ℝ) + lam) / lam) * (Polynomial.gegenbauerPoly ℝ lam n).eval t := by
  simp

/-- Gegenbauer weight normalization constant
$c_\lambda = \Gamma(\lambda + 1) / (\Gamma(1/2)\,\Gamma(\lambda + 1/2))$ satisfying
$c_\lambda \int_{-1}^1 (1 - t^2)^{\lambda - 1/2}\,dt = 1$ for $\lambda > 0$. -/
@[expose]
def gegenbauerNormConst (lam : ℝ) : ℝ :=
  Real.Gamma (lam + 1) / (Real.Gamma (1 / 2) * Real.Gamma (lam + 1 / 2))

/-- Definitional unfolding of `gegenbauerNormConst`. -/
theorem gegenbauerNormConst_def (lam : ℝ) :
    gegenbauerNormConst lam =
      Real.Gamma (lam + 1) / (Real.Gamma (1 / 2) * Real.Gamma (lam + 1 / 2)) := rfl

/-- Strict positivity of `gegenbauerNormConst lam` for `0 < lam`. -/
theorem gegenbauerNormConst_pos {lam : ℝ} (hlam : 0 < lam) : 0 < gegenbauerNormConst lam := by
  rw [gegenbauerNormConst_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Reciprocal normalization constant at integer parameter `lam = d - 1` (`d ≥ 2`):
`c_{d-1}^{-1} = Γ(1/2) * Γ(d - 1/2) / (d - 1)!`. -/
theorem gegenbauerNormConst_nat {d : ℕ} (hd : 2 ≤ d) :
    (gegenbauerNormConst ((d : ℝ) - 1))⁻¹ =
      Real.Gamma (1 / 2) * Real.Gamma ((d : ℝ) - 1 / 2) / (((d - 1)! : ℕ) : ℝ) := by
  have hd_eq : ((d : ℝ) - 1) + 1 = (((d - 1 : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [gegenbauerNormConst_def, inv_div, hd_eq, Real.Gamma_nat_eq_factorial,
    show ((d : ℝ) - 1) + 1 / 2 = (d : ℝ) - 1 / 2 by ring]

/-- Normalization constant at half-integer parameter `lam = (d - 1) / 2` (`1 ≤ d`):
`c_{(d-1)/2} = Γ((d + 1) / 2) / (√π * Γ(d / 2))`. -/
theorem gegenbauerNormConst_half {d : ℕ} (hd : 1 ≤ d) :
    gegenbauerNormConst (((d : ℝ) - 1) / 2) =
      Real.Gamma (((d : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden : Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.Gamma_pos_of_pos hd_pos).ne'
  rw [eq_div_iff hden, gegenbauerNormConst_def, Real.Gamma_one_half_eq,
    show ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 by ring,
    show ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 by ring,
    div_mul_cancel₀ _ hden]

/-- Normalization of the Gegenbauer weight on `[-1, 1]` for `0 < lam`:
`∫ t in -1..1, (1 - t^2)^(lam - 1/2) = (gegenbauerNormConst lam)⁻¹`. -/
theorem integral_gegenbauerWeight_eq_inv_normConst {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) = (gegenbauerNormConst lam)⁻¹ := by
  have hsq := Polynomial.integral_gegenbauerPoly_sq hlam 0
  simp only [Polynomial.gegenbauerPoly_zero, eval_one, one_pow, mul_one, Nat.cast_zero, zero_add,
    Nat.factorial_zero, Nat.cast_one, one_mul] at hsq
  rw [hsq, gegenbauerNormConst_def, inv_div]
  have hdup := Real.Gamma_mul_Gamma_add_half lam
  have hG1 : Real.Gamma (lam + 1) = lam * Real.Gamma lam := Real.Gamma_add_one hlam.ne'
  have h2pow : (2 : ℝ) ^ (1 - 2 * lam) * (2 : ℝ) ^ (2 * lam - 1) = 1 := by
    rw [← Real.rpow_add two_pos, show 1 - 2 * lam + (2 * lam - 1) = 0 by ring, Real.rpow_zero]
  have hΓlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2lam : Real.Gamma (2 * lam) =
      (2 : ℝ) ^ (2 * lam - 1) *
        (Real.Gamma lam * Real.Gamma (lam + 1 / 2)) / Real.sqrt Real.pi := by
    refine (eq_div_iff hsqrt).mpr ?_
    calc Real.Gamma (2 * lam) * Real.sqrt Real.pi
        = Real.Gamma (2 * lam) * (2 ^ (1 - 2 * lam) * 2 ^ (2 * lam - 1)) * Real.sqrt Real.pi := by
            rw [h2pow, mul_one]
      _ = 2 ^ (2 * lam - 1) * (Real.Gamma (2 * lam) * 2 ^ (1 - 2 * lam) * Real.sqrt Real.pi) := by
            ring
      _ = 2 ^ (2 * lam - 1) * (Real.Gamma lam * Real.Gamma (lam + 1 / 2)) := by rw [← hdup]
  rw [hG1, Real.Gamma_one_half_eq, h2lam]
  have hpi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
    (Real.mul_self_sqrt Real.pi_pos.le).symm
  rw [div_eq_div_iff (mul_ne_zero hlam.ne' (pow_ne_zero 2 hΓlam)) (mul_ne_zero hlam.ne' hΓlam)]
  calc Real.pi * (2 : ℝ) ^ (1 - 2 * lam) *
          ((2 : ℝ) ^ (2 * lam - 1) * (Real.Gamma lam * Real.Gamma (lam + 1 / 2)) /
            Real.sqrt Real.pi) * (lam * Real.Gamma lam)
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) *
          ((2 : ℝ) ^ (1 - 2 * lam) * (2 : ℝ) ^ (2 * lam - 1)) *
          (Real.Gamma (lam + 1 / 2) * (lam * Real.Gamma lam ^ 2)) / Real.sqrt Real.pi := by
          rw [← hpi]; ring
    _ = Real.sqrt Real.pi * Real.Gamma (lam + 1 / 2) * (lam * Real.Gamma lam ^ 2) *
          (Real.sqrt Real.pi / Real.sqrt Real.pi) := by
          rw [h2pow, mul_one]; ring
    _ = Real.sqrt Real.pi * Real.Gamma (lam + 1 / 2) * (lam * Real.Gamma lam ^ 2) := by
          rw [div_self hsqrt, mul_one]

/-- Weighted orthogonality of normalized Gegenbauer polynomials on `[-1, 1]` for `0 < lam`:
`c_λ * ∫ t in -1..1, (C_n^λ(t) / C_n^λ(1)) * Z_m^λ(t) * (1 - t^2)^(λ - 1/2) = δ_{n,m}`. -/
theorem gegenbauer_orthogonality_Z {lam : ℝ} (hlam : 0 < lam) (n m : ℕ) :
    gegenbauerNormConst lam *
        ∫ t in (-1 : ℝ)..1,
          ((Polynomial.gegenbauerPoly ℝ lam n).eval t /
            (Polynomial.gegenbauerPoly ℝ lam n).eval 1) *
          (normalizedGegenbauer lam m).eval t *
          (1 - t ^ 2) ^ (lam - 1 / 2) =
      if n = m then 1 else 0 := by
  have heval : ∀ t : ℝ,
      ((Polynomial.gegenbauerPoly ℝ lam n).eval t /
        (Polynomial.gegenbauerPoly ℝ lam n).eval 1) *
      (normalizedGegenbauer lam m).eval t *
      (1 - t ^ 2) ^ (lam - 1 / 2) =
      (((m : ℝ) + lam) / (lam * (Polynomial.gegenbauerPoly ℝ lam n).eval 1)) *
        ((1 - t ^ 2) ^ (lam - 1 / 2) *
          (Polynomial.gegenbauerPoly ℝ lam n).eval t *
          (Polynomial.gegenbauerPoly ℝ lam m).eval t) := by
    intro t; rw [eval_normalizedGegenbauer_ofNat]; ring
  simp_rw [heval, intervalIntegral.integral_const_mul]
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte]
    have hsq := Polynomial.integral_gegenbauerPoly_sq hlam n
    have hcongr : ∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) ^ (lam - 1 / 2) * (Polynomial.gegenbauerPoly ℝ lam n).eval t *
          (Polynomial.gegenbauerPoly ℝ lam n).eval t =
        ∫ t in (-1 : ℝ)..1,
          (1 - t ^ 2) ^ (lam - 1 / 2) * ((Polynomial.gegenbauerPoly ℝ lam n).eval t) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr, hsq, Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam n]
    have h0 := integral_gegenbauerWeight_eq_inv_normConst hlam
    have hsq0 := Polynomial.integral_gegenbauerPoly_sq hlam 0
    simp only [Polynomial.gegenbauerPoly_zero, eval_one, one_pow, mul_one, Nat.cast_zero,
      zero_add, Nat.factorial_zero, Nat.cast_one, one_mul] at hsq0
    have hc_inv : (gegenbauerNormConst lam)⁻¹ =
        Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma (2 * lam) / (lam * Real.Gamma lam ^ 2) := by
      rw [← h0, hsq0]
    have hc : gegenbauerNormConst lam =
        lam * Real.Gamma lam ^ 2 / (Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma (2 * lam)) := by
      rw [← inv_inv (gegenbauerNormConst lam), hc_inv, inv_div]
    rw [hc]
    have hΓlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hΓ2lam : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓn2lam : Real.Gamma ((n : ℝ) + 2 * lam) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hnlam : (n : ℝ) + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2p : (2 : ℝ) ^ (1 - 2 * lam) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [hlam.ne', hΓlam, hΓ2lam, hΓn2lam, hnf, hnlam, Real.pi_pos.ne', h2p]
  · simp only [hnm, ↓reduceIte, Polynomial.integral_gegenbauerPoly_mul_eq_zero hlam hnm, mul_zero]

private lemma gegenbauer_shift_aux (lam : ℝ) (n : ℕ) :
    (C ((n : ℝ) + lam) * Polynomial.gegenbauerPoly ℝ lam n =
      C lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) n -
        gegenbauerZ (lam + 1) ((n : ℤ) - 2))) ∧
    (C ((n : ℝ) + 2 * lam) * Polynomial.gegenbauerPoly ℝ lam n =
      C (2 * lam) * (Polynomial.gegenbauerPoly ℝ (lam + 1) n -
        if n = 0 then 0 else X * Polynomial.gegenbauerPoly ℝ (lam + 1) (n - 1))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      constructor
      · simp [gegenbauerZ_of_neg]
      · simp
    | 1 =>
      constructor
      · have hneg : gegenbauerZ (lam + 1) ((1 : ℤ) - 2) = 0 := gegenbauerZ_of_neg _ (by omega)
        simp only [Nat.cast_one, hneg, sub_zero, Polynomial.gegenbauerPoly_one,
          map_add, map_mul, map_ofNat, map_one]; ring
      · simp only [Nat.cast_one, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self,
          Polynomial.gegenbauerPoly_one, Polynomial.gegenbauerPoly_zero, mul_one,
          map_add, map_mul, map_ofNat, map_one]; ring
    | k + 2 =>
      have hn2 : (C ((k : ℝ) + 2) : ℝ[X]) ≠ 0 := by
        rw [Ne, C_eq_zero]; positivity
      have hrec := Polynomial.gegenbauerPoly_recurrence ℝ lam k
      rw [smul_eq_C_mul] at hrec
      have hrec1 := Polynomial.gegenbauerPoly_recurrence ℝ (lam + 1) k
      rw [smul_eq_C_mul] at hrec1
      have hA1 := (ih (k + 1) (by omega)).1
      have hB0 := (ih k (by omega)).2
      have hcore : C ((k : ℝ) + 2) * Polynomial.gegenbauerPoly ℝ lam (k + 2) =
          C (2 * lam) * (X * Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1) -
            Polynomial.gegenbauerPoly ℝ (lam + 1) k) := by
        have hstep : C (2 * ((k : ℝ) + 1 + lam)) * X * Polynomial.gegenbauerPoly ℝ lam (k + 1) =
            C 2 * X * (C (((k + 1 : ℕ) : ℝ) + lam) * Polynomial.gegenbauerPoly ℝ lam (k + 1)) := by
          simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]; ring
        rw [hrec, hstep, hA1, hB0]
        rcases k with _ | k'
        · simp only [Nat.zero_add, show ((1 : ℕ) : ℤ) - 2 = -1 by omega,
            gegenbauerZ_of_neg (lam + 1) (by omega : (-1 : ℤ) < 0), sub_zero, ↓reduceIte,
            Polynomial.gegenbauerPoly_zero, map_mul, map_ofNat]; ring
        · simp only [show ((k' + 1 + 1 : ℕ) : ℤ) - 2 = (k' : ℤ) by omega,
            gegenbauerZ_ofNat, Nat.succ_ne_zero, ↓reduceIte,
            show k' + 1 - 1 = k' by omega, map_mul, map_ofNat]; ring
      constructor
      · simp only [show ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) by omega, gegenbauerZ_ofNat,
          show ((k + 2 : ℕ) : ℝ) + lam = (k : ℝ) + 2 + lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : ℝ) + 2) * (Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 2) -
            Polynomial.gegenbauerPoly ℝ (lam + 1) k) =
            C (2 * ((k : ℝ) + 2 + lam)) * (X * Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1) -
              Polynomial.gegenbauerPoly ℝ (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        simp only [map_mul, map_add, map_ofNat] at hcore hdiff ⊢
        linear_combination (C (k : ℝ) + 2 + C lam) * hcore - C lam * hdiff
      · simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
          show ((k + 2 : ℕ) : ℝ) + 2 * lam = (k : ℝ) + 2 + 2 * lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : ℝ) + 2) * (Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 2) -
            X * Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1)) =
            C ((k : ℝ) + 2 + 2 * lam) * (X * Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1) -
              Polynomial.gegenbauerPoly ℝ (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        linear_combination C ((k : ℝ) + 2 + 2 * lam) * hcore - C (2 * lam) * hdiff

/-- **Szegő shift identity** for classical Gegenbauer polynomials:
`(n + λ) C_n^λ = λ (C_n^{λ+1} - C_{n-2}^{λ+1})` (with $C_{n-2}^{\lambda+1} = 0$ for $n < 2$). -/
theorem gegenbauer_shift_sub (lam : ℝ) (n : ℕ) :
    Polynomial.C ((n : ℝ) + lam) * Polynomial.gegenbauerPoly ℝ lam n =
      Polynomial.C lam *
        (Polynomial.gegenbauerPoly ℝ (lam + 1) n - gegenbauerZ (lam + 1) ((n : ℤ) - 2)) :=
  (gegenbauer_shift_aux lam n).1

/-- Integer-indexed form of the Szegő shift identity:
`Z_m^λ = C_m^{λ+1} - C_{m-2}^{λ+1}` for all `m : ℤ` and `lam ≠ 0`. -/
theorem normalizedGegenbauer_eq_gegenbauerZ_sub {lam : ℝ} (hlam : lam ≠ 0) (m : ℤ) :
    normalizedGegenbauer lam m =
      gegenbauerZ (lam + 1) m - gegenbauerZ (lam + 1) (m - 2) := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [normalizedGegenbauer_ofNat, gegenbauerZ_ofNat]
    have hshift := gegenbauer_shift_sub lam m
    apply mul_left_cancel₀ (show (Polynomial.C lam : ℝ[X]) ≠ 0 by rwa [Ne, C_eq_zero])
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hlam, hshift]
  · have hm' : m < 0 := not_le.mp hm
    rw [normalizedGegenbauer_of_neg _ hm', gegenbauerZ_of_neg _ hm',
      gegenbauerZ_of_neg _ (by omega), sub_zero]

end GegenbauerConventions

section PolynomialsAndGenerating

/-- The degree-`n` polynomial $h_{n,d}(u) = (d-1)! \sum_{j=0}^d (-1)^j \binom{d}{j} C_{n-2j}^d(u)$
appearing in the B-spline integral representation of $E_n$. -/
@[expose]
def hPoly (d n : ℕ) : ℝ[X] :=
  Polynomial.C (((d - 1)! : ℕ) : ℝ) *
    ∑ j ∈ Finset.range (d + 1),
      Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ)) *
        gegenbauerZ (d : ℝ) ((n : ℤ) - 2 * (j : ℤ))

/-- Definitional unfolding of `hPoly`. -/
theorem hPoly_def (d n : ℕ) :
    hPoly d n =
      Polynomial.C (((d - 1)! : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (d + 1),
          Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ)) *
            gegenbauerZ (d : ℝ) ((n : ℤ) - 2 * (j : ℤ)) := rfl

/-- The auxiliary polynomial
$f_{n,d}(u) = (d-1)! \sum_{j=0}^{d-1} (-1)^j \binom{d-1}{j} C_{n-2j}^d(u)$. -/
@[expose]
def fPoly (d n : ℕ) : ℝ[X] :=
  Polynomial.C (((d - 1)! : ℕ) : ℝ) *
    ∑ j ∈ Finset.range d,
      Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ)) *
        gegenbauerZ (d : ℝ) ((n : ℤ) - 2 * (j : ℤ))

/-- Definitional unfolding of `fPoly`. -/
theorem fPoly_def (d n : ℕ) :
    fPoly d n =
      Polynomial.C (((d - 1)! : ℕ) : ℝ) *
        ∑ j ∈ Finset.range d,
          Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ)) *
            gegenbauerZ (d : ℝ) ((n : ℤ) - 2 * (j : ℤ)) := rfl

/-- Difference representation $h_{n,d} = f_{n,d} - f_{n-2,d}$ for `1 ≤ d` (with $f_{n-2,d} = 0$
when $n < 2$). -/
theorem hPoly_eq_fPoly_sub {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    hPoly d n = fPoly d n - if 2 ≤ n then fPoly d (n - 2) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [hPoly_def, fPoly_def, Nat.add_sub_cancel]
  have hsub2 : (if 2 ≤ n then fPoly (k + 1) (n - 2) else 0) =
      Polynomial.C ((k ! : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) *
            gegenbauerZ ((k + 1 : ℕ) : ℝ) ((n : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := by
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte, fPoly_def, Nat.add_sub_cancel]
      congr 1; refine sum_congr rfl fun j _ ↦ ?_
      congr 1; congr 1; omega
    · simp only [hn, ↓reduceIte]
      symm
      rw [sum_eq_zero (fun j _ ↦ by
        rw [gegenbauerZ_of_neg _ (by omega), mul_zero]), mul_zero]
  rw [hsub2, ← mul_sub]
  congr 1
  rw [sum_range_succ' (fun j ↦ C ((-1 : ℝ) ^ j * (Nat.choose (k + 1) j : ℝ)) *
      gegenbauerZ ((k + 1 : ℕ) : ℝ) ((n : ℤ) - 2 * (j : ℤ))) (k + 1),
    sum_range_succ (fun j ↦ C ((-1 : ℝ) ^ (j + 1) * (Nat.choose (k + 1) (j + 1) : ℝ)) *
      gegenbauerZ ((k + 1 : ℕ) : ℝ) ((n : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) k,
    sum_range_succ' (fun j ↦ C ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) *
      gegenbauerZ ((k + 1 : ℕ) : ℝ) ((n : ℤ) - 2 * (j : ℤ))) k,
    sum_range_succ (fun j ↦ C ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) *
      gegenbauerZ ((k + 1 : ℕ) : ℝ) ((n : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) k]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.cast_zero, mul_zero,
    sub_zero, Nat.choose_self, mul_one]
  have hmid :
      (∑ j ∈ range k, C ((-1 : ℝ) ^ (j + 1) * (Nat.choose (k + 1) (j + 1) : ℝ)) *
        gegenbauerZ ((k + 1 : ℕ) : ℝ) ((n : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) =
      (∑ j ∈ range k, C ((-1 : ℝ) ^ (j + 1) * (Nat.choose k (j + 1) : ℝ)) *
        gegenbauerZ ((k + 1 : ℕ) : ℝ) ((n : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) -
      (∑ j ∈ range k, C ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) *
        gegenbauerZ ((k + 1 : ℕ) : ℝ) ((n : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    simp only [map_add, map_mul, map_neg, map_one]; ring
  rw [show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) by rw [pow_succ]; ring, map_neg, hmid]
  ring

/-- Second explicit formula for $h_{n,d}$ in terms of normalized Gegenbauer polynomials
$Z_{n-2j}^{d-1}$ for `2 ≤ d`:
$h_{n,d} = (d-1)! \sum_{j=0}^{d-1} (-1)^j \binom{d-1}{j} Z_{n-2j}^{d-1}$. -/
theorem hPoly_eq_sum_normalizedGegenbauer {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    hPoly d n =
      Polynomial.C (((d - 1)! : ℕ) : ℝ) *
        ∑ j ∈ Finset.range d,
          Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ)) *
            normalizedGegenbauer ((d : ℝ) - 1) ((n : ℤ) - 2 * (j : ℤ)) := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [hPoly_eq_fPoly_sub (by omega : 1 ≤ d) n, fPoly_def]
  have hsub2 : (if 2 ≤ n then fPoly d (n - 2) else 0) =
      Polynomial.C (((d - 1)! : ℕ) : ℝ) *
        ∑ j ∈ Finset.range d,
          Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ)) *
            gegenbauerZ (d : ℝ) (((n : ℤ) - 2 * (j : ℤ)) - 2) := by
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte, fPoly_def]
      congr 1; refine sum_congr rfl fun j _ ↦ ?_
      congr 1; congr 1; omega
    · simp only [hn, ↓reduceIte]
      symm
      rw [sum_eq_zero (fun j _ ↦ by
        rw [gegenbauerZ_of_neg _ (by omega), mul_zero]), mul_zero]
  rw [hsub2, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, normalizedGegenbauer_eq_gegenbauerZ_sub hd1,
    show ((d : ℝ) - 1) + 1 = (d : ℝ) by ring]

/-- Specialization of `hPoly` at `d = 2` in terms of Chebyshev polynomials of the second kind:
`h_{n,2}(u) = (n + 1) U_n(u) - (n - 1) U_{n-2}(u)` (with the second term vanishing for `n < 2`). -/
theorem hPoly_two_eq_chebyshevU (n : ℕ) (u : ℝ) :
    (hPoly 2 n).eval u =
      ((n : ℝ) + 1) * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval u -
        if 2 ≤ n then (((n - 1 : ℕ) : ℝ)) *
          (Polynomial.Chebyshev.U ℝ ((n - 2 : ℕ) : ℤ)).eval u else 0 := by
  rw [hPoly_eq_sum_normalizedGegenbauer (by omega : 2 ≤ 2) n]
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, map_one, one_mul,
    show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, sum_range_succ, range_one, sum_singleton,
    pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, mul_zero, sub_zero,
    Nat.cast_one, mul_one, eval_add, eval_mul, eval_C, eval_normalizedGegenbauer_ofNat, div_one,
    Polynomial.gegenbauerPoly_one_eq_chebyshevU]
  by_cases hn : 2 ≤ n
  · simp only [hn, ↓reduceIte]
    have hsub : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
    rw [hsub, eval_normalizedGegenbauer_ofNat, div_one,
      Polynomial.gegenbauerPoly_one_eq_chebyshevU,
      show (((n - 2 : ℕ) : ℝ) + 1) = ((n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
    ring
  · simp only [hn, ↓reduceIte, sub_zero]
    rw [normalizedGegenbauer_of_neg _ (by omega), eval_zero, mul_zero, add_zero]

/-- Constant value `hPoly d 0 = C ((d - 1)!)`. -/
@[simp, grind =]
theorem hPoly_zero (d : ℕ) :
    hPoly d 0 = Polynomial.C (((d - 1)! : ℕ) : ℝ) := by
  rw [hPoly_def, sum_range_succ']
  have htail : ∑ k ∈ range d, C ((-1 : ℝ) ^ (k + 1) * (Nat.choose d (k + 1) : ℝ)) *
      gegenbauerZ (d : ℝ) (((0 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) = 0 :=
    sum_eq_zero fun k _ ↦ by rw [gegenbauerZ_of_neg _ (by omega), mul_zero]
  rw [htail, zero_add]
  simp

/-- Parity symmetry `(hPoly d n).eval (-u) = (-1)^n * (hPoly d n).eval u`. -/
theorem hPoly_eval_neg (d n : ℕ) (u : ℝ) :
    (hPoly d n).eval (-u) = (-1 : ℝ) ^ n * (hPoly d n).eval u := by
  rw [hPoly_def]
  simp only [eval_mul, eval_C, eval_finsetSum]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hle : 2 * j ≤ n
  · have hnonneg : 0 ≤ (n : ℤ) - 2 * (j : ℤ) := by omega
    have htoNat : ((n : ℤ) - 2 * (j : ℤ)).toNat = n - 2 * j := by omega
    rw [gegenbauerZ_of_nonneg _ hnonneg, htoNat, Polynomial.gegenbauerPoly_eval_neg]
    have hpow : (-1 : ℝ) ^ (n - 2 * j) = (-1 : ℝ) ^ n := by
      calc (-1 : ℝ) ^ (n - 2 * j)
          = (-1 : ℝ) ^ (n - 2 * j) * ((-1 : ℝ) ^ 2) ^ j := by norm_num
        _ = (-1 : ℝ) ^ (n - 2 * j + 2 * j) := by rw [← pow_mul, ← pow_add]
        _ = (-1 : ℝ) ^ n := by rw [Nat.sub_add_cancel hle]
    rw [hpow]; ring
  · have hneg : (n : ℤ) - 2 * (j : ℤ) < 0 := by omega
    simp [gegenbauerZ_of_neg _ hneg]

/-- Exact polynomial degree `(hPoly d n).natDegree = n` for `1 ≤ d`. -/
theorem natDegree_hPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : (hPoly d n).natDegree = n := by
  have hdeg_le : (hPoly d n).degree ≤ (n : WithBot ℕ) := by
    rw [hPoly_def]
    refine (degree_mul_le _ _).trans ?_
    refine (add_le_add degree_C_le (degree_sum_le _ _)).trans ?_
    rw [zero_add, Finset.sup_le_iff]
    intro j _
    refine (degree_mul_le _ _).trans ?_
    by_cases hle : 2 * j ≤ n
    · have hnonneg : 0 ≤ (n : ℤ) - 2 * (j : ℤ) := by omega
      have htoNat : ((n : ℤ) - 2 * (j : ℤ)).toNat = n - 2 * j := by omega
      rw [gegenbauerZ_of_nonneg _ hnonneg, htoNat]
      refine (add_le_add degree_C_le
        (Polynomial.degree_gegenbauerPoly_le ℝ (d : ℝ) (n - 2 * j))).trans ?_
      rw [zero_add]; exact WithBot.coe_le_coe.mpr (Nat.sub_le n (2 * j))
    · rw [gegenbauerZ_of_neg _ (by omega)]; simp
  refine le_antisymm (natDegree_le_of_degree_le hdeg_le) (le_natDegree_of_ne_zero ?_)
  rw [hPoly_def, coeff_C_mul, Polynomial.finsetSum_coeff, sum_range_succ']
  have htail : ∑ k ∈ range d,
      (C ((-1 : ℝ) ^ (k + 1) * (Nat.choose d (k + 1) : ℝ)) *
        gegenbauerZ (d : ℝ) ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))).coeff n = 0 := by
    refine sum_eq_zero fun k _ ↦ ?_
    rw [coeff_C_mul]
    by_cases hle : 2 * (k + 1) ≤ n
    · have hnonneg : 0 ≤ (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by omega
      have htoNat : ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)).toNat = n - 2 * (k + 1) := by omega
      rw [gegenbauerZ_of_nonneg _ hnonneg, htoNat,
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (Polynomial.natDegree_gegenbauerPoly_le ℝ (d : ℝ) _) (by omega)),
        mul_zero]
    · rw [gegenbauerZ_of_neg _ (by omega), coeff_zero, mul_zero]
  rw [htail, zero_add]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero,
    sub_zero, gegenbauerZ_ofNat, coeff_C_mul]
  rw [Polynomial.coeff_gegenbauerPoly_self]
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : 0 < Ring.choose ((n : ℝ) + (d : ℝ) - 1) n := by
    have h1 := Polynomial.eval_one_gegenbauerPoly_pos (show 0 < (d : ℝ) / 2 by linarith) n
    rw [Polynomial.eval_one_gegenbauerPoly,
      show 2 * ((d : ℝ) / 2) = (d : ℝ) by ring] at h1
    exact h1
  have hfac : (((d - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero hfac (mul_ne_zero (by positivity) hch_pos.ne')

/-- Uniform bound on `[-1, 1]`: for `1 ≤ d` and `u ∈ [-1, 1]`,
`|(hPoly d n).eval u| ≤ 2^d * (d - 1)! * C_n^d(1)`. -/
theorem abs_eval_hPoly_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |(hPoly d n).eval u| ≤
      (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) n).eval 1 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono : ∀ m ≤ n,
      (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 ≤
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) n).eval 1 := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction t with
    | zero => simp
    | succ t ih =>
      refine (ih (by omega)).trans ?_
      have h_lhs : (Polynomial.gegenbauerPoly ℝ (d : ℝ) (m + t)).eval 1 =
          Real.Gamma (((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) /
            ((((m + t)! : ℕ) : ℝ) * Real.Gamma (2 * (d : ℝ))) :=
        Polynomial.eval_one_gegenbauerPoly_eq_gamma hdpos (m + t)
      have h_rhs : (Polynomial.gegenbauerPoly ℝ (d : ℝ) (m + (t + 1))).eval 1 =
          (((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) * Real.Gamma (((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) /
            (((((m + t : ℕ) : ℝ) + 1) * (((m + t)! : ℕ) : ℝ)) * Real.Gamma (2 * (d : ℝ))) := by
        rw [← add_assoc, Polynomial.eval_one_gegenbauerPoly_eq_gamma hdpos (m + t + 1),
          show ((m + t + 1 : ℕ) : ℝ) + 2 * (d : ℝ) = (((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) + 1 by
            push_cast; ring,
          Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hG1 : 0 < Real.Gamma (((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) :=
        Real.Gamma_pos_of_pos (by positivity)
      have hG2 : 0 < Real.Gamma (2 * (d : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
      have hmf : (0 : ℝ) < ((m + t)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hstep : (1 : ℝ) ≤ (((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) / (((m + t : ℕ) : ℝ) + 1) := by
        rw [one_le_div (by positivity)]; push_cast; linarith
      rw [h_lhs, h_rhs]
      calc Real.Gamma (((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) /
              (((m + t)! : ℝ) * Real.Gamma (2 * (d : ℝ)))
          = (Real.Gamma (((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) /
              (((m + t)! : ℝ) * Real.Gamma (2 * (d : ℝ)))) * 1 := (mul_one _).symm
        _ ≤ (Real.Gamma (((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) /
              (((m + t)! : ℝ) * Real.Gamma (2 * (d : ℝ)))) *
              ((((m + t : ℕ) : ℝ) + 2 * (d : ℝ)) / (((m + t : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = _ := by field_simp
  rw [hPoly_def, eval_mul, eval_C, eval_finsetSum, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  have hsum : ∑ j ∈ range (d + 1),
      |(C ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ)) *
        gegenbauerZ (d : ℝ) ((n : ℤ) - 2 * (j : ℤ))).eval u| ≤
      ∑ j ∈ range (d + 1), (Nat.choose d j : ℝ) *
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) n).eval 1 := by
    refine sum_le_sum fun j _ ↦ ?_
    rw [eval_mul, eval_C, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    by_cases hle : 2 * j ≤ n
    · have hnonneg : 0 ≤ (n : ℤ) - 2 * (j : ℤ) := by omega
      have htoNat : ((n : ℤ) - 2 * (j : ℤ)).toNat = n - 2 * j := by omega
      rw [gegenbauerZ_of_nonneg _ hnonneg, htoNat]
      exact (Polynomial.abs_gegenbauerPoly_eval_le_eval_one hdpos (n - 2 * j) hu).trans
        (hmono _ (Nat.sub_le n (2 * j)))
    · rw [gegenbauerZ_of_neg _ (by omega), eval_zero, abs_zero]
      exact (Polynomial.eval_one_gegenbauerPoly_pos hdpos n).le
  have h2d : ∑ j ∈ range (d + 1), (Nat.choose d j : ℝ) = (2 : ℝ) ^ d := by
    exact_mod_cast Nat.sum_range_choose d
  calc (((d - 1)! : ℕ) : ℝ) * ∑ j ∈ range (d + 1),
          |(C ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ)) *
            gegenbauerZ (d : ℝ) ((n : ℤ) - 2 * (j : ℤ))).eval u|
      ≤ (((d - 1)! : ℕ) : ℝ) * ∑ j ∈ range (d + 1), (Nat.choose d j : ℝ) *
          (Polynomial.gegenbauerPoly ℝ (d : ℝ) n).eval 1 :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) n).eval 1 := by
        rw [← sum_mul, h2d]; ring

/-- **Generating function for $h_{n,d}$** (`HasSum` form): for `1 ≤ d`, `u ∈ [-1, 1]`,
and `|r| < 1`,
`HasSum (fun n ↦ (hPoly d n).eval u * r^n) ((d - 1)! * (1 - r^2)^d / (1 - 2ru + r^2)^d)`. -/
theorem hasSum_hPoly_mul_pow {d : ℕ} (hd : 1 ≤ d) {u r : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (hPoly d n).eval u * r ^ n)
      ((((d - 1)! : ℕ) : ℝ) * (1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgen := Polynomial.hasSum_gegenbauerPoly_mul_pow hdpos hu hr
  have hshift : ∀ j : ℕ,
      HasSum (fun n : ℕ ↦ (gegenbauerZ (d : ℝ) ((n : ℤ) - 2 * (j : ℤ))).eval u * r ^ n)
        (r ^ (2 * j) * (1 - 2 * u * r + r ^ 2) ^ (-(d : ℝ))) := by
    intro j
    rw [← hasSum_nat_add_iff' (2 * j)]
    have hfin : ∑ i ∈ range (2 * j),
        (gegenbauerZ (d : ℝ) ((i : ℤ) - 2 * (j : ℤ))).eval u * r ^ i = 0 :=
      sum_eq_zero fun i hi ↦ by
        have := mem_range.mp hi
        rw [gegenbauerZ_of_neg _ (by omega), eval_zero, zero_mul]
    rw [hfin, sub_zero]
    refine (hgen.mul_left (r ^ (2 * j))).congr_fun fun m ↦ ?_
    have hidx : ((m + 2 * j : ℕ) : ℤ) - 2 * (j : ℤ) = (m : ℤ) := by omega
    rw [hidx, gegenbauerZ_ofNat, pow_add]; ring
  have hsum := hasSum_sum (s := Finset.range (d + 1)) fun j _ ↦
    (hshift j).mul_left ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ))
  have hscaled := hsum.mul_left (((d - 1)! : ℕ) : ℝ)
  have hpos : 0 < 1 - 2 * r * u + r ^ 2 := by
    have hru : r * u ≤ |r| := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (abs_nonneg r)).trans_eq (mul_one _)
    have hsq : (1 - |r|) ^ 2 = 1 - 2 * |r| + r ^ 2 := by rw [sub_sq, sq_abs]; ring
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]
  have hbinom : (∑ j ∈ range (d + 1),
      (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * r ^ (2 * j)) = (1 - r ^ 2) ^ d := by
    rw [sub_eq_add_neg, add_comm 1 (-(r ^ 2)), add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, show (-r ^ 2 : ℝ) = (-1) * r ^ 2 by ring, mul_pow, ← pow_mul]; ring
  have hval : (((d - 1)! : ℕ) : ℝ) *
        ∑ j ∈ range (d + 1),
          (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) *
            (r ^ (2 * j) * (1 - 2 * u * r + r ^ 2) ^ (-(d : ℝ))) =
      (((d - 1)! : ℕ) : ℝ) * (1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d := by
    have hfact : ∑ j ∈ range (d + 1),
        (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) *
          (r ^ (2 * j) * (1 - 2 * u * r + r ^ 2) ^ (-(d : ℝ))) =
        (∑ j ∈ range (d + 1), (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * r ^ (2 * j)) *
          (1 - 2 * u * r + r ^ 2) ^ (-(d : ℝ)) := by
      rw [sum_mul]; refine sum_congr rfl fun j _ ↦ by ring
    rw [hfact, hbinom, show 1 - 2 * u * r + r ^ 2 = 1 - 2 * r * u + r ^ 2 by ring,
      Real.rpow_neg hpos.le, Real.rpow_natCast, div_eq_mul_inv]; ring
  rw [hval] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  rw [hPoly_def, eval_mul, eval_C, eval_finsetSum, mul_assoc, sum_mul]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C]; ring

/-- **Generating function for $h_{n,d}$** (`tsum` form): for `1 ≤ d`, `u ∈ [-1, 1]`, and `|r| < 1`,
`∑' n, (hPoly d n).eval u * r^n = (d - 1)! * (1 - r^2)^d / (1 - 2ru + r^2)^d`. -/
theorem tsum_hPoly_mul_pow {d : ℕ} (hd : 1 ≤ d) {u r : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hr : |r| < 1) :
    ∑' n : ℕ, (hPoly d n).eval u * r ^ n =
      (((d - 1)! : ℕ) : ℝ) * (1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d :=
  (hasSum_hPoly_mul_pow hd hu hr).tsum_eq

end PolynomialsAndGenerating

end Papers.arxiv_2208_02167

end
