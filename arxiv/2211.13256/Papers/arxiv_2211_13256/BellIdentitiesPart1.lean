module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Liptaj, "Approximation by Power
   Series of Functions", arXiv:2211.13256 (v1), https://arxiv.org/abs/2211.13256. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_13256.Defs

/-!
# Bell Polynomial Identities for Expansions A₁ through A₉

This module proves the closed-form incomplete exponential Bell polynomial evaluations `bell_A1`
through `bell_A9` (together with `bell_A2_unsigned` and `d7_eq_sqrt_mul_descPochhammer`) for the
first nine explicit `g`-power-series expansions (`A₁` through `A₉`) in Section 2.1 of Andrej
Liptaj, *Approximation by Power Series of Functions* (`arXiv:2211.13256v1`).

All proofs use formal power series generating functions via
`PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow` and standard Lean axioms.
-/

namespace Papers.arxiv_2211_13256

open PowerSeries

/-! ### Private Generating-Function Helpers -/

private theorem incompleteBellPoly_eq_factorial_div_mul_coeff {R : Type*} [Field R] [CharZero R]
    (n k : ℕ) (x : ℕ → R) :
    Combinatorics.incompleteBellPoly n k x =
      ((n.factorial : R) / (k.factorial : R)) *
        PowerSeries.coeff n ((PowerSeries.expGenSeries x) ^ k) := by
  have h := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow (R := R) n k x
  rw [map_smul, smul_eq_mul, map_inv₀, map_natCast, map_inv₀, map_natCast] at h
  have hn : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hn, hk] at h ⊢
  exact h.symm

private theorem neg_one_pow_sub {R : Type*} [CommRing R] {k q : ℕ} (hqk : q ≤ k) :
    (-1 : R) ^ (k - q) = (-1 : R) ^ k * (-1 : R) ^ q := by
  have h1 : (-1 : R) ^ (k - q) * (-1 : R) ^ q = (-1 : R) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hqk]
  have hsq : (-1 : R) ^ q * (-1 : R) ^ q = 1 := by
    rw [← pow_add, show q + q = 2 * q by omega, pow_mul]; norm_num
  calc (-1 : R) ^ (k - q)
      = (-1 : R) ^ (k - q) * ((-1 : R) ^ q * (-1 : R) ^ q) := by rw [hsq, mul_one]
    _ = ((-1 : R) ^ (k - q) * (-1 : R) ^ q) * (-1 : R) ^ q := by ring
    _ = (-1 : R) ^ k * (-1 : R) ^ q := by rw [h1]

private theorem rescale_exp_pow {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) (k : ℕ) :
    (PowerSeries.rescale a (PowerSeries.exp R)) ^ k =
      PowerSeries.rescale ((k : R) * a) (PowerSeries.exp R) := by
  induction k with
  | zero => ext n; cases n <;> simp
  | succ k ih =>
    rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add,
      show (k : R) * a + a = ((k + 1 : ℕ) : R) * a by push_cast; ring]

private theorem exp_pow_eq_rescale {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (PowerSeries.exp R) ^ k = PowerSeries.rescale (k : R) (PowerSeries.exp R) := by
  simpa using rescale_exp_pow (R := R) (1 : R) k

private theorem binomialSeries_pow {R : Type*} [CommRing R] [BinomialRing R] (α : R) (l : ℕ) :
    (PowerSeries.binomialSeries R α) ^ l = PowerSeries.binomialSeries R (α * (l : R)) := by
  induction l with
  | zero => ext n; cases n <;> simp
  | succ l ih =>
    rw [pow_succ, ih, ← PowerSeries.binomialSeries_add,
      show α * (l : R) + α = α * ((l + 1 : ℕ) : R) by push_cast; ring]

private theorem complex_I_pow_div_re (n k : ℕ) :
    (Complex.I ^ n / Complex.I ^ k).re = Real.cos (((n : ℝ) - (k : ℝ)) * Real.pi / 2) := by
  have hI : Complex.I = Complex.exp (↑(Real.pi / 2) * Complex.I) := by
    rw [Complex.exp_mul_I]; simp
  rw [hI, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  have harg :
      (n : ℂ) * (↑(Real.pi / 2) * Complex.I) - (k : ℂ) * (↑(Real.pi / 2) * Complex.I) =
        ↑(((n : ℝ) - (k : ℝ)) * Real.pi / 2) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem coeff_one_add_X_mul_derivative {R : Type*} [CommRing R] (g : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m ((1 + PowerSeries.X) * d⁄dX g) =
      ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) g + (m : R) * PowerSeries.coeff m g := by
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative]
  cases m with
  | zero => simp
  | succ r => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private theorem nat_choose_A7_recurrence {m k : ℕ} (hk : 1 ≤ k) (hkm : k + 1 ≤ m) :
    (2 * (m - k) - 1) * (2 * m - k).choose (2 * (m - k)) =
      (2 * m - k - 1) * (2 * m - k - 2).choose (2 * (m - k) - 2) +
        (2 * (m - k) - 1) * (2 * m - k - 1).choose (2 * (m - k)) := by
  obtain ⟨N, hN⟩ : ∃ N, 2 * m - k - 1 = N + 1 := ⟨2 * m - k - 2, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, 2 * (m - k) = r + 2 := ⟨2 * (m - k) - 2, by omega⟩
  have h2 : 2 * m - k - 2 = N := by omega
  have h1 : 2 * m - k = N + 2 := by omega
  have h3 : 2 * (m - k) - 1 = r + 1 := by omega
  have h4 : 2 * (m - k) - 2 = r := by omega
  rw [h2, hN, h1, h3, h4, hr, Nat.choose_succ_succ (N + 1) (r + 1), mul_add]
  have habs : (r + 1) * (N + 1).choose (r + 1) = (N + 1) * N.choose r := by
    rw [mul_comm, ← Nat.add_one_mul_choose_eq N r]
  linarith

private theorem doubleFactorial_step {d : ℕ} (hd : 1 ≤ d) :
    (Int.doubleFactorial (2 * (d : ℤ) - 1) : ℝ) =
      (2 * (d : ℝ) - 1) * (Int.doubleFactorial (2 * ((d - 1 : ℕ) : ℤ) - 1) : ℝ) := by
  have hstep := Int.cast_doubleFactorial_add_two (R := ℝ) (n := 2 * ((d - 1 : ℕ) : ℤ) - 1)
    (by omega)
  rw [show 2 * ((d - 1 : ℕ) : ℤ) - 1 + 2 = 2 * (d : ℤ) - 1 by omega] at hstep
  rw [hstep]; push_cast; rw [Nat.cast_sub hd, Nat.cast_one]; ring

private theorem bell_A7_unit_recurrence (m k : ℕ) :
    2 * Combinatorics.incompleteBellPoly (m + 1) (k + 1)
        (fun j ↦ (descPochhammer ℝ j).eval (1 / 2 : ℝ)) =
      ((k + 1 : ℝ) - 2 * (m : ℝ)) *
        Combinatorics.incompleteBellPoly m (k + 1)
          (fun j ↦ (descPochhammer ℝ j).eval (1 / 2 : ℝ)) +
        Combinatorics.incompleteBellPoly m k
          (fun j ↦ (descPochhammer ℝ j).eval (1 / 2 : ℝ)) := by
  set x : ℕ → ℝ := fun j ↦ (descPochhammer ℝ j).eval (1 / 2 : ℝ)
  set b : ℝ⟦X⟧ := PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)
  have hexp : PowerSeries.expGenSeries x = b - 1 := by
    ext n; cases n with
    | zero => simp [b]
    | succ n =>
      rw [PowerSeries.coeff_expGenSeries_succ, map_sub, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), sub_zero,
        PowerSeries.coeff_binomialSeries_eq_descPochhammer]
      simp [x]
  set F : ℕ → ℝ⟦X⟧ := fun j ↦ algebraMap ℚ ℝ ((j.factorial : ℚ)⁻¹) • (b - 1) ^ j
  have hcoeffF : ∀ n j : ℕ,
      PowerSeries.coeff n (F j) =
        ((n.factorial : ℝ)⁻¹) * Combinatorics.incompleteBellPoly n j x := by
    intro n j
    have h := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow (R := ℝ) n j x
    rw [hexp] at h; simpa [F] using h
  have hfac :
      ((k + 1 : ℕ) : ℝ) * algebraMap ℚ ℝ (((k + 1).factorial : ℚ)⁻¹) =
        algebraMap ℚ ℝ ((k.factorial : ℚ)⁻¹) := by
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Nat.factorial_succ]; simp only [map_inv₀, map_natCast]; push_cast; field_simp [hk, hkf]
  have hderiv_b : PowerSeries.C (2 : ℝ) * ((1 + PowerSeries.X) * d⁄dX b) = b := by
    dsimp only [b]; rw [PowerSeries.derivative_binomialSeries, ← mul_assoc, ← map_mul]; norm_num
  have hderiv_F : d⁄dX (F (k + 1)) = F k * d⁄dX b := by
    dsimp only [F]
    rw [PowerSeries.smul_eq_C_mul, Derivation.leibniz, PowerSeries.derivative_C, smul_zero,
      add_zero, smul_eq_mul, PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one,
      sub_zero, Nat.add_sub_cancel,
      show ((k + 1 : ℕ) : ℝ⟦X⟧) = PowerSeries.C ((k + 1 : ℕ) : ℝ) by simp]
    rw [show PowerSeries.C (algebraMap ℚ ℝ (((k + 1).factorial : ℚ)⁻¹)) *
          (PowerSeries.C ((k + 1 : ℕ) : ℝ) * (b - 1) ^ k * d⁄dX b) =
        PowerSeries.C (((k + 1 : ℕ) : ℝ) * algebraMap ℚ ℝ (((k + 1).factorial : ℚ)⁻¹)) *
          (b - 1) ^ k * d⁄dX b by rw [map_mul]; ring, hfac, PowerSeries.smul_eq_C_mul]
  have hode :
      PowerSeries.C (2 : ℝ) * ((1 + PowerSeries.X) * d⁄dX (F (k + 1))) =
        PowerSeries.C ((k + 1 : ℕ) : ℝ) * F (k + 1) + F k := by
    rw [hderiv_F]
    calc PowerSeries.C (2 : ℝ) * ((1 + PowerSeries.X) * (F k * d⁄dX b))
        = F k * (PowerSeries.C (2 : ℝ) * ((1 + PowerSeries.X) * d⁄dX b)) := by ring
      _ = F k * b := by rw [hderiv_b]
      _ = F k * (b - 1) + F k := by ring
      _ = PowerSeries.C ((k + 1 : ℕ) : ℝ) * F (k + 1) + F k := by
        congr 1; dsimp only [F]; simp only [PowerSeries.smul_eq_C_mul]
        rw [pow_succ, ← mul_assoc, ← map_mul, hfac]; ring
  have hcm := congr_arg (PowerSeries.coeff m) hode
  rw [PowerSeries.coeff_C_mul, coeff_one_add_X_mul_derivative, map_add, PowerSeries.coeff_C_mul,
    hcoeffF, hcoeffF, hcoeffF, Nat.factorial_succ] at hcm
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  push_cast at hcm ⊢; field_simp [hmf, hm1] at hcm; linarith

private theorem bell_A7_unit {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ (descPochhammer ℝ j).eval (1 / 2 : ℝ)) =
      (-1 : ℝ) ^ (n + k) * (Int.doubleFactorial (2 * ((n - k : ℕ) : ℤ) - 1) : ℝ) *
        (1 / 2 : ℝ) ^ n * ((2 * n - k - 1).choose (2 * (n - k)) : ℝ) := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; rw [Combinatorics.incompleteBellPoly_self]
      have heven : (-1 : ℝ) ^ ((m + 1) + (m + 1)) = 1 := by
        rw [show (m + 1) + (m + 1) = 2 * (m + 1) by omega, pow_mul]; norm_num
      simp [heven, descPochhammer_one, Int.doubleFactorial_neg_one]
    · by_cases hk1 : k = 1
      · subst hk1; have hm : 1 ≤ m := by omega
        have ihm := ih (by omega) hm
        rw [Combinatorics.incompleteBellPoly_one hm] at ihm
        rw [Combinatorics.incompleteBellPoly_one (by omega), descPochhammer_succ_eval, ihm,
          show 2 * (m + 1) - 1 - 1 = 2 * m by omega, show m + 1 - 1 = m by omega,
          show 2 * m - 1 - 1 = 2 * (m - 1) by omega, Nat.choose_self, Nat.choose_self,
          doubleFactorial_step hm, pow_succ (1 / 2 : ℝ),
          show (-1 : ℝ) ^ (m + 1 + 1) = -((-1 : ℝ) ^ (m + 1)) by rw [pow_succ]; ring]
        ring
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk' : 1 ≤ k' := by omega
        have hk'm : k' + 1 ≤ m := by omega
        have hrec := bell_A7_unit_recurrence m k'
        rw [ih (by omega) hk'm, ih hk' (by omega)] at hrec
        have hdf := doubleFactorial_step (d := m - k') (by omega)
        have hchooseR :
            (2 * ((m - k' : ℕ) : ℝ) - 1) * ((2 * m - k').choose (2 * (m - k')) : ℝ) =
              (2 * (m : ℝ) - (k' : ℝ) - 1) *
                ((2 * m - k' - 2).choose (2 * (m - k') - 2) : ℝ) +
              (2 * ((m - k' : ℕ) : ℝ) - 1) * ((2 * m - k' - 1).choose (2 * (m - k')) : ℝ) := by
          have hR := congr_arg (fun t : ℕ ↦ (t : ℝ)) (nat_choose_A7_recurrence hk' hk'm)
          simp only [Nat.cast_add, Nat.cast_mul] at hR
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m - k')),
            Nat.cast_sub (by omega : 1 ≤ 2 * m - k'),
            Nat.cast_sub (by omega : k' ≤ 2 * m)] at hR
          push_cast at hR; exact hR
        rw [show m + 1 - (k' + 1) = m - k' by omega,
          show 2 * (m + 1) - (k' + 1) - 1 = 2 * m - k' by omega,
          show (-1 : ℝ) ^ (m + 1 + (k' + 1)) = (-1 : ℝ) ^ (m + k') by
            rw [show m + 1 + (k' + 1) = m + k' + 2 by omega, pow_add]; norm_num,
          hdf, pow_succ (1 / 2 : ℝ)]
        rw [show 2 * m - (k' + 1) - 1 = 2 * m - k' - 2 by omega,
          show 2 * (m - (k' + 1)) = 2 * (m - k') - 2 by omega,
          show m - (k' + 1) = m - k' - 1 by omega,
          show (-1 : ℝ) ^ (m + (k' + 1)) = -((-1 : ℝ) ^ (m + k')) by
            rw [show m + (k' + 1) = m + k' + 1 by omega, pow_succ]; ring, hdf] at hrec
        have hscale := congr_arg
          (fun t : ℝ ↦ (-1 : ℝ) ^ (m + k') *
            (Int.doubleFactorial (2 * ((m - k' - 1 : ℕ) : ℤ) - 1) : ℝ) *
            (1 / 2 : ℝ) ^ m * t) hchooseR
        linarith

private noncomputable def evenPowSeries (k : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun m ↦ if Even m then (((m / 2 + k).choose k) : ℝ) else 0

private theorem one_sub_X_sq_mul_evenPowSeries_zero :
    (1 - PowerSeries.X ^ 2) * evenPowSeries 0 = 1 := by
  ext m; rw [sub_mul, one_mul, map_sub]
  rcases m with _ | _ | r
  · simp [evenPowSeries]
  · simp [evenPowSeries, PowerSeries.coeff_X_pow_mul']
  · rw [show r + 1 + 1 = r + 2 by omega, PowerSeries.coeff_X_pow_mul]
    simp only [evenPowSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : r + 2 ≠ 0))]
    have hev : Even (r + 2) ↔ Even r := by simp [Nat.even_add]
    by_cases hr : Even r
    · simp [hev.mpr hr, hr]
    · simp [mt hev.mp hr, hr]

private theorem one_sub_X_sq_mul_evenPowSeries_succ (k : ℕ) :
    (1 - PowerSeries.X ^ 2) * evenPowSeries (k + 1) = evenPowSeries k := by
  ext m; rw [sub_mul, one_mul, map_sub]
  rcases m with _ | _ | r
  · simp [evenPowSeries]
  · simp [evenPowSeries, PowerSeries.coeff_X_pow_mul']
  · rw [show r + 1 + 1 = r + 2 by omega, PowerSeries.coeff_X_pow_mul]
    simp only [evenPowSeries, PowerSeries.coeff_mk]
    have hev : Even (r + 2) ↔ Even r := by simp [Nat.even_add]
    by_cases hr : Even r
    · simp only [hev.mpr hr, hr, ↓reduceIte]
      rw [show (r + 2) / 2 = r / 2 + 1 by omega,
        show r / 2 + 1 + (k + 1) = (r / 2 + k + 1) + 1 by omega,
        show r / 2 + (k + 1) = r / 2 + k + 1 by omega,
        show r / 2 + 1 + k = r / 2 + k + 1 by omega,
        Nat.choose_succ_succ (r / 2 + k + 1) k]
      push_cast; ring
    · simp [mt hev.mp hr, hr]

private theorem evenPowSeries_zero_pow (k : ℕ) :
    (evenPowSeries 0) ^ (k + 1) = evenPowSeries k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (evenPowSeries 0) ^ (k + 2)
        = evenPowSeries 0 * evenPowSeries k := by rw [pow_succ', ih]
      _ = evenPowSeries 0 * ((1 - PowerSeries.X ^ 2) * evenPowSeries (k + 1)) := by
          rw [one_sub_X_sq_mul_evenPowSeries_succ]
      _ = ((1 - PowerSeries.X ^ 2) * evenPowSeries 0) * evenPowSeries (k + 1) := by ring
      _ = evenPowSeries (k + 1) := by rw [one_sub_X_sq_mul_evenPowSeries_zero, one_mul]

public section

/-! ### Bell Polynomial Identities for A₁ through A₉ -/

/-- Bell polynomial identity for the logarithm-based expansion `A₁`:
`B_{n,k}(1, 1, 1, …) = S(n, k)` (Stirling numbers of the second kind). -/
theorem bell_A1 (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k (fun _ ↦ (1 : ℝ)) = (Nat.stirlingSecond n k : ℝ) :=
  Combinatorics.incompleteBellPoly_const_one n k

/-- Bell polynomial identity for the exponential-based expansion `A₂`:
`B_{n,k}(0!, 1!, 2!, …) = (-1)^(n - k) s(n, k)` in terms of signed Stirling numbers of the first
kind. -/
theorem bell_A2 (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ ((j - 1).factorial : ℝ)) =
      (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ) := by
  have hexp :
      PowerSeries.expGenSeries (fun j ↦ ((j - 1).factorial : ℝ)) =
        -PowerSeries.rescale (-1 : ℝ) (PowerSeries.log ℝ) := by
    ext m; cases m with
    | zero =>
      rw [PowerSeries.coeff_expGenSeries_zero, map_neg, PowerSeries.coeff_rescale]; simp
    | succ m =>
      rw [PowerSeries.coeff_expGenSeries_succ, map_neg, PowerSeries.coeff_rescale,
        PowerSeries.coeff_log, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1 + 1) = -1 := by
        rw [← pow_add, show (m + 1) + (m + 1 + 1) = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      simp only [Nat.add_sub_cancel, map_inv₀, map_natCast, map_div₀, map_pow, map_neg, map_one,
        Nat.factorial_succ]
      push_cast; rw [mul_div_assoc', hsign]; field_simp [hm1, hmf]
  rw [incompleteBellPoly_eq_factorial_div_mul_coeff, hexp, neg_pow, ← map_pow,
    PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
    show (-1 : ℝ⟦X⟧) ^ k = PowerSeries.C ((-1 : ℝ) ^ k) by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, map_smul, smul_eq_mul,
    PowerSeries.coeff_stirlingFirstPow]
  simp only [map_div₀, map_intCast, map_natCast]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  by_cases hkn : k ≤ n
  · have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - k) := by
      rw [← pow_add, show k + n = (n - k) + 2 * k by omega, pow_add, pow_mul]; norm_num
    calc (n.factorial : ℝ) / (k.factorial : ℝ) *
          ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ n *
            ((k.factorial : ℝ) * ((Nat.signedStirlingFirst n k : ℝ) / (n.factorial : ℝ)))))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ n) * (Nat.signedStirlingFirst n k : ℝ) := by
            field_simp [hn, hk]
      _ = (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ) := by rw [hsign]
  · rw [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : n < k)]; simp

/-- Unsigned Stirling form of `bell_A2`: `B_{n,k}(0!, 1!, 2!, …) = c(n, k)` (unsigned Stirling
numbers of the first kind). -/
theorem bell_A2_unsigned (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ ((j - 1).factorial : ℝ)) =
      (Nat.stirlingFirst n k : ℝ) := by
  rw [bell_A2, Nat.signedStirlingFirst_def]; push_cast
  rw [← mul_assoc, ← pow_add, show (n - k) + (n - k) = 2 * (n - k) by omega, pow_mul]; norm_num

/-- Bell polynomial identity for the inverse-hyperbolic-sine expansion `A₃`:
`B_{n,k}(1, 0, 1, 0, …) = (2^k k!)⁻¹ ∑_{l=0}^k (-1)^l C(k, l) (k - 2l)^n`. -/
theorem bell_A3 (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ if Odd j then (1 : ℝ) else 0) =
      ((2 ^ k * (k.factorial : ℝ))⁻¹) *
        ∑ l ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ l * (k.choose l : ℝ) * ((k : ℝ) - 2 * (l : ℝ)) ^ n := by
  have hexp :
      PowerSeries.expGenSeries (fun j ↦ if Odd j then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) •
          (PowerSeries.exp ℝ - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) := by
    ext m; cases m with
    | zero =>
      rw [PowerSeries.coeff_expGenSeries_zero, map_smul, map_sub, PowerSeries.coeff_rescale]; simp
    | succ m =>
      rw [PowerSeries.coeff_expGenSeries_succ, map_smul, smul_eq_mul, map_sub,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      simp only [map_inv₀, map_natCast, map_div₀, map_one]
      by_cases hodd : Odd (m + 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), hodd.neg_one_pow]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd),
          (Nat.not_odd_iff_even.mp hodd).neg_one_pow]; ring
  have hpow :
      (PowerSeries.exp ℝ - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) ^ k =
        ∑ l ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ l * (k.choose l : ℝ)) •
            PowerSeries.rescale ((k : ℝ) - 2 * (l : ℝ)) (PowerSeries.exp ℝ) := by
    rw [show PowerSeries.exp ℝ - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) =
        (-PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) + PowerSeries.exp ℝ by ring, add_pow]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [neg_pow, rescale_exp_pow, exp_pow_eq_rescale,
      show (-1 : ℝ⟦X⟧) ^ l = PowerSeries.C ((-1 : ℝ) ^ l) by simp,
      show (k.choose l : ℝ⟦X⟧) = PowerSeries.C (k.choose l : ℝ) by simp, PowerSeries.smul_eq_C_mul]
    rw [show PowerSeries.C ((-1 : ℝ) ^ l) *
          PowerSeries.rescale ((l : ℝ) * -1) (PowerSeries.exp ℝ) *
          PowerSeries.rescale ((k - l : ℕ) : ℝ) (PowerSeries.exp ℝ) *
          PowerSeries.C (k.choose l : ℝ) =
        PowerSeries.C ((-1 : ℝ) ^ l * (k.choose l : ℝ)) *
          (PowerSeries.rescale ((l : ℝ) * -1) (PowerSeries.exp ℝ) *
            PowerSeries.rescale ((k - l : ℕ) : ℝ) (PowerSeries.exp ℝ)) by rw [map_mul]; ring,
      PowerSeries.exp_mul_exp_eq_exp_add,
      show (l : ℝ) * -1 + ((k - l : ℕ) : ℝ) = (k : ℝ) - 2 * (l : ℝ) by rw [Nat.cast_sub hlk]; ring]
  rw [incompleteBellPoly_eq_factorial_div_mul_coeff, hexp, smul_pow, hpow,
    map_smul, smul_eq_mul, map_sum]
  simp only [map_smul, smul_eq_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    map_div₀, map_one, map_natCast, ← mul_assoc]
  rw [← Finset.sum_mul, one_div_pow]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hn, hk]

/-- Bell polynomial identity for the arcsine-based expansion `A₄`:
`B_{n,k}(1, 0, -1, 0, 1, …) = ((-1)^k / (2^k k!)) cos((n - k) π / 2) ∑_{q=0}^k (-1)^q C(k, q)
(2q - k)^n`. -/
theorem bell_A4 (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k
        (fun j ↦ if Odd j then (-1 : ℝ) ^ (j / 2) else 0) =
      ((-1 : ℝ) ^ k / (2 ^ k * (k.factorial : ℝ))) *
        Real.cos (((n : ℝ) - (k : ℝ)) * Real.pi / 2) *
        ∑ q ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ q * (k.choose q : ℝ) * (2 * (q : ℝ) - (k : ℝ)) ^ n := by
  set xR : ℕ → ℝ := fun j ↦ if Odd j then (-1 : ℝ) ^ (j / 2) else 0
  set xC : ℕ → ℂ := fun j ↦ (xR j : ℂ)
  have hmap : ((Combinatorics.incompleteBellPoly n k xR : ℝ) : ℂ) =
      Combinatorics.incompleteBellPoly n k xC :=
    Combinatorics.map_incompleteBellPoly Complex.ofRealHom n k xR
  have hexp :
      PowerSeries.expGenSeries xC =
        ((1 : ℂ) / (2 * Complex.I)) •
          (PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) -
            PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)) := by
    ext m; cases m with
    | zero =>
      rw [PowerSeries.coeff_expGenSeries_zero, map_smul, map_sub,
        PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]; simp
    | succ m =>
      rw [PowerSeries.coeff_expGenSeries_succ, map_smul, smul_eq_mul, map_sub,
        PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      simp only [map_inv₀, map_natCast, map_div₀, map_one, xC, xR]
      by_cases hodd : Odd (m + 1)
      · obtain ⟨r, hr⟩ := hodd
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨r, hr⟩ h), show (m + 1) / 2 = r by omega, hr]
        push_cast
        have hIp : Complex.I ^ (2 * r + 1) = (-1 : ℂ) ^ r * Complex.I := by
          rw [pow_succ, pow_mul, Complex.I_sq]
        have hIm : (-Complex.I) ^ (2 * r + 1) = -((-1 : ℂ) ^ r * Complex.I) := by
          rw [neg_pow, Odd.neg_one_pow ⟨r, rfl⟩, hIp]; ring
        rw [hIp, hIm]; have hI : Complex.I ≠ 0 := Complex.I_ne_zero; field_simp [hI]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hodd
        rw [hr, show r + r = 2 * r by omega, neg_pow, (even_two_mul r).neg_one_pow]; simp
  have hpow :
      (PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)) ^ k =
      ((-1 : ℂ) ^ k) •
        ∑ q ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ q * (k.choose q : ℂ)) •
            PowerSeries.rescale ((2 * (q : ℂ) - (k : ℂ)) * Complex.I) (PowerSeries.exp ℂ) := by
    rw [show PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ) =
        PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) +
          (-PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)) by ring,
      add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [neg_pow, rescale_exp_pow, rescale_exp_pow, smul_smul,
      show (-1 : ℂ⟦X⟧) ^ (k - q) = PowerSeries.C ((-1 : ℂ) ^ (k - q)) by simp,
      show (k.choose q : ℂ⟦X⟧) = PowerSeries.C (k.choose q : ℂ) by simp, PowerSeries.smul_eq_C_mul]
    rw [show PowerSeries.rescale ((q : ℂ) * Complex.I) (PowerSeries.exp ℂ) *
          (PowerSeries.C ((-1 : ℂ) ^ (k - q)) *
            PowerSeries.rescale (((k - q : ℕ) : ℂ) * -Complex.I) (PowerSeries.exp ℂ)) *
          PowerSeries.C (k.choose q : ℂ) =
        PowerSeries.C ((-1 : ℂ) ^ (k - q) * (k.choose q : ℂ)) *
          (PowerSeries.rescale ((q : ℂ) * Complex.I) (PowerSeries.exp ℂ) *
            PowerSeries.rescale (((k - q : ℕ) : ℂ) * -Complex.I) (PowerSeries.exp ℂ)) by
      rw [map_mul]; ring,
      PowerSeries.exp_mul_exp_eq_exp_add, neg_one_pow_sub hqk, mul_assoc,
      show (q : ℂ) * Complex.I + ((k - q : ℕ) : ℂ) * -Complex.I =
        (2 * (q : ℂ) - (k : ℂ)) * Complex.I by rw [Nat.cast_sub hqk]; ring]
  set c : ℝ := (-1 : ℝ) ^ k / (2 ^ k * (k.factorial : ℝ))
  set S : ℝ := ∑ q ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ q * (k.choose q : ℝ) * (2 * (q : ℝ) - (k : ℝ)) ^ n
  have hC : ((Combinatorics.incompleteBellPoly n k xR : ℝ) : ℂ) =
      (c : ℂ) * (Complex.I ^ n / Complex.I ^ k) * (S : ℂ) := by
    rw [hmap, incompleteBellPoly_eq_factorial_div_mul_coeff, hexp, smul_pow, hpow,
      map_smul, map_smul, map_sum]
    simp only [smul_eq_mul, map_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      map_div₀, map_one, map_natCast, mul_pow, div_pow, one_pow, c, S]
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hI : Complex.I ^ k ≠ 0 := pow_ne_zero k Complex.I_ne_zero
    push_cast
    have hsum :
        ∑ q ∈ Finset.range (k + 1),
            (-1 : ℂ) ^ q * (k.choose q : ℂ) *
              ((2 * (q : ℂ) - (k : ℂ)) ^ n * Complex.I ^ n * (1 / (n.factorial : ℂ))) =
          Complex.I ^ n * (1 / (n.factorial : ℂ)) *
            ∑ q ∈ Finset.range (k + 1),
              (-1 : ℂ) ^ q * (k.choose q : ℂ) * (2 * (q : ℂ) - (k : ℂ)) ^ n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; ring
    rw [hsum]; field_simp [hn, hk, hI]
  have hre := congr_arg Complex.re hC
  rw [Complex.ofReal_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im, complex_I_pow_div_re] at hre
  linarith

/-- Bell polynomial identity for the power-root expansion `A₅`:
`B_{n,k}(⟨α⟩₁, ⟨α⟩₂, …) = ((-1)^k / k!) ∑_{l=0}^k (-1)^l C(k, l) ⟨α l⟩_n`. -/
theorem bell_A5 (α : ℝ) (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ (descPochhammer ℝ j).eval α) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        ∑ l ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ l * (k.choose l : ℝ) * (descPochhammer ℝ n).eval (α * (l : ℝ)) := by
  have hexp :
      PowerSeries.expGenSeries (fun j ↦ (descPochhammer ℝ j).eval α) =
        PowerSeries.binomialSeries ℝ α - 1 := by
    ext m; cases m with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_expGenSeries_succ, map_sub, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), sub_zero,
        PowerSeries.coeff_binomialSeries_eq_descPochhammer]; simp
  rw [incompleteBellPoly_eq_factorial_div_mul_coeff, hexp,
    show PowerSeries.binomialSeries ℝ α - 1 = PowerSeries.binomialSeries ℝ α + (-1) by ring,
    add_pow, map_sum]
  have hsum :
      ∑ l ∈ Finset.range (k + 1),
          PowerSeries.coeff n
            ((PowerSeries.binomialSeries ℝ α) ^ l * (-1 : ℝ⟦X⟧) ^ (k - l) * (k.choose l : ℝ⟦X⟧)) =
        ((n.factorial : ℝ)⁻¹) * (-1 : ℝ) ^ k *
          ∑ l ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ l * (k.choose l : ℝ) * (descPochhammer ℝ n).eval (α * (l : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [binomialSeries_pow,
      show (-1 : ℝ⟦X⟧) ^ (k - l) = PowerSeries.C ((-1 : ℝ) ^ (k - l)) by simp,
      show (k.choose l : ℝ⟦X⟧) = PowerSeries.C (k.choose l : ℝ) by simp,
      show PowerSeries.binomialSeries ℝ (α * (l : ℝ)) * PowerSeries.C ((-1 : ℝ) ^ (k - l)) *
          PowerSeries.C (k.choose l : ℝ) =
        PowerSeries.C ((-1 : ℝ) ^ (k - l) * (k.choose l : ℝ)) *
          PowerSeries.binomialSeries ℝ (α * (l : ℝ)) by rw [map_mul]; ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_binomialSeries_eq_descPochhammer,
      neg_one_pow_sub hlk]
    simp only [map_div₀, map_one, map_natCast]; ring
  rw [hsum]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hn, hk]

/-- Bell polynomial identity for the square-root-based expansion `A₆`:
`B_{n,k}(w, 1, 0, 0, …) = 2^{-(n-k)} (n! / k!) C(k, n - k) w^{2k - n}`. -/
theorem bell_A6 {w : ℝ} (hw : w ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    Combinatorics.incompleteBellPoly n k
        (fun j ↦ if j = 1 then w else if j = 2 then 1 else 0) =
      ((2 : ℝ) ^ (n - k))⁻¹ * ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        (k.choose (n - k) : ℝ) * w ^ (2 * (k : ℤ) - (n : ℤ)) := by
  have hexp :
      PowerSeries.expGenSeries (fun j ↦ if j = 1 then w else if j = 2 then 1 else 0) =
        PowerSeries.X * (PowerSeries.C w + PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X) := by
    ext m; rcases m with _ | _ | _ | r
    · simp
    · simp [PowerSeries.coeff_expGenSeries_succ]
    · simp [PowerSeries.coeff_expGenSeries_succ, Nat.factorial]
    · rw [PowerSeries.coeff_expGenSeries_succ, PowerSeries.coeff_succ_X_mul, map_add,
        PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      simp [show r + 2 + 1 ≠ 2 by omega, show r + 2 ≠ 1 by omega]
  rw [incompleteBellPoly_eq_factorial_div_mul_coeff, hexp, mul_pow]
  have hcoeff :
      PowerSeries.coeff n
          (PowerSeries.X ^ k * (PowerSeries.C w + PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X) ^ k) =
        PowerSeries.coeff (n - k)
          ((PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X + PowerSeries.C w) ^ k) := by
    conv_lhs => rw [show n = (n - k) + k by omega]
    rw [PowerSeries.coeff_X_pow_mul, add_comm]
  rw [hcoeff, add_pow, map_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      PowerSeries.coeff (n - k)
          ((PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X) ^ j * (PowerSeries.C w) ^ (k - j) *
            (k.choose j : ℝ⟦X⟧)) =
        if j = n - k then (1 / 2 : ℝ) ^ j * w ^ (k - j) * (k.choose j : ℝ) else 0 := by
    intro j _
    rw [mul_pow, ← map_pow, ← map_pow,
      show (k.choose j : ℝ⟦X⟧) = PowerSeries.C (k.choose j : ℝ) by simp,
      show PowerSeries.C ((1 / 2 : ℝ) ^ j) * PowerSeries.X ^ j *
          PowerSeries.C (w ^ (k - j)) * PowerSeries.C (k.choose j : ℝ) =
        PowerSeries.C ((1 / 2 : ℝ) ^ j * w ^ (k - j) * (k.choose j : ℝ)) *
          PowerSeries.X ^ j by rw [map_mul, map_mul]; ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hj : j = n - k <;> simp [hj, Ne.symm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hle : n - k ≤ k
  · have hmem : n - k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hpoww : w ^ (2 * (k : ℤ) - (n : ℤ)) = w ^ (k - (n - k)) := by
      rw [show 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ hw,
        zpow_natCast, zpow_natCast, div_eq_mul_inv, ← pow_sub₀ w hw (by omega : n ≤ 2 * k),
        show 2 * k - n = k - (n - k) by omega]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), hpoww, one_div_pow]
    ring
  · have hnotmem : n - k ∉ Finset.range (k + 1) := by simp only [Finset.mem_range]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotmem),
      Nat.choose_eq_zero_of_lt (by omega : k < n - k)]
    simp

/-- Identity rewriting the `A₇` derivative sequence `d_j^{g⁻¹}` in terms of `Real.sqrt α`,
`(β / α)^j`, and the falling factorial `(descPochhammer ℝ j).eval (1 / 2)`. -/
theorem d7_eq_sqrt_mul_descPochhammer {α : ℝ} (hα : 0 < α) (β : ℝ) (j : ℕ) :
    α ^ ((1 / 2 : ℝ) - (j : ℝ)) * β ^ j *
        ∏ i ∈ Finset.Icc 1 j, ((i : ℝ) + 1 / 2 - (j : ℝ)) =
      Real.sqrt α * (β / α) ^ j * (descPochhammer ℝ j).eval (1 / 2 : ℝ) := by
  have hprod :
      ∏ i ∈ Finset.Icc 1 j, ((i : ℝ) + 1 / 2 - (j : ℝ)) =
        (descPochhammer ℝ j).eval (1 / 2 : ℝ) := by
    rw [descPochhammer_eval_eq_prod_range]
    refine Finset.prod_bij (fun i _ ↦ j - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro r hr; simp only [Finset.mem_range] at hr
      exact ⟨j - r, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro i hi; simp only [Finset.mem_Icc] at hi; rw [Nat.cast_sub hi.2]; ring
  rw [hprod, Real.sqrt_eq_rpow, Real.rpow_sub hα, Real.rpow_natCast, div_pow]; ring

/-- Bell polynomial identity for the quadratic-polynomial expansion `A₇`:
`B_{n,k}(d₁, d₂, …) = (-1)^{n+k} ([2(n - k) - 1]!! / α^{n - k/2}) (β / 2)^n
C(2n - k - 1, 2(n - k))`. -/
theorem bell_A7 {α β : ℝ} (hα : 0 < α) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Combinatorics.incompleteBellPoly n k
        (fun j ↦ α ^ ((1 / 2 : ℝ) - (j : ℝ)) * β ^ j *
          ∏ i ∈ Finset.Icc 1 j, ((i : ℝ) + 1 / 2 - (j : ℝ))) =
      (-1 : ℝ) ^ (n + k) *
        ((Int.doubleFactorial (2 * ((n - k : ℕ) : ℤ) - 1) : ℝ) /
          α ^ ((n : ℝ) - (k : ℝ) / 2)) *
        (β / 2) ^ n * ((2 * n - k - 1).choose (2 * (n - k)) : ℝ) := by
  have hcongr :
      Combinatorics.incompleteBellPoly n k
          (fun j ↦ α ^ ((1 / 2 : ℝ) - (j : ℝ)) * β ^ j *
            ∏ i ∈ Finset.Icc 1 j, ((i : ℝ) + 1 / 2 - (j : ℝ))) =
        Combinatorics.incompleteBellPoly n k
          (fun j ↦ Real.sqrt α * ((β / α) ^ j * (descPochhammer ℝ j).eval (1 / 2 : ℝ))) :=
    Combinatorics.incompleteBellPoly_congr fun m _ _ ↦ by
      rw [d7_eq_sqrt_mul_descPochhammer hα β m, mul_assoc]
  rw [hcongr, Combinatorics.incompleteBellPoly_smul, Combinatorics.incompleteBellPoly_pow_mul,
    bell_A7_unit hk hkn]
  have hpowα :
      (Real.sqrt α) ^ k * (β / α) ^ n * (1 / 2 : ℝ) ^ n =
        (α ^ ((n : ℝ) - (k : ℝ) / 2))⁻¹ * (β / 2) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (α ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hα.le, Real.rpow_sub hα, Real.rpow_natCast, div_pow, inv_div,
      show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring]
    have hαn : α ^ n ≠ 0 := pow_ne_zero n hα.ne'
    field_simp [hαn]; ring
  calc (Real.sqrt α) ^ k * ((β / α) ^ n *
        ((-1 : ℝ) ^ (n + k) * (Int.doubleFactorial (2 * ((n - k : ℕ) : ℤ) - 1) : ℝ) *
          (1 / 2 : ℝ) ^ n * ((2 * n - k - 1).choose (2 * (n - k)) : ℝ)))
      = (-1 : ℝ) ^ (n + k) * (Int.doubleFactorial (2 * ((n - k : ℕ) : ℤ) - 1) : ℝ) *
          ((Real.sqrt α) ^ k * (β / α) ^ n * (1 / 2 : ℝ) ^ n) *
          ((2 * n - k - 1).choose (2 * (n - k)) : ℝ) := by ring
    _ = (-1 : ℝ) ^ (n + k) *
          ((Int.doubleFactorial (2 * ((n - k : ℕ) : ℤ) - 1) : ℝ) /
            α ^ ((n : ℝ) - (k : ℝ) / 2)) *
          (β / 2) ^ n * ((2 * n - k - 1).choose (2 * (n - k)) : ℝ) := by
        rw [hpowα, div_eq_mul_inv]; ring

/-- Bell polynomial identity for the reciprocal-square-root expansion `A₈`:
`B_{n,k}(2!, 3!, 4!, …) = (n! / k!) ∑_{l=0}^k (-1)^{k - l} C(k, l) C(n + 2l - 1, n)`. -/
theorem bell_A8 {n k : ℕ} (hk : 1 ≤ k) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ ((j + 1).factorial : ℝ)) =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        ∑ l ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * ((n + 2 * l - 1).choose n : ℝ) := by
  cases n with
  | zero =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Combinatorics.incompleteBellPoly_zero_succ]
    have hsum :
        ∑ l ∈ Finset.range (k' + 1 + 1),
            (-1 : ℝ) ^ (k' + 1 - l) * ((k' + 1).choose l : ℝ) *
              ((0 + 2 * l - 1).choose 0 : ℝ) = 0 := by
      have hbin := add_pow (1 : ℝ) (-1 : ℝ) (k' + 1)
      simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero k'), one_pow, one_mul] at hbin
      rw [hbin]; refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [Nat.choose_zero_right]
    rw [hsum, mul_zero]
  | succ m =>
    have hexp :
        PowerSeries.expGenSeries (fun j ↦ ((j + 1).factorial : ℝ)) =
          (PowerSeries.invOneSubPow ℝ 2 : ℝ⟦X⟧) - 1 := by
      ext r; cases r with
      | zero =>
        rw [PowerSeries.coeff_expGenSeries_zero, map_sub, PowerSeries.coeff_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]; simp
      | succ r =>
        rw [PowerSeries.coeff_expGenSeries_succ, map_sub, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)), sub_zero,
          PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
        simp only [map_inv₀, map_natCast]
        have hch : (1 + (r + 1)).choose 1 = r + 2 := by rw [Nat.choose_one_right]; omega
        rw [hch, Nat.factorial_succ (r + 1)]
        have hrf : ((r + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
        push_cast; field_simp [hrf]; ring
    have hpow2 : ∀ l : ℕ,
        ((PowerSeries.invOneSubPow ℝ 2 : ℝ⟦X⟧)) ^ l =
          (PowerSeries.invOneSubPow ℝ (2 * l) : ℝ⟦X⟧) := by
      intro l; induction l with
      | zero => rw [pow_zero, mul_zero, PowerSeries.invOneSubPow_zero, Units.val_one]
      | succ l ih =>
        rw [pow_succ, ih, show 2 * (l + 1) = 2 * l + 2 by omega,
          PowerSeries.invOneSubPow_add, Units.val_mul]
    rw [incompleteBellPoly_eq_factorial_div_mul_coeff, hexp,
      show (PowerSeries.invOneSubPow ℝ 2 : ℝ⟦X⟧) - 1 =
        (PowerSeries.invOneSubPow ℝ 2 : ℝ⟦X⟧) + (-1) by ring, add_pow, map_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hpow2, show (-1 : ℝ⟦X⟧) ^ (k - l) = PowerSeries.C ((-1 : ℝ) ^ (k - l)) by simp,
      show (k.choose l : ℝ⟦X⟧) = PowerSeries.C (k.choose l : ℝ) by simp,
      show (PowerSeries.invOneSubPow ℝ (2 * l) : ℝ⟦X⟧) *
          PowerSeries.C ((-1 : ℝ) ^ (k - l)) * PowerSeries.C (k.choose l : ℝ) =
        PowerSeries.C ((-1 : ℝ) ^ (k - l) * (k.choose l : ℝ)) *
          (PowerSeries.invOneSubPow ℝ (2 * l) : ℝ⟦X⟧) by rw [map_mul]; ring,
      PowerSeries.coeff_C_mul]
    congr 1; cases l with
    | zero =>
      simp only [mul_zero, PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      rw [show m + 1 + 0 - 1 = m by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),
        Nat.cast_zero]
    | succ l' =>
      rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ (2 * (l' + 1))
          (by omega), PowerSeries.coeff_mk]
      congr 1
      have hsymm :
          (2 * (l' + 1) - 1 + (m + 1)).choose (2 * (l' + 1) - 1) =
            (2 * (l' + 1) - 1 + (m + 1)).choose (m + 1) := Nat.choose_symm_add
      rw [hsymm]; congr 1; omega

/-- Bell polynomial identity for the algebraic-fraction expansion `A₉`:
`B_{n,k}(1!, 0, 3!, 0, 5!, 0, …) = ((1 + (-1)^{n+k}) / 2) (n! / k!) C((n + k)/2 - 1, k - 1)`. -/
theorem bell_A9 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ if Odd j then (j.factorial : ℝ) else 0) =
      ((1 + (-1 : ℝ) ^ (n + k)) / 2) * ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        (((n + k) / 2 - 1).choose (k - 1) : ℝ) := by
  have hexp :
      PowerSeries.expGenSeries (fun j ↦ if Odd j then (j.factorial : ℝ) else 0) =
        PowerSeries.X * evenPowSeries 0 := by
    ext m; cases m with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_expGenSeries_succ, PowerSeries.coeff_succ_X_mul]
      simp only [evenPowSeries, PowerSeries.coeff_mk, map_inv₀, map_natCast, Nat.choose_zero_right,
        Nat.cast_one]
      have hm : ((m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      by_cases hodd : Odd (m + 1)
      · have hev : Even m := by obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
        field_simp [hm]
      · have hnev : ¬ Even m := by intro ⟨r, hr⟩; exact hodd ⟨r, by omega⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnev), mul_zero]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [incompleteBellPoly_eq_factorial_div_mul_coeff, hexp, mul_pow, evenPowSeries_zero_pow]
  have hcoeff :
      PowerSeries.coeff n (PowerSeries.X ^ (k' + 1) * evenPowSeries k') =
        PowerSeries.coeff (n - (k' + 1)) (evenPowSeries k') := by
    conv_lhs => rw [show n = (n - (k' + 1)) + (k' + 1) by omega]
    rw [PowerSeries.coeff_X_pow_mul]
  rw [hcoeff]
  simp only [evenPowSeries, PowerSeries.coeff_mk, Nat.add_sub_cancel]
  by_cases hev : Even (n - (k' + 1))
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    have hsum_ev : Even (n + (k' + 1)) := by obtain ⟨r, hr⟩ := hev; exact ⟨r + (k' + 1), by omega⟩
    rw [hsum_ev.neg_one_pow,
      show (n - (k' + 1)) / 2 + k' = (n + (k' + 1)) / 2 - 1 by obtain ⟨r, hr⟩ := hev; omega]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
    have hsum_odd : Odd (n + (k' + 1)) := by
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev; exact ⟨r + (k' + 1), by omega⟩
    rw [hsum_odd.neg_one_pow]; ring

end

end Papers.arxiv_2211_13256
