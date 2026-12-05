module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suk Hyun Sung, Robert Hovden, "On Infinite
   Series of Bessel functions of the First Kind: $\sum_\nu J_{N\nu+p}(x), \sum_\nu (-1)^\nu
   J_{N\nu+p}(x)$", arXiv:2211.01148 (v1), https://arxiv.org/abs/2211.01148. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# General Arithmetic-Progression Series of Bessel Functions of the First Kind

Closed-form evaluations of infinite arithmetic-progression series
`∑_{ν ∈ ℤ} J_{N ν + p}(x)` and alternating series `∑_{ν ∈ ℤ} (-1)^ν J_{N ν + p}(x)` for
positive integer step `N`, integer offset `p`, and complex or real argument `x`, proved via
absolute summability of integer-order Bessel functions, discrete roots-of-unity orthogonality,
and the Jacobi–Anger expansion.

## Main declarations

* `summable_norm_besselJ_int`, `summable_besselJ_int`: unconditional absolute and ordinary
  summability of `n ↦ J_n(x)` over `ℤ` for all `x : ℂ`.
* `sum_rootsOfUnity_zpow`, `sum_odd_rootsOfUnity_zpow`: discrete orthogonality sums for `N`-th
  roots of unity and odd half-step `N`-th roots of unity.
* `hasSum_besselJ_mul_add`, `summable_besselJ_mul_add`, `tsum_besselJ_mul_add`,
  `tsum_besselJ_mul_add_intro`, `hasSum_real_besselJ_mul_add`, `summable_real_besselJ_mul_add`,
  `tsum_real_besselJ_mul_add`: complex and real closed-form sums for `∑_{ν ∈ ℤ} J_{N ν + p}(x)`.
* `hasSum_neg_one_pow_mul_besselJ_mul_add`, `summable_neg_one_pow_mul_besselJ_mul_add`,
  `tsum_neg_one_pow_mul_besselJ_mul_add`, `hasSum_neg_one_pow_mul_real_besselJ_mul_add`,
  `summable_neg_one_pow_mul_real_besselJ_mul_add`, `tsum_neg_one_pow_mul_real_besselJ_mul_add`:
  complex and real closed-form sums for `∑_{ν ∈ ℤ} (-1)^ν J_{N ν + p}(x)`.
* `hasSum_real_of_complex_besselJ`, `hasSum_real_of_complex_alt_besselJ`,
  `exp_mul_I_add_exp_neg_mul_I`, `exp_mul_I_sub_exp_neg_mul_I`,
  `hasSum_besselJ_three_mul_add`, `tsum_besselJ_three_mul_add`,
  `hasSum_real_besselJ_three_mul_add`, `tsum_real_besselJ_three_mul_add`: real-part transfer
  lemmas, Euler pairing identities, and the closed-form step-`3` general-offset formula.

## Source correspondence

* `main.tex` (`arXiv:2211.01148v1`):
  - Introduction, Eq. (0.1): `hasSum_besselJ_three_mul_add`, `tsum_besselJ_three_mul_add`,
    `hasSum_real_besselJ_three_mul_add`, `tsum_real_besselJ_three_mul_add`.
  - Introduction, Eq. (0.2) & Section 1, Theorem 1, Eq. (1.1): `hasSum_besselJ_mul_add`,
    `summable_besselJ_mul_add`, `tsum_besselJ_mul_add`, `tsum_besselJ_mul_add_intro`,
    `hasSum_real_besselJ_mul_add`, `summable_real_besselJ_mul_add`, `tsum_real_besselJ_mul_add`.
  - Introduction, Eq. (0.3) & Section 2, Theorem 2, Eq. (2.1):
    `hasSum_neg_one_pow_mul_besselJ_mul_add`, `summable_neg_one_pow_mul_besselJ_mul_add`,
    `tsum_neg_one_pow_mul_besselJ_mul_add`, `hasSum_neg_one_pow_mul_real_besselJ_mul_add`,
    `summable_neg_one_pow_mul_real_besselJ_mul_add`, `tsum_neg_one_pow_mul_real_besselJ_mul_add`.

## Formalization Notes

None for the general formulas in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_01148

/-! ### Absolute summability and roots-of-unity orthogonality -/

/-- Absolute summability of `n ↦ Complex.besselJ n x` over `ℤ` for every `x : ℂ`. -/
theorem summable_norm_besselJ_int (x : ℂ) :
    Summable fun n : ℤ ↦ ‖Complex.besselJ n x‖ := by
  have hnat : Summable fun m : ℕ ↦ ‖Complex.besselJ (m : ℂ) x‖ := by
    set C : ℝ := Real.exp ((‖x‖ / 2) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((Real.summable_pow_div_factorial (‖x‖ / 2)).mul_left C)
    have hterm_le (j : ℕ) :
        ‖(-1 : ℂ) ^ j * (x / 2) ^ (2 * j + m) / (j.factorial * (j + m).factorial)‖ ≤
          (((‖x‖ / 2) ^ 2) ^ j / j.factorial) * ((‖x‖ / 2) ^ m / m.factorial) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
        Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast, pow_add,
        pow_mul]
      have hfac : (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left m j))
      calc ((‖x‖ / 2) ^ 2) ^ j * (‖x‖ / 2) ^ m / ((j.factorial : ℝ) * (j + m).factorial)
          ≤ ((‖x‖ / 2) ^ 2) ^ j * (‖x‖ / 2) ^ m / ((j.factorial : ℝ) * m.factorial) := by gcongr
        _ = (((‖x‖ / 2) ^ 2) ^ j / j.factorial) * ((‖x‖ / 2) ^ m / m.factorial) := by ring
    have hsum_dom : HasSum (fun j : ℕ ↦
        (((‖x‖ / 2) ^ 2) ^ j / j.factorial) * ((‖x‖ / 2) ^ m / m.factorial))
        (C * ((‖x‖ / 2) ^ m / m.factorial)) := by
      have hexp : HasSum (fun j : ℕ ↦ ((‖x‖ / 2) ^ 2) ^ j / j.factorial) C := by
        simpa [C, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((‖x‖ / 2) ^ 2)
      exact hexp.mul_right _
    have hsub_sum := hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [← (Complex.hasSum_besselJ_natCast m x).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsub_sum).trans
      ((Summable.tsum_le_tsum hterm_le hsub_sum hsum_dom.summable).trans hsum_dom.tsum_eq.le)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun m ↦ ?_⟩
  rw [Int.cast_neg, Complex.besselJ_neg_int, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, Int.cast_natCast]

/-- Unconditional summability of `n ↦ Complex.besselJ n x` over `ℤ` for every `x : ℂ`. -/
theorem summable_besselJ_int (x : ℂ) :
    Summable fun n : ℤ ↦ Complex.besselJ n x :=
  (summable_norm_besselJ_int x).of_norm

private lemma exp_two_mul_I_mul_pi_mul_div_eq_one_iff {N : ℕ} (hN : 0 < N) (k : ℤ) :
    Complex.exp (2 * Complex.I * Real.pi * k / N) = 1 ↔ (N : ℤ) ∣ k := by
  rw [Complex.exp_eq_one_iff]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I) =
        ((N * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have h1 : (2 * Complex.I * Real.pi * k / N : ℂ) * N =
          (m : ℂ) * (2 * Real.pi * Complex.I) * N := by rw [hm]
      rw [div_mul_cancel₀ _ hN0] at h1
      push_cast
      linear_combination h1
    exact Int.cast_injective (mul_right_cancel₀ h2pi hmul)
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hN0]

/-- Discrete orthogonality sum over `N`-th roots of unity:
`∑_{q = 0}^{N - 1} exp(2 π i k q / N) = N` if `N ∣ k`, and `0` otherwise. -/
theorem sum_rootsOfUnity_zpow {N : ℕ} (hN : 0 < N) (k : ℤ) :
    (∑ q ∈ Finset.range N, Complex.exp (2 * Complex.I * Real.pi * k * q / N)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Complex.I * Real.pi * k / N)
  have hpow (q : ℕ) : Complex.exp (2 * Complex.I * Real.pi * k * q / N) = ζ ^ q := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  by_cases hk : (N : ℤ) ∣ k
  · rw [ite_eq_left hk]
    have hζ : ζ = 1 := (exp_two_mul_I_mul_pi_mul_div_eq_one_iff hN k).mpr hk
    simp [hζ]
  · rw [ite_eq_right hk]
    have hζ : ζ ≠ 1 := mt (exp_two_mul_I_mul_pi_mul_div_eq_one_iff hN k).mp hk
    rw [geom_sum_eq hζ N]
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hdiv : (N : ℂ) * (2 * Complex.I * Real.pi * k / N) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hN0]
      rw [hdiv, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hζN, sub_self, zero_div]

/-- Discrete orthogonality sum over odd half-step `N`-th roots of unity:
`∑_{q = 0}^{N - 1} exp(i (2 q + 1) π k / N) = N (-1)^{k / N}` if `N ∣ k`, and `0` otherwise. -/
theorem sum_odd_rootsOfUnity_zpow {N : ℕ} (hN : 0 < N) (k : ℤ) :
    (∑ q ∈ Finset.range N, Complex.exp (Complex.I * (2 * q + 1) * Real.pi * k / N)) =
      if (N : ℤ) ∣ k then (N : ℂ) * (-1 : ℂ) ^ (k / N) else 0 := by
  have hterm (q : ℕ) :
      Complex.exp (Complex.I * (2 * q + 1) * Real.pi * k / N) =
        Complex.exp (Complex.I * Real.pi * k / N) *
          Complex.exp (2 * Complex.I * Real.pi * k * q / N) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootsOfUnity_zpow hN k]
  by_cases hk : (N : ℤ) ∣ k
  · rw [ite_eq_left hk, ite_eq_left hk]
    obtain ⟨m, rfl⟩ := hk
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdiv : ((N : ℤ) * m) / (N : ℤ) = m :=
      Int.mul_ediv_cancel_left m (Int.natCast_ne_zero.mpr hN.ne')
    have hexp : Complex.exp (Complex.I * Real.pi * ((N * m : ℤ) : ℂ) / N) = (-1 : ℂ) ^ m := by
      have harg : (Complex.I * Real.pi * ((N * m : ℤ) : ℂ) / N : ℂ) =
          (m : ℂ) * (Real.pi * Complex.I) := by
        push_cast
        field_simp [hN0]
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hdiv, hexp, mul_comm]
  · simp [hk]

/-! ### Helper lemmas for arithmetic progressions and real-part extraction -/

private lemma injective_natCast_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) :
    Function.Injective (fun ν : ℤ ↦ (N : ℤ) * ν + p) :=
  fun _ _ h ↦ mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN.ne') (add_right_cancel h)

private lemma mem_range_natCast_mul_add_iff (N : ℕ) (p n : ℤ) :
    n ∈ Set.range (fun ν : ℤ ↦ (N : ℤ) * ν + p) ↔ (N : ℤ) ∣ (n - p) := by
  simp only [Set.mem_range, dvd_def]
  constructor
  · rintro ⟨ν, rfl⟩
    exact ⟨ν, by ring⟩
  · rintro ⟨ν, hν⟩
    exact ⟨ν, by linear_combination -hν⟩

private lemma re_inv_natCast_mul_sum_cexp (N : ℕ) (f g : ℕ → ℝ) :
    (((N : ℂ)⁻¹ * ∑ q ∈ Finset.range N,
      Complex.exp ((f q : ℂ) * Complex.I) * Complex.exp ((g q : ℂ) * Complex.I))).re =
      (N : ℝ)⁻¹ * ∑ q ∈ Finset.range N, Real.cos (f q + g q) := by
  rw [show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
    Complex.re_sum]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]

/-- Transfers a `HasSum` identity for integer-order `Complex.besselJ` at a real argument to
`Real.besselJ`. -/
theorem hasSum_real_of_complex_besselJ {a : ℤ → ℤ} {x r : ℝ}
    (h : HasSum (fun ν : ℤ ↦ Complex.besselJ (a ν) (x : ℂ)) (r : ℂ)) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (a ν) x) r := by
  simpa only [← Real.ofReal_besselJ_intCast, Complex.ofReal_re] using Complex.hasSum_re h

/-- Transfers an alternating `HasSum` identity for integer-order `Complex.besselJ` at a real
argument to `Real.besselJ`. -/
theorem hasSum_real_of_complex_alt_besselJ {a : ℤ → ℤ} {x r : ℝ}
    (h : HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (a ν) (x : ℂ)) (r : ℂ)) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (a ν) x) r := by
  have hr := Complex.hasSum_re h
  refine hr.congr_fun fun ν ↦ ?_
  rw [← Real.ofReal_besselJ_intCast]
  have hcast : (-1 : ℂ) ^ ν * (Real.besselJ (a ν) x : ℂ) =
      (((-1 : ℝ) ^ ν * Real.besselJ (a ν) x : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Euler pairing identity `exp(i z) + exp(-i z) = 2 cos z`. -/
theorem exp_mul_I_add_exp_neg_mul_I (z : ℂ) :
    Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z) = 2 * Complex.cos z := by
  rw [Complex.cos, show Complex.I * z = z * Complex.I by ring,
    show -Complex.I * z = -z * Complex.I by ring]
  ring

/-- Euler pairing identity `exp(i z) - exp(-i z) = 2 i sin z`. -/
theorem exp_mul_I_sub_exp_neg_mul_I (z : ℂ) :
    Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z) = 2 * Complex.I * Complex.sin z := by
  rw [Complex.sin, show Complex.I * z = z * Complex.I by ring,
    show -Complex.I * z = -z * Complex.I by ring]
  linear_combination (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) * Complex.I_sq

/-! ### Non-alternating arithmetic-progression Bessel series -/

/-- Closed-form `HasSum` evaluation of `∑_{ν ∈ ℤ} J_{N ν + p}(x)` for `0 < N`, `p : ℤ`, and
`x : ℂ`. -/
theorem hasSum_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (N * ν + p) x)
      ((N : ℂ)⁻¹ * ∑ q ∈ Finset.range N,
        Complex.exp (-Complex.I * 2 * Real.pi * p * q / N) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / N))) := by
  have hq (q : ℕ) :
      HasSum (fun n : ℤ ↦ Complex.besselJ n x *
          Complex.exp (2 * Complex.I * Real.pi * ((n - p : ℤ) : ℂ) * q / N))
        (Complex.exp (-Complex.I * 2 * Real.pi * p * q / N) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / N))) := by
    have hja := (Complex.hasSum_jacobiAnger x (2 * Real.pi * q / N)).mul_left
      (Complex.exp (-Complex.I * 2 * Real.pi * p * q / N))
    have hsin : (Real.sin (2 * Real.pi * q / N) : ℂ) = Complex.sin (2 * Real.pi * q / N) := by
      rw [Complex.ofReal_sin]; push_cast; rfl
    rw [hsin] at hja
    refine hja.congr_fun fun n ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hsum := (hasSum_sum (s := Finset.range N) (fun q _ ↦ hq q)).mul_left (N : ℂ)⁻¹
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsimpl :
      (fun n : ℤ ↦ (N : ℂ)⁻¹ * ∑ q ∈ Finset.range N, Complex.besselJ n x *
        Complex.exp (2 * Complex.I * Real.pi * ((n - p : ℤ) : ℂ) * q / N)) =
      fun n : ℤ ↦ if (N : ℤ) ∣ (n - p) then Complex.besselJ n x else 0 := by
    ext n
    rw [← Finset.mul_sum, sum_rootsOfUnity_zpow hN (n - p)]
    split_ifs
    · rw [mul_left_comm, inv_mul_cancel₀ hN0, mul_one]
    · simp
  rw [hsimpl] at hsum
  have h_off : ∀ n : ℤ, n ∉ Set.range (fun ν : ℤ ↦ (N : ℤ) * ν + p) →
      (if (N : ℤ) ∣ (n - p) then Complex.besselJ n x else 0) = 0 := by
    intro n hn
    rw [mem_range_natCast_mul_add_iff] at hn
    exact ite_eq_right hn
  have hcomp :
      (fun ν : ℤ ↦ if (N : ℤ) ∣ (((N : ℤ) * ν + p) - p) then
        Complex.besselJ (((N : ℤ) * ν + p : ℤ) : ℂ) x else 0) =
      fun ν : ℤ ↦ Complex.besselJ (N * ν + p) x := by
    ext ν
    rw [ite_eq_left ⟨ν, by ring⟩]
    push_cast
    rfl
  rw [← hcomp]
  exact ((injective_natCast_mul_add hN p).hasSum_iff h_off).mpr hsum

/-- Summability of `ν ↦ Complex.besselJ (N * ν + p) x` over `ℤ` for `0 < N`. -/
theorem summable_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℂ) :
    Summable fun ν : ℤ ↦ Complex.besselJ (N * ν + p) x :=
  (hasSum_besselJ_mul_add hN p x).summable

/-- Closed-form `tsum` evaluation of `∑' ν : ℤ, Complex.besselJ (N * ν + p) x`. -/
theorem tsum_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (N * ν + p) x) =
      (N : ℂ)⁻¹ * ∑ q ∈ Finset.range N,
        Complex.exp (-Complex.I * 2 * Real.pi * p * q / N) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / N)) :=
  (hasSum_besselJ_mul_add hN p x).tsum_eq

/-- Commuted-factor form of `tsum_besselJ_mul_add`. -/
theorem tsum_besselJ_mul_add_intro {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (N * ν + p) x) =
      (N : ℂ)⁻¹ * ∑ q ∈ Finset.range N,
        Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / N)) *
          Complex.exp (-Complex.I * 2 * Real.pi * p * q / N) := by
  rw [tsum_besselJ_mul_add hN p x]
  simp_rw [mul_comm]

/-- Real closed-form `HasSum` evaluation of `∑_{ν ∈ ℤ} Real.besselJ (N * ν + p) x`. -/
theorem hasSum_real_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (N * ν + p) x)
      ((N : ℝ)⁻¹ * ∑ q ∈ Finset.range N,
        Real.cos (x * Real.sin (2 * Real.pi * q / N) - 2 * Real.pi * p * q / N)) := by
  have h := Complex.hasSum_re (hasSum_besselJ_mul_add hN p (x : ℂ))
  have hsum_eq :
      (∑ q ∈ Finset.range N,
        Complex.exp (-Complex.I * 2 * Real.pi * p * q / N) *
          Complex.exp (Complex.I * (x : ℂ) * Complex.sin (2 * Real.pi * q / N))) =
      ∑ q ∈ Finset.range N,
        Complex.exp ((-(2 * Real.pi * p * q / N) : ℝ) * Complex.I) *
          Complex.exp ((x * Real.sin (2 * Real.pi * q / N) : ℝ) * Complex.I) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsin : (Real.sin (2 * Real.pi * q / N) : ℂ) = Complex.sin (2 * Real.pi * q / N) := by
      rw [Complex.ofReal_sin]; push_cast; rfl
    rw [← hsin]
    congr 1 <;> · congr 1; push_cast; ring
  rw [hsum_eq, re_inv_natCast_mul_sum_cexp] at h
  simp_rw [add_comm (-(2 * Real.pi * p * _ / N)), ← sub_eq_add_neg] at h
  refine h.congr_fun fun ν ↦ ?_
  rw [Real.besselJ_eq_re]
  push_cast
  rfl

/-- Summability of `ν ↦ Real.besselJ (N * ν + p) x` over `ℤ` for `0 < N`. -/
theorem summable_real_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℝ) :
    Summable fun ν : ℤ ↦ Real.besselJ (N * ν + p) x :=
  (hasSum_real_besselJ_mul_add hN p x).summable

/-- Real closed-form `tsum` evaluation of `∑' ν : ℤ, Real.besselJ (N * ν + p) x`. -/
theorem tsum_real_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (N * ν + p) x) =
      (N : ℝ)⁻¹ * ∑ q ∈ Finset.range N,
        Real.cos (x * Real.sin (2 * Real.pi * q / N) - 2 * Real.pi * p * q / N) :=
  (hasSum_real_besselJ_mul_add hN p x).tsum_eq

/-! ### Alternating arithmetic-progression Bessel series -/

/-- Closed-form `HasSum` evaluation of `∑_{ν ∈ ℤ} (-1)^ν J_{N ν + p}(x)` for `0 < N`, `p : ℤ`,
and `x : ℂ`. -/
theorem hasSum_neg_one_pow_mul_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (N * ν + p) x)
      ((N : ℂ)⁻¹ * ∑ q ∈ Finset.range N,
        Complex.exp (Complex.I * x * Complex.sin ((2 * q + 1) * Real.pi / N)) *
          Complex.exp (-Complex.I * ((2 * q + 1) * Real.pi * p / N))) := by
  have hq (q : ℕ) :
      HasSum (fun n : ℤ ↦ Complex.besselJ n x *
          Complex.exp (Complex.I * (2 * q + 1) * Real.pi * ((n - p : ℤ) : ℂ) / N))
        (Complex.exp (Complex.I * x * Complex.sin ((2 * q + 1) * Real.pi / N)) *
          Complex.exp (-Complex.I * ((2 * q + 1) * Real.pi * p / N))) := by
    have hja := (Complex.hasSum_jacobiAnger x ((2 * q + 1) * Real.pi / N)).mul_right
      (Complex.exp (-Complex.I * ((2 * q + 1) * Real.pi * p / N)))
    have hsin : (Real.sin ((2 * q + 1) * Real.pi / N) : ℂ) =
        Complex.sin ((2 * q + 1) * Real.pi / N) := by
      rw [Complex.ofReal_sin]; push_cast; rfl
    rw [hsin] at hja
    refine hja.congr_fun fun n ↦ ?_
    rw [mul_assoc (Complex.besselJ (n : ℂ) x), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hsum := (hasSum_sum (s := Finset.range N) (fun q _ ↦ hq q)).mul_left (N : ℂ)⁻¹
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsimpl :
      (fun n : ℤ ↦ (N : ℂ)⁻¹ * ∑ q ∈ Finset.range N, Complex.besselJ n x *
        Complex.exp (Complex.I * (2 * q + 1) * Real.pi * ((n - p : ℤ) : ℂ) / N)) =
      fun n : ℤ ↦ if (N : ℤ) ∣ (n - p) then
        (-1 : ℂ) ^ ((n - p) / N) * Complex.besselJ n x else 0 := by
    ext n
    rw [← Finset.mul_sum, sum_odd_rootsOfUnity_zpow hN (n - p)]
    split_ifs
    · field_simp [hN0]
    · simp
  rw [hsimpl] at hsum
  have h_off : ∀ n : ℤ, n ∉ Set.range (fun ν : ℤ ↦ (N : ℤ) * ν + p) →
      (if (N : ℤ) ∣ (n - p) then
        (-1 : ℂ) ^ ((n - p) / N) * Complex.besselJ n x else 0) = 0 := by
    intro n hn
    rw [mem_range_natCast_mul_add_iff] at hn
    exact ite_eq_right hn
  have hcomp :
      (fun ν : ℤ ↦ if (N : ℤ) ∣ (((N : ℤ) * ν + p) - p) then
        (-1 : ℂ) ^ ((((N : ℤ) * ν + p) - p) / N) *
          Complex.besselJ (((N : ℤ) * ν + p : ℤ) : ℂ) x else 0) =
      fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (N * ν + p) x := by
    ext ν
    rw [ite_eq_left ⟨ν, by ring⟩, add_sub_cancel_right,
      Int.mul_ediv_cancel_left ν (Int.natCast_ne_zero.mpr hN.ne')]
    push_cast
    rfl
  rw [← hcomp]
  exact ((injective_natCast_mul_add hN p).hasSum_iff h_off).mpr hsum

/-- Summability of `ν ↦ (-1)^ν * Complex.besselJ (N * ν + p) x` over `ℤ` for `0 < N`. -/
theorem summable_neg_one_pow_mul_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℂ) :
    Summable fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (N * ν + p) x :=
  (hasSum_neg_one_pow_mul_besselJ_mul_add hN p x).summable

/-- Closed-form `tsum` evaluation of `∑' ν : ℤ, (-1)^ν * Complex.besselJ (N * ν + p) x`. -/
theorem tsum_neg_one_pow_mul_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (N * ν + p) x) =
      (N : ℂ)⁻¹ * ∑ q ∈ Finset.range N,
        Complex.exp (Complex.I * x * Complex.sin ((2 * q + 1) * Real.pi / N)) *
          Complex.exp (-Complex.I * ((2 * q + 1) * Real.pi * p / N)) :=
  (hasSum_neg_one_pow_mul_besselJ_mul_add hN p x).tsum_eq

/-- Real closed-form `HasSum` evaluation of `∑_{ν ∈ ℤ} (-1)^ν Real.besselJ (N * ν + p) x`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (N * ν + p) x)
      ((N : ℝ)⁻¹ * ∑ q ∈ Finset.range N,
        Real.cos (x * Real.sin ((2 * q + 1) * Real.pi / N) - (2 * q + 1) * Real.pi * p / N)) := by
  have h := Complex.hasSum_re (hasSum_neg_one_pow_mul_besselJ_mul_add hN p (x : ℂ))
  have hsum_eq :
      (∑ q ∈ Finset.range N,
        Complex.exp (Complex.I * (x : ℂ) * Complex.sin ((2 * q + 1) * Real.pi / N)) *
          Complex.exp (-Complex.I * ((2 * q + 1) * Real.pi * p / N))) =
      ∑ q ∈ Finset.range N,
        Complex.exp ((x * Real.sin ((2 * q + 1) * Real.pi / N) : ℝ) * Complex.I) *
          Complex.exp ((-((2 * q + 1) * Real.pi * p / N) : ℝ) * Complex.I) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsin : (Real.sin ((2 * q + 1) * Real.pi / N) : ℂ) =
        Complex.sin ((2 * q + 1) * Real.pi / N) := by
      rw [Complex.ofReal_sin]; push_cast; rfl
    rw [← hsin]
    congr 1 <;> · congr 1; push_cast; ring
  rw [hsum_eq, re_inv_natCast_mul_sum_cexp] at h
  simp_rw [← sub_eq_add_neg] at h
  refine h.congr_fun fun ν ↦ ?_
  rw [Real.besselJ_eq_re, ← Complex.re_ofReal_mul]
  push_cast
  rfl

/-- Summability of `ν ↦ (-1)^ν * Real.besselJ (N * ν + p) x` over `ℤ` for `0 < N`. -/
theorem summable_neg_one_pow_mul_real_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℝ) :
    Summable fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (N * ν + p) x :=
  (hasSum_neg_one_pow_mul_real_besselJ_mul_add hN p x).summable

/-- Real closed-form `tsum` evaluation of `∑' ν : ℤ, (-1)^ν * Real.besselJ (N * ν + p) x`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_mul_add {N : ℕ} (hN : 0 < N) (p : ℤ) (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (N * ν + p) x) =
      (N : ℝ)⁻¹ * ∑ q ∈ Finset.range N,
        Real.cos (x * Real.sin ((2 * q + 1) * Real.pi / N) - (2 * q + 1) * Real.pi * p / N) :=
  (hasSum_neg_one_pow_mul_real_besselJ_mul_add hN p x).tsum_eq

/-! ### Step-`3` general-offset closed form -/

/-- Closed-form `HasSum` evaluation of `∑_{ν ∈ ℤ} J_{3 ν + p}(x)` for `p : ℤ` and `x : ℂ`. -/
theorem hasSum_besselJ_three_mul_add (p : ℤ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (3 * ν + p) x)
      ((1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3))) := by
  have h := hasSum_besselJ_mul_add (by decide : 0 < 3) p x
  push_cast at h
  have hsin1 : Complex.sin (2 * Real.pi * ((1 : ℕ) : ℂ) / 3) = (Real.sqrt 3 / 2 : ℂ) := by
    have hr : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hc := congrArg Complex.ofReal hr
    simpa [Complex.ofReal_sin] using hc
  have hsin2 : Complex.sin (2 * Real.pi * ((2 : ℕ) : ℂ) / 3) = -(Real.sqrt 3 / 2 : ℂ) := by
    have hr : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_three]
    have hc := congrArg Complex.ofReal hr
    rw [Complex.ofReal_sin] at hc
    rw [show (2 : ℂ) * Real.pi * ((2 : ℕ) : ℂ) / 3 = ((4 * Real.pi / 3 : ℝ) : ℂ) by
      push_cast; ring, hc]
    push_cast
    ring
  set z : ℂ := x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3
  have ht0 :
      Complex.exp (-Complex.I * 2 * Real.pi * p * ((0 : ℕ) : ℂ) / 3) *
        Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * ((0 : ℕ) : ℂ) / 3)) = 1 := by
    simp
  have ht1 :
      Complex.exp (-Complex.I * 2 * Real.pi * p * ((1 : ℕ) : ℂ) / 3) *
        Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * ((1 : ℕ) : ℂ) / 3)) =
      Complex.exp (Complex.I * z) := by
    rw [hsin1, ← Complex.exp_add]
    congr 1
    dsimp [z]
    ring
  have ht2 :
      Complex.exp (-Complex.I * 2 * Real.pi * p * ((2 : ℕ) : ℂ) / 3) *
        Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * ((2 : ℕ) : ℂ) / 3)) =
      Complex.exp (-Complex.I * z) := by
    rw [hsin2, ← Complex.exp_add]
    have harg :
        (-Complex.I * 2 * Real.pi * p * ((2 : ℕ) : ℂ) / 3 +
          Complex.I * x * -(Real.sqrt 3 / 2 : ℂ)) =
        -Complex.I * z + ((-p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [z]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  have hrhs :
      ((3 : ℂ)⁻¹ * ∑ q ∈ Finset.range 3,
        Complex.exp (-Complex.I * 2 * Real.pi * p * q / 3) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / 3))) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos z) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ht0, ht1, ht2,
      add_assoc, exp_mul_I_add_exp_neg_mul_I z, one_div]
  rwa [hrhs] at h

/-- Closed-form `tsum` evaluation of `∑' ν : ℤ, Complex.besselJ (3 * ν + p) x`. -/
theorem tsum_besselJ_three_mul_add (p : ℤ) (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (3 * ν + p) x) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3)) :=
  (hasSum_besselJ_three_mul_add p x).tsum_eq

/-- Real closed-form `HasSum` evaluation of `∑_{ν ∈ ℤ} Real.besselJ (3 * ν + p) x`. -/
theorem hasSum_real_besselJ_three_mul_add (p : ℤ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (3 * ν + p) x)
      ((1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3))) := by
  have h := Complex.hasSum_re (hasSum_besselJ_three_mul_add p (x : ℂ))
  have hcast :
      (((1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3)) : ℝ) : ℂ) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos ((x : ℂ) * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_cos]
    push_cast
    rfl
  rw [← hcast, Complex.ofReal_re] at h
  refine h.congr_fun fun ν ↦ ?_
  rw [Real.besselJ_eq_re]
  push_cast
  rfl

/-- Real closed-form `tsum` evaluation of `∑' ν : ℤ, Real.besselJ (3 * ν + p) x`. -/
theorem tsum_real_besselJ_three_mul_add (p : ℤ) (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (3 * ν + p) x) =
      (1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3)) :=
  (hasSum_real_besselJ_three_mul_add p x).tsum_eq

end Papers.arxiv_2211_01148

end
