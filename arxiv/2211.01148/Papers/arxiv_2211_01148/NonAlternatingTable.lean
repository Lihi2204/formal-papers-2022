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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2211_01148.GeneralSeries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Closed-Form Table for Non-Alternating Arithmetic-Progression Bessel Series

Closed-form evaluations (`HasSum` and `tsum`, over both `ℂ` and `ℝ`) of the infinite series
`∑_{ν ∈ ℤ} J_{N ν + p}(x)` for step sizes `1 ≤ N ≤ 6` and residue offsets `0 ≤ p < N`, together
with general-offset closed forms for `N = 4, 5, 6`.

## Main declarations

* Step `N = 1`: `hasSum_besselJ_one_zero`, `tsum_besselJ_one_zero`,
  `hasSum_real_besselJ_one_zero`, `tsum_real_besselJ_one_zero`.
* Step `N = 2`: `hasSum_besselJ_two_zero` through `tsum_real_besselJ_two_one`.
* Step `N = 3`: `hasSum_besselJ_three_zero` through `tsum_real_besselJ_three_two`.
* Step `N = 4`: general-offset `hasSum_besselJ_four_mul_add`, `tsum_besselJ_four_mul_add`,
  `hasSum_real_besselJ_four_mul_add`, `tsum_real_besselJ_four_mul_add`, and table entries
  `hasSum_besselJ_four_zero` through `tsum_real_besselJ_four_three`.
* Step `N = 5`: general-offset `hasSum_besselJ_five_mul_add`, `tsum_besselJ_five_mul_add`,
  `hasSum_real_besselJ_five_mul_add`, `tsum_real_besselJ_five_mul_add`, and table entries
  `hasSum_besselJ_five_zero` through `tsum_real_besselJ_five_four`.
* Step `N = 6`: general-offset `hasSum_besselJ_six_mul_add`, `tsum_besselJ_six_mul_add`,
  `hasSum_real_besselJ_six_mul_add`, `tsum_real_besselJ_six_mul_add`, and table entries
  `hasSum_besselJ_six_zero` through `tsum_real_besselJ_six_five`.

## Source correspondence

* `main.tex` (`arXiv:2211.01148v1`):
  - Section 1, Corollary 1 table (`1 ≤ N ≤ 6`, `0 ≤ p < N`): all 21 non-alternating rows,
    each formalized in complex and real `HasSum` and `tsum` forms.

## Formalization Notes

In `main.tex` (`arXiv:2211.01148v1`), Section 1, Corollary 1, the
table rows for `(N, p) = (6, 1)` and `(6, 5)` omit the variable `x` inside the sine argument,
writing `±(1 / √3) sin(√3 / 2)` instead of `±(1 / √3) sin(x √3 / 2)`. The declarations
`hasSum_besselJ_six_one`, `tsum_besselJ_six_one`, `hasSum_real_besselJ_six_one`,
`tsum_real_besselJ_six_one`, `hasSum_besselJ_six_five`, `tsum_besselJ_six_five`,
`hasSum_real_besselJ_six_five`, and `tsum_real_besselJ_six_five` formalize the corrected
identities.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_01148

/-! ### Private real-transfer and root-of-unity pairing helpers -/

private lemma hasSum_real_of_complex_besselJ_fn (a : ℤ → ℤ) {g : ℤ → ℝ} {f : ℤ → ℂ}
    {x r : ℝ} {rC : ℂ}
    (hC : HasSum (fun ν : ℤ ↦ Complex.besselJ (f ν) (x : ℂ)) rC)
    (hg : ∀ ν : ℤ, g ν = a ν) (hf : ∀ ν : ℤ, f ν = a ν) (hr : (r : ℂ) = rC) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (g ν) x) r := by
  have h1 : HasSum (fun ν : ℤ ↦ Complex.besselJ (a ν) (x : ℂ)) (r : ℂ) := by
    rw [hr]
    exact hC.congr_fun fun ν ↦ by rw [hf ν]
  exact (hasSum_real_of_complex_besselJ h1).congr_fun fun ν ↦ by rw [hg ν]

private lemma hasSum_real_of_complex_mul (N : ℕ) {g : ℤ → ℝ} {f : ℤ → ℂ}
    {x r : ℝ} {rC : ℂ}
    (hC : HasSum (fun ν : ℤ ↦ Complex.besselJ (f ν) (x : ℂ)) rC)
    (hg : ∀ ν : ℤ, g ν = ((N * ν : ℤ) : ℝ))
    (hf : ∀ ν : ℤ, f ν = ((N * ν : ℤ) : ℂ))
    (hr : (r : ℂ) = rC) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (g ν) x) r :=
  hasSum_real_of_complex_besselJ_fn (fun ν ↦ N * ν) hC hg hf hr

private lemma hasSum_real_of_complex_mul_add (N p : ℕ) {g : ℤ → ℝ} {f : ℤ → ℂ}
    {x r : ℝ} {rC : ℂ}
    (hC : HasSum (fun ν : ℤ ↦ Complex.besselJ (f ν) (x : ℂ)) rC)
    (hg : ∀ ν : ℤ, g ν = ((N * ν + p : ℤ) : ℝ))
    (hf : ∀ ν : ℤ, f ν = ((N * ν + p : ℤ) : ℂ))
    (hr : (r : ℂ) = rC) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (g ν) x) r :=
  hasSum_real_of_complex_besselJ_fn (fun ν ↦ N * ν + p) hC hg hf hr

private lemma besselJ_summand_half (k p : ℕ) (hk : k ≠ 0) (x : ℂ) :
    Complex.exp (-Complex.I * 2 * Real.pi * p * k / (2 * k)) *
      Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * k / (2 * k))) =
    (-1 : ℂ) ^ p := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hsin : Complex.sin (2 * Real.pi * k / (2 * k)) = 0 := by
    rw [show 2 * Real.pi * (k : ℂ) / (2 * k) = Real.pi by field_simp [hk0]]
    exact Complex.sin_pi
  have hexp : (-Complex.I * 2 * Real.pi * p * k / (2 * k)) =
      (p : ℂ) * (-(Real.pi * Complex.I)) := by
    field_simp [hk0]
  rw [hsin, mul_zero, Complex.exp_zero, mul_one, hexp, Complex.exp_nat_mul,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma besselJ_summand_pair {N p q q' : ℕ} (hN : N ≠ 0) (hqq' : q + q' = N)
    (x s : ℂ) (hs : Complex.sin (2 * Real.pi * q / N) = s) :
    Complex.exp (-Complex.I * 2 * Real.pi * p * q / N) *
        Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / N)) +
      Complex.exp (-Complex.I * 2 * Real.pi * p * q' / N) *
        Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q' / N)) =
    2 * Complex.cos (x * s - 2 * Real.pi * p * q / N) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hq' : (q' : ℂ) = N - q := by
    have h := congrArg (Nat.cast (R := ℂ)) hqq'
    push_cast at h
    linear_combination h
  have hs' : Complex.sin (2 * Real.pi * q' / N) = -s := by
    rw [hq', show 2 * Real.pi * ((N : ℂ) - q) / N = 2 * Real.pi - 2 * Real.pi * q / N by
      field_simp [hN0], sub_eq_add_neg, Complex.sin_add, Complex.sin_two_pi,
      Complex.cos_two_pi, Complex.sin_neg, hs]
    ring
  set z : ℂ := x * s - 2 * Real.pi * p * q / N
  have ht1 :
      Complex.exp (-Complex.I * 2 * Real.pi * p * q / N) *
        Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / N)) =
      Complex.exp (Complex.I * z) := by
    rw [hs, ← Complex.exp_add]
    congr 1
    dsimp [z]
    ring
  have ht2 :
      Complex.exp (-Complex.I * 2 * Real.pi * p * q' / N) *
        Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q' / N)) =
      Complex.exp (-Complex.I * z) := by
    rw [hs', ← Complex.exp_add]
    have harg :
        (-Complex.I * 2 * Real.pi * p * q' / N + Complex.I * x * -s) =
        -Complex.I * z + ((-p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hq']
      dsimp [z]
      push_cast
      field_simp [hN0]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  rw [ht1, ht2, exp_mul_I_add_exp_neg_mul_I]

private lemma complex_sin_pi_div_three :
    Complex.sin (Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin, Real.sin_pi_div_three]
  push_cast
  rfl

private lemma complex_cos_pi_div_three :
    Complex.cos (Real.pi / 3) = 1 / 2 := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, Real.cos_pi_div_three]
  push_cast
  rfl

private lemma complex_sin_two_pi_div_three :
    Complex.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show (2 : ℂ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Complex.sin_pi_sub,
    complex_sin_pi_div_three]

private lemma complex_cos_two_pi_div_three :
    Complex.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show (2 : ℂ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Complex.cos_pi_sub,
    complex_cos_pi_div_three]
  ring

private lemma complex_cos_sub_pi_div_three_add (u : ℂ) :
    Complex.cos (u - Real.pi / 3) + Complex.cos (u - 2 * Real.pi / 3) =
      Real.sqrt 3 * Complex.sin u := by
  rw [Complex.cos_sub, Complex.cos_sub, complex_cos_pi_div_three, complex_sin_pi_div_three,
    complex_cos_two_pi_div_three, complex_sin_two_pi_div_three]
  ring

private lemma complex_cos_sub_two_pi_div_three_add (u : ℂ) :
    Complex.cos (u - 2 * Real.pi / 3) + Complex.cos (u - 4 * Real.pi / 3) =
      -Complex.cos u := by
  rw [show u - 4 * Real.pi / 3 = (u - Real.pi / 3) - Real.pi by ring, Complex.cos_sub_pi,
    Complex.cos_sub, Complex.cos_sub, complex_cos_pi_div_three, complex_sin_pi_div_three,
    complex_cos_two_pi_div_three, complex_sin_two_pi_div_three]
  ring

private lemma complex_inv_three_mul_sqrt_three :
    (1 / 3 : ℂ) * Real.sqrt 3 = (Real.sqrt 3 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  field_simp [hne]
  linear_combination hsq

/-! ### Step `N = 1` -/

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_ν(x) = 1`. -/
theorem hasSum_besselJ_one_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ ν x) 1 := by
  have h := hasSum_besselJ_mul_add (by decide : 0 < 1) 0 x
  simp only [Nat.cast_one, one_mul, Int.cast_zero, add_zero, Finset.range_one,
    Finset.sum_singleton, CharP.cast_eq_zero, mul_zero, zero_div, Complex.exp_zero,
    Complex.sin_zero, mul_one, inv_one] at h
  exact h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_ν(x) = 1`. -/
theorem tsum_besselJ_one_zero (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ ν x) = 1 :=
  (hasSum_besselJ_one_zero x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_ν(x) = 1`. -/
theorem hasSum_real_besselJ_one_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ ν x) 1 :=
  hasSum_real_of_complex_besselJ (a := fun ν : ℤ ↦ ν) (hasSum_besselJ_one_zero (x : ℂ))

/-- Real `tsum` evaluation `∑' ν : ℤ, J_ν(x) = 1`. -/
theorem tsum_real_besselJ_one_zero (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ ν x) = 1 :=
  (hasSum_real_besselJ_one_zero x).tsum_eq

/-! ### Step `N = 2` -/

private lemma hasSum_besselJ_two_mul_add (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (2 * ν + p) x)
      ((1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ p)) := by
  have h := hasSum_besselJ_mul_add (by decide : 0 < 2) p x
  push_cast at h
  have h1 := besselJ_summand_half 1 p (by decide) x
  simp only [Nat.cast_one, mul_one] at h1
  have hrhs :
      ((2 : ℂ)⁻¹ * ∑ q ∈ Finset.range 2,
        Complex.exp (-Complex.I * 2 * Real.pi * p * q / 2) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / 2))) =
      (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ p) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, Complex.exp_zero,
      Complex.sin_zero, mul_one]
    linear_combination (2 : ℂ)⁻¹ * h1
  rwa [hrhs] at h

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{2 ν}(x) = 1`. -/
theorem hasSum_besselJ_two_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (2 * ν) x) 1 := by
  have h := hasSum_besselJ_two_mul_add 0 x
  norm_num at h
  exact h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{2 ν}(x) = 1`. -/
theorem tsum_besselJ_two_zero (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (2 * ν) x) = 1 :=
  (hasSum_besselJ_two_zero x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{2 ν}(x) = 1`. -/
theorem hasSum_real_besselJ_two_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (2 * ν) x) 1 :=
  hasSum_real_of_complex_mul 2 (hasSum_besselJ_two_zero (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{2 ν}(x) = 1`. -/
theorem tsum_real_besselJ_two_zero (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (2 * ν) x) = 1 :=
  (hasSum_real_besselJ_two_zero x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{2 ν + 1}(x) = 0`. -/
theorem hasSum_besselJ_two_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (2 * ν + 1) x) 0 := by
  have h := hasSum_besselJ_two_mul_add 1 x
  norm_num at h
  exact h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{2 ν + 1}(x) = 0`. -/
theorem tsum_besselJ_two_one (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (2 * ν + 1) x) = 0 :=
  (hasSum_besselJ_two_one x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{2 ν + 1}(x) = 0`. -/
theorem hasSum_real_besselJ_two_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (2 * ν + 1) x) 0 :=
  hasSum_real_of_complex_mul_add 2 1 (hasSum_besselJ_two_one (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{2 ν + 1}(x) = 0`. -/
theorem tsum_real_besselJ_two_one (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (2 * ν + 1) x) = 0 :=
  (hasSum_real_besselJ_two_one x).tsum_eq

/-! ### Step `N = 3` -/

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{3 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem hasSum_besselJ_three_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (3 * ν) x)
      ((1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2))) := by
  have h := hasSum_besselJ_three_mul_add 0 x
  simpa using h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{3 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem tsum_besselJ_three_zero (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (3 * ν) x) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_besselJ_three_zero x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{3 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem hasSum_real_besselJ_three_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (3 * ν) x)
      ((1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2))) :=
  hasSum_real_of_complex_mul 3 (hasSum_besselJ_three_zero (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{3 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem tsum_real_besselJ_three_zero (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (3 * ν) x) =
      (1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_real_besselJ_three_zero x).tsum_eq

/-- Complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{3 ν + 1}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 2 π / 3))`. -/
theorem hasSum_besselJ_three_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (3 * ν + 1) x)
      ((1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3))) := by
  have h := hasSum_besselJ_three_mul_add 1 x
  simpa using h

/-- Complex `tsum` evaluation
`∑' ν : ℤ, J_{3 ν + 1}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 2 π / 3))`. -/
theorem tsum_besselJ_three_one (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (3 * ν + 1) x) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3)) :=
  (hasSum_besselJ_three_one x).tsum_eq

/-- Real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{3 ν + 1}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 2 π / 3))`. -/
theorem hasSum_real_besselJ_three_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (3 * ν + 1) x)
      ((1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3))) :=
  hasSum_real_of_complex_mul_add 3 1 (hasSum_besselJ_three_one (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation
`∑' ν : ℤ, J_{3 ν + 1}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 2 π / 3))`. -/
theorem tsum_real_besselJ_three_one (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (3 * ν + 1) x) =
      (1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3)) :=
  (hasSum_real_besselJ_three_one x).tsum_eq

/-- Complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{3 ν + 2}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 4 π / 3))`. -/
theorem hasSum_besselJ_three_two (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (3 * ν + 2) x)
      ((1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 4 * Real.pi / 3))) := by
  have h := hasSum_besselJ_three_mul_add 2 x
  rw [show 2 * (Real.pi : ℂ) * ((2 : ℤ) : ℂ) / 3 = 4 * Real.pi / 3 by push_cast; ring] at h
  exact h

/-- Complex `tsum` evaluation
`∑' ν : ℤ, J_{3 ν + 2}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 4 π / 3))`. -/
theorem tsum_besselJ_three_two (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (3 * ν + 2) x) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 4 * Real.pi / 3)) :=
  (hasSum_besselJ_three_two x).tsum_eq

/-- Real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{3 ν + 2}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 4 π / 3))`. -/
theorem hasSum_real_besselJ_three_two (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (3 * ν + 2) x)
      ((1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2 - 4 * Real.pi / 3))) :=
  hasSum_real_of_complex_mul_add 3 2 (hasSum_besselJ_three_two (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation
`∑' ν : ℤ, J_{3 ν + 2}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 4 π / 3))`. -/
theorem tsum_real_besselJ_three_two (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (3 * ν + 2) x) =
      (1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2 - 4 * Real.pi / 3)) :=
  (hasSum_real_besselJ_three_two x).tsum_eq

/-! ### Step `N = 4` -/

/-- General-offset complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{4 ν + p}(x) = (1 / 4) (1 + (-1)^p + 2 cos(x - π p / 2))`. -/
theorem hasSum_besselJ_four_mul_add (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (4 * ν + p) x)
      ((1 / 4 : ℂ) * (1 + (-1 : ℂ) ^ p + 2 * Complex.cos (x - Real.pi * p / 2))) := by
  have h := hasSum_besselJ_mul_add (by decide : 0 < 4) p x
  push_cast at h
  have hsin1 : Complex.sin (2 * Real.pi * ((1 : ℕ) : ℂ) / 4) = 1 := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℂ) / 4 = Real.pi / 2 by ring, Complex.sin_pi_div_two]
  have hpair := besselJ_summand_pair (N := 4) (p := p) (q := 1) (q' := 3)
    (by decide) (by decide) x 1 hsin1
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one] at hpair
  rw [show x - 2 * Real.pi * (p : ℂ) / 4 = x - Real.pi * p / 2 by ring] at hpair
  have hhalf := besselJ_summand_half 2 p (by decide) x
  simp only [Nat.cast_ofNat] at hhalf
  rw [show (2 : ℂ) * 2 = 4 by norm_num] at hhalf
  have hrhs :
      ((4 : ℂ)⁻¹ * ∑ q ∈ Finset.range 4,
        Complex.exp (-Complex.I * 2 * Real.pi * p * q / 4) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / 4))) =
      (1 / 4 : ℂ) * (1 + (-1 : ℂ) ^ p + 2 * Complex.cos (x - Real.pi * p / 2)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div,
      Complex.exp_zero, Complex.sin_zero, mul_one]
    linear_combination (4 : ℂ)⁻¹ * (hhalf + hpair)
  rwa [hrhs] at h

/-- General-offset complex `tsum` evaluation
`∑' ν : ℤ, J_{4 ν + p}(x) = (1 / 4) (1 + (-1)^p + 2 cos(x - π p / 2))`. -/
theorem tsum_besselJ_four_mul_add (p : ℕ) (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (4 * ν + p) x) =
      (1 / 4 : ℂ) * (1 + (-1 : ℂ) ^ p + 2 * Complex.cos (x - Real.pi * p / 2)) :=
  (hasSum_besselJ_four_mul_add p x).tsum_eq

/-- General-offset real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{4 ν + p}(x) = (1 / 4) (1 + (-1)^p + 2 cos(x - π p / 2))`. -/
theorem hasSum_real_besselJ_four_mul_add (p : ℕ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (4 * ν + p) x)
      ((1 / 4 : ℝ) * (1 + (-1 : ℝ) ^ p + 2 * Real.cos (x - Real.pi * p / 2))) :=
  hasSum_real_of_complex_mul_add 4 p (hasSum_besselJ_four_mul_add p (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- General-offset real `tsum` evaluation
`∑' ν : ℤ, J_{4 ν + p}(x) = (1 / 4) (1 + (-1)^p + 2 cos(x - π p / 2))`. -/
theorem tsum_real_besselJ_four_mul_add (p : ℕ) (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (4 * ν + p) x) =
      (1 / 4 : ℝ) * (1 + (-1 : ℝ) ^ p + 2 * Real.cos (x - Real.pi * p / 2)) :=
  (hasSum_real_besselJ_four_mul_add p x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{4 ν}(x) = cos(x / 2)^2`. -/
theorem hasSum_besselJ_four_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (4 * ν) x) (Complex.cos (x / 2) ^ 2) := by
  have h := hasSum_besselJ_four_mul_add 0 x
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_zero, zero_div, sub_zero] at h
  rw [Complex.cos_sq, show (2 : ℂ) * (x / 2) = x by ring]
  rwa [show (1 / 4 : ℂ) * (1 + 1 + 2 * Complex.cos x) = 1 / 2 + Complex.cos x / 2 by ring] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{4 ν}(x) = cos(x / 2)^2`. -/
theorem tsum_besselJ_four_zero (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (4 * ν) x) = Complex.cos (x / 2) ^ 2 :=
  (hasSum_besselJ_four_zero x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{4 ν}(x) = cos(x / 2)^2`. -/
theorem hasSum_real_besselJ_four_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (4 * ν) x) (Real.cos (x / 2) ^ 2) :=
  hasSum_real_of_complex_mul 4 (hasSum_besselJ_four_zero (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{4 ν}(x) = cos(x / 2)^2`. -/
theorem tsum_real_besselJ_four_zero (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (4 * ν) x) = Real.cos (x / 2) ^ 2 :=
  (hasSum_real_besselJ_four_zero x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{4 ν + 1}(x) = (1 / 2) sin x`. -/
theorem hasSum_besselJ_four_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (4 * ν + 1) x) ((1 / 2 : ℂ) * Complex.sin x) := by
  have h := hasSum_besselJ_four_mul_add 1 x
  rw [Nat.cast_one, pow_one, mul_one, Complex.cos_sub_pi_div_two] at h
  rwa [show (1 / 4 : ℂ) * (1 + -1 + 2 * Complex.sin x) = (1 / 2 : ℂ) * Complex.sin x by ring] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{4 ν + 1}(x) = (1 / 2) sin x`. -/
theorem tsum_besselJ_four_one (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (4 * ν + 1) x) = (1 / 2 : ℂ) * Complex.sin x :=
  (hasSum_besselJ_four_one x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{4 ν + 1}(x) = (1 / 2) sin x`. -/
theorem hasSum_real_besselJ_four_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (4 * ν + 1) x) ((1 / 2 : ℝ) * Real.sin x) :=
  hasSum_real_of_complex_mul_add 4 1 (hasSum_besselJ_four_one (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{4 ν + 1}(x) = (1 / 2) sin x`. -/
theorem tsum_real_besselJ_four_one (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (4 * ν + 1) x) = (1 / 2 : ℝ) * Real.sin x :=
  (hasSum_real_besselJ_four_one x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{4 ν + 2}(x) = sin(x / 2)^2`. -/
theorem hasSum_besselJ_four_two (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (4 * ν + 2) x) (Complex.sin (x / 2) ^ 2) := by
  have h := hasSum_besselJ_four_mul_add 2 x
  rw [Nat.cast_ofNat, show (-1 : ℂ) ^ 2 = 1 by norm_num,
    show (Real.pi : ℂ) * 2 / 2 = Real.pi by ring, Complex.cos_sub_pi] at h
  rw [Complex.sin_sq, Complex.cos_sq, show (2 : ℂ) * (x / 2) = x by ring]
  rwa [show (1 / 4 : ℂ) * (1 + 1 + 2 * -Complex.cos x) =
    1 - (1 / 2 + Complex.cos x / 2) by ring] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{4 ν + 2}(x) = sin(x / 2)^2`. -/
theorem tsum_besselJ_four_two (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (4 * ν + 2) x) = Complex.sin (x / 2) ^ 2 :=
  (hasSum_besselJ_four_two x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{4 ν + 2}(x) = sin(x / 2)^2`. -/
theorem hasSum_real_besselJ_four_two (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (4 * ν + 2) x) (Real.sin (x / 2) ^ 2) :=
  hasSum_real_of_complex_mul_add 4 2 (hasSum_besselJ_four_two (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{4 ν + 2}(x) = sin(x / 2)^2`. -/
theorem tsum_real_besselJ_four_two (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (4 * ν + 2) x) = Real.sin (x / 2) ^ 2 :=
  (hasSum_real_besselJ_four_two x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{4 ν + 3}(x) = -(1 / 2) sin x`. -/
theorem hasSum_besselJ_four_three (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (4 * ν + 3) x) (-(1 / 2 : ℂ) * Complex.sin x) := by
  have h := hasSum_besselJ_four_mul_add 3 x
  rw [Nat.cast_ofNat, show (-1 : ℂ) ^ 3 = -1 by norm_num,
    show x - (Real.pi : ℂ) * 3 / 2 = (x - Real.pi / 2) - Real.pi by ring,
    Complex.cos_sub_pi, Complex.cos_sub_pi_div_two] at h
  rwa [show (1 / 4 : ℂ) * (1 + -1 + 2 * -Complex.sin x) = -(1 / 2 : ℂ) * Complex.sin x by ring] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{4 ν + 3}(x) = -(1 / 2) sin x`. -/
theorem tsum_besselJ_four_three (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (4 * ν + 3) x) = -(1 / 2 : ℂ) * Complex.sin x :=
  (hasSum_besselJ_four_three x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{4 ν + 3}(x) = -(1 / 2) sin x`. -/
theorem hasSum_real_besselJ_four_three (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (4 * ν + 3) x) (-(1 / 2 : ℝ) * Real.sin x) :=
  hasSum_real_of_complex_mul_add 4 3 (hasSum_besselJ_four_three (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{4 ν + 3}(x) = -(1 / 2) sin x`. -/
theorem tsum_real_besselJ_four_three (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (4 * ν + 3) x) = -(1 / 2 : ℝ) * Real.sin x :=
  (hasSum_real_besselJ_four_three x).tsum_eq

/-! ### Step `N = 5` -/

/-- General-offset complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + p}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 2πp/5) + 2 cos(x sin(4π/5) - 4πp/5))`.
-/
theorem hasSum_besselJ_five_mul_add (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (5 * ν + p) x)
      ((1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 2 * Real.pi * p / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 4 * Real.pi * p / 5))) := by
  have h := hasSum_besselJ_mul_add (by decide : 0 < 5) p x
  push_cast at h
  have hsin1 : Complex.sin (2 * Real.pi * ((1 : ℕ) : ℂ) / 5) =
      (Real.sin (2 * Real.pi / 5) : ℂ) := by
    rw [Complex.ofReal_sin]
    push_cast
    ring_nf
  have hsin2 : Complex.sin (2 * Real.pi * ((2 : ℕ) : ℂ) / 5) =
      (Real.sin (4 * Real.pi / 5) : ℂ) := by
    rw [Complex.ofReal_sin]
    push_cast
    ring_nf
  have hpair1 := besselJ_summand_pair (N := 5) (p := p) (q := 1) (q' := 4)
    (by decide) (by decide) x _ hsin1
  have hpair2 := besselJ_summand_pair (N := 5) (p := p) (q := 2) (q' := 3)
    (by decide) (by decide) x _ hsin2
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one] at hpair1 hpair2
  rw [show x * (Real.sin (2 * Real.pi / 5) : ℂ) - 2 * Real.pi * (p : ℂ) / 5 =
    x * (Real.sin (2 * Real.pi / 5) : ℂ) - 2 * Real.pi * p / 5 by ring] at hpair1
  rw [show x * (Real.sin (4 * Real.pi / 5) : ℂ) - 2 * Real.pi * (p : ℂ) * 2 / 5 =
    x * (Real.sin (4 * Real.pi / 5) : ℂ) - 4 * Real.pi * p / 5 by ring] at hpair2
  have hrhs :
      ((5 : ℂ)⁻¹ * ∑ q ∈ Finset.range 5,
        Complex.exp (-Complex.I * 2 * Real.pi * p * q / 5) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / 5))) =
      (1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 2 * Real.pi * p / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 4 * Real.pi * p / 5)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div,
      Complex.exp_zero, Complex.sin_zero, mul_one]
    linear_combination (5 : ℂ)⁻¹ * (hpair1 + hpair2)
  rwa [hrhs] at h

/-- General-offset complex `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + p}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 2πp/5) + 2 cos(x sin(4π/5) - 4πp/5))`.
-/
theorem tsum_besselJ_five_mul_add (p : ℕ) (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (5 * ν + p) x) =
      (1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 2 * Real.pi * p / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 4 * Real.pi * p / 5)) :=
  (hasSum_besselJ_five_mul_add p x).tsum_eq

/-- General-offset real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + p}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 2πp/5) + 2 cos(x sin(4π/5) - 4πp/5))`.
-/
theorem hasSum_real_besselJ_five_mul_add (p : ℕ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (5 * ν + p) x)
      ((1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 2 * Real.pi * p / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 4 * Real.pi * p / 5))) :=
  hasSum_real_of_complex_mul_add 5 p (hasSum_besselJ_five_mul_add p (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- General-offset real `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + p}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 2πp/5) + 2 cos(x sin(4π/5) - 4πp/5))`.
-/
theorem tsum_real_besselJ_five_mul_add (p : ℕ) (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (5 * ν + p) x) =
      (1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 2 * Real.pi * p / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 4 * Real.pi * p / 5)) :=
  (hasSum_real_besselJ_five_mul_add p x).tsum_eq

/-- Complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5)) + 2 cos(x sin(4π/5)))`. -/
theorem hasSum_besselJ_five_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (5 * ν) x)
      ((1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5)) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5)))) := by
  have h := hasSum_besselJ_five_mul_add 0 x
  simpa using h

/-- Complex `tsum` evaluation
`∑' ν : ℤ, J_{5 ν}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5)) + 2 cos(x sin(4π/5)))`. -/
theorem tsum_besselJ_five_zero (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (5 * ν) x) =
      (1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5)) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5))) :=
  (hasSum_besselJ_five_zero x).tsum_eq

/-- Real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5)) + 2 cos(x sin(4π/5)))`. -/
theorem hasSum_real_besselJ_five_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (5 * ν) x)
      ((1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5)) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5)))) :=
  hasSum_real_of_complex_mul 5 (hasSum_besselJ_five_zero (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation
`∑' ν : ℤ, J_{5 ν}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5)) + 2 cos(x sin(4π/5)))`. -/
theorem tsum_real_besselJ_five_zero (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (5 * ν) x) =
      (1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5)) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5))) :=
  (hasSum_real_besselJ_five_zero x).tsum_eq

/-- Complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + 1}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 2π/5) + 2 cos(x sin(4π/5) - 4π/5))`.
-/
theorem hasSum_besselJ_five_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (5 * ν + 1) x)
      ((1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 2 * Real.pi / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 4 * Real.pi / 5))) := by
  have h := hasSum_besselJ_five_mul_add 1 x
  simpa using h

/-- Complex `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + 1}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 2π/5) + 2 cos(x sin(4π/5) - 4π/5))`.
-/
theorem tsum_besselJ_five_one (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (5 * ν + 1) x) =
      (1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 2 * Real.pi / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 4 * Real.pi / 5)) :=
  (hasSum_besselJ_five_one x).tsum_eq

/-- Real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + 1}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 2π/5) + 2 cos(x sin(4π/5) - 4π/5))`.
-/
theorem hasSum_real_besselJ_five_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (5 * ν + 1) x)
      ((1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 2 * Real.pi / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 4 * Real.pi / 5))) :=
  hasSum_real_of_complex_mul_add 5 1 (hasSum_besselJ_five_one (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + 1}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 2π/5) + 2 cos(x sin(4π/5) - 4π/5))`.
-/
theorem tsum_real_besselJ_five_one (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (5 * ν + 1) x) =
      (1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 2 * Real.pi / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 4 * Real.pi / 5)) :=
  (hasSum_real_besselJ_five_one x).tsum_eq

/-- Complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + 2}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 4π/5) + 2 cos(x sin(4π/5) - 8π/5))`.
-/
theorem hasSum_besselJ_five_two (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (5 * ν + 2) x)
      ((1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 4 * Real.pi / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 8 * Real.pi / 5))) := by
  have h := hasSum_besselJ_five_mul_add 2 x
  rw [Nat.cast_ofNat,
    show 2 * (Real.pi : ℂ) * 2 / 5 = 4 * Real.pi / 5 by ring,
    show 4 * (Real.pi : ℂ) * 2 / 5 = 8 * Real.pi / 5 by ring] at h
  exact h

/-- Complex `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + 2}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 4π/5) + 2 cos(x sin(4π/5) - 8π/5))`.
-/
theorem tsum_besselJ_five_two (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (5 * ν + 2) x) =
      (1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 4 * Real.pi / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 8 * Real.pi / 5)) :=
  (hasSum_besselJ_five_two x).tsum_eq

/-- Real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + 2}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 4π/5) + 2 cos(x sin(4π/5) - 8π/5))`.
-/
theorem hasSum_real_besselJ_five_two (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (5 * ν + 2) x)
      ((1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 4 * Real.pi / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 8 * Real.pi / 5))) :=
  hasSum_real_of_complex_mul_add 5 2 (hasSum_besselJ_five_two (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + 2}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 4π/5) + 2 cos(x sin(4π/5) - 8π/5))`.
-/
theorem tsum_real_besselJ_five_two (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (5 * ν + 2) x) =
      (1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 4 * Real.pi / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 8 * Real.pi / 5)) :=
  (hasSum_real_besselJ_five_two x).tsum_eq

/-- Complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + 3}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 6π/5) + 2 cos(x sin(4π/5) - 12π/5))`.
-/
theorem hasSum_besselJ_five_three (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (5 * ν + 3) x)
      ((1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 6 * Real.pi / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 12 * Real.pi / 5))) := by
  have h := hasSum_besselJ_five_mul_add 3 x
  rw [Nat.cast_ofNat,
    show 2 * (Real.pi : ℂ) * 3 / 5 = 6 * Real.pi / 5 by ring,
    show 4 * (Real.pi : ℂ) * 3 / 5 = 12 * Real.pi / 5 by ring] at h
  exact h

/-- Complex `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + 3}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 6π/5) + 2 cos(x sin(4π/5) - 12π/5))`.
-/
theorem tsum_besselJ_five_three (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (5 * ν + 3) x) =
      (1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 6 * Real.pi / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 12 * Real.pi / 5)) :=
  (hasSum_besselJ_five_three x).tsum_eq

/-- Real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + 3}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 6π/5) + 2 cos(x sin(4π/5) - 12π/5))`.
-/
theorem hasSum_real_besselJ_five_three (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (5 * ν + 3) x)
      ((1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 6 * Real.pi / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 12 * Real.pi / 5))) :=
  hasSum_real_of_complex_mul_add 5 3 (hasSum_besselJ_five_three (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + 3}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 6π/5) + 2 cos(x sin(4π/5) - 12π/5))`.
-/
theorem tsum_real_besselJ_five_three (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (5 * ν + 3) x) =
      (1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 6 * Real.pi / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 12 * Real.pi / 5)) :=
  (hasSum_real_besselJ_five_three x).tsum_eq

/-- Complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + 4}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 8π/5) + 2 cos(x sin(4π/5) - 16π/5))`.
-/
theorem hasSum_besselJ_five_four (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (5 * ν + 4) x)
      ((1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 8 * Real.pi / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 16 * Real.pi / 5))) := by
  have h := hasSum_besselJ_five_mul_add 4 x
  rw [Nat.cast_ofNat,
    show 2 * (Real.pi : ℂ) * 4 / 5 = 8 * Real.pi / 5 by ring,
    show 4 * (Real.pi : ℂ) * 4 / 5 = 16 * Real.pi / 5 by ring] at h
  exact h

/-- Complex `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + 4}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 8π/5) + 2 cos(x sin(4π/5) - 16π/5))`.
-/
theorem tsum_besselJ_five_four (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (5 * ν + 4) x) =
      (1 / 5 : ℂ) *
        (1 + 2 * Complex.cos (x * Real.sin (2 * Real.pi / 5) - 8 * Real.pi / 5) +
          2 * Complex.cos (x * Real.sin (4 * Real.pi / 5) - 16 * Real.pi / 5)) :=
  (hasSum_besselJ_five_four x).tsum_eq

/-- Real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{5 ν + 4}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 8π/5) + 2 cos(x sin(4π/5) - 16π/5))`.
-/
theorem hasSum_real_besselJ_five_four (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (5 * ν + 4) x)
      ((1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 8 * Real.pi / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 16 * Real.pi / 5))) :=
  hasSum_real_of_complex_mul_add 5 4 (hasSum_besselJ_five_four (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation
`∑' ν : ℤ, J_{5 ν + 4}(x) = (1 / 5) (1 + 2 cos(x sin(2π/5) - 8π/5) + 2 cos(x sin(4π/5) - 16π/5))`.
-/
theorem tsum_real_besselJ_five_four (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (5 * ν + 4) x) =
      (1 / 5 : ℝ) *
        (1 + 2 * Real.cos (x * Real.sin (2 * Real.pi / 5) - 8 * Real.pi / 5) +
          2 * Real.cos (x * Real.sin (4 * Real.pi / 5) - 16 * Real.pi / 5)) :=
  (hasSum_real_besselJ_five_four x).tsum_eq

/-! ### Step `N = 6` -/

/-- General-offset complex `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{6 ν + p}(x) = (1 / 6) (1 + (-1)^p + 2 cos(x√3/2 - πp/3) + 2 cos(x√3/2 - 2πp/3))`.
-/
theorem hasSum_besselJ_six_mul_add (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (6 * ν + p) x)
      ((1 / 6 : ℂ) *
        (1 + (-1 : ℂ) ^ p + 2 * Complex.cos (x * Real.sqrt 3 / 2 - Real.pi * p / 3) +
          2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3))) := by
  have h := hasSum_besselJ_mul_add (by decide : 0 < 6) p x
  push_cast at h
  have hsin1 : Complex.sin (2 * Real.pi * ((1 : ℕ) : ℂ) / 6) = (Real.sqrt 3 / 2 : ℂ) := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℂ) / 6 = Real.pi / 3 by ring, complex_sin_pi_div_three]
  have hsin2 : Complex.sin (2 * Real.pi * ((2 : ℕ) : ℂ) / 6) = (Real.sqrt 3 / 2 : ℂ) := by
    rw [show 2 * Real.pi * ((2 : ℕ) : ℂ) / 6 = 2 * Real.pi / 3 by ring,
      complex_sin_two_pi_div_three]
  have hpair1 := besselJ_summand_pair (N := 6) (p := p) (q := 1) (q' := 5)
    (by decide) (by decide) x (Real.sqrt 3 / 2) hsin1
  have hpair2 := besselJ_summand_pair (N := 6) (p := p) (q := 2) (q' := 4)
    (by decide) (by decide) x (Real.sqrt 3 / 2) hsin2
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one] at hpair1 hpair2
  rw [show x * (Real.sqrt 3 / 2 : ℂ) - 2 * Real.pi * (p : ℂ) / 6 =
    x * Real.sqrt 3 / 2 - Real.pi * p / 3 by ring] at hpair1
  rw [show x * (Real.sqrt 3 / 2 : ℂ) - 2 * Real.pi * (p : ℂ) * 2 / 6 =
    x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3 by ring] at hpair2
  have hhalf := besselJ_summand_half 3 p (by decide) x
  simp only [Nat.cast_ofNat] at hhalf
  rw [show (2 : ℂ) * 3 = 6 by norm_num] at hhalf
  have hrhs :
      ((6 : ℂ)⁻¹ * ∑ q ∈ Finset.range 6,
        Complex.exp (-Complex.I * 2 * Real.pi * p * q / 6) *
          Complex.exp (Complex.I * x * Complex.sin (2 * Real.pi * q / 6))) =
      (1 / 6 : ℂ) *
        (1 + (-1 : ℂ) ^ p + 2 * Complex.cos (x * Real.sqrt 3 / 2 - Real.pi * p / 3) +
          2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div,
      Complex.exp_zero, Complex.sin_zero, mul_one]
    linear_combination (6 : ℂ)⁻¹ * (hhalf + hpair1 + hpair2)
  rwa [hrhs] at h

/-- General-offset complex `tsum` evaluation
`∑' ν : ℤ, J_{6 ν + p}(x) = (1 / 6) (1 + (-1)^p + 2 cos(x√3/2 - πp/3) + 2 cos(x√3/2 - 2πp/3))`.
-/
theorem tsum_besselJ_six_mul_add (p : ℕ) (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + p) x) =
      (1 / 6 : ℂ) *
        (1 + (-1 : ℂ) ^ p + 2 * Complex.cos (x * Real.sqrt 3 / 2 - Real.pi * p / 3) +
          2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3)) :=
  (hasSum_besselJ_six_mul_add p x).tsum_eq

/-- General-offset real `HasSum` evaluation
`∑_{ν ∈ ℤ} J_{6 ν + p}(x) = (1 / 6) (1 + (-1)^p + 2 cos(x√3/2 - πp/3) + 2 cos(x√3/2 - 2πp/3))`.
-/
theorem hasSum_real_besselJ_six_mul_add (p : ℕ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (6 * ν + p) x)
      ((1 / 6 : ℝ) *
        (1 + (-1 : ℝ) ^ p + 2 * Real.cos (x * Real.sqrt 3 / 2 - Real.pi * p / 3) +
          2 * Real.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3))) :=
  hasSum_real_of_complex_mul_add 6 p (hasSum_besselJ_six_mul_add p (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- General-offset real `tsum` evaluation
`∑' ν : ℤ, J_{6 ν + p}(x) = (1 / 6) (1 + (-1)^p + 2 cos(x√3/2 - πp/3) + 2 cos(x√3/2 - 2πp/3))`.
-/
theorem tsum_real_besselJ_six_mul_add (p : ℕ) (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (6 * ν + p) x) =
      (1 / 6 : ℝ) *
        (1 + (-1 : ℝ) ^ p + 2 * Real.cos (x * Real.sqrt 3 / 2 - Real.pi * p / 3) +
          2 * Real.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi * p / 3)) :=
  (hasSum_real_besselJ_six_mul_add p x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem hasSum_besselJ_six_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (6 * ν) x)
      ((1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2))) := by
  have h := hasSum_besselJ_six_mul_add 0 x
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_zero, zero_div, sub_zero] at h
  rwa [show (1 / 6 : ℂ) *
      (1 + 1 + 2 * Complex.cos (x * Real.sqrt 3 / 2) + 2 * Complex.cos (x * Real.sqrt 3 / 2)) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2)) by ring] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{6 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem tsum_besselJ_six_zero (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (6 * ν) x) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_besselJ_six_zero x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem hasSum_real_besselJ_six_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (6 * ν) x)
      ((1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2))) :=
  hasSum_real_of_complex_mul 6 (hasSum_besselJ_six_zero (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{6 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem tsum_real_besselJ_six_zero (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (6 * ν) x) =
      (1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_real_besselJ_six_zero x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 1}(x) = (√3)⁻¹ sin(x √3 / 2)`. -/
theorem hasSum_besselJ_six_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (6 * ν + 1) x)
      ((Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2)) := by
  have h := hasSum_besselJ_six_mul_add 1 x
  rw [Nat.cast_one, pow_one, mul_one, mul_one] at h
  have hrhs :
      (1 / 6 : ℂ) * (1 + -1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - Real.pi / 3) +
        2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3)) =
      (Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2) := by
    have hcos := complex_cos_sub_pi_div_three_add (x * Real.sqrt 3 / 2)
    have hinv := complex_inv_three_mul_sqrt_three
    linear_combination (1 / 3 : ℂ) * hcos + Complex.sin (x * Real.sqrt 3 / 2) * hinv
  rwa [hrhs] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 1}(x) = (√3)⁻¹ sin(x √3 / 2)`. -/
theorem tsum_besselJ_six_one (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + 1) x) =
      (Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2) :=
  (hasSum_besselJ_six_one x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 1}(x) = (√3)⁻¹ sin(x √3 / 2)`. -/
theorem hasSum_real_besselJ_six_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (6 * ν + 1) x)
      ((Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2)) :=
  hasSum_real_of_complex_mul_add 6 1 (hasSum_besselJ_six_one (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 1}(x) = (√3)⁻¹ sin(x √3 / 2)`. -/
theorem tsum_real_besselJ_six_one (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (6 * ν + 1) x) =
      (Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2) :=
  (hasSum_real_besselJ_six_one x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 2}(x) = (1 / 3) (1 - cos(x √3 / 2))`. -/
theorem hasSum_besselJ_six_two (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (6 * ν + 2) x)
      ((1 / 3 : ℂ) * (1 - Complex.cos (x * Real.sqrt 3 / 2))) := by
  have h := hasSum_besselJ_six_mul_add 2 x
  rw [Nat.cast_ofNat, show (-1 : ℂ) ^ 2 = 1 by norm_num,
    show (Real.pi : ℂ) * 2 / 3 = 2 * Real.pi / 3 by ring,
    show 2 * (Real.pi : ℂ) * 2 / 3 = 4 * Real.pi / 3 by ring] at h
  have hrhs :
      (1 / 6 : ℂ) * (1 + 1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3) +
        2 * Complex.cos (x * Real.sqrt 3 / 2 - 4 * Real.pi / 3)) =
      (1 / 3 : ℂ) * (1 - Complex.cos (x * Real.sqrt 3 / 2)) := by
    have hcos := complex_cos_sub_two_pi_div_three_add (x * Real.sqrt 3 / 2)
    linear_combination (1 / 3 : ℂ) * hcos
  rwa [hrhs] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 2}(x) = (1 / 3) (1 - cos(x √3 / 2))`. -/
theorem tsum_besselJ_six_two (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + 2) x) =
      (1 / 3 : ℂ) * (1 - Complex.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_besselJ_six_two x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 2}(x) = (1 / 3) (1 - cos(x √3 / 2))`. -/
theorem hasSum_real_besselJ_six_two (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (6 * ν + 2) x)
      ((1 / 3 : ℝ) * (1 - Real.cos (x * Real.sqrt 3 / 2))) :=
  hasSum_real_of_complex_mul_add 6 2 (hasSum_besselJ_six_two (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 2}(x) = (1 / 3) (1 - cos(x √3 / 2))`. -/
theorem tsum_real_besselJ_six_two (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (6 * ν + 2) x) =
      (1 / 3 : ℝ) * (1 - Real.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_real_besselJ_six_two x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 3}(x) = 0`. -/
theorem hasSum_besselJ_six_three (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (6 * ν + 3) x) 0 := by
  have h := hasSum_besselJ_six_mul_add 3 x
  rw [Nat.cast_ofNat, show (-1 : ℂ) ^ 3 = -1 by norm_num,
    show (Real.pi : ℂ) * 3 / 3 = Real.pi by ring,
    show 2 * (Real.pi : ℂ) * 3 / 3 = 2 * Real.pi by ring,
    Complex.cos_sub_pi, Complex.cos_sub_two_pi] at h
  rwa [show (1 / 6 : ℂ) *
      (1 + -1 + 2 * -Complex.cos (x * Real.sqrt 3 / 2) + 2 * Complex.cos (x * Real.sqrt 3 / 2)) =
      0 by ring] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 3}(x) = 0`. -/
theorem tsum_besselJ_six_three (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + 3) x) = 0 :=
  (hasSum_besselJ_six_three x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 3}(x) = 0`. -/
theorem hasSum_real_besselJ_six_three (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (6 * ν + 3) x) 0 :=
  hasSum_real_of_complex_mul_add 6 3 (hasSum_besselJ_six_three (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 3}(x) = 0`. -/
theorem tsum_real_besselJ_six_three (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (6 * ν + 3) x) = 0 :=
  (hasSum_real_besselJ_six_three x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 4}(x) = (1 / 3) (1 - cos(x √3 / 2))`. -/
theorem hasSum_besselJ_six_four (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (6 * ν + 4) x)
      ((1 / 3 : ℂ) * (1 - Complex.cos (x * Real.sqrt 3 / 2))) := by
  have h := hasSum_besselJ_six_mul_add 4 x
  rw [Nat.cast_ofNat, show (-1 : ℂ) ^ 4 = 1 by norm_num,
    show (Real.pi : ℂ) * 4 / 3 = 4 * Real.pi / 3 by ring,
    show x * Real.sqrt 3 / 2 - 2 * (Real.pi : ℂ) * 4 / 3 =
      (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3) - 2 * Real.pi by ring,
    Complex.cos_sub_two_pi] at h
  have hrhs :
      (1 / 6 : ℂ) * (1 + 1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 4 * Real.pi / 3) +
        2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3)) =
      (1 / 3 : ℂ) * (1 - Complex.cos (x * Real.sqrt 3 / 2)) := by
    have hcos := complex_cos_sub_two_pi_div_three_add (x * Real.sqrt 3 / 2)
    linear_combination (1 / 3 : ℂ) * hcos
  rwa [hrhs] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 4}(x) = (1 / 3) (1 - cos(x √3 / 2))`. -/
theorem tsum_besselJ_six_four (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + 4) x) =
      (1 / 3 : ℂ) * (1 - Complex.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_besselJ_six_four x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 4}(x) = (1 / 3) (1 - cos(x √3 / 2))`. -/
theorem hasSum_real_besselJ_six_four (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (6 * ν + 4) x)
      ((1 / 3 : ℝ) * (1 - Real.cos (x * Real.sqrt 3 / 2))) :=
  hasSum_real_of_complex_mul_add 6 4 (hasSum_besselJ_six_four (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 4}(x) = (1 / 3) (1 - cos(x √3 / 2))`. -/
theorem tsum_real_besselJ_six_four (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (6 * ν + 4) x) =
      (1 / 3 : ℝ) * (1 - Real.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_real_besselJ_six_four x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 5}(x) = -(√3)⁻¹ sin(x √3 / 2)`. -/
theorem hasSum_besselJ_six_five (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ (6 * ν + 5) x)
      (-(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2)) := by
  have h := hasSum_besselJ_six_mul_add 5 x
  rw [Nat.cast_ofNat, show (-1 : ℂ) ^ 5 = -1 by norm_num,
    show x * Real.sqrt 3 / 2 - (Real.pi : ℂ) * 5 / 3 =
      (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3) - Real.pi by ring,
    show x * Real.sqrt 3 / 2 - 2 * (Real.pi : ℂ) * 5 / 3 =
      ((x * Real.sqrt 3 / 2 - Real.pi / 3) - Real.pi) - 2 * Real.pi by ring,
    Complex.cos_sub_two_pi, Complex.cos_sub_pi, Complex.cos_sub_pi] at h
  have hrhs :
      (1 / 6 : ℂ) * (1 + -1 + 2 * -Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3) +
        2 * -Complex.cos (x * Real.sqrt 3 / 2 - Real.pi / 3)) =
      -(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2) := by
    have hcos := complex_cos_sub_pi_div_three_add (x * Real.sqrt 3 / 2)
    have hinv := complex_inv_three_mul_sqrt_three
    linear_combination -(1 / 3 : ℂ) * hcos - Complex.sin (x * Real.sqrt 3 / 2) * hinv
  rwa [hrhs] at h

/-- Complex `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 5}(x) = -(√3)⁻¹ sin(x √3 / 2)`. -/
theorem tsum_besselJ_six_five (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ (6 * ν + 5) x) =
      -(Real.sqrt 3 : ℂ)⁻¹ * Complex.sin (x * Real.sqrt 3 / 2) :=
  (hasSum_besselJ_six_five x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} J_{6 ν + 5}(x) = -(√3)⁻¹ sin(x √3 / 2)`. -/
theorem hasSum_real_besselJ_six_five (x : ℝ) :
    HasSum (fun ν : ℤ ↦ Real.besselJ (6 * ν + 5) x)
      (-(Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2)) :=
  hasSum_real_of_complex_mul_add 6 5 (hasSum_besselJ_six_five (x : ℂ))
    (fun _ ↦ by push_cast; rfl) (fun _ ↦ by push_cast; rfl) (by push_cast; rfl)

/-- Real `tsum` evaluation `∑' ν : ℤ, J_{6 ν + 5}(x) = -(√3)⁻¹ sin(x √3 / 2)`. -/
theorem tsum_real_besselJ_six_five (x : ℝ) :
    (∑' ν : ℤ, Real.besselJ (6 * ν + 5) x) =
      -(Real.sqrt 3)⁻¹ * Real.sin (x * Real.sqrt 3 / 2) :=
  (hasSum_real_besselJ_six_five x).tsum_eq

end Papers.arxiv_2211_01148

end
