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

public import Papers.arxiv_2211_01148.GeneralSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Closed-Form Table for Alternating Arithmetic-Progression Bessel Series

Closed-form evaluations (`HasSum` and `tsum`, over both `ℂ` and `ℝ`) of the alternating infinite
series `∑_{ν ∈ ℤ} (-1)^ν J_{N ν + p}(x)` for step sizes `1 ≤ N ≤ 6` and residue offsets
`0 ≤ p < N`, general-offset formulas for `N = 2, 3, 4, 5, 6`, the Laurent generating specialization
at `t = 1`, and the folded half-infinite alternating series for even and odd orders.

## Main declarations

* Step `N = 1`: `hasSum_neg_one_pow_mul_besselJ_one_zero`,
  `tsum_neg_one_pow_mul_besselJ_one_zero`, `hasSum_neg_one_pow_mul_real_besselJ_one_zero`,
  `tsum_neg_one_pow_mul_real_besselJ_one_zero`.
* Step `N = 2`: general-offset `hasSum_neg_one_pow_mul_besselJ_two_mul_add` through
  `tsum_neg_one_pow_mul_real_besselJ_two_mul_add`, and table rows
  `hasSum_neg_one_pow_mul_besselJ_two_zero` through `tsum_neg_one_pow_mul_real_besselJ_two_one`.
* Step `N = 3`: general-offset `hasSum_neg_one_pow_mul_besselJ_three_mul_add` through
  `tsum_neg_one_pow_mul_real_besselJ_three_mul_add`, and table rows
  `hasSum_neg_one_pow_mul_besselJ_three_zero` through
  `tsum_neg_one_pow_mul_real_besselJ_three_two`.
* Step `N = 4`: general-offset `hasSum_neg_one_pow_mul_besselJ_four_mul_add` through
  `tsum_neg_one_pow_mul_real_besselJ_four_mul_add`, and table rows
  `hasSum_neg_one_pow_mul_besselJ_four_zero` through
  `tsum_neg_one_pow_mul_real_besselJ_four_three`.
* Step `N = 5`: general-offset `hasSum_neg_one_pow_mul_besselJ_five_mul_add` through
  `tsum_neg_one_pow_mul_real_besselJ_five_mul_add`, and table rows
  `hasSum_neg_one_pow_mul_besselJ_five_zero` through
  `tsum_neg_one_pow_mul_real_besselJ_five_four`.
* Step `N = 6`: general-offset `hasSum_neg_one_pow_mul_besselJ_six_mul_add` through
  `tsum_neg_one_pow_mul_real_besselJ_six_mul_add`, and table rows
  `hasSum_neg_one_pow_mul_besselJ_six_zero` through `tsum_neg_one_pow_mul_real_besselJ_six_five`.
* Generating and folded half-infinite series: `hasSum_besselJ_mul_one_pow`,
  `tsum_besselJ_mul_one_pow`, `hasSum_neg_one_pow_mul_besselJ_two_mul_succ`,
  `besselJ_zero_add_two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_succ`,
  `hasSum_neg_one_pow_mul_real_besselJ_two_mul_succ`,
  `real_besselJ_zero_add_two_mul_tsum_neg_one_pow_mul_real_besselJ_two_mul_succ`,
  `hasSum_neg_one_pow_mul_besselJ_two_mul_add_one_nat`,
  `tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat`,
  `two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_eq_sin`,
  `hasSum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat`,
  `tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat`,
  `two_mul_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_eq_sin`.

## Source correspondence

* `main.tex` (`arXiv:2211.01148v1`):
  - Section 2, Corollary 2 table (`1 ≤ N ≤ 6`, `0 ≤ p < N`): all 21 alternating rows in complex
    and real `HasSum` and `tsum` forms.
  - Section 2, post-Corollary 2 identities (lines 280–281): `t = 1` generating specialization,
    even half-infinite series `J_0(x) + 2 ∑_{ν=1}^∞ (-1)^ν J_{2ν}(x) = cos x`, and the
    factor-of-`2` repaired odd half-infinite series
    `2 ∑_{ν=0}^∞ (-1)^ν J_{2ν+1}(x) = sin x`.

## Formalization Notes

In `main.tex` (`arXiv:2211.01148v1`), Section 2 (line 281), the
folded odd-order alternating identity omits a factor of `2`, writing
`∑_{ν=-∞}^∞ (-1)^ν J_{2ν+1}(x) = ∑_{ν=0}^∞ (-1)^ν J_{2ν+1}(x) = sin x`. Because
`(-1)^{-(ν+1)} J_{-(2ν+1)}(x) = (-1)^ν J_{2ν+1}(x)`, pairing positive and negative indices
gives `2 ∑_{ν=0}^∞ (-1)^ν J_{2ν+1}(x) = sin x`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_01148

/-! ### Private real-transfer and odd-root pairing helpers -/

private def altTerm (N p q : ℕ) (x : ℂ) : ℂ :=
  Complex.exp (Complex.I * x * Complex.sin ((2 * (q : ℂ) + 1) * Real.pi / N)) *
    Complex.exp (-Complex.I * ((2 * (q : ℂ) + 1) * Real.pi * p / N))

private lemma hasSum_altTerm (N : ℕ) (hN : 0 < N) (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (N * ν + p) x)
      ((N : ℂ)⁻¹ * ∑ q ∈ Finset.range N, altTerm N p q x) := by
  simpa [altTerm] using hasSum_neg_one_pow_mul_besselJ_mul_add hN p x

private lemma hasSum_congr_eq {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f g : ι → α} {a b : α} (h : HasSum f a) (hfg : ∀ i, f i = g i) (hab : a = b) :
    HasSum g b :=
  hab ▸ h.congr_fun fun i ↦ (hfg i).symm

private lemma hasSum_real_alt_mul_add_of_complex (N p : ℕ) {x r : ℝ} {c : ℂ}
    (h : HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (N * ν + p) (x : ℂ)) c)
    (hcr : (r : ℂ) = c) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (N * ν + p) x) r := by
  have h' : HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν *
      Complex.besselJ (((N : ℤ) * ν + p : ℤ) : ℂ) (x : ℂ)) (r : ℂ) :=
    (hcr ▸ h).congr_fun fun ν ↦ by push_cast; rfl
  exact (hasSum_real_of_complex_alt_besselJ h').congr_fun fun ν ↦ by push_cast; rfl

private lemma altTerm_mid (k p : ℕ) (x : ℂ) :
    altTerm (2 * k + 1) p k x = (-1 : ℂ) ^ p := by
  dsimp [altTerm]
  have hne : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
  have harg1 : (2 * (k : ℂ) + 1) * Real.pi / ((2 * k + 1 : ℕ) : ℂ) = Real.pi := by
    push_cast; field_simp [hne]
  have harg2 : -Complex.I * ((2 * (k : ℂ) + 1) * Real.pi * p / ((2 * k + 1 : ℕ) : ℂ)) =
      (p : ℂ) * -(Real.pi * Complex.I) := by
    push_cast; field_simp [hne]
  rw [harg1, Complex.sin_pi, mul_zero, Complex.exp_zero, one_mul, harg2, Complex.exp_nat_mul,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma altTerm_pair (N p q q' : ℕ) (hN : N ≠ 0) (hqq' : q + q' + 1 = N) (x : ℂ) :
    altTerm N p q x + altTerm N p q' x =
      2 * Complex.cos (x * Complex.sin ((2 * (q : ℂ) + 1) * Real.pi / (N : ℂ)) -
        (2 * (q : ℂ) + 1) * Real.pi * (p : ℂ) / (N : ℂ)) := by
  dsimp [altTerm]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNq' : (q' : ℂ) = (N : ℂ) - q - 1 := by
    have h : (q : ℂ) + q' + 1 = N := by exact_mod_cast hqq'
    linear_combination h
  have hsin : Complex.sin ((2 * (q' : ℂ) + 1) * Real.pi / N) =
      -Complex.sin ((2 * (q : ℂ) + 1) * Real.pi / N) := by
    have harg : (2 * (q' : ℂ) + 1) * Real.pi / N =
        2 * Real.pi - (2 * (q : ℂ) + 1) * Real.pi / N := by
      rw [hNq']; field_simp [hN0]; ring
    rw [harg, Complex.sin_two_pi_sub]
  set z : ℂ := x * Complex.sin ((2 * (q : ℂ) + 1) * Real.pi / N) -
    (2 * (q : ℂ) + 1) * Real.pi * p / N
  have ht1 :
      Complex.exp (Complex.I * x * Complex.sin ((2 * (q : ℂ) + 1) * Real.pi / N)) *
        Complex.exp (-Complex.I * ((2 * (q : ℂ) + 1) * Real.pi * p / N)) =
      Complex.exp (Complex.I * z) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [z]
    ring
  have ht2 :
      Complex.exp (Complex.I * x * Complex.sin ((2 * (q' : ℂ) + 1) * Real.pi / N)) *
        Complex.exp (-Complex.I * ((2 * (q' : ℂ) + 1) * Real.pi * p / N)) =
      Complex.exp (-Complex.I * z) := by
    rw [hsin, ← Complex.exp_add]
    have harg : Complex.I * x * -Complex.sin ((2 * (q : ℂ) + 1) * Real.pi / N) +
        -Complex.I * ((2 * (q' : ℂ) + 1) * Real.pi * p / N) =
        -Complex.I * z + ((-p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hNq']; dsimp [z]; push_cast; field_simp [hN0]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  rw [ht1, ht2, exp_mul_I_add_exp_neg_mul_I z]

private lemma complex_cos_add_nat_mul_pi (z : ℂ) (p : ℕ) :
    Complex.cos (z + p * Real.pi) = (-1 : ℂ) ^ p * Complex.cos z := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.cos_add_pi, ih,
      pow_succ]
    ring

private lemma complex_cos_add_cos_sub (a b : ℂ) :
    Complex.cos (a + b) + Complex.cos (a - b) = 2 * Complex.cos a * Complex.cos b := by
  rw [Complex.cos_add, Complex.cos_sub]
  ring

/-! ### Step `N = 1` -/

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_ν(x) = 1`. -/
theorem hasSum_neg_one_pow_mul_besselJ_one_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ ν x) 1 := by
  have h := hasSum_neg_one_pow_mul_besselJ_mul_add (by decide : 0 < 1) 0 x
  simp only [Nat.cast_one, one_mul, Int.cast_zero, add_zero, Finset.range_one,
    Finset.sum_singleton, CharP.cast_eq_zero, mul_zero, zero_add, div_one,
    ← Complex.ofReal_sin, Real.sin_pi, Complex.ofReal_zero, Complex.exp_zero, inv_one,
    mul_one] at h
  exact h

/-- Complex `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_ν(x) = 1`. -/
theorem tsum_neg_one_pow_mul_besselJ_one_zero (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ ν x) = 1 :=
  (hasSum_neg_one_pow_mul_besselJ_one_zero x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_ν(x) = 1`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_one_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ ν x) 1 :=
  hasSum_real_of_complex_alt_besselJ (a := fun ν : ℤ ↦ ν)
    (hasSum_neg_one_pow_mul_besselJ_one_zero (x : ℂ))

/-- Real `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_ν(x) = 1`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_one_zero (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ ν x) = 1 :=
  (hasSum_neg_one_pow_mul_real_besselJ_one_zero x).tsum_eq

/-! ### Step `N = 2` -/

/-- General-offset complex `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{2 ν + p}(x) = cos(x - π p / 2)` for `p : ℕ`. -/
theorem hasSum_neg_one_pow_mul_besselJ_two_mul_add (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + p) x)
      (Complex.cos (x - Real.pi * p / 2)) := by
  have h := hasSum_altTerm 2 (by decide) p x
  have hsin : Complex.sin ((2 * ((0 : ℕ) : ℂ) + 1) * Real.pi / ((2 : ℕ) : ℂ)) = 1 := by
    rw [show (2 * ((0 : ℕ) : ℂ) + 1) * Real.pi / ((2 : ℕ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [Finset.sum_range_succ, Finset.sum_range_one, altTerm_pair 2 p 0 1 (by decide) rfl x,
    hsin] at h
  refine hasSum_congr_eq h (fun _ ↦ by push_cast; rfl) ?_
  rw [show x * 1 - (2 * ((0 : ℕ) : ℂ) + 1) * Real.pi * p / ((2 : ℕ) : ℂ) =
    x - Real.pi * p / 2 by push_cast; ring]
  push_cast
  ring

/-- General-offset complex `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{2 ν + p}(x) = cos(x - π p / 2)` for `p : ℕ`. -/
theorem tsum_neg_one_pow_mul_besselJ_two_mul_add (p : ℕ) (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + p) x) =
      Complex.cos (x - Real.pi * p / 2) :=
  (hasSum_neg_one_pow_mul_besselJ_two_mul_add p x).tsum_eq

/-- General-offset real `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{2 ν + p}(x) = cos(x - π p / 2)` for `p : ℕ`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_two_mul_add (p : ℕ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + p) x)
      (Real.cos (x - Real.pi * p / 2)) := by
  refine hasSum_real_alt_mul_add_of_complex 2 p
    (hasSum_neg_one_pow_mul_besselJ_two_mul_add p (x : ℂ)) ?_
  push_cast
  rfl

/-- General-offset real `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{2 ν + p}(x) = cos(x - π p / 2)` for `p : ℕ`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_two_mul_add (p : ℕ) (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + p) x) =
      Real.cos (x - Real.pi * p / 2) :=
  (hasSum_neg_one_pow_mul_real_besselJ_two_mul_add p x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{2 ν}(x) = cos x`. -/
theorem hasSum_neg_one_pow_mul_besselJ_two_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν) x) (Complex.cos x) := by
  simpa using hasSum_neg_one_pow_mul_besselJ_two_mul_add 0 x

/-- Complex `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{2 ν}(x) = cos x`. -/
theorem tsum_neg_one_pow_mul_besselJ_two_zero (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν) x) = Complex.cos x :=
  (hasSum_neg_one_pow_mul_besselJ_two_zero x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{2 ν}(x) = cos x`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_two_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (2 * ν) x) (Real.cos x) := by
  simpa using hasSum_neg_one_pow_mul_real_besselJ_two_mul_add 0 x

/-- Real `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{2 ν}(x) = cos x`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_two_zero (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν) x) = Real.cos x :=
  (hasSum_neg_one_pow_mul_real_besselJ_two_zero x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{2 ν + 1}(x) = sin x`. -/
theorem hasSum_neg_one_pow_mul_besselJ_two_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x) (Complex.sin x) := by
  simpa [Complex.cos_sub_pi_div_two] using hasSum_neg_one_pow_mul_besselJ_two_mul_add 1 x

/-- Complex `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{2 ν + 1}(x) = sin x`. -/
theorem tsum_neg_one_pow_mul_besselJ_two_one (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x) = Complex.sin x :=
  (hasSum_neg_one_pow_mul_besselJ_two_one x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{2 ν + 1}(x) = sin x`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_two_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) x) (Real.sin x) := by
  simpa [Real.cos_sub_pi_div_two] using hasSum_neg_one_pow_mul_real_besselJ_two_mul_add 1 x

/-- Real `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{2 ν + 1}(x) = sin x`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_two_one (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) x) = Real.sin x :=
  (hasSum_neg_one_pow_mul_real_besselJ_two_one x).tsum_eq

/-! ### Step `N = 3` -/

/-- General-offset complex `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{3 ν + p}(x) = (1 / 3) ((-1)^p + 2 cos(x √3 / 2 - π p / 3))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_three_mul_add (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (3 * ν + p) x)
      ((1 / 3 : ℂ) * ((-1 : ℂ) ^ p + 2 * Complex.cos (x * Real.sqrt 3 / 2 - Real.pi * p / 3))) := by
  have h := hasSum_altTerm 3 (by decide) p x
  have hsin : Complex.sin ((2 * 0 + 1) * Real.pi / 3) = (Real.sqrt 3 / 2 : ℂ) := by
    rw [show (2 * 0 + 1) * Real.pi / 3 = ((Real.pi / 3 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_three]
    push_cast
    rfl
  have hp0 := altTerm_pair 3 p 0 2 (by decide) rfl x
  have hmid := altTerm_mid 1 p x
  push_cast at hp0 hmid
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, add_right_comm,
    hp0, hmid, hsin] at h
  refine hasSum_congr_eq h (fun _ ↦ by push_cast; rfl) ?_
  rw [show x * (Real.sqrt 3 / 2 : ℂ) - (2 * 0 + 1) * Real.pi * p / 3 =
    x * Real.sqrt 3 / 2 - Real.pi * p / 3 by ring]
  push_cast
  ring

/-- General-offset complex `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{3 ν + p}(x) = (1 / 3) ((-1)^p + 2 cos(x √3 / 2 - π p / 3))`. -/
theorem tsum_neg_one_pow_mul_besselJ_three_mul_add (p : ℕ) (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (3 * ν + p) x) =
      (1 / 3 : ℂ) * ((-1 : ℂ) ^ p + 2 * Complex.cos (x * Real.sqrt 3 / 2 - Real.pi * p / 3)) :=
  (hasSum_neg_one_pow_mul_besselJ_three_mul_add p x).tsum_eq

/-- General-offset real `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{3 ν + p}(x) = (1 / 3) ((-1)^p + 2 cos(x √3 / 2 - π p / 3))`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_three_mul_add (p : ℕ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (3 * ν + p) x)
      ((1 / 3 : ℝ) * ((-1 : ℝ) ^ p + 2 * Real.cos (x * Real.sqrt 3 / 2 - Real.pi * p / 3))) := by
  refine hasSum_real_alt_mul_add_of_complex 3 p
    (hasSum_neg_one_pow_mul_besselJ_three_mul_add p (x : ℂ)) ?_
  push_cast
  rfl

/-- General-offset real `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{3 ν + p}(x) = (1 / 3) ((-1)^p + 2 cos(x √3 / 2 - π p / 3))`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_three_mul_add (p : ℕ) (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (3 * ν + p) x) =
      (1 / 3 : ℝ) * ((-1 : ℝ) ^ p + 2 * Real.cos (x * Real.sqrt 3 / 2 - Real.pi * p / 3)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_three_mul_add p x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{3 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_three_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (3 * ν) x)
      ((1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2))) := by
  simpa using hasSum_neg_one_pow_mul_besselJ_three_mul_add 0 x

/-- Complex `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{3 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem tsum_neg_one_pow_mul_besselJ_three_zero (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (3 * ν) x) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_neg_one_pow_mul_besselJ_three_zero x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{3 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_three_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (3 * ν) x)
      ((1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2))) := by
  simpa using hasSum_neg_one_pow_mul_real_besselJ_three_mul_add 0 x

/-- Real `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{3 ν}(x) = (1 / 3) (1 + 2 cos(x √3 / 2))`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_three_zero (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (3 * ν) x) =
      (1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_three_zero x).tsum_eq

/-- Complex `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{3 ν + 1}(x) = -(1 / 3) (1 - 2 cos(x √3 / 2 - π / 3))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_three_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (3 * ν + 1) x)
      (-(1 / 3 : ℂ) * (1 - 2 * Complex.cos (x * Real.sqrt 3 / 2 - Real.pi / 3))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_three_mul_add 1 x)
    (fun _ ↦ by push_cast; rfl) ?_
  simp only [Nat.cast_one, mul_one, pow_one]
  ring

/-- Complex `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{3 ν + 1}(x) = -(1 / 3) (1 - 2 cos(x √3 / 2 - π / 3))`. -/
theorem tsum_neg_one_pow_mul_besselJ_three_one (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (3 * ν + 1) x) =
      -(1 / 3 : ℂ) * (1 - 2 * Complex.cos (x * Real.sqrt 3 / 2 - Real.pi / 3)) :=
  (hasSum_neg_one_pow_mul_besselJ_three_one x).tsum_eq

/-- Real `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{3 ν + 1}(x) = -(1 / 3) (1 - 2 cos(x √3 / 2 - π / 3))`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_three_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (3 * ν + 1) x)
      (-(1 / 3 : ℝ) * (1 - 2 * Real.cos (x * Real.sqrt 3 / 2 - Real.pi / 3))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_three_mul_add 1 x)
    (fun _ ↦ by push_cast; rfl) ?_
  simp only [Nat.cast_one, mul_one, pow_one]
  ring

/-- Real `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{3 ν + 1}(x) = -(1 / 3) (1 - 2 cos(x √3 / 2 - π / 3))`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_three_one (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (3 * ν + 1) x) =
      -(1 / 3 : ℝ) * (1 - 2 * Real.cos (x * Real.sqrt 3 / 2 - Real.pi / 3)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_three_one x).tsum_eq

/-- Complex `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{3 ν + 2}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 2 π / 3))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_three_two (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (3 * ν + 2) x)
      ((1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_three_mul_add 2 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show Real.pi * ((2 : ℕ) : ℂ) / 3 = 2 * Real.pi / 3 by push_cast; ring]
  norm_num

/-- Complex `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{3 ν + 2}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 2 π / 3))`. -/
theorem tsum_neg_one_pow_mul_besselJ_three_two (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (3 * ν + 2) x) =
      (1 / 3 : ℂ) * (1 + 2 * Complex.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3)) :=
  (hasSum_neg_one_pow_mul_besselJ_three_two x).tsum_eq

/-- Real `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{3 ν + 2}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 2 π / 3))`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_three_two (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (3 * ν + 2) x)
      ((1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_three_mul_add 2 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show Real.pi * ((2 : ℕ) : ℝ) / 3 = 2 * Real.pi / 3 by push_cast; ring]
  norm_num

/-- Real `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{3 ν + 2}(x) = (1 / 3) (1 + 2 cos(x √3 / 2 - 2 π / 3))`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_three_two (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (3 * ν + 2) x) =
      (1 / 3 : ℝ) * (1 + 2 * Real.cos (x * Real.sqrt 3 / 2 - 2 * Real.pi / 3)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_three_two x).tsum_eq

/-! ### Step `N = 4` -/

/-- General-offset complex `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{4 ν + p}(x) = (1 / 2) (cos(x / √2 - π p / 4) + cos(x / √2 - 3 π p / 4))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_four_mul_add (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν + p) x)
      ((1 / 2 : ℂ) * (Complex.cos (x / Real.sqrt 2 - Real.pi * p / 4) +
        Complex.cos (x / Real.sqrt 2 - 3 * Real.pi * p / 4))) := by
  have h := hasSum_altTerm 4 (by decide) p x
  have hsin0 : Complex.sin ((2 * 0 + 1) * Real.pi / 4) = (Real.sqrt 2 / 2 : ℂ) := by
    rw [show (2 * 0 + 1) * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_four]
    push_cast
    rfl
  have hsin1 : Complex.sin ((2 * 1 + 1) * Real.pi / 4) = (Real.sqrt 2 / 2 : ℂ) := by
    rw [show (2 * 1 + 1) * Real.pi / 4 = ((Real.pi - Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_sub, Real.sin_pi_div_four]
    push_cast
    rfl
  have hp0 := altTerm_pair 4 p 0 3 (by decide) rfl x
  have hp1 := altTerm_pair 4 p 1 2 (by decide) rfl x
  push_cast at hp0 hp1
  rw [hsin0] at hp0
  rw [hsin1] at hp1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at h
  have hsum :
      (((altTerm 4 p 0 x + altTerm 4 p 1 x) + altTerm 4 p 2 x) + altTerm 4 p 3 x) =
      2 * Complex.cos (x * (Real.sqrt 2 / 2 : ℂ) - (2 * 0 + 1) * Real.pi * p / 4) +
      2 * Complex.cos (x * (Real.sqrt 2 / 2 : ℂ) - (2 * 1 + 1) * Real.pi * p / 4) := by
    rw [← hp0, ← hp1]
    ring
  rw [hsum] at h
  have hsqrt : x * (Real.sqrt 2 / 2 : ℂ) = x / Real.sqrt 2 := by
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    rw [hsq]
  rw [hsqrt] at h
  refine hasSum_congr_eq h (fun _ ↦ by push_cast; rfl) ?_
  rw [show ((2 * 0 + 1) * Real.pi * (p : ℂ) / 4 : ℂ) = Real.pi * p / 4 by ring,
    show ((2 * 1 + 1) * Real.pi * (p : ℂ) / 4 : ℂ) = 3 * Real.pi * p / 4 by ring]
  push_cast
  ring

/-- General-offset complex `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{4 ν + p}(x) = (1 / 2) (cos(x / √2 - π p / 4) + cos(x / √2 - 3 π p / 4))`. -/
theorem tsum_neg_one_pow_mul_besselJ_four_mul_add (p : ℕ) (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν + p) x) =
      (1 / 2 : ℂ) * (Complex.cos (x / Real.sqrt 2 - Real.pi * p / 4) +
        Complex.cos (x / Real.sqrt 2 - 3 * Real.pi * p / 4)) :=
  (hasSum_neg_one_pow_mul_besselJ_four_mul_add p x).tsum_eq

/-- General-offset real `HasSum` evaluation
`∑_{ν ∈ ℤ} (-1)^ν J_{4 ν + p}(x) = (1 / 2) (cos(x / √2 - π p / 4) + cos(x / √2 - 3 π p / 4))`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_four_mul_add (p : ℕ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (4 * ν + p) x)
      ((1 / 2 : ℝ) * (Real.cos (x / Real.sqrt 2 - Real.pi * p / 4) +
        Real.cos (x / Real.sqrt 2 - 3 * Real.pi * p / 4))) := by
  refine hasSum_real_alt_mul_add_of_complex 4 p
    (hasSum_neg_one_pow_mul_besselJ_four_mul_add p (x : ℂ)) ?_
  push_cast
  rfl

/-- General-offset real `tsum` evaluation
`∑' ν : ℤ, (-1)^ν J_{4 ν + p}(x) = (1 / 2) (cos(x / √2 - π p / 4) + cos(x / √2 - 3 π p / 4))`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_four_mul_add (p : ℕ) (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (4 * ν + p) x) =
      (1 / 2 : ℝ) * (Real.cos (x / Real.sqrt 2 - Real.pi * p / 4) +
        Real.cos (x / Real.sqrt 2 - 3 * Real.pi * p / 4)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_four_mul_add p x).tsum_eq

private lemma complex_cos_sub_pi_div_four_add (u : ℂ) :
    (1 / 2 : ℂ) * (Complex.cos (u - Real.pi / 4) + Complex.cos (u - 3 * Real.pi / 4)) =
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.sin u := by
  have h1 : Complex.cos (u - Real.pi / 4) =
      Complex.cos u * (Real.sqrt 2 / 2 : ℂ) + Complex.sin u * (Real.sqrt 2 / 2 : ℂ) := by
    rw [Complex.cos_sub, show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rfl
  have h2 : Complex.cos (u - 3 * Real.pi / 4) =
      Complex.cos u * -(Real.sqrt 2 / 2 : ℂ) + Complex.sin u * (Real.sqrt 2 / 2 : ℂ) := by
    rw [Complex.cos_sub,
      show (3 * Real.pi / 4 : ℂ) = ((Real.pi - Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  rw [h1, h2]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  rw [hsq]
  ring

private lemma real_cos_sub_pi_div_four_add (u : ℝ) :
    (1 / 2 : ℝ) * (Real.cos (u - Real.pi / 4) + Real.cos (u - 3 * Real.pi / 4)) =
      (Real.sqrt 2)⁻¹ * Real.sin u := by
  have hc := congrArg Complex.re (complex_cos_sub_pi_div_four_add (u : ℂ))
  have h1 : Complex.cos ((u : ℂ) - Real.pi / 4) = (Real.cos (u - Real.pi / 4) : ℂ) := by
    rw [show ((u : ℂ) - Real.pi / 4 : ℂ) = ((u - Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos]
  have h2 : Complex.cos ((u : ℂ) - 3 * Real.pi / 4) =
      (Real.cos (u - 3 * Real.pi / 4) : ℂ) := by
    rw [show ((u : ℂ) - 3 * Real.pi / 4 : ℂ) = ((u - 3 * Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos]
  rw [h1, h2, ← Complex.ofReal_sin] at hc
  have hlhs : ((1 / 2 : ℂ) * ((Real.cos (u - Real.pi / 4) : ℂ) +
      (Real.cos (u - 3 * Real.pi / 4) : ℂ))).re =
      (1 / 2 : ℝ) * (Real.cos (u - Real.pi / 4) + Real.cos (u - 3 * Real.pi / 4)) := by
    rw [← Complex.ofReal_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sin u : ℂ)).re = (Real.sqrt 2)⁻¹ * Real.sin u := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [hlhs, hrhs] at hc

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{4 ν}(x) = cos(x / √2)`. -/
theorem hasSum_neg_one_pow_mul_besselJ_four_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν) x)
      (Complex.cos (x / Real.sqrt 2)) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_four_mul_add 0 x)
    (fun _ ↦ by push_cast; simp only [add_zero]) ?_
  simp only [CharP.cast_eq_zero, mul_zero, zero_div, sub_zero]
  ring

/-- Complex `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{4 ν}(x) = cos(x / √2)`. -/
theorem tsum_neg_one_pow_mul_besselJ_four_zero (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν) x) = Complex.cos (x / Real.sqrt 2) :=
  (hasSum_neg_one_pow_mul_besselJ_four_zero x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{4 ν}(x) = cos(x / √2)`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_four_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (4 * ν) x)
      (Real.cos (x / Real.sqrt 2)) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_four_mul_add 0 x)
    (fun _ ↦ by push_cast; simp only [add_zero]) ?_
  simp only [CharP.cast_eq_zero, mul_zero, zero_div, sub_zero]
  ring

/-- Real `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{4 ν}(x) = cos(x / √2)`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_four_zero (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (4 * ν) x) = Real.cos (x / Real.sqrt 2) :=
  (hasSum_neg_one_pow_mul_real_besselJ_four_zero x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{4 ν + 1}(x) = (√2)⁻¹ sin(x / √2)`. -/
theorem hasSum_neg_one_pow_mul_besselJ_four_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν + 1) x)
      ((Real.sqrt 2 : ℂ)⁻¹ * Complex.sin (x / Real.sqrt 2)) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_four_mul_add 1 x)
    (fun _ ↦ by push_cast; rfl) ?_
  simp only [Nat.cast_one, mul_one, complex_cos_sub_pi_div_four_add]

/-- Complex `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{4 ν + 1}(x) = (√2)⁻¹ sin(x / √2)`. -/
theorem tsum_neg_one_pow_mul_besselJ_four_one (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν + 1) x) =
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.sin (x / Real.sqrt 2) :=
  (hasSum_neg_one_pow_mul_besselJ_four_one x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{4 ν + 1}(x) = (√2)⁻¹ sin(x / √2)`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_four_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (4 * ν + 1) x)
      ((Real.sqrt 2)⁻¹ * Real.sin (x / Real.sqrt 2)) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_four_mul_add 1 x)
    (fun _ ↦ by push_cast; rfl) ?_
  simp only [Nat.cast_one, mul_one, real_cos_sub_pi_div_four_add]

/-- Real `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{4 ν + 1}(x) = (√2)⁻¹ sin(x / √2)`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_four_one (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (4 * ν + 1) x) =
      (Real.sqrt 2)⁻¹ * Real.sin (x / Real.sqrt 2) :=
  (hasSum_neg_one_pow_mul_real_besselJ_four_one x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{4 ν + 2}(x) = 0`. -/
theorem hasSum_neg_one_pow_mul_besselJ_four_two (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν + 2) x) 0 := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_four_mul_add 2 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x / Real.sqrt 2 - 3 * Real.pi * ((2 : ℕ) : ℂ) / 4 =
    (x / Real.sqrt 2 - Real.pi * ((2 : ℕ) : ℂ) / 4) - Real.pi by push_cast; ring,
    Complex.cos_sub_pi, add_neg_cancel, mul_zero]

/-- Complex `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{4 ν + 2}(x) = 0`. -/
theorem tsum_neg_one_pow_mul_besselJ_four_two (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν + 2) x) = 0 :=
  (hasSum_neg_one_pow_mul_besselJ_four_two x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{4 ν + 2}(x) = 0`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_four_two (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (4 * ν + 2) x) 0 := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_four_mul_add 2 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x / Real.sqrt 2 - 3 * Real.pi * ((2 : ℕ) : ℝ) / 4 =
    (x / Real.sqrt 2 - Real.pi * ((2 : ℕ) : ℝ) / 4) - Real.pi by push_cast; ring,
    Real.cos_sub_pi, add_neg_cancel, mul_zero]

/-- Real `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{4 ν + 2}(x) = 0`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_four_two (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (4 * ν + 2) x) = 0 :=
  (hasSum_neg_one_pow_mul_real_besselJ_four_two x).tsum_eq

/-- Complex `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{4 ν + 3}(x) = (√2)⁻¹ sin(x / √2)`. -/
theorem hasSum_neg_one_pow_mul_besselJ_four_three (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν + 3) x)
      ((Real.sqrt 2 : ℂ)⁻¹ * Complex.sin (x / Real.sqrt 2)) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_four_mul_add 3 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x / Real.sqrt 2 - 3 * Real.pi * ((3 : ℕ) : ℂ) / 4 =
    (x / Real.sqrt 2 - Real.pi / 4) - 2 * Real.pi by push_cast; ring,
    Complex.cos_sub_two_pi, show x / Real.sqrt 2 - Real.pi * ((3 : ℕ) : ℂ) / 4 =
    x / Real.sqrt 2 - 3 * Real.pi / 4 by push_cast; ring, add_comm,
    complex_cos_sub_pi_div_four_add]

/-- Complex `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{4 ν + 3}(x) = (√2)⁻¹ sin(x / √2)`. -/
theorem tsum_neg_one_pow_mul_besselJ_four_three (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (4 * ν + 3) x) =
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.sin (x / Real.sqrt 2) :=
  (hasSum_neg_one_pow_mul_besselJ_four_three x).tsum_eq

/-- Real `HasSum` evaluation `∑_{ν ∈ ℤ} (-1)^ν J_{4 ν + 3}(x) = (√2)⁻¹ sin(x / √2)`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_four_three (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (4 * ν + 3) x)
      ((Real.sqrt 2)⁻¹ * Real.sin (x / Real.sqrt 2)) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_four_mul_add 3 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x / Real.sqrt 2 - 3 * Real.pi * ((3 : ℕ) : ℝ) / 4 =
    (x / Real.sqrt 2 - Real.pi / 4) - 2 * Real.pi by push_cast; ring,
    Real.cos_sub_two_pi, show x / Real.sqrt 2 - Real.pi * ((3 : ℕ) : ℝ) / 4 =
    x / Real.sqrt 2 - 3 * Real.pi / 4 by push_cast; ring, add_comm,
    real_cos_sub_pi_div_four_add]

/-- Real `tsum` evaluation `∑' ν : ℤ, (-1)^ν J_{4 ν + 3}(x) = (√2)⁻¹ sin(x / √2)`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_four_three (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (4 * ν + 3) x) =
      (Real.sqrt 2)⁻¹ * Real.sin (x / Real.sqrt 2) :=
  (hasSum_neg_one_pow_mul_real_besselJ_four_three x).tsum_eq

/-! ### Step `N = 5` -/

private lemma cos_five_shift (a b : ℂ) (p : ℕ)
    (harg : a + (p : ℂ) * Real.pi = b) :
    Complex.cos a = (-1 : ℂ) ^ p * Complex.cos b := by
  have hc := complex_cos_add_nat_mul_pi a p
  rw [harg] at hc
  have hsq : ((-1 : ℂ) ^ p) * ((-1 : ℂ) ^ p) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc Complex.cos a = (-1 : ℂ) ^ p * ((-1 : ℂ) ^ p * Complex.cos a) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℂ) ^ p * Complex.cos b := by rw [hc]

/-- General-offset complex `HasSum` evaluation for `N = 5` and `p : ℕ`:
`∑_{ν ∈ ℤ} (-1)^ν J_{5 ν + p}(x) = ((-1)^p / 5) (1 + 2 cos(x sin(π / 5) + 4 π p / 5) +
2 cos(x sin(3 π / 5) + 2 π p / 5))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_five_mul_add (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + p) x)
      (((-1 : ℂ) ^ p / 5) *
        (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 4 * Real.pi * p / 5) +
          2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 2 * Real.pi * p / 5))) := by
  have h := hasSum_altTerm 5 (by decide) p x
  have hp0 := altTerm_pair 5 p 0 4 (by decide) rfl x
  have hp1 := altTerm_pair 5 p 1 3 (by decide) rfl x
  have hmid := altTerm_mid 2 p x
  push_cast at hp0 hp1 hmid
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  have hsum :
      ((((altTerm 5 p 0 x + altTerm 5 p 1 x) + altTerm 5 p 2 x) + altTerm 5 p 3 x) +
        altTerm 5 p 4 x) =
      (-1 : ℂ) ^ p +
        2 * Complex.cos (x * Complex.sin ((2 * 0 + 1) * Real.pi / 5) -
          (2 * 0 + 1) * Real.pi * p / 5) +
        2 * Complex.cos (x * Complex.sin ((2 * 1 + 1) * Real.pi / 5) -
          (2 * 1 + 1) * Real.pi * p / 5) := by
    rw [← hp0, ← hp1, ← hmid]
    ring
  have hcos1 :
      Complex.cos (x * Complex.sin ((2 * 0 + 1) * Real.pi / 5) -
        (2 * 0 + 1) * Real.pi * p / 5) =
      (-1 : ℂ) ^ p * Complex.cos (x * Real.sin (Real.pi / 5) + 4 * Real.pi * p / 5) := by
    refine cos_five_shift _ _ p ?_
    rw [show (2 * 0 + 1) * Real.pi / 5 = ((Real.pi / 5 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin]
    push_cast
    ring
  have hcos2 :
      Complex.cos (x * Complex.sin ((2 * 1 + 1) * Real.pi / 5) -
        (2 * 1 + 1) * Real.pi * p / 5) =
      (-1 : ℂ) ^ p * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 2 * Real.pi * p / 5) := by
    refine cos_five_shift _ _ p ?_
    rw [show (2 * 1 + 1) * Real.pi / 5 = ((3 * Real.pi / 5 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hsum, hcos1, hcos2] at h
  refine hasSum_congr_eq h (fun _ ↦ by push_cast; rfl) ?_
  push_cast
  ring

/-- General-offset complex `tsum` evaluation for `N = 5` and `p : ℕ`. -/
theorem tsum_neg_one_pow_mul_besselJ_five_mul_add (p : ℕ) (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + p) x) =
      ((-1 : ℂ) ^ p / 5) *
        (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 4 * Real.pi * p / 5) +
          2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 2 * Real.pi * p / 5)) :=
  (hasSum_neg_one_pow_mul_besselJ_five_mul_add p x).tsum_eq

/-- General-offset real `HasSum` evaluation for `N = 5` and `p : ℕ`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_five_mul_add (p : ℕ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + p) x)
      (((-1 : ℝ) ^ p / 5) *
        (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 4 * Real.pi * p / 5) +
          2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 2 * Real.pi * p / 5))) := by
  refine hasSum_real_alt_mul_add_of_complex 5 p
    (hasSum_neg_one_pow_mul_besselJ_five_mul_add p (x : ℂ)) ?_
  push_cast
  rfl

/-- General-offset real `tsum` evaluation for `N = 5` and `p : ℕ`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_five_mul_add (p : ℕ) (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + p) x) =
      ((-1 : ℝ) ^ p / 5) *
        (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 4 * Real.pi * p / 5) +
          2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 2 * Real.pi * p / 5)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_five_mul_add p x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 5, p = 0`:
`∑_{ν ∈ ℤ} (-1)^ν J_{5 ν}(x) = (1 / 5) (1 + 2 cos(x sin(π / 5)) + 2 cos(x sin(3 π / 5)))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_five_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν) x)
      ((1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5)) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5)))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_five_mul_add 0 x)
    (fun _ ↦ by push_cast; simp only [add_zero]) ?_
  simp only [CharP.cast_eq_zero, mul_zero, zero_div, add_zero, pow_zero]

/-- Complex `tsum` evaluation for `N = 5, p = 0`. -/
theorem tsum_neg_one_pow_mul_besselJ_five_zero (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν) x) =
      (1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5)) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5))) :=
  (hasSum_neg_one_pow_mul_besselJ_five_zero x).tsum_eq

/-- Real `HasSum` evaluation for `N = 5, p = 0`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_five_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (5 * ν) x)
      ((1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5)) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5)))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_five_mul_add 0 x)
    (fun _ ↦ by push_cast; simp only [add_zero]) ?_
  simp only [CharP.cast_eq_zero, mul_zero, zero_div, add_zero, pow_zero]

/-- Real `tsum` evaluation for `N = 5, p = 0`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_five_zero (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (5 * ν) x) =
      (1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5)) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5))) :=
  (hasSum_neg_one_pow_mul_real_besselJ_five_zero x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 5, p = 1`:
`∑_{ν ∈ ℤ} (-1)^ν J_{5 ν + 1}(x) = -(1 / 5) (1 + 2 cos(x sin(π / 5) + 4 π / 5) +
2 cos(x sin(3 π / 5) + 2 π / 5))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_five_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + 1) x)
      (-(1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 4 * Real.pi / 5) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 2 * Real.pi / 5))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_five_mul_add 1 x)
    (fun _ ↦ by push_cast; rfl) ?_
  simp only [Nat.cast_one, mul_one, pow_one, neg_div]

/-- Complex `tsum` evaluation for `N = 5, p = 1`. -/
theorem tsum_neg_one_pow_mul_besselJ_five_one (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + 1) x) =
      -(1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 4 * Real.pi / 5) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 2 * Real.pi / 5)) :=
  (hasSum_neg_one_pow_mul_besselJ_five_one x).tsum_eq

/-- Real `HasSum` evaluation for `N = 5, p = 1`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_five_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + 1) x)
      (-(1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 4 * Real.pi / 5) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 2 * Real.pi / 5))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_five_mul_add 1 x)
    (fun _ ↦ by push_cast; rfl) ?_
  simp only [Nat.cast_one, mul_one, pow_one, neg_div]

/-- Real `tsum` evaluation for `N = 5, p = 1`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_five_one (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + 1) x) =
      -(1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 4 * Real.pi / 5) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 2 * Real.pi / 5)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_five_one x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 5, p = 2`:
`∑_{ν ∈ ℤ} (-1)^ν J_{5 ν + 2}(x) = (1 / 5) (1 + 2 cos(x sin(π / 5) + 8 π / 5) +
2 cos(x sin(3 π / 5) + 4 π / 5))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_five_two (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + 2) x)
      ((1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 8 * Real.pi / 5) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 4 * Real.pi / 5))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_five_mul_add 2 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show (4 : ℂ) * Real.pi * ((2 : ℕ) : ℂ) / 5 = 8 * Real.pi / 5 by push_cast; ring,
    show (2 : ℂ) * Real.pi * ((2 : ℕ) : ℂ) / 5 = 4 * Real.pi / 5 by push_cast; ring]
  norm_num

/-- Complex `tsum` evaluation for `N = 5, p = 2`. -/
theorem tsum_neg_one_pow_mul_besselJ_five_two (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + 2) x) =
      (1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 8 * Real.pi / 5) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 4 * Real.pi / 5)) :=
  (hasSum_neg_one_pow_mul_besselJ_five_two x).tsum_eq

/-- Real `HasSum` evaluation for `N = 5, p = 2`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_five_two (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + 2) x)
      ((1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 8 * Real.pi / 5) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 4 * Real.pi / 5))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_five_mul_add 2 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show (4 : ℝ) * Real.pi * ((2 : ℕ) : ℝ) / 5 = 8 * Real.pi / 5 by push_cast; ring,
    show (2 : ℝ) * Real.pi * ((2 : ℕ) : ℝ) / 5 = 4 * Real.pi / 5 by push_cast; ring]
  norm_num

/-- Real `tsum` evaluation for `N = 5, p = 2`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_five_two (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + 2) x) =
      (1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 8 * Real.pi / 5) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 4 * Real.pi / 5)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_five_two x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 5, p = 3`:
`∑_{ν ∈ ℤ} (-1)^ν J_{5 ν + 3}(x) = -(1 / 5) (1 + 2 cos(x sin(π / 5) + 12 π / 5) +
2 cos(x sin(3 π / 5) + 6 π / 5))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_five_three (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + 3) x)
      (-(1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 12 * Real.pi / 5) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 6 * Real.pi / 5))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_five_mul_add 3 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show (4 : ℂ) * Real.pi * ((3 : ℕ) : ℂ) / 5 = 12 * Real.pi / 5 by push_cast; ring,
    show (2 : ℂ) * Real.pi * ((3 : ℕ) : ℂ) / 5 = 6 * Real.pi / 5 by push_cast; ring]
  norm_num

/-- Complex `tsum` evaluation for `N = 5, p = 3`. -/
theorem tsum_neg_one_pow_mul_besselJ_five_three (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + 3) x) =
      -(1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 12 * Real.pi / 5) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 6 * Real.pi / 5)) :=
  (hasSum_neg_one_pow_mul_besselJ_five_three x).tsum_eq

/-- Real `HasSum` evaluation for `N = 5, p = 3`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_five_three (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + 3) x)
      (-(1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 12 * Real.pi / 5) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 6 * Real.pi / 5))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_five_mul_add 3 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show (4 : ℝ) * Real.pi * ((3 : ℕ) : ℝ) / 5 = 12 * Real.pi / 5 by push_cast; ring,
    show (2 : ℝ) * Real.pi * ((3 : ℕ) : ℝ) / 5 = 6 * Real.pi / 5 by push_cast; ring]
  norm_num

/-- Real `tsum` evaluation for `N = 5, p = 3`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_five_three (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + 3) x) =
      -(1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 12 * Real.pi / 5) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 6 * Real.pi / 5)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_five_three x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 5, p = 4`:
`∑_{ν ∈ ℤ} (-1)^ν J_{5 ν + 4}(x) = (1 / 5) (1 + 2 cos(x sin(π / 5) + 16 π / 5) +
2 cos(x sin(3 π / 5) + 8 π / 5))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_five_four (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + 4) x)
      ((1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 16 * Real.pi / 5) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 8 * Real.pi / 5))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_five_mul_add 4 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show (4 : ℂ) * Real.pi * ((4 : ℕ) : ℂ) / 5 = 16 * Real.pi / 5 by push_cast; ring,
    show (2 : ℂ) * Real.pi * ((4 : ℕ) : ℂ) / 5 = 8 * Real.pi / 5 by push_cast; ring]
  norm_num

/-- Complex `tsum` evaluation for `N = 5, p = 4`. -/
theorem tsum_neg_one_pow_mul_besselJ_five_four (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (5 * ν + 4) x) =
      (1 / 5 : ℂ) * (1 + 2 * Complex.cos (x * Real.sin (Real.pi / 5) + 16 * Real.pi / 5) +
        2 * Complex.cos (x * Real.sin (3 * Real.pi / 5) + 8 * Real.pi / 5)) :=
  (hasSum_neg_one_pow_mul_besselJ_five_four x).tsum_eq

/-- Real `HasSum` evaluation for `N = 5, p = 4`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_five_four (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + 4) x)
      ((1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 16 * Real.pi / 5) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 8 * Real.pi / 5))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_five_mul_add 4 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show (4 : ℝ) * Real.pi * ((4 : ℕ) : ℝ) / 5 = 16 * Real.pi / 5 by push_cast; ring,
    show (2 : ℝ) * Real.pi * ((4 : ℕ) : ℝ) / 5 = 8 * Real.pi / 5 by push_cast; ring]
  norm_num

/-- Real `tsum` evaluation for `N = 5, p = 4`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_five_four (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (5 * ν + 4) x) =
      (1 / 5 : ℝ) * (1 + 2 * Real.cos (x * Real.sin (Real.pi / 5) + 16 * Real.pi / 5) +
        2 * Real.cos (x * Real.sin (3 * Real.pi / 5) + 8 * Real.pi / 5)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_five_four x).tsum_eq

/-! ### Step `N = 6` -/

/-- General-offset complex `HasSum` evaluation for `N = 6` and `p : ℕ`:
`∑_{ν ∈ ℤ} (-1)^ν J_{6 ν + p}(x) = (1 / 3) (cos(x - π p / 2) +
2 cos(π p / 3) cos(x / 2 - π p / 2))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_six_mul_add (p : ℕ) (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + p) x)
      ((1 / 3 : ℂ) * (Complex.cos (x - Real.pi * p / 2) +
        2 * Complex.cos (Real.pi * p / 3) * Complex.cos (x / 2 - Real.pi * p / 2))) := by
  have h := hasSum_altTerm 6 (by decide) p x
  have hsin0 : Complex.sin ((2 * 0 + 1) * Real.pi / 6) = (1 / 2 : ℂ) := by
    rw [show (2 * 0 + 1) * Real.pi / 6 = ((Real.pi / 6 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_six]
    push_cast
    rfl
  have hsin1 : Complex.sin ((2 * 1 + 1) * Real.pi / 6) = 1 := by
    rw [show (2 * 1 + 1) * Real.pi / 6 = ((Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hsin2 : Complex.sin ((2 * 2 + 1) * Real.pi / 6) = (1 / 2 : ℂ) := by
    rw [show (2 * 2 + 1) * Real.pi / 6 = ((Real.pi - Real.pi / 6 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_sub, Real.sin_pi_div_six]
    push_cast
    rfl
  have hp0 := altTerm_pair 6 p 0 5 (by decide) rfl x
  have hp1 := altTerm_pair 6 p 1 4 (by decide) rfl x
  have hp2 := altTerm_pair 6 p 2 3 (by decide) rfl x
  push_cast at hp0 hp1 hp2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  have hsum :
      (((((altTerm 6 p 0 x + altTerm 6 p 1 x) + altTerm 6 p 2 x) + altTerm 6 p 3 x) +
        altTerm 6 p 4 x) + altTerm 6 p 5 x) =
      2 * Complex.cos (x - Real.pi * p / 2) +
        2 * (Complex.cos ((x / 2 - Real.pi * p / 2) + Real.pi * p / 3) +
          Complex.cos ((x / 2 - Real.pi * p / 2) - Real.pi * p / 3)) := by
    have h0' : altTerm 6 p 0 x + altTerm 6 p 5 x =
        2 * Complex.cos ((x / 2 - Real.pi * p / 2) + Real.pi * p / 3) := by
      rw [hp0, hsin0]; congr 2; ring
    have h1' : altTerm 6 p 1 x + altTerm 6 p 4 x = 2 * Complex.cos (x - Real.pi * p / 2) := by
      rw [hp1, hsin1]; congr 2; ring
    have h2' : altTerm 6 p 2 x + altTerm 6 p 3 x =
        2 * Complex.cos ((x / 2 - Real.pi * p / 2) - Real.pi * p / 3) := by
      rw [hp2, hsin2]; congr 2; ring
    linear_combination h0' + h1' + h2'
  rw [hsum, complex_cos_add_cos_sub] at h
  refine hasSum_congr_eq h (fun _ ↦ by push_cast; rfl) ?_
  push_cast
  ring

/-- General-offset complex `tsum` evaluation for `N = 6` and `p : ℕ`. -/
theorem tsum_neg_one_pow_mul_besselJ_six_mul_add (p : ℕ) (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + p) x) =
      (1 / 3 : ℂ) * (Complex.cos (x - Real.pi * p / 2) +
        2 * Complex.cos (Real.pi * p / 3) * Complex.cos (x / 2 - Real.pi * p / 2)) :=
  (hasSum_neg_one_pow_mul_besselJ_six_mul_add p x).tsum_eq

/-- General-offset real `HasSum` evaluation for `N = 6` and `p : ℕ`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_six_mul_add (p : ℕ) (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + p) x)
      ((1 / 3 : ℝ) * (Real.cos (x - Real.pi * p / 2) +
        2 * Real.cos (Real.pi * p / 3) * Real.cos (x / 2 - Real.pi * p / 2))) := by
  refine hasSum_real_alt_mul_add_of_complex 6 p
    (hasSum_neg_one_pow_mul_besselJ_six_mul_add p (x : ℂ)) ?_
  push_cast
  rfl

/-- General-offset real `tsum` evaluation for `N = 6` and `p : ℕ`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_six_mul_add (p : ℕ) (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + p) x) =
      (1 / 3 : ℝ) * (Real.cos (x - Real.pi * p / 2) +
        2 * Real.cos (Real.pi * p / 3) * Real.cos (x / 2 - Real.pi * p / 2)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_six_mul_add p x).tsum_eq

private lemma alt_complex_cos_two_pi_div_three :
    Complex.cos (2 * Real.pi / 3) = -(1 / 2 : ℂ) := by
  rw [show (2 * Real.pi / 3 : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_three]
  push_cast
  ring

private lemma alt_real_cos_two_pi_div_three :
    Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

/-- Complex `HasSum` evaluation for `N = 6, p = 0`:
`∑_{ν ∈ ℤ} (-1)^ν J_{6 ν}(x) = (1 / 3) (cos x + 2 cos(x / 2))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_six_zero (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν) x)
      ((1 / 3 : ℂ) * (Complex.cos x + 2 * Complex.cos (x / 2))) := by
  simpa using hasSum_neg_one_pow_mul_besselJ_six_mul_add 0 x

/-- Complex `tsum` evaluation for `N = 6, p = 0`. -/
theorem tsum_neg_one_pow_mul_besselJ_six_zero (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν) x) =
      (1 / 3 : ℂ) * (Complex.cos x + 2 * Complex.cos (x / 2)) :=
  (hasSum_neg_one_pow_mul_besselJ_six_zero x).tsum_eq

/-- Real `HasSum` evaluation for `N = 6, p = 0`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_six_zero (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (6 * ν) x)
      ((1 / 3 : ℝ) * (Real.cos x + 2 * Real.cos (x / 2))) := by
  simpa using hasSum_neg_one_pow_mul_real_besselJ_six_mul_add 0 x

/-- Real `tsum` evaluation for `N = 6, p = 0`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_six_zero (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (6 * ν) x) =
      (1 / 3 : ℝ) * (Real.cos x + 2 * Real.cos (x / 2)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_six_zero x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 6, p = 1`:
`∑_{ν ∈ ℤ} (-1)^ν J_{6 ν + 1}(x) = (1 / 3) (sin x + sin(x / 2))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_six_one (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 1) x)
      ((1 / 3 : ℂ) * (Complex.sin x + Complex.sin (x / 2))) := by
  have hcos : Complex.cos (Real.pi / 3) = (1 / 2 : ℂ) := by
    rw [show (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_three]
    push_cast
    rfl
  simpa [Complex.cos_sub_pi_div_two, hcos] using
    hasSum_neg_one_pow_mul_besselJ_six_mul_add 1 x

/-- Complex `tsum` evaluation for `N = 6, p = 1`. -/
theorem tsum_neg_one_pow_mul_besselJ_six_one (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 1) x) =
      (1 / 3 : ℂ) * (Complex.sin x + Complex.sin (x / 2)) :=
  (hasSum_neg_one_pow_mul_besselJ_six_one x).tsum_eq

/-- Real `HasSum` evaluation for `N = 6, p = 1`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_six_one (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 1) x)
      ((1 / 3 : ℝ) * (Real.sin x + Real.sin (x / 2))) := by
  simpa [Real.cos_sub_pi_div_two, Real.cos_pi_div_three] using
    hasSum_neg_one_pow_mul_real_besselJ_six_mul_add 1 x

/-- Real `tsum` evaluation for `N = 6, p = 1`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_six_one (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 1) x) =
      (1 / 3 : ℝ) * (Real.sin x + Real.sin (x / 2)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_six_one x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 6, p = 2`:
`∑_{ν ∈ ℤ} (-1)^ν J_{6 ν + 2}(x) = -(1 / 3) (cos x - cos(x / 2))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_six_two (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 2) x)
      (-(1 / 3 : ℂ) * (Complex.cos x - Complex.cos (x / 2))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_six_mul_add 2 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x - Real.pi * ((2 : ℕ) : ℂ) / 2 = x - Real.pi by push_cast; ring, Complex.cos_sub_pi,
    show x / 2 - Real.pi * ((2 : ℕ) : ℂ) / 2 = x / 2 - Real.pi by push_cast; ring,
    Complex.cos_sub_pi,
    show Real.pi * ((2 : ℕ) : ℂ) / 3 = 2 * Real.pi / 3 by push_cast; ring,
    alt_complex_cos_two_pi_div_three]
  ring

/-- Complex `tsum` evaluation for `N = 6, p = 2`. -/
theorem tsum_neg_one_pow_mul_besselJ_six_two (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 2) x) =
      -(1 / 3 : ℂ) * (Complex.cos x - Complex.cos (x / 2)) :=
  (hasSum_neg_one_pow_mul_besselJ_six_two x).tsum_eq

/-- Real `HasSum` evaluation for `N = 6, p = 2`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_six_two (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 2) x)
      (-(1 / 3 : ℝ) * (Real.cos x - Real.cos (x / 2))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_six_mul_add 2 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x - Real.pi * ((2 : ℕ) : ℝ) / 2 = x - Real.pi by push_cast; ring, Real.cos_sub_pi,
    show x / 2 - Real.pi * ((2 : ℕ) : ℝ) / 2 = x / 2 - Real.pi by push_cast; ring,
    Real.cos_sub_pi,
    show Real.pi * ((2 : ℕ) : ℝ) / 3 = 2 * Real.pi / 3 by push_cast; ring,
    alt_real_cos_two_pi_div_three]
  ring

/-- Real `tsum` evaluation for `N = 6, p = 2`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_six_two (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 2) x) =
      -(1 / 3 : ℝ) * (Real.cos x - Real.cos (x / 2)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_six_two x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 6, p = 3`:
`∑_{ν ∈ ℤ} (-1)^ν J_{6 ν + 3}(x) = -(1 / 3) (sin x - 2 sin(x / 2))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_six_three (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 3) x)
      (-(1 / 3 : ℂ) * (Complex.sin x - 2 * Complex.sin (x / 2))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_six_mul_add 3 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x - Real.pi * ((3 : ℕ) : ℂ) / 2 = (x - Real.pi / 2) - Real.pi by push_cast; ring,
    Complex.cos_sub_pi, Complex.cos_sub_pi_div_two,
    show x / 2 - Real.pi * ((3 : ℕ) : ℂ) / 2 = (x / 2 - Real.pi / 2) - Real.pi by
      push_cast; ring, Complex.cos_sub_pi, Complex.cos_sub_pi_div_two,
    show Real.pi * ((3 : ℕ) : ℂ) / 3 = Real.pi by push_cast; ring, Complex.cos_pi]
  ring

/-- Complex `tsum` evaluation for `N = 6, p = 3`. -/
theorem tsum_neg_one_pow_mul_besselJ_six_three (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 3) x) =
      -(1 / 3 : ℂ) * (Complex.sin x - 2 * Complex.sin (x / 2)) :=
  (hasSum_neg_one_pow_mul_besselJ_six_three x).tsum_eq

/-- Real `HasSum` evaluation for `N = 6, p = 3`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_six_three (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 3) x)
      (-(1 / 3 : ℝ) * (Real.sin x - 2 * Real.sin (x / 2))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_six_mul_add 3 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x - Real.pi * ((3 : ℕ) : ℝ) / 2 = (x - Real.pi / 2) - Real.pi by push_cast; ring,
    Real.cos_sub_pi, Real.cos_sub_pi_div_two,
    show x / 2 - Real.pi * ((3 : ℕ) : ℝ) / 2 = (x / 2 - Real.pi / 2) - Real.pi by
      push_cast; ring, Real.cos_sub_pi, Real.cos_sub_pi_div_two,
    show Real.pi * ((3 : ℕ) : ℝ) / 3 = Real.pi by push_cast; ring, Real.cos_pi]
  ring

/-- Real `tsum` evaluation for `N = 6, p = 3`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_six_three (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 3) x) =
      -(1 / 3 : ℝ) * (Real.sin x - 2 * Real.sin (x / 2)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_six_three x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 6, p = 4`:
`∑_{ν ∈ ℤ} (-1)^ν J_{6 ν + 4}(x) = (1 / 3) (cos x - cos(x / 2))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_six_four (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 4) x)
      ((1 / 3 : ℂ) * (Complex.cos x - Complex.cos (x / 2))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_six_mul_add 4 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x - Real.pi * ((4 : ℕ) : ℂ) / 2 = x - 2 * Real.pi by push_cast; ring,
    Complex.cos_sub_two_pi,
    show x / 2 - Real.pi * ((4 : ℕ) : ℂ) / 2 = x / 2 - 2 * Real.pi by push_cast; ring,
    Complex.cos_sub_two_pi,
    show Real.pi * ((4 : ℕ) : ℂ) / 3 = 2 * Real.pi - 2 * Real.pi / 3 by push_cast; ring,
    Complex.cos_two_pi_sub, alt_complex_cos_two_pi_div_three]
  ring

/-- Complex `tsum` evaluation for `N = 6, p = 4`. -/
theorem tsum_neg_one_pow_mul_besselJ_six_four (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 4) x) =
      (1 / 3 : ℂ) * (Complex.cos x - Complex.cos (x / 2)) :=
  (hasSum_neg_one_pow_mul_besselJ_six_four x).tsum_eq

/-- Real `HasSum` evaluation for `N = 6, p = 4`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_six_four (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 4) x)
      ((1 / 3 : ℝ) * (Real.cos x - Real.cos (x / 2))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_six_mul_add 4 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x - Real.pi * ((4 : ℕ) : ℝ) / 2 = x - 2 * Real.pi by push_cast; ring,
    Real.cos_sub_two_pi,
    show x / 2 - Real.pi * ((4 : ℕ) : ℝ) / 2 = x / 2 - 2 * Real.pi by push_cast; ring,
    Real.cos_sub_two_pi,
    show Real.pi * ((4 : ℕ) : ℝ) / 3 = 2 * Real.pi - 2 * Real.pi / 3 by push_cast; ring,
    Real.cos_two_pi_sub, alt_real_cos_two_pi_div_three]
  ring

/-- Real `tsum` evaluation for `N = 6, p = 4`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_six_four (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 4) x) =
      (1 / 3 : ℝ) * (Real.cos x - Real.cos (x / 2)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_six_four x).tsum_eq

/-- Complex `HasSum` evaluation for `N = 6, p = 5`:
`∑_{ν ∈ ℤ} (-1)^ν J_{6 ν + 5}(x) = (1 / 3) (sin x + sin(x / 2))`. -/
theorem hasSum_neg_one_pow_mul_besselJ_six_five (x : ℂ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 5) x)
      ((1 / 3 : ℂ) * (Complex.sin x + Complex.sin (x / 2))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_besselJ_six_mul_add 5 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x - Real.pi * ((5 : ℕ) : ℂ) / 2 = (x - Real.pi / 2) - 2 * Real.pi by
    push_cast; ring, Complex.cos_sub_two_pi, Complex.cos_sub_pi_div_two,
    show x / 2 - Real.pi * ((5 : ℕ) : ℂ) / 2 = (x / 2 - Real.pi / 2) - 2 * Real.pi by
    push_cast; ring, Complex.cos_sub_two_pi, Complex.cos_sub_pi_div_two,
    show Real.pi * ((5 : ℕ) : ℂ) / 3 = ((2 * Real.pi - Real.pi / 3 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_cos, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  push_cast
  ring

/-- Complex `tsum` evaluation for `N = 6, p = 5`. -/
theorem tsum_neg_one_pow_mul_besselJ_six_five (x : ℂ) :
    (∑' ν : ℤ, (-1 : ℂ) ^ ν * Complex.besselJ (6 * ν + 5) x) =
      (1 / 3 : ℂ) * (Complex.sin x + Complex.sin (x / 2)) :=
  (hasSum_neg_one_pow_mul_besselJ_six_five x).tsum_eq

/-- Real `HasSum` evaluation for `N = 6, p = 5`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_six_five (x : ℝ) :
    HasSum (fun ν : ℤ ↦ (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 5) x)
      ((1 / 3 : ℝ) * (Real.sin x + Real.sin (x / 2))) := by
  refine hasSum_congr_eq (hasSum_neg_one_pow_mul_real_besselJ_six_mul_add 5 x)
    (fun _ ↦ by push_cast; rfl) ?_
  rw [show x - Real.pi * ((5 : ℕ) : ℝ) / 2 = (x - Real.pi / 2) - 2 * Real.pi by
    push_cast; ring, Real.cos_sub_two_pi, Real.cos_sub_pi_div_two,
    show x / 2 - Real.pi * ((5 : ℕ) : ℝ) / 2 = (x / 2 - Real.pi / 2) - 2 * Real.pi by
    push_cast; ring, Real.cos_sub_two_pi, Real.cos_sub_pi_div_two,
    show Real.pi * ((5 : ℕ) : ℝ) / 3 = 2 * Real.pi - Real.pi / 3 by push_cast; ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_three]
  ring

/-- Real `tsum` evaluation for `N = 6, p = 5`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_six_five (x : ℝ) :
    (∑' ν : ℤ, (-1 : ℝ) ^ ν * Real.besselJ (6 * ν + 5) x) =
      (1 / 3 : ℝ) * (Real.sin x + Real.sin (x / 2)) :=
  (hasSum_neg_one_pow_mul_real_besselJ_six_five x).tsum_eq

/-! ### Generating function at `t = 1` and folded half-infinite alternating series -/

/-- Generating function specialization at `t = 1`: `∑_{ν ∈ ℤ} J_ν(x) · 1^ν = 1`. -/
theorem hasSum_besselJ_mul_one_pow (x : ℂ) :
    HasSum (fun ν : ℤ ↦ Complex.besselJ ν x * (1 : ℂ) ^ ν) 1 := by
  simpa using Complex.hasSum_besselJ_mul_zpow x one_ne_zero

/-- Generating function `tsum` specialization at `t = 1`: `∑' ν : ℤ, J_ν(x) · 1^ν = 1`. -/
theorem tsum_besselJ_mul_one_pow (x : ℂ) :
    (∑' ν : ℤ, Complex.besselJ ν x * (1 : ℂ) ^ ν) = 1 :=
  (hasSum_besselJ_mul_one_pow x).tsum_eq

/-- Folded half-infinite even-order alternating complex Bessel series identity:
`J_0(x) + 2 ∑' ν : ℕ, (-1)^{ν + 1} J_{2(ν + 1)}(x) = cos x`. -/
theorem besselJ_zero_add_two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_succ (x : ℂ) :
    Complex.besselJ 0 x +
      2 * ∑' ν : ℕ, (-1 : ℂ) ^ (ν + 1) * Complex.besselJ (2 * (ν + 1)) x = Complex.cos x := by
  let g : ℤ → ℂ := fun ν ↦ (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν) x
  have hg : Summable g := (hasSum_neg_one_pow_mul_besselJ_two_zero x).summable
  have hg_nat : Summable fun n : ℕ ↦ g n := hg.comp_injective Nat.cast_injective
  have hg_neg : Summable fun n : ℕ ↦ g (-((n : ℤ) + 1)) :=
    hg.comp_injective fun _ _ h ↦ by omega
  have hsplit := tsum_nat_add_neg_add_one hg
  rw [Summable.tsum_add hg_nat hg_neg, hg_nat.tsum_eq_zero_add] at hsplit
  have hpos_eq : ∀ n : ℕ, g ((n + 1 : ℕ) : ℤ) =
      (-1 : ℂ) ^ (n + 1) * Complex.besselJ (2 * (n + 1)) x := fun n ↦ by
    dsimp [g]
    rw [← Nat.cast_succ, zpow_natCast]
    push_cast
    rfl
  have hneg_eq : ∀ n : ℕ, g (-((n : ℤ) + 1)) =
      (-1 : ℂ) ^ (n + 1) * Complex.besselJ (2 * (n + 1)) x := fun n ↦ by
    dsimp [g]
    have hbes : Complex.besselJ (2 * (-((n : ℤ) + 1) : ℂ)) x =
        Complex.besselJ (2 * (n + 1)) x := by
      rw [show (2 * (-((n : ℤ) + 1) : ℂ) : ℂ) = ((-(2 * (n + 1 : ℕ) : ℤ) : ℤ) : ℂ) by
        push_cast; ring, Int.cast_neg, Complex.besselJ_neg_int]
      have hpow : (-1 : ℂ) ^ (2 * (n + 1 : ℕ) : ℤ) = 1 := by
        rw [show (2 * (n + 1 : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, pow_mul, neg_one_sq, one_pow]
      rw [hpow, one_mul]
      push_cast
      rfl
    have hsign : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = (-1 : ℂ) ^ (n + 1) := by
      rw [show -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ)) by push_cast; ring, zpow_neg, zpow_natCast]
      exact inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; simp)
    rw [hsign]
    push_cast at hbes ⊢
    rw [hbes]
  simp_rw [hpos_eq, hneg_eq] at hsplit
  rw [tsum_neg_one_pow_mul_besselJ_two_zero x] at hsplit
  have hg0 : g (0 : ℕ) = Complex.besselJ 0 x := by simp [g]
  rw [hg0] at hsplit
  linear_combination hsplit

/-- Folded half-infinite even-order alternating complex Bessel series:
`∑_{ν = 0}^∞ (-1)^{ν + 1} J_{2(ν + 1)}(x) = (cos x - J_0(x)) / 2`. -/
theorem hasSum_neg_one_pow_mul_besselJ_two_mul_succ (x : ℂ) :
    HasSum (fun ν : ℕ ↦ (-1 : ℂ) ^ (ν + 1) * Complex.besselJ (2 * (ν + 1)) x)
      ((Complex.cos x - Complex.besselJ 0 x) / 2) := by
  have hg_nat : Summable fun n : ℕ ↦ (-1 : ℂ) ^ (n : ℤ) * Complex.besselJ (2 * (n : ℤ)) x :=
    (hasSum_neg_one_pow_mul_besselJ_two_zero x).summable.comp_injective Nat.cast_injective
  have hsum : Summable fun ν : ℕ ↦ (-1 : ℂ) ^ (ν + 1) * Complex.besselJ (2 * (ν + 1)) x := by
    refine (hg_nat.comp_injective Nat.succ_injective).congr fun ν ↦ ?_
    dsimp [Function.comp_def]
    rw [← Nat.cast_succ, zpow_natCast]
    push_cast
    rfl
  have heq : (∑' ν : ℕ, (-1 : ℂ) ^ (ν + 1) * Complex.besselJ (2 * (ν + 1)) x) =
      (Complex.cos x - Complex.besselJ 0 x) / 2 := by
    linear_combination (besselJ_zero_add_two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_succ x) / 2
  exact heq ▸ hsum.hasSum

/-- Folded half-infinite even-order alternating real Bessel series:
`∑_{ν = 0}^∞ (-1)^{ν + 1} J_{2(ν + 1)}(x) = (cos x - J_0(x)) / 2`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_two_mul_succ (x : ℝ) :
    HasSum (fun ν : ℕ ↦ (-1 : ℝ) ^ (ν + 1) * Real.besselJ (2 * (ν + 1)) x)
      ((Real.cos x - Real.besselJ 0 x) / 2) := by
  have hc := Complex.hasSum_re (hasSum_neg_one_pow_mul_besselJ_two_mul_succ (x : ℂ))
  have hrhs :
      ((Complex.cos (x : ℂ) - Complex.besselJ 0 (x : ℂ)) / 2).re =
      (Real.cos x - Real.besselJ 0 x) / 2 := by
    have hb0 := Real.ofReal_besselJ_intCast 0 x
    push_cast at hb0 ⊢
    rw [← Complex.ofReal_cos, ← hb0, ← Complex.ofReal_sub,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hrhs] at hc
  refine hc.congr_fun fun ν ↦ ?_
  have h1 := Real.ofReal_besselJ_intCast (2 * (ν + 1 : ℤ)) x
  push_cast at h1
  rw [← h1]
  norm_cast

/-- Folded half-infinite even-order alternating real Bessel series identity:
`J_0(x) + 2 ∑' ν : ℕ, (-1)^{ν + 1} J_{2(ν + 1)}(x) = cos x`. -/
theorem real_besselJ_zero_add_two_mul_tsum_neg_one_pow_mul_real_besselJ_two_mul_succ (x : ℝ) :
    Real.besselJ 0 x +
      2 * ∑' ν : ℕ, (-1 : ℝ) ^ (ν + 1) * Real.besselJ (2 * (ν + 1)) x = Real.cos x := by
  rw [(hasSum_neg_one_pow_mul_real_besselJ_two_mul_succ x).tsum_eq]
  ring

/-- Folded half-infinite odd-order alternating complex Bessel series identity:
`2 ∑' ν : ℕ, (-1)^ν J_{2 ν + 1}(x) = sin x`. -/
theorem two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_eq_sin (x : ℂ) :
    2 * (∑' ν : ℕ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x) = Complex.sin x := by
  let h : ℤ → ℂ := fun ν ↦ (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x
  have hh : Summable h := (hasSum_neg_one_pow_mul_besselJ_two_one x).summable
  have hsplit := tsum_nat_add_neg_add_one hh
  have hpair : ∀ n : ℕ, h n + h (-((n : ℤ) + 1)) =
      2 * ((-1 : ℂ) ^ n * Complex.besselJ (2 * n + 1) x) := fun n ↦ by
    have hpos : h n = (-1 : ℂ) ^ n * Complex.besselJ (2 * n + 1) x := by
      dsimp [h]; rw [zpow_natCast]; push_cast; rfl
    have hsign : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = -((-1 : ℂ) ^ n) := by
      rw [show -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ)) by push_cast; ring, zpow_neg, zpow_natCast,
        pow_succ]
      have hinv : ((-1 : ℂ) ^ n * (-1 : ℂ))⁻¹ = (-1 : ℂ) ^ n * (-1 : ℂ) :=
        inv_eq_of_mul_eq_one_right (by
          calc ((-1 : ℂ) ^ n * (-1 : ℂ)) * ((-1 : ℂ) ^ n * (-1 : ℂ))
              = ((-1 : ℂ) * (-1 : ℂ)) ^ n * ((-1 : ℂ) * (-1 : ℂ)) := by rw [mul_pow]; ring
            _ = 1 := by simp)
      rw [hinv]
      ring
    have hbes : Complex.besselJ (2 * (-((n : ℤ) + 1) : ℂ) + 1) x =
        -Complex.besselJ (2 * n + 1) x := by
      rw [show (2 * (-((n : ℤ) + 1) : ℂ) + 1 : ℂ) = ((-(2 * n + 1 : ℤ) : ℤ) : ℂ) by
        push_cast; ring, Int.cast_neg, Complex.besselJ_neg_int]
      have hpow : (-1 : ℂ) ^ (2 * n + 1 : ℤ) = -1 := by
        rw [show (2 * n + 1 : ℤ) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      rw [hpow]
      push_cast
      ring
    have hneg : h (-((n : ℤ) + 1)) = (-1 : ℂ) ^ n * Complex.besselJ (2 * n + 1) x := by
      dsimp [h]
      rw [hsign]
      push_cast at hbes ⊢
      rw [hbes]
      ring
    rw [hpos, hneg, ← two_mul]
  simp_rw [hpair, tsum_mul_left] at hsplit
  rw [hsplit]
  exact tsum_neg_one_pow_mul_besselJ_two_one x

/-- Folded half-infinite odd-order alternating complex Bessel series:
`∑_{ν = 0}^∞ (-1)^ν J_{2 ν + 1}(x) = (1 / 2) sin x`. -/
theorem hasSum_neg_one_pow_mul_besselJ_two_mul_add_one_nat (x : ℂ) :
    HasSum (fun ν : ℕ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x)
      ((1 / 2 : ℂ) * Complex.sin x) := by
  have hh_nat : Summable fun n : ℕ ↦ (-1 : ℂ) ^ (n : ℤ) * Complex.besselJ (2 * (n : ℤ) + 1) x :=
    (hasSum_neg_one_pow_mul_besselJ_two_one x).summable.comp_injective Nat.cast_injective
  have hsum : Summable fun ν : ℕ ↦ (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x := by
    refine hh_nat.congr fun ν ↦ ?_
    rw [zpow_natCast]
    push_cast
    rfl
  have heq : (∑' ν : ℕ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x) =
      (1 / 2 : ℂ) * Complex.sin x := by
    linear_combination (two_mul_tsum_neg_one_pow_mul_besselJ_two_mul_add_one_eq_sin x) / 2
  exact heq ▸ hsum.hasSum

/-- Folded half-infinite odd-order alternating complex Bessel series `tsum`:
`∑' ν : ℕ, (-1)^ν J_{2 ν + 1}(x) = (1 / 2) sin x`. -/
theorem tsum_neg_one_pow_mul_besselJ_two_mul_add_one_nat (x : ℂ) :
    (∑' ν : ℕ, (-1 : ℂ) ^ ν * Complex.besselJ (2 * ν + 1) x) = (1 / 2 : ℂ) * Complex.sin x :=
  (hasSum_neg_one_pow_mul_besselJ_two_mul_add_one_nat x).tsum_eq

/-- Folded half-infinite odd-order alternating real Bessel series:
`∑_{ν = 0}^∞ (-1)^ν J_{2 ν + 1}(x) = (1 / 2) sin x`. -/
theorem hasSum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat (x : ℝ) :
    HasSum (fun ν : ℕ ↦ (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) x)
      ((1 / 2 : ℝ) * Real.sin x) := by
  have hc := Complex.hasSum_re (hasSum_neg_one_pow_mul_besselJ_two_mul_add_one_nat (x : ℂ))
  have hrhs : ((1 / 2 : ℂ) * Complex.sin (x : ℂ)).re = (1 / 2 : ℝ) * Real.sin x := by
    rw [← Complex.ofReal_sin, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs] at hc
  refine hc.congr_fun fun ν ↦ ?_
  have h1 := Real.ofReal_besselJ_intCast (2 * ν + 1 : ℤ) x
  push_cast at h1
  rw [← h1]
  norm_cast

/-- Folded half-infinite odd-order alternating real Bessel series `tsum`:
`∑' ν : ℕ, (-1)^ν J_{2 ν + 1}(x) = (1 / 2) sin x`. -/
theorem tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat (x : ℝ) :
    (∑' ν : ℕ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) x) = (1 / 2 : ℝ) * Real.sin x :=
  (hasSum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat x).tsum_eq

/-- Folded half-infinite odd-order alternating real Bessel series identity:
`2 ∑' ν : ℕ, (-1)^ν J_{2 ν + 1}(x) = sin x`. -/
theorem two_mul_tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_eq_sin (x : ℝ) :
    2 * (∑' ν : ℕ, (-1 : ℝ) ^ ν * Real.besselJ (2 * ν + 1) x) = Real.sin x := by
  rw [tsum_neg_one_pow_mul_real_besselJ_two_mul_add_one_nat]
  ring

end Papers.arxiv_2211_01148

end
