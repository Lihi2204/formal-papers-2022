module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2210_02280.MockThetaPhi
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Mehler

/-!
# Zwegers's Correction Functions $E$, $P$, $Q$, $R$, and $\Phi_{\rm add}$ (Section 5)

This module formalizes Section 5 of Minoru Wakimoto, *Mock theta functions and indefinite modular
forms II* (`arXiv:2210.02280v1`):

- **Error function & Zwegers $R_{j,m}$**: definitions of `zwegersE`, `zwegersP`, `zwegersQ`, and
  `zwegersR`, Komatsu Gaussian tail estimate proving $j$- and $n$-summability on $\mathbb{H}$, and
  the decomposition $R_{j,m} = P_{j,m} + Q_{j,m}$.
- **Lemma 5.1**: symmetry/antisymmetry of $P_{j,m}$ and paired
  evaluation of $Q_{j,m}$ at $z = a\tau + b$ (with $a \ge 0$ in part 2).
- **Lemma 5.2**: finite $q$-polynomial formulas for
  $R_{j,m}(\tau, a\tau+b) + R_{2m-j,m}(\tau, a\tau+b)$ and $R_{0,m}(\tau, a\tau+b)$ ($a \ge 0$).
- **Zwegers correction $\Phi_{\rm add}^{[m,0]\,\ast}$**, **Proposition 5.1**, and **Lemma 5.3**.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 5,
lines 1915--2323.

## Formalization Notes

Lemma 5.1 (part 2), Lemma 5.2, and Proposition 5.1 state $a \in \frac12\mathbb{Z}$ without
$a \ge 0$; for negative $a$ (e.g., $a = -\frac12$ in Lemma 5.2(1) / Proposition 5.1 or $a = -1$
in Lemma 5.1(2) / Lemma 5.2(2)) the finite sums over $0 \le k \le 2a$ are empty whereas the left
sides are nonzero. See `Papers/arxiv_2210_02280/Errata2.lean`.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Zwegers error function $E(x)$ and Gaussian tail bound -/

/-- Zwegers's normalized error function $E(x) = \mathrm{erf}(\sqrt{\pi}\,x)$. -/
noncomputable def zwegersE (x : ℝ) : ℝ :=
  TauCeti.Real.erf (Real.sqrt Real.pi * x)

theorem zwegersE_def (x : ℝ) : zwegersE x = TauCeti.Real.erf (Real.sqrt Real.pi * x) := by
  rfl

@[simp]
theorem zwegersE_neg (x : ℝ) : zwegersE (-x) = -zwegersE x := by
  simp only [zwegersE_def, mul_neg, TauCeti.Real.erf_neg]

@[simp]
theorem zwegersE_zero : zwegersE 0 = 0 := by
  simp only [zwegersE_def, mul_zero, TauCeti.Real.erf_zero]

/-- Komatsu Gaussian tail estimate: $|\mathrm{sgn}(x) - E(x)| \le e^{-\pi x^2}$ for all
$x \in \mathbb{R}$, matching Zwegers's conventions with $\mathrm{sgn}(0) = 0$. -/
theorem abs_sign_sub_zwegersE_le (x : ℝ) :
    |Real.sign x - zwegersE x| ≤ Real.exp (-Real.pi * x ^ 2) := by
  have helper : ∀ {u : ℝ}, 0 < u →
      |Real.sign u - zwegersE u| ≤ Real.exp (-Real.pi * u ^ 2) := by
    intro u hu
    rw [Real.sign_of_pos hu, zwegersE_def, ← TauCeti.Real.erfc_def]
    have hy_pos : 0 < Real.sqrt Real.pi * u := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hu
    have hpos : 0 < TauCeti.Real.erfc (Real.sqrt Real.pi * u) := TauCeti.Real.erfc_pos _
    rw [abs_of_pos hpos]
    have hkom := TauCeti.Real.erfc_le_komatsu hy_pos.le
    have hden_ge : 2 ≤ Real.sqrt Real.pi *
        (Real.sqrt Real.pi * u + Real.sqrt ((Real.sqrt Real.pi * u) ^ 2 + 4 / Real.pi)) := by
      have hsq : 2 / Real.sqrt Real.pi ≤
          Real.sqrt Real.pi * u + Real.sqrt ((Real.sqrt Real.pi * u) ^ 2 + 4 / Real.pi) := by
        have hsqrt : 2 / Real.sqrt Real.pi = Real.sqrt (4 / Real.pi) := by
          rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by positivity)]
        rw [hsqrt]
        have hle : Real.sqrt (4 / Real.pi) ≤
            Real.sqrt ((Real.sqrt Real.pi * u) ^ 2 + 4 / Real.pi) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        linarith
      calc
        2 = Real.sqrt Real.pi * (2 / Real.sqrt Real.pi) := by
            field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    have hfac_le : 2 / (Real.sqrt Real.pi *
        (Real.sqrt Real.pi * u + Real.sqrt ((Real.sqrt Real.pi * u) ^ 2 + 4 / Real.pi))) ≤ 1 :=
      (div_le_one (by positivity)).mpr hden_ge
    have hexp_eq : -((Real.sqrt Real.pi * u) ^ 2) = -Real.pi * u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    calc
      TauCeti.Real.erfc (Real.sqrt Real.pi * u)
        ≤ 2 / (Real.sqrt Real.pi *
            (Real.sqrt Real.pi * u + Real.sqrt ((Real.sqrt Real.pi * u) ^ 2 + 4 / Real.pi))) *
            Real.exp (-((Real.sqrt Real.pi * u) ^ 2)) := hkom
      _ ≤ 1 * Real.exp (-((Real.sqrt Real.pi * u) ^ 2)) :=
          mul_le_mul_of_nonneg_right hfac_le (Real.exp_pos _).le
      _ = Real.exp (-Real.pi * u ^ 2) := by rw [one_mul, hexp_eq]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := helper (neg_pos.mpr hx)
    rw [Real.sign_neg, zwegersE_neg, neg_sq] at h
    rw [show -Real.sign x - -zwegersE x = -(Real.sign x - zwegersE x) by ring, abs_neg] at h
    exact h
  · simp
  · exact helper hx

/-! ### Zwegers series $P_{j,m}$, $Q_{j,m}$, and $R_{j,m}$ -/

/-- The $n$-th term of Zwegers's non-holomorphic part $P_{j,m}(\tau, u)$ (`(4.1a)` in
`[W2022c]`). -/
noncomputable def zwegersPTerm (j m : ℝ) (τ u : ℂ) (n : ℤ) : ℂ :=
  ((Real.sign (n + j / (2 * m) - u.im / τ.im) -
      zwegersE ((n + j / (2 * m) - u.im / τ.im) * Real.sqrt (4 * m * τ.im)) : ℝ) : ℂ) *
    cexp (-2 * π * I * τ * m * (n + j / (2 * m)) ^ 2 + 4 * π * I * m * (n + j / (2 * m)) * u)

@[simp]
theorem zwegersPTerm_def (j m : ℝ) (τ u : ℂ) (n : ℤ) :
    zwegersPTerm j m τ u n =
      ((Real.sign (n + j / (2 * m) - u.im / τ.im) -
          zwegersE ((n + j / (2 * m) - u.im / τ.im) * Real.sqrt (4 * m * τ.im)) : ℝ) : ℂ) *
        cexp (-2 * π * I * τ * m * (n + j / (2 * m)) ^ 2 +
          4 * π * I * m * (n + j / (2 * m)) * u) := by
  rfl

/-- Zwegers's non-holomorphic part $P_{j,m}(\tau, u)$. -/
noncomputable def zwegersP (j m : ℝ) (τ u : ℂ) : ℂ :=
  ∑' n : ℤ, zwegersPTerm j m τ u n

theorem zwegersP_def (j m : ℝ) (τ u : ℂ) :
    zwegersP j m τ u = ∑' n : ℤ, zwegersPTerm j m τ u n := by
  rfl

/-- The $n$-th term of Zwegers's holomorphic difference part $Q_{j,m}(\tau, u)$ (`(4.1b)` in
`[W2022c]`). -/
noncomputable def zwegersQTerm (j m : ℝ) (τ u : ℂ) (n : ℤ) : ℂ :=
  ((Real.sign ((n : ℝ) + 1 / 2) - Real.sign (n + j / (2 * m) - u.im / τ.im) : ℝ) : ℂ) *
    cexp (-2 * π * I * τ * m * (n + j / (2 * m)) ^ 2 + 4 * π * I * m * (n + j / (2 * m)) * u)

@[simp]
theorem zwegersQTerm_def (j m : ℝ) (τ u : ℂ) (n : ℤ) :
    zwegersQTerm j m τ u n =
      ((Real.sign ((n : ℝ) + 1 / 2) - Real.sign (n + j / (2 * m) - u.im / τ.im) : ℝ) : ℂ) *
        cexp (-2 * π * I * τ * m * (n + j / (2 * m)) ^ 2 +
          4 * π * I * m * (n + j / (2 * m)) * u) := by
  rfl

/-- Zwegers's holomorphic difference part $Q_{j,m}(\tau, u)$. -/
noncomputable def zwegersQ (j m : ℝ) (τ u : ℂ) : ℂ :=
  ∑' n : ℤ, zwegersQTerm j m τ u n

theorem zwegersQ_def (j m : ℝ) (τ u : ℂ) :
    zwegersQ j m τ u = ∑' n : ℤ, zwegersQTerm j m τ u n := by
  rfl

/-- The $n$-th term of Zwegers's $R_{j,m}(\tau, u)$ (`P_{j,m} + Q_{j,m}`). -/
noncomputable def zwegersRTerm (j m : ℝ) (τ u : ℂ) (n : ℤ) : ℂ :=
  ((Real.sign ((n : ℝ) + 1 / 2) -
      zwegersE ((n + j / (2 * m) - u.im / τ.im) * Real.sqrt (4 * m * τ.im)) : ℝ) : ℂ) *
    cexp (-2 * π * I * τ * m * (n + j / (2 * m)) ^ 2 + 4 * π * I * m * (n + j / (2 * m)) * u)

@[simp]
theorem zwegersRTerm_def (j m : ℝ) (τ u : ℂ) (n : ℤ) :
    zwegersRTerm j m τ u n =
      ((Real.sign ((n : ℝ) + 1 / 2) -
          zwegersE ((n + j / (2 * m) - u.im / τ.im) * Real.sqrt (4 * m * τ.im)) : ℝ) : ℂ) *
        cexp (-2 * π * I * τ * m * (n + j / (2 * m)) ^ 2 +
          4 * π * I * m * (n + j / (2 * m)) * u) := by
  rfl

/-- Zwegers's completion series $R_{j,m}(\tau, u)$. -/
noncomputable def zwegersR (j m : ℝ) (τ u : ℂ) : ℂ :=
  ∑' n : ℤ, zwegersRTerm j m τ u n

theorem zwegersR_def (j m : ℝ) (τ u : ℂ) :
    zwegersR j m τ u = ∑' n : ℤ, zwegersRTerm j m τ u n := by
  rfl

theorem zwegersRTerm_eq_P_add_Q (j m : ℝ) (τ u : ℂ) (n : ℤ) :
    zwegersRTerm j m τ u n = zwegersPTerm j m τ u n + zwegersQTerm j m τ u n := by
  simp only [zwegersRTerm_def, zwegersPTerm_def, zwegersQTerm_def, ← add_mul, ← Complex.ofReal_add]
  congr 2
  ring

/-! ### Summability and $R = P + Q$ -/

private lemma zwegers_exp_re (y m : ℝ) (τ u : ℂ) :
    (-2 * π * I * τ * m * (y : ℂ) ^ 2 + 4 * π * I * m * y * u).re =
      2 * π * τ.im * m * y ^ 2 - 4 * π * m * y * u.im := by
  have h1 : (-2 * π * I * τ * (m : ℂ) * (y : ℂ) ^ 2).re = 2 * π * τ.im * m * y ^ 2 := by
    rw [show -2 * π * I * τ * (m : ℂ) * (y : ℂ) ^ 2 =
        ((-2 * π * m * y ^ 2 : ℝ) : ℂ) * τ * I by push_cast; ring,
      Complex.mul_I_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  have h2 : (4 * π * I * (m : ℂ) * y * u).re = -4 * π * m * y * u.im := by
    rw [show 4 * π * I * (m : ℂ) * y * u = ((4 * π * m * y : ℝ) : ℂ) * u * I by push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul]
    ring
  rw [Complex.add_re, h1, h2]; ring

theorem norm_zwegersPTerm_le (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ)
    (n : ℤ) :
    ‖zwegersPTerm j m τ u n‖ ≤
      Real.exp (-2 * Real.pi * m * τ.im * (n + j / (2 * m) - u.im / τ.im) ^ 2) := by
  have hre := zwegers_exp_re ((n : ℝ) + j / (2 * m)) m τ u
  push_cast at hre
  rw [zwegersPTerm_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
  set x : ℝ := (n : ℝ) + j / (2 * m) - u.im / τ.im
  have htail := abs_sign_sub_zwegersE_le (x * Real.sqrt (4 * m * τ.im))
  have hsgn : Real.sign (x * Real.sqrt (4 * m * τ.im)) = Real.sign x := by
    rcases lt_trichotomy x 0 with h | h | h
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h (by positivity)), Real.sign_of_neg h]
    · simp [h]
    · rw [Real.sign_of_pos (mul_pos h (by positivity)), Real.sign_of_pos h]
  have hpi : -Real.pi * (x * Real.sqrt (4 * m * τ.im)) ^ 2 = -4 * Real.pi * m * τ.im * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsgn, hpi] at htail
  have hcomb : -4 * Real.pi * m * τ.im * x ^ 2 +
      (2 * Real.pi * τ.im * m * ((n : ℝ) + j / (2 * m)) ^ 2 -
        4 * Real.pi * m * ((n : ℝ) + j / (2 * m)) * u.im) =
      -2 * Real.pi * m * τ.im * x ^ 2 - 2 * Real.pi * m * (u.im ^ 2 / τ.im) := by
    dsimp only [x]
    field_simp [hτ.ne']
    ring
  have hle_exp : Real.exp (-4 * Real.pi * m * τ.im * x ^ 2) *
      Real.exp (2 * Real.pi * τ.im * m * ((n : ℝ) + j / (2 * m)) ^ 2 -
        4 * Real.pi * m * ((n : ℝ) + j / (2 * m)) * u.im) ≤
      Real.exp (-2 * Real.pi * m * τ.im * x ^ 2) := by
    rw [← Real.exp_add, hcomb, Real.exp_le_exp]
    have hnonneg : 0 ≤ 2 * Real.pi * m * (u.im ^ 2 / τ.im) := by positivity
    linarith
  exact (mul_le_mul_of_nonneg_right htail (Real.exp_pos _).le).trans hle_exp

theorem summable_zwegersPTerm (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    Summable fun n : ℤ ↦ zwegersPTerm j m τ u n := by
  have hquad := (summable_exp_neg_quad_lin (by positivity : 0 < 2 * Real.pi * m * τ.im)
    (-4 * Real.pi * m * τ.im * (j / (2 * m) - u.im / τ.im))).mul_left
    (Real.exp (-2 * Real.pi * m * τ.im * (j / (2 * m) - u.im / τ.im) ^ 2))
  refine .of_norm_bounded hquad fun n ↦ ?_
  refine (norm_zwegersPTerm_le j hm hτ u n).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem finite_support_zwegersQTerm (j m : ℝ) (τ u : ℂ) :
    (Function.support fun n : ℤ ↦ zwegersQTerm j m τ u n).Finite := by
  let C : ℝ := |j / (2 * m) - u.im / τ.im| + 1
  refine (Set.Finite.subset (Set.finite_Icc (⌈-C⌉ : ℤ) ⌊C⌋)) fun n hn ↦ ?_
  rw [Function.mem_support, zwegersQTerm_def, mul_ne_zero_iff] at hn
  have hne : Real.sign ((n : ℝ) + 1 / 2) ≠ Real.sign (n + j / (2 * m) - u.im / τ.im) := by
    intro heq
    apply hn.1
    rw [heq, sub_self, Complex.ofReal_zero]
  have h1 : -C ≤ (n : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hlt' : (n : ℝ) + 1 / 2 < 0 := by
      have : 0 ≤ |j / (2 * m) - u.im / τ.im| := abs_nonneg _
      dsimp only [C] at hlt
      linarith
    have hlt2 : (n : ℝ) + j / (2 * m) - u.im / τ.im < 0 := by
      have := le_abs_self (j / (2 * m) - u.im / τ.im)
      dsimp only [C] at hlt
      linarith
    rw [Real.sign_of_neg hlt', Real.sign_of_neg hlt2] at hne
    exact hne rfl
  have h2 : (n : ℝ) ≤ C := by
    by_contra hgt
    push Not at hgt
    have hgt' : 0 < (n : ℝ) + 1 / 2 := by
      have : 0 ≤ |j / (2 * m) - u.im / τ.im| := abs_nonneg _
      dsimp only [C] at hgt
      linarith
    have hgt2 : 0 < (n : ℝ) + j / (2 * m) - u.im / τ.im := by
      have := neg_abs_le (j / (2 * m) - u.im / τ.im)
      dsimp only [C] at hgt
      linarith
    rw [Real.sign_of_pos hgt', Real.sign_of_pos hgt2] at hne
    exact hne rfl
  exact ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩

theorem summable_zwegersQTerm (j m : ℝ) (τ u : ℂ) :
    Summable fun n : ℤ ↦ zwegersQTerm j m τ u n :=
  summable_of_hasFiniteSupport (finite_support_zwegersQTerm j m τ u)

theorem summable_zwegersRTerm (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    Summable fun n : ℤ ↦ zwegersRTerm j m τ u n :=
  ((summable_zwegersPTerm j hm hτ u).add (summable_zwegersQTerm j m τ u)).congr
    fun n ↦ (zwegersRTerm_eq_P_add_Q j m τ u n).symm

theorem zwegersR_eq_P_add_Q (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    zwegersR j m τ u = zwegersP j m τ u + zwegersQ j m τ u := by
  rw [zwegersR_def, zwegersP_def, zwegersQ_def,
    ← (summable_zwegersPTerm j hm hτ u).tsum_add (summable_zwegersQTerm j m τ u)]
  exact tsum_congr (zwegersRTerm_eq_P_add_Q j m τ u)

/-! ### Lemma 5.1 -/

private lemma zwegers_pair_exp_eq {m : ℝ} (hm : m ≠ 0) (j a : ℝ) {b : ℝ}
    (h4mb : ∃ r : ℤ, (r : ℝ) = 4 * m * b) (τ : ℂ) {n n' : ℤ} (hsum : (n : ℝ) + n' = 2 * a) :
    cexp (-2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
        4 * π * I * m * (n + j / (2 * m)) * (a * τ + b)) =
      cexp (4 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
        cexp (-2 * π * I * τ * m * ((n' : ℂ) + (-j) / (2 * m)) ^ 2 +
          4 * π * I * m * (n' + (-j) / (2 * m)) * (a * τ + b)) := by
  obtain ⟨r, hr⟩ := h4mb
  rw [← Complex.exp_add, ← Complex.exp_add]
  have hn' : (n' : ℂ) = 2 * (a : ℂ) - (n : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) hsum
    push_cast at h
    linear_combination h
  have hr' : 4 * (m : ℂ) * (b : ℂ) = (r : ℂ) := by exact_mod_cast hr.symm
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(r * n'), ?_⟩
  push_cast
  rw [hn', ← hr']
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  field_simp [hm']
  ring

private lemma zwegers_u_im_div {τ : ℂ} (hτ : 0 < τ.im) (a b : ℝ) :
    ((a : ℂ) * τ + (b : ℂ)).im / τ.im = a := by
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero,
    mul_div_cancel_right₀ _ hτ.ne']

/-- **Lemma 5.1, part 1**: for $m > 0$, $a \in \frac12\mathbb{Z}$,
and $4mb \in \mathbb{Z}$, $P_{j,m}(\tau, a\tau+b) + e^{4\pi i j b} e^{8\pi i m a b}
P_{-j,m}(\tau, a\tau+b) = 0$. -/
theorem lemma_5_1_part1 {m : ℝ} (hm : 0 < m) (j : ℝ) {a : ℝ} (ha : ∃ K : ℤ, (K : ℝ) = 2 * a)
    {b : ℝ} (h4mb : ∃ r : ℤ, (r : ℝ) = 4 * m * b) {τ : ℂ} (hτ : 0 < τ.im) :
    zwegersP j m τ (a * τ + b) +
        cexp (4 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
          zwegersP (-j) m τ (a * τ + b) = 0 := by
  obtain ⟨K, hK⟩ := ha
  have hu : ((a : ℂ) * τ + (b : ℂ)).im / τ.im = a := zwegers_u_im_div hτ a b
  have hs1 := summable_zwegersPTerm j hm hτ (a * τ + b)
  have hs2 := summable_zwegersPTerm (-j) hm hτ (a * τ + b)
  have hshift : zwegersP (-j) m τ (a * τ + b) =
      ∑' n : ℤ, zwegersPTerm (-j) m τ (a * τ + b) (K - n) := by
    rw [zwegersP_def]
    exact (Equiv.subLeft K).tsum_eq (fun k ↦ zwegersPTerm (-j) m τ (a * τ + b) k) |>.symm
  have hs2' : Summable fun n : ℤ ↦
      cexp (4 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
        zwegersPTerm (-j) m τ (a * τ + b) (K - n) :=
    ((Equiv.subLeft K).summable_iff.mpr hs2).mul_left _
  rw [hshift, ← tsum_mul_left, zwegersP_def, ← hs1.tsum_add hs2', tsum_congr fun n ↦ ?_, tsum_zero]
  have hsum : (n : ℝ) + ((K - n : ℤ) : ℝ) = 2 * a := by push_cast; rw [hK]; ring
  have hx : ((n : ℝ) + j / (2 * m) - a) = -(((K - n : ℤ) : ℝ) + (-j) / (2 * m) - a) := by
    push_cast; rw [hK, neg_div]; ring
  have hexp := zwegers_pair_exp_eq hm.ne' j a h4mb τ hsum
  simp only [zwegersPTerm_def, hu]
  have hsgnE :
      ((Real.sign ((n : ℝ) + j / (2 * m) - a) -
          zwegersE (((n : ℝ) + j / (2 * m) - a) * Real.sqrt (4 * m * τ.im)) : ℝ) : ℂ) =
        -((Real.sign (((K - n : ℤ) : ℝ) + (-j) / (2 * m) - a) -
            zwegersE ((((K - n : ℤ) : ℝ) + (-j) / (2 * m) - a) *
              Real.sqrt (4 * m * τ.im)) : ℝ) : ℂ) := by
    rw [hx, neg_mul, Real.sign_neg, zwegersE_neg]
    push_cast
    ring
  push_cast at hexp hsgnE ⊢
  rw [hsgnE, hexp]
  ring

private lemma zwegersQ_term_pair {m : ℝ} (hm : m ≠ 0) (j : ℝ) (K : ℕ) {a b : ℝ}
    (ha : (K : ℝ) = 2 * a) (h4mb : ∃ r : ℤ, (r : ℝ) = 4 * m * b) {τ : ℂ} (hτ : 0 < τ.im)
    (n : ℤ) :
    zwegersQTerm j m τ (a * τ + b) n +
        cexp (4 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
          zwegersQTerm (-j) m τ (a * τ + b) ((K : ℤ) - n) =
      if 0 ≤ n ∧ n ≤ K then
        2 * cexp (-2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
          4 * π * I * m * (n + j / (2 * m)) * (a * τ + b))
      else 0 := by
  have hu : ((a : ℂ) * τ + (b : ℂ)).im / τ.im = a := zwegers_u_im_div hτ a b
  have hsum : (n : ℝ) + (((K : ℤ) - n : ℤ) : ℝ) = 2 * a := by push_cast; rw [ha]; ring
  have hexp := zwegers_pair_exp_eq hm j a h4mb τ hsum
  have hx : ((n : ℝ) + j / (2 * m) - a) = -((((K : ℤ) - n : ℤ) : ℝ) + (-j) / (2 * m) - a) := by
    push_cast; rw [ha, neg_div]; ring
  have hsgn :
      (Real.sign ((n : ℝ) + 1 / 2) - Real.sign ((n : ℝ) + j / (2 * m) - a)) +
        (Real.sign ((((K : ℤ) - n : ℤ) : ℝ) + 1 / 2) -
          Real.sign ((((K : ℤ) - n : ℤ) : ℝ) + (-j) / (2 * m) - a)) =
      Real.sign ((n : ℝ) + 1 / 2) + Real.sign ((((K : ℤ) - n : ℤ) : ℝ) + 1 / 2) := by
    rw [hx, Real.sign_neg]; ring
  have hsgnC := congrArg ((↑) : ℝ → ℂ) hsgn
  simp only [zwegersQTerm_def, hu]
  push_cast at hexp hsgnC ⊢
  rw [← mul_assoc (cexp _ * cexp _), mul_comm (cexp _ * cexp _) _, mul_assoc _ (cexp _ * cexp _),
    ← hexp, ← add_mul, hsgnC]
  split_ifs with h
  · have h1 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by
      have : (0 : ℝ) ≤ n := by exact_mod_cast h.1
      linarith
    have h2 : (0 : ℝ) < (K : ℝ) - (n : ℝ) + 1 / 2 := by
      have : (n : ℝ) ≤ K := by exact_mod_cast h.2
      linarith
    rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
    norm_num
  · by_cases h0 : 0 ≤ n
    · have hk : (K : ℤ) < n := by omega
      have h1 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by
        have : (0 : ℝ) ≤ n := by exact_mod_cast h0
        linarith
      have h2 : (K : ℝ) - (n : ℝ) + 1 / 2 < 0 := by
        have : (K : ℝ) + 1 ≤ n := by exact_mod_cast hk
        linarith
      rw [Real.sign_of_pos h1, Real.sign_of_neg h2]
      norm_num
    · have hn0 : n ≤ -1 := by omega
      have h1 : (n : ℝ) + 1 / 2 < 0 := by
        have : (n : ℝ) ≤ -1 := by exact_mod_cast hn0
        linarith
      have h2 : (0 : ℝ) < (K : ℝ) - (n : ℝ) + 1 / 2 := by
        have : (n : ℝ) ≤ -1 := by exact_mod_cast hn0
        have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        linarith
      rw [Real.sign_of_neg h1, Real.sign_of_pos h2]
      norm_num

/-- **Lemma 5.1, part 2** (`\label{m1:lemma:2022-921b}`, repaired with $a \ge 0$): for $m > 0$,
$a = K/2$ with $K \in \mathbb{N}$, and $4mb \in \mathbb{Z}$, $Q_{j,m}(\tau, a\tau+b) +
e^{4\pi i j b} e^{8\pi i m a b} Q_{-j,m}(\tau, a\tau+b)$ equals the finite $q$-sum of
`m1:lemma:2022-921b`. -/
theorem lemma_5_1_part2 {m : ℝ} (hm : 0 < m) (j : ℝ) {K : ℕ} {a b : ℝ}
    (ha : (K : ℝ) = 2 * a) (h4mb : ∃ r : ℤ, (r : ℝ) = 4 * m * b) {τ : ℂ} (hτ : 0 < τ.im) :
    zwegersQ j m τ (a * τ + b) +
        cexp (4 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
          zwegersQ (-j) m τ (a * τ + b) =
      cexp (2 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
          (∑ k ∈ Finset.range (K + 1),
            cexp (4 * π * I * m * b * k) *
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * a - k)) * (j - 2 * m * k)))) +
        cexp (2 * π * I * j * b) *
          (∑ k ∈ Finset.range (K + 1),
            cexp (4 * π * I * m * b * k) *
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j - 2 * m * (2 * a - k)) * (j + 2 * m * k)))) := by
  have hs1 := summable_zwegersQTerm j m τ (a * τ + b)
  have hs2 := summable_zwegersQTerm (-j) m τ (a * τ + b)
  have hshift : zwegersQ (-j) m τ (a * τ + b) =
      ∑' n : ℤ, zwegersQTerm (-j) m τ (a * τ + b) ((K : ℤ) - n) := by
    rw [zwegersQ_def]
    exact (Equiv.subLeft (K : ℤ)).tsum_eq (fun k ↦ zwegersQTerm (-j) m τ (a * τ + b) k) |>.symm
  have hs2' : Summable fun n : ℤ ↦
      cexp (4 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
        zwegersQTerm (-j) m τ (a * τ + b) ((K : ℤ) - n) :=
    ((Equiv.subLeft (K : ℤ)).summable_iff.mpr hs2).mul_left _
  rw [hshift, ← tsum_mul_left, zwegersQ_def, ← hs1.tsum_add hs2']
  have htsum : (∑' n : ℤ, (zwegersQTerm j m τ (a * τ + b) n +
      cexp (4 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
        zwegersQTerm (-j) m τ (a * τ + b) ((K : ℤ) - n))) =
      2 * ∑ k ∈ Finset.range (K + 1),
        cexp (-2 * π * I * τ * m * ((k : ℂ) + j / (2 * m)) ^ 2 +
          4 * π * I * m * (k + j / (2 * m)) * (a * τ + b)) := by
    rw [tsum_congr (zwegersQ_term_pair hm.ne' j K ha h4mb hτ),
      tsum_eq_sum (s := (Finset.range (K + 1)).map Nat.castEmbedding)]
    · rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have h1 : (0 : ℤ) ≤ k := by omega
      have h2 : (k : ℤ) ≤ K := by omega
      simp [h1, h2]
    · intro n hn
      simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply] at hn
      rw [ite_eq_right]
      intro ⟨h0, hle⟩
      lift n to ℕ using h0 with k
      exact hn ⟨k, by omega, rfl⟩
  rw [htsum]
  obtain ⟨r, hr⟩ := h4mb
  have hterm1 : ∀ k : ℕ, k ∈ Finset.range (K + 1) →
      cexp (-2 * π * I * τ * m * ((k : ℂ) + j / (2 * m)) ^ 2 +
          4 * π * I * m * (k + j / (2 * m)) * (a * τ + b)) =
        cexp (2 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
          (cexp (4 * π * I * m * b * (K - k : ℕ)) *
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
              (j + 2 * m * (2 * a - ((K - k : ℕ) : ℂ))) * (j - 2 * m * ((K - k : ℕ) : ℂ))))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp hk
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨r * ((k : ℤ) - K), ?_⟩
    have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have haC : (K : ℂ) = 2 * (a : ℂ) := by exact_mod_cast ha
    have hrC : 4 * (m : ℂ) * (b : ℂ) = (r : ℂ) := by exact_mod_cast hr.symm
    rw [Nat.cast_sub hk_le, haC]
    have hdiff :
        -2 * π * I * τ * m * ((k : ℂ) + j / (2 * m)) ^ 2 +
            4 * π * I * m * (k + j / (2 * m)) * (a * τ + b) =
          (2 * π * I * j * b + 8 * π * I * m * a * b +
            (4 * π * I * m * b * (2 * (a : ℂ) - k) +
              2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * a - (2 * a - k))) * (j - 2 * m * (2 * a - k))))) +
            (4 * (m : ℂ) * (b : ℂ)) * ((k : ℂ) - 2 * (a : ℂ)) * (2 * π * I) := by
      field_simp [hm']
      ring
    rw [hdiff, ← haC, hrC]
    push_cast
    ring
  have hterm2 : ∀ k : ℕ, k ∈ Finset.range (K + 1) →
      cexp (-2 * π * I * τ * m * ((k : ℂ) + j / (2 * m)) ^ 2 +
          4 * π * I * m * (k + j / (2 * m)) * (a * τ + b)) =
        cexp (2 * π * I * j * b) *
          (cexp (4 * π * I * m * b * k) *
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
              (j - 2 * m * (2 * a - k)) * (j + 2 * m * k)))) := by
    intro k _
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    field_simp [hm']
    ring
  have hsum1 :
      (∑ k ∈ Finset.range (K + 1),
          cexp (-2 * π * I * τ * m * ((k : ℂ) + j / (2 * m)) ^ 2 +
            4 * π * I * m * (k + j / (2 * m)) * (a * τ + b))) =
        cexp (2 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
          (∑ k ∈ Finset.range (K + 1),
            cexp (4 * π * I * m * b * k) *
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * a - k)) * (j - 2 * m * k)))) := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun k ↦
      cexp (2 * π * I * j * b) * cexp (8 * π * I * m * a * b) *
        (cexp (4 * π * I * m * b * k) *
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j + 2 * m * (2 * a - k)) * (j - 2 * m * k))))) (K + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have : K + 1 - 1 - k = K - k := by omega
    rw [this]
    exact hterm1 k (Finset.mem_range.mpr hk)
  have hsum2 :
      (∑ k ∈ Finset.range (K + 1),
          cexp (-2 * π * I * τ * m * ((k : ℂ) + j / (2 * m)) ^ 2 +
            4 * π * I * m * (k + j / (2 * m)) * (a * τ + b))) =
        cexp (2 * π * I * j * b) *
          (∑ k ∈ Finset.range (K + 1),
            cexp (4 * π * I * m * b * k) *
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j - 2 * m * (2 * a - k)) * (j + 2 * m * k)))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ hterm2 k hk
  rw [two_mul]
  exact congrArg₂ (· + ·) hsum1 hsum2

/-! ### Lemma 5.2 -/

private lemma zwegersR_two_mul_sub {m : ℕ} (hm : 0 < m) (j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    zwegersR (2 * m - j : ℝ) m τ u =
      zwegersR (-j : ℝ) m τ u -
        2 * cexp (-2 * π * I * τ * (m : ℂ) * (-j / (2 * m)) ^ 2 +
          4 * π * I * (m : ℂ) * (-j / (2 * m)) * u) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hs1 := summable_zwegersRTerm (2 * m - j : ℝ) (by positivity : (0 : ℝ) < m) hτ u
  have hs2 := summable_zwegersRTerm (-j : ℝ) (by positivity : (0 : ℝ) < m) hτ u
  have hshift : zwegersR (2 * m - j : ℝ) m τ u =
      ∑' n' : ℤ, zwegersRTerm (2 * m - j : ℝ) m τ u (n' - 1) := by
    rw [zwegersR_def]
    exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun n ↦ zwegersRTerm (2 * m - j : ℝ) m τ u n) |>.symm
  have hs1' : Summable fun n' : ℤ ↦ zwegersRTerm (2 * m - j : ℝ) m τ u (n' - 1) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs1
  let d : ℤ → ℂ := fun n' ↦ if n' = 0 then
    -2 * cexp (-2 * π * I * τ * (m : ℂ) * (-j / (2 * m)) ^ 2 +
      4 * π * I * (m : ℂ) * (-j / (2 * m)) * u) else 0
  have hterm : ∀ n' : ℤ,
      zwegersRTerm (2 * m - j : ℝ) m τ u (n' - 1) = zwegersRTerm (-j : ℝ) m τ u n' + d n' := by
    intro n'
    have hidx : ((n' - 1 : ℤ) : ℝ) + ((2 * (m : ℝ) - j) / (2 * m)) = (n' : ℝ) + (-j) / (2 * m) := by
      push_cast; field_simp [hm0]; ring
    have hidxC : (((n' - 1 : ℤ) : ℂ) + ((2 * (m : ℝ) - j : ℝ) : ℂ) / (2 * m)) =
        (n' : ℂ) + ((-j : ℝ) : ℂ) / (2 * m) := by
      exact_mod_cast hidx
    rw [zwegersRTerm_def, zwegersRTerm_def]
    push_cast at hidx hidxC ⊢
    rw [hidx, hidxC]
    rcases lt_trichotomy n' 0 with hn | rfl | hn
    · have h1 : (n' : ℝ) - 1 + 1 / 2 < 0 := by
        have : (n' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
        linarith
      have h2 : (n' : ℝ) + 1 / 2 < 0 := by
        have : (n' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
        linarith
      simp only [d, hn.ne, ↓reduceIte, add_zero]
      rw [Real.sign_of_neg h1, Real.sign_of_neg h2]
    · simp only [d, ↓reduceIte, Int.cast_zero, zero_sub, zero_add]
      rw [Real.sign_of_neg (by norm_num : (-1 : ℝ) + 1 / 2 < 0),
        Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      push_cast
      ring
    · have h1 : (0 : ℝ) < (n' : ℝ) - 1 + 1 / 2 := by
        have : (1 : ℝ) ≤ n' := by exact_mod_cast hn
        linarith
      have h2 : (0 : ℝ) < (n' : ℝ) + 1 / 2 := by
        have : (1 : ℝ) ≤ n' := by exact_mod_cast hn
        linarith
      simp only [d, hn.ne', ↓reduceIte, add_zero]
      rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
  have hsd : Summable d :=
    (hasSum_ite_eq (0 : ℤ) (-2 * cexp (-2 * π * I * τ * (m : ℂ) * (-j / (2 * m)) ^ 2 +
      4 * π * I * (m : ℂ) * (-j / (2 * m)) * u))).summable
  rw [hshift, tsum_congr hterm, hs2.tsum_add hsd, tsum_ite_eq, zwegersR_def]
  ring

/-- **Lemma 5.2, part 1** (`\label{m1:lemma:2022-921a}`, repaired with $a \ge 0$): for
$m \in \mathbb{N}_+$, $a \in \frac12\mathbb{Z}_{\ge 0}$, $b \in \frac12\mathbb{Z}$, and
$j \in \mathbb{Z}$,
$R_{j,m}(\tau, a\tau+b) + R_{2m-j,m}(\tau, a\tau+b)$ equals the finite $q$-polynomial over
$1 \le k \le 2a$. -/
theorem lemma_5_2_part1 {m : ℕ} (hm : 0 < m) {K : ℕ} {B j : ℤ} {τ : ℂ} (hτ : 0 < τ.im) :
    let a : ℝ := (K : ℝ) / 2
    let b : ℝ := (B : ℝ) / 2
    zwegersR j m τ (a * τ + b) + zwegersR (2 * m - j : ℝ) m τ (a * τ + b) =
      2 * cexp (2 * π * I * j * b) *
        ∑ k ∈ Finset.Icc (1 : ℤ) K,
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j + 2 * m * (2 * a - k)) * (j - 2 * m * k))) := by
  intro a b
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_eq : (K : ℝ) = 2 * a := by dsimp [a]; ring
  have h4mb : ∃ r : ℤ, (r : ℝ) = 4 * m * b := ⟨2 * (m : ℤ) * B, by dsimp [b]; push_cast; ring⟩
  have hP := lemma_5_1_part1 hm_pos (j : ℝ) ⟨K, ha_eq⟩ h4mb hτ
  have hQ := lemma_5_1_part2 hm_pos (j : ℝ) ha_eq h4mb hτ
  have h4jb : cexp (4 * π * I * j * b) = 1 := by
    rw [show 4 * π * I * (j : ℂ) * (b : ℂ) = ((j * B : ℤ) : ℂ) * (2 * π * I) by
      dsimp [b]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have h8mab : cexp (8 * π * I * m * a * b) = 1 := by
    rw [show 8 * π * I * (m : ℂ) * a * b = (((m : ℤ) * K * B : ℤ) : ℂ) * (2 * π * I) by
      dsimp [a, b]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have h4mbk : ∀ k : ℕ, cexp (4 * π * I * m * b * k) = 1 := by
    intro k
    rw [show 4 * π * I * (m : ℂ) * b * k = (((m : ℤ) * B * k : ℤ) : ℂ) * (2 * π * I) by
      dsimp [b]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have hneg2jb : cexp (2 * π * I * j * b) = cexp (-2 * π * I * j * b) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨j * B, by dsimp [b]; push_cast; ring⟩
  have hPQ : zwegersR j m τ (a * τ + b) + zwegersR (-j : ℝ) m τ (a * τ + b) =
      cexp (2 * π * I * j * b) *
        (∑ k ∈ Finset.range (K + 1),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j + 2 * m * (2 * a - k)) * (j - 2 * m * k)))) +
      cexp (2 * π * I * j * b) *
        (∑ k ∈ Finset.range (K + 1),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j - 2 * m * (2 * a - k)) * (j + 2 * m * k)))) := by
    rw [zwegersR_eq_P_add_Q j hm_pos hτ, zwegersR_eq_P_add_Q (-j : ℝ) hm_pos hτ]
    push_cast at hP hQ h4jb h8mab h4mbk
    rw [h4jb, h8mab, one_mul, one_mul] at hP hQ
    simp only [h4mbk, one_mul] at hQ
    linear_combination hP + hQ
  rw [zwegersR_two_mul_sub hm j hτ, ← add_sub_assoc, hPQ]
  have hcorr :
      2 * cexp (-2 * π * I * τ * (m : ℂ) * (-j / (2 * m)) ^ 2 +
          4 * π * I * (m : ℂ) * (-j / (2 * m)) * (a * τ + b)) =
        2 * cexp (2 * π * I * j * b) *
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j + 2 * m * (2 * a - (0 : ℕ))) * (j - 2 * m * (0 : ℕ)))) := by
    rw [hneg2jb, mul_assoc (2 : ℂ), ← Complex.exp_add]
    congr 2
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0
    field_simp [hmC]
    ring
  have hsum1 :
      (∑ k ∈ Finset.range (K + 1),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j + 2 * m * (2 * a - k)) * (j - 2 * m * k)))) =
        cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
          (j + 2 * m * (2 * a - (0 : ℕ))) * (j - 2 * m * (0 : ℕ)))) +
        ∑ k ∈ Finset.Icc (1 : ℤ) K,
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j + 2 * m * (2 * a - k)) * (j - 2 * m * k))) := by
    have hsplit : Finset.range (K + 1) = insert 0 (Finset.Ico 1 (K + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hIcc : ∑ k ∈ Finset.Ico 1 (K + 1), cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
          (j + 2 * m * (2 * a - k)) * (j - 2 * m * k))) =
        ∑ k ∈ Finset.Icc (1 : ℤ) K, cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
          (j + 2 * m * (2 * a - k)) * (j - 2 * m * k))) := by
      refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) (fun k hk ↦ ?_) ?_ ?_ (fun k _ ↦ ?_)
      · simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
      · intro k1 _ k2 _ h; exact_mod_cast h
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨k.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · push_cast; rfl
    rw [hsplit, Finset.sum_insert (by simp), hIcc]
  have hsum2 :
      (∑ k ∈ Finset.range (K + 1),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j - 2 * m * (2 * a - k)) * (j + 2 * m * k)))) =
        cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
          (j + 2 * m * (2 * a - (0 : ℕ))) * (j - 2 * m * (0 : ℕ)))) +
        ∑ k ∈ Finset.Icc (1 : ℤ) K,
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
            (j + 2 * m * (2 * a - k)) * (j - 2 * m * k))) := by
    rw [← Finset.sum_range_reflect _ (K + 1)]
    have hcongr : (∑ k ∈ Finset.range (K + 1),
        cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
          (j - 2 * m * (2 * a - ↑(K + 1 - 1 - k))) * (j + 2 * m * ↑(K + 1 - 1 - k))))) =
      ∑ k ∈ Finset.range (K + 1),
        cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
          (j + 2 * m * (2 * a - k)) * (j - 2 * m * k))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hsub : K + 1 - 1 - k = K - k := by omega
      rw [hsub, Nat.cast_sub (Nat.lt_succ_iff.mp hk)]
      congr 2
      have haC : (K : ℂ) = 2 * (a : ℂ) := by exact_mod_cast ha_eq
      rw [haC]; ring
    rw [hcongr, hsum1]
  rw [hsum1, hsum2, hcorr]
  ring

/-- **Lemma 5.2, part 2** (`\label{m1:lemma:2022-921a}`, repaired with $a \ge 0$): for
$m \in \mathbb{N}_+$, $a \in \frac12\mathbb{Z}_{\ge 0}$, and $b \in \frac12\mathbb{Z}$,
$R_{0,m}(\tau, a\tau+b) = \sum_{k=0}^{2a} q^{m k (2a - k)}$. -/
theorem lemma_5_2_part2 {m : ℕ} (hm : 0 < m) {K : ℕ} {B : ℤ} {τ : ℂ} (hτ : 0 < τ.im) :
    let a : ℝ := (K : ℝ) / 2
    let b : ℝ := (B : ℝ) / 2
    zwegersR 0 m τ (a * τ + b) =
      ∑ k ∈ Finset.range (K + 1), cexp (2 * π * I * τ * (m * k * (2 * a - k))) := by
  intro a b
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_eq : (K : ℝ) = 2 * a := by dsimp [a]; ring
  have h4mb : ∃ r : ℤ, (r : ℝ) = 4 * m * b := ⟨2 * (m : ℤ) * B, by dsimp [b]; push_cast; ring⟩
  have hP := lemma_5_1_part1 hm_pos 0 ⟨K, ha_eq⟩ h4mb hτ
  have hQ := lemma_5_1_part2 hm_pos 0 ha_eq h4mb hτ
  have h8mab : cexp (8 * π * I * m * a * b) = 1 := by
    rw [show 8 * π * I * (m : ℂ) * a * b = (((m : ℤ) * K * B : ℤ) : ℂ) * (2 * π * I) by
      dsimp [a, b]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have h4mbk : ∀ k : ℕ, cexp (4 * π * I * m * b * k) = 1 := by
    intro k
    rw [show 4 * π * I * (m : ℂ) * b * k = (((m : ℤ) * B * k : ℤ) : ℂ) * (2 * π * I) by
      dsimp [b]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  push_cast at hP hQ h8mab h4mbk
  simp only [neg_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    h8mab, h4mbk, zero_add, zero_sub] at hP hQ
  have hP0 : zwegersP 0 m τ (a * τ + b) = 0 := by linear_combination (1 / 2 : ℂ) * hP
  have hQ0 : 2 * zwegersQ 0 m τ (a * τ + b) =
      2 * ∑ k ∈ Finset.range (K + 1), cexp (2 * π * I * τ * (m * k * (2 * a - k))) := by
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
    have hsum_eq :
        (∑ k ∈ Finset.range (K + 1),
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (2 * m * (2 * a - k)) * -(2 * m * k)))) +
          ∑ k ∈ Finset.range (K + 1),
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * -(2 * m * (2 * a - k)) * (2 * m * k))) =
          2 * ∑ k ∈ Finset.range (K + 1), cexp (2 * π * I * τ * (m * k * (2 * a - k))) := by
      have h1 : ∀ k ∈ Finset.range (K + 1),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (2 * m * (2 * a - k)) * -(2 * m * k))) =
            cexp (2 * π * I * τ * (m * k * (2 * a - k))) := by
        intro k _; congr 2; field_simp [hmC]; ring
      have h2 : ∀ k ∈ Finset.range (K + 1),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * -(2 * m * (2 * a - k)) * (2 * m * k))) =
            cexp (2 * π * I * τ * (m * k * (2 * a - k))) := by
        intro k _; congr 2; field_simp [hmC]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← two_mul]
    rw [two_mul, hQ, hsum_eq]
  rw [zwegersR_eq_P_add_Q 0 hm_pos hτ, hP0, zero_add]
  linear_combination (1 / 2 : ℂ) * hQ0

/-! ### Zwegers correction $\Phi_{\rm add}^{[m,0]\,\ast}$, Proposition 5.1, and Lemma 5.3 -/

/-- Zwegers's additive correction function $\Phi_{\rm add}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$ for
$m \in \mathbb{N}_+$. -/
noncomputable def phiAdd (m : ℕ) (τ z1 z2 : ℂ) : ℂ :=
  -(1 / 2) * ∑ j ∈ Finset.range (2 * m),
    zwegersR j m τ ((z1 - z2) / 2) * (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2))

theorem phiAdd_def (m : ℕ) (τ z1 z2 : ℂ) :
    phiAdd m τ z1 z2 =
      -(1 / 2) * ∑ j ∈ Finset.range (2 * m),
        zwegersR j m τ ((z1 - z2) / 2) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by
  rfl

/-- **Proposition 5.1** (`\label{m1:prop:2022-921a}`, Eq. `\label{m1:eqn:2022-921a}`, repaired
with $a \ge 0$): explicit formula for $\Phi_{\rm add}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$ when
$z_1 - z_2 = 2a\tau + 2b$ with $a \in \frac12\mathbb{Z}_{\ge 0}$ and $b \in \frac12\mathbb{Z}$. -/
theorem prop_5_1 {m : ℕ} (hm : 0 < m) (K : ℕ) (B : ℤ) {τ z1 z2 : ℂ} (hτ : 0 < τ.im)
    (hz : z1 - z2 = 2 * (((K : ℝ) / 2 : ℝ) : ℂ) * τ + 2 * (((B : ℝ) / 2 : ℝ) : ℂ)) :
    let a : ℝ := (K : ℝ) / 2
    let b : ℝ := (B : ℝ) / 2
    phiAdd m τ z1 z2 =
      -(∑ k ∈ Finset.range (K + 1), cexp (2 * π * I * τ * (m * k * (2 * a - k)))) *
          thetaPlus 0 m τ (z1 + z2) -
        (1 / 2) * ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
          cexp (2 * π * I * j * b) *
            (∑ k ∈ Finset.Icc (1 : ℤ) K,
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * a - k)) * (j - 2 * m * k)))) *
            (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by
  intro a b
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hu : (z1 - z2) / 2 = a * τ + b := by dsimp [a, b]; rw [hz]; push_cast; ring
  have hsplit : Finset.range (2 * m) = insert 0 (Finset.Ico 1 (2 * m)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [phiAdd_def, hu, hsplit, Finset.sum_insert (by simp)]
  have hj0 : zwegersR 0 m τ (a * τ + b) *
      (thetaPlus 0 m τ (z1 + z2) + thetaPlus (-0) m τ (z1 + z2)) =
      2 * (∑ k ∈ Finset.range (K + 1), cexp (2 * π * I * τ * (m * k * (2 * a - k)))) *
        thetaPlus 0 m τ (z1 + z2) := by
    rw [lemma_5_2_part2 hm hτ (K := K) (B := B), neg_zero]
    ring
  have hsum_nat :
      (∑ j ∈ Finset.Ico 1 (2 * m), zwegersR j m τ (a * τ + b) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2))) =
        ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), zwegersR j m τ (a * τ + b) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by
    refine Finset.sum_bij (fun j _ ↦ (j : ℤ)) (fun j hj ↦ ?_) ?_ ?_ ?_
    · simp only [Finset.mem_Ico, Finset.mem_Ioo] at hj ⊢; omega
    · intro x _ y _ h; exact_mod_cast h
    · intro j hj; simp only [Finset.mem_Ioo] at hj
      exact ⟨j.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; push_cast; rfl
  have href :
      (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), zwegersR (2 * m - j : ℝ) m τ (a * τ + b) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2))) =
        ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), zwegersR j m τ (a * τ + b) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by
    refine Finset.sum_bij (fun j _ ↦ 2 * (m : ℤ) - j) (fun j hj ↦ ?_) ?_ ?_ ?_
    · simp only [Finset.mem_Ioo] at hj ⊢; omega
    · intro x _ y _ h; omega
    · intro j hj; simp only [Finset.mem_Ioo] at hj
      exact ⟨2 * (m : ℤ) - j, by simp only [Finset.mem_Ioo]; omega, by omega⟩
    · intro j _
      have hth1 : thetaPlus (2 * (m : ℝ) - j) m τ (z1 + z2) =
          thetaPlus (-j : ℝ) m τ (z1 + z2) := by
        rw [show 2 * (m : ℝ) - j = (-j : ℝ) + 2 * (1 : ℤ) * m by ring,
          thetaPlus_shift_index (-j : ℝ) hm0 1 τ (z1 + z2)]
      have hth2 : thetaPlus (-(2 * (m : ℝ) - j)) m τ (z1 + z2) =
          thetaPlus (j : ℝ) m τ (z1 + z2) := by
        rw [show -(2 * (m : ℝ) - j) = (j : ℝ) + 2 * (-1 : ℤ) * m by ring,
          thetaPlus_shift_index (j : ℝ) hm0 (-1) τ (z1 + z2)]
      push_cast
      rw [hth1, hth2, add_comm (thetaPlus (-j : ℝ) _ _ _)]
  have hcomb :
      (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), zwegersR j m τ (a * τ + b) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2))) =
        ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
          cexp (2 * π * I * j * b) *
            (∑ k ∈ Finset.Icc (1 : ℤ) K,
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * a - k)) * (j - 2 * m * k)))) *
            (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by
    have h2 : 2 * ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), zwegersR j m τ (a * τ + b) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) =
        2 * ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
          cexp (2 * π * I * j * b) *
            (∑ k ∈ Finset.Icc (1 : ℤ) K,
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * a - k)) * (j - 2 * m * k)))) *
            (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by
      calc
        2 * ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), zwegersR j m τ (a * τ + b) *
            (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2))
          = (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), zwegersR j m τ (a * τ + b) *
              (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2))) +
            (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), zwegersR (2 * m - j : ℝ) m τ (a * τ + b) *
              (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2))) := by
              rw [href, two_mul]
        _ = ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
              (zwegersR j m τ (a * τ + b) + zwegersR (2 * m - j : ℝ) m τ (a * τ + b)) *
                (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 2 * _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [lemma_5_2_part1 hm hτ (K := K) (B := B) (j := j)]
              ring
    linear_combination (1 / 2 : ℂ) * h2
  simp only [Nat.cast_zero] at hj0 ⊢
  rw [hj0, hsum_nat, hcomb]
  ring

/-- **Lemma 5.3, part 1**: evaluation of
$\Phi_{\rm add}^{[m,0]\,\ast}\bigl(\tau, \frac{z}{2}+\frac{\tau}{2}-\frac12,
\frac{z}{2}-\frac{\tau}{2}+\frac12, 0\bigr)$. -/
theorem lemma_5_3_part1 {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    phiAdd m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) =
      -∑ j ∈ Finset.Icc (0 : ℤ) (2 * m), (-1 : ℂ) ^ j *
        cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z := by
  let z1 : ℂ := z / 2 + τ / 2 - 1 / 2
  let z2 : ℂ := z / 2 - τ / 2 + 1 / 2
  have hzs : z1 + z2 = z := by dsimp [z1, z2]; ring
  have hzd : z1 - z2 = 2 * (((1 : ℕ) / 2 : ℝ) : ℂ) * τ + 2 * (((-1 : ℤ) / 2 : ℝ) : ℂ) := by
    dsimp [z1, z2]; push_cast; ring
  have hp := prop_5_1 hm 1 (-1) hτ hzd
  rw [hzs] at hp
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : (∑ k ∈ Finset.range (1 + 1), cexp (2 * π * I * τ *
      ((m : ℂ) * k * (2 * ((1 : ℕ) / 2 : ℝ) - k)))) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; norm_num
  have h2 :
      (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
          cexp (2 * π * I * j * ((-1 : ℤ) / 2 : ℝ)) *
            (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * ((1 : ℕ) / 2 : ℝ) - k)) * (j - 2 * m * k)))) *
            (thetaPlus j m τ z + thetaPlus (-j) m τ z)) =
        2 * ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), (-1 : ℂ) ^ j *
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z := by
    have hs_pos :
        (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
            cexp (2 * π * I * j * ((-1 : ℤ) / 2 : ℝ)) *
              (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
                cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                  (j + 2 * m * (2 * ((1 : ℕ) / 2 : ℝ) - k)) * (j - 2 * m * k)))) *
              thetaPlus j m τ z) =
          ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), (-1 : ℂ) ^ j *
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he : cexp (2 * π * I * j * ((-1 : ℤ) / 2 : ℝ)) = (-1 : ℂ) ^ j := by
        rw [show 2 * π * I * (j : ℂ) * ((((-1 : ℤ) / 2 : ℝ) : ℂ)) = (-j : ℤ) * (π * I) by
          push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow,
          inv_neg, inv_one]
      simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, he]
      congr 2; congr 1; push_cast; ring
    have hs_neg :
        (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
            cexp (2 * π * I * j * ((-1 : ℤ) / 2 : ℝ)) *
              (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
                cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                  (j + 2 * m * (2 * ((1 : ℕ) / 2 : ℝ) - k)) * (j - 2 * m * k)))) *
              thetaPlus (-j) m τ z) =
          ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), (-1 : ℂ) ^ j *
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z := by
      rw [← hs_pos]
      refine Finset.sum_bij (fun j _ ↦ 2 * (m : ℤ) - j) (fun j hj ↦ ?_) ?_ ?_ (fun j hj ↦ ?_)
      · simp only [Finset.mem_Ioo] at hj ⊢; omega
      · intro x _ y _ h; omega
      · intro j hj; simp only [Finset.mem_Ioo] at hj
        exact ⟨2 * (m : ℤ) - j, by simp only [Finset.mem_Ioo]; omega, by omega⟩
      · have hth : thetaPlus (-j : ℝ) m τ z = thetaPlus ((2 * (m : ℤ) - j : ℤ) : ℝ) m τ z := by
          rw [show ((2 * (m : ℤ) - j : ℤ) : ℝ) = (-j : ℝ) + 2 * (1 : ℤ) * m by push_cast; ring,
            thetaPlus_shift_index (-j : ℝ) hm0 1 τ z]
        have he1 : cexp (2 * π * I * j * ((-1 : ℤ) / 2 : ℝ)) =
            cexp (2 * π * I * ((2 * (m : ℤ) - j : ℤ) : ℝ) * ((-1 : ℤ) / 2 : ℝ)) := by
          rw [Complex.exp_eq_exp_iff_exists_int]
          exact ⟨(m : ℤ) - j, by push_cast; ring⟩
        simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton]
        rw [he1, hth]
        congr 2; congr 2; push_cast; ring
    have hsplit :
        (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
            cexp (2 * π * I * j * ((-1 : ℤ) / 2 : ℝ)) *
              (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
                cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                  (j + 2 * m * (2 * ((1 : ℕ) / 2 : ℝ) - k)) * (j - 2 * m * k)))) *
              (thetaPlus j m τ z + thetaPlus (-j) m τ z)) =
          (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
              cexp (2 * π * I * j * ((-1 : ℤ) / 2 : ℝ)) *
                (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
                  cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                    (j + 2 * m * (2 * ((1 : ℕ) / 2 : ℝ) - k)) * (j - 2 * m * k)))) *
                thetaPlus j m τ z) +
            ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
              cexp (2 * π * I * j * ((-1 : ℤ) / 2 : ℝ)) *
                (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
                  cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                    (j + 2 * m * (2 * ((1 : ℕ) / 2 : ℝ) - k)) * (j - 2 * m * k)))) *
                thetaPlus (-j) m τ z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hs_pos, hs_neg, ← two_mul (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), (-1 : ℂ) ^ j *
      cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z)]
  have hIcc :
      (∑ j ∈ Finset.Icc (0 : ℤ) (2 * m), (-1 : ℂ) ^ j *
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z) =
        2 * thetaPlus 0 m τ z + ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m), (-1 : ℂ) ^ j *
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z := by
    have hset : Finset.Icc (0 : ℤ) (2 * m) =
        insert 0 (insert (2 * (m : ℤ)) (Finset.Ioo (0 : ℤ) (2 * m))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have h2m : thetaPlus ((2 * (m : ℤ) : ℤ) : ℝ) m τ z = thetaPlus 0 m τ z := by
      rw [show ((2 * (m : ℤ) : ℤ) : ℝ) = 0 + 2 * (1 : ℤ) * m by push_cast; ring,
        thetaPlus_shift_index 0 hm0 1 τ z]
    have hpow2m : (-1 : ℂ) ^ (2 * (m : ℤ)) = 1 := by
      rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    have hexp2m : (-(1 : ℂ) / (4 * m) * ((2 * (m : ℤ) : ℤ) : ℂ) *
        (((2 * (m : ℤ) : ℤ) : ℂ) - 2 * m)) = 0 := by
      push_cast; ring
    simp only [Int.cast_zero, mul_zero, zero_mul, hexp2m, Complex.exp_zero, zpow_zero, one_mul,
      h2m, hpow2m]
    ring
  change phiAdd m τ z1 z2 = _ at hp
  rw [h1, h2] at hp
  rw [hp, hIcc]
  ring

/-- **Lemma 5.3, part 2**: evaluation of
$\Phi_{\rm add}^{[m,0]\,\ast}\bigl(\tau, \frac{z}{2}+\frac{\tau}{2},
\frac{z}{2}-\frac{\tau}{2}, 0\bigr)$. -/
theorem lemma_5_3_part2 {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    phiAdd m τ (z / 2 + τ / 2) (z / 2 - τ / 2) =
      -∑ j ∈ Finset.Icc (0 : ℤ) (2 * m),
        cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z := by
  let z1 : ℂ := z / 2 + τ / 2
  let z2 : ℂ := z / 2 - τ / 2
  have hzs : z1 + z2 = z := by dsimp [z1, z2]; ring
  have hzd : z1 - z2 = 2 * (((1 : ℕ) / 2 : ℝ) : ℂ) * τ + 2 * (((0 : ℤ) / 2 : ℝ) : ℂ) := by
    dsimp [z1, z2]; push_cast; ring
  have hp := prop_5_1 hm 1 0 hτ hzd
  rw [hzs] at hp
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : (∑ k ∈ Finset.range (1 + 1), cexp (2 * π * I * τ *
      ((m : ℂ) * k * (2 * ((1 : ℕ) / 2 : ℝ) - k)))) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; norm_num
  have h2 :
      (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
          cexp (2 * π * I * j * ((0 : ℤ) / 2 : ℝ)) *
            (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                (j + 2 * m * (2 * ((1 : ℕ) / 2 : ℝ) - k)) * (j - 2 * m * k)))) *
            (thetaPlus j m τ z + thetaPlus (-j) m τ z)) =
        2 * ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z := by
    have hs_pos :
        (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) *
              thetaPlus j m τ z) =
          ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) *
              thetaPlus (-j) m τ z := by
      refine Finset.sum_bij (fun j _ ↦ 2 * (m : ℤ) - j) (fun j hj ↦ ?_) ?_ ?_ (fun j hj ↦ ?_)
      · simp only [Finset.mem_Ioo] at hj ⊢; omega
      · intro x _ y _ h; omega
      · intro j hj; simp only [Finset.mem_Ioo] at hj
        exact ⟨2 * (m : ℤ) - j, by simp only [Finset.mem_Ioo]; omega, by omega⟩
      · have hth : thetaPlus (j : ℝ) m τ z =
            thetaPlus (-((2 * (m : ℤ) - j : ℤ) : ℝ)) m τ z := by
          rw [show -((2 * (m : ℤ) - j : ℤ) : ℝ) = (j : ℝ) + 2 * (-1 : ℤ) * m by push_cast; ring,
            thetaPlus_shift_index (j : ℝ) hm0 (-1) τ z]
        rw [hth]
        congr 2; congr 1; push_cast; ring
    have hsplit :
        (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
            cexp (2 * π * I * j * ((0 : ℤ) / 2 : ℝ)) *
              (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
                cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) *
                  (j + 2 * m * (2 * ((1 : ℕ) / 2 : ℝ) - k)) * (j - 2 * m * k)))) *
              (thetaPlus j m τ z + thetaPlus (-j) m τ z)) =
          (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) *
                thetaPlus j m τ z) +
            ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
              cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) *
                thetaPlus (-j) m τ z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Int.cast_zero, Int.cast_one, zero_div, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, Nat.cast_one, Finset.Icc_self, Finset.sum_singleton]
      have hexp : -(1 : ℂ) / (4 * m) * (j + 2 * m * (2 * ((1 / 2 : ℝ) : ℂ) - 1)) *
          (j - 2 * m * 1) = -(1 : ℂ) / (4 * m) * j * (j - 2 * m) := by
        push_cast; ring
      rw [hexp]; ring
    rw [hsplit, ← hs_pos, ← two_mul (∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
      cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z)]
  have hIcc :
      (∑ j ∈ Finset.Icc (0 : ℤ) (2 * m),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z) =
        2 * thetaPlus 0 m τ z + ∑ j ∈ Finset.Ioo (0 : ℤ) (2 * m),
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * j * (j - 2 * m))) * thetaPlus j m τ z := by
    have hset : Finset.Icc (0 : ℤ) (2 * m) =
        insert 0 (insert (2 * (m : ℤ)) (Finset.Ioo (0 : ℤ) (2 * m))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have h2m : thetaPlus ((2 * (m : ℤ) : ℤ) : ℝ) m τ z = thetaPlus 0 m τ z := by
      rw [show ((2 * (m : ℤ) : ℤ) : ℝ) = 0 + 2 * (1 : ℤ) * m by push_cast; ring,
        thetaPlus_shift_index 0 hm0 1 τ z]
    have hexp2m : (-(1 : ℂ) / (4 * m) * ((2 * (m : ℤ) : ℤ) : ℂ) *
        (((2 * (m : ℤ) : ℤ) : ℂ) - 2 * m)) = 0 := by
      push_cast; ring
    simp only [Int.cast_zero, mul_zero, zero_mul, hexp2m, Complex.exp_zero, one_mul, h2m]
    ring
  change phiAdd m τ z1 z2 = _ at hp
  rw [h1, h2] at hp
  rw [hp, hIcc]
  ring

end Papers.arxiv_2210_02280
