module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Edelman, Avigayil Helman,
   "Asymptotically periodic points, bifurcations, and transition to chaos in fractional
   difference maps", arXiv:2209.15462 (v1), https://arxiv.org/abs/2209.15462. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15462.PeriodEqs
public import PaperLib.Analysis.SpecialFunctions.BinomialMultisection

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Closed-Form Cycle Series Coefficients $S_{p,l}$ for Even and Odd Periods

This module formalizes Section 3 of Edelman and Helman (`arXiv:2209.15462v1`): the 6-step
transformation chain expressing the Caputo cycle coefficients $S_{p,l}$ in terms of generalized
binomial coefficients $\binom{1 - \alpha}{lk + p - 1}$, the closed-form
trigonometric multisection formulas for even periods $l = 2n$ and odd periods
$l = 2n + 1$ derived via `Real.hasSum_ringChoose_add_mul_of_pos`, and the
explicit evaluation at $l = 4, p = 2, \alpha = 1/2$ demonstrating that $S_{2,4} \approx 1.029970
\ne 1.309697$.

## Main declarations

* `Papers.arxiv_2209_15462.caputoS_eq_tsum_fallingFactorial`,
  `Papers.arxiv_2209_15462.caputoS_eq_tsum_gamma_sub`,
  `Papers.arxiv_2209_15462.caputoS_eq_one_sub_alpha_mul_tsum_gamma`,
  `Papers.arxiv_2209_15462.caputoS_eq_neg_gamma_mul_tsum_gamma`,
  `Papers.arxiv_2209_15462.caputoS_eq_neg_gamma_mul_tsum_ringChoose`,
  `Papers.arxiv_2209_15462.caputoS_eq_gamma_mul_tsum_ringChoose`: the 6-step transformation
  chain of Eq..
* `Papers.arxiv_2209_15462.caputoS_even`: closed trigonometric sum for $S_{p,2n}$.
* `Papers.arxiv_2209_15462.caputoS_odd`: closed trigonometric sum for $S_{p,2n+1}$.
* `Papers.arxiv_2209_15462.caputoS_four_two`,
  `Papers.arxiv_2209_15462.caputoS_four_two_half`,
  `Papers.arxiv_2209_15462.caputoS_four_two_half_bounds`,
  `Papers.arxiv_2209_15462.caputoS_four_two_half_ne_claimed`: closed evaluation and numerical
  bounds for $S_{2,4}$ at $\alpha = 1/2$.

## Source correspondence

* `PerPointLetCorr.tex` (`arXiv:2209.15462v1`, Section 3):
  - Eq.: `caputoS_eq_tsum_fallingFactorial` through
    `caputoS_eq_gamma_mul_tsum_ringChoose`.
  - Eq.: `caputoS_even`.
  - Eq.: `caputoS_odd`.
  - Numerical evaluation of $S_{2,4}$ at $\alpha = 1/2$: `caputoS_four_two`,
    `caputoS_four_two_half`, `caputoS_four_two_half_bounds`, `caputoS_four_two_half_ne_claimed`.

## Formalization Notes

* In Section 3 (`PerPointLetCorr.tex`, immediately after Eq. `\label{Sp_2n+1}`), the authors
  report that Eq. yields `1.309697` at `l = 4, p = 2, α = 1/2` whereas the
  exact expression yields `1.029970`, and conclude that the fractional binomial multisection
  identity fails for non-integer exponents. In fact, the fractional multisection identity holds
  for all positive real exponents (`Real.hasSum_ringChoose_add_mul_of_pos`), and Eq. evaluates
  to `1.029970...` (`caputoS_four_two_half_bounds`), not
  `1.309697` (`caputoS_four_two_half_ne_claimed`).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2209_15462

/-! ### Helper identities for Gamma ratios and generalized binomial coefficients -/

private lemma ringChoose_succ_left (y : ℝ) (m : ℕ) :
    Ring.choose y (m + 1) = (y / ((m : ℝ) + 1)) * Ring.choose (y - 1) m := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose y (m + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose (y - 1) m
  rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
    Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_one, Nat.factorial_succ, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  simp only [pow_one, pow_zero, mul_one] at h1
  rw [h2, nsmul_eq_mul] at h1
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1]
  exact mul_left_cancel₀ hfac (by linear_combination -h1)

private lemma ringChoose_succ_right (x : ℝ) (m : ℕ) :
    Ring.choose x (m + 1) = ((x - (m : ℝ)) / ((m : ℝ) + 1)) * Ring.choose x m := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose x (m + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose x m
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, h2, Nat.factorial_succ] at h1
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_one, pow_zero,
    mul_one] at h1
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1]
  exact mul_left_cancel₀ hfac (by linear_combination -h1)

private lemma gamma_add_div_gamma_mul_gamma_succ (a : ℝ) (ha : ∀ m : ℕ, (m : ℝ) + a ≠ 0) (n : ℕ) :
    Real.Gamma ((n : ℝ) + a) / (Real.Gamma a * Real.Gamma ((n : ℝ) + 1)) =
      Ring.choose ((n : ℝ) + a - 1) n := by
  have hGamma_a : Real.Gamma a ≠ 0 := by
    intro h0
    rcases (Real.Gamma_eq_zero_iff a).mp h0 with ⟨k, hk⟩
    have hcontra := ha k
    rw [hk, add_neg_cancel] at hcontra
    exact hcontra rfl
  induction n with
  | zero =>
    simp [Real.Gamma_one, hGamma_a]
  | succ m ih =>
    have hstep_Gamma :
        Real.Gamma (((m + 1 : ℕ) : ℝ) + a) / (Real.Gamma a * Real.Gamma (((m + 1 : ℕ) : ℝ) + 1)) =
          (((m : ℝ) + a) / ((m : ℝ) + 1)) *
            (Real.Gamma ((m : ℝ) + a) / (Real.Gamma a * Real.Gamma ((m : ℝ) + 1))) := by
      have hm1 : (m : ℝ) + a ≠ 0 := ha m
      have hm2 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [show ((m + 1 : ℕ) : ℝ) + a = ((m : ℝ) + a) + 1 by push_cast; ring]
      rw [show ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 by push_cast; ring]
      rw [Real.Gamma_add_one hm1, Real.Gamma_add_one hm2]
      field_simp [hGamma_a]
    have hstep_choose :
        Ring.choose (((m + 1 : ℕ) : ℝ) + a - 1) (m + 1) =
          (((m : ℝ) + a) / ((m : ℝ) + 1)) * Ring.choose ((m : ℝ) + a - 1) m := by
      rw [show ((m + 1 : ℕ) : ℝ) + a - 1 = (m : ℝ) + a by push_cast; ring]
      simpa [sub_eq_add_neg, add_sub_assoc] using ringChoose_succ_left ((m : ℝ) + a) m
    rw [hstep_Gamma, ih, hstep_choose]

private lemma ringChoose_neg (x : ℝ) (n : ℕ) :
    Ring.choose (-x) n = (-1 : ℝ) ^ n * Ring.choose (x + (n : ℝ) - 1) n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep1 := ringChoose_succ_right (-x) m
    have hstep2 :
        Ring.choose (x + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) =
          ((x + (m : ℝ)) / ((m : ℝ) + 1)) * Ring.choose (x + (m : ℝ) - 1) m := by
      rw [show x + ((m + 1 : ℕ) : ℝ) - 1 = x + (m : ℝ) by push_cast; ring]
      simpa [sub_eq_add_neg, add_sub_assoc] using ringChoose_succ_left (x + (m : ℝ)) m
    rw [hstep1, ih, hstep2, pow_succ]
    ring

/-! ### 6-step transformation chain for $S_{p,l}$ -/

/-- **Step 1 of the cycle series transformation**: for `α : ℝ` and `1 ≤ p`,
`S_{p,l} = ∑_{k=0}^∞ [(lk + p + α - 3)^{(α - 1)} - (lk + p + α - 2)^{(α - 1)}]`.
At `k = 0, p = 1`, both `U_α(0)` and `(α - 2)^{(α - 1)} = Γ(α - 1) / Γ(0)` vanish. -/
theorem caputoS_eq_tsum_fallingFactorial {α : ℝ} {l p : ℕ} (hp : 1 ≤ p) :
    caputoS α l p =
      ∑' k : ℕ,
        (fallingFactorial (((l * k + p : ℕ) : ℝ) + α - 3) (α - 1) -
          fallingFactorial (((l * k + p : ℕ) : ℝ) + α - 2) (α - 1)) := by
  rw [caputoS_def]
  refine tsum_congr fun k ↦ ?_
  have hm1 : 1 ≤ l * k + p := le_trans hp (Nat.le_add_left p (l * k))
  have h2 : caputoKernel α ((l * k + p : ℕ) : ℤ) =
      fallingFactorial (((l * k + p : ℕ) : ℝ) + α - 2) (α - 1) :=
    caputoKernel_pos_nat α hm1
  have h1 : caputoKernel α ((l * k + p - 1 : ℕ) : ℤ) =
      fallingFactorial (((l * k + p : ℕ) : ℝ) + α - 3) (α - 1) := by
    rcases eq_or_lt_of_le hm1 with heq | hgt
    · rw [← heq]
      simp only [Nat.sub_self, Nat.cast_zero, caputoKernel_nonpos α le_rfl, Nat.cast_one,
        fallingFactorial_def]
      have harg0 : (1 : ℝ) + α - 3 + 1 - (α - 1) = 0 := by ring
      rw [harg0, Real.Gamma_zero, div_zero]
    · have hm2 : 1 ≤ l * k + p - 1 := by omega
      rw [caputoKernel_pos_nat α hm2, Nat.cast_sub hm1, Nat.cast_one]
      congr 1
      ring
  rw [h1, h2]

/-- **Step 2 of the cycle series transformation**: for `α : ℝ` and `1 ≤ p`,
`S_{p,l} = ∑_{k=0}^∞ [Γ(lk + p + α - 2)/Γ(lk + p - 1) - Γ(lk + p + α - 1)/Γ(lk + p)]`. -/
theorem caputoS_eq_tsum_gamma_sub {α : ℝ} {l p : ℕ} (hp : 1 ≤ p) :
    caputoS α l p =
      ∑' k : ℕ,
        (Real.Gamma (((l * k + p : ℕ) : ℝ) + α - 2) / Real.Gamma (((l * k + p : ℕ) : ℝ) - 1) -
          Real.Gamma (((l * k + p : ℕ) : ℝ) + α - 1) / Real.Gamma ((l * k + p : ℕ) : ℝ)) := by
  rw [caputoS_eq_tsum_fallingFactorial hp]
  refine tsum_congr fun k ↦ ?_
  rw [fallingFactorial_def, fallingFactorial_def]
  congr 1
  · congr 2 <;> ring
  · congr 2 <;> ring

/-- **Step 3 of the cycle series transformation**: for `0 < α < 1` and `1 ≤ p`,
`S_{p,l} = (1 - α) ∑_{k=0}^∞ Γ(lk + p + α - 2) / Γ(lk + p)`. -/
theorem caputoS_eq_one_sub_alpha_mul_tsum_gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {l p : ℕ} (hp : 1 ≤ p) :
    caputoS α l p =
      (1 - α) *
        ∑' k : ℕ,
          (Real.Gamma (((l * k + p : ℕ) : ℝ) + α - 2) / Real.Gamma ((l * k + p : ℕ) : ℝ)) := by
  rw [caputoS_eq_tsum_gamma_sub hp, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hm1 : 1 ≤ l * k + p := le_trans hp (Nat.le_add_left p (l * k))
  rcases eq_or_lt_of_le hm1 with heq | hgt
  · rw [← heq]
    simp only [Nat.cast_one, sub_self, Real.Gamma_zero, div_zero, zero_sub, Real.Gamma_one, div_one]
    have hαm1 : α - 1 ≠ 0 := by linarith
    have hrec : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one hαm1
    have harg : (1 : ℝ) + α - 2 = α - 1 := by ring
    have harg2 : (1 : ℝ) + α - 1 = α := by ring
    rw [harg, harg2, hrec]
    ring
  · set x : ℝ := ((l * k + p : ℕ) : ℝ)
    have hx2 : (2 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ l * k + p)
    have hxm1_pos : 0 < x - 1 := by linarith
    have hxa_pos : 0 < x + α - 2 := by linarith
    have hGx : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one hxm1_pos.ne'
    have hGxa : Real.Gamma (x + α - 1) = (x + α - 2) * Real.Gamma (x + α - 2) := by
      rw [show x + α - 1 = (x + α - 2) + 1 by ring, Real.Gamma_add_one hxa_pos.ne']
    have hGxm1_ne : Real.Gamma (x - 1) ≠ 0 := (Real.Gamma_pos_of_pos hxm1_pos).ne'
    rw [hGx, hGxa]
    field_simp [hxm1_pos.ne', hGxm1_ne]
    ring

/-- **Step 4 of the cycle series transformation**: for `0 < α < 1` and `1 ≤ p`,
`S_{p,l} = -Γ(α) ∑_{k=0}^∞ Γ(lk + p + α - 2) / (Γ(α - 1) Γ(lk + p))`. -/
theorem caputoS_eq_neg_gamma_mul_tsum_gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {l p : ℕ} (hp : 1 ≤ p) :
    caputoS α l p =
      -Real.Gamma α *
        ∑' k : ℕ,
          (Real.Gamma (((l * k + p : ℕ) : ℝ) + α - 2) /
            (Real.Gamma (α - 1) * Real.Gamma ((l * k + p : ℕ) : ℝ))) := by
  rw [caputoS_eq_one_sub_alpha_mul_tsum_gamma hα0 hα1 hp]
  have hαm1 : α - 1 ≠ 0 := by linarith
  have hrec : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
    simpa [sub_add_cancel] using Real.Gamma_add_one hαm1
  have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hGαm1_ne : Real.Gamma (α - 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrec
    exact hGα_ne hrec
  have hpull :
      (∑' k : ℕ,
        Real.Gamma (((l * k + p : ℕ) : ℝ) + α - 2) /
          (Real.Gamma (α - 1) * Real.Gamma ((l * k + p : ℕ) : ℝ))) =
        (Real.Gamma (α - 1))⁻¹ *
          ∑' k : ℕ,
            Real.Gamma (((l * k + p : ℕ) : ℝ) + α - 2) / Real.Gamma ((l * k + p : ℕ) : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    ring
  rw [hpull, hrec]
  field_simp [hGαm1_ne]
  ring

/-- **Step 5 of the cycle series transformation**: for `0 < α < 1` and `1 ≤ p`,
`S_{p,l} = -Γ(α) ∑_{k=0}^∞ \binom{lk + p + α - 3}{lk + p - 1}`. -/
theorem caputoS_eq_neg_gamma_mul_tsum_ringChoose {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {l p : ℕ} (hp : 1 ≤ p) :
    caputoS α l p =
      -Real.Gamma α *
        ∑' k : ℕ, Ring.choose (((l * k + p : ℕ) : ℝ) + α - 3) (l * k + p - 1) := by
  rw [caputoS_eq_neg_gamma_mul_tsum_gamma hα0 hα1 hp]
  congr 1
  refine tsum_congr fun k ↦ ?_
  set n : ℕ := l * k + p - 1
  have hm : l * k + p = n + 1 := by
    have hge : 1 ≤ l * k + p := le_trans hp (Nat.le_add_left p (l * k))
    omega
  have ha : ∀ m : ℕ, (m : ℝ) + (α - 1) ≠ 0 := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp; linarith
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      linarith
  have hnum : ((l * k + p : ℕ) : ℝ) + α - 2 = (n : ℝ) + (α - 1) := by
    rw [hm]; push_cast; ring
  have hden : ((l * k + p : ℕ) : ℝ) = (n : ℝ) + 1 := by
    rw [hm]; push_cast; ring
  have hchoose : ((l * k + p : ℕ) : ℝ) + α - 3 = (n : ℝ) + (α - 1) - 1 := by
    rw [hm]; push_cast; ring
  rw [hnum, hchoose, hden]
  exact gamma_add_div_gamma_mul_gamma_succ (α - 1) ha n

/-- **Step 6 of the cycle series transformation**: for `0 < α < 1` and `1 ≤ p`,
`S_{p,l} = Γ(α) (-1)^p ∑_{k=0}^∞ (-1)^{lk} \binom{1 - α}{lk + p - 1}`. -/
theorem caputoS_eq_gamma_mul_tsum_ringChoose {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {l p : ℕ} (hp : 1 ≤ p) :
    caputoS α l p =
      Real.Gamma α * (-1 : ℝ) ^ p *
        ∑' k : ℕ, (-1 : ℝ) ^ (l * k) * Ring.choose (1 - α) (l * k + p - 1) := by
  rw [caputoS_eq_neg_gamma_mul_tsum_ringChoose hα0 hα1 hp]
  have hterm : ∀ k : ℕ,
      Ring.choose (((l * k + p : ℕ) : ℝ) + α - 3) (l * k + p - 1) =
        (-1 : ℝ) ^ (l * k + p - 1) * Ring.choose (1 - α) (l * k + p - 1) := by
    intro k
    set n : ℕ := l * k + p - 1
    have harg : ((l * k + p : ℕ) : ℝ) + α - 3 = (α - 1) + (n : ℝ) - 1 := by
      have hm : l * k + p = n + 1 := by omega
      rw [hm]; push_cast; ring
    rw [harg]
    have hneg := ringChoose_neg (α - 1) n
    rw [show -(α - 1) = 1 - α by ring] at hneg
    rw [hneg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  simp_rw [hterm]
  have hsign : ∀ k : ℕ,
      (-1 : ℝ) ^ (l * k + p - 1) * Ring.choose (1 - α) (l * k + p - 1) =
        -((-1 : ℝ) ^ p) * ((-1 : ℝ) ^ (l * k) * Ring.choose (1 - α) (l * k + p - 1)) := by
    intro k
    have hm : l * k + p = (l * k + p - 1) + 1 := by omega
    have hpow : (-1 : ℝ) ^ (l * k + p) = (-1 : ℝ) ^ (l * k) * (-1 : ℝ) ^ p := pow_add _ _ _
    rw [hm, pow_succ] at hpow
    linear_combination -Ring.choose (1 - α) (l * k + p - 1) * hpow
  simp_rw [hsign, tsum_mul_left]
  ring

/-! ### Complex-exponential and trigonometric helpers for binomial multisection -/

private lemma one_add_exp_two_mul_I (θ : ℝ) :
    (1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by
  have hcos : ((2 * Real.cos θ : ℝ) : ℂ) =
      Complex.exp (((θ : ℝ) : ℂ) * Complex.I) + Complex.exp (-(((θ : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    field_simp
  rw [hcos, add_mul, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : (((θ : ℝ) : ℂ) * Complex.I) + (((θ : ℝ) : ℂ) * Complex.I) =
      (((2 * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have h2 : -(((θ : ℝ) : ℂ) * Complex.I) + (((θ : ℝ) : ℂ) * Complex.I) = 0 := neg_add_cancel _
  rw [h1, h2, Complex.exp_zero, add_comm]

private lemma one_add_exp_two_mul_I_mem_slitPlane {θ : ℝ}
    (hθ1 : -(Real.pi / 2) < θ) (hθ2 : θ < Real.pi / 2) :
    (1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : ((1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)).re =
      1 + Real.cos (2 * θ) := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hcos_gt : -1 < Real.cos (2 * θ) := by
    have hcos_sq : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ1, hθ2⟩
    nlinarith [sq_pos_of_pos hcos_pos]
  linarith

private lemma starRingEnd_cpow_ofReal {x : ℂ} (hx : x ∈ Complex.slitPlane) (r : ℝ) :
    (starRingEnd ℂ x) ^ (r : ℂ) = starRingEnd ℂ (x ^ (r : ℂ)) := by
  have hcc := Complex.cpow_conj x (r : ℂ) (Complex.slitPlane_arg_ne_pi hx)
  rw [Complex.conj_ofReal] at hcc
  have hcc' := congrArg (starRingEnd ℂ) hcc
  rw [Complex.conj_conj] at hcc'
  exact hcc'.symm

private lemma one_add_exp_two_mul_I_cpow {θ : ℝ}
    (hθ1 : -(Real.pi / 2) < θ) (hθ2 : θ < Real.pi / 2) (γ : ℝ) :
    ((1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) ^ (γ : ℂ) =
      (((2 * Real.cos θ) ^ γ : ℝ) : ℂ) * Complex.exp ((((γ * θ : ℝ) : ℂ)) * Complex.I) := by
  have hcos_pos : 0 < 2 * Real.cos θ :=
    mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨hθ1, hθ2⟩)
  have hfac := one_add_exp_two_mul_I θ
  have hne : (1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hcos_pos.ne') (Complex.exp_ne_zero _)
  have hlog :
      Complex.log ((1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) =
        (Real.log (2 * Real.cos θ) : ℂ) + ((θ : ℝ) : ℂ) * Complex.I := by
    rw [hfac, Complex.log_ofReal_mul hcos_pos (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos]),
      Complex.ofReal_log hcos_pos.le]
  rw [Complex.cpow_def_of_ne_zero hne, hlog, Complex.ofReal_cpow hcos_pos.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hcos_pos.ne'),
    Complex.ofReal_log hcos_pos.le, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma rootOfUnity_zpow_sub_conj {s : ℕ} (hs : 1 ≤ s) {j : ℕ} (hj : j ≤ s) (m : ℤ) :
    (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ ((((s - j : ℕ) : ℤ)) * m) =
      starRingEnd ℂ ((Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ ((j : ℤ) * m)) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  have hω : IsPrimitiveRoot ω s := Complex.isPrimitiveRoot_exp s (by omega)
  have hωs : ω ^ (s : ℤ) = 1 := by simpa using hω.pow_eq_one
  have hstar : starRingEnd ℂ ω = ω ^ (-1 : ℤ) := by
    dsimp only [ω]
    rw [← Complex.exp_conj, zpow_neg_one, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  have hpow_star : ∀ k : ℤ, starRingEnd ℂ (ω ^ k) = ω ^ (-k) := fun k ↦ by
    rw [map_zpow₀, hstar, ← zpow_mul]
    congr 1
    ring
  change ω ^ ((((s - j : ℕ) : ℤ)) * m) = starRingEnd ℂ (ω ^ ((j : ℤ) * m))
  rw [hpow_star, Int.ofNat_sub hj]
  have hexp : (((s : ℤ) - (j : ℤ)) * m) = (s : ℤ) * m + -((j : ℤ) * m) := by ring
  rw [hexp, zpow_add₀ (Complex.exp_ne_zero _), zpow_mul, hωs, one_zpow, one_mul]

private lemma exp_add_sub_exp_sub_mul_I (A B : ℝ) :
    Complex.exp (((A + B : ℝ) : ℂ) * Complex.I) - Complex.exp (((A - B : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin B : ℝ) : ℂ) * (Complex.I * Complex.exp (((A : ℝ) : ℂ) * Complex.I)) := by
  have h1 : Complex.exp (((A + B : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((A : ℝ) : ℂ) * Complex.I) * Complex.exp (((B : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (((A - B : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((A : ℝ) : ℂ) * Complex.I) * Complex.exp (-(((B : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsin : ((2 * Real.sin B : ℝ) : ℂ) * Complex.I =
      Complex.exp (((B : ℝ) : ℂ) * Complex.I) - Complex.exp (-(((B : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
    have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hne]
    rw [Complex.I_sq]
    ring
  rw [h1, h2]
  linear_combination Complex.exp (((A : ℝ) : ℂ) * Complex.I) * hsin.symm

private lemma sin_pi_div_two_add_nat_mul_pi (m : ℕ) :
    Real.sin (Real.pi / 2 + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * Real.pi =
      (Real.pi / 2 + (k : ℝ) * Real.pi) + Real.pi by push_cast; ring]
    rw [Real.sin_add_pi, ih, pow_succ]
    ring

/-! ### Closed-form series for even periods $l = 2n$ -/

/-- **Closed-form cycle coefficient for even periods $l = 2n$**:
for `0 < α < 1`, `1 ≤ n`, and `1 ≤ p ≤ 2n`,
$$S_{p,2n} = \frac{\Gamma(\alpha) 2^{-\alpha}}{n} (-1)^p
  \left[1 + 2 \sum_{j=1}^{n-1} \left(\cos \frac{\pi j}{2n}\right)^{1-\alpha}
    \cos \frac{\pi j (2p + \alpha - 3)}{2n}\right].$$ -/
theorem caputoS_even {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n p : ℕ} (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ 2 * n) :
    caputoS α (2 * n) p =
      (Real.Gamma α * (2 : ℝ) ^ (-α) / (n : ℝ)) * (-1 : ℝ) ^ p *
        (1 + 2 * ∑ j ∈ Finset.Icc 1 (n - 1),
          (Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ)))) ^ (1 - α) *
            Real.cos (Real.pi * (j : ℝ) * (2 * (p : ℝ) + α - 3) / (2 * (n : ℝ)))) := by
  rw [caputoS_eq_gamma_mul_tsum_ringChoose hα0 hα1 hp1]
  have hshift :
      (∑' k : ℕ, (-1 : ℝ) ^ (2 * n * k) * Ring.choose (1 - α) (2 * n * k + p - 1)) =
        ∑' k : ℕ, Ring.choose (1 - α) ((p - 1) + k * (2 * n)) := by
    refine tsum_congr fun k ↦ ?_
    have heven : (-1 : ℝ) ^ (2 * n * k) = 1 := by
      rw [mul_assoc, pow_mul]; norm_num
    rw [heven, one_mul]
    congr 1
    rw [Nat.mul_comm (2 * n) k]
    omega
  rw [hshift]
  have hhs := (Real.hasSum_ringChoose_add_mul_of_pos (by linarith : 0 < 1 - α)
    (by omega : 1 ≤ 2 * n) (by omega : p - 1 < 2 * n)).tsum_eq
  rw [hhs]
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ))
  let T : ℕ → ℂ := fun j ↦
    ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ))) * (1 + ω ^ j) ^ ((1 - α : ℝ) : ℂ)
  have hT0 : (T 0).re = (2 : ℝ) ^ (1 - α) := by
    dsimp only [T]
    simp only [Nat.cast_zero, neg_zero, zero_mul, zpow_zero, one_mul, pow_zero, one_add_one_eq_two]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_cpow zero_le_two, Complex.ofReal_re]
  have hTn : (T n).re = 0 := by
    dsimp only [T, ω]
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) = Real.pi * Complex.I := by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_ne]
    rw [harg, Complex.exp_pi_mul_I, add_neg_cancel,
      Complex.zero_cpow (by exact_mod_cast (by linarith : 1 - α ≠ 0)), mul_zero, Complex.zero_re]
  have hTj : ∀ j ∈ Finset.Icc 1 (n - 1),
      (T j).re =
        (2 * Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ)))) ^ (1 - α) *
          Real.cos (Real.pi * (j : ℝ) * (2 * (p : ℝ) + α - 3) / (2 * (n : ℝ))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set θ : ℝ := Real.pi * (j : ℝ) / (2 * (n : ℝ))
    have hθ_pos : 0 < θ := by
      dsimp only [θ]
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hθ_lt : θ < Real.pi / 2 := by
      dsimp only [θ]
      have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hωj : ω ^ j = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω, θ]
      rw [← Complex.exp_nat_mul]
      congr 1
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_ne]
    have hcpow := one_add_exp_two_mul_I_cpow (by linarith) hθ_lt (1 - α)
    have hω_neg :
        ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ))) =
          Complex.exp ((((-2 * ((p - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
      dsimp only [ω, θ]
      rw [← Complex.exp_int_mul]
      congr 1
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_ne]
    dsimp only [T]
    rw [hωj, hcpow, hω_neg]
    have hprod :
        Complex.exp ((((-2 * ((p - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) * Complex.I) *
            ((((2 * Real.cos θ) ^ (1 - α) : ℝ) : ℂ) *
              Complex.exp (((((1 - α) * θ : ℝ) : ℂ)) * Complex.I)) =
          (((2 * Real.cos θ) ^ (1 - α) : ℝ) : ℂ) *
            Complex.exp
              ((((-(Real.pi * (j : ℝ) * (2 * (p : ℝ) + α - 3) / (2 * (n : ℝ))) : ℝ) : ℂ)) *
                Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp1, Nat.cast_one]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [θ]
      rw [hp_cast]
      push_cast
      field_simp [hn_ne]
      ring
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hT_conj : ∀ j ∈ Finset.Icc 1 (n - 1), (T (2 * n - j)).re = (T j).re := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set θ : ℝ := Real.pi * (j : ℝ) / (2 * (n : ℝ))
    have hθ_pos : 0 < θ := by
      dsimp only [θ]
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hθ_lt : θ < Real.pi / 2 := by
      dsimp only [θ]
      have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hωj : ω ^ j = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω, θ]
      rw [← Complex.exp_nat_mul]
      congr 1
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_ne]
    have hslit : 1 + ω ^ j ∈ Complex.slitPlane := by
      rw [hωj]
      exact one_add_exp_two_mul_I_mem_slitPlane (by linarith) hθ_lt
    have h1 : ω ^ (2 * n - j) = starRingEnd ℂ (ω ^ j) := by
      have hsub := rootOfUnity_zpow_sub_conj (s := 2 * n) (by omega) (j := j) (by omega) (1 : ℤ)
      dsimp only [ω]
      simpa only [mul_one, zpow_natCast] using hsub
    have h2 :
        ω ^ (-(((2 * n - j : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ))) =
          starRingEnd ℂ (ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ)))) := by
      have hsub := rootOfUnity_zpow_sub_conj (s := 2 * n) (by omega) (j := j) (by omega)
        (-((p - 1 : ℕ) : ℤ))
      dsimp only [ω]
      simpa only [mul_neg] using hsub
    have hTstar : T (2 * n - j) = starRingEnd ℂ (T j) := by
      dsimp only [T]
      have hadd : 1 + starRingEnd ℂ (ω ^ j) = starRingEnd ℂ (1 + ω ^ j) := by
        rw [map_add, map_one]
      rw [h1, h2, hadd, starRingEnd_cpow_ofReal hslit, ← map_mul]
    rw [hTstar, Complex.conj_re]
  have hrange_split :
      (∑ j ∈ Finset.range (2 * n), (T j).re) =
        (T 0).re + (T n).re + 2 * ∑ j ∈ Finset.Icc 1 (n - 1), (T j).re := by
    let S1 := Finset.Icc 1 (n - 1)
    let S2 := S1.image (fun j ↦ 2 * n - j)
    have hS_eq : Finset.range (2 * n) = insert 0 (insert n (S1 ∪ S2)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_Icc, S1, S2]
      constructor
      · intro hm
        by_cases hm0 : m = 0
        · exact Or.inl hm0
        · by_cases hmn : m = n
          · exact Or.inr (Or.inl hmn)
          · by_cases hmlt : m < n
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨2 * n - m, ⟨by omega, by omega⟩, by omega⟩))
      · rintro (rfl | rfl | ⟨hm1, hm2⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
    have hdj0 : (0 : ℕ) ∉ insert n (S1 ∪ S2) := by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, S1, S2]
      omega
    have hdjn : n ∉ S1 ∪ S2 := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, S1, S2]
      omega
    have hdj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_image, Finset.mem_Icc, S1, S2] at hm1 hm2
      omega
    rw [hS_eq, Finset.sum_insert hdj0, Finset.sum_insert hdjn, Finset.sum_union hdj12]
    have hS2_sum : ∑ j ∈ S2, (T j).re = ∑ j ∈ S1, (T j).re := by
      dsimp only [S2]
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl hT_conj
      · intro a ha b hb hab
        dsimp only [S1] at ha hb
        dsimp only at hab
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
        omega
    rw [hS2_sum]
    ring
  have hre_outer :
      (((2 * n : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * n), T j).re =
        ((2 * (n : ℝ))⁻¹) * ∑ j ∈ Finset.range (2 * n), (T j).re := by
    have hcast : (((2 * n : ℕ) : ℂ)⁻¹) = ((((2 * (n : ℝ))⁻¹ : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  change Real.Gamma α * (-1 : ℝ) ^ p *
      (((2 * n : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * n), T j).re = _
  rw [hre_outer, hrange_split, hT0, hTn, add_zero, Finset.sum_congr rfl hTj]
  have hfactor :
      (2 : ℝ) ^ (1 - α) +
          2 * ∑ j ∈ Finset.Icc 1 (n - 1),
            (2 * Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ)))) ^ (1 - α) *
              Real.cos (Real.pi * (j : ℝ) * (2 * (p : ℝ) + α - 3) / (2 * (n : ℝ))) =
        (2 : ℝ) ^ (1 - α) *
          (1 + 2 * ∑ j ∈ Finset.Icc 1 (n - 1),
            (Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ)))) ^ (1 - α) *
              Real.cos (Real.pi * (j : ℝ) * (2 * (p : ℝ) + α - 3) / (2 * (n : ℝ)))) := by
    have hterm : ∀ j ∈ Finset.Icc 1 (n - 1),
        (2 * Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ)))) ^ (1 - α) *
            Real.cos (Real.pi * (j : ℝ) * (2 * (p : ℝ) + α - 3) / (2 * (n : ℝ))) =
          (2 : ℝ) ^ (1 - α) *
            ((Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ)))) ^ (1 - α) *
              Real.cos (Real.pi * (j : ℝ) * (2 * (p : ℝ) + α - 3) / (2 * (n : ℝ)))) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hθ_pos : 0 < Real.pi * (j : ℝ) / (2 * (n : ℝ)) := by
        have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      have hθ_lt : Real.pi * (j : ℝ) / (2 * (n : ℝ)) < Real.pi / 2 := by
        have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j < n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [Real.pi_pos]
      have hcos_nn : 0 ≤ Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ))) :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩).le
      rw [Real.mul_rpow zero_le_two hcos_nn]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  rw [hfactor]
  have hpow2 : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
    have hadd := Real.rpow_add two_pos (1 : ℝ) (-α)
    rw [Real.rpow_one, show (1 : ℝ) + -α = 1 - α by ring] at hadd
    exact hadd
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hpow2]
  have hpre : Real.Gamma α * (-1 : ℝ) ^ p * ((2 * (n : ℝ))⁻¹ * (2 * (2 : ℝ) ^ (-α))) =
      (Real.Gamma α * (2 : ℝ) ^ (-α) / (n : ℝ)) * (-1 : ℝ) ^ p := by
    field_simp [hn_ne]
  calc
    Real.Gamma α * (-1 : ℝ) ^ p *
        ((2 * (n : ℝ))⁻¹ * (2 * (2 : ℝ) ^ (-α) *
          (1 + 2 * ∑ j ∈ Finset.Icc 1 (n - 1),
            (Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ)))) ^ (1 - α) *
              Real.cos (Real.pi * (j : ℝ) * (2 * (p : ℝ) + α - 3) / (2 * (n : ℝ))))))
        = (Real.Gamma α * (-1 : ℝ) ^ p * ((2 * (n : ℝ))⁻¹ * (2 * (2 : ℝ) ^ (-α)))) *
          (1 + 2 * ∑ j ∈ Finset.Icc 1 (n - 1),
            (Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ)))) ^ (1 - α) *
              Real.cos (Real.pi * (j : ℝ) * (2 * (p : ℝ) + α - 3) / (2 * (n : ℝ)))) := by ring
    _ = _ := by rw [hpre]

/-! ### Closed-form series for odd periods $l = 2n + 1$ -/

/-- **Closed-form cycle coefficient for odd periods $l = 2n + 1$**:
for `0 < α < 1`, `n : ℕ`, and `1 ≤ p ≤ 2n + 1`,
$$S_{p,2n+1} = \frac{2^{2-\alpha} \Gamma(\alpha)}{2n + 1} (-1)^p
  \sum_{j=0}^{n-1} \left(\cos \frac{\pi (2j + 1)}{2(2n + 1)}\right)^{1-\alpha} (-1)^j
    \sin \frac{\pi (2j + 1)(2p + 2n - 2 + \alpha)}{2(2n + 1)}.$$ -/
theorem caputoS_odd {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ 2 * n + 1) :
    caputoS α (2 * n + 1) p =
      ((2 : ℝ) ^ (2 - α) * Real.Gamma α / (2 * (n : ℝ) + 1)) * (-1 : ℝ) ^ p *
        ∑ j ∈ Finset.range n,
          (Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (2 * (n : ℝ) + 1)))) ^ (1 - α) *
            (-1 : ℝ) ^ j *
            Real.sin
              (Real.pi * (2 * (j : ℝ) + 1) * (2 * (p : ℝ) + 2 * (n : ℝ) - 2 + α) /
                (2 * (2 * (n : ℝ) + 1))) := by
  rw [caputoS_eq_gamma_mul_tsum_ringChoose hα0 hα1 hp1]
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * Ring.choose (1 - α) ((2 * n + 1) * k + p - 1)
  have hf_sum : Summable f := by
    have hinj : Function.Injective (fun k : ℕ ↦ (2 * n + 1) * k + p - 1) := by
      intro a b hab
      dsimp only at hab
      have h1 : (2 * n + 1) * a + p = (2 * n + 1) * b + p := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * n + 1) (Nat.add_right_cancel h1)
    have habs : Summable fun k : ℕ ↦ |Ring.choose (1 - α) ((2 * n + 1) * k + p - 1)| :=
      (Real.summable_abs_ringChoose_of_pos (by linarith : 0 < 1 - α)).comp_injective hinj
    refine Summable.of_norm_bounded habs fun k ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hodd_pow :
      (∑' k : ℕ, (-1 : ℝ) ^ ((2 * n + 1) * k) * Ring.choose (1 - α) ((2 * n + 1) * k + p - 1)) =
        ∑' k : ℕ, f k := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [f]
    have hp : (-1 : ℝ) ^ ((2 * n + 1) * k) = (-1 : ℝ) ^ k := by
      rw [add_mul, one_mul, pow_add, pow_mul]
      norm_num
    rw [hp]
  rw [hodd_pow, ← tsum_even_add_odd
    (hf_sum.comp_injective fun a b hab ↦ by omega)
    (hf_sum.comp_injective fun a b hab ↦ by omega)]
  have heven_eq :
      (∑' m : ℕ, f (2 * m)) =
        ∑' m : ℕ, Ring.choose (1 - α) ((p - 1) + m * (2 * (2 * n + 1))) := by
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]
    have hp : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hp, one_mul]
    congr 1
    have hlin : (2 * n + 1) * (2 * m) = m * (2 * (2 * n + 1)) := by ring
    rw [hlin]
    omega
  have hodd_eq :
      (∑' m : ℕ, f (2 * m + 1)) =
        -∑' m : ℕ, Ring.choose (1 - α) ((p + 2 * n) + m * (2 * (2 * n + 1))) := by
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]
    have hp : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hp, neg_one_mul]
    congr 2
    have hlin : (2 * n + 1) * (2 * m + 1) = m * (2 * (2 * n + 1)) + (2 * n + 1) := by ring
    rw [hlin]
    omega
  rw [heven_eq, hodd_eq]
  let s : ℕ := 2 * (2 * n + 1)
  have hhs1 := Real.hasSum_ringChoose_add_mul_of_pos (by linarith : 0 < 1 - α)
    (s := s) (t := p - 1) (by omega) (by omega)
  have hhs2 := Real.hasSum_ringChoose_add_mul_of_pos (by linarith : 0 < 1 - α)
    (s := s) (t := p + 2 * n) (by omega) (by omega)
  rw [hhs1.tsum_eq, hhs2.tsum_eq]
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  let U : ℕ → ℂ := fun j ↦
    (ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ))) - ω ^ (-((j : ℤ) * ((p + 2 * n : ℕ) : ℤ)))) *
      (1 + ω ^ j) ^ ((1 - α : ℝ) : ℂ)
  have hdiff_re :
      ((s : ℂ)⁻¹ * ∑ j ∈ Finset.range s,
          ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ))) * (1 + ω ^ j) ^ ((1 - α : ℝ) : ℂ)).re +
        -((s : ℂ)⁻¹ * ∑ j ∈ Finset.range s,
          ω ^ (-((j : ℤ) * ((p + 2 * n : ℕ) : ℤ))) * (1 + ω ^ j) ^ ((1 - α : ℝ) : ℂ)).re =
        ((s : ℝ)⁻¹) * ∑ j ∈ Finset.range s, (U j).re := by
    rw [← sub_eq_add_neg, ← Complex.sub_re, ← mul_sub, ← Finset.sum_sub_distrib]
    have hcast : ((s : ℂ)⁻¹) = ((((s : ℝ)⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [U]
    rw [sub_mul]
  rw [hdiff_re]
  have hU0 : (U 0).re = 0 := by
    dsimp only [U]
    simp
  have hUmid : (U (2 * n + 1)).re = 0 := by
    dsimp only [U, ω, s]
    rw [← Complex.exp_nat_mul]
    have harg :
        ((2 * n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 * (2 * n + 1) : ℕ) : ℂ)) =
          Real.pi * Complex.I := by
      have hne : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
      push_cast
      field_simp [hne]
    rw [harg, Complex.exp_pi_mul_I, add_neg_cancel,
      Complex.zero_cpow (by exact_mod_cast (by linarith : 1 - α ≠ 0)), mul_zero, Complex.zero_re]
  have hUj : ∀ j ∈ Finset.Icc 1 (2 * n),
      (U j).re =
        2 * (2 * Real.cos (Real.pi * (j : ℝ) / (2 * (2 * (n : ℝ) + 1)))) ^ (1 - α) *
          Real.sin (Real.pi * (j : ℝ) / 2) *
          Real.sin
            (Real.pi * (j : ℝ) * (2 * (p : ℝ) + 2 * (n : ℝ) - 2 + α) /
              (2 * (2 * (n : ℝ) + 1))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set N : ℝ := 2 * (n : ℝ) + 1
    have hN_pos : 0 < N := by dsimp only [N]; positivity
    set θ : ℝ := Real.pi * (j : ℝ) / (2 * N)
    have hθ_pos : 0 < θ := by
      dsimp only [θ]
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      positivity
    have hθ_lt : θ < Real.pi / 2 := by
      dsimp only [θ, N]
      have hj_lt : (j : ℝ) < 2 * (n : ℝ) + 1 := by exact_mod_cast (by omega : j < 2 * n + 1)
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hωj : ω ^ j = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω, θ, N, s]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hN_pos.ne']
    have hcpow := one_add_exp_two_mul_I_cpow (by linarith) hθ_lt (1 - α)
    set A : ℝ := -(2 * (p : ℝ) + 2 * (n : ℝ) - 1) * θ
    set B : ℝ := Real.pi * (j : ℝ) / 2
    have hω_sub :
        ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ))) - ω ^ (-((j : ℤ) * ((p + 2 * n : ℕ) : ℤ))) =
          ((2 * Real.sin B : ℝ) : ℂ) * (Complex.I * Complex.exp (((A : ℝ) : ℂ) * Complex.I)) := by
      have hp_cast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
      have hN_neC : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
      have h1 :
          ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ))) =
            Complex.exp (((A + B : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ω, A, B, θ, N, s]
        rw [← Complex.exp_int_mul]
        congr 1
        push_cast
        rw [hp_cast]
        field_simp [hN_neC]
        ring
      have h2 :
          ω ^ (-((j : ℤ) * ((p + 2 * n : ℕ) : ℤ))) =
            Complex.exp (((A - B : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ω, A, B, θ, N, s]
        rw [← Complex.exp_int_mul]
        congr 1
        push_cast
        field_simp [hN_neC]
        ring
      rw [h1, h2, exp_add_sub_exp_sub_mul_I]
    set Φ : ℝ :=
      Real.pi * (j : ℝ) * (2 * (p : ℝ) + 2 * (n : ℝ) - 2 + α) / (2 * (2 * (n : ℝ) + 1))
    dsimp only [U]
    rw [hω_sub, hωj, hcpow]
    have hprod :
        ((2 * Real.sin B : ℝ) : ℂ) * (Complex.I * Complex.exp (((A : ℝ) : ℂ) * Complex.I)) *
            ((((2 * Real.cos θ) ^ (1 - α) : ℝ) : ℂ) *
              Complex.exp (((((1 - α) * θ : ℝ) : ℂ)) * Complex.I)) =
          ((((2 * Real.cos θ) ^ (1 - α) * (2 * Real.sin B) : ℝ) : ℂ)) *
            (Complex.I * Complex.exp ((((-Φ : ℝ) : ℂ)) * Complex.I)) := by
      have hexp :
          Complex.exp (((A : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((((1 - α) * θ : ℝ) : ℂ)) * Complex.I) =
            Complex.exp ((((-Φ : ℝ) : ℂ)) * Complex.I) := by
        have hreal : A + (1 - α) * θ = -Φ := by
          dsimp only [A, Φ, θ, N]
          have hN_neR : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hN_neR]
          ring
        rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hreal]
      calc
        ((2 * Real.sin B : ℝ) : ℂ) * (Complex.I * Complex.exp (((A : ℝ) : ℂ) * Complex.I)) *
              ((((2 * Real.cos θ) ^ (1 - α) : ℝ) : ℂ) *
                Complex.exp (((((1 - α) * θ : ℝ) : ℂ)) * Complex.I))
            = ((((2 * Real.cos θ) ^ (1 - α) : ℝ) : ℂ) * ((2 * Real.sin B : ℝ) : ℂ)) *
                (Complex.I *
                  (Complex.exp (((A : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((((1 - α) * θ : ℝ) : ℂ)) * Complex.I))) := by ring
        _ = _ := by
              rw [hexp]
              simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hprod, Complex.re_ofReal_mul]
    have hreI : (Complex.I * Complex.exp ((((-Φ : ℝ) : ℂ)) * Complex.I)).re = Real.sin Φ := by
      rw [Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
    rw [hreI]
    dsimp only [θ, B, N]
    ring
  have hU_conj : ∀ j ∈ Finset.Icc 1 (2 * n), (U (4 * n + 2 - j)).re = (U j).re := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set N : ℝ := 2 * (n : ℝ) + 1
    have hN_pos : 0 < N := by dsimp only [N]; positivity
    set θ : ℝ := Real.pi * (j : ℝ) / (2 * N)
    have hθ_pos : 0 < θ := by
      dsimp only [θ]
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      positivity
    have hθ_lt : θ < Real.pi / 2 := by
      dsimp only [θ, N]
      have hj_lt : (j : ℝ) < 2 * (n : ℝ) + 1 := by exact_mod_cast (by omega : j < 2 * n + 1)
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hωj : ω ^ j = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω, θ, N, s]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hN_pos.ne']
    have hslit : 1 + ω ^ j ∈ Complex.slitPlane := by
      rw [hωj]
      exact one_add_exp_two_mul_I_mem_slitPlane (by linarith) hθ_lt
    have hs_eq : s = 4 * n + 2 := by dsimp only [s]; omega
    have h1 : ω ^ (4 * n + 2 - j) = starRingEnd ℂ (ω ^ j) := by
      dsimp only [ω]
      rw [← hs_eq]
      have hsub := rootOfUnity_zpow_sub_conj (s := s) (by omega) (j := j) (by omega) (1 : ℤ)
      simpa only [mul_one, zpow_natCast] using hsub
    have h2 :
        ω ^ (-(((4 * n + 2 - j : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ))) =
          starRingEnd ℂ (ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ)))) := by
      dsimp only [ω]
      rw [← hs_eq]
      have hsub := rootOfUnity_zpow_sub_conj (s := s) (by omega) (j := j) (by omega)
        (-((p - 1 : ℕ) : ℤ))
      simpa only [mul_neg] using hsub
    have h3 :
        ω ^ (-(((4 * n + 2 - j : ℕ) : ℤ) * ((p + 2 * n : ℕ) : ℤ))) =
          starRingEnd ℂ (ω ^ (-((j : ℤ) * ((p + 2 * n : ℕ) : ℤ)))) := by
      dsimp only [ω]
      rw [← hs_eq]
      have hsub := rootOfUnity_zpow_sub_conj (s := s) (by omega) (j := j) (by omega)
        (-((p + 2 * n : ℕ) : ℤ))
      simpa only [mul_neg] using hsub
    have hUstar : U (4 * n + 2 - j) = starRingEnd ℂ (U j) := by
      dsimp only [U]
      have hadd : 1 + starRingEnd ℂ (ω ^ j) = starRingEnd ℂ (1 + ω ^ j) := by
        rw [map_add, map_one]
      have hsub :
          starRingEnd ℂ (ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ)))) -
              starRingEnd ℂ (ω ^ (-((j : ℤ) * ((p + 2 * n : ℕ) : ℤ)))) =
            starRingEnd ℂ
              (ω ^ (-((j : ℤ) * ((p - 1 : ℕ) : ℤ))) -
                ω ^ (-((j : ℤ) * ((p + 2 * n : ℕ) : ℤ)))) :=
        (map_sub _ _ _).symm
      rw [h1, h2, h3, hsub, hadd, starRingEnd_cpow_ofReal hslit, ← map_mul]
    rw [hUstar, Complex.conj_re]
  have hrange_split :
      (∑ j ∈ Finset.range s, (U j).re) = 2 * ∑ j ∈ Finset.Icc 1 (2 * n), (U j).re := by
    let S1 := Finset.Icc 1 (2 * n)
    let S2 := S1.image (fun j ↦ 4 * n + 2 - j)
    have hS_eq : Finset.range s = insert 0 (insert (2 * n + 1) (S1 ∪ S2)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_Icc, s, S1, S2]
      constructor
      · intro hm
        by_cases hm0 : m = 0
        · exact Or.inl hm0
        · by_cases hmid : m = 2 * n + 1
          · exact Or.inr (Or.inl hmid)
          · by_cases hmlt : m ≤ 2 * n
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, hmlt⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨4 * n + 2 - m, ⟨by omega, by omega⟩, by omega⟩))
      · rintro (rfl | rfl | ⟨hm1, hm2⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
    have hdj0 : (0 : ℕ) ∉ insert (2 * n + 1) (S1 ∪ S2) := by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, S1, S2]
      omega
    have hdjn : 2 * n + 1 ∉ S1 ∪ S2 := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, S1, S2]
      omega
    have hdj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_image, Finset.mem_Icc, S1, S2] at hm1 hm2
      omega
    rw [hS_eq, Finset.sum_insert hdj0, Finset.sum_insert hdjn, Finset.sum_union hdj12]
    have hS2_sum : ∑ j ∈ S2, (U j).re = ∑ j ∈ S1, (U j).re := by
      dsimp only [S2]
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl hU_conj
      · intro a ha b hb hab
        dsimp only [S1] at ha hb
        dsimp only at hab
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
        omega
    rw [hS2_sum, hU0, hUmid]
    ring
  have hparity_split :
      (∑ j ∈ Finset.Icc 1 (2 * n), (U j).re) =
        ∑ j ∈ Finset.range n, (U (2 * j + 1)).re := by
    let O := (Finset.range n).image (fun j ↦ 2 * j + 1)
    let E := (Finset.range n).image (fun j ↦ 2 * (j + 1))
    have hIcc_eq : Finset.Icc 1 (2 * n) = O ∪ E := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range, O, E]
      constructor
      · rintro ⟨hm1, hm2⟩
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · exact Or.inr ⟨k - 1, by omega, by omega⟩
        · exact Or.inl ⟨k, by omega, rfl⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
    have hdjOE : Disjoint O E := by
      rw [Finset.disjoint_left]
      intro m hmO hmE
      simp only [Finset.mem_image, O, E] at hmO hmE
      rcases hmO with ⟨a, _, rfl⟩
      rcases hmE with ⟨b, _, hab⟩
      omega
    rw [hIcc_eq, Finset.sum_union hdjOE]
    have hE_zero : ∑ m ∈ E, (U m).re = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_image, Finset.mem_range, E] at hm
      rcases hm with ⟨j, hj, rfl⟩
      rw [hUj (2 * (j + 1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      have hsin0 : Real.sin (Real.pi * ((2 * (j + 1) : ℕ) : ℝ) / 2) = 0 := by
        have harg : Real.pi * ((2 * (j + 1) : ℕ) : ℝ) / 2 = ((j + 1 : ℕ) : ℝ) * Real.pi := by
          push_cast; ring
        rw [harg]
        exact Real.sin_nat_mul_pi (j + 1)
      rw [hsin0, mul_zero, zero_mul]
    rw [hE_zero, add_zero]
    dsimp only [O]
    rw [Finset.sum_image]
    intro a _ b _ hab
    dsimp only at hab
    omega
  rw [hrange_split, hparity_split]
  have hodd_term : ∀ j ∈ Finset.range n,
      (U (2 * j + 1)).re =
        (2 : ℝ) ^ (2 - α) *
          ((Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (2 * (n : ℝ) + 1)))) ^ (1 - α) *
            (-1 : ℝ) ^ j *
            Real.sin
              (Real.pi * (2 * (j : ℝ) + 1) * (2 * (p : ℝ) + 2 * (n : ℝ) - 2 + α) /
                (2 * (2 * (n : ℝ) + 1)))) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hUj (2 * j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hsin_odd : Real.sin (Real.pi * (2 * (j : ℝ) + 1) / 2) = (-1 : ℝ) ^ j := by
      have harg : Real.pi * (2 * (j : ℝ) + 1) / 2 = Real.pi / 2 + (j : ℝ) * Real.pi := by ring
      rw [harg]
      exact sin_pi_div_two_add_nat_mul_pi j
    rw [hsin_odd]
    have hθ_pos : 0 < Real.pi * (2 * (j : ℝ) + 1) / (2 * (2 * (n : ℝ) + 1)) := by positivity
    have hθ_lt : Real.pi * (2 * (j : ℝ) + 1) / (2 * (2 * (n : ℝ) + 1)) < Real.pi / 2 := by
      have hj_lt : 2 * (j : ℝ) + 1 < 2 * (n : ℝ) + 1 := by
        have : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hj
        linarith
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hcos_nn : 0 ≤ Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (2 * (n : ℝ) + 1))) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩).le
    rw [Real.mul_rpow zero_le_two hcos_nn]
    have hpow2 : 2 * (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (2 - α) := by
      have hadd := Real.rpow_add two_pos (1 : ℝ) (1 - α)
      rw [Real.rpow_one, show (1 : ℝ) + (1 - α) = 2 - α by ring] at hadd
      exact hadd.symm
    calc
      2 * ((2 : ℝ) ^ (1 - α) *
          (Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (2 * (n : ℝ) + 1)))) ^ (1 - α)) *
          (-1 : ℝ) ^ j *
          Real.sin
            (Real.pi * (2 * (j : ℝ) + 1) * (2 * (p : ℝ) + 2 * (n : ℝ) - 2 + α) /
              (2 * (2 * (n : ℝ) + 1)))
          = (2 * (2 : ℝ) ^ (1 - α)) *
              ((Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (2 * (n : ℝ) + 1)))) ^ (1 - α) *
                (-1 : ℝ) ^ j *
                Real.sin
                  (Real.pi * (2 * (j : ℝ) + 1) * (2 * (p : ℝ) + 2 * (n : ℝ) - 2 + α) /
                    (2 * (2 * (n : ℝ) + 1)))) := by ring
      _ = _ := by rw [hpow2]
  rw [Finset.sum_congr rfl hodd_term, ← Finset.mul_sum]
  have hs_cast : (s : ℝ) = 2 * (2 * (n : ℝ) + 1) := by
    dsimp only [s]; push_cast; ring
  have hN_ne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hs_cast]
  have hpre :
      Real.Gamma α * (-1 : ℝ) ^ p *
          ((2 * (2 * (n : ℝ) + 1))⁻¹ * (2 * (2 : ℝ) ^ (2 - α))) =
        ((2 : ℝ) ^ (2 - α) * Real.Gamma α / (2 * (n : ℝ) + 1)) * (-1 : ℝ) ^ p := by
    field_simp [hN_ne]
  calc
    Real.Gamma α * (-1 : ℝ) ^ p *
        ((2 * (2 * (n : ℝ) + 1))⁻¹ * (2 * ((2 : ℝ) ^ (2 - α) *
          ∑ j ∈ Finset.range n,
            (Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (2 * (n : ℝ) + 1)))) ^ (1 - α) *
              (-1 : ℝ) ^ j *
              Real.sin
                (Real.pi * (2 * (j : ℝ) + 1) * (2 * (p : ℝ) + 2 * (n : ℝ) - 2 + α) /
                  (2 * (2 * (n : ℝ) + 1))))))
        = (Real.Gamma α * (-1 : ℝ) ^ p *
            ((2 * (2 * (n : ℝ) + 1))⁻¹ * (2 * (2 : ℝ) ^ (2 - α)))) *
          ∑ j ∈ Finset.range n,
            (Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * (2 * (n : ℝ) + 1)))) ^ (1 - α) *
              (-1 : ℝ) ^ j *
              Real.sin
                (Real.pi * (2 * (j : ℝ) + 1) * (2 * (p : ℝ) + 2 * (n : ℝ) - 2 + α) /
                  (2 * (2 * (n : ℝ) + 1))) := by ring
    _ = _ := by rw [hpre]

/-! ### Closed-form check at $l = 4, p = 2, \alpha = 1/2$ -/

/-- Closed formula for $S_{2,4}(\alpha)$ (`0 < α < 1`) from `caputoS_even` at `n = 2, p = 2`. -/
theorem caputoS_four_two {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    caputoS α 4 2 =
      (Real.Gamma α * (2 : ℝ) ^ (-α) / 2) *
        (1 + 2 * (Real.cos (Real.pi / 4)) ^ (1 - α) * Real.cos (Real.pi * (α + 1) / 4)) := by
  have h := caputoS_even hα0 hα1 (n := 2) (p := 2) (by omega) (by omega) (by omega)
  simp only [Finset.Icc_self, Finset.sum_singleton] at h
  have hc1 : Real.pi * ((1 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by
    norm_num
  have hc2 :
      Real.pi * ((1 : ℕ) : ℝ) * (2 * ((2 : ℕ) : ℝ) + α - 3) / (2 * ((2 : ℕ) : ℝ)) =
        Real.pi * (α + 1) / 4 := by
    norm_num; ring
  rw [hc1, hc2] at h
  rw [show 2 * 2 = 4 by rfl] at h
  rw [h]
  simp only [Nat.cast_ofNat, pow_two, neg_one_mul, neg_neg, mul_one, mul_assoc]

/-- Exact closed form for $S_{2,4}(1/2)$:
`S_{2,4}(1/2) = (√π · 2^{-1/2} / 2) (1 + 2 (cos(π/4))^{1/2} cos(3π/8))`. -/
theorem caputoS_four_two_half :
    caputoS (1 / 2) 4 2 =
      (Real.sqrt Real.pi * (2 : ℝ) ^ (-(1 / 2 : ℝ)) / 2) *
        (1 + 2 * (Real.cos (Real.pi / 4)) ^ (1 / 2 : ℝ) * Real.cos (3 * Real.pi / 8)) := by
  rw [caputoS_four_two (by norm_num) (by norm_num), Real.Gamma_one_half_eq]
  have h1 : (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have h2 : Real.pi * ((1 / 2 : ℝ) + 1) / 4 = 3 * Real.pi / 8 := by ring
  rw [h1, h2]

/-- Numerical enclosure `1.029 < S_{2,4}(1/2) < 1.031` (specifically `S_{2,4}(1/2) ≈ 1.029970`). -/
theorem caputoS_four_two_half_bounds :
    1.029 < caputoS (1 / 2) 4 2 ∧ caputoS (1 / 2) 4 2 < 1.031 := by
  rw [caputoS_four_two_half]
  set c1 : ℝ := (Real.cos (Real.pi / 4)) ^ (1 / 2 : ℝ)
  set c2 : ℝ := Real.cos (3 * Real.pi / 8)
  have hc1_nonneg : 0 ≤ c1 := Real.rpow_nonneg (by rw [Real.cos_pi_div_four]; positivity) _
  have hc2_nonneg : 0 ≤ c2 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hprod_nonneg : 0 ≤ 2 * c1 * c2 := by positivity
  have hc1_sq : c1 ^ 2 = Real.sqrt 2 / 2 := by
    dsimp only [c1]
    rw [Real.cos_pi_div_four, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  have hc2_sq : c2 ^ 2 = (2 - Real.sqrt 2) / 4 := by
    dsimp only [c2]
    have hcos_sq := Real.cos_sq (3 * Real.pi / 8)
    have h2x : 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 := by ring
    rw [h2x, Real.cos_pi_sub, Real.cos_pi_div_four] at hcos_sq
    linarith
  have hprod_sq : (2 * c1 * c2) ^ 2 = Real.sqrt 2 - 1 := by
    calc
      (2 * c1 * c2) ^ 2 = 4 * c1 ^ 2 * c2 ^ 2 := by ring
      _ = 4 * (Real.sqrt 2 / 2) * ((2 - Real.sqrt 2) / 4) := by rw [hc1_sq, hc2_sq]
      _ = (2 * Real.sqrt 2 - (Real.sqrt 2) ^ 2) / 2 := by ring
      _ = Real.sqrt 2 - 1 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hsqrt2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 1.4143 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4143)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hprod_gt : (0.6435 : ℝ) < 2 * c1 * c2 := by
    nlinarith [sq_nonneg (2 * c1 * c2 - 0.6435)]
  have hprod_lt : 2 * c1 * c2 < 0.6437 := by
    nlinarith [sq_nonneg (2 * c1 * c2 - 0.6437)]
  have hsqrtPi_gt : (1.7724 : ℝ) < Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7724)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d4])
  have hsqrtPi_lt : Real.sqrt Real.pi < 1.7725 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7725)]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_d4])
  have h2pow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) / 2 = Real.sqrt 2 / 4 := by
    rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    linarith
  rw [mul_div_assoc (Real.sqrt Real.pi), h2pow]
  have hpre_gt : (1.7724 * 1.4142 / 4 : ℝ) < Real.sqrt Real.pi * (Real.sqrt 2 / 4) := by
    nlinarith
  have hpre_lt : Real.sqrt Real.pi * (Real.sqrt 2 / 4) < 1.7725 * 1.4143 / 4 := by
    nlinarith
  constructor <;> nlinarith

/-- Refutation of the claimed numerical value `1.309697` for `S_{2,4}(1/2)`:
`S_{2,4}(1/2) ≠ 1.309697`. -/
theorem caputoS_four_two_half_ne_claimed : caputoS (1 / 2) 4 2 ≠ 1.309697 := by
  have h := caputoS_four_two_half_bounds.2
  linarith

end Papers.arxiv_2209_15462
