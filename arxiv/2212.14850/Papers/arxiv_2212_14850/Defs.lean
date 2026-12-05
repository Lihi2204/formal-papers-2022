module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Hyekyung Kim (Hye Kyung Kim),
   and Taekyun Kim, "Some identities on generalized harmonic numbers and generalized harmonic
   functions", arXiv:2212.14850 (v1), https://arxiv.org/abs/2212.14850.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Binomial

import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized Harmonic Functions and Beta Sequences

This module defines and establishes basic analytic and combinatorial properties of the generalized
harmonic function $H_n(x, \alpha)$ and the shifted beta integral sequence $F_n(x)$ used to derive
identities connecting generalized harmonic numbers, generalized harmonic functions, and binomial
sums.

## Main declarations

- `Papers.arxiv_2212_14850.genHarmonicFun`: the generalized harmonic function
  $H_n(x, \alpha) = \sum_{k=0}^n \frac{1}{(k + x + 1)^\alpha}$ for $n, \alpha \in \mathbb{N}$
  and $x \in \mathbb{R}$.
- `Papers.arxiv_2212_14850.genHarmonicFun_zero_x`,
  `Papers.arxiv_2212_14850.genHarmonicFun_zero_x_one`: specialization at $x = 0$ to
  `Harmonic.genHarmonic` and classical `harmonic`.
- `Papers.arxiv_2212_14850.hasDerivAt_genHarmonicFun`,
  `Papers.arxiv_2212_14850.deriv_genHarmonicFun`,
  `Papers.arxiv_2212_14850.contDiffAt_genHarmonicFun`,
  `Papers.arxiv_2212_14850.iteratedDeriv_genHarmonicFun_one`: derivatives and smoothness of
  $x \mapsto H_n(x, \alpha)$ on $(-1, \infty)$.
- `Papers.arxiv_2212_14850.betaSeq`: the beta sequence
  $F_n(x) = \int_0^1 (1 - t)^n t^x \, dt$.
- `Papers.arxiv_2212_14850.betaSeq_eq_beta`,
  `Papers.arxiv_2212_14850.betaSeq_eq_gamma_div`,
  `Papers.arxiv_2212_14850.betaSeq_eq_factorial_div_prod`,
  `Papers.arxiv_2212_14850.betaSeq_eq_one_div_choose`,
  `Papers.arxiv_2212_14850.betaSeq_eq_sum_choose`: Euler beta, Gamma, factorial-product,
  generalized binomial, and alternating binomial sum representations of $F_n(x)$ for $x > -1$.
- `Papers.arxiv_2212_14850.contDiffAt_betaSeq`: smoothness of $F_n$ on $(-1, \infty)$.

## Source correspondence

- `main.tex`, Section 2 (`\eqref{11}`):
  `Papers.arxiv_2212_14850.genHarmonicFun`, `Papers.arxiv_2212_14850.genHarmonicFun_def`,
  `Papers.arxiv_2212_14850.genHarmonicFun_zero_left`,
  `Papers.arxiv_2212_14850.genHarmonicFun_succ`,
  `Papers.arxiv_2212_14850.genHarmonicFun_zero_right`,
  `Papers.arxiv_2212_14850.genHarmonicFun_zero_x`,
  `Papers.arxiv_2212_14850.genHarmonicFun_zero_x_one`,
  `Papers.arxiv_2212_14850.genHarmonicFun_pos`,
  `Papers.arxiv_2212_14850.genHarmonicFun_le_genHarmonic`
- `main.tex`, Section 2 (`\eqref{12}`):
  `Papers.arxiv_2212_14850.hasDerivAt_genHarmonicFun`,
  `Papers.arxiv_2212_14850.deriv_genHarmonicFun`,
  `Papers.arxiv_2212_14850.contDiffAt_genHarmonicFun`,
  `Papers.arxiv_2212_14850.iteratedDeriv_genHarmonicFun_one`
- `main.tex`, Section 2 (`\eqref{13}`):
  `Papers.arxiv_2212_14850.betaSeq`, `Papers.arxiv_2212_14850.betaSeq_def`,
  `Papers.arxiv_2212_14850.betaSeq_eq_beta`, `Papers.arxiv_2212_14850.betaSeq_eq_gamma_div`,
  `Papers.arxiv_2212_14850.betaSeq_eq_factorial_div_prod`,
  `Papers.arxiv_2212_14850.ringChoose_mul_add_one_eq_prod_div_factorial`,
  `Papers.arxiv_2212_14850.ringChoose_mul_add_one_pos`,
  `Papers.arxiv_2212_14850.ringChoose_zero_mul_one`,
  `Papers.arxiv_2212_14850.betaSeq_eq_one_div_choose`,
  `Papers.arxiv_2212_14850.betaSeq_zero_x`, `Papers.arxiv_2212_14850.contDiffAt_betaSeq`
- `main.tex`, Section 2 (`\eqref{14}`):
  `Papers.arxiv_2212_14850.betaSeq_eq_sum_choose`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_14850

open scoped Nat Topology

/-! ### Generalized Harmonic Function -/

/-- For $n \in \mathbb{N}$, $x \in \mathbb{R}$, and $\alpha \in \mathbb{N}$, the generalized
harmonic function $H_n(x, \alpha)$ is the finite sum
$\sum_{k=0}^n \frac{1}{(k + x + 1)^\alpha}$. -/
noncomputable def genHarmonicFun (n : ℕ) (x : ℝ) (α : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + x + 1) ^ α

/-- Unfolding equation for `genHarmonicFun`. -/
theorem genHarmonicFun_def (n : ℕ) (x : ℝ) (α : ℕ) :
    genHarmonicFun n x α = ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + x + 1) ^ α := by
  unfold genHarmonicFun; rfl

/-- At $n = 0$, $H_0(x, \alpha) = \frac{1}{(x + 1)^\alpha}$. -/
@[simp, grind =]
lemma genHarmonicFun_zero_left (x : ℝ) (α : ℕ) :
    genHarmonicFun 0 x α = 1 / (x + 1) ^ α := by
  rw [genHarmonicFun_def, Finset.sum_range_one, Nat.cast_zero, zero_add]

/-- Step recursion $H_{n+1}(x, \alpha) = H_n(x, \alpha) + \frac{1}{(n + x + 2)^\alpha}$. -/
lemma genHarmonicFun_succ (n : ℕ) (x : ℝ) (α : ℕ) :
    genHarmonicFun (n + 1) x α = genHarmonicFun n x α + 1 / ((n : ℝ) + x + 2) ^ α := by
  rw [genHarmonicFun_def, Finset.sum_range_succ, ← genHarmonicFun_def]
  congr 3
  push_cast
  ring

/-- At $\alpha = 0$, $H_n(x, 0) = n + 1$ for every $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
@[simp, grind =]
lemma genHarmonicFun_zero_right (n : ℕ) (x : ℝ) :
    genHarmonicFun n x 0 = (n : ℝ) + 1 := by
  simp [genHarmonicFun_def]

/-- At $x = 0$, $H_n(0, \alpha)$ coincides with the generalized harmonic number
$H_{n+1,\alpha}$. -/
theorem genHarmonicFun_zero_x (n α : ℕ) :
    genHarmonicFun n 0 α = Harmonic.genHarmonic (n + 1) (α : ℝ) := by
  rw [genHarmonicFun_def, Harmonic.genHarmonic_natCast_eq_sum_range]
  simp only [add_zero]

/-- At $x = 0$ and $\alpha = 1$, $H_n(0, 1)$ coincides with the harmonic number $H_{n+1}$. -/
theorem genHarmonicFun_zero_x_one (n : ℕ) :
    genHarmonicFun n 0 1 = (harmonic (n + 1) : ℝ) := by
  rw [genHarmonicFun_zero_x, Nat.cast_one, Harmonic.genHarmonic_one]

/-- For $x > -1$, every term of $H_n(x, \alpha)$ is positive, so $0 < H_n(x, \alpha)$. -/
theorem genHarmonicFun_pos (n : ℕ) {x : ℝ} (hx : -1 < x) (α : ℕ) :
    0 < genHarmonicFun n x α := by
  rw [genHarmonicFun_def]
  refine Finset.sum_pos (fun k _ ↦ ?_) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  have hk : 0 < (k : ℝ) + x + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  positivity

/-- For $x \ge 0$, $H_n(x, \alpha) \le H_{n+1,\alpha}$. -/
theorem genHarmonicFun_le_genHarmonic (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (α : ℕ) :
    genHarmonicFun n x α ≤ Harmonic.genHarmonic (n + 1) (α : ℝ) := by
  rw [genHarmonicFun_def, Harmonic.genHarmonic_natCast_eq_sum_range]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact one_div_le_one_div_of_le (pow_pos hk α) (pow_le_pow_left₀ hk.le (by linarith) α)

/-- For $x > -1$, the function $t \mapsto H_n(t, \alpha)$ is differentiable at $x$ with
derivative $-\alpha H_n(x, \alpha + 1)$. -/
theorem hasDerivAt_genHarmonicFun (n : ℕ) {x : ℝ} (hx : -1 < x) (α : ℕ) :
    HasDerivAt (fun t ↦ genHarmonicFun n t α) (-(α : ℝ) * genHarmonicFun n x (α + 1)) x := by
  have hfun : (fun t ↦ genHarmonicFun n t α) =
      fun t ↦ ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + t + 1) ^ α := by
    ext t
    exact genHarmonicFun_def n t α
  rw [hfun, genHarmonicFun_def, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hk : 0 < (k : ℝ) + x + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) + t + 1) 1 x := by
    simpa using ((hasDerivAt_id x).const_add (k : ℝ)).add_const 1
  have hpow : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) + t + 1) ^ α)
      ((α : ℝ) * ((k : ℝ) + x + 1) ^ (α - 1) * 1) x := hlin.pow α
  have hinv := (hasDerivAt_const x (1 : ℝ)).div hpow (pow_ne_zero α hk.ne')
  refine hinv.congr_deriv ?_
  cases α with
  | zero => simp
  | succ β =>
    have hne : (k : ℝ) + x + 1 ≠ 0 := hk.ne'
    simp only [Nat.add_sub_cancel, zero_mul, one_mul, zero_sub]
    field_simp [hne]
    ring

/-- For $x > -1$, the derivative of $t \mapsto H_n(t, \alpha)$ at $x$ is
$-\alpha H_n(x, \alpha + 1)$. -/
theorem deriv_genHarmonicFun (n : ℕ) {x : ℝ} (hx : -1 < x) (α : ℕ) :
    deriv (fun t ↦ genHarmonicFun n t α) x = -(α : ℝ) * genHarmonicFun n x (α + 1) :=
  (hasDerivAt_genHarmonicFun n hx α).deriv

/-- For $x > -1$, the function $t \mapsto H_n(t, \alpha)$ is $C^m$ at $x$ for any smoothness
order $m$. -/
theorem contDiffAt_genHarmonicFun {m : WithTop ℕ∞} (n : ℕ) {x : ℝ} (hx : -1 < x) (α : ℕ) :
    ContDiffAt ℝ m (fun t ↦ genHarmonicFun n t α) x := by
  have hfun : (fun t ↦ genHarmonicFun n t α) =
      fun t ↦ ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + t + 1) ^ α := by
    ext t
    exact genHarmonicFun_def n t α
  rw [hfun]
  refine ContDiffAt.sum fun k _ ↦ ?_
  have hk : 0 < (k : ℝ) + x + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact contDiffAt_const.div
    (((contDiffAt_const.add contDiffAt_id).add contDiffAt_const).pow α) (pow_ne_zero α hk.ne')

/-- For $x > -1$, the $l$-th iterated derivative of $t \mapsto H_n(t, 1)$ at $x$ equals
$l! (-1)^l H_n(x, l + 1)$. -/
theorem iteratedDeriv_genHarmonicFun_one (l n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv l (fun t ↦ genHarmonicFun n t 1) x =
      (l ! : ℝ) * (-1 : ℝ) ^ l * genHarmonicFun n x (l + 1) := by
  have hfun : (fun t ↦ genHarmonicFun n t 1) =
      fun t ↦ ∑ k ∈ Finset.range (n + 1), 1 / (t + ((k : ℝ) + 1)) := by
    ext t
    rw [genHarmonicFun_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_one]
    ring_nf
  rw [hfun, iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_comp_add_const, TauCeti.iteratedDeriv_const_div]
    rw [genHarmonicFun_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show x + ((k : ℝ) + 1) = (k : ℝ) + x + 1 by ring]
    ring
  · intro k _
    have hk : x + ((k : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hk

/-! ### Beta Sequence -/

/-- For $n \in \mathbb{N}$ and $x \in \mathbb{R}$, the beta sequence $F_n(x)$ is the interval
integral $\int_0^1 (1 - t)^n t^x \, dt$. -/
noncomputable def betaSeq (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) ^ n * t ^ x

/-- Unfolding equation for `betaSeq`. -/
theorem betaSeq_def (n : ℕ) (x : ℝ) :
    betaSeq n x = ∫ t in (0 : ℝ)..1, (1 - t) ^ n * t ^ x := by
  unfold betaSeq; rfl

/-- For $x > -1$, $F_n(x) = B(x + 1, n + 1)$. -/
theorem betaSeq_eq_beta (n : ℕ) {x : ℝ} (hx : -1 < x) :
    betaSeq n x = ProbabilityTheory.beta (x + 1) (n + 1 : ℝ) := by
  have hx1 : 0 < x + 1 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [betaSeq_def, ← TauCeti.integral_rpow_mul_one_sub_rpow hx1 hn1]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [add_sub_cancel_right, add_sub_cancel_right, Real.rpow_natCast, mul_comm]

/-- For $x > -1$, $F_n(x) = \frac{\Gamma(x + 1) \Gamma(n + 1)}{\Gamma(x + n + 2)}$. -/
theorem betaSeq_eq_gamma_div (n : ℕ) {x : ℝ} (hx : -1 < x) :
    betaSeq n x =
      Real.Gamma (x + 1) * Real.Gamma (n + 1 : ℝ) / Real.Gamma (x + (n : ℝ) + 2) := by
  rw [betaSeq_eq_beta n hx, ProbabilityTheory.beta]
  congr 2
  ring

/-- For $x > -1$, $F_n(x) = \frac{n!}{\prod_{k=0}^n (x + k + 1)}$. -/
theorem betaSeq_eq_factorial_div_prod (n : ℕ) {x : ℝ} (hx : -1 < x) :
    betaSeq n x = (n ! : ℝ) / ∏ k ∈ Finset.range (n + 1), (x + (k : ℝ) + 1) := by
  induction n with
  | zero =>
    have hΓ : Real.Gamma (x + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ2 : Real.Gamma (x + 2) = (x + 1) * Real.Gamma (x + 1) := by
      rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    rw [betaSeq_eq_gamma_div 0 hx, Nat.cast_zero, zero_add, add_zero, Real.Gamma_one, mul_one,
      hΓ2, Nat.factorial_zero, Nat.cast_one, Finset.prod_range_one, Nat.cast_zero, add_zero]
    field_simp [hΓ]
  | succ n ih =>
    have hΓn : Real.Gamma (x + (n : ℝ) + 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    have hprod : (∏ k ∈ Finset.range (n + 1), (x + (k : ℝ) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hΓn1 : Real.Gamma ((n : ℝ) + 2) = ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := by
      rw [show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring,
        Real.Gamma_add_one (by positivity : (n : ℝ) + 1 ≠ 0)]
    have hΓx : Real.Gamma (x + (n : ℝ) + 3) =
        (x + (n : ℝ) + 2) * Real.Gamma (x + (n : ℝ) + 2) := by
      rw [show x + (n : ℝ) + 3 = (x + (n : ℝ) + 2) + 1 by ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    have hstep : betaSeq (n + 1) x = ((n : ℝ) + 1) / (x + (n : ℝ) + 2) * betaSeq n x := by
      rw [betaSeq_eq_gamma_div (n + 1) hx, betaSeq_eq_gamma_div n hx, Nat.cast_add, Nat.cast_one,
        show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
        show x + ((n : ℝ) + 1) + 2 = x + (n : ℝ) + 3 by ring, hΓn1, hΓx]
      field_simp [hΓn]
    have hne : x + (n : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hstep, ih, Nat.factorial_succ, Nat.cast_mul]
    conv_rhs => rw [Finset.prod_range_succ]
    push_cast
    rw [show x + ((n : ℝ) + 1) + 1 = x + (n : ℝ) + 2 by ring]
    field_simp [hprod, hne]

private lemma smeval_descPochhammer_eq_prod_range (n : ℕ) (r : ℝ) :
    (_root_.descPochhammer ℤ n).smeval r = ∏ j ∈ Finset.range n, (r - (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [_root_.descPochhammer_succ_right, Polynomial.smeval_mul, ih,
      Finset.prod_range_succ, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]

/-- Identity connecting the generalized binomial coefficient $\binom{x + n + 1}{n}$ to the
rising product $\prod_{k=0}^n (x + k + 1) / n!$. -/
theorem ringChoose_mul_add_one_eq_prod_div_factorial (n : ℕ) (x : ℝ) :
    Ring.choose (x + (n : ℝ) + 1) n * (x + 1) =
      (∏ k ∈ Finset.range (n + 1), (x + (k : ℝ) + 1)) / (n ! : ℝ) := by
  rw [Ring.choose_eq_smul, smeval_descPochhammer_eq_prod_range, smul_eq_mul]
  have hprod : (∏ j ∈ Finset.range n, (x + (n : ℝ) + 1 - (j : ℝ))) =
      ∏ k ∈ Finset.range n, (x + ((k + 1 : ℕ) : ℝ) + 1) := by
    rw [← Finset.prod_range_reflect (fun j ↦ x + (n : ℝ) + 1 - (j : ℝ)) n]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    push_cast
    ring
  have hfull : (x + 1) * ∏ k ∈ Finset.range n, (x + ((k + 1 : ℕ) : ℝ) + 1) =
      ∏ k ∈ Finset.range (n + 1), (x + (k : ℝ) + 1) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  rw [hprod, mul_assoc, mul_comm _ (x + 1), hfull, inv_mul_eq_div]

/-- For $x > -1$, $\binom{x + n + 1}{n} (x + 1) > 0$. -/
theorem ringChoose_mul_add_one_pos (n : ℕ) {x : ℝ} (hx : -1 < x) :
    0 < Ring.choose (x + (n : ℝ) + 1) n * (x + 1) := by
  rw [ringChoose_mul_add_one_eq_prod_div_factorial]
  exact div_pos (Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    (Nat.cast_pos.mpr (Nat.factorial_pos n))

/-- At $x = 0$, $\binom{n + 1}{n} (0 + 1) = n + 1$. -/
theorem ringChoose_zero_mul_one (n : ℕ) :
    Ring.choose (0 + (n : ℝ) + 1) n * (0 + 1) = (n : ℝ) + 1 := by
  rw [ringChoose_mul_add_one_eq_prod_div_factorial]
  have hprod : (∏ k ∈ Finset.range (n + 1), ((0 : ℝ) + (k : ℝ) + 1)) = ((n + 1)! : ℝ) := by
    have hcast : (∏ k ∈ Finset.range (n + 1), ((0 : ℝ) + (k : ℝ) + 1)) =
        ((∏ k ∈ Finset.range (n + 1), (k + 1) : ℕ) : ℝ) := by
      push_cast
      simp_rw [zero_add]
    rw [hcast, Finset.prod_range_add_one_eq_factorial]
  have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hprod, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hfact]

/-- For $x > -1$, $F_n(x) = \frac{1}{\binom{x + n + 1}{n} (x + 1)}$. -/
theorem betaSeq_eq_one_div_choose (n : ℕ) {x : ℝ} (hx : -1 < x) :
    betaSeq n x = 1 / (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) := by
  rw [betaSeq_eq_factorial_div_prod n hx, ringChoose_mul_add_one_eq_prod_div_factorial, one_div_div]

/-- For $x > -1$, $F_n(x) = \sum_{k=0}^n \binom{n}{k} (-1)^k \frac{1}{x + k + 1}$. -/
theorem betaSeq_eq_sum_choose (n : ℕ) {x : ℝ} (hx : -1 < x) :
    betaSeq n x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k / (x + (k : ℝ) + 1) := by
  rw [betaSeq_def]
  have hcongr : ∫ t in (0 : ℝ)..1, (1 - t) ^ n * t ^ x =
      ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * t ^ (x + (k : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    have hpow : (1 - t) ^ n =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k * t ^ k := by
      rw [show (1 - t : ℝ) = (-t) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_pow]
      ring
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← Real.rpow_natCast t k, ← Real.rpow_add ht0, add_comm (k : ℝ) x]
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxk : -1 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hxk), Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero, mul_div_assoc', mul_one, add_assoc]
  · intro k _
    have hxk : -1 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (intervalIntegral.intervalIntegrable_rpow' hxk).const_mul _

/-- At $x = 0$, $F_n(0) = \frac{1}{n + 1}$. -/
theorem betaSeq_zero_x (n : ℕ) : betaSeq n 0 = 1 / ((n : ℝ) + 1) := by
  rw [betaSeq_eq_one_div_choose n (by norm_num : (-1 : ℝ) < 0), ringChoose_zero_mul_one]

/-- For $x > -1$, the beta sequence $F_n$ is $C^m$ at $x$ for any smoothness order $m$. -/
theorem contDiffAt_betaSeq {m : WithTop ℕ∞} (n : ℕ) {x : ℝ} (hx : -1 < x) :
    ContDiffAt ℝ m (betaSeq n) x := by
  have hEq : betaSeq n =ᶠ[𝓝 x]
      fun t ↦ (n ! : ℝ) / ∏ k ∈ Finset.range (n + 1), (t + (k : ℝ) + 1) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact betaSeq_eq_factorial_div_prod n ht
  refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
  have hprod_ne : (∏ k ∈ Finset.range (n + 1), (x + (k : ℝ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact contDiffAt_const.div
    (contDiffAt_prod fun k _ ↦ (contDiffAt_id.add contDiffAt_const).add contDiffAt_const)
    hprod_ne

end Papers.arxiv_2212_14850
