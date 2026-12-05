module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, V. M. Chacko, "A
   Stress-Strength Reliability Model using Exponential-Gamma(3,$\lambda$) Distribution",
   arXiv:2212.07940 (v1), https://arxiv.org/abs/2212.07940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07940.Distribution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maximum Likelihood Estimation for the Exponential-Gamma$(3, \lambda)$ Stress-Strength Model

This file formalizes Section 3 of Thomas and Chacko (2022) on maximum likelihood estimation for
independent samples $x_1, \dots, x_n \sim EGD(3, \lambda_1)$ and
$y_1, \dots, y_m \sim EGD(3, \lambda_2)$. It establishes the closed-form likelihood and
log-likelihood identities, derives the score equations and second derivatives (negative Hessian),
proves strict concavity of the single-sample log-likelihood and strict antitonicity of the score on
$(0, \infty)$, establishes existence, uniqueness, strict maximization, and Borel measurability of
the maximum likelihood estimator `egdMLE`.

## Main declarations

- `Papers.«arxiv-2212.07940».egdLikelihood1`, `Papers.«arxiv-2212.07940».egdLikelihood`,
  `Papers.«arxiv-2212.07940».egdLikelihood_eq_formula`: one- and two-sample likelihood functions
  and closed-form expression.
- `Papers.«arxiv-2212.07940».egdLogLik1`, `Papers.«arxiv-2212.07940».egdLogLik`,
  `Papers.«arxiv-2212.07940».log_egdLikelihood_eq_egdLogLik`: one- and two-sample log-likelihoods.
- `Papers.«arxiv-2212.07940».egdScoreTerm`, `Papers.«arxiv-2212.07940».egdScore1`,
  `Papers.«arxiv-2212.07940».egdNegHessTerm`, `Papers.«arxiv-2212.07940».egdNegHess1`:
  score and negative second derivative of the log-likelihood, together with exact derivatives
  `hasDerivAt_egdLogLik1`, `hasDerivAt_egdScore1`, `hasDerivAt_egdLogLik_fst`, and
  `hasDerivAt_egdLogLik_snd`.
- `Papers.«arxiv-2212.07940».strictAntiOn_egdScore1`,
  `Papers.«arxiv-2212.07940».strictConcaveOn_egdLogLik1`: strict antitonicity of the score and
  strict concavity of the log-likelihood on $(0, \infty)$.
- `Papers.«arxiv-2212.07940».existsUnique_mle_of_pos`, `Papers.«arxiv-2212.07940».egdMLE`,
  `Papers.«arxiv-2212.07940».egdLogLik1_lt_egdMLE`, `Papers.«arxiv-2212.07940».measurable_egdMLE`:
  existence, uniqueness, strict global optimality, and measurability of the MLE.

## Source correspondence

- `main.tex` (`arXiv:2212.07940v1`):
  - Section 3 (`\eqref{likeliegdss}`, `\eqref{loglssegd}`, lines 107–129): `egdLikelihood`,
    `egdLikelihood_eq_formula`, `egdLogLik`, `log_egdLikelihood_eq_egdLogLik`, `egdScore1`,
    `egdScore1_eq_paper`, `egdNegHess1`, `egdNegHess1_eq_neg_paper`, `hasDerivAt_egdLogLik1`,
    `hasDerivAt_egdScore1`.
-/

namespace Papers.arxiv_2212_07940

open Real

public section

/-- One-sample likelihood function for `n` observations `x` at parameter `r`. -/
noncomputable def egdLikelihood1 {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∏ i, egdPDFReal r (x i)

lemma egdLikelihood1_def {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    egdLikelihood1 x r = ∏ i, egdPDFReal r (x i) := by
  rfl

/-- Two-sample likelihood function for samples `x` (size `n`) and `y` (size `m`) at `(l1, l2)`. -/
noncomputable def egdLikelihood {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (l1 l2 : ℝ) : ℝ :=
  egdLikelihood1 x l1 * egdLikelihood1 y l2

lemma egdLikelihood_def {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (l1 l2 : ℝ) :
    egdLikelihood x y l1 l2 = egdLikelihood1 x l1 * egdLikelihood1 y l2 := by
  rfl

private lemma egdLikelihood1_eq_formula {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {r : ℝ}
    (hr : 0 < r) :
    egdLikelihood1 x r =
      (r ^ (2 * n) / (1 + r) ^ n) * Real.exp (-r * ∑ i, x i) * ∏ i, (1 + r / 2 * x i ^ 2) := by
  rw [egdLikelihood1_def]
  have hterm : ∀ i, egdPDFReal r (x i) =
      (r ^ 2 / (1 + r)) * (1 + r / 2 * x i ^ 2) * Real.exp (-(r * x i)) := fun i ↦
    egdPDFReal_of_nonneg (hx i)
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : 1 + r ≠ 0 := by linarith
  have hexp : ∏ i : Fin n, Real.exp (-(r * x i)) = Real.exp (-r * ∑ i, x i) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [neg_mul]
  rw [hexp, div_pow, ← pow_mul]
  ring

/-- Closed-form expression for the two-sample likelihood `egdLikelihood` on nonnegative observations
with positive parameters. -/
theorem egdLikelihood_eq_formula {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ} {l1 l2 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    egdLikelihood x y l1 l2 =
      (l1 ^ (2 * n) / (1 + l1) ^ n) * Real.exp (-l1 * ∑ i, x i) *
        (l2 ^ (2 * m) / (1 + l2) ^ m) * Real.exp (-l2 * ∑ j, y j) *
        (∏ i, (1 + l1 / 2 * x i ^ 2)) * (∏ j, (1 + l2 / 2 * y j ^ 2)) := by
  rw [egdLikelihood_def, egdLikelihood1_eq_formula hx hl1, egdLikelihood1_eq_formula hy hl2]
  ring

/-- One-sample log-likelihood function for observations `x` at parameter `r`. -/
noncomputable def egdLogLik1 {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  2 * n * Real.log r - n * Real.log (1 + r) - r * ∑ i, x i + ∑ i, Real.log (1 + r / 2 * x i ^ 2)

lemma egdLogLik1_def {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    egdLogLik1 x r =
      2 * n * Real.log r - n * Real.log (1 + r) - r * ∑ i, x i +
        ∑ i, Real.log (1 + r / 2 * x i ^ 2) := by
  rfl

/-- Two-sample log-likelihood function for samples `x` and `y` at `(l1, l2)`. -/
noncomputable def egdLogLik {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (l1 l2 : ℝ) : ℝ :=
  egdLogLik1 x l1 + egdLogLik1 y l2

lemma egdLogLik_def {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (l1 l2 : ℝ) :
    egdLogLik x y l1 l2 = egdLogLik1 x l1 + egdLogLik1 y l2 := by
  rfl

private lemma log_egdLikelihood1_eq_egdLogLik1 {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {r : ℝ}
    (hr : 0 < r) :
    Real.log (egdLikelihood1 x r) = egdLogLik1 x r := by
  rw [egdLikelihood1_eq_formula hx hr, egdLogLik1_def]
  have hr_ne : r ≠ 0 := hr.ne'
  have hr1 : 1 + r ≠ 0 := by linarith
  have hpow_ne : r ^ (2 * n) / (1 + r) ^ n ≠ 0 := by positivity
  have hexp_ne : Real.exp (-r * ∑ i, x i) ≠ 0 := Real.exp_ne_zero _
  have hprod_ne : ∏ i, (1 + r / 2 * x i ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  rw [Real.log_mul (mul_ne_zero hpow_ne hexp_ne) hprod_ne,
    Real.log_mul hpow_ne hexp_ne,
    Real.log_div (pow_ne_zero _ hr_ne) (pow_ne_zero _ hr1),
    Real.log_pow, Real.log_pow, Real.log_exp,
    Real.log_prod fun i _ ↦ by positivity]
  push_cast
  ring

/-- Log-likelihood identity `Real.log (egdLikelihood x y l1 l2) = egdLogLik x y l1 l2` for
nonnegative samples and positive parameters. -/
theorem log_egdLikelihood_eq_egdLogLik {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ} {l1 l2 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    Real.log (egdLikelihood x y l1 l2) = egdLogLik x y l1 l2 := by
  have hpos1 : egdLikelihood1 x l1 ≠ 0 := by
    rw [egdLikelihood1_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (egdPDFReal_pos hl1 (hx i)).ne'
  have hpos2 : egdLikelihood1 y l2 ≠ 0 := by
    rw [egdLikelihood1_def]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (egdPDFReal_pos hl2 (hy j)).ne'
  rw [egdLikelihood_def, Real.log_mul hpos1 hpos2, egdLogLik_def,
    log_egdLikelihood1_eq_egdLogLik1 hx hl1, log_egdLikelihood1_eq_egdLogLik1 hy hl2]

/-- Single-observation score contribution for the $EGD(3, r)$ log-likelihood. -/
noncomputable def egdScoreTerm (r x : ℝ) : ℝ :=
  2 / r - 1 / (1 + r) - x + x ^ 2 / (2 * (1 + r / 2 * x ^ 2))

lemma egdScoreTerm_def (r x : ℝ) :
    egdScoreTerm r x = 2 / r - 1 / (1 + r) - x + x ^ 2 / (2 * (1 + r / 2 * x ^ 2)) := by
  rfl

/-- One-sample score function $\partial \ell / \partial r$ for observations `x` at parameter `r`. -/
noncomputable def egdScore1 {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ i, egdScoreTerm r (x i)

lemma egdScore1_def {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    egdScore1 x r = ∑ i, egdScoreTerm r (x i) := by
  rfl

/-- Expanded formula for `egdScore1` matching Section 3 of the paper. -/
theorem egdScore1_eq_paper {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    egdScore1 x r =
      2 * n / r - n / (1 + r) - ∑ i, x i + ∑ i, x i ^ 2 / (2 * (1 + r / 2 * x i ^ 2)) := by
  rw [egdScore1_def]
  simp_rw [egdScoreTerm_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Single-observation negative second derivative $-\partial^2 \ell / \partial r^2$. -/
noncomputable def egdNegHessTerm (r x : ℝ) : ℝ :=
  2 / r ^ 2 - 1 / (1 + r) ^ 2 + x ^ 4 / (4 * (1 + r / 2 * x ^ 2) ^ 2)

lemma egdNegHessTerm_def (r x : ℝ) :
    egdNegHessTerm r x = 2 / r ^ 2 - 1 / (1 + r) ^ 2 + x ^ 4 / (4 * (1 + r / 2 * x ^ 2) ^ 2) := by
  rfl

/-- One-sample negative second derivative $-\partial^2 \ell / \partial r^2$. -/
noncomputable def egdNegHess1 {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ i, egdNegHessTerm r (x i)

lemma egdNegHess1_def {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    egdNegHess1 x r = ∑ i, egdNegHessTerm r (x i) := by
  rfl

/-- Negated form of `egdNegHess1` matching the printed second derivative in Section 3. -/
theorem egdNegHess1_eq_neg_paper {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    -egdNegHess1 x r =
      n / (1 + r) ^ 2 - 2 * n / r ^ 2 - ∑ i, x i ^ 4 / (4 * (1 + r / 2 * x i ^ 2) ^ 2) := by
  rw [egdNegHess1_def]
  simp_rw [egdNegHessTerm_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Derivative of the one-sample log-likelihood `egdLogLik1 x` at `r > 0`. -/
theorem hasDerivAt_egdLogLik1 {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (egdLogLik1 x) (egdScore1 x r) r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hr1_ne : 1 + r ≠ 0 := by linarith
  have hlog_r : HasDerivAt (fun t : ℝ ↦ 2 * n * Real.log t) (2 * n * r⁻¹) r :=
    (Real.hasDerivAt_log hr_ne).const_mul (2 * (n : ℝ))
  have hlog_1r : HasDerivAt (fun t : ℝ ↦ n * Real.log (1 + t)) (n * (1 * (1 + r)⁻¹)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 r :=
      ((hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_id r)).congr_deriv (by simp)
    exact ((h1.log hr1_ne).congr_deriv (by ring)).const_mul (n : ℝ)
  have hlin : HasDerivAt (fun t : ℝ ↦ t * ∑ i, x i) (∑ i, x i) r := by
    simpa using (hasDerivAt_id r).mul_const (∑ i, x i)
  have hterm : ∀ i, HasDerivAt (fun t : ℝ ↦ Real.log (1 + t / 2 * x i ^ 2))
      ((x i ^ 2 / 2) / (1 + r / 2 * x i ^ 2)) r := by
    intro i
    have hlin_i : HasDerivAt (fun t : ℝ ↦ 1 + t / 2 * x i ^ 2) (x i ^ 2 / 2) r := by
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / 2 * x i ^ 2) (1 / 2 * x i ^ 2) r :=
        ((hasDerivAt_id r).div_const 2).mul_const (x i ^ 2)
      refine ((hasDerivAt_const r (1 : ℝ)).fun_add hdiv).congr_deriv ?_
      ring
    exact hlin_i.log (by positivity)
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i, Real.log (1 + t / 2 * x i ^ 2))
      (∑ i, (x i ^ 2 / 2) / (1 + r / 2 * x i ^ 2)) r := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  have hcomb := ((hlog_r.fun_sub hlog_1r).fun_sub hlin).fun_add hsum
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · exact (egdLogLik1_def x t).symm
  · rw [egdScore1_eq_paper]
    have hden : ∀ i, 1 + r / 2 * x i ^ 2 ≠ 0 := fun i ↦ by positivity
    have hfrac : ∀ i,
        (x i ^ 2 / 2) / (1 + r / 2 * x i ^ 2) = x i ^ 2 / (2 * (1 + r / 2 * x i ^ 2)) := by
      intro i
      field_simp [hden i]
    simp_rw [hfrac, ← div_eq_mul_inv]
    ring

private lemma hasDerivAt_egdScoreTerm (x : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ egdScoreTerm t x) (-egdNegHessTerm r x) r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hr1_ne : 1 + r ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 / t) (-(2 / r ^ 2)) r := by
    have h := (hasDerivAt_inv hr_ne).const_mul 2
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · ring
    · ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / (1 + t)) (-(1 / (1 + r) ^ 2)) r := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 r :=
      ((hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_id r)).congr_deriv (by simp)
    have h := hlin.inv hr1_ne
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp; exact one_div (1 + t)
    · ring
  have hd3 : HasDerivAt (fun t : ℝ ↦ x ^ 2 / (2 * (1 + t / 2 * x ^ 2)))
      (-(x ^ 4 / (4 * (1 + r / 2 * x ^ 2) ^ 2))) r := by
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t / 2 * x ^ 2)) (x ^ 2) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / 2 * x ^ 2) (1 / 2 * x ^ 2) r := by
        refine ((hasDerivAt_const r (1 : ℝ)).fun_add
          (((hasDerivAt_id r).div_const 2).mul_const (x ^ 2))).congr_deriv ?_
        ring
      refine (hlin.const_mul 2).congr_deriv ?_
      ring
    have hden_ne : 2 * (1 + r / 2 * x ^ 2) ≠ 0 := by positivity
    have hinv := (hden.inv hden_ne).const_mul (x ^ 2)
    refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp; ring
    · ring
  have hcomb := ((hd1.fun_sub hd2).fun_sub (hasDerivAt_const r x)).fun_add hd3
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · exact (egdScoreTerm_def t x).symm
  · rw [egdNegHessTerm_def]
    ring

/-- Derivative of the one-sample score function `egdScore1 x` at `r > 0`. -/
theorem hasDerivAt_egdScore1 {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (egdScore1 x) (-egdNegHess1 x r) r := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i, egdScoreTerm t (x i))
      (∑ i, -egdNegHessTerm r (x i)) r :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hasDerivAt_egdScoreTerm (x i) hr
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · exact (egdScore1_def x t).symm
  · rw [egdNegHess1_def, Finset.sum_neg_distrib]

/-- Partial derivative of the two-sample log-likelihood `egdLogLik x y` with respect to `l1`. -/
theorem hasDerivAt_egdLogLik_fst {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) {l1 : ℝ}
    (hl1 : 0 < l1) (l2 : ℝ) :
    HasDerivAt (fun r : ℝ ↦ egdLogLik x y r l2) (egdScore1 x l1) l1 := by
  have h := (hasDerivAt_egdLogLik1 x hl1).fun_add (hasDerivAt_const l1 (egdLogLik1 y l2))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · exact (egdLogLik_def x y t l2).symm
  · simp

/-- Partial derivative of the two-sample log-likelihood `egdLogLik x y` with respect to `l2`. -/
theorem hasDerivAt_egdLogLik_snd {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (l1 : ℝ) {l2 : ℝ}
    (hl2 : 0 < l2) :
    HasDerivAt (fun r : ℝ ↦ egdLogLik x y l1 r) (egdScore1 y l2) l2 := by
  have h := (hasDerivAt_const l2 (egdLogLik1 x l1)).fun_add (hasDerivAt_egdLogLik1 y hl2)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · exact (egdLogLik_def x y l1 t).symm
  · simp

/-- Lower bound `1 / r^2 < egdNegHessTerm r x` for `r > 0`. -/
theorem one_div_sq_lt_egdNegHessTerm {r : ℝ} (hr : 0 < r) (x : ℝ) :
    1 / r ^ 2 < egdNegHessTerm r x := by
  rw [egdNegHessTerm_def]
  have h1 : r < 1 + r := by linarith
  have h2 : r ^ 2 < (1 + r) ^ 2 := by nlinarith
  have h3 : 1 / (1 + r) ^ 2 < 1 / r ^ 2 := one_div_lt_one_div_of_lt (by positivity) h2
  have h4 : 0 ≤ x ^ 4 / (4 * (1 + r / 2 * x ^ 2) ^ 2) := by positivity
  have h5 : 2 / r ^ 2 = 1 / r ^ 2 + 1 / r ^ 2 := by ring
  linarith

/-- Strict positivity of `egdNegHessTerm r x` for `r > 0`. -/
theorem egdNegHessTerm_pos {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 < egdNegHessTerm r x :=
  lt_trans (by positivity) (one_div_sq_lt_egdNegHessTerm hr x)

/-- Strict positivity of the negative second derivative `egdNegHess1 x r` for `n > 0`, `r > 0`. -/
theorem egdNegHess1_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < egdNegHess1 x r := by
  rw [egdNegHess1_def]
  let i0 : Fin n := ⟨0, hn⟩
  exact Finset.sum_pos (fun i _ ↦ egdNegHessTerm_pos hr (x i)) ⟨i0, Finset.mem_univ i0⟩

/-- Continuity of the one-sample score function `egdScore1 x` on `(0, ∞)`. -/
theorem continuousOn_egdScore1 {n : ℕ} (x : Fin n → ℝ) :
    ContinuousOn (egdScore1 x) (Set.Ioi 0) := by
  intro r hr
  exact (hasDerivAt_egdScore1 x hr).continuousAt.continuousWithinAt

/-- Strict antitonicity of the one-sample score function `egdScore1 x` on `(0, ∞)` when `n > 0`. -/
theorem strictAntiOn_egdScore1 {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    StrictAntiOn (egdScore1 x) (Set.Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun r ↦ -egdNegHess1 x r)
    (convex_Ioi (0 : ℝ)) (continuousOn_egdScore1 x) ?_ ?_
  · intro r hr
    rw [interior_Ioi] at hr
    exact (hasDerivAt_egdScore1 x hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    exact neg_lt_zero.mpr (egdNegHess1_pos hn x hr)

/-- Strict concavity of the one-sample log-likelihood `egdLogLik1 x` on `(0, ∞)` when `n > 0`. -/
theorem strictConcaveOn_egdLogLik1 {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    StrictConcaveOn ℝ (Set.Ioi 0) (egdLogLik1 x) := by
  have hcont : ContinuousOn (egdLogLik1 x) (Set.Ioi 0) := fun r hr ↦
    (hasDerivAt_egdLogLik1 x hr).continuousAt.continuousWithinAt
  refine ((strictAntiOn_egdScore1 hn x).mono ?_).congr ?_ |>.strictConcaveOn_of_deriv
    (convex_Ioi (0 : ℝ)) hcont
  · rw [interior_Ioi]
  · intro r hr
    rw [interior_Ioi] at hr
    exact (hasDerivAt_egdLogLik1 x hr).deriv.symm

private lemma egdScoreTerm_ge {r : ℝ} (hr : 0 < r) (x : ℝ) :
    2 / r - 1 - x ≤ egdScoreTerm r x := by
  rw [egdScoreTerm_def]
  have h1 : 1 / (1 + r) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h2 : 0 ≤ x ^ 2 / (2 * (1 + r / 2 * x ^ 2)) := by positivity
  linarith

private lemma egdScoreTerm_le {r : ℝ} (hr : 0 < r) (x : ℝ) :
    egdScoreTerm r x ≤ 3 / r - x := by
  rw [egdScoreTerm_def]
  have h1 : 0 ≤ 1 / (1 + r) := by positivity
  have h2 : x ^ 2 / (2 * (1 + r / 2 * x ^ 2)) ≤ 1 / r := by
    have hden : 0 < 2 * (1 + r / 2 * x ^ 2) := by positivity
    rw [div_le_div_iff₀ hden hr]
    nlinarith [sq_nonneg x]
  have h3 : 3 / r = 2 / r + 1 / r := by ring
  linarith

/-- Existence and uniqueness of a positive root `r > 0` of the score equation `egdScore1 x r = 0`
for any nonempty positive sample `x : Fin n → ℝ`. -/
theorem existsUnique_mle_of_pos {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ∃! r : ℝ, 0 < r ∧ egdScore1 x r = 0 := by
  let S : ℝ := ∑ i, x i
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ hx i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let a : ℝ := min 1 (n / (n + S))
  have ha_pos : 0 < a := lt_min one_pos (div_pos (Nat.cast_pos.mpr hn) (by positivity))
  have ha_le : a ≤ n / (n + S) := min_le_right _ _
  have ha_nonneg : 0 ≤ egdScore1 x a := by
    have hsum : ∑ i : Fin n, (2 / a - 1 - x i) ≤ egdScore1 x a := by
      rw [egdScore1_def]
      exact Finset.sum_le_sum fun i _ ↦ egdScoreTerm_ge ha_pos (x i)
    have hcalc : ∑ i : Fin n, (2 / a - 1 - x i) = 2 * n / a - n - S := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, S]
      ring
    rw [hcalc] at hsum
    have hna : (n : ℝ) + S ≤ n / a := by
      have h1 : a * (n + S) ≤ n := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + S)).mp ha_le
      exact (le_div_iff₀ ha_pos).mpr (by linarith)
    have h2 : 2 * (n : ℝ) / a = n / a + n / a := by ring
    have hn_le_na : (n : ℝ) ≤ n / a := by linarith [hS_pos]
    linarith
  let b : ℝ := max (a + 1) (4 * n / S)
  have hab : a ≤ b := le_trans (by linarith) (le_max_left _ _)
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hb_nonpos : egdScore1 x b ≤ 0 := by
    have hsum : egdScore1 x b ≤ ∑ i : Fin n, (3 / b - x i) := by
      rw [egdScore1_def]
      exact Finset.sum_le_sum fun i _ ↦ egdScoreTerm_le hb_pos (x i)
    have hcalc : ∑ i : Fin n, (3 / b - x i) = 3 * n / b - S := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, S]
      ring
    rw [hcalc] at hsum
    have hb_ge : 4 * n / S ≤ b := le_max_right _ _
    have hnb : 4 * n ≤ b * S := (div_le_iff₀ hS_pos).mp hb_ge
    have h3nb : 3 * n / b ≤ S := by
      rw [div_le_iff₀ hb_pos]
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      linarith
    linarith
  have hcont : ContinuousOn (egdScore1 x) (Set.Icc a b) :=
    (continuousOn_egdScore1 x).mono fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc' hab hcont ⟨hb_nonpos, ha_nonneg⟩
  have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr_mem.1
  refine ⟨r, ⟨hr_pos, hr_eq⟩, ?_⟩
  intro r' ⟨hr'_pos, hr'_eq⟩
  exact (strictAntiOn_egdScore1 hn x).injOn hr'_pos hr_pos (hr'_eq.trans hr_eq.symm)

/-- Maximum likelihood estimator $\hat{\lambda}$ of the scale parameter for a sample `x` of size
`n`. Returns the unique positive root of `egdScore1 x r = 0` when `n > 0` and all observations
are positive, and defaults to `1` otherwise. -/
noncomputable def egdMLE {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h : 0 < n ∧ ∀ i, 0 < x i then
    Classical.choose (existsUnique_mle_of_pos h.1 h.2).exists
  else 1

lemma egdMLE_def {n : ℕ} (x : Fin n → ℝ) :
    egdMLE x =
      if h : 0 < n ∧ ∀ i, 0 < x i then
        Classical.choose (existsUnique_mle_of_pos h.1 h.2).exists
      else 1 := by
  rfl

/-- Strict positivity of `egdMLE x` for all inputs `x`. -/
theorem egdMLE_pos {n : ℕ} (x : Fin n → ℝ) : 0 < egdMLE x := by
  rw [egdMLE_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_mle_of_pos h.1 h.2).exists).1
  · exact one_pos

/-- Score equation at the MLE: `egdScore1 x (egdMLE x) = 0` for any nonempty positive sample. -/
theorem egdScore1_egdMLE {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    egdScore1 x (egdMLE x) = 0 := by
  rw [egdMLE_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_mle_of_pos h.1 h.2).exists).2
  · exact absurd ⟨hn, hx⟩ h

/-- Uniqueness characterization of `egdMLE`: any positive root of the score equation equals
`egdMLE x`. -/
theorem egdMLE_eq_of_egdScore1_eq_zero {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {r : ℝ} (hr : 0 < r) (hscore : egdScore1 x r = 0) :
    egdMLE x = r :=
  (existsUnique_mle_of_pos hn hx).unique ⟨egdMLE_pos x, egdScore1_egdMLE hn hx⟩ ⟨hr, hscore⟩

/-- Order characterization of `egdMLE`: for `t > 0`, `egdMLE x < t ↔ egdScore1 x t < 0`. -/
theorem egdMLE_lt_iff_egdScore1_lt {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {t : ℝ} (ht : 0 < t) :
    egdMLE x < t ↔ egdScore1 x t < 0 := by
  have hanti := strictAntiOn_egdScore1 hn x
  have hmle_pos : 0 < egdMLE x := egdMLE_pos x
  have hzero : egdScore1 x (egdMLE x) = 0 := egdScore1_egdMLE hn hx
  constructor
  · intro hlt
    simpa [hzero] using hanti hmle_pos ht hlt
  · intro hscore
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · rw [h_eq, hzero] at hscore
      exact lt_irrefl 0 hscore
    · have hgt : egdScore1 x (egdMLE x) < egdScore1 x t := hanti ht hmle_pos h_lt
      rw [hzero] at hgt
      linarith

/-- Order characterization of `egdMLE`: for `t > 0`, `t < egdMLE x ↔ 0 < egdScore1 x t`. -/
theorem lt_egdMLE_iff_pos_egdScore1 {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {t : ℝ} (ht : 0 < t) :
    t < egdMLE x ↔ 0 < egdScore1 x t := by
  have hanti := strictAntiOn_egdScore1 hn x
  have hmle_pos : 0 < egdMLE x := egdMLE_pos x
  have hzero : egdScore1 x (egdMLE x) = 0 := egdScore1_egdMLE hn hx
  constructor
  · intro hlt
    simpa [hzero] using hanti ht hmle_pos hlt
  · intro hscore
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · rw [← h_eq, hzero] at hscore
      exact lt_irrefl 0 hscore
    · have hlt : egdScore1 x t < egdScore1 x (egdMLE x) := hanti hmle_pos ht h_lt
      rw [hzero] at hlt
      linarith

/-- Strict global maximization of the one-sample log-likelihood at `egdMLE x` on `(0, ∞)`. -/
theorem egdLogLik1_lt_egdMLE {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {r : ℝ} (hr : 0 < r) (hne : r ≠ egdMLE x) :
    egdLogLik1 x r < egdLogLik1 x (egdMLE x) := by
  have hmle_pos : 0 < egdMLE x := egdMLE_pos x
  have hsc := strictConcaveOn_egdLogLik1 hn x
  have hzero : egdScore1 x (egdMLE x) = 0 := egdScore1_egdMLE hn hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hslope : 0 < slope (egdLogLik1 x) r (egdMLE x) := by
      have h := hsc.lt_slope_of_hasDerivAt hr hmle_pos hlt (hasDerivAt_egdLogLik1 x hmle_pos)
      rwa [hzero] at h
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul, sub_pos] at hslope
    exact hslope
  · have hslope : slope (egdLogLik1 x) (egdMLE x) r < 0 := by
      have h := hsc.slope_lt_of_hasDerivAt hmle_pos hr hgt (hasDerivAt_egdLogLik1 x hmle_pos)
      rwa [hzero] at h
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul, sub_lt_zero] at hslope
    exact hslope

private lemma measurable_egdScore1_eval (n : ℕ) (t : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ egdScore1 x t) := by
  simp_rw [egdScore1_def, egdScoreTerm_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hi : Measurable (fun x : Fin n → ℝ ↦ x i) := measurable_pi_apply i
  fun_prop

/-- Borel measurability of the maximum likelihood estimator `egdMLE` on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_egdMLE (n : ℕ) : Measurable (egdMLE (n := n)) := by
  refine measurable_of_Iio fun t ↦ ?_
  by_cases ht : t ≤ 0
  · have hemp : egdMLE (n := n) ⁻¹' Set.Iio t = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans ht (egdMLE_pos x).le
    rw [hemp]
    exact MeasurableSet.empty
  · have ht_pos : 0 < t := lt_of_not_ge ht
    let D : Set (Fin n → ℝ) := {x | 0 < n ∧ ∀ i, 0 < x i}
    have hD : MeasurableSet D := by
      by_cases hn : 0 < n
      · have hDeq : D = ⋂ i : Fin n, {x : Fin n → ℝ | 0 < x i} := by
          ext x
          simp [D, hn]
        rw [hDeq]
        refine MeasurableSet.iInter fun i ↦ ?_
        exact (measurableSet_Ioi (a := (0 : ℝ))).preimage (measurable_pi_apply i)
      · have hDeq : D = ∅ := by
          ext x
          simp [D, hn]
        rw [hDeq]
        exact MeasurableSet.empty
    have hS : MeasurableSet {x : Fin n → ℝ | egdScore1 x t < 0} :=
      measurableSet_Iio.preimage (measurable_egdScore1_eval n t)
    have hconst : MeasurableSet ({x : Fin n → ℝ | 1 < t} : Set (Fin n → ℝ)) := by
      by_cases h1 : 1 < t
      · simp [h1]
      · simp [h1]
    have hpre : egdMLE (n := n) ⁻¹' Set.Iio t =
        (D ∩ {x : Fin n → ℝ | egdScore1 x t < 0}) ∪ (Dᶜ ∩ {x : Fin n → ℝ | 1 < t}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_compl_iff]
      by_cases hx : x ∈ D
      · have hx' : 0 < n ∧ ∀ i, 0 < x i := hx
        constructor
        · intro hlt
          exact Or.inl ⟨hx, (egdMLE_lt_iff_egdScore1_lt hx'.1 hx'.2 ht_pos).mp hlt⟩
        · rintro (⟨_, hscore⟩ | ⟨hnot, _⟩)
          · exact (egdMLE_lt_iff_egdScore1_lt hx'.1 hx'.2 ht_pos).mpr hscore
          · exact absurd hx hnot
      · have hmle : egdMLE x = 1 := by
          rw [egdMLE_def]
          split_ifs with h
          · exact absurd h hx
          · rfl
        rw [hmle]
        constructor
        · intro hlt
          exact Or.inr ⟨hx, hlt⟩
        · rintro (⟨hin, _⟩ | ⟨_, hlt⟩)
          · exact absurd hin hx
          · exact hlt
    rw [hpre]
    exact (hD.inter hS).union (hD.compl.inter hconst)

end

end Papers.arxiv_2212_07940
