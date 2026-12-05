module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Qian, "Internal Energy, Fundamental
   Thermodynamic Relation, and Gibbs' Ensemble Theory as Laws of Statistical Counting",
   arXiv:2209.14337 (v1), https://arxiv.org/abs/2209.14337, DOI:
   https://doi.org/10.3390/e26121091. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14337.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples for Minor Statement Discrepancies in `arXiv:2209.14337v1`

This module provides compiling counterexamples on canonical carriers for three minor
typographical discrepancies in `main.tex` (documented under
`## Formalization Notes` in `Papers/arxiv-2209.14337/README.md` and repaired in the main
formalization modules):

1. `erratum_eq13_sign_counterexample`: Eq. (13) (`main.tex` lines 203 and 205) omits the minus
   sign inside $\exp\sum_{j=1}^J g_j(i) y_j$ when expressing $(\nabla \psi)_k$, whereas Eqs.
   (11b), (14a), and (14b) all use $\exp[-\sum_{j=1}^J g_j(i) y'_j]$.
2. `erratum_second_order_factor_counterexample`: The quadratic form in the second-order Taylor
   expansion of $\Phi(\hat{\nu}; \pi)$ (`main.tex` lines 287–289) omits the leading $1/2$
   factor, giving twice the leading-order quadratic growth.
3. `erratum_appendix_inf_unnormalized_counterexample`: Appendix Eq. (A6) (`main.tex` lines
   357–371) applies to normalized frequency vectors $\hat{\nu} \in \mathscr{M}_n$ ($\sum_i
   \hat{\nu}_i = 1$); for unnormalized counts $\nu$ with $\sum_i \nu_i \neq 1$, the unconstrained
   infimum $\inf_{\mu} \{\mu \cdot \nu - \Psi(\mu)\}$ is $-\infty$ rather than $-\Phi(\nu)$.

## Source correspondence

* `main.tex`: Eq. (13) (lines 200–207), unnumbered Taylor expansion after Eq. (17) (lines
  285–290), and Appendix Eq. (A6) (lines 356–373).

## Formalization notes

See `Papers/arxiv-2209.14337/README.md` (`## Formalization Notes`) for prose descriptions and
sharp repairs.
-/

public section

open Finset Real

namespace Papers.arxiv_2209_14337

/-- The uniform interior prior $p = (1/2, 1/2)$ on the two-state space `Fin 2`. -/
noncomputable def uniformBinaryPrior : ProbSimplex 1 :=
  mkProbSimplex (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

lemma isInteriorPrior_uniformBinaryPrior : IsInteriorPrior uniformBinaryPrior := by
  intro i
  simp [uniformBinaryPrior]

/-- Counterexample to the unsigned exponential in Eq. (13) (`main.tex` lines 203 and 205): for
$n = 1$, $J = 1$, uniform prior $p = (1/2, 1/2)$, $g_0(0) = 0$, $g_0(1) = 1$, and $y'_0 = 1$,
the true ensemble expectation $\mathbb{E}_{\nu^*(1)}[g_0] = e^{-1} / (1 + e^{-1})$ differs from
the unsigned ratio $e^1 / (1 + e^1)$. -/
theorem erratum_eq13_sign_counterexample :
    let g : Fin 1 → Fin 2 → ℝ := fun _ i ↦ (i : ℝ)
    let y' : Fin 1 → ℝ := fun _ ↦ 1
    let rhsUnsigned : ℝ :=
      (∑ i : Fin 2, g 0 i * uniformBinaryPrior.weights i *
        Real.exp (∑ j : Fin 1, g j i * y' j)) /
      (∑ i : Fin 2, uniformBinaryPrior.weights i *
        Real.exp (∑ j : Fin 1, g j i * y' j))
    observableExpectation g (gibbsEnsemble isInteriorPrior_uniformBinaryPrior g y') 0 ≠
      rhsUnsigned := by
  intro g y' rhsUnsigned
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hexp_neg_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have htrue :
      observableExpectation g
        (gibbsEnsemble isInteriorPrior_uniformBinaryPrior g y') 0 < 1 / 2 := by
    rw [observableExpectation_apply, Fin.sum_univ_two]
    simp only [gibbsEnsemble_weights, ensemblePartitionFn_def, uniformBinaryPrior,
      mkProbSimplex_weights, g, y', Fin.sum_univ_one, Fin.val_zero, CharP.cast_eq_zero,
      neg_zero, Real.exp_zero, mul_one, Fin.val_one, Nat.cast_one, mul_zero, zero_add]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, CharP.cast_eq_zero, neg_zero, Real.exp_zero, mul_one,
      Fin.val_one, Nat.cast_one]
    have hdenom : 0 < (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-1) := by positivity
    rw [div_lt_div_iff₀ hdenom (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hunsigned : 1 / 2 < rhsUnsigned := by
    dsimp only [rhsUnsigned]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [uniformBinaryPrior, mkProbSimplex_weights, g, y', Fin.sum_univ_one,
      CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one,
      Fin.val_one, Nat.cast_one, one_mul, zero_add]
    have hdenom : 0 < (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp 1 := by positivity
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdenom]
    linarith
  linarith

/-- Counterexample to the missing $1/2$ factor in the quadratic expansion of
$\Phi(\hat{\nu}; \pi)$ (`main.tex` lines 287–289): for $n = 1$, $\pi = (1/2, 1/2)$, and
$\hat{\nu} = (3/4, 1/4)$, the unhalved quadratic expression equals $1/4$, whereas
$\Phi(\hat{\nu}; \pi) = \frac{3}{4}\ln\frac{3}{2} + \frac{1}{4}\ln\frac{1}{2} \le \frac{5}{24}
< \frac{1}{4}$. -/
theorem erratum_second_order_factor_counterexample :
    let ν : ProbSimplex 1 :=
      mkProbSimplex (Pi.single 0 (3 / 4 : ℝ) + Pi.single 1 (1 / 4 : ℝ))
        (fun i ↦ by fin_cases i <;> simp; norm_num)
        (by rw [Fin.sum_univ_two]; simp; norm_num)
    let unhalvedQuad : ℝ :=
      ∑ i : Fin 2, ∑ j : Fin 2,
        ((ν.weights i - uniformBinaryPrior.weights i) *
          ((Pi.single i (1 : ℝ) : Fin 2 → ℝ) j - uniformBinaryPrior.weights i) *
          (ν.weights j - uniformBinaryPrior.weights j)) /
        uniformBinaryPrior.weights i
    simplexNegEntropy uniformBinaryPrior ν < unhalvedQuad := by
  intro ν unhalvedQuad
  have hquad : unhalvedQuad = 1 / 4 := by
    dsimp only [unhalvedQuad]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [uniformBinaryPrior, ν, mkProbSimplex_weights, Pi.add_apply, Pi.single_apply]
    split_ifs <;> first | contradiction | (simp; norm_num)
  have hlog1 : Real.log (3 / 2 : ℝ) ≤ 4 / 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (10 / 9 : ℝ) ≤ Real.exp (1 / 9) := by
      have := Real.add_one_le_exp (1 / 9 : ℝ)
      linarith
    have h2 : (10 / 9 : ℝ) ^ 4 ≤ Real.exp (4 / 9) := by
      calc (10 / 9 : ℝ) ^ 4 ≤ (Real.exp (1 / 9)) ^ 4 := by gcongr
        _ = Real.exp (4 * (1 / 9 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp (4 / 9) := by norm_num
    linarith [show (3 / 2 : ℝ) ≤ (10 / 9 : ℝ) ^ 4 by norm_num]
  have hlog2 : Real.log (1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  have hent : simplexNegEntropy uniformBinaryPrior ν ≤ 5 / 24 := by
    rw [simplexNegEntropy_eq_sum_log, Fin.sum_univ_two]
    simp [uniformBinaryPrior, ν]
    norm_num
    linarith
  linarith

/-- Counterexample showing Appendix Eq. (A6) (`main.tex` lines 357–371) fails for unnormalized
count vectors $\nu$ with $\sum_i \nu_i \neq 1$: for $n = 1$, $p = (1/2, 1/2)$, and $\nu = (1, 1)$
($N = 2$), choosing $\mu = (-c, -c)$ makes $\mu \cdot \nu - \Psi(\mu) = -c$, which is strictly
smaller than $-\Phi(\nu) = 0$ for every $c > 0$ and diverges to $-\infty$ as $c \to +\infty$. -/
theorem erratum_appendix_inf_unnormalized_counterexample (c : ℝ) (hc : 0 < c) :
    let ν : Fin 2 → ℝ := fun _ ↦ 1
    let μ : Fin 2 → ℝ := fun _ ↦ -c
    (∑ i : Fin 2, μ i * ν i) - freeEnergy uniformBinaryPrior μ <
      -negEntropy uniformBinaryPrior ν := by
  intro ν μ
  have hent : negEntropy uniformBinaryPrior ν = 0 := by
    rw [negEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [uniformBinaryPrior, ν]
    norm_num
  have hpart : partitionFn uniformBinaryPrior μ = Real.exp c := by
    rw [partitionFn_def, Fin.sum_univ_two]
    simp only [uniformBinaryPrior, mkProbSimplex_weights, μ, neg_neg]
    ring
  have hfe : freeEnergy uniformBinaryPrior μ = -c := by
    rw [freeEnergy_def, hpart, Real.log_exp]
  rw [hent, neg_zero, hfe, Fin.sum_univ_two]
  simp only [μ, ν]
  linarith

end Papers.arxiv_2209_14337
