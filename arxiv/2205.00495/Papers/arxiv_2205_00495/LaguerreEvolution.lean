module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2205_00495.GaussianPerturbation
public import Papers.arxiv_2205_00495.HermiteProcess
public import Papers.arxiv_2205_00495.LaguerreProcess

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Laguerre Expected Polynomials, Root Evolution ODE, and Wishart Drift Comparison

This module formalizes the second half of Section 3 ("Singular Values",
lines 897--978) of Adam W. Marcus, *Finite Free Point Processes* (`arXiv:2205.00495v1`), under
standard Lean axioms:

1. **Laguerre noise expectation and perturbed singular-value polynomials**:
   combinatorial expectation identity `expect_rectCharPolyScaled_laguerre_noise` for all
   $m, n \in \mathbb{N}$ and $\theta \in \mathbb{R}$, Lemma 3.2
   (`expect_rectCharPoly_laguerre_noise`, `expect_rectCharPoly_laguerre_noise_of_le`), additive
   perturbation identity `\label{eq:laguerre}` (`expect_rectCharPoly_laguerre_perturbation`,
   `expect_rectCharPoly_laguerre_perturbation_of_le`,
   `expect_detSubCharPoly_laguerre_perturbation`), Rademacher realization
   `expect_rectCharPoly_laguerre_rademacher`, and source-errata counterexample
   `counterexample_eq_laguerre_printed`.
2. **Laguerre root evolution ODE and Wishart drift comparison**:
   bivariate $\partial_x \partial_y$ evolution `laguerreEvolve`, total derivative along smooth
   curves `hasDerivAt_eval_laguerreEvolve_comp`, PDE at fixed `(x, y)`
   (`hasDerivAt_eval_laguerreEvolve`, `hasDerivAt_eval_laguerreEvolve_theta`), implicit
   differentiation along root trajectories `\label{eq:LDE}` (`laguerre_root_deriv_at_zero`,
   `laguerre_root_deriv_at_zero_eq_div`), partial-derivative identities for `laguerreLiftPoly`
   (`eval_pderiv_zero_laguerreLiftPoly_one`, `eval_dxdy2_laguerreLiftPoly_one`,
   `laguerreLiftPoly_root_deriv_at_zero`), and matching the root velocity of `nodalPoly` to the
   classical $\beta = 1$ Wishart/Laguerre SDE drift
   `laguerreDrift 1 n lam i` (`laguerre_nodal_root_deriv_at_zero`).

## Main declarations

- `Papers.arxiv_2205_00495.expect_rectCharPolyScaled_laguerre_noise`,
  `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_noise`,
  `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_noise_of_le`,
  `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_perturbation`,
  `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_perturbation_of_le`,
  `Papers.arxiv_2205_00495.expect_detSubCharPoly_laguerre_perturbation`,
  `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_rademacher`,
  `Papers.arxiv_2205_00495.counterexample_eq_laguerre_printed`
- `Papers.arxiv_2205_00495.laguerreEvolve`,
  `Papers.arxiv_2205_00495.hasDerivAt_eval_laguerreEvolve_comp`,
  `Papers.arxiv_2205_00495.hasDerivAt_eval_laguerreEvolve_theta`,
  `Papers.arxiv_2205_00495.laguerre_root_deriv_at_zero`,
  `Papers.arxiv_2205_00495.laguerre_root_deriv_at_zero_eq_div`,
  `Papers.arxiv_2205_00495.eval_pderiv_zero_laguerreLiftPoly_one`,
  `Papers.arxiv_2205_00495.eval_dxdy2_laguerreLiftPoly_one`,
  `Papers.arxiv_2205_00495.laguerreLiftPoly_root_deriv_at_zero`,
  `Papers.arxiv_2205_00495.laguerre_nodal_root_deriv_at_zero`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`),
Section 3 (`\label{sec:laguerre}`, lines 897--978):
- `\label{lem:laguerre}`: `expect_rectCharPolyScaled_laguerre_noise`,
  `expect_rectCharPoly_laguerre_noise`, `expect_rectCharPoly_laguerre_noise_of_le` (proved
  unconditionally for all `m n : ℕ`, generalizing `m, n > 0`).
- `\label{eq:laguerre}`: `expect_rectCharPoly_laguerre_perturbation_smul`,
  `expect_rectCharPoly_laguerre_perturbation`, `expect_rectCharPoly_laguerre_perturbation_of_le`,
  `expect_detSubCharPoly_laguerre_perturbation`, `counterexample_eq_laguerre_printed`.
- `\label{eq:LDE}` and Wishart drift comparison: `laguerreEvolve`,
  `hasDerivAt_eval_laguerreEvolve_theta`, `laguerre_root_deriv_at_zero`,
  `laguerre_root_deriv_at_zero_eq_div`, `laguerreLiftPoly_root_deriv_at_zero`,
  `laguerre_nodal_root_deriv_at_zero`.

## Formalization Notes

- **Section 3, displayed equation `\label{eq:laguerre}` (`arXiv:2205.00495v1`, `main.super.tex`
  lines 920--923)**: the formula is printed as
  $y^{n - m} \mathbb{E}[\det(x y I - (B + X_{m,n})(B + X_{m,n})^{\mathsf{T}})] =
  e^{-\theta \partial^2}\{y^{n - m} p_{B B^{\mathsf{T}}}(x y)\}$, omitting the scaling factor
  $\sqrt{\theta}$ before $X_{m,n}$ on the left-hand side (cf. line 881 and `\label{lem:laguerre}`)
  and writing univariate $e^{-\theta \partial^2}$ instead of $e^{-\theta \partial_x \partial_y}$ on
  the right-hand side (cf. line 931). On `rademacherMeasure 1 1` at $m = n = 1$ and $B = 0$, at
  $\theta = 0$ the unscaled left-hand side equals $x y - 1 \neq x y$, while at $\theta = 1$
  lifting univariate $e^{-\partial^2}\{p_{B B^{\mathsf{T}}}\}$ yields $x y \neq x y - 1$
  (`counterexample_eq_laguerre_printed`). With $B + \sqrt{\theta} X_{m,n}$ and
  $e^{-\theta \partial_x \partial_y}$, the identity holds for all $\theta \ge 0$
  (`expect_rectCharPoly_laguerre_perturbation`, `expect_rectCharPoly_laguerre_perturbation_of_le`).
-/

public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Nat Polynomial Topology

/-! ### 1. Laguerre Noise Expectation and Perturbed Singular-Value Polynomials -/

section LaguerreNoiseAndPerturbation

private theorem integral_minorSumCoeff_transpose_zero_noise {m n r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    (hr : r ≤ min m n) :
    ∫ ω, minorSumCoeff (X ω)ᵀ (0 : Matrix (Fin 0) (Fin m) ℝ) r 0 ∂μ =
      (1 / (r ! : ℝ)) * (m.descFactorial r : ℝ) * (n.descFactorial r : ℝ) := by
  have hrn : r ≤ n := hr.trans (min_le_right m n)
  have hrm : r ≤ m := hr.trans (min_le_left m n)
  have hnoise := expect_transGenCharPoly_smul_noise hX.transpose
    (isSymmetricUnitVarMatrix_zero_fin0 (k := m) μ)
    (indepFun_const_right (fun ω ↦ (X ω)ᵀ) (0 : Matrix (Fin 0) (Fin m) ℝ)) 1 0
  have hce := congrArg (fun Q ↦ Q.coeff (fin3Exp (m - (r + 0)) (n - r) (0 - 0))) hnoise
  simp only [one_smul, zero_smul, one_pow, zero_pow two_ne_zero] at hce
  rw [coeff_expectMvPoly_of_support_subset μ (S := suppBound m n 0)
      (fun ω u hu ↦ MvPolynomial.notMem_support_iff.mp
        fun hm ↦ hu (support_transGenCharPoly_subset _ _ hm)),
    coeff_bivarSeriesDiffApply_monomialXYZ (expBivarSeries 1 0) hrn (le_refl 0)
      (by omega : r + 0 ≤ m),
    coeff_expBivarSeries] at hce
  simp_rw [coeff_transGenCharPoly_minor _ _ hrn (le_refl 0) (by omega : r + 0 ≤ m)] at hce
  simpa [Nat.add_zero, Nat.descFactorial_zero] using hce

/-- Unconditional expected scaled rectangular characteristic polynomial of a symmetric
unit-variance random matrix: for all $m, n \in \mathbb{N}$ and all $\theta \in \mathbb{R}$,
$\mathbb{E}[\mathrm{rectCharPolyScaled}(\theta, X)] =
e^{-\theta \partial_x \partial_y}\{x^m y^n\}$. -/
theorem expect_rectCharPolyScaled_laguerre_noise {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X) (θ : ℝ) :
    expectMvPoly μ (fun ω ↦ rectCharPolyScaled θ (X ω)) =
      powerSeriesDxDyApply (expNegThetaSeries θ) (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  classical
  ext e
  rw [coeff_expectMvPoly_of_support_subset μ (S := suppBoundXY m n)
    (fun ω u hu ↦ MvPolynomial.notMem_support_iff.mp
      fun hm ↦ hu (support_rectCharPolyScaled_subset θ (X ω) hm))]
  by_cases hm : ∃ r : ℕ, r ≤ min m n ∧ e = fin2Exp (m - r) (n - r)
  · obtain ⟨r, hr, rfl⟩ := hm
    simp_rw [coeff_rectCharPolyScaled θ _ hr]
    rw [integral_const_mul, integral_minorSumCoeff_transpose_zero_noise hX hr,
      coeff_powerSeriesDxDyApply_X_pow_mul_X_pow (expNegThetaSeries θ) hr,
      coeff_expNegThetaSeries]
    ring
  · have hz : (fun ω ↦ (rectCharPolyScaled θ (X ω)).coeff e) = fun _ ↦ 0 :=
      funext fun ω ↦ MvPolynomial.notMem_support_iff.mp
        fun hmem ↦ hm (mem_support_rectCharPolyScaled hmem)
    rw [hz, integral_zero, powerSeriesDxDyApply_X_pow_mul_X_pow, MvPolynomial.coeff_sum]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrle : r ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
    intro heq
    exact absurd ⟨r, hrle, heq.symm⟩ hm

/-- Expected rectangular characteristic polynomial of a scaled symmetric unit-variance random
matrix for arbitrary dimensions $m, n \in \mathbb{N}$ and $\theta \ge 0$:
$\mathbb{E}[\mathrm{rectCharPoly}(\sqrt{\theta}\, X)] =
e^{-\theta \partial_x \partial_y}\{x^m y^n\}$. -/
theorem expect_rectCharPoly_laguerre_noise {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    expectMvPoly μ (fun ω ↦ rectCharPoly (Real.sqrt θ • X ω)) =
      powerSeriesDxDyApply (expNegThetaSeries θ) (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  simp_rw [rectCharPoly_sqrt_smul hθ]
  exact expect_rectCharPolyScaled_laguerre_noise hX θ

/-- Literal $y^{n - m} \det[x y I_m - \theta X X^{\mathsf{T}}]$ form of the Laguerre noise
expectation identity when $m \le n$. -/
theorem expect_rectCharPoly_laguerre_noise_of_le {m n : ℕ} (hm : m ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X) (θ : ℝ) :
    expectMvPoly μ (fun ω ↦ MvPolynomial.X 1 ^ (n - m) * detSubXY (θ • (X ω * (X ω)ᵀ))) =
      powerSeriesDxDyApply (expNegThetaSeries θ) (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  simp_rw [← rectCharPolyScaled_eq_X_one_pow_mul_detSubXY hm]
  exact expect_rectCharPolyScaled_laguerre_noise hX θ

/-- Additive scalar-perturbation identity for expected rectangular characteristic polynomials: for
any deterministic $B \in \mathcal{M}_{m, n}(\mathbb{R})$, `IsSymmetricUnitVarMatrix` noise $X$, and
$a \in \mathbb{R}$,
$\mathbb{E}[\mathrm{rectCharPoly}(B + a X)] =
e^{-a^2 \partial_x \partial_y}\{\mathrm{rectCharPoly}(B)\}$. -/
theorem expect_rectCharPoly_laguerre_perturbation_smul {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) (a : ℝ) :
    expectMvPoly μ (fun ω ↦ rectCharPoly (B + a • X ω)) =
      powerSeriesDxDyApply (expNegThetaSeries (a ^ 2)) (rectCharPoly B) := by
  let P := rectPolyToPowerSeries m n (rectCharPoly B)
  let Q := expNegThetaSeries (a ^ 2)
  have hAP : expectMvPoly μ (fun _ : Ω ↦ rectCharPoly B) =
      powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
    rw [expectMvPoly_const, rectCharPoly_eq_powerSeriesDxDyApply_rectPolyToPowerSeries B]
  have hBQ : expectMvPoly μ (fun ω ↦ rectCharPoly (a • X ω)) =
      powerSeriesDxDyApply Q (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
    simp_rw [rectCharPoly_smul_eq_rectCharPolyScaled]
    exact expect_rectCharPolyScaled_laguerre_noise hX (a ^ 2)
  rw [expect_rectCharPoly_add_of_isSPMBiInvariant
      (indepFun_const_left B fun ω ↦ a • X ω) (hX.isSPMBiInvariant.smul a)
      (fun i j ↦ memLp_const (B i j))
      (fun i j ↦ (hX.memLp_entry i j (2 * m)).const_mul a) hAP hBQ,
    mul_comm P Q, powerSeriesDxDyApply_mul,
    rectCharPoly_eq_powerSeriesDxDyApply_rectPolyToPowerSeries B]

/-- Laguerre perturbation formula: for any deterministic $B \in \mathcal{M}_{m, n}(\mathbb{R})$,
`IsSymmetricUnitVarMatrix` noise $X$, and $\theta \ge 0$,
$\mathbb{E}[\mathrm{rectCharPoly}(B + \sqrt{\theta}\, X)] =
e^{-\theta \partial_x \partial_y}\{\mathrm{rectCharPoly}(B)\}$. -/
theorem expect_rectCharPoly_laguerre_perturbation {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) {θ : ℝ} (hθ : 0 ≤ θ) :
    expectMvPoly μ (fun ω ↦ rectCharPoly (B + Real.sqrt θ • X ω)) =
      powerSeriesDxDyApply (expNegThetaSeries θ) (rectCharPoly B) := by
  simpa [Real.sq_sqrt hθ] using
    expect_rectCharPoly_laguerre_perturbation_smul B hX (Real.sqrt θ)

/-- Literal $y^{n - m} \det[x y I_m - (B + \sqrt{\theta} X)(B + \sqrt{\theta} X)^{\mathsf{T}}]$
form of the Laguerre perturbation formula when $m \le n$. -/
theorem expect_rectCharPoly_laguerre_perturbation_of_le {m n : ℕ} (hm : m ≤ n)
    (B : Matrix (Fin m) (Fin n) ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) {θ : ℝ} (hθ : 0 ≤ θ) :
    expectMvPoly μ (fun ω ↦ MvPolynomial.X 1 ^ (n - m) *
        detSubXY ((B + Real.sqrt θ • X ω) * (B + Real.sqrt θ • X ω)ᵀ)) =
      powerSeriesDxDyApply (expNegThetaSeries θ)
        (laguerreLiftPoly (n - m) (detSubCharPoly (B * Bᵀ))) := by
  simp_rw [← rectCharPoly_eq_X_one_pow_mul_detSubXY hm, ← rectCharPoly_eq_laguerreLiftPoly hm]
  exact expect_rectCharPoly_laguerre_perturbation B hX hθ

/-- Univariate $y = 1$ specialization of the Laguerre perturbation formula:
$\mathbb{E}[\det(x I_m - (B + \sqrt{\theta} X)(B + \sqrt{\theta} X)^{\mathsf{T}})] =
\bigl(e^{-\theta \partial_x \partial_y}\{\mathrm{rectCharPoly}(B)\}\bigr)|_{y = 1}$. -/
theorem expect_detSubCharPoly_laguerre_perturbation {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) {θ : ℝ} (hθ : 0 ≤ θ) :
    expectPoly μ (fun ω ↦ detSubCharPoly ((B + Real.sqrt θ • X ω) * (B + Real.sqrt θ • X ω)ᵀ)) =
      evalYOne (powerSeriesDxDyApply (expNegThetaSeries θ) (rectCharPoly B)) := by
  let P := rectPolyToPowerSeries m n (rectCharPoly B)
  let Q := expNegThetaSeries θ
  have hAP : expectMvPoly μ (fun _ : Ω ↦ rectCharPoly B) =
      powerSeriesDxDyApply P (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
    rw [expectMvPoly_const, rectCharPoly_eq_powerSeriesDxDyApply_rectPolyToPowerSeries B]
  have hBQ : expectMvPoly μ (fun ω ↦ rectCharPoly (Real.sqrt θ • X ω)) =
      powerSeriesDxDyApply Q (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) :=
    expect_rectCharPoly_laguerre_noise hX hθ
  rw [expect_detSubCharPoly_add_of_isSPMBiInvariant
      (indepFun_const_left B fun ω ↦ Real.sqrt θ • X ω)
      (hX.isSPMBiInvariant.smul (Real.sqrt θ))
      (fun i j ↦ memLp_const (B i j))
      (fun i j ↦ (hX.memLp_entry i j (2 * m)).const_mul (Real.sqrt θ)) hAP hBQ,
    mul_comm P Q, powerSeriesDxDyApply_mul,
    rectCharPoly_eq_powerSeriesDxDyApply_rectPolyToPowerSeries B]

/-- Concrete non-vacuity realization on `rademacherMeasure m n`: for any $B \in
\mathcal{M}_{m, n}(\mathbb{R})$ and $\theta \ge 0$, the expected rectangular characteristic
polynomial under Rademacher perturbations equals
$e^{-\theta \partial_x \partial_y}\{\mathrm{rectCharPoly}(B)\}$. -/
theorem expect_rectCharPoly_laguerre_rademacher {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    expectMvPoly (rademacherMeasure m n)
        (fun ω ↦ rectCharPoly (B + Real.sqrt θ • rademacherMatrix ω)) =
      powerSeriesDxDyApply (expNegThetaSeries θ) (rectCharPoly B) :=
  expect_rectCharPoly_laguerre_perturbation B (isSymmetricUnitVarMatrix_rademacher m n) hθ

/-- Concrete counterexample on `rademacherMeasure 1 1` at $m = n = 1$ and $B = 0$ showing that:
1. Omitting $\sqrt{\theta}$ before $X_{m, n}$ on the left-hand side of the Laguerre perturbation
   identity fails at $\theta = 0$ ($x y - 1 \neq x y$).
2. Applying univariate $e^{-\theta \partial^2}$ instead of bivariate $e^{-\theta \partial_x
   \partial_y}$ on the right-hand side fails at $\theta = 1$ ($x y - 1 \neq x y$). -/
theorem counterexample_eq_laguerre_printed :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    (expectMvPoly (rademacherMeasure 1 1)
        (fun ω ↦ MvPolynomial.X 1 ^ (1 - 1) *
          detSubXY ((B + rademacherMatrix ω) * (B + rademacherMatrix ω)ᵀ)) ≠
      powerSeriesDxDyApply (expNegThetaSeries 0)
        (laguerreLiftPoly (1 - 1) (detSubCharPoly (B * Bᵀ)))) ∧
    (expectMvPoly (rademacherMeasure 1 1)
        (fun ω ↦ MvPolynomial.X 1 ^ (1 - 1) *
          detSubXY ((B + Real.sqrt 1 • rademacherMatrix ω) *
            (B + Real.sqrt 1 • rademacherMatrix ω)ᵀ)) ≠
      laguerreLiftPoly (1 - 1) (hermiteEvolve (detSubCharPoly (B * Bᵀ)) 1)) := by
  dsimp only
  have hLHS1 : expectMvPoly (rademacherMeasure 1 1)
      (fun ω ↦ MvPolynomial.X 1 ^ (1 - 1) *
        detSubXY (((0 : Matrix (Fin 1) (Fin 1) ℝ) + rademacherMatrix ω) *
          ((0 : Matrix (Fin 1) (Fin 1) ℝ) + rademacherMatrix ω)ᵀ)) =
      powerSeriesDxDyApply (expNegThetaSeries 1)
        (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1) := by
    have hfun : (fun ω ↦ MvPolynomial.X 1 ^ (1 - 1) *
        detSubXY (((0 : Matrix (Fin 1) (Fin 1) ℝ) + rademacherMatrix ω) *
          ((0 : Matrix (Fin 1) (Fin 1) ℝ) + rademacherMatrix ω)ᵀ)) =
        fun ω ↦ rectCharPolyScaled 1 (rademacherMatrix ω) := by
      ext ω
      conv_lhs =>
        rw [zero_add, ← rectCharPoly_eq_X_one_pow_mul_detSubXY le_rfl,
          ← one_smul ℝ (rademacherMatrix ω), rectCharPoly_smul_eq_rectCharPolyScaled, one_pow]
    rw [hfun]
    exact expect_rectCharPolyScaled_laguerre_noise (isSymmetricUnitVarMatrix_rademacher 1 1) 1
  have hc_minus1 :
      (powerSeriesDxDyApply (expNegThetaSeries 1)
        (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1)).coeff (fin2Exp 0 0) = -1 := by
    have h1 : (1 : ℕ) ≤ min 1 1 := le_rfl
    have hc := coeff_powerSeriesDxDyApply_X_pow_mul_X_pow (expNegThetaSeries 1) h1
    rw [Nat.sub_self, coeff_expNegThetaSeries] at hc
    rw [hc]; norm_num
  have hLift0 : laguerreLiftPoly (1 - 1)
      (detSubCharPoly ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0ᵀ)) =
      MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 := by
    rw [← rectCharPoly_eq_laguerreLiftPoly le_rfl, rectCharPoly_zero]
  have hc_zero : (MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X 1 ^ 1 :
      MvPolynomial (Fin 2) ℝ).coeff (fin2Exp 0 0) = 0 := by
    have hmon : (MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X 1 ^ 1 :
        MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (fin2Exp 1 1) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun e ↦ MvPolynomial.monomial e 1) ?_
      ext v; fin_cases v <;> simp [fin2Exp_def]
    rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
    intro heq
    have := (fin2Exp_inj.mp heq).1
    omega
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hc := congrArg (fun Q ↦ Q.coeff (fin2Exp 0 0)) h0
    rw [hLHS1, expNegThetaSeries_zero, powerSeriesDxDyApply_one, hLift0, hc_minus1, hc_zero] at hc
    norm_num at hc
  · have hherm : hermiteEvolve (detSubCharPoly ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0ᵀ)) 1 =
        detSubCharPoly ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0ᵀ) := by
      have hd : (detSubCharPoly ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0ᵀ)).natDegree / 2 = 0 :=
        Nat.div_eq_of_lt (lt_of_le_of_lt (natDegree_detSubCharPoly_le _) (by omega))
      rw [hermiteEvolve_eq_sum_range, hd]
      simp
    have hLHS1' : expectMvPoly (rademacherMeasure 1 1)
        (fun ω ↦ MvPolynomial.X 1 ^ (1 - 1) *
          detSubXY (((0 : Matrix (Fin 1) (Fin 1) ℝ) + Real.sqrt 1 • rademacherMatrix ω) *
            ((0 : Matrix (Fin 1) (Fin 1) ℝ) + Real.sqrt 1 • rademacherMatrix ω)ᵀ)) =
        powerSeriesDxDyApply (expNegThetaSeries 1)
          (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1) := by
      simpa [Real.sqrt_one, one_smul] using hLHS1
    have hc := congrArg (fun Q ↦ Q.coeff (fin2Exp 0 0)) h1
    rw [hLHS1', hherm, hLift0, hc_minus1, hc_zero] at hc
    norm_num at hc

end LaguerreNoiseAndPerturbation

/-! ### 2. Laguerre PDE, Root Evolution ODE, and Wishart Drift Comparison -/

section LaguerreRootEvolution

/-- Bivariate Laguerre evolution of $p \in \mathbb{R}[x, y]$ at variance parameter
$\theta \in \mathbb{R}$: $q(x, y, \theta) = e^{-\theta \partial_x \partial_y}\{p(x, y)\}$. -/
noncomputable def laguerreEvolve (p : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  powerSeriesDxDyApply (expNegThetaSeries θ) p

/-- Definitional unfolding of `laguerreEvolve`. -/
theorem laguerreEvolve_def (p : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    laguerreEvolve p θ = powerSeriesDxDyApply (expNegThetaSeries θ) p := by rfl

/-- Initial condition at $\theta = 0$: `laguerreEvolve p 0 = p`. -/
@[simp]
theorem laguerreEvolve_zero (p : MvPolynomial (Fin 2) ℝ) : laguerreEvolve p 0 = p := by
  rw [laguerreEvolve_def, expNegThetaSeries_zero, powerSeriesDxDyApply_one]

/-- Semigroup property of `laguerreEvolve`:
`laguerreEvolve p (θ₁ + θ₂) = laguerreEvolve (laguerreEvolve p θ₂) θ₁`. -/
theorem laguerreEvolve_add (p : MvPolynomial (Fin 2) ℝ) (θ₁ θ₂ : ℝ) :
    laguerreEvolve p (θ₁ + θ₂) = laguerreEvolve (laguerreEvolve p θ₂) θ₁ := by
  rw [laguerreEvolve_def, expNegThetaSeries_add, powerSeriesDxDyApply_mul,
    ← laguerreEvolve_def, ← laguerreEvolve_def]

/-- Finite sum expansion of `laguerreEvolve p θ`. -/
theorem laguerreEvolve_eq_sum_range (p : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    laguerreEvolve p θ =
      ∑ i ∈ Finset.range (p.degreeOf 0 + 1), ((-θ) ^ i / (i ! : ℝ)) • ((dxdy2 ^ i) p) := by
  rw [laguerreEvolve_def, powerSeriesDxDyApply_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_expNegThetaSeries]

private theorem pderiv_zero_pderiv_one_comm (q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 q) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 q) := by
  induction q using MvPolynomial.induction_on' with
  | add p r hp hr => simp [map_add, hp, hr]
  | monomial e c =>
    rw [eq_fin2Exp e]
    generalize e 0 = a, e 1 = b
    rw [← dxdy2_apply, dxdy2_monomial_fin2Exp, MvPolynomial.pderiv_monomial, fin2Exp_apply_zero]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hsub0 : fin2Exp a b - Finsupp.single 0 1 = fin2Exp (a - 1) b := by
        ext v; fin_cases v <;> simp [fin2Exp_def]
      rw [hsub0, MvPolynomial.pderiv_monomial, fin2Exp_apply_one]
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · have hsub1 : fin2Exp (a - 1) b - Finsupp.single 1 1 = fin2Exp (a - 1) (b - 1) := by
          ext v; fin_cases v <;> simp [fin2Exp_def]
        rw [hsub1]

private theorem pderiv_dxdy2_pow (v : Fin 2) (i : ℕ) (q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv v ((dxdy2 ^ i) q) = (dxdy2 ^ i) (MvPolynomial.pderiv v q) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    fin_cases v
    · simp only [Fin.zero_eta, dxdy2_apply, pderiv_zero_pderiv_one_comm ((dxdy2 ^ i) q)]
    · simp only [Fin.mk_one, dxdy2_apply]
      rw [← pderiv_zero_pderiv_one_comm (MvPolynomial.pderiv 1 ((dxdy2 ^ i) q))]

private theorem degreeOf_zero_pderiv_le (v : Fin 2) (p : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.pderiv v p).degreeOf 0 ≤ p.degreeOf 0 := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro e he
  rw [MvPolynomial.mem_support_iff] at he
  have hsum : MvPolynomial.pderiv v p =
      ∑ d ∈ p.support, MvPolynomial.pderiv v (MvPolynomial.monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hsum, MvPolynomial.coeff_sum] at he
  obtain ⟨d, hd, hde⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial] at hde
  split_ifs at hde with heq
  · subst heq
    have hd_le := MvPolynomial.monomial_le_degreeOf 0 hd
    simp only [Finsupp.tsub_apply]
    omega
  · exact absurd rfl hde

/-- Partial derivatives commute with `laguerreEvolve`. -/
theorem pderiv_laguerreEvolve (v : Fin 2) (p : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    MvPolynomial.pderiv v (laguerreEvolve p θ) = laguerreEvolve (MvPolynomial.pderiv v p) θ := by
  rw [laguerreEvolve_def, laguerreEvolve_def, powerSeriesDxDyApply_def,
    powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le _ (degreeOf_zero_pderiv_le v p), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (MvPolynomial.pderiv v).toLinearMap (_ • _) = _
  rw [LinearMap.map_smul]
  exact congrArg _ (pderiv_dxdy2_pow v i p)

/-- The mixed partial derivative operator `dxdy2` commutes with `laguerreEvolve`. -/
theorem dxdy2_laguerreEvolve (p : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    dxdy2 (laguerreEvolve p θ) = laguerreEvolve (dxdy2 p) θ := by
  rw [dxdy2_apply, pderiv_laguerreEvolve, pderiv_laguerreEvolve, ← dxdy2_apply]

private theorem hasDerivAt_eval_mvPoly_fin2 (q : MvPolynomial (Fin 2) ℝ)
    {rx ry : ℝ → ℝ} {rx' ry' t₀ : ℝ}
    (hx : HasDerivAt rx rx' t₀) (hy : HasDerivAt ry ry' t₀) :
    HasDerivAt (fun t ↦ MvPolynomial.eval ![rx t, ry t] q)
      (MvPolynomial.eval ![rx t₀, ry t₀] (MvPolynomial.pderiv 0 q) * rx' +
        MvPolynomial.eval ![rx t₀, ry t₀] (MvPolynomial.pderiv 1 q) * ry') t₀ := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t₀ a
  | add p r hp hr => simp only [map_add, add_mul]; exact (hp.add hr).congr_deriv (by ring)
  | mul_X p v hp =>
    fin_cases v
    · simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul hx).congr_deriv ?_
      simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
    · simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul hy).congr_deriv ?_
      simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring

private theorem hasDerivAt_neg_pow_div_fact_lag (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (-t) ^ (k + 1) / ((k + 1)! : ℝ)) (-((-θ) ^ k / (k ! : ℝ))) θ := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (-t) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (-θ) ^ k * (-1 : ℝ)) θ :=
    (hasDerivAt_pow (k + 1) (-θ)).comp θ (hasDerivAt_id θ).neg
  refine (hpow.div_const (((k + 1)! : ℝ))).congr_deriv ?_
  have hk1 : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [hk1]; field_simp [hk_ne, hk1_ne]

/-- Chain-rule differentiation of `MvPolynomial.eval ![rx t, ry t] (laguerreEvolve p t)` along
differentiable curves `rx, ry : ℝ → ℝ` at any parameter $\theta \in \mathbb{R}$. -/
theorem hasDerivAt_eval_laguerreEvolve_comp (p : MvPolynomial (Fin 2) ℝ)
    {rx ry : ℝ → ℝ} {rx' ry' θ : ℝ}
    (hx : HasDerivAt rx rx' θ) (hy : HasDerivAt ry ry' θ) :
    HasDerivAt (fun t ↦ MvPolynomial.eval ![rx t, ry t] (laguerreEvolve p t))
      (MvPolynomial.eval ![rx θ, ry θ] (MvPolynomial.pderiv 0 (laguerreEvolve p θ)) * rx' +
        MvPolynomial.eval ![rx θ, ry θ] (MvPolynomial.pderiv 1 (laguerreEvolve p θ)) * ry' -
        MvPolynomial.eval ![rx θ, ry θ] (dxdy2 (laguerreEvolve p θ))) θ := by
  let N := p.degreeOf 0
  let v : ℝ → Fin 2 → ℝ := fun t ↦ ![rx t, ry t]
  let g : ℕ → ℝ → ℝ := fun i t ↦ (-t) ^ i / (i ! : ℝ)
  let g' : ℕ → ℝ := fun i ↦ match i with | 0 => 0 | k + 1 => -((-θ) ^ k / (k ! : ℝ))
  have hg : ∀ i, HasDerivAt (g i) (g' i) θ := fun i ↦ by
    cases i with
    | zero => simpa [g, g'] using hasDerivAt_const θ (1 : ℝ)
    | succ k => simpa [g, g'] using hasDerivAt_neg_pow_div_fact_lag k θ
  have hh : ∀ i, HasDerivAt (fun t ↦ MvPolynomial.eval (v t) ((dxdy2 ^ i) p))
      (MvPolynomial.eval (v θ) (MvPolynomial.pderiv 0 ((dxdy2 ^ i) p)) * rx' +
        MvPolynomial.eval (v θ) (MvPolynomial.pderiv 1 ((dxdy2 ^ i) p)) * ry') θ :=
    fun i ↦ hasDerivAt_eval_mvPoly_fin2 ((dxdy2 ^ i) p) hx hy
  have hsum : HasDerivAt
      (fun t ↦ ∑ i ∈ Finset.range (N + 1), g i t * MvPolynomial.eval (v t) ((dxdy2 ^ i) p))
      (∑ i ∈ Finset.range (N + 1),
        (g' i * MvPolynomial.eval (v θ) ((dxdy2 ^ i) p) +
          g i θ * (MvPolynomial.eval (v θ) (MvPolynomial.pderiv 0 ((dxdy2 ^ i) p)) * rx' +
            MvPolynomial.eval (v θ) (MvPolynomial.pderiv 1 ((dxdy2 ^ i) p)) * ry'))) θ :=
    HasDerivAt.fun_sum fun i _ ↦ (hg i).mul (hh i)
  have hev : (fun t ↦ MvPolynomial.eval (v t) (laguerreEvolve p t)) =
      fun t ↦ ∑ i ∈ Finset.range (N + 1), g i t * MvPolynomial.eval (v t) ((dxdy2 ^ i) p) := by
    ext t; rw [laguerreEvolve_eq_sum_range, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  change HasDerivAt (fun t ↦ MvPolynomial.eval (v t) (laguerreEvolve p t)) _ θ
  rw [hev]
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have hdeg_dxdy : (dxdy2 p).degreeOf 0 ≤ N := by
    rw [dxdy2_apply]
    exact (degreeOf_zero_pderiv_le 0 _).trans (degreeOf_zero_pderiv_le 1 p)
  have hpart1 : (∑ i ∈ Finset.range (N + 1), g' i * MvPolynomial.eval (v θ) ((dxdy2 ^ i) p)) =
      -MvPolynomial.eval (v θ) (dxdy2 (laguerreEvolve p θ)) := by
    rw [Finset.sum_range_succ']
    simp only [g', zero_mul, add_zero]
    rw [dxdy2_laguerreEvolve, laguerreEvolve_def,
      powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le _ hdeg_dxdy, map_sum, Finset.sum_range_succ]
    have htail : (dxdy2 ^ N) (dxdy2 p) = 0 := by
      rw [← mul_apply_eq_comp (dxdy2 ^ N) dxdy2, ← pow_succ]
      exact dxdy2_pow_eq_zero_of_lt (.inl (Nat.lt_succ_self N))
    simp only [htail, smul_zero, map_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_expNegThetaSeries, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      ← mul_apply_eq_comp (dxdy2 ^ i) dxdy2, ← pow_succ, neg_mul]
  have hpart2 : (∑ i ∈ Finset.range (N + 1),
      g i θ * (MvPolynomial.eval (v θ) (MvPolynomial.pderiv 0 ((dxdy2 ^ i) p)) * rx' +
        MvPolynomial.eval (v θ) (MvPolynomial.pderiv 1 ((dxdy2 ^ i) p)) * ry')) =
      MvPolynomial.eval (v θ) (MvPolynomial.pderiv 0 (laguerreEvolve p θ)) * rx' +
        MvPolynomial.eval (v θ) (MvPolynomial.pderiv 1 (laguerreEvolve p θ)) * ry' := by
    rw [pderiv_laguerreEvolve, pderiv_laguerreEvolve, laguerreEvolve_def, laguerreEvolve_def,
      powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le _ (degreeOf_zero_pderiv_le 0 p),
      powerSeriesDxDyApply_eq_sum_of_degreeOf_zero_le _ (degreeOf_zero_pderiv_le 1 p),
      map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_expNegThetaSeries, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      map_mul, map_mul, MvPolynomial.eval_C, pderiv_dxdy2_pow 0 i p, pderiv_dxdy2_pow 1 i p]
    dsimp only [g]; ring
  rw [hpart1, hpart2]; ring

/-- Bivariate Laguerre PDE at arbitrary parameter $\theta \in \mathbb{R}$:
$\frac{\partial}{\partial \theta} q(x, y, \theta) = -q_{xy}(x, y, \theta)$. -/
theorem hasDerivAt_eval_laguerreEvolve (p : MvPolynomial (Fin 2) ℝ) (x y θ : ℝ) :
    HasDerivAt (fun t ↦ MvPolynomial.eval ![x, y] (laguerreEvolve p t))
      (-MvPolynomial.eval ![x, y] (dxdy2 (laguerreEvolve p θ))) θ := by
  simpa using hasDerivAt_eval_laguerreEvolve_comp p (hasDerivAt_const θ x) (hasDerivAt_const θ y)

/-- Bivariate Laguerre PDE at $\theta = 0$:
$\left.\frac{\partial}{\partial \theta}\right|_{\theta=0} q(x, y, \theta) = -p_{xy}(x, y)$. -/
theorem hasDerivAt_eval_laguerreEvolve_theta (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    HasDerivAt (fun θ ↦ MvPolynomial.eval ![x, y] (laguerreEvolve p θ))
      (-MvPolynomial.eval ![x, y] (dxdy2 p)) 0 := by
  simpa [laguerreEvolve_zero] using hasDerivAt_eval_laguerreEvolve p x y 0

/-- Implicit differentiation along a root trajectory $q(r(\theta), 1, \theta) = 0$ near
$\theta = 0$: $p_x(r(0), 1)\, r'(0) - p_{xy}(r(0), 1) = 0$. -/
theorem laguerre_root_deriv_at_zero (p : MvPolynomial (Fin 2) ℝ) {r : ℝ → ℝ} {r' : ℝ}
    (hr : HasDerivAt r r' 0)
    (hroot : ∀ᶠ θ in 𝓝 0, MvPolynomial.eval ![r θ, 1] (laguerreEvolve p θ) = 0) :
    MvPolynomial.eval ![r 0, 1] (MvPolynomial.pderiv 0 p) * r' -
      MvPolynomial.eval ![r 0, 1] (dxdy2 p) = 0 := by
  have h1 : HasDerivAt (fun θ ↦ MvPolynomial.eval ![r θ, 1] (laguerreEvolve p θ))
      (MvPolynomial.eval ![r 0, 1] (MvPolynomial.pderiv 0 p) * r' -
        MvPolynomial.eval ![r 0, 1] (dxdy2 p)) 0 := by
    simpa [laguerreEvolve_zero] using
      hasDerivAt_eval_laguerreEvolve_comp p hr (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hroot)

/-- Explicit root velocity formula $r'(0) = p_{xy}(r(0), 1) / p_x(r(0), 1)$ along a root trajectory
$q(r(\theta), 1, \theta) = 0$ when $p_x(r(0), 1) \ne 0$. -/
theorem laguerre_root_deriv_at_zero_eq_div (p : MvPolynomial (Fin 2) ℝ) {r : ℝ → ℝ} {r' : ℝ}
    (hr : HasDerivAt r r' 0)
    (hroot : ∀ᶠ θ in 𝓝 0, MvPolynomial.eval ![r θ, 1] (laguerreEvolve p θ) = 0)
    (hp' : MvPolynomial.eval ![r 0, 1] (MvPolynomial.pderiv 0 p) ≠ 0) :
    r' = MvPolynomial.eval ![r 0, 1] (dxdy2 p) /
      MvPolynomial.eval ![r 0, 1] (MvPolynomial.pderiv 0 p) :=
  eq_div_of_mul_eq hp' (by linarith [sub_eq_zero.mp (laguerre_root_deriv_at_zero p hr hroot)])

private theorem laguerreLiftPoly_monomial (d k : ℕ) (a : ℝ) :
    laguerreLiftPoly d (Polynomial.monomial k a) =
      MvPolynomial.monomial (fin2Exp k (d + k)) a := by
  rw [laguerreLiftPoly_def, Polynomial.eval₂_monomial, mul_pow,
    show MvPolynomial.X (1 : Fin 2) ^ d *
        (MvPolynomial.C a * (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ k)) =
      MvPolynomial.C a * (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (d + k)) by
      rw [pow_add]; ring,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
  refine congrArg (fun e ↦ MvPolynomial.monomial e a) ?_
  ext v; fin_cases v <;> simp [fin2Exp_def]

/-- First $x$-partial derivative of $q(x, y) = y^d f(x y)$ evaluated at $(x, 1)$ equals $f'(x)$. -/
theorem eval_pderiv_zero_laguerreLiftPoly_one (d : ℕ) (f : ℝ[X]) (x : ℝ) :
    MvPolynomial.eval ![x, 1] (MvPolynomial.pderiv 0 (laguerreLiftPoly d f)) =
      (Polynomial.derivative f).eval x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [laguerreLiftPoly_def, Polynomial.eval₂_add, mul_add, map_add] at hp hq ⊢
    linarith
  | monomial k a =>
    rw [laguerreLiftPoly_monomial, MvPolynomial.pderiv_monomial, fin2Exp_apply_zero,
      Polynomial.derivative_monomial]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hsub : fin2Exp k (d + k) - Finsupp.single 0 1 = fin2Exp (k - 1) (d + k) := by
        ext v; fin_cases v <;> simp [fin2Exp_def]
      rw [hsub, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp [fin2Exp_apply_zero, fin2Exp_apply_one, Polynomial.eval_monomial, mul_assoc]

/-- Mixed partial derivative $q_{xy}(x, 1)$ of $q(x, y) = y^d f(x y)$ equals
$(d + 1) f'(x) + x f''(x)$. -/
theorem eval_dxdy2_laguerreLiftPoly_one (d : ℕ) (f : ℝ[X]) (x : ℝ) :
    MvPolynomial.eval ![x, 1] (dxdy2 (laguerreLiftPoly d f)) =
      ((d : ℝ) + 1) * (Polynomial.derivative f).eval x +
        x * (Polynomial.derivative^[2] f).eval x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : laguerreLiftPoly d (p + q) = laguerreLiftPoly d p + laguerreLiftPoly d q := by
      simp [laguerreLiftPoly_def, Polynomial.eval₂_add, mul_add]
    have hd2 : Polynomial.derivative^[2] (p + q) =
        Polynomial.derivative^[2] p + Polynomial.derivative^[2] q := by
      simp [Function.iterate_succ_apply']
    rw [hadd, map_add, map_add, Polynomial.derivative_add, hd2,
      Polynomial.eval_add, Polynomial.eval_add, hp, hq]
    ring
  | monomial k a =>
    rw [laguerreLiftPoly_monomial, dxdy2_monomial_fin2Exp, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      fin2Exp_apply_zero, fin2Exp_apply_one, Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_zero_apply,
      Polynomial.derivative_monomial, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, Polynomial.eval_monomial]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [one_pow, mul_one]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp; ring
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        rw [pow_succ']
        push_cast
        ring

/-- Root velocity for a lifted univariate polynomial $q(x, y, 0) = y^d f(x y)$ under
`laguerreEvolve`:
$r'(0) = (d + 1) + r(0) \frac{f''(r(0))}{f'(r(0))}$. -/
theorem laguerreLiftPoly_root_deriv_at_zero (d : ℕ) (f : ℝ[X]) {r : ℝ → ℝ} {r' : ℝ}
    (hr : HasDerivAt r r' 0)
    (hroot : ∀ᶠ θ in 𝓝 0,
      MvPolynomial.eval ![r θ, 1] (laguerreEvolve (laguerreLiftPoly d f) θ) = 0)
    (hf' : (Polynomial.derivative f).eval (r 0) ≠ 0) :
    r' = ((d : ℝ) + 1) +
      r 0 * ((Polynomial.derivative^[2] f).eval (r 0) / (Polynomial.derivative f).eval (r 0)) := by
  have hp' : MvPolynomial.eval ![r 0, 1] (MvPolynomial.pderiv 0 (laguerreLiftPoly d f)) ≠ 0 := by
    rwa [eval_pderiv_zero_laguerreLiftPoly_one]
  rw [laguerre_root_deriv_at_zero_eq_div _ hr hroot hp',
    eval_dxdy2_laguerreLiftPoly_one, eval_pderiv_zero_laguerreLiftPoly_one]
  field_simp [hf']

/-- Wishart/Laguerre Brownian motion drift comparison at $\beta = 1$: for $m \le n$ and pairwise
distinct initial squared singular values $\lambda_0, \dots, \lambda_{m - 1}$, along any
differentiable root trajectory $r(\theta)$ of
$e^{-\theta \partial_x \partial_y}\{y^{n - m} \prod_k (x y - \lambda_k)\}|_{y = 1}$ starting at
$r(0) = \lambda_i$, the initial velocity satisfies
$r'(0) = n + \sum_{j \ne i} \frac{\lambda_i + \lambda_j}{\lambda_i - \lambda_j} =
\mathrm{laguerreDrift}(1, n, \lambda, i)$. -/
theorem laguerre_nodal_root_deriv_at_zero {m n : ℕ} (hm : m ≤ n) {lam : Fin m → ℝ}
    (h : Pairwise fun j k ↦ lam j ≠ lam k) (i : Fin m) {r : ℝ → ℝ} {r' : ℝ}
    (hr : HasDerivAt r r' 0)
    (hroot : ∀ᶠ θ in 𝓝 0,
      MvPolynomial.eval ![r θ, 1]
        (laguerreEvolve (laguerreLiftPoly (n - m) (nodalPoly lam)) θ) = 0)
    (hr0 : r 0 = lam i) :
    r' = (n : ℝ) + ∑ j ∈ Finset.univ.erase i, (lam i + lam j) / (lam i - lam j) ∧
      r' = laguerreDrift 1 n lam i := by
  have hf' : (Polynomial.derivative (nodalPoly lam)).eval (r 0) ≠ 0 :=
    hr0 ▸ eval_derivative_nodalPoly_ne_zero h i
  have hvel := laguerreLiftPoly_root_deriv_at_zero (n - m) (nodalPoly lam) hr hroot hf'
  rw [hr0, eval_second_derivative_div_derivative_nodalPoly h i, Finset.mul_sum] at hvel
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)).erase i,
      lam i * (2 / (lam i - lam j)) = 1 + (lam i + lam j) / (lam i - lam j) := fun j hj ↦ by
    have hdiff : lam i - lam j ≠ 0 := sub_ne_zero.mpr (h (Finset.mem_erase.mp hj).1.symm)
    field_simp [hdiff]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hvel
  have hm1 : 1 ≤ m := Fin.pos i
  have hcast : ((n - m : ℕ) : ℝ) + 1 + (m - 1) • (1 : ℝ) = (n : ℝ) := by
    rw [nsmul_eq_mul, mul_one, Nat.cast_sub hm, Nat.cast_sub hm1, Nat.cast_one]
    ring
  have hr_eq : r' = (n : ℝ) + ∑ j ∈ Finset.univ.erase i, (lam i + lam j) / (lam i - lam j) := by
    linarith [hvel, hcast]
  exact ⟨hr_eq, hr_eq.trans (by simp [laguerreDrift_apply])⟩

end LaguerreRootEvolution

end Papers.arxiv_2205_00495
