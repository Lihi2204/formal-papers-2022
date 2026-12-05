module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.LocalVectorIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2211_03839.Defs
public import Papers.arxiv_2211_03839.LocalAgreement

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4.3: Parabolic and Transport Operators, Time Reversal, and Feynman–Kac Formula

This module formalizes the parabolic and transport Cauchy problem operators, uniform ellipticity
condition, time-reversed coefficients, and the Feynman–Kac representation from Section 4.3 of
Luca Di Persio, Yuri Kondratiev, and Viktorya Vardanyan, *Diffusion Approximation for Transport
Equations with Dissipative Drifts for Time Dependent Coefficients* (`arXiv:2211.03839v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_03839.diffusionMatrix`,
  `Papers.arxiv_2211_03839.sum_diffusionMatrix_mul_eq`,
  `Papers.arxiv_2211_03839.IsUniformlyElliptic`,
  `Papers.arxiv_2211_03839.IsUniformlyElliptic.diffusionNormSq_le`:
  the diffusion matrix $a^{ij}(t, x) = (\sigma(t, x)\sigma^*(t, x))^{ij}$, its quadratic form,
  and uniform ellipticity together with the induced Frobenius norm bound.
* `Papers.arxiv_2211_03839.transportOp`, `Papers.arxiv_2211_03839.parabolicOp`,
  `Papers.arxiv_2211_03839.parabolicOp_zero`,
  `Papers.arxiv_2211_03839.parabolicOp_eq_coord_sum`:
  the first-order transport operator $L^0$ and second-order parabolic operator $L^\varepsilon$,
  together with its coordinate expansion in terms of $a^{ij}$ and $b^i$.
* `Papers.arxiv_2211_03839.IsClassicalParabolicSolution`,
  `Papers.arxiv_2211_03839.IsClassicalTransportSolution`:
  classical solution predicates for the parabolic and transport Cauchy problems.
* `Papers.arxiv_2211_03839.revDrift`, `Papers.arxiv_2211_03839.revDiffusion`:
  time-reversed drift and diffusion coefficients on $[0, t]$, preserving measurability,
  dissipativity, difference dissipativity, local Lipschitz continuity, and uniform ellipticity,
  and reducing to the original coefficients in the autonomous case.
* `Papers.arxiv_2211_03839.feynmanKacFunctional`,
  `Papers.arxiv_2211_03839.feynman_kac_timeReversed`,
  `Papers.arxiv_2211_03839.IsClassicalParabolicSolution.eq_of_bounded`,
  `Papers.arxiv_2211_03839.feynman_kac_autonomous`,
  `Papers.arxiv_2211_03839.feynman_kac_transport`,
  `Papers.arxiv_2211_03839.IsClassicalTransportSolution.eq_of_characteristic`,
  `Papers.arxiv_2211_03839.IsClassicalTransportSolution.eq_of_isLocalODESolution`:
  the Feynman–Kac functional, stochastic and deterministic Feynman–Kac representations,
  and uniqueness of classical parabolic and transport solutions.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Diffusion Matrix and Uniform Ellipticity -/

section DiffusionMatrixAndEllipticity

variable {n ι : Type*}

/-- Entry $(i, j)$ of the diffusion matrix $a^{ij}(t, x) = (\sigma(t, x)\sigma^*(t, x))^{ij} =
\sum_{k \in \iota} \sigma_k^i(t, x) \sigma_k^j(t, x)$. -/
def diffusionMatrix [Fintype ι] (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x : EuclideanSpace ℝ n) (i j : n) : ℝ :=
  ∑ k : ι, (σ k t x).ofLp i * (σ k t x).ofLp j

/-- Definitional unfolding of `diffusionMatrix`. -/
theorem diffusionMatrix_def [Fintype ι] (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    diffusionMatrix σ = fun t x i j ↦ ∑ k : ι, (σ k t x).ofLp i * (σ k t x).ofLp j := by rfl

/-- Pointwise evaluation of `diffusionMatrix`. -/
@[simp, grind =]
theorem diffusionMatrix_apply [Fintype ι] (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x : EuclideanSpace ℝ n) (i j : n) :
    diffusionMatrix σ t x i j = ∑ k : ι, (σ k t x).ofLp i * (σ k t x).ofLp j := by rfl

/-- Symmetry of the diffusion matrix: $a^{ij}(t, x) = a^{ji}(t, x)$. -/
theorem diffusionMatrix_symm [Fintype ι] (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x : EuclideanSpace ℝ n) (i j : n) :
    diffusionMatrix σ t x i j = diffusionMatrix σ t x j i := by
  simp only [diffusionMatrix_apply, mul_comm]

/-- Quadratic form identity for the diffusion matrix:
$\sum_{i, j} a^{ij}(t, x) \lambda_i \lambda_j =
\sum_{k} \langle \sigma_k(t, x), \lambda \rangle^2$. -/
theorem sum_diffusionMatrix_mul_eq [Fintype n] [Fintype ι]
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x : EuclideanSpace ℝ n) (lam : n → ℝ) :
    ∑ i : n, ∑ j : n, diffusionMatrix σ t x i j * (lam i * lam j) =
      ∑ k : ι, (⟪σ k t x, WithLp.toLp 2 lam⟫_ℝ) ^ 2 := by
  have hinner (k : ι) :
      (⟪σ k t x, WithLp.toLp 2 lam⟫_ℝ) ^ 2 =
        ∑ i : n, ∑ j : n, ((σ k t x).ofLp i * (σ k t x).ofLp j) * (lam i * lam j) := by
    rw [PiLp.inner_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hinner, diffusionMatrix_apply, Finset.sum_mul]
  calc ∑ i : n, ∑ j : n, ∑ k : ι, (σ k t x).ofLp i * (σ k t x).ofLp j * (lam i * lam j)
      = ∑ i : n, ∑ k : ι, ∑ j : n, (σ k t x).ofLp i * (σ k t x).ofLp j * (lam i * lam j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : ι, ∑ i : n, ∑ j : n, (σ k t x).ofLp i * (σ k t x).ofLp j * (lam i * lam j) :=
        Finset.sum_comm

/-- Quadratic form identity evaluated on a vector $v \in \mathbb{R}^r$. -/
theorem sum_diffusionMatrix_mul_ofLp_eq [Fintype n] [Fintype ι]
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x v : EuclideanSpace ℝ n) :
    ∑ i : n, ∑ j : n, diffusionMatrix σ t x i j * (v.ofLp i * v.ofLp j) =
      ∑ k : ι, (⟪σ k t x, v⟫_ℝ) ^ 2 := by
  simpa only [WithLp.toLp_ofLp] using sum_diffusionMatrix_mul_eq σ t x v.ofLp

/-- Uniform ellipticity of the diffusion matrix on $[0, T] \times \mathbb{R}^r$:
there exists $k > 0$ such that
$k^{-2} \|v\|^2 \le \sum_{i, j} a^{ij}(t, x) v_i v_j \le k^2 \|v\|^2$ for all $t \le T$ and
$x, v \in \mathbb{R}^r$. -/
def IsUniformlyElliptic [Fintype n] [Fintype ι] (T : ℝ≥0) (k : ℝ)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  0 < k ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ∀ v : EuclideanSpace ℝ n,
    k⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
      (∑ i : n, ∑ j : n, diffusionMatrix σ t x i j * (v.ofLp i * v.ofLp j)) ∧
    (∑ i : n, ∑ j : n, diffusionMatrix σ t x i j * (v.ofLp i * v.ofLp j)) ≤
      k ^ 2 * ‖v‖ ^ 2

/-- Definitional unfolding of `IsUniformlyElliptic`. -/
theorem isUniformlyElliptic_def [Fintype n] [Fintype ι] (T : ℝ≥0) (k : ℝ)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    IsUniformlyElliptic T k σ =
      (0 < k ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ∀ v : EuclideanSpace ℝ n,
        k⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
          (∑ i : n, ∑ j : n, diffusionMatrix σ t x i j * (v.ofLp i * v.ofLp j)) ∧
        (∑ i : n, ∑ j : n, diffusionMatrix σ t x i j * (v.ofLp i * v.ofLp j)) ≤
          k ^ 2 * ‖v‖ ^ 2) := by rfl

/-- Definitional `↔` characterization of `IsUniformlyElliptic`. -/
@[simp, grind =]
theorem isUniformlyElliptic_iff [Fintype n] [Fintype ι] {T : ℝ≥0} {k : ℝ}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} :
    IsUniformlyElliptic T k σ ↔
      0 < k ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ∀ v : EuclideanSpace ℝ n,
        k⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
          (∑ i : n, ∑ j : n, diffusionMatrix σ t x i j * (v.ofLp i * v.ofLp j)) ∧
        (∑ i : n, ∑ j : n, diffusionMatrix σ t x i j * (v.ofLp i * v.ofLp j)) ≤
          k ^ 2 * ‖v‖ ^ 2 := by rfl

/-- Uniform ellipticity implies a uniform Frobenius norm bound on $[0, T] \times \mathbb{R}^r$:
$|\sigma(t, x)|^2 \le |n| \cdot k^2$. -/
theorem IsUniformlyElliptic.diffusionNormSq_le [Fintype n] [Fintype ι] {T : ℝ≥0} {k : ℝ}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : IsUniformlyElliptic T k σ) {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ n) :
    diffusionNormSq σ t x ≤ (Fintype.card n : ℝ) * k ^ 2 := by
  classical
  have hnorm_sum :
      diffusionNormSq σ t x = ∑ i : n, ∑ j : ι, ((σ j t x).ofLp i) ^ 2 := by
    rw [diffusionNormSq_apply]
    have hcol (j : ι) : ‖σ j t x‖ ^ 2 = ∑ i : n, ((σ j t x).ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hcol]
    exact Finset.sum_comm
  rw [hnorm_sum]
  calc ∑ i : n, ∑ j : ι, ((σ j t x).ofLp i) ^ 2
      ≤ ∑ _i : n, k ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := (h.2 t ht x (EuclideanSpace.single i (1 : ℝ))).2
        rw [sum_diffusionMatrix_mul_ofLp_eq] at hi
        have hinner (j : ι) :
            ⟪σ j t x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = (σ j t x).ofLp i := by
          rw [PiLp.inner_apply]
          simp [EuclideanSpace.single]
        have hnorm1 : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [EuclideanSpace.single]
        simp_rw [hinner, hnorm1, mul_one] at hi
        exact hi
    _ = (Fintype.card n : ℝ) * k ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Uniform ellipticity implies a uniform Euclidean norm bound on each diffusion column
$\|\sigma_j(t, x)\| \le \sqrt{|n|} \cdot k$ for all $t \le T$ and $x \in \mathbb{R}^r$. -/
theorem IsUniformlyElliptic.norm_col_le [Fintype n] [Fintype ι] {T : ℝ≥0} {k : ℝ}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : IsUniformlyElliptic T k σ) (j : ι) {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ n) :
    ‖σ j t x‖ ≤ Real.sqrt (Fintype.card n : ℝ) * k := by
  have hsq : ‖σ j t x‖ ^ 2 ≤ (Real.sqrt (Fintype.card n : ℝ) * k) ^ 2 := by
    calc ‖σ j t x‖ ^ 2
        ≤ diffusionNormSq σ t x := by
          rw [diffusionNormSq_apply]
          exact Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖σ m t x‖) (Finset.mem_univ j)
      _ ≤ (Fintype.card n : ℝ) * k ^ 2 := h.diffusionNormSq_le ht x
      _ = (Real.sqrt (Fintype.card n : ℝ) * k) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hrhs : 0 ≤ Real.sqrt (Fintype.card n : ℝ) * k :=
    mul_nonneg (Real.sqrt_nonneg _) h.1.le
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs]
  exact Real.sqrt_le_sqrt hsq

end DiffusionMatrixAndEllipticity

/-! ### 2. Transport and Parabolic Differential Operators -/

section DifferentialOperators

variable {n ι : Type*}

/-- First-order transport differential operator
$(L^0 v)(t, x) = D_x v(t, x) [b(t, x)] =
\sum_{i} b^i(t, x) \frac{\partial v}{\partial x^i}(t, x)$. -/
def transportOp (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (v : ℝ → EuclideanSpace ℝ n → ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ n) : ℝ :=
  fderiv ℝ (v (t : ℝ)) x (b t x)

/-- Definitional unfolding of `transportOp`. -/
theorem transportOp_def (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (v : ℝ → EuclideanSpace ℝ n → ℝ) :
    transportOp b v = fun (t : ℝ≥0) x ↦ fderiv ℝ (v (t : ℝ)) x (b t x) := by rfl

/-- Pointwise evaluation of `transportOp`. -/
@[simp, grind =]
theorem transportOp_apply (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (v : ℝ → EuclideanSpace ℝ n → ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ n) :
    transportOp b v t x = fderiv ℝ (v (t : ℝ)) x (b t x) := by rfl

/-- Second-order parabolic differential operator with small parameter $\varepsilon$:
$(L^\varepsilon v)(t, x) = \frac{\varepsilon^2}{2} \sum_{k} D_x^2 v(t, x)[\sigma_k(t, x),
\sigma_k(t, x)] + D_x v(t, x)[b(t, x)]$. -/
def parabolicOp [Fintype ι] (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (v : ℝ → EuclideanSpace ℝ n → ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ n) : ℝ :=
  (ε ^ 2 / 2) * (∑ k : ι, fderiv ℝ (fderiv ℝ (v (t : ℝ))) x (σ k t x) (σ k t x)) +
    fderiv ℝ (v (t : ℝ)) x (b t x)

/-- Definitional unfolding of `parabolicOp`. -/
theorem parabolicOp_def [Fintype ι]
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (v : ℝ → EuclideanSpace ℝ n → ℝ) :
    parabolicOp b σ ε v = fun (t : ℝ≥0) x ↦
      (ε ^ 2 / 2) * (∑ k : ι, fderiv ℝ (fderiv ℝ (v (t : ℝ))) x (σ k t x) (σ k t x)) +
        fderiv ℝ (v (t : ℝ)) x (b t x) := by rfl

/-- Pointwise evaluation of `parabolicOp`. -/
@[simp, grind =]
theorem parabolicOp_apply [Fintype ι]
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (v : ℝ → EuclideanSpace ℝ n → ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ n) :
    parabolicOp b σ ε v t x =
      (ε ^ 2 / 2) * (∑ k : ι, fderiv ℝ (fderiv ℝ (v (t : ℝ))) x (σ k t x) (σ k t x)) +
        fderiv ℝ (v (t : ℝ)) x (b t x) := by rfl

/-- Setting $\varepsilon = 0$ reduces the parabolic operator to the transport operator. -/
theorem parabolicOp_zero [Fintype ι]
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (v : ℝ → EuclideanSpace ℝ n → ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ n) :
    parabolicOp b σ 0 v t x = transportOp b v t x := by
  simp [parabolicOp_apply, transportOp_apply]

/-- Coordinate expansion of `parabolicOp` in terms of the diffusion matrix $a^{ij} =
(\sigma \sigma^*)^{ij}$ and standard basis partial derivatives. -/
theorem parabolicOp_eq_coord_sum [Fintype n] [Fintype ι] [DecidableEq n]
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (v : ℝ → EuclideanSpace ℝ n → ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ n) :
    parabolicOp b σ ε v t x =
      (ε ^ 2 / 2) *
        (∑ i : n, ∑ j : n, diffusionMatrix σ t x i j *
          fderiv ℝ (fderiv ℝ (v (t : ℝ))) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
      ∑ i : n, (b t x).ofLp i *
        fderiv ℝ (v (t : ℝ)) x (EuclideanSpace.single i (1 : ℝ)) := by
  have hexp (u : EuclideanSpace ℝ n) :
      u = ∑ i : n, (u.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  have hfirst :
      fderiv ℝ (v (t : ℝ)) x (b t x) =
        ∑ i : n, (b t x).ofLp i * fderiv ℝ (v (t : ℝ)) x (EuclideanSpace.single i (1 : ℝ)) := by
    conv_lhs => rw [hexp (b t x)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hsecond_col (k : ι) :
      fderiv ℝ (fderiv ℝ (v (t : ℝ))) x (σ k t x) (σ k t x) =
        ∑ i : n, ∑ j : n, ((σ k t x).ofLp i * (σ k t x).ofLp j) *
          fderiv ℝ (fderiv ℝ (v (t : ℝ))) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
    let B : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
      fderiv ℝ (fderiv ℝ (v (t : ℝ))) x
    change B (σ k t x) (σ k t x) = _
    have h1 :
        B (σ k t x) = ∑ i : n, ((σ k t x).ofLp i) • B (EuclideanSpace.single i (1 : ℝ)) := by
      conv_lhs => rw [hexp (σ k t x)]
      simp only [map_sum, map_smul]
    rw [h1, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => arg 2; rw [hexp (σ k t x)]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [parabolicOp_apply, hfirst]
  congr 1
  congr 1
  simp_rw [hsecond_col, diffusionMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

end DifferentialOperators

/-! ### 3. Classical PDE Solution Predicates -/

section ClassicalPDESolutions

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Classical $C^2$ solution of the parabolic Cauchy problem
$\partial_t v = L^\varepsilon v + c v + g$ on $[0, T] \times \mathbb{R}^r$ with initial data
$v(0, x) = f(x)$. -/
def IsClassicalParabolicSolution (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (c g f : EuclideanSpace ℝ n → ℝ) (ε : ℝ) (T : ℝ≥0)
    (v : ℝ → EuclideanSpace ℝ n → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry v) ∧
  (∀ x, v 0 x = f x) ∧
  ∀ t ≤ T, ∀ x, deriv (fun s ↦ v s x) (t : ℝ) =
    parabolicOp b σ ε v t x + c x * v (t : ℝ) x + g x

/-- Definitional unfolding of `IsClassicalParabolicSolution`. -/
theorem isClassicalParabolicSolution_def (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (c g f : EuclideanSpace ℝ n → ℝ) (ε : ℝ) (T : ℝ≥0)
    (v : ℝ → EuclideanSpace ℝ n → ℝ) :
    IsClassicalParabolicSolution b σ c g f ε T v =
      (ContDiff ℝ 2 (Function.uncurry v) ∧
      (∀ x, v 0 x = f x) ∧
      ∀ t ≤ T, ∀ x, deriv (fun s ↦ v s x) (t : ℝ) =
        parabolicOp b σ ε v t x + c x * v (t : ℝ) x + g x) := by rfl

/-- Definitional `↔` characterization of `IsClassicalParabolicSolution`. -/
@[simp, grind =]
theorem isClassicalParabolicSolution_iff {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {c g f : EuclideanSpace ℝ n → ℝ} {ε : ℝ} {T : ℝ≥0}
    {v : ℝ → EuclideanSpace ℝ n → ℝ} :
    IsClassicalParabolicSolution b σ c g f ε T v ↔
      ContDiff ℝ 2 (Function.uncurry v) ∧
      (∀ x, v 0 x = f x) ∧
      ∀ t ≤ T, ∀ x, deriv (fun s ↦ v s x) (t : ℝ) =
        parabolicOp b σ ε v t x + c x * v (t : ℝ) x + g x := by rfl

/-- Classical $C^1$ solution of the first-order transport Cauchy problem
$\partial_t v = L^0 v + c v + g$ on $[0, T] \times \mathbb{R}^r$ with initial data
$v(0, x) = f(x)$. -/
def IsClassicalTransportSolution (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (c g f : EuclideanSpace ℝ n → ℝ) (T : ℝ≥0)
    (v : ℝ → EuclideanSpace ℝ n → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry v) ∧
  (∀ x, v 0 x = f x) ∧
  ∀ t ≤ T, ∀ x, deriv (fun s ↦ v s x) (t : ℝ) =
    transportOp b v t x + c x * v (t : ℝ) x + g x

/-- Definitional unfolding of `IsClassicalTransportSolution`. -/
theorem isClassicalTransportSolution_def (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (c g f : EuclideanSpace ℝ n → ℝ) (T : ℝ≥0)
    (v : ℝ → EuclideanSpace ℝ n → ℝ) :
    IsClassicalTransportSolution b c g f T v =
      (ContDiff ℝ 1 (Function.uncurry v) ∧
      (∀ x, v 0 x = f x) ∧
      ∀ t ≤ T, ∀ x, deriv (fun s ↦ v s x) (t : ℝ) =
        transportOp b v t x + c x * v (t : ℝ) x + g x) := by rfl

/-- Definitional `↔` characterization of `IsClassicalTransportSolution`. -/
@[simp, grind =]
theorem isClassicalTransportSolution_iff {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {c g f : EuclideanSpace ℝ n → ℝ} {T : ℝ≥0}
    {v : ℝ → EuclideanSpace ℝ n → ℝ} :
    IsClassicalTransportSolution b c g f T v ↔
      ContDiff ℝ 1 (Function.uncurry v) ∧
      (∀ x, v 0 x = f x) ∧
      ∀ t ≤ T, ∀ x, deriv (fun s ↦ v s x) (t : ℝ) =
        transportOp b v t x + c x * v (t : ℝ) x + g x := by rfl

/-- A classical parabolic solution at $\varepsilon = 0$ is a classical transport solution. -/
theorem IsClassicalParabolicSolution.isClassicalTransportSolution_zero
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {c g f : EuclideanSpace ℝ n → ℝ} {T : ℝ≥0} {v : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : IsClassicalParabolicSolution b σ c g f 0 T v) :
    IsClassicalTransportSolution b c g f T v := by
  refine ⟨hv.1.of_le (by norm_num), hv.2.1, fun t ht x ↦ ?_⟩
  simpa only [parabolicOp_zero] using hv.2.2 t ht x

end ClassicalPDESolutions

/-! ### 4. Time-Reversed Coefficients -/

section TimeReversal

variable {n ι : Type*}

/-- Time-reversed drift coefficient $\tilde{b}_t(s, x) = b(t - s, x)$ for a fixed horizon
$t \in \mathbb{R}_{\ge 0}$. -/
def revDrift (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (t : ℝ≥0)
    (s : ℝ≥0) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  b (t - s) x

/-- Definitional unfolding of `revDrift`. -/
theorem revDrift_def (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (t : ℝ≥0) :
    revDrift b t = fun s x ↦ b (t - s) x := by rfl

/-- Pointwise evaluation of `revDrift`. -/
@[simp, grind =]
theorem revDrift_apply (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t s : ℝ≥0) (x : EuclideanSpace ℝ n) :
    revDrift b t s x = b (t - s) x := by rfl

/-- Time-reversed diffusion coefficient $\tilde{\sigma}_{t, k}(s, x) = \sigma_k(t - s, x)$ for a
fixed horizon $t \in \mathbb{R}_{\ge 0}$. -/
def revDiffusion (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (t : ℝ≥0)
    (k : ι) (s : ℝ≥0) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  σ k (t - s) x

/-- Definitional unfolding of `revDiffusion`. -/
theorem revDiffusion_def (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (t : ℝ≥0) :
    revDiffusion σ t = fun k s x ↦ σ k (t - s) x := by rfl

/-- Pointwise evaluation of `revDiffusion`. -/
@[simp, grind =]
theorem revDiffusion_apply (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (k : ι) (s : ℝ≥0) (x : EuclideanSpace ℝ n) :
    revDiffusion σ t k s x = σ k (t - s) x := by rfl

/-- Joint measurability is preserved by `revDrift`. -/
theorem measurable_uncurry_revDrift {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb : Measurable (Function.uncurry b)) (t : ℝ≥0) :
    Measurable (Function.uncurry (revDrift b t)) :=
  hb.comp (((continuous_const.sub continuous_id).measurable.comp measurable_fst).prodMk
    measurable_snd)

/-- Joint measurability is preserved by `revDiffusion`. -/
theorem measurable_uncurry_revDiffusion {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hσ : ∀ k, Measurable (Function.uncurry (σ k))) (t : ℝ≥0) (k : ι) :
    Measurable (Function.uncurry (revDiffusion σ t k)) :=
  (hσ k).comp (((continuous_const.sub continuous_id).measurable.comp measurable_fst).prodMk
    measurable_snd)

/-- Time reversal preserves `HasDissipativeCoeff` on any horizon `S` whenever `t ≤ T`. -/
theorem HasDissipativeCoeff.revCoeff [Fintype n] [Fintype ι] {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasDissipativeCoeff T K_T b σ) {t : ℝ≥0} (ht : t ≤ T) (S : ℝ≥0) :
    HasDissipativeCoeff S K_T (revDrift b t) (revDiffusion σ t) := by
  rw [hasDissipativeCoeff_iff] at h ⊢
  refine ⟨h.1, fun s _ x ↦ ?_⟩
  simpa only [diffusionNormSq_apply, revDrift_apply, revDiffusion_apply] using
    h.2 (t - s) (tsub_le_self.trans ht) x

/-- Time reversal preserves `HasDifferenceDissipativeDrift` on any horizon `S` whenever
`t ≤ T`. -/
theorem HasDifferenceDissipativeDrift.revDrift [Fintype n] {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasDifferenceDissipativeDrift T K_T b) {t : ℝ≥0} (ht : t ≤ T) (S : ℝ≥0) :
    HasDifferenceDissipativeDrift S K_T (revDrift b t) := by
  rw [hasDifferenceDissipativeDrift_iff] at h ⊢
  exact ⟨h.1, fun s _ x y ↦ h.2 (t - s) (tsub_le_self.trans ht) x y⟩

/-- Time reversal preserves `HasLocalLipschitzCoeff` on any horizon `S` whenever `t ≤ T`. -/
theorem HasLocalLipschitzCoeff.revCoeff [Fintype n] [Fintype ι] {T : ℝ≥0} {N L_NT : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasLocalLipschitzCoeff T N L_NT b σ) {t : ℝ≥0} (ht : t ≤ T) (S : ℝ≥0) :
    HasLocalLipschitzCoeff S N L_NT (revDrift b t) (revDiffusion σ t) := by
  rw [hasLocalLipschitzCoeff_iff] at h ⊢
  refine ⟨h.1, fun s _ x y hx hy ↦ ?_⟩
  simpa only [diffusionDistSq_apply, revDrift_apply, revDiffusion_apply] using
    h.2 (t - s) (tsub_le_self.trans ht) x y hx hy

/-- Time reversal preserves `HasLinearGrowthCoeff` on any horizon `S` whenever `t ≤ T`. -/
theorem HasLinearGrowthCoeff.revCoeff [Fintype n] [Fintype ι] {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasLinearGrowthCoeff T K_T b σ) {t : ℝ≥0} (ht : t ≤ T) (S : ℝ≥0) :
    HasLinearGrowthCoeff S K_T (revDrift b t) (revDiffusion σ t) := by
  rw [hasLinearGrowthCoeff_iff] at h ⊢
  refine ⟨h.1, fun s _ x ↦ ?_⟩
  simpa only [diffusionNormSq_apply, revDrift_apply, revDiffusion_apply] using
    h.2 (t - s) (tsub_le_self.trans ht) x

/-- Time reversal preserves `HasSumLipschitzCoeff` on any horizon `S` whenever `t ≤ T`. -/
theorem HasSumLipschitzCoeff.revCoeff [Fintype n] [Fintype ι] {T : ℝ≥0} {L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasSumLipschitzCoeff T L_T b σ) {t : ℝ≥0} (ht : t ≤ T) (S : ℝ≥0) :
    HasSumLipschitzCoeff S L_T (revDrift b t) (revDiffusion σ t) := by
  rw [hasSumLipschitzCoeff_iff] at h ⊢
  refine ⟨h.1, fun s _ x y ↦ ?_⟩
  simpa only [diffusionDistSq_apply, revDrift_apply, revDiffusion_apply] using
    h.2 (t - s) (tsub_le_self.trans ht) x y

/-- Time reversal preserves `IsUniformlyElliptic` on any horizon `S` whenever `t ≤ T`. -/
theorem IsUniformlyElliptic.revDiffusion [Fintype n] [Fintype ι] {T : ℝ≥0} {k : ℝ}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : IsUniformlyElliptic T k σ) {t : ℝ≥0} (ht : t ≤ T) (S : ℝ≥0) :
    IsUniformlyElliptic S k (revDiffusion σ t) :=
  ⟨h.1, fun s _ x v ↦ h.2 (t - s) (tsub_le_self.trans ht) x v⟩

/-- Autonomous drift is invariant under time reversal. -/
theorem revDrift_autonomous {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {b₀ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} (hb : ∀ s x, b s x = b₀ x) (t : ℝ≥0) :
    revDrift b t = b := by
  ext s x i
  simp only [revDrift_apply, hb]

/-- Autonomous diffusion is invariant under time reversal. -/
theorem revDiffusion_autonomous {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ₀ : ι → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hσ : ∀ k s x, σ k s x = σ₀ k x) (t : ℝ≥0) :
    revDiffusion σ t = σ := by
  ext k s x i
  simp only [revDiffusion_apply, hσ]

end TimeReversal

/-! ### 5. Feynman–Kac Functional and Representation Theorems -/

section FeynmanKacFunctional

variable {Ω n : Type*}

/-- Pathwise Feynman–Kac functional at horizon $t$:
$$f(X_t) \exp\Bigl(\int_0^t c(X_s)\,ds\Bigr) +
\int_0^t g(X_s) \exp\Bigl(\int_0^s c(X_r)\,dr\Bigr)\,ds.$$ -/
def feynmanKacFunctional (c g f : EuclideanSpace ℝ n → ℝ) (t : ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (ω : Ω) : ℝ :=
  f (X t ω) * Real.exp (∫ s in Set.Ioc 0 t, c (X s ω) ∂nnvolume) +
    ∫ s in Set.Ioc 0 t,
      g (X s ω) * Real.exp (∫ r in Set.Ioc 0 s, c (X r ω) ∂nnvolume) ∂nnvolume

/-- Definitional unfolding of `feynmanKacFunctional`. -/
theorem feynmanKacFunctional_def (c g f : EuclideanSpace ℝ n → ℝ) (t : ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    feynmanKacFunctional c g f t X = fun ω ↦
      f (X t ω) * Real.exp (∫ s in Set.Ioc 0 t, c (X s ω) ∂nnvolume) +
        ∫ s in Set.Ioc 0 t,
          g (X s ω) * Real.exp (∫ r in Set.Ioc 0 s, c (X r ω) ∂nnvolume) ∂nnvolume := by rfl

/-- Pointwise evaluation of `feynmanKacFunctional`. -/
@[simp, grind =]
theorem feynmanKacFunctional_apply (c g f : EuclideanSpace ℝ n → ℝ) (t : ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (ω : Ω) :
    feynmanKacFunctional c g f t X ω =
      f (X t ω) * Real.exp (∫ s in Set.Ioc 0 t, c (X s ω) ∂nnvolume) +
        ∫ s in Set.Ioc 0 t,
          g (X s ω) * Real.exp (∫ r in Set.Ioc 0 s, c (X r ω) ∂nnvolume) ∂nnvolume := by rfl

/-- When $c = 0$ and $g = 0$, the Feynman–Kac functional reduces to $f(X_t(\omega))$. -/
theorem feynmanKacFunctional_zero_cg (f : EuclideanSpace ℝ n → ℝ) (t : ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (ω : Ω) :
    feynmanKacFunctional (fun _ ↦ 0) (fun _ ↦ 0) f t X ω = f (X t ω) := by
  simp [feynmanKacFunctional_apply]

end FeynmanKacFunctional

section FeynmanKac

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-! #### Private space-time calculus and measure helpers -/

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Set.Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma denseRange_rat_toNNReal : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
  (Function.Surjective.denseRange fun x : ℝ≥0 ↦ ⟨(x : ℝ), Real.toNNReal_coe⟩).comp
    Rat.denseRange_cast continuous_real_toNNReal

private def projTime (d : Type*) : EuclideanSpace ℝ (Option d) →L[ℝ] ℝ :=
  EuclideanSpace.proj (none : Option d)

private def projSpace (d : Type*) [Fintype d] :
    EuclideanSpace ℝ (Option d) →L[ℝ] EuclideanSpace ℝ d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : d ↦ z.ofLp (some i))
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

private def liftSpace (d : Type*) [Fintype d] :
    EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ (Option d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun j : Option d ↦ Option.elim' (0 : ℝ) y.ofLp j)
      map_add' := fun _ _ ↦ by ext j; cases j <;> simp
      map_smul' := fun _ _ ↦ by ext j; cases j <;> simp }

private def eTime (d : Type*) : EuclideanSpace ℝ (Option d) :=
  WithLp.toLp 2 (fun j : Option d ↦ Option.elim' (1 : ℝ) (fun _ ↦ (0 : ℝ)) j)

private lemma spaceTime_decomp (z : EuclideanSpace ℝ (Option n)) :
    z = (projTime n z) • eTime n + liftSpace n (projSpace n z) := by
  ext j
  cases j <;> simp [projTime, projSpace, liftSpace, eTime]

private lemma fderiv_spaceTime_lift {v : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (z : EuclideanSpace ℝ (Option n))
    (y : EuclideanSpace ℝ n) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Option n) ↦
      Function.uncurry v (projTime n w, projSpace n w)) z (liftSpace n y) =
      fderiv ℝ (v (projTime n z)) (projSpace n z) y := by
  let F : EuclideanSpace ℝ (Option n) → ℝ :=
    fun w ↦ Function.uncurry v (projTime n w, projSpace n w)
  have hF : ContDiff ℝ 2 F := hv.comp ((projTime n).contDiff.prodMk (projSpace n).contDiff)
  let φ : EuclideanSpace ℝ n → EuclideanSpace ℝ (Option n) :=
    fun w ↦ (projTime n z) • eTime n + liftSpace n w
  have hφ_at : φ (projSpace n z) = z := (spaceTime_decomp z).symm
  have hφ_deriv : HasFDerivAt φ (liftSpace n) (projSpace n z) :=
    (liftSpace n).hasFDerivAt.const_add ((projTime n z) • eTime n)
  have hcomp : HasFDerivAt (F ∘ φ) ((fderiv ℝ F z).comp (liftSpace n)) (projSpace n z) := by
    have hFd : HasFDerivAt F (fderiv ℝ F z) (φ (projSpace n z)) := by
      rw [hφ_at]; exact (hF.differentiable (by norm_num) z).hasFDerivAt
    exact hFd.comp (projSpace n z) hφ_deriv
  have hFφ : F ∘ φ = v (projTime n z) := by
    ext w
    have hp1 : projTime n (φ w) = projTime n z := by
      simp [φ, projTime, eTime, liftSpace]
    have hp2 : projSpace n (φ w) = w := by
      ext i; simp [φ, projSpace, eTime, liftSpace]
    simp [F, Function.comp_apply, hp1, hp2]
  rw [hFφ] at hcomp
  simpa only [ContinuousLinearMap.comp_apply] using
    congrArg (fun L : EuclideanSpace ℝ n →L[ℝ] ℝ ↦ L y) hcomp.fderiv.symm

private lemma fderiv_spaceTime_time {v : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (z : EuclideanSpace ℝ (Option n)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Option n) ↦
      Function.uncurry v (projTime n w, projSpace n w)) z (eTime n) =
      deriv (fun s ↦ v s (projSpace n z)) (projTime n z) := by
  let F : EuclideanSpace ℝ (Option n) → ℝ :=
    fun w ↦ Function.uncurry v (projTime n w, projSpace n w)
  have hF : ContDiff ℝ 2 F := hv.comp ((projTime n).contDiff.prodMk (projSpace n).contDiff)
  let ψ : ℝ → EuclideanSpace ℝ (Option n) :=
    fun s ↦ liftSpace n (projSpace n z) + s • eTime n
  have hψ_at : ψ (projTime n z) = z := by
    dsimp only [ψ]; rw [add_comm]; exact (spaceTime_decomp z).symm
  have hψ_deriv : HasDerivAt ψ (eTime n) (projTime n z) := by
    simpa only [ψ, id, one_smul] using
      ((hasDerivAt_id (projTime n z)).smul_const (eTime n)).const_add
        (liftSpace n (projSpace n z))
  have hcomp : HasDerivAt (F ∘ ψ) (fderiv ℝ F z (eTime n)) (projTime n z) := by
    have hFd : HasFDerivAt F (fderiv ℝ F z) (ψ (projTime n z)) := by
      rw [hψ_at]; exact (hF.differentiable (by norm_num) z).hasFDerivAt
    exact hFd.comp_hasDerivAt (projTime n z) hψ_deriv
  have hFψ : F ∘ ψ = fun s ↦ v s (projSpace n z) := by
    ext s
    have hp1 : projTime n (ψ s) = s := by simp [ψ, projTime, eTime, liftSpace]
    have hp2 : projSpace n (ψ s) = projSpace n z := by
      ext i; simp [ψ, projSpace, eTime, liftSpace]
    simp [F, Function.comp_apply, hp1, hp2]
  rw [hFψ] at hcomp
  exact hcomp.deriv.symm

private lemma fderiv2_spaceTime_lift {v : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (z : EuclideanSpace ℝ (Option n))
    (y : EuclideanSpace ℝ n) :
    fderiv ℝ (fderiv ℝ (fun w : EuclideanSpace ℝ (Option n) ↦
      Function.uncurry v (projTime n w, projSpace n w))) z (liftSpace n y) (liftSpace n y) =
      fderiv ℝ (fderiv ℝ (v (projTime n z))) (projSpace n z) y y := by
  let F : EuclideanSpace ℝ (Option n) → ℝ :=
    fun w ↦ Function.uncurry v (projTime n w, projSpace n w)
  have hF : ContDiff ℝ 2 F := hv.comp ((projTime n).contDiff.prodMk (projSpace n).contDiff)
  let φ : EuclideanSpace ℝ n → EuclideanSpace ℝ (Option n) :=
    fun w ↦ (projTime n z) • eTime n + liftSpace n w
  have hφ_at : φ (projSpace n z) = z := (spaceTime_decomp z).symm
  have hφ_deriv : HasFDerivAt φ (liftSpace n) (projSpace n z) :=
    (liftSpace n).hasFDerivAt.const_add ((projTime n z) • eTime n)
  have hG1 : HasFDerivAt (fun w ↦ fderiv ℝ F w (liftSpace n y))
      ((ContinuousLinearMap.apply ℝ ℝ (liftSpace n y)).comp (fderiv ℝ (fderiv ℝ F) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (liftSpace n y)).hasFDerivAt.comp z
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
  have hcomp1 : HasFDerivAt (fun w ↦ fderiv ℝ F (φ w) (liftSpace n y))
      (((ContinuousLinearMap.apply ℝ ℝ (liftSpace n y)).comp
        (fderiv ℝ (fderiv ℝ F) z)).comp (liftSpace n)) (projSpace n z) := by
    have hG1' : HasFDerivAt (fun w ↦ fderiv ℝ F w (liftSpace n y))
        ((ContinuousLinearMap.apply ℝ ℝ (liftSpace n y)).comp (fderiv ℝ (fderiv ℝ F) z))
        (φ (projSpace n z)) := by
      rwa [hφ_at]
    exact hG1'.comp (projSpace n z) hφ_deriv
  have hGeq : (fun w ↦ fderiv ℝ F (φ w) (liftSpace n y)) =
      fun w ↦ fderiv ℝ (v (projTime n z)) w y := by
    ext w
    have hp1 : projTime n (φ w) = projTime n z := by simp [φ, projTime, eTime, liftSpace]
    have hp2 : projSpace n (φ w) = w := by ext i; simp [φ, projSpace, eTime, liftSpace]
    simpa only [hp1, hp2] using fderiv_spaceTime_lift hv (φ w) y
  have hvt : ContDiff ℝ 2 (v (projTime n z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have hcomp2 : HasFDerivAt (fun w ↦ fderiv ℝ (v (projTime n z)) w y)
      ((ContinuousLinearMap.apply ℝ ℝ y).comp
        (fderiv ℝ (fderiv ℝ (v (projTime n z))) (projSpace n z))) (projSpace n z) :=
    (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp (projSpace n z)
      ((hvt.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        (projSpace n z)).hasFDerivAt
  rw [hGeq] at hcomp1
  have huniq := hcomp1.unique hcomp2
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
    congrArg (fun L : EuclideanSpace ℝ n →L[ℝ] ℝ ↦ L y) huniq

omit [Fintype n] [Fintype ι] in
private lemma exists_common_localizingSequence
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {τ₀ : ℕ → Ω → WithTop ℝ≥0} (hτ₀ : IsLocalizingSequence ℱ τ₀ P)
    (s : Finset ι) {τ : ι → ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ k ∈ s, IsLocalizingSequence ℱ (τ k) P) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ σ P ∧
      (∀ m ω, σ m ω ≤ τ₀ m ω) ∧ ∀ k ∈ s, ∀ m ω, σ m ω ≤ τ k m ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨τ₀, hτ₀, fun _ _ ↦ le_rfl, fun _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨σ, hσ, hσ0, hσs⟩ := ih fun k hk ↦ hτ k (Finset.mem_insert_of_mem hk)
    refine ⟨fun m ω ↦ min (τ a m ω) (σ m ω), (hτ a (Finset.mem_insert_self a s)).min hσ,
      fun m ω ↦ (min_le_right _ _).trans (hσ0 m ω), fun k hk m ω ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hσs k hks m ω)

omit [Fintype n] [Fintype ι] in
private lemma brownianIntegrable_ite_le_of_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (hle : ∀ ω, σ ω ≤ τ ω)
    (hHτ : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0)) :
    BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) := by
  have hpred : IsStronglyPredictable ℱ
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) :=
    (hH.ite_le hσ).isStronglyPredictable
  refine ⟨hpred, fun T ↦ (hHτ.2 T).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  dsimp only [Function.uncurry]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (hle p.2)) h2
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

private lemma untopA_min_le_left (u : ℝ≥0) (a : WithTop ℝ≥0) :
    (min (u : WithTop ℝ≥0) a).untopA ≤ u := by
  cases a with
  | top => rw [min_top_right]; rfl
  | coe r => rw [← WithTop.coe_min]; exact min_le_left u r

private lemma untopA_min_eq_left_of_le {u : ℝ≥0} {a : WithTop ℝ≥0} (h : (u : WithTop ℝ≥0) ≤ a) :
    (min (u : WithTop ℝ≥0) a).untopA = u := by
  rw [min_eq_left h]; rfl

/-- **Time-reversed Feynman–Kac representation** for bounded classical solutions of the parabolic
Cauchy problem $\partial_t v = L^\varepsilon v + c v + g$, $v(0, x) = f(x)$ with time-dependent
coefficients: evaluating the Feynman–Kac functional along any local strong solution of the
time-reversed perturbed SDE with coefficients $\tilde{b}_t(s, y) = b(t - s, y)$ and
$\tilde{\sigma}_t(s, y) = \sigma(t - s, y)$ starting from $x$ recovers $v(t, x)$. -/
theorem feynman_kac_timeReversed
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {c g f : EuclideanSpace ℝ n → ℝ} {ε : ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    {v : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : IsClassicalParabolicSolution b σ c g f ε T v)
    (hc_cont : Continuous c) (hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g)
    (hv_bdd : ∃ C_v : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      ∀ y : EuclideanSpace ℝ n, |v s y| ≤ C_v)
    {x : EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      (revDrift b t) (revDiffusion σ t) ε (fun _ ↦ x) X) :
    v (t : ℝ) x = ∫ ω, feynmanKacFunctional c g f t X ω ∂P := by
  classical
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hX0 := hX.zero_ae_eq hW_cont
  rw [isLocalPerturbedSDESolution_iff] at hX
  obtain ⟨_, hX_pred, hX_cont, hb_int, hσ_loc, hX_eq⟩ := hX
  -- Step 1: Upgrade coordinate SDE identities to simultaneous a.s. identities on `[0, t]`.
  have hX_sim (i : n) : ∀ᵐ ω ∂P, ∀ s ≤ t, (X s ω).ofLp i = (X 0 ω).ofLp i +
      multiLocalItoIntegral hW (fun k r ω' ↦ ε * (revDiffusion σ t k r (X r ω')).ofLp i) s ω +
      ∫ r in Set.Iic s, (revDrift b t r (X r ω)).ofLp i ∂nnvolume := by
    have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ,
        (X (q : ℝ).toNNReal ω).ofLp i =
          (X 0 ω).ofLp i +
          multiLocalItoIntegral hW
            (fun k r ω' ↦ ε * (revDiffusion σ t k r (X r ω')).ofLp i) (q : ℝ).toNNReal ω +
          ∫ r in Set.Iic (q : ℝ).toNNReal, (revDrift b t r (X r ω)).ofLp i ∂nnvolume := by
      filter_upwards [hX0, ae_all_iff.mpr fun q : ℚ ↦ hX_eq i (q : ℝ).toNNReal] with ω h0 hq q
      have h1 := hq q
      rw [h0, integral_Iic_eq_Ioc, multiLocalItoIntegral_apply]
      linarith
    have hM_cont := hW.ae_continuous_multiLocalItoIntegral hW_cont fun k ↦ hσ_loc k i
    filter_upwards [hX_cont, hb_int i, hM_cont, hrat] with ω hcX hbω hMω hq s _
    have hLHS_cont : Continuous (fun r : ℝ≥0 ↦ (X r ω).ofLp i) :=
      (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i).comp hcX
    have hRHS_cont : Continuous (fun r : ℝ≥0 ↦ (X 0 ω).ofLp i +
        multiLocalItoIntegral hW (fun k u ω' ↦ ε * (revDiffusion σ t k u (X u ω')).ofLp i) r ω +
        ∫ u in Set.Iic r, (revDrift b t u (X u ω)).ofLp i ∂nnvolume) := by
      have hint_cont : Continuous (fun r : ℝ≥0 ↦
          ∫ u in Set.Iic r, (revDrift b t u (X u ω)).ofLp i ∂nnvolume) := by
        simpa only [integral_Iic_eq_Ioc] using continuous_integral_Ioc_of_forall_integrable hbω
      exact (continuous_const.add hMω).add hint_cont
    exact congrFun (denseRange_rat_toNNReal.equalizer hLHS_cont hRHS_cont (funext hq)) s
  -- Step 2: Space-time lifting `Z s ω = (t - s, X s ω)` into `EuclideanSpace ℝ (Option n)`.
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Option n) :=
    fun s ω ↦ ((t : ℝ) - (s : ℝ)) • eTime n + liftSpace n (X s ω)
  let bZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Option n) :=
    fun s ω ↦ (-1 : ℝ) • eTime n + liftSpace n (revDrift b t s (X s ω))
  let σZ : ι → ℝ≥0 → Ω → EuclideanSpace ℝ (Option n) :=
    fun k s ω ↦ liftSpace n (ε • revDiffusion σ t k s (X s ω))
  let F : EuclideanSpace ℝ (Option n) → ℝ :=
    fun z ↦ Function.uncurry v (projTime n z, projSpace n z)
  have hF : ContDiff ℝ 2 F := hv.1.comp ((projTime n).contDiff.prodMk (projSpace n).contDiff)
  have hZ_pred : IsStronglyPredictable ℱ Z := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have htc : Continuous (fun s : ℝ≥0 ↦ ((t : ℝ) - (s : ℝ)) • eTime n) :=
      (continuous_const.sub NNReal.continuous_coe).smul continuous_const
    have ht_sm : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ ((t : ℝ) - (p.1 : ℝ)) • eTime n) :=
      htc.stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable
    exact ht_sm.add ((liftSpace n).continuous.comp_stronglyMeasurable hX_pred)
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω) :=
    hX_cont.mono fun ω hcX ↦
      ((continuous_const.sub NNReal.continuous_coe).smul continuous_const).add
        ((liftSpace n).continuous.comp hcX)
  have hσZ_loc (k : ι) (j : Option n) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σZ k s ω).ofLp j) := by
    cases j with
    | none =>
      have h0 : (fun s ω ↦ (σZ k s ω).ofLp none) = fun _ _ ↦ (0 : ℝ) := by
        ext s ω; simp [σZ, liftSpace]
      rw [h0]
      exact locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
    | some i =>
      have heq : (fun s ω ↦ (σZ k s ω).ofLp (some i)) =
          fun s ω ↦ ε * (revDiffusion σ t k s (X s ω)).ofLp i := by
        ext s ω; simp [σZ, liftSpace]
      rw [heq]; exact hσ_loc k i
  have hbZ_int (j : Option n) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (bZ s ω).ofLp j) (Set.Iic t) nnvolume := by
    cases j with
    | none =>
      refine .of_forall fun ω ↦ ?_
      have heq : (fun s ↦ (bZ s ω).ofLp none) = fun _ ↦ (-1 : ℝ) := by
        ext s; simp [bZ, eTime, liftSpace]
      rw [heq, integrableOn_Iic_iff_Ioc, IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact integrable_const _
    | some i =>
      filter_upwards [hb_int i] with ω hω
      have heq : (fun s ↦ (bZ s ω).ofLp (some i)) =
          fun s ↦ (revDrift b t s (X s ω)).ofLp i := by
        ext s; simp [bZ, eTime, liftSpace]
      rw [heq, integrableOn_Iic_iff_Ioc]
      exact hω t
  have hZ_eq (j : Option n) : ∀ᵐ ω ∂P, ∀ s ≤ t, (Z s ω).ofLp j = (Z 0 ω).ofLp j +
      multiLocalItoIntegral hW (fun k r ω' ↦ (σZ k r ω').ofLp j) s ω +
      ∫ r in Set.Iic s, (bZ r ω).ofLp j ∂nnvolume := by
    cases j with
    | none =>
      filter_upwards [ae_all_iff.mpr fun k : ι ↦
        (hW.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hW_cont k)]
        with ω h0 s _
      have hM0 : multiLocalItoIntegral hW (fun k r ω' ↦ (σZ k r ω').ofLp none) s ω = 0 := by
        rw [multiLocalItoIntegral_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hfn : (fun r ω' ↦ (σZ k r ω').ofLp none) = (0 : ℝ≥0 → Ω → ℝ) := by
          ext r ω'; simp [σZ, liftSpace]
        rw [hfn]; exact h0 k s
      have hint : ∫ r in Set.Iic s, (bZ r ω).ofLp none ∂nnvolume = -(s : ℝ) := by
        have hfn : (fun r ↦ (bZ r ω).ofLp none) = fun _ ↦ (-1 : ℝ) := by
          ext r; simp [bZ, eTime, liftSpace]
        rw [hfn, integral_Iic_eq_Ioc, setIntegral_const, smul_eq_mul, Measure.real,
          nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
        ring
      rw [hM0, hint]
      have hZ_none (r : ℝ≥0) : (Z r ω).ofLp none = (t : ℝ) - (r : ℝ) := by
        simp [Z, eTime, liftSpace]
      rw [hZ_none s, hZ_none 0]
      simp only [NNReal.coe_zero, sub_zero, add_zero]
      ring
    | some i =>
      filter_upwards [hX_sim i] with ω hω s hs
      have hZ_eval (r : ℝ≥0) : (Z r ω).ofLp (some i) = (X r ω).ofLp i := by
        simp [Z, eTime, liftSpace]
      have hσ_eval : (fun k r ω' ↦ (σZ k r ω').ofLp (some i)) =
          fun k r ω' ↦ ε * (revDiffusion σ t k r (X r ω')).ofLp i := by
        ext k r ω'; simp [σZ, liftSpace]
      have hb_eval : (fun r ↦ (bZ r ω).ofLp (some i)) =
          fun r ↦ (revDrift b t r (X r ω)).ofLp i := by
        ext r; simp [bZ, eTime, liftSpace]
      rw [hZ_eval s, hZ_eval 0, hσ_eval, hb_eval]
      exact hω s hs
  -- Step 3: Apply vector Itô formula to `U s ω = F (Z s ω) = v (t - s, X s ω)`.
  let U : ℝ≥0 → Ω → ℝ := fun s ω ↦ F (Z s ω)
  let η : ι → ℝ≥0 → Ω → ℝ := fun k s ω ↦ fderiv ℝ F (Z s ω) (σZ k s ω)
  let dU : ℝ≥0 → Ω → ℝ := fun s ω ↦
    fderiv ℝ F (Z s ω) (bZ s ω) +
      (1 / 2) * ∑ k : ι, fderiv ℝ (fderiv ℝ F) (Z s ω) (σZ k s ω) (σZ k s ω)
  have hU_ito := hW.ito_formula_contDiff_vector_predictable hW_cont hF hZ_pred hZ_cont
    hσZ_loc hbZ_int hZ_eq
  -- Step 4: Apply exponential-drift multiplier rule with `A s ω = ∫_0^s c (X r ω) dr`.
  let A : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ r in Set.Ioc 0 s, c (X r ω) ∂nnvolume
  have hA_pred : IsStronglyPredictable ℱ A :=
    isStronglyPredictable_integral_Ioc (hc_cont.comp_stronglyMeasurable hX_pred)
  have hA_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ A s ω) :=
    hX_cont.mono fun ω hcX ↦ continuous_integral_Ioc_of_forall_integrable fun S ↦
      ((hc_cont.comp hcX).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
  have hU_pred : IsStronglyPredictable ℱ U := hF.continuous.comp_stronglyMeasurable hZ_pred
  have hU_ad : Adapted ℱ U := fun s ↦ (hU_pred.stronglyAdapted s).measurable
  have hU_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ U s ω) :=
    hZ_cont.mono fun _ hcZ ↦ hF.continuous.comp hcZ
  have hη_loc (k : ι) : LocallyBrownianIntegrable ℱ P (η k) := by
    have hZ_ad : Adapted ℱ Z := fun s ↦ (hZ_pred.stronglyAdapted s).measurable
    have hloc := locallyBrownianIntegrable_fderiv_comp hF hZ_ad hZ_cont (hσZ_loc k)
    have hη_pred : IsStronglyPredictable ℱ (η k) := by
      have heq : η k = fun s ω ↦ ∑ j : Option n,
          fderiv ℝ F (Z s ω) (EuclideanSpace.single j (1 : ℝ)) * (σZ k s ω).ofLp j := by
        ext s ω
        have hexp : σZ k s ω = ∑ j : Option n,
            ((σZ k s ω).ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
          ext j
          cases j <;> simp [EuclideanSpace.single, Pi.single_apply]
        dsimp only [η]
        conv_lhs => rw [hexp]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      rw [heq]
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hc : Continuous (fun z : EuclideanSpace ℝ (Option n) ↦
          fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (hF.fderiv_right (m := 1) (by norm_num)).continuous
      exact (hc.comp_stronglyMeasurable hZ_pred).mul (hσZ_loc k j).isStronglyPredictable
    refine ⟨hη_pred, ?_⟩
    filter_upwards [hZ_cont, hloc.ae_memLp] with ω hcZ hlp S
    refine (hlp S).ae_eq ?_
    exact .of_forall fun s ↦ by
      dsimp only [η]; rw [predictableLeftSample_eq_of_continuous hcZ s]
  have ha_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ c (X s ω)) (Set.Iic t) nnvolume :=
    hX_cont.mono fun ω hcX ↦ by
      rw [integrableOn_Iic_iff_Ioc]
      exact ((hc_cont.comp hcX).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
  have hdU_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ dU s ω) (Set.Iic t) nnvolume := by
    filter_upwards [hZ_cont, ae_all_iff.mpr hbZ_int,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ (hσZ_loc k j).ae_memLp]
      with ω hcZ hbω hσlp
    exact integrableOn_vector_ito_drift hF hcZ hbω fun k j ↦ by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσlp k j t
  have hA_eq : ∀ᵐ ω ∂P, ∀ s ≤ t, A s ω = A 0 ω + ∫ r in Set.Iic s, c (X r ω) ∂nnvolume :=
    .of_forall fun ω s _ ↦ by
      simp only [A, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, zero_add,
        integral_Iic_eq_Ioc]
  have hU_eq : ∀ᵐ ω ∂P, ∀ s ≤ t,
      U s ω = U 0 ω + multiLocalItoIntegral hW η s ω + ∫ r in Set.Iic s, dU r ω ∂nnvolume := by
    filter_upwards [hU_ito] with ω hω s hs
    have h1 := hω s hs
    dsimp only [U, η, dU]
    linarith
  have hExp_ito := hW.ito_formula_exp_drift_mul_multiSemimartingale_predictable hW_cont
    hA_pred hA_cont hU_ad hU_cont hη_loc ha_int hdU_int hA_eq hU_eq
  -- Step 5: Compute drift cancellation via the parabolic PDE for `s ≤ t`.
  have hdU_pde (ω : Ω) {s : ℝ≥0} (hs : s ≤ t) :
      dU s ω = -c (X s ω) * U s ω - g (X s ω) := by
    have hp1 : projTime n (Z s ω) = ((t - s : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub hs]; simp [Z, projTime, eTime, liftSpace]
    have hp2 : projSpace n (Z s ω) = X s ω := by
      ext i; simp [Z, projSpace, eTime, liftSpace]
    have hfirst : fderiv ℝ F (Z s ω) (bZ s ω) =
        -deriv (fun r ↦ v r (X s ω)) ((t - s : ℝ≥0) : ℝ) +
          fderiv ℝ (v ((t - s : ℝ≥0) : ℝ)) (X s ω) (b (t - s) (X s ω)) := by
      dsimp only [bZ]
      rw [map_add, map_smul, smul_eq_mul, fderiv_spaceTime_time hv.1,
        fderiv_spaceTime_lift hv.1, hp1, hp2, revDrift_apply]
      ring
    have hsecond (k : ι) :
        fderiv ℝ (fderiv ℝ F) (Z s ω) (σZ k s ω) (σZ k s ω) =
          ε ^ 2 * fderiv ℝ (fderiv ℝ (v ((t - s : ℝ≥0) : ℝ))) (X s ω)
            (σ k (t - s) (X s ω)) (σ k (t - s) (X s ω)) := by
      dsimp only [σZ]
      rw [fderiv2_spaceTime_lift hv.1, hp1, hp2, revDiffusion_apply]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hpde := hv.2.2 (t - s) (tsub_le_self.trans ht) (X s ω)
    rw [parabolicOp_apply] at hpde
    have hU_val : U s ω = v ((t - s : ℝ≥0) : ℝ) (X s ω) := by
      simp [U, F, hp1, hp2]
    dsimp only [dU]
    rw [hfirst, hU_val]
    simp_rw [hsecond, ← Finset.mul_sum]
    linarith
  -- Step 6: Localize the martingale term via a localizing sequence and pass to the limit.
  obtain ⟨C_c, hC_c⟩ := hc_bdd
  obtain ⟨C_g, hC_g⟩ := hg_bdd
  obtain ⟨C_v, hC_v⟩ := hv_bdd
  let H : ι → ℝ≥0 → Ω → ℝ := fun k s ω ↦ Real.exp (A s ω) * η k s ω
  have hH_loc (k : ι) : LocallyBrownianIntegrable ℱ P (H k) :=
    (hη_loc k).mul_continuous_predictable
      (Real.continuous_exp.comp_stronglyMeasurable hA_pred)
      (hA_cont.mono fun _ hcA ↦ Real.continuous_exp.comp hcA)
  choose τk hτk_loc _ _ hτk_bi using fun k : ι ↦
    (hH_loc k).exists_isLocalizingSequence_brownianIntegrable
  have hτ₀ : IsLocalizingSequence ℱ (fun (_ : ℕ) (_ : Ω) ↦ (⊤ : WithTop ℝ≥0)) P :=
    isLocalizingSequence_const_top ℱ P
  obtain ⟨τ, hτ_loc, -, hτ_le⟩ :=
    exists_common_localizingSequence hτ₀ Finset.univ fun k _ ↦ hτk_loc k
  let u_m (m : ℕ) (ω : Ω) : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ m ω)).untopA
  let Y_m (m : ℕ) (ω : Ω) : ℝ :=
    Real.exp (A (u_m m ω) ω) * U (u_m m ω) ω +
      ∫ s in Set.Ioc 0 (u_m m ω), g (X s ω) * Real.exp (A s ω) ∂nnvolume
  have hu_le (m : ℕ) (ω : Ω) : u_m m ω ≤ t := untopA_min_le_left t (τ m ω)
  have hY_int_eq (m : ℕ) : Integrable (Y_m m) P ∧ ∫ ω, Y_m m ω ∂P = v (t : ℝ) x := by
    have hτm : IsStoppingTime ℱ (τ m) := hτ_loc.isStoppingTime m
    have hH_cut (k : ι) : BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ m ω then H k s ω else 0) :=
      brownianIntegrable_ite_le_of_le (hH_loc k) hτm
        (hτ_le k (Finset.mem_univ k) m) (hτk_bi k m)
    let M_m (ω : Ω) : ℝ := ∑ k : ι, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
      (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ τ m ω' then H k r ω' else 0) t ω
    have hM_int_k (k : ι) : Integrable (fun ω ↦ (hW.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ τ m ω' then H k r ω' else 0) t ω) P :=
      ((hW.coord_isFilteredPreBrownianReal k).memLp_itoIntegral
        (hW_cont k) (hH_cut k) t).integrable one_le_two
    have hM_int : Integrable M_m P := integrable_finsetSum Finset.univ fun k _ ↦ hM_int_k k
    have hM_exp : ∫ ω, M_m ω ∂P = 0 := by
      dsimp only [M_m]
      rw [integral_finsetSum Finset.univ fun k _ ↦ hM_int_k k]
      exact Finset.sum_eq_zero fun k _ ↦
        (hW.coord_isFilteredPreBrownianReal k).integral_itoIntegral_eq_zero
          (hW_cont k) (hH_cut k) t
    have hk_stop (k : ι) :=
      (hW.coord_isFilteredPreBrownianReal k).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (hW_cont k) (hH_loc k) hτm (hH_cut k)
    have hY_ae : Y_m m =ᵐ[P] fun ω ↦ v (t : ℝ) x + M_m ω := by
      filter_upwards [hExp_ito, hX0, ae_all_iff.mpr fun k ↦ (hk_stop k).ae_eq_eval t] with
        ω hito h0 hstop
      have h_eq := hito (u_m m ω) (hu_le m ω)
      have hU0 : U 0 ω = v (t : ℝ) x := by
        have hp1 : projTime n (Z 0 ω) = (t : ℝ) := by simp [Z, projTime, eTime, liftSpace]
        have hp2 : projSpace n (Z 0 ω) = x := by
          rw [← h0]; ext i; simp [Z, projSpace, eTime, liftSpace]
        simp [U, F, hp1, hp2]
      have hdrift :
          ∫ s in Set.Iic (u_m m ω), Real.exp (A s ω) * (c (X s ω) * U s ω + dU s ω) ∂nnvolume =
            -∫ s in Set.Ioc 0 (u_m m ω), g (X s ω) * Real.exp (A s ω) ∂nnvolume := by
        rw [integral_Iic_eq_Ioc, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [hdU_pde ω (hs.2.trans (hu_le m ω))]; ring
      have hIto : multiLocalItoIntegral hW H (u_m m ω) ω = M_m ω := by
        rw [multiLocalItoIntegral_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by simpa only [stoppedProcess, u_m] using hstop k
      rw [hU0, show A 0 ω = 0 by simp [A], Real.exp_zero, one_mul, hdrift, hIto] at h_eq
      dsimp only [Y_m]; linarith
    refine ⟨((integrable_const _).add hM_int).congr hY_ae.symm, ?_⟩
    rw [integral_congr_ae hY_ae, integral_add (integrable_const _) hM_int, integral_const,
      smul_eq_mul, probReal_univ, one_mul, hM_exp, add_zero]
  let C_c' : ℝ := max C_c 0
  let C_g' : ℝ := max C_g 0
  let C_v' : ℝ := max C_v 0
  let B : ℝ := C_v' * Real.exp ((t : ℝ) * C_c') + (t : ℝ) * C_g' * Real.exp ((t : ℝ) * C_c')
  have hY_bound (m : ℕ) : ∀ᵐ ω ∂P, ‖Y_m m ω‖ ≤ B := by
    filter_upwards [hX_cont] with ω hcX
    have hu := hu_le m ω
    have hA_le : ∀ s ≤ t, A s ω ≤ (t : ℝ) * C_c' := fun s hs ↦ by
      have hconst_int : IntegrableOn (fun _r : ℝ≥0 ↦ C_c') (Set.Ioc 0 s) nnvolume := by
        rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]; exact integrable_const _
      calc A s ω ≤ ∫ _r in Set.Ioc 0 s, C_c' ∂nnvolume := by
            refine setIntegral_mono_on
              (((hc_cont.comp hcX).continuousOn.integrableOn_compact isCompact_Icc).mono_set
                Set.Ioc_subset_Icc_self) hconst_int measurableSet_Ioc fun r _ ↦
                (le_abs_self _).trans ((hC_c (X r ω)).trans (le_max_left C_c 0))
        _ = (s : ℝ) * C_c' := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal]
        _ ≤ (t : ℝ) * C_c' :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hs) (le_max_right C_c 0)
    have hU_le : |U (u_m m ω) ω| ≤ C_v' := by
      have hp1 : projTime n (Z (u_m m ω) ω) = ((t - u_m m ω : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hu]; simp [Z, projTime, eTime, liftSpace]
      have hp2 : projSpace n (Z (u_m m ω) ω) = X (u_m m ω) ω := by
        ext i; simp [Z, projSpace, eTime, liftSpace]
      rw [show U (u_m m ω) ω = v ((t - u_m m ω : ℝ≥0) : ℝ) (X (u_m m ω) ω) by
        simp [U, F, hp1, hp2]]
      exact (hC_v _ ⟨(t - u_m m ω).coe_nonneg, NNReal.coe_le_coe.mpr tsub_le_self⟩ _).trans
        (le_max_left C_v 0)
    have hint_le : |∫ s in Set.Ioc 0 (u_m m ω), g (X s ω) * Real.exp (A s ω) ∂nnvolume| ≤
        (t : ℝ) * C_g' * Real.exp ((t : ℝ) * C_c') := by
      let M_g : ℝ := C_g' * Real.exp ((t : ℝ) * C_c')
      have hconst_int : IntegrableOn (fun _s : ℝ≥0 ↦ M_g) (Set.Ioc 0 (u_m m ω)) nnvolume := by
        rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]; exact integrable_const _
      have h_ig : IntegrableOn (fun s ↦ g (X s ω) * Real.exp (A s ω)) (Set.Ioc 0 (u_m m ω))
          nnvolume := by
        have hA_c : Continuous (fun s ↦ A s ω) := continuous_integral_Ioc_of_forall_integrable
          fun S ↦ ((hc_cont.comp hcX).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self
        exact (((hg_cont.comp hcX).mul
          (Real.continuous_exp.comp hA_c)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      calc |∫ s in Set.Ioc 0 (u_m m ω), g (X s ω) * Real.exp (A s ω) ∂nnvolume|
          = ‖∫ s in Set.Ioc 0 (u_m m ω), g (X s ω) * Real.exp (A s ω) ∂nnvolume‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in Set.Ioc 0 (u_m m ω), ‖g (X s ω) * Real.exp (A s ω)‖ ∂nnvolume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _s in Set.Ioc 0 (u_m m ω), M_g ∂nnvolume := by
            refine setIntegral_mono_on h_ig.norm hconst_int measurableSet_Ioc fun s hs ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul ((hC_g (X s ω)).trans (le_max_left C_g 0))
              (Real.exp_le_exp.mpr (hA_le s (hs.2.trans hu)))
              (Real.exp_pos _).le (le_max_right C_g 0)
        _ = (u_m m ω : ℝ) * M_g := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal]
        _ ≤ (t : ℝ) * C_g' * Real.exp ((t : ℝ) * C_c') := by
            simpa only [M_g, mul_assoc] using mul_le_mul_of_nonneg_right
              (NNReal.coe_le_coe.mpr hu) (mul_nonneg (le_max_right C_g 0) (Real.exp_pos _).le)
    have hterm1 : |Real.exp (A (u_m m ω) ω) * U (u_m m ω) ω| ≤
        C_v' * Real.exp ((t : ℝ) * C_c') := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul hU_le (Real.exp_le_exp.mpr (hA_le (u_m m ω) hu))
        (Real.exp_pos _).le (le_max_right C_v 0)
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add hterm1 hint_le)
  have hY_lim : ∀ᵐ ω ∂P,
      Tendsto (fun m ↦ Y_m m ω) atTop (𝓝 (feynmanKacFunctional c g f t X ω)) := by
    filter_upwards [hτ_loc.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually_const_le (WithTop.coe_lt_top t)] with m hm
    have hUt : U t ω = f (X t ω) := by
      have hp1 : projTime n (Z t ω) = 0 := by simp [Z, projTime, eTime, liftSpace]
      have hp2 : projSpace n (Z t ω) = X t ω := by ext i; simp [Z, projSpace, eTime, liftSpace]
      simp [U, F, hp1, hp2, hv.2.1]
    dsimp only [Y_m, u_m]
    rw [untopA_min_eq_left_of_le hm, hUt, feynmanKacFunctional_apply]; ring
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr fun m ↦ (hY_int_eq m).2.symm)
    (tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun m ↦ (hY_int_eq m).1.aestronglyMeasurable) (integrable_const B) hY_bound hY_lim)

/-- **Uniqueness of bounded classical parabolic solutions** via the time-reversed Feynman–Kac
representation along any local strong solution of the time-reversed perturbed SDE. -/
theorem IsClassicalParabolicSolution.eq_of_bounded
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {c g f : EuclideanSpace ℝ n → ℝ} {ε : ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    {v₁ v₂ : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv₁ : IsClassicalParabolicSolution b σ c g f ε T v₁)
    (hv₂ : IsClassicalParabolicSolution b σ c g f ε T v₂)
    (hc_cont : Continuous c) (hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g)
    (hv₁_bdd : ∃ C₁ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      ∀ y : EuclideanSpace ℝ n, |v₁ s y| ≤ C₁)
    (hv₂_bdd : ∃ C₂ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      ∀ y : EuclideanSpace ℝ n, |v₂ s y| ≤ C₂)
    {x : EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      (revDrift b t) (revDiffusion σ t) ε (fun _ ↦ x) X) :
    v₁ (t : ℝ) x = v₂ (t : ℝ) x :=
  (feynman_kac_timeReversed hW hW_cont ht hv₁ hc_cont hc_bdd hg_cont hg_bdd hv₁_bdd hX).trans
    (feynman_kac_timeReversed hW hW_cont ht hv₂ hc_cont hc_bdd hg_cont hg_bdd hv₂_bdd hX).symm

/-- **Autonomous Feynman–Kac representation**: when $b$ and $\sigma$ do not depend on time, the
time-reversed SDE coincides with the forward SDE, recovering the classical Feynman–Kac formula. -/
theorem feynman_kac_autonomous
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {b₀ : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ₀ : ι → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_auto : ∀ s y, b s y = b₀ y) (hσ_auto : ∀ k s y, σ k s y = σ₀ k y)
    {c g f : EuclideanSpace ℝ n → ℝ} {ε : ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    {v : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : IsClassicalParabolicSolution b σ c g f ε T v)
    (hc_cont : Continuous c) (hc_bdd : ∃ C_c : ℝ, ∀ y, |c y| ≤ C_c)
    (hg_cont : Continuous g) (hg_bdd : ∃ C_g : ℝ, ∀ y, |g y| ≤ C_g)
    (hv_bdd : ∃ C_v : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      ∀ y : EuclideanSpace ℝ n, |v s y| ≤ C_v)
    {x : EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      b σ ε (fun _ ↦ x) X) :
    v (t : ℝ) x = ∫ ω, feynmanKacFunctional c g f t X ω ∂P := by
  have hX' : IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      (revDrift b t) (revDiffusion σ t) ε (fun _ ↦ x) X := by
    rwa [revDrift_autonomous hb_auto t, revDiffusion_autonomous hσ_auto t]
  exact feynman_kac_timeReversed hW hW_cont ht hv hc_cont hc_bdd hg_cont hg_bdd hv_bdd hX'

private lemma nnvolume_integral_eq_intervalIntegral_vec {F : ℝ≥0 → EuclideanSpace ℝ n} {t : ℝ≥0}
    (hF_cont : ContinuousOn F (Set.Icc 0 t)) :
    ∫ s in Set.Ioc 0 t, F s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), F r.toNNReal := by
  have hF : IntegrableOn F (Set.Ioc 0 t) nnvolume :=
    (hF_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_real : IntervalIntegrable (fun r : ℝ ↦ F r.toNNReal) volume 0 (t : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc t.coe_nonneg ?_
    exact hF_cont.comp continuous_real_toNNReal.continuousOn fun r hr ↦
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  ext i
  have h1 := (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).integral_comp_comm hF
  have h2 :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).intervalIntegral_comp_comm hF_real
  change (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ)
      (∫ s in Set.Ioc 0 t, F s ∂nnvolume) =
    (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ)
      (∫ r in (0 : ℝ)..(t : ℝ), F r.toNNReal)
  rw [← h1, ← h2]
  change ∫ s in Set.Ioc 0 t, (F s).ofLp i ∂nnvolume =
    ∫ r in (0 : ℝ)..(t : ℝ), (F r.toNNReal).ofLp i
  rw [← timeMeasure_eq_nnvolume_restrict, TauCeti.Probability.integral_timeMeasure_eq_setIntegral,
    intervalIntegral.integral_of_le t.coe_nonneg]

/-- **Deterministic Feynman–Kac / method-of-characteristics representation** for classical $C^1$
solutions of the first-order transport equation $\partial_t v = L^0 v + c v + g$ with initial data
$v(0, x) = f(x)$, proved via the one-dimensional Fundamental Theorem of Calculus along the
time-reversed characteristic curve. -/
theorem feynman_kac_transport
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {c g f : EuclideanSpace ℝ n → ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    {v : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : IsClassicalTransportSolution b c g f T v)
    (hc_cont : Continuous c) (hg_cont : Continuous g)
    {x : EuclideanSpace ℝ n} {x_t : ℝ≥0 → EuclideanSpace ℝ n}
    (hb_cont : ContinuousOn (fun s : ℝ≥0 ↦ b (t - s) (x_t s)) (Set.Icc 0 t))
    (hx_sol : ∀ s ≤ t, x_t s = x + ∫ r in Set.Ioc 0 s, b (t - r) (x_t r) ∂nnvolume) :
    v (t : ℝ) x =
      f (x_t t) * Real.exp (∫ s in Set.Ioc 0 t, c (x_t s) ∂nnvolume) +
        ∫ s in Set.Ioc 0 t,
          g (x_t s) * Real.exp (∫ r in Set.Ioc 0 s, c (x_t r) ∂nnvolume) ∂nnvolume := by
  let clamp : ℝ → ℝ≥0 := fun r ↦ (min r (t : ℝ)).toNNReal
  have hclamp_cont : Continuous clamp :=
    continuous_real_toNNReal.comp (continuous_id.min continuous_const)
  have hclamp_mem (r : ℝ) : clamp r ∈ Set.Icc (0 : ℝ≥0) t :=
    ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (min_le_right r (t : ℝ))⟩
  have hclamp_eq {r : ℝ} (hr : r ≤ (t : ℝ)) : clamp r = r.toNNReal := by
    simp [clamp, min_eq_left hr]
  let β : ℝ → EuclideanSpace ℝ n := fun r ↦ b (t - clamp r) (x_t (clamp r))
  have hβ_cont : Continuous β := hb_cont.comp_continuous hclamp_cont hclamp_mem
  let φ : ℝ → EuclideanSpace ℝ n := fun u ↦ x + ∫ r in (0 : ℝ)..u, β r
  have hφ_deriv (u : ℝ) : HasDerivAt φ (β u) u := by
    simpa only [φ] using (intervalIntegral.integral_hasDerivAt_right
      (hβ_cont.intervalIntegrable 0 u) hβ_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hβ_cont.continuousAt).const_add x
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun u ↦ (hφ_deriv u).continuousAt
  have hφ_eq {s : ℝ≥0} (hs : s ≤ t) : φ (s : ℝ) = x_t s := by
    rw [hx_sol s hs]
    dsimp only [φ]
    congr 1
    have hb_s : ContinuousOn (fun r : ℝ≥0 ↦ b (t - r) (x_t r)) (Set.Icc 0 s) :=
      hb_cont.mono (Set.Icc_subset_Icc_right hs)
    rw [nnvolume_integral_eq_intervalIntegral_vec hb_s]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le s.coe_nonneg] at hr
    dsimp only [β]
    rw [hclamp_eq (hr.2.trans (NNReal.coe_le_coe.mpr hs))]
  let A : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, c (φ r)
  have hcφ_cont : Continuous (fun r ↦ c (φ r)) := hc_cont.comp hφ_cont
  have hA_deriv (u : ℝ) : HasDerivAt A (c (φ u)) u :=
    intervalIntegral.integral_hasDerivAt_right (hcφ_cont.intervalIntegrable 0 u)
      hcφ_cont.stronglyMeasurable.stronglyMeasurableAtFilter hcφ_cont.continuousAt
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun u ↦ (hA_deriv u).continuousAt
  let G : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, g (φ r) * Real.exp (A r)
  have hG_integrand_cont : Continuous (fun r ↦ g (φ r) * Real.exp (A r)) :=
    (hg_cont.comp hφ_cont).mul (Real.continuous_exp.comp hA_cont)
  have hG_deriv (u : ℝ) : HasDerivAt G (g (φ u) * Real.exp (A u)) u :=
    intervalIntegral.integral_hasDerivAt_right (hG_integrand_cont.intervalIntegrable 0 u)
      hG_integrand_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hG_integrand_cont.continuousAt
  let U : ℝ → ℝ := fun u ↦ Function.uncurry v ((t : ℝ) - u, φ u)
  let Y : ℝ → ℝ := fun u ↦ Real.exp (A u) * U u + G u
  have hY_deriv (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) (t : ℝ)) : HasDerivAt Y 0 u := by
    rw [Set.uIcc_of_le t.coe_nonneg] at hu
    let s : ℝ≥0 := u.toNNReal
    have hs_coe : (s : ℝ) = u := Real.coe_toNNReal u hu.1
    have hs_le : s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
    have hts_coe : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - u := by
      rw [NNReal.coe_sub hs_le, hs_coe]
    have hφu : φ u = x_t s := by rw [← hs_coe]; exact hφ_eq hs_le
    have hβu : β u = b (t - s) (x_t s) := by
      dsimp only [β]; rw [hclamp_eq hu.2]
    have hcurve : HasDerivAt (fun r : ℝ ↦ ((t : ℝ) - r, φ r)) (-1, β u) u :=
      ((hasDerivAt_id u).const_sub (t : ℝ)).prodMk (hφ_deriv u)
    have hv_diff : HasFDerivAt (Function.uncurry v)
        (fderiv ℝ (Function.uncurry v) ((t : ℝ) - u, φ u)) ((t : ℝ) - u, φ u) :=
      (hv.1.differentiable one_ne_zero ((t : ℝ) - u, φ u)).hasFDerivAt
    have hU_deriv_raw :
        HasDerivAt U (fderiv ℝ (Function.uncurry v) ((t : ℝ) - u, φ u) (-1, β u)) u := by
      simpa only [U, Function.comp_def] using hv_diff.comp_hasDerivAt u hcurve
    have hsplit : (-1, β u) = ((-1 : ℝ) • ((1 : ℝ), (0 : EuclideanSpace ℝ n))) + (0, β u) := by
      ext <;> simp
    have hfd_time : fderiv ℝ (Function.uncurry v) ((t : ℝ) - u, φ u) (1, 0) =
        deriv (fun r ↦ v r (φ u)) ((t : ℝ) - u) := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (r, φ u)) (1, 0) ((t : ℝ) - u) :=
        (hasDerivAt_id ((t : ℝ) - u)).prodMk (hasDerivAt_const _ _)
      exact (hv_diff.comp_hasDerivAt ((t : ℝ) - u) h1).deriv.symm
    have hfd_space : fderiv ℝ (Function.uncurry v) ((t : ℝ) - u, φ u) (0, β u) =
        fderiv ℝ (v ((t : ℝ) - u)) (φ u) (β u) := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ ((t : ℝ) - u, y))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ n)) (φ u) :=
        (hasFDerivAt_const ((t : ℝ) - u) (φ u)).prodMk (hasFDerivAt_id (φ u))
      have h2 : HasFDerivAt (v ((t : ℝ) - u))
          ((fderiv ℝ (Function.uncurry v) ((t : ℝ) - u, φ u)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ n))) (φ u) :=
        hv_diff.comp (φ u) h1
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
        congrArg (fun L : EuclideanSpace ℝ n →L[ℝ] ℝ ↦ L (β u)) h2.fderiv.symm
    have hU_val :
        fderiv ℝ (Function.uncurry v) ((t : ℝ) - u, φ u) (-1, β u) =
          -c (φ u) * U u - g (φ u) := by
      rw [hsplit, map_add, map_smul, smul_eq_mul, hfd_time, hfd_space, ← hts_coe, hφu, hβu]
      have hpde := hv.2.2 (t - s) (tsub_le_self.trans ht) (x_t s)
      rw [transportOp_apply] at hpde
      dsimp only [U, Function.uncurry]
      rw [hφu, ← hts_coe]
      linarith
    rw [hU_val] at hU_deriv_raw
    have hY_d := (((hA_deriv u).exp.mul hU_deriv_raw).add (hG_deriv u))
    convert hY_d using 1
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hY_deriv
    (intervalIntegrable_const (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at hFTC
  have hY0 : Y 0 = v (t : ℝ) x := by
    have hφ0 : φ 0 = x := by simp [φ]
    simp [Y, A, G, U, hφ0]
  have hA_eq (s : ℝ≥0) (hs : s ≤ t) :
      A (s : ℝ) = ∫ r in Set.Ioc 0 s, c (x_t r) ∂nnvolume := by
    dsimp only [A]
    rw [← timeMeasure_eq_nnvolume_restrict,
      TauCeti.Probability.integral_timeMeasure_eq_setIntegral,
      intervalIntegral.integral_of_le s.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr_le : r.toNNReal ≤ t :=
      Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans (NNReal.coe_le_coe.mpr hs))
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1.le
    rw [← hcoe, hφ_eq hr_le, Real.toNNReal_coe]
  have hG_eq :
      G (t : ℝ) = ∫ s in Set.Ioc 0 t,
        g (x_t s) * Real.exp (∫ r in Set.Ioc 0 s, c (x_t r) ∂nnvolume) ∂nnvolume := by
    dsimp only [G]
    rw [← timeMeasure_eq_nnvolume_restrict,
      TauCeti.Probability.integral_timeMeasure_eq_setIntegral,
      intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1.le
    rw [← hcoe, hφ_eq hr_le, hA_eq r.toNNReal hr_le, Real.toNNReal_coe]
  have hYt : Y (t : ℝ) =
      f (x_t t) * Real.exp (∫ s in Set.Ioc 0 t, c (x_t s) ∂nnvolume) +
        ∫ s in Set.Ioc 0 t,
          g (x_t s) * Real.exp (∫ r in Set.Ioc 0 s, c (x_t r) ∂nnvolume) ∂nnvolume := by
    dsimp only [Y, U]
    rw [sub_self, hφ_eq le_rfl, hA_eq t le_rfl, hG_eq, Function.uncurry_apply_pair, hv.2.1]
    ring
  linarith

/-- Uniqueness of classical transport solutions along any time-reversed characteristic curve. -/
theorem IsClassicalTransportSolution.eq_of_characteristic
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {c g f : EuclideanSpace ℝ n → ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    {v₁ v₂ : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv₁ : IsClassicalTransportSolution b c g f T v₁)
    (hv₂ : IsClassicalTransportSolution b c g f T v₂)
    (hc_cont : Continuous c) (hg_cont : Continuous g)
    {x : EuclideanSpace ℝ n} {x_t : ℝ≥0 → EuclideanSpace ℝ n}
    (hb_cont : ContinuousOn (fun s : ℝ≥0 ↦ b (t - s) (x_t s)) (Set.Icc 0 t))
    (hx_sol : ∀ s ≤ t, x_t s = x + ∫ r in Set.Ioc 0 s, b (t - r) (x_t r) ∂nnvolume) :
    v₁ (t : ℝ) x = v₂ (t : ℝ) x :=
  (feynman_kac_transport ht hv₁ hc_cont hg_cont hb_cont hx_sol).trans
    (feynman_kac_transport ht hv₂ hc_cont hg_cont hb_cont hx_sol).symm

/-- Stochastic-process wrapper of `feynman_kac_transport` for any `IsLocalODESolution` of the
time-reversed ODE starting from a deterministic point $x$, yielding the expectation identity. -/
theorem feynman_kac_transport_of_isLocalODESolution
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {c g f : EuclideanSpace ℝ n → ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    {v : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv : IsClassicalTransportSolution b c g f T v)
    (hc_cont : Continuous c) (hg_cont : Continuous g)
    (hb_cont : Continuous (Function.uncurry b))
    {x : EuclideanSpace ℝ n} {x_t : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx : IsLocalODESolution ℱ P (revDrift b t) (fun _ ↦ x) x_t) :
    v (t : ℝ) x = ∫ ω, feynmanKacFunctional c g f t x_t ω ∂P := by
  rw [isLocalODESolution_iff] at hx
  obtain ⟨_, _, hx_cont, hb_int, hx_eq⟩ := hx
  have hsim : ∀ᵐ ω ∂P, ∀ s ≤ t,
      x_t s ω = x + ∫ r in Set.Ioc 0 s, b (t - r) (x_t r ω) ∂nnvolume := by
    have hcoord (i : n) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        (x_t s ω).ofLp i =
          x.ofLp i + ∫ r in Set.Ioc 0 s, (b (t - r) (x_t r ω)).ofLp i ∂nnvolume := by
      have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ,
          (x_t (q : ℝ).toNNReal ω).ofLp i =
            x.ofLp i + ∫ r in Set.Ioc 0 (q : ℝ).toNNReal,
              (b (t - r) (x_t r ω)).ofLp i ∂nnvolume := by
        filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ hx_eq i (q : ℝ).toNNReal] with ω hq q
        simpa only [revDrift_apply] using hq q
      filter_upwards [hx_cont, hb_int i, hrat] with ω hcX hbω hq s
      have hLHS : Continuous (fun r : ℝ≥0 ↦ (x_t r ω).ofLp i) :=
        (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i).comp hcX
      have hRHS : Continuous (fun r : ℝ≥0 ↦
          x.ofLp i + ∫ u in Set.Ioc 0 r, (b (t - u) (x_t u ω)).ofLp i ∂nnvolume) :=
        continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun S ↦ by
          simpa only [revDrift_apply] using hbω S)
      exact congrFun (denseRange_rat_toNNReal.equalizer hLHS hRHS (funext hq)) s
    filter_upwards [hx_cont, ae_all_iff.mpr hcoord] with ω hcX hω s _
    have hcomp_cont : Continuous (fun r : ℝ≥0 ↦ b (t - r) (x_t r ω)) :=
      hb_cont.comp ((continuous_const.sub continuous_id).prodMk hcX)
    have hint_vec : IntegrableOn (fun r : ℝ≥0 ↦ b (t - r) (x_t r ω)) (Set.Ioc 0 s) nnvolume :=
      (hcomp_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    ext i
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).integral_comp_comm hint_vec
    change (x_t s ω).ofLp i = x.ofLp i +
      (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ)
        (∫ r in Set.Ioc 0 s, b (t - r) (x_t r ω) ∂nnvolume)
    rw [← hproj]
    exact hω i s
  have hae : (fun ω ↦ feynmanKacFunctional c g f t x_t ω) =ᵐ[P] fun _ ↦ v (t : ℝ) x := by
    filter_upwards [hx_cont, hsim] with ω hcX hsol
    have hb_on : ContinuousOn (fun s : ℝ≥0 ↦ b (t - s) (x_t s ω)) (Set.Icc 0 t) :=
      (hb_cont.comp ((continuous_const.sub continuous_id).prodMk hcX)).continuousOn
    exact (feynman_kac_transport ht hv hc_cont hg_cont hb_on hsol).symm
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Uniqueness of classical transport solutions along any `IsLocalODESolution` of the
time-reversed ODE starting from $x$. -/
theorem IsClassicalTransportSolution.eq_of_isLocalODESolution
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {c g f : EuclideanSpace ℝ n → ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    {v₁ v₂ : ℝ → EuclideanSpace ℝ n → ℝ}
    (hv₁ : IsClassicalTransportSolution b c g f T v₁)
    (hv₂ : IsClassicalTransportSolution b c g f T v₂)
    (hc_cont : Continuous c) (hg_cont : Continuous g)
    (hb_cont : Continuous (Function.uncurry b))
    {x : EuclideanSpace ℝ n} {x_t : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx : IsLocalODESolution ℱ P (revDrift b t) (fun _ ↦ x) x_t) :
    v₁ (t : ℝ) x = v₂ (t : ℝ) x :=
  (feynman_kac_transport_of_isLocalODESolution ht hv₁ hc_cont hg_cont hb_cont hx).trans
    (feynman_kac_transport_of_isLocalODESolution ht hv₂ hc_cont hg_cont hb_cont hx).symm

end FeynmanKac

end Papers.arxiv_2211_03839

end
end
