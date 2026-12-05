module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinnu Susan Thomas, Jacopo Palandri, Mohsen
   Lakehal-ayat, Punarjay Chakravarty, Friedrich Wolf-Monheim, Matthew B. Blaschko, "Designing
   MacPherson Suspension Architectures using Bayesian Optimization", arXiv:2206.09022 (v1),
   https://arxiv.org/abs/2206.09022. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.GaussianProcess.Calibration
public import PaperLib.Statistics.GaussianProcess.Posterior
public import PaperLib.Statistics.GaussianProcess.SquaredExponential

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Bayesian Optimization Surrogates, Acquisition Functions, and Generalized Inverse Problems

This module formalizes Sections 2.1 and 2.2 of Sinnu Susan Thomas, Jacopo Palandri,
Mohsen Lakehal-ayat, Punarjay Chakravarty, Friedrich Wolf-Monheim, and Matthew B. Blaschko,
*Designing MacPherson Suspension Architectures using Bayesian Optimization* (`arXiv:2206.09022v1`):

1. **Global Minimization and Gaussian Process Surrogates (Section 2.1, Equations (1)–(3))**:
   - Constrained global minimization `IsGlobalMinimizer f Y yStar` over a design domain
     $\mathcal{Y}$.
   - Strict positive definiteness of the canonical covariance Gram matrix
     `ProbabilityTheory.gpGramMatrix k yObs` ($\mathbf{K}_{i,j} = k(\mathbf{y}_i, \mathbf{y}_j)$,
     Equation (3)) at distinct sample sites under strictly positive definite kernels (including
     the Gaussian radial basis function kernel `ProbabilityTheory.squaredExpKernel`), and the
     multivariate Gaussian marginal distribution
     $f_{1:n} \sim \mathcal{N}(\mu(\mathbf{y}_{1:n}), \mathbf{K})$ (Equation (2)) on
     `ProbabilityTheory.IsMeanCovGaussianProcess` and `ProbabilityTheory.multivariateGaussian`.
2. **Acquisition Functions: Maximum Probability of Improvement and Expected Improvement
   (Section 2.1, Equations (4)–(5))**:
   - The printed upper-tail Maximum Probability of Improvement acquisition formula
     `maxProbImprovement` (Equation (4)) and the minimization-aligned lower-tail Probability of
     Improvement `minProbImprovement`, together with their exact Gaussian tail-probability
     identities under `ProbabilityTheory.gaussianReal` and a comparison theorem showing when the
     two tail conventions coincide.
   - The Expected Improvement acquisition function `expectedImprovementAcq`
     (, Equation (5)) built on
     `ProbabilityTheory.expectedImprovement`, its exact Gaussian integral representation,
     the sharp equivalence characterizing when the unshifted improvement expectation
     $\mathbb{E}[\max\{0, f(\mathbf{y}^+) - f(\mathbf{y})\}]$ equals the $\xi$-shifted closed-form
     expression ($\xi = 0$), uniform upper and lower sandwich bounds in terms of the improvement
     surplus and predictive standard deviation, and continuity on domains with nonnegative
     predictive standard deviation.
3. **Sequential Bayesian Optimization Incumbent Tracking (Section 2.1, Algorithm 1,
   )**:
   - Incumbent minimum value `bestObservedValue` ($f_{\min}$), incumbent best design point
     `bestObservedPoint` ($\mathbf{y}_{\min}$, Equation (6)), greedy acquisition maximization step
     `IsAcquisitionMaximizer`, and deterministic antitonicity of the incumbent minimum and
     optimality gap across iterations.
4. **Generalized Inverse Problems via Least-Squares Residual Minimization
   (Section 2.2, Equations (7)–(8), )**:
   - Forward discipline model $g : \mathcal{Y} \to \mathcal{X}$, squared Euclidean residual
     objective `inverseResidualObjective g x y = ‖g y - x‖ ^ 2` ($f(\mathbf{y})$, Equation (8)),
     generalized-inverse minimizer predicate `IsGeneralizedInverseSolution g Y x yStar`
     ($\mathbf{y}^* \in g^\dagger(\mathbf{x})$), compact-domain existence, exact zero-residual
     characterization $f(\mathbf{y}) = 0 \iff g(\mathbf{y}) = \mathbf{x}$ (Equation (7)), and the
     reflexive generalized-inverse identity
     $g(g^\dagger(g(\hat{\mathbf{y}}))) = g(\hat{\mathbf{y}})$ for feasible targets.

## Main declarations

* `Papers.arxiv_2206_09022.IsGlobalMinimizer`
* `Papers.arxiv_2206_09022.posDef_gpGramMatrix_of_isStrictlyPosDef`,
  `Papers.arxiv_2206_09022.posDef_gpGramMatrix_squaredExpKernel`,
  `Papers.arxiv_2206_09022.hasLaw_gpFiniteMarginal`
* `Papers.arxiv_2206_09022.maxProbImprovement`,
  `Papers.arxiv_2206_09022.minProbImprovement`
* `Papers.arxiv_2206_09022.gaussianReal_Ici_eq_maxProbImprovement`,
  `Papers.arxiv_2206_09022.gaussianReal_Iic_eq_minProbImprovement`
* `Papers.arxiv_2206_09022.expectedImprovementAcq`,
  `Papers.arxiv_2206_09022.integral_improvement_gaussianReal_eq_expectedImprovementAcq`,
  `Papers.arxiv_2206_09022.unshifted_integral_eq_expectedImprovementAcq_iff`,
  `Papers.arxiv_2206_09022.expectedImprovementAcq_le_max_add_div_sqrt_two_pi`,
  `Papers.arxiv_2206_09022.continuousOn_expectedImprovementAcq`
* `Papers.arxiv_2206_09022.bestObservedValue`,
  `Papers.arxiv_2206_09022.bestObservedPoint`,
  `Papers.arxiv_2206_09022.IsAcquisitionMaximizer`,
  `Papers.arxiv_2206_09022.antitone_bestObservedValue`
* `Papers.arxiv_2206_09022.inverseResidualObjective`,
  `Papers.arxiv_2206_09022.IsGeneralizedInverseSolution`,
  `Papers.arxiv_2206_09022.generalizedInverse_reflexive`

## Source correspondence

* Section 2.1, Equation (1) (`main.tex`, lines 105–108):
  `IsGlobalMinimizer`, `isGlobalMinimizer_iff`.
* Section 2.1, Equations (2)–(3) (`main.tex`, lines 113–125):
  `ProbabilityTheory.gpGramMatrix`, `posDef_gpGramMatrix_of_isStrictlyPosDef`,
  `posDef_gpGramMatrix_squaredExpKernel`, `hasLaw_gpFiniteMarginal`.
* Section 2.1, Equation (4) (`main.tex`, lines 129–135):
  `maxProbImprovement`, `minProbImprovement`, `gaussianReal_Ioi_eq_maxProbImprovement`,
  `gaussianReal_Ici_eq_maxProbImprovement`, `gaussianReal_Iic_eq_minProbImprovement`,
  `maxProbImprovement_eq_minProbImprovement_iff`.
* Section 2.1, Equation (5),
  (`main.tex`, lines 137–143):
  `expectedImprovementAcq`, `expectedImprovementAcq_of_pos`,
  `integral_improvement_gaussianReal_eq_expectedImprovementAcq`,
  `integral_unshifted_improvement_gaussianReal_eq_expectedImprovementAcq_zero`,
  `unshifted_integral_eq_expectedImprovementAcq_iff`,
  `max_le_expectedImprovementAcq`,
  `expectedImprovementAcq_le_max_add_div_sqrt_two_pi`,
  `continuousOn_expectedImprovementAcq`.
* Section 2.1, Algorithm 1, , and Equation (6)
  (`main.tex`, lines 153–173):
  `bestObservedValue`, `bestObservedPoint`, `IsAcquisitionMaximizer`,
  `apply_bestObservedPoint`, `bestObservedValue_le_apply`,
  `bestObservedValue_succ_le`, `antitone_bestObservedValue`,
  `antitone_bestObservedGap`.
* Section 2.2, Equations (7)–(8), , and Section 3, Equation (16)
  (`main.tex`, lines 178–198, 257–261):
  `inverseResidualObjective`, `IsGeneralizedInverseSolution`,
  `inverseResidualObjective_eq_zero_iff`,
  `exists_isGeneralizedInverseSolution_of_isCompact`,
  `generalizedInverse_exact_of_mem_image`,
  `generalizedInverse_reflexive`.

## Formalization Notes

* In Section 2.1, Equation (4) (`main.tex`, lines 131–132), the paper states the minimization
  motivation ("most likely to improve than the minimal value of $f(y^+)$ observed so far") but
  prints the maximization upper-tail formula
  $P(f(\mathbf{y}) \ge f(\mathbf{y}^+) + \xi) =
  \Phi((\mu(\mathbf{y}) - f(\mathbf{y}^+) - \xi)/\sigma(\mathbf{y}))$. Both the printed upper-tail
  identity (`gaussianReal_Ici_eq_maxProbImprovement`) and the minimization lower-tail identity
  $P(f(\mathbf{y}) \le f(\mathbf{y}^+) - \xi) =
  \Phi((f(\mathbf{y}^+) - \xi - \mu(\mathbf{y}))/\sigma(\mathbf{y}))$
  (`gaussianReal_Iic_eq_minProbImprovement`) are proved, together with their exact coincidence
  criterion (`maxProbImprovement_eq_minProbImprovement_iff`).
* In Section 2.1, Equation (5) (, `main.tex`,
  lines 139–141), the first line writes the unshifted expectation
  $\mathbb{E}[\max\{0, f(\mathbf{y}^+) - f(\mathbf{y})\}]$ while the second line writes the closed
  form with an exploration shift $+\xi$. Theorem `unshifted_integral_eq_expectedImprovementAcq_iff`
  proves that for $\sigma(\mathbf{y}) > 0$, the unshifted expectation equals the $\xi$-shifted
  closed form if and only if $\xi = 0$, whereas for arbitrary $\xi \in \mathbb{R}$ the closed form
  equals $\mathbb{E}[\max\{0, f(\mathbf{y}^+) + \xi - f(\mathbf{y})\}]$
  (`integral_improvement_gaussianReal_eq_expectedImprovementAcq`).
-/

public section

namespace Papers.arxiv_2206_09022

open Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### 1. Global Minimization and Gaussian Process Prior Surrogates (Section 2.1, Eqs. (1)–(3)) -/

section SurrogateModel

variable {T : Type*}

/-- Global minimization problem over a design domain $\mathcal{Y} \subseteq T$
(`main.tex`, Section 2.1, Equation (1), line 107): $\mathbf{y}^* \in \arg\min_{\mathbf{y} \in
\mathcal{Y}} f(\mathbf{y})$. -/
def IsGlobalMinimizer (f : T → ℝ) (Y : Set T) (yStar : T) : Prop :=
  yStar ∈ Y ∧ IsMinOn f Y yStar

/-- Unfolding equation for `IsGlobalMinimizer`. -/
theorem isGlobalMinimizer_def (f : T → ℝ) (Y : Set T) (yStar : T) :
    IsGlobalMinimizer f Y yStar = (yStar ∈ Y ∧ IsMinOn f Y yStar) := by rfl

/-- Pointwise characterization of `IsGlobalMinimizer`. -/
@[simp, grind =]
theorem isGlobalMinimizer_iff {f : T → ℝ} {Y : Set T} {yStar : T} :
    IsGlobalMinimizer f Y yStar ↔ yStar ∈ Y ∧ ∀ y ∈ Y, f yStar ≤ f y := by
  simp [IsGlobalMinimizer, isMinOn_iff]

/-- For any strictly positive definite covariance kernel $k$ (`Matrix.IsStrictlyPosDef k`)
and distinct design sites `Function.Injective yObs`, the canonical Gram matrix
`ProbabilityTheory.gpGramMatrix k yObs` (`main.tex`, Section 2.1, Equation (3), lines 118–125) is
strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_gpGramMatrix_of_isStrictlyPosDef {ι : Type*} [Finite ι] {k : T → T → ℝ}
    (hk : Matrix.IsStrictlyPosDef k) {yObs : ι → T} (hinj : Function.Injective yObs) :
    (gpGramMatrix k yObs).PosDef := by
  have _ := Fintype.ofFinite ι
  rw [gpGramMatrix_def]
  exact hk.posDef_submatrix hinj

/-- Concrete instantiation of `ProbabilityTheory.gpGramMatrix` with the squared-exponential
(Gaussian) kernel `ProbabilityTheory.squaredExpKernel` (`main.tex`, line 125): on any real
inner-product space $V$ with amplitude $\lambda > 0$, length scale $\beta \ne 0$, and distinct
design sites, the Gram matrix is strictly positive definite. -/
theorem posDef_gpGramMatrix_squaredExpKernel {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : beta ≠ 0) {yObs : ι → V} (hinj : Function.Injective yObs) :
    (gpGramMatrix (squaredExpKernel lam beta) yObs).PosDef := by
  rw [gpGramMatrix_squaredExpKernel]
  exact posDef_squaredExpGramMatrix hinj hlam hbeta

/-- **Gaussian Process Finite-Sample Marginal Distribution** (`main.tex`, Section 2.1, Equation (2),
line 115): if $f : T \to \Omega \to \mathbb{R}$ is a Gaussian process with prior mean function
$\mu : T \to \mathbb{R}$ and covariance kernel $k : T \to T \to \mathbb{R}$, then for any $n$ sample
points $\mathbf{y}_{1:n} : \mathrm{Fin}\,n \to T$, the evaluation vector
$f_{1:n} = (f(\mathbf{y}_1), \dots, f(\mathbf{y}_n))$ has multivariate Gaussian distribution
$\mathcal{N}(\mu(\mathbf{y}_{1:n}), \mathbf{K})$ with $\mathbf{K} = \mathrm{gpGramMatrix}\,k\,
\mathbf{y}_{1:n}$. -/
theorem hasLaw_gpFiniteMarginal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : T → Ω → ℝ} {μ : T → ℝ} {k : T → T → ℝ} {P : Measure Ω}
    (hGP : IsMeanCovGaussianProcess f μ k P) {n : ℕ} (yObs : Fin n → T) :
    HasLaw (fun ω ↦ toLp 2 fun i ↦ f (yObs i) ω)
      (multivariateGaussian (toLp 2 fun i ↦ μ (yObs i)) (gpGramMatrix k yObs)) P := by
  rw [gpGramMatrix_def]
  exact hGP.hasLaw_toLp_fin yObs

end SurrogateModel

/-! ### 2. Acquisition Functions: MPI and Expected Improvement (Section 2.1, Eqs. (4)–(5)) -/

section AcquisitionFunctions

variable {T : Type*}

/-- **Maximum Probability of Improvement (MPI)** as printed in `main.tex`, Section 2.1,
Equation (4), lines 131–132:
$\mathrm{MPI}(\mathbf{y}) = \Phi\bigl(\frac{\mu(\mathbf{y}) - f(\mathbf{y}^+) - \xi}
{\sigma(\mathbf{y})}\bigr)$, where $\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$. -/
noncomputable def maxProbImprovement (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) : ℝ :=
  gaussianProbImprovement (μ y) (fBest + ξ) (σ y)

/-- Unfolding equation for `maxProbImprovement` in terms of the standard normal CDF $\Phi$. -/
theorem maxProbImprovement_def (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) :
    maxProbImprovement fBest ξ μ σ y =
      cdf (gaussianReal 0 1) ((μ y - fBest - ξ) / σ y) := by
  rw [maxProbImprovement, gaussianProbImprovement_def, standardizedImprovement_def, sub_sub]

/-- **Minimization-Aligned Probability of Improvement**: the lower-tail probability
$\mathrm{PI}_{\min}(\mathbf{y}) = \Phi\bigl(\frac{f(\mathbf{y}^+) - \xi - \mu(\mathbf{y})}
{\sigma(\mathbf{y})}\bigr)$ of improving below the incumbent minimum $f(\mathbf{y}^+) - \xi$. -/
noncomputable def minProbImprovement (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) : ℝ :=
  gaussianProbImprovement (fBest - ξ) (μ y) (σ y)

/-- Unfolding equation for `minProbImprovement` in terms of the standard normal CDF $\Phi$. -/
theorem minProbImprovement_def (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) :
    minProbImprovement fBest ξ μ σ y =
      cdf (gaussianReal 0 1) ((fBest - ξ - μ y) / σ y) := by
  rw [minProbImprovement, gaussianProbImprovement_def, standardizedImprovement_def]

private lemma toNNReal_sq_ne_zero_and_sqrt {s : ℝ} (hs : 0 < s) :
    Real.toNNReal (s ^ 2) ≠ 0 ∧ √((Real.toNNReal (s ^ 2) : ℝ≥0) : ℝ) = s := by
  have hv_coe : ((Real.toNNReal (s ^ 2) : ℝ≥0) : ℝ) = s ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg s)
  refine ⟨fun h0 ↦ ?_, by rw [hv_coe, Real.sqrt_sq hs.le]⟩
  have : ((Real.toNNReal (s ^ 2) : ℝ≥0) : ℝ) = 0 := by simp [h0]
  nlinarith [hv_coe]

/-- Exact Gaussian upper-tail probability identity for `maxProbImprovement` (`main.tex`,
Section 2.1, Equation (4), lines 131–132): under
$f(\mathbf{y}) \sim \mathcal{N}(\mu(\mathbf{y}), \sigma(\mathbf{y})^2)$ with
$\sigma(\mathbf{y}) > 0$,
$P(f(\mathbf{y}) > f(\mathbf{y}^+) + \xi) = \mathrm{MPI}(\mathbf{y})$. -/
theorem gaussianReal_Ioi_eq_maxProbImprovement (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T)
    (hσ : 0 < σ y) :
    (gaussianReal (μ y) (Real.toNNReal (σ y ^ 2))).real (Ioi (fBest + ξ)) =
      maxProbImprovement fBest ξ μ σ y := by
  obtain ⟨hv_ne, hsqrt⟩ := toNNReal_sq_ne_zero_and_sqrt hσ
  have hcompl : Ioi (fBest + ξ) = (Iic (fBest + ξ))ᶜ := compl_Iic.symm
  rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (μ y) hv_ne (fBest + ξ), hsqrt,
    ← TauCeti.Probability.cdf_gaussianReal_zero_one_neg, maxProbImprovement_def]
  congr 1
  ring

/-- Closed-ray form of Equation (4) (`main.tex`, lines 131–132): for $\sigma(\mathbf{y}) > 0$,
$P(f(\mathbf{y}) \ge f(\mathbf{y}^+) + \xi) =
\Phi\bigl(\frac{\mu(\mathbf{y}) - f(\mathbf{y}^+) - \xi}{\sigma(\mathbf{y})}\bigr)$. -/
theorem gaussianReal_Ici_eq_maxProbImprovement (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T)
    (hσ : 0 < σ y) :
    (gaussianReal (μ y) (Real.toNNReal (σ y ^ 2))).real (Ici (fBest + ξ)) =
      maxProbImprovement fBest ξ μ σ y := by
  have hv_ne := (toNNReal_sq_ne_zero_and_sqrt hσ).1
  rw [measureReal_def, gaussianReal_apply_eq_integral (μ y) hv_ne,
    MeasureTheory.integral_Ici_eq_integral_Ioi,
    ← gaussianReal_apply_eq_integral (μ y) hv_ne, ← measureReal_def,
    gaussianReal_Ioi_eq_maxProbImprovement fBest ξ μ σ y hσ]

/-- Exact Gaussian lower-tail probability identity for `minProbImprovement`: under
$f(\mathbf{y}) \sim \mathcal{N}(\mu(\mathbf{y}), \sigma(\mathbf{y})^2)$ with
$\sigma(\mathbf{y}) > 0$,
$P(f(\mathbf{y}) \le f(\mathbf{y}^+) - \xi) = \mathrm{PI}_{\min}(\mathbf{y})$. -/
theorem gaussianReal_Iic_eq_minProbImprovement (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T)
    (hσ : 0 < σ y) :
    (gaussianReal (μ y) (Real.toNNReal (σ y ^ 2))).real (Iic (fBest - ξ)) =
      minProbImprovement fBest ξ μ σ y := by
  obtain ⟨hv_ne, hsqrt⟩ := toNNReal_sq_ne_zero_and_sqrt hσ
  rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (μ y) hv_ne (fBest - ξ),
    hsqrt, minProbImprovement_def]

/-- For $\sigma(\mathbf{y}) > 0$, the printed upper-tail formula `maxProbImprovement` (Equation (4))
coincides with the minimization lower-tail formula `minProbImprovement` if and only if
$\mu(\mathbf{y}) = f(\mathbf{y}^+)$. -/
theorem maxProbImprovement_eq_minProbImprovement_iff (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T)
    (hσ : 0 < σ y) :
    maxProbImprovement fBest ξ μ σ y = minProbImprovement fBest ξ μ σ y ↔ μ y = fBest := by
  rw [maxProbImprovement_def, minProbImprovement_def,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective.eq_iff,
    div_left_inj₀ hσ.ne']
  constructor <;> intro h <;> linarith

/-- **Expected Improvement Acquisition Function** (`main.tex`, Section 2.1, Equation (5),
, lines 139–142):
$$\mathrm{EI}(\mathbf{y}) = (-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi)
\Phi\left(\frac{-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi}{\sigma(\mathbf{y})}\right) +
\sigma(\mathbf{y})\phi\left(\frac{-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi}
{\sigma(\mathbf{y})}\right)$$
for $\sigma(\mathbf{y}) > 0$, and $\max(-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi, 0)$ for
$\sigma(\mathbf{y}) \le 0$. -/
noncomputable def expectedImprovementAcq (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) : ℝ :=
  expectedImprovement (fBest + ξ) (μ y) (σ y)

/-- Unfolding equation for `expectedImprovementAcq`. -/
theorem expectedImprovementAcq_def (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) :
    expectedImprovementAcq fBest ξ μ σ y = expectedImprovement (fBest + ξ) (μ y) (σ y) := by rfl

/-- Exact closed-form formula of `expectedImprovementAcq` matching Equation (5)
(, lines 140–141) when $\sigma(\mathbf{y}) > 0$. -/
theorem expectedImprovementAcq_of_pos (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) (hσ : 0 < σ y) :
    expectedImprovementAcq fBest ξ μ σ y =
      (-μ y + fBest + ξ) * cdf (gaussianReal 0 1) ((-μ y + fBest + ξ) / σ y) +
        σ y * gaussianPDFReal 0 1 ((-μ y + fBest + ξ) / σ y) := by
  rw [expectedImprovementAcq_def, expectedImprovement_of_pos hσ, standardizedImprovement_def]
  have hsub : fBest + ξ - μ y = -μ y + fBest + ξ := by ring
  rw [hsub]

/-- At nonpositive predictive standard deviation $\sigma(\mathbf{y}) \le 0$,
`expectedImprovementAcq` reduces to $\max(-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi, 0)$. -/
theorem expectedImprovementAcq_of_nonpos (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) (hσ : σ y ≤ 0) :
    expectedImprovementAcq fBest ξ μ σ y = max (-μ y + fBest + ξ) 0 := by
  rw [expectedImprovementAcq_def, expectedImprovement_of_nonpos hσ]
  have hsub : fBest + ξ - μ y = -μ y + fBest + ξ := by ring
  rw [hsub]

/-- Nonnegativity of `expectedImprovementAcq` for all parameters. -/
theorem expectedImprovementAcq_nonneg (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) :
    0 ≤ expectedImprovementAcq fBest ξ μ σ y :=
  expectedImprovement_nonneg (fBest + ξ) (μ y) (σ y)

/-- Strict positivity of `expectedImprovementAcq` whenever $\sigma(\mathbf{y}) > 0$. -/
theorem expectedImprovementAcq_pos (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) (hσ : 0 < σ y) :
    0 < expectedImprovementAcq fBest ξ μ σ y :=
  expectedImprovement_pos (fBest + ξ) (μ y) hσ

/-- Exact Gaussian expectation identity for `expectedImprovementAcq` (`main.tex`, Section 2.1,
Equation (5), , lines 139–141): when
$f(\mathbf{y}) \sim \mathcal{N}(\mu(\mathbf{y}), \sigma(\mathbf{y})^2)$ with
$\sigma(\mathbf{y}) > 0$,
$\mathbb{E}[\max\{0, f(\mathbf{y}^+) + \xi - f(\mathbf{y})\}] = \mathrm{EI}(\mathbf{y})$. -/
theorem integral_improvement_gaussianReal_eq_expectedImprovementAcq
    (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) (hσ : 0 < σ y) :
    (∫ t : ℝ, max 0 (fBest + ξ - t) ∂gaussianReal (μ y) (Real.toNNReal (σ y ^ 2))) =
      expectedImprovementAcq fBest ξ μ σ y := by
  have hv_ne := (toNNReal_sq_ne_zero_and_sqrt hσ).1
  rw [expectedImprovementAcq_def,
    expectedImprovement_eq_setIntegral_gaussianPDFReal (fBest + ξ) (μ y) hσ,
    integral_gaussianReal_eq_integral_smul hv_ne, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  by_cases ht : t ≤ fBest + ξ
  · have hnn : 0 ≤ fBest + ξ - t := sub_nonneg.mpr ht
    rw [indicator_of_mem (Set.mem_Iic.mpr ht), smul_eq_mul, max_eq_right hnn, mul_comm]
  · have hneg : fBest + ξ - t ≤ 0 := by linarith
    rw [indicator_of_notMem (by simpa [Set.mem_Iic] using ht), smul_eq_mul, max_eq_left hneg,
      mul_zero]

/-- Unshifted specialization ($\xi = 0$) of Equation (5) (`main.tex`, lines 139–141):
$\mathbb{E}[\max\{0, f(\mathbf{y}^+) - f(\mathbf{y})\}] = \mathrm{EI}_{\xi=0}(\mathbf{y})$. -/
theorem integral_unshifted_improvement_gaussianReal_eq_expectedImprovementAcq_zero
    (fBest : ℝ) (μ σ : T → ℝ) (y : T) (hσ : 0 < σ y) :
    (∫ t : ℝ, max 0 (fBest - t) ∂gaussianReal (μ y) (Real.toNNReal (σ y ^ 2))) =
      expectedImprovementAcq fBest 0 μ σ y := by
  simpa using integral_improvement_gaussianReal_eq_expectedImprovementAcq fBest 0 μ σ y hσ

/-- **Sharp Consistency Criterion for Equation (5)** (,
`main.tex`, lines 139–141): for $\sigma(\mathbf{y}) > 0$, the unshifted expectation
$\mathbb{E}[\max\{0, f(\mathbf{y}^+) - f(\mathbf{y})\}]$ printed on line 139 equals the
$\xi$-shifted closed-form expression `expectedImprovementAcq fBest ξ μ σ y` printed on
lines 140–141 if and only if $\xi = 0$. -/
theorem unshifted_integral_eq_expectedImprovementAcq_iff
    (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) (hσ : 0 < σ y) :
    (∫ t : ℝ, max 0 (fBest - t) ∂gaussianReal (μ y) (Real.toNNReal (σ y ^ 2))) =
      expectedImprovementAcq fBest ξ μ σ y ↔ ξ = 0 := by
  rw [integral_unshifted_improvement_gaussianReal_eq_expectedImprovementAcq_zero fBest μ σ y hσ,
    expectedImprovementAcq_def, expectedImprovementAcq_def, add_zero]
  have hStrict : StrictMono (fun yTarget ↦ expectedImprovement yTarget (μ y) (σ y)) := by
    refine strictMono_of_deriv_pos fun yTarget ↦ ?_
    rw [deriv_expectedImprovement_yTarget yTarget (μ y) hσ]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  rw [hStrict.injective.eq_iff]
  constructor <;> intro h <;> linarith

/-- Lower bound $\max(-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi, 0) \le \mathrm{EI}(\mathbf{y})$ for
all $\sigma(\mathbf{y}) \ge 0$. -/
theorem max_le_expectedImprovementAcq (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) (hσ : 0 ≤ σ y) :
    max (-μ y + fBest + ξ) 0 ≤ expectedImprovementAcq fBest ξ μ σ y := by
  have hsub : fBest + ξ - μ y = -μ y + fBest + ξ := by ring
  rw [← hsub, ← expectedImprovement_zero (fBest + ξ) (μ y), expectedImprovementAcq_def]
  exact monotoneOn_expectedImprovement_stdDev (fBest + ξ) (μ y)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hσ) hσ

/-- Uniform upper bound on `expectedImprovementAcq` from the boundedness of the standard normal CDF
$0 \le \Phi(z) \le 1$ and density $0 \le \phi(z) \le (2\pi)^{-1/2}$ (`main.tex`, Section 2.3,
line 247): for all $\sigma(\mathbf{y}) \ge 0$,
$$\mathrm{EI}(\mathbf{y}) \le \max(-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi, 0) +
\frac{\sigma(\mathbf{y})}{\sqrt{2\pi}}.$$ -/
theorem expectedImprovementAcq_le_max_add_div_sqrt_two_pi
    (fBest ξ : ℝ) (μ σ : T → ℝ) (y : T) (hσ : 0 ≤ σ y) :
    expectedImprovementAcq fBest ξ μ σ y ≤
      max (-μ y + fBest + ξ) 0 + σ y / √(2 * Real.pi) := by
  rcases eq_or_lt_of_le hσ with h0 | hpos
  · rw [expectedImprovementAcq_of_nonpos fBest ξ μ σ y h0.symm.le, ← h0, zero_div, add_zero]
  · rw [expectedImprovementAcq_of_pos fBest ξ μ σ y hpos]
    set z := (-μ y + fBest + ξ) / σ y
    have hcdf_pos : 0 ≤ cdf (gaussianReal 0 1) z :=
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
    have hcdf_le : cdf (gaussianReal 0 1) z ≤ 1 :=
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
    have hterm1 : (-μ y + fBest + ξ) * cdf (gaussianReal 0 1) z ≤ max (-μ y + fBest + ξ) 0 := by
      calc
        (-μ y + fBest + ξ) * cdf (gaussianReal 0 1) z ≤
            max (-μ y + fBest + ξ) 0 * cdf (gaussianReal 0 1) z :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hcdf_pos
        _ ≤ max (-μ y + fBest + ξ) 0 * 1 :=
          mul_le_mul_of_nonneg_left hcdf_le (le_max_right _ _)
        _ = max (-μ y + fBest + ξ) 0 := mul_one _
    have hpdf_le : gaussianPDFReal 0 1 z ≤ (√(2 * Real.pi))⁻¹ := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp : Real.exp (-(z ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
      calc
        (√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) ≤ (√(2 * Real.pi))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (√(2 * Real.pi))⁻¹ := mul_one _
    have hterm2 : σ y * gaussianPDFReal 0 1 z ≤ σ y / √(2 * Real.pi) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hpdf_le hpos.le
    linarith

/-- Continuity of `expectedImprovementAcq` on a domain $Y$ whenever the posterior mean $\mu$ and
nonnegative posterior standard deviation $\sigma$ are continuous on $Y$. -/
theorem continuousOn_expectedImprovementAcq [TopologicalSpace T]
    (fBest ξ : ℝ) {μ σ : T → ℝ} {Y : Set T}
    (hμ : ContinuousOn μ Y) (hσ : ContinuousOn σ Y) (hσ_nn : ∀ y ∈ Y, 0 ≤ σ y) :
    ContinuousOn (expectedImprovementAcq fBest ξ μ σ) Y := by
  intro y₀ hy₀
  rcases eq_or_lt_of_le (hσ_nn y₀ hy₀) with h0 | hpos
  · have hval : expectedImprovementAcq fBest ξ μ σ y₀ = max (-μ y₀ + fBest + ξ) 0 := by
      rw [expectedImprovementAcq_of_nonpos fBest ξ μ σ y₀ h0.symm.le]
    have hlow_t : Tendsto (fun y ↦ max (-μ y + fBest + ξ) 0) (𝓝[Y] y₀)
        (𝓝 (max (-μ y₀ + fBest + ξ) 0)) :=
      (((hμ y₀ hy₀).neg.add tendsto_const_nhds).add tendsto_const_nhds).max tendsto_const_nhds
    have hσ_t : Tendsto (fun y ↦ σ y / √(2 * Real.pi)) (𝓝[Y] y₀) (𝓝 0) := by
      have h : Tendsto (fun x ↦ σ x / √(2 * Real.pi)) (𝓝[Y] y₀) (𝓝 (σ y₀ / √(2 * Real.pi))) :=
        (hσ y₀ hy₀).tendsto.div_const √(2 * Real.pi)
      rwa [← h0, zero_div] at h
    have hhi_t : Tendsto (fun y ↦ max (-μ y + fBest + ξ) 0 + σ y / √(2 * Real.pi)) (𝓝[Y] y₀)
        (𝓝 (max (-μ y₀ + fBest + ξ) 0)) := by
      simpa using hlow_t.add hσ_t
    rw [ContinuousWithinAt, hval]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hhi_t
      (eventually_nhdsWithin_of_forall fun y hy ↦
        max_le_expectedImprovementAcq fBest ξ μ σ y (hσ_nn y hy))
      (eventually_nhdsWithin_of_forall fun y hy ↦
        expectedImprovementAcq_le_max_add_div_sqrt_two_pi fBest ξ μ σ y (hσ_nn y hy))
  · have hunit_cont : Continuous unitExpectedImprovement :=
      continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_unitExpectedImprovement z).continuousAt
    have hopen : ∀ᶠ y in 𝓝[Y] y₀, 0 < σ y :=
      (hσ y₀ hy₀).eventually (lt_mem_nhds hpos)
    have hprod_t : Tendsto
        (fun y ↦ σ y * unitExpectedImprovement ((fBest + ξ - μ y) / σ y)) (𝓝[Y] y₀)
        (𝓝 (σ y₀ * unitExpectedImprovement ((fBest + ξ - μ y₀) / σ y₀))) := by
      refine (hσ y₀ hy₀).mul (hunit_cont.continuousAt.tendsto.comp ?_)
      exact (tendsto_const_nhds.sub (hμ y₀ hy₀)).div (hσ y₀ hy₀) hpos.ne'
    have hval : expectedImprovementAcq fBest ξ μ σ y₀ =
        σ y₀ * unitExpectedImprovement ((fBest + ξ - μ y₀) / σ y₀) := by
      rw [expectedImprovementAcq_def, expectedImprovement_eq_mul_unitExpectedImprovement hpos,
        standardizedImprovement_def]
    rw [ContinuousWithinAt, hval]
    refine hprod_t.congr' (hopen.mono fun y hy ↦ ?_)
    rw [expectedImprovementAcq_def, expectedImprovement_eq_mul_unitExpectedImprovement hy,
      standardizedImprovement_def]

end AcquisitionFunctions

/-! ### 3. Sequential Bayesian Optimization Loop (Section 2.1, Algorithm 1, ) -/

section SequentialBayesianOptimization

variable {T : Type*}

/-- Incumbent best observed objective value $f_{\min, n} = \min_{0 \le i \le n} f(\mathbf{y}_i)$
after $n + 1$ function evaluations (`main.tex`, Section 2.1, Algorithm 1, ,
line 161). -/
def bestObservedValue (f : T → ℝ) (ySeq : ℕ → T) (n : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty fun i ↦ f (ySeq i)

/-- Unfolding equation for `bestObservedValue`. -/
theorem bestObservedValue_def (f : T → ℝ) (ySeq : ℕ → T) (n : ℕ) :
    bestObservedValue f ySeq n =
      (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty fun i ↦ f (ySeq i) := by rfl

/-- At initial evaluation index $n = 0$, `bestObservedValue f ySeq 0 = f (ySeq 0)`. -/
@[simp, grind =]
theorem bestObservedValue_zero (f : T → ℝ) (ySeq : ℕ → T) :
    bestObservedValue f ySeq 0 = f (ySeq 0) := by
  simp [bestObservedValue_def]

/-- For every sampled index $i \in \mathrm{Fin}(n + 1)$, the incumbent best observed value satisfies
$f_{\min, n} \le f(\mathbf{y}_i)$. -/
theorem bestObservedValue_le_apply (f : T → ℝ) (ySeq : ℕ → T) (n : ℕ) (i : Fin (n + 1)) :
    bestObservedValue f ySeq n ≤ f (ySeq i) := by
  rw [bestObservedValue_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Existence of a sampled index $i \in \mathrm{Fin}(n + 1)$ attaining `bestObservedValue f ySeq n`.
-/
theorem exists_mem_eq_bestObservedValue (f : T → ℝ) (ySeq : ℕ → T) (n : ℕ) :
    ∃ i : Fin (n + 1), f (ySeq i) = bestObservedValue f ySeq n := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ f (ySeq i))
  exact ⟨i, hi.symm⟩

/-- Incumbent best observed design point $\mathbf{y}_{\min, n} \in \{\mathbf{y}_0, \dots,
\mathbf{y}_n\}$ attaining $f_{\min, n}$ (`main.tex`, Section 2.1, Algorithm 1, Equation (6),
line 164). -/
noncomputable def bestObservedPoint (f : T → ℝ) (ySeq : ℕ → T) (n : ℕ) : T :=
  ySeq (exists_mem_eq_bestObservedValue f ySeq n).choose

/-- Evaluating $f$ at `bestObservedPoint f ySeq n` yields `bestObservedValue f ySeq n`. -/
theorem apply_bestObservedPoint (f : T → ℝ) (ySeq : ℕ → T) (n : ℕ) :
    f (bestObservedPoint f ySeq n) = bestObservedValue f ySeq n := by
  exact (exists_mem_eq_bestObservedValue f ySeq n).choose_spec

/-- The incumbent best observed design point `bestObservedPoint f ySeq n` is attained at some
observed sample index $i \in \mathrm{Fin}(n + 1)$. -/
theorem exists_index_bestObservedPoint (f : T → ℝ) (ySeq : ℕ → T) (n : ℕ) :
    ∃ i : Fin (n + 1), ySeq i = bestObservedPoint f ySeq n := by
  exact ⟨(exists_mem_eq_bestObservedValue f ySeq n).choose, rfl⟩

/-- If all sampled points lie in the design domain $\mathcal{Y}$, then `bestObservedPoint f ySeq n`
lies in $\mathcal{Y}$. -/
theorem bestObservedPoint_mem {Y : Set T} (f : T → ℝ) {ySeq : ℕ → T}
    (hy : ∀ k, ySeq k ∈ Y) (n : ℕ) :
    bestObservedPoint f ySeq n ∈ Y := by
  exact hy _

/-- One-step recursion for `bestObservedValue`: appending the $(n + 1)$-th evaluation
$\mathbf{y}_{n+1}$ updates the incumbent minimum via
$f_{\min, n+1} = \min(f_{\min, n}, f(\mathbf{y}_{n+1}))$. -/
theorem bestObservedValue_succ (f : T → ℝ) (ySeq : ℕ → T) (n : ℕ) :
    bestObservedValue f ySeq (n + 1) = min (bestObservedValue f ySeq n) (f (ySeq (n + 1))) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · obtain ⟨i, hi⟩ := exists_mem_eq_bestObservedValue f ySeq n
      rw [← hi]
      exact bestObservedValue_le_apply f ySeq (n + 1) i.castSucc
    · exact bestObservedValue_le_apply f ySeq (n + 1) (Fin.last (n + 1))
  · obtain ⟨j, hj⟩ := exists_mem_eq_bestObservedValue f ySeq (n + 1)
    rw [← hj]
    induction j using Fin.lastCases with
    | last =>
      simp
    | cast i =>
      exact (min_le_left _ _).trans (bestObservedValue_le_apply f ySeq n i)

/-- The incumbent minimum $f(\mathbf{y}_n^+)$ never increases when a new design point is evaluated
in Algorithm 1. -/
theorem bestObservedValue_succ_le (f : T → ℝ) (ySeq : ℕ → T) (n : ℕ) :
    bestObservedValue f ySeq (n + 1) ≤ bestObservedValue f ySeq n := by
  rw [bestObservedValue_succ]
  exact min_le_left _ _

/-- Deterministic antitonicity of the incumbent best observed value $n \mapsto f(\mathbf{y}_n^+)$
along any trajectory of Algorithm 1. -/
theorem antitone_bestObservedValue (f : T → ℝ) (ySeq : ℕ → T) :
    Antitone (bestObservedValue f ySeq) :=
  antitone_nat_of_succ_le (bestObservedValue_succ_le f ySeq)

/-- For any global minimizer $\mathbf{y}^* \in \arg\min_{\mathbf{y} \in \mathcal{Y}} f(\mathbf{y})$
and any sample trajectory in $\mathcal{Y}$, the optimality gap
$f(\mathbf{y}_n^+) - f(\mathbf{y}^*)$ (`main.tex`, Section 2.3, Equation (14), line 241) is
nonnegative and monotonically non-increasing in $n$. -/
theorem antitone_bestObservedGap {Y : Set T} {f : T → ℝ} {yStar : T}
    (hStar : IsGlobalMinimizer f Y yStar) {ySeq : ℕ → T} (hy : ∀ k, ySeq k ∈ Y) :
    (∀ n, 0 ≤ bestObservedValue f ySeq n - f yStar) ∧
      Antitone (fun n ↦ bestObservedValue f ySeq n - f yStar) := by
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ sub_le_sub_right (antitone_bestObservedValue f ySeq hmn) _⟩
  rw [← apply_bestObservedPoint f ySeq n, sub_nonneg]
  exact hStar.2 (bestObservedPoint_mem f hy n)

/-- Greedy acquisition selection rule in Algorithm 1 (`main.tex`, , line 168):
$\mathbf{y}_{\mathrm{next}} \in \arg\max_{\mathbf{y} \in \mathcal{Y}} \alpha_n(\mathbf{y})$. -/
def IsAcquisitionMaximizer (α : T → ℝ) (Y : Set T) (yNext : T) : Prop :=
  yNext ∈ Y ∧ IsMaxOn α Y yNext

/-- Pointwise characterization of `IsAcquisitionMaximizer`. -/
@[simp, grind =]
theorem isAcquisitionMaximizer_iff {α : T → ℝ} {Y : Set T} {yNext : T} :
    IsAcquisitionMaximizer α Y yNext ↔ yNext ∈ Y ∧ ∀ y ∈ Y, α y ≤ α yNext := by
  simp [IsAcquisitionMaximizer, isMaxOn_iff]

end SequentialBayesianOptimization

/-! ### 4. Generalized Inverse Problems via Least-Squares Residual Minimization (Section 2.2) -/

section GeneralizedInverseProblem

variable {Y_space X_space : Type*} [SeminormedAddCommGroup X_space]

/-- The least-squares generalized-inverse objective
$f(\mathbf{y}) := \|g(\mathbf{y}) - \mathbf{x}\|^2$ for a forward discipline model
$g : Y_{\mathrm{space}} \to X_{\mathrm{space}}$ and target vehicle characteristic vector
$\mathbf{x} \in X_{\mathrm{space}}$ (`main.tex`, Section 2.2, Equation (8), ,
line 187, and Section 3, Equation (16), line 259). -/
def inverseResidualObjective (g : Y_space → X_space) (x : X_space) (y : Y_space) : ℝ :=
  ‖g y - x‖ ^ 2

/-- Unfolding equation for `inverseResidualObjective`. -/
theorem inverseResidualObjective_def (g : Y_space → X_space) (x : X_space) (y : Y_space) :
    inverseResidualObjective g x y = ‖g y - x‖ ^ 2 := by rfl

/-- Nonnegativity of the squared-norm residual objective $f(\mathbf{y}) = \|g(\mathbf{y}) -
\mathbf{x}\|^2 \ge 0$. -/
theorem inverseResidualObjective_nonneg (g : Y_space → X_space) (x : X_space) (y : Y_space) :
    0 ≤ inverseResidualObjective g x y := by
  rw [inverseResidualObjective_def]
  exact sq_nonneg _

/-- Exact solution characterization (`main.tex`, Section 2.2, Equations (7)–(8), lines 181–187):
on a normed target space, the generalized-inverse objective $f(\mathbf{y}) =
\|g(\mathbf{y}) - \mathbf{x}\|^2$ vanishes if and only if $g(\mathbf{y}) = \mathbf{x}$. -/
@[simp, grind =]
theorem inverseResidualObjective_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    (g : Y_space → E) (x : E) (y : Y_space) :
    inverseResidualObjective g x y = 0 ↔ g y = x := by
  rw [inverseResidualObjective_def, sq_eq_zero_iff, norm_sub_eq_zero_iff]

/-- Generalized-inverse solution predicate $\mathbf{y}^* \in g^\dagger(\mathbf{x}) :=
\arg\min_{\mathbf{y} \in \mathcal{Y}} \|g(\mathbf{y}) - \mathbf{x}\|^2$ (`main.tex`, Section 2.2,
Equation (8), , line 187). -/
def IsGeneralizedInverseSolution (g : Y_space → X_space) (Y : Set Y_space)
    (x : X_space) (yStar : Y_space) : Prop :=
  IsGlobalMinimizer (inverseResidualObjective g x) Y yStar

/-- Pointwise characterization of `IsGeneralizedInverseSolution`. -/
@[simp, grind =]
theorem isGeneralizedInverseSolution_iff {g : Y_space → X_space} {Y : Set Y_space}
    {x : X_space} {yStar : Y_space} :
    IsGeneralizedInverseSolution g Y x yStar ↔
      yStar ∈ Y ∧ ∀ y ∈ Y, ‖g yStar - x‖ ^ 2 ≤ ‖g y - x‖ ^ 2 := by
  simp [IsGeneralizedInverseSolution, inverseResidualObjective_def]

/-- Existence restoration on a nonempty compact design domain $\mathcal{Y}$ (`main.tex`,
Section 2.2, lines 178, 185–189): if $\mathcal{Y}$ is nonempty and compact and the forward model
$g$ is continuous on $\mathcal{Y}$, then for every target $\mathbf{x} \in X_{\mathrm{space}}$
there exists a generalized-inverse solution $\mathbf{y}^* \in g^\dagger(\mathbf{x})$. -/
theorem exists_isGeneralizedInverseSolution_of_isCompact [TopologicalSpace Y_space]
    {g : Y_space → X_space} {Y : Set Y_space} (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty)
    (hg : ContinuousOn g Y) (x : X_space) :
    ∃ yStar, IsGeneralizedInverseSolution g Y x yStar := by
  have hcont : ContinuousOn (inverseResidualObjective g x) Y := by
    change ContinuousOn (fun y ↦ ‖g y - x‖ ^ 2) Y
    exact ((hg.sub continuousOn_const).norm).pow 2
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ := hY_comp.exists_isMinOn hY_ne hcont
  exact ⟨yStar, hyStar_mem, hyStar_min⟩

/-- If the target $\mathbf{x} \in g(\mathcal{Y})$ lies in the image of the design domain
$\mathcal{Y}$ under $g$, then every generalized-inverse solution
$\mathbf{y}^* \in g^\dagger(\mathbf{x})$ is an exact solution of $g(\mathbf{y}^*) = \mathbf{x}$
with zero residual. -/
theorem generalizedInverse_exact_of_mem_image {E : Type*} [NormedAddCommGroup E]
    {g : Y_space → E} {Y : Set Y_space} {x : E} (hx : x ∈ g '' Y)
    {yStar : Y_space} (hStar : IsGeneralizedInverseSolution g Y x yStar) :
    inverseResidualObjective g x yStar = 0 ∧ g yStar = x := by
  rcases hx with ⟨yHat, hyHat_mem, rfl⟩
  have hle : inverseResidualObjective g (g yHat) yStar ≤
      inverseResidualObjective g (g yHat) yHat := hStar.2 hyHat_mem
  have hzero : inverseResidualObjective g (g yHat) yHat = 0 := by
    simp [inverseResidualObjective_def]
  have hStar_zero : inverseResidualObjective g (g yHat) yStar = 0 :=
    le_antisymm (hle.trans hzero.le) (inverseResidualObjective_nonneg g (g yHat) yStar)
  exact ⟨hStar_zero, (inverseResidualObjective_eq_zero_iff g (g yHat) yStar).mp hStar_zero⟩

/-- **Reflexive Generalized-Inverse Identity** (`main.tex`, Section 2.2, lines 187–189):
for any feasible design $\hat{\mathbf{y}} \in \mathcal{Y}$ and any generalized-inverse minimizer
$\mathbf{y}^* \in g^\dagger(g(\hat{\mathbf{y}}))$, one has
$g(\mathbf{y}^*) = g(\hat{\mathbf{y}})$ (i.e., $g(g^\dagger(g(\hat{\mathbf{y}}))) =
g(\hat{\mathbf{y}})$). -/
theorem generalizedInverse_reflexive {E : Type*} [NormedAddCommGroup E]
    {g : Y_space → E} {Y : Set Y_space} {yHat : Y_space} (hyHat : yHat ∈ Y)
    {yStar : Y_space} (hStar : IsGeneralizedInverseSolution g Y (g yHat) yStar) :
    g yStar = g yHat :=
  (generalizedInverse_exact_of_mem_image ⟨yHat, hyHat, rfl⟩ hStar).2

end GeneralizedInverseProblem

end Papers.arxiv_2206_09022
