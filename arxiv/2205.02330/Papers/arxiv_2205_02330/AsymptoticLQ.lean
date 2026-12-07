module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck

/-!
# Asymptotic Linear–Quadratic Mixed Mean Field Control Game

This module formalizes the continuous-time, continuous-space asymptotic linear–quadratic (LQ)
mixed Mean Field Control Game (MFCG) benchmark and its analytic solution from Angiuli, Detering,
Fouque, Laurière, and Lin (`arXiv:2205.02330v4`):

1. **Model parameters and running cost** (`AsymptoticLQParams`, `asymRunningCost`):
   quadratic control, global-mean, target-tracking, and local-mean running cost functional.
2. **Hamiltonian minimization, measure derivative, and HJB equation** (`asymPreHamiltonian`,
   `asymHamiltonian`, `isLeast_asymHamiltonian`, `asymPreHamiltonian_eq_asymHamiltonian_iff`,
   `asymLocalCost`, `asymLocalCostMeasureDeriv`, `hasDerivAt_asymLocalCost_perturbation`,
   `integral_asymLocalCostMeasureDeriv`, `asymHJBResidual`, `asymHJBResidual_eq_sub_integral`):
   exact infimum of the pre-Hamiltonian over controls with unique minimizer $\alpha = -V'(x)$,
   Gateaux directional derivative of the local-mean cost terms and its expectation under any
   probability measure with finite first moment, and the reduced HJB equation using `deriv`.
3. **Closed-form quadratic value function and HJB solution** (`asymGamma2`, `asymGamma1`,
   `asymGamma0`, `asymValueFun`, `asymGamma2_pos`, `asymGamma2_quadratic`,
   `hasDerivAt_asymValueFun`, `deriv_asymValueFun`, `deriv_deriv_asymValueFun`,
   `asymOptimalControl_eq`, `asymHJBResidual_asymValueFun_eq_zero`):
   explicit quadratic Riccati ansatz satisfying the HJB equation identically.
4. **Mean ODE, asymptotic limit, equilibrium mean, optimal feedback, and discrepancy witness**
   (`asymMeanTraj`, `asymMeanTraj_zero`, `hasDerivAt_asymMeanTraj`, `tendsto_asymMeanTraj`,
   `paper_asymMeanTraj_zero_ne`, `paper_asymMeanTraj_initial_discrepancy`,
   `asymFixedPointDenom`, `asymEquilMean`, `asymEquilMean_iff`, `asymEquilOptimalControl`,
   `asymEquilOptimalControl_eq`):
   repaired linear ODE trajectory for the state mean, asymptotic convergence to
   $-\Gamma_1/(2\Gamma_2)$, fixed-point characterization of $\hat{m}$, linear feedback
   $\hat{\alpha}(x) = -2\Gamma_2(x - \hat{m})$, and an explicit witness of the missing factor of
   $2$ in the preprint's initial-value term.
5. **Ornstein–Uhlenbeck limiting distribution** (`asymEquilMeasure`,
   `asymEquilMeasure_eq_gaussianReal`, `invariant_ornsteinUhlenbeckKernel_asymEquil`,
   `integral_id_asymEquilMeasure`, `variance_id_asymEquilMeasure`,
   `asymMeanTraj_equil_eq_ornsteinUhlenbeckMean`, `ornsteinUhlenbeckGenerator_asymEquil`,
   `tendsto_ornsteinUhlenbeckMean_asymEquil`, `tendsto_coe_ornsteinUhlenbeckVar_asymEquil`,
   `tendsto_ornsteinUhlenbeckVar_asymEquil`):
   connection to `PaperLib.Probability.Diffusion.OrnsteinUhlenbeck`, identifying the invariant
   Gaussian law $\mathcal{N}(\hat{m}, \sigma^2 / (4\Gamma_2))$ and convergence of conditional mean
   and variance as $t \to \infty$.
6. **Numerical benchmark parameter witness** (`benchmarkAsymLQParams`,
   `benchmarkAsymLQParams_valid`, `asymFixedPointDenom_benchmark`, `asymEquilMean_benchmark`):
   exact instantiation on the benchmark parameter tuple verifying all positivity and
   nondegeneracy hypotheses simultaneously and evaluating the equilibrium mean.

## Main declarations

* `Papers.arxiv_2205_02330.AsymptoticLQParams`,
  `Papers.arxiv_2205_02330.asymRunningCost`: LQ MFCG parameter record and running cost.
* `Papers.arxiv_2205_02330.asymPreHamiltonian`,
  `Papers.arxiv_2205_02330.asymHamiltonian`,
  `Papers.arxiv_2205_02330.isLeast_asymHamiltonian`,
  `Papers.arxiv_2205_02330.asymPreHamiltonian_eq_asymHamiltonian_iff`:
  Hamiltonian minimization and unique optimal control characterization.
* `Papers.arxiv_2205_02330.asymLocalCost`,
  `Papers.arxiv_2205_02330.asymLocalCostMeasureDeriv`,
  `Papers.arxiv_2205_02330.hasDerivAt_asymLocalCost_perturbation`,
  `Papers.arxiv_2205_02330.integral_asymLocalCostMeasureDeriv`,
  `Papers.arxiv_2205_02330.asymHJBResidual`,
  `Papers.arxiv_2205_02330.asymHJBResidual_eq_sub_integral`:
  Gateaux measure derivative of the local-mean terms, its integral against any probability
  measure with integrable identity, and the HJB residual.
* `Papers.arxiv_2205_02330.asymGamma2`, `Papers.arxiv_2205_02330.asymGamma1`,
  `Papers.arxiv_2205_02330.asymGamma0`, `Papers.arxiv_2205_02330.asymValueFun`,
  `Papers.arxiv_2205_02330.asymGamma2_pos`, `Papers.arxiv_2205_02330.asymGamma2_quadratic`,
  `Papers.arxiv_2205_02330.asymOptimalControl_eq`,
  `Papers.arxiv_2205_02330.asymHJBResidual_asymValueFun_eq_zero`:
  closed-form quadratic value function solving the HJB equation.
* `Papers.arxiv_2205_02330.asymMeanTraj`,
  `Papers.arxiv_2205_02330.hasDerivAt_asymMeanTraj`,
  `Papers.arxiv_2205_02330.tendsto_asymMeanTraj`,
  `Papers.arxiv_2205_02330.paper_asymMeanTraj_zero_ne`,
  `Papers.arxiv_2205_02330.paper_asymMeanTraj_initial_discrepancy`,
  `Papers.arxiv_2205_02330.asymFixedPointDenom`,
  `Papers.arxiv_2205_02330.asymEquilMean`,
  `Papers.arxiv_2205_02330.asymEquilMean_iff`,
  `Papers.arxiv_2205_02330.asymEquilOptimalControl`,
  `Papers.arxiv_2205_02330.asymEquilOptimalControl_eq`:
  mean ODE trajectory, discrepancy witness, fixed-point equilibrium mean, and optimal feedback.
* `Papers.arxiv_2205_02330.asymEquilMeasure`,
  `Papers.arxiv_2205_02330.asymEquilMeasure_eq_gaussianReal`,
  `Papers.arxiv_2205_02330.invariant_ornsteinUhlenbeckKernel_asymEquil`,
  `Papers.arxiv_2205_02330.integral_id_asymEquilMeasure`,
  `Papers.arxiv_2205_02330.variance_id_asymEquilMeasure`,
  `Papers.arxiv_2205_02330.tendsto_ornsteinUhlenbeckMean_asymEquil`,
  `Papers.arxiv_2205_02330.tendsto_coe_ornsteinUhlenbeckVar_asymEquil`,
  `Papers.arxiv_2205_02330.tendsto_ornsteinUhlenbeckVar_asymEquil`:
  invariant Ornstein–Uhlenbeck stationary distribution and long-time moment convergence.
* `Papers.arxiv_2205_02330.benchmarkAsymLQParams`,
  `Papers.arxiv_2205_02330.benchmarkAsymLQParams_valid`,
  `Papers.arxiv_2205_02330.asymFixedPointDenom_benchmark`,
  `Papers.arxiv_2205_02330.asymEquilMean_benchmark`:
  non-degenerate benchmark parameter witness and exact rational equilibrium mean.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.02330v4`):
* , :
  `AsymptoticLQParams`, `asymRunningCost`.
* , :
  `asymPreHamiltonian`, `asymHamiltonian`, `isLeast_asymHamiltonian`,
  `asymPreHamiltonian_eq_asymHamiltonian_iff`, `asymLocalCost`, `asymLocalCostMeasureDeriv`,
  `hasDerivAt_asymLocalCost_perturbation`, `integral_asymLocalCostMeasureDeriv`,
  `asymHJBResidual`, `asymHJBResidual_eq_sub_integral`.
* , :
  `asymGamma2`, `asymGamma1`, `asymGamma0`, `asymValueFun`, `asymGamma2_pos`,
  `asymGamma2_quadratic`, `hasDerivAt_asymValueFun`, `deriv_asymValueFun`,
  `deriv_deriv_asymValueFun`, `asymOptimalControl_eq`, `asymHJBResidual_asymValueFun_eq_zero`.
* :
  `asymMeanTraj`, `asymMeanTraj_zero`, `hasDerivAt_asymMeanTraj`, `tendsto_asymMeanTraj`,
  `paper_asymMeanTraj_zero_ne`, `paper_asymMeanTraj_initial_discrepancy`, `asymFixedPointDenom`,
  `asymEquilMean`, `asymEquilMean_iff`, `asymEquilOptimalControl`, `asymEquilOptimalControl_eq`,
  `ornsteinUhlenbeckGenerator_asymEquil`, `asymEquilMeasure`, `asymEquilMeasure_eq_gaussianReal`,
  `invariant_ornsteinUhlenbeckKernel_asymEquil`, `integral_id_asymEquilMeasure`,
  `variance_id_asymEquilMeasure`, `asymMeanTraj_equil_eq_ornsteinUhlenbeckMean`,
  `tendsto_ornsteinUhlenbeckMean_asymEquil`, `tendsto_coe_ornsteinUhlenbeckVar_asymEquil`,
  `tendsto_ornsteinUhlenbeckVar_asymEquil`.
* :
  `benchmarkAsymLQParams`, `benchmarkAsymLQParams_valid`, `asymFixedPointDenom_benchmark`,
  `asymEquilMean_benchmark`.

## Formalization notes

* In , the displayed solution to the mean ODE
  $\dot{m}_t^{\hat{\alpha},\mu} = -2\Gamma_2 m_t^{\hat{\alpha},\mu} - \Gamma_1$ writes
  $-\frac{\Gamma_1}{2\Gamma_2} + \left(m_0^{\hat{\alpha},\mu} + \frac{\Gamma_1}{\Gamma_2}\right)
  e^{-2\Gamma_2 t}$, omitting a factor of $2$ in the initial-condition coefficient
  $\Gamma_1 / (2\Gamma_2)$. Evaluating at $t = 0$ gives $m_0^{\hat{\alpha},\mu} +
  \Gamma_1 / (2\Gamma_2) \ne m_0^{\hat{\alpha},\mu}$ whenever $\Gamma_1 \ne 0$
  (`paper_asymMeanTraj_zero_ne`, `paper_asymMeanTraj_initial_discrepancy`). The repaired formula
  `asymMeanTraj` satisfies both the ODE and the initial condition while retaining the same
  $t \to \infty$ limit $-\Gamma_1 / (2\Gamma_2)$.
-/

@[expose] public section

namespace Papers.arxiv_2205_02330

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ProbabilityTheory

/-! ### Parameters and running cost -/

section ParametersAndCost

/-- Parameters of the continuous-time, continuous-space asymptotic linear–quadratic mixed Mean
Field Control Game: global-interaction weights `c₁`, `c₂`, target-tracking weights `c₃`, `c₄`,
local-interaction weights `c₁Tilde`, `c₂Tilde`, `c₅Tilde`, discount rate `β`, and diffusion
volatility `σ`. -/
@[ext]
structure AsymptoticLQParams where
  /-- Global-mean quadratic penalty weight $c_1$. -/
  c₁ : ℝ
  /-- Global-mean target multiplier $c_2$. -/
  c₂ : ℝ
  /-- State-target quadratic penalty weight $c_3$. -/
  c₃ : ℝ
  /-- Fixed state target $c_4$. -/
  c₄ : ℝ
  /-- Local-mean quadratic penalty weight $\tilde{c}_1$. -/
  c₁Tilde : ℝ
  /-- Local-mean target multiplier $\tilde{c}_2$. -/
  c₂Tilde : ℝ
  /-- Pure local-mean quadratic penalty weight $\tilde{c}_5$. -/
  c₅Tilde : ℝ
  /-- Exponential discount rate $\beta$. -/
  β : ℝ
  /-- Diffusion volatility $\sigma$. -/
  σ : ℝ

/-- Running cost
$f(x, \alpha, m, m_{\mathrm{loc}}) = \frac{1}{2}\alpha^2 + c_1(x - c_2 m)^2 + c_3(x - c_4)^2 +
\tilde{c}_1(x - \tilde{c}_2 m_{\mathrm{loc}})^2 + \tilde{c}_5 m_{\mathrm{loc}}^2$
for the asymptotic linear–quadratic MFCG. -/
noncomputable def asymRunningCost (p : AsymptoticLQParams) (x α m mLoc : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α ^ 2 + p.c₁ * (x - p.c₂ * m) ^ 2 + p.c₃ * (x - p.c₄) ^ 2 +
    p.c₁Tilde * (x - p.c₂Tilde * mLoc) ^ 2 + p.c₅Tilde * mLoc ^ 2

/-- Definitional function equality for `asymRunningCost`. -/
lemma asymRunningCost_def (p : AsymptoticLQParams) :
    asymRunningCost p = fun x α m mLoc ↦
      (1 / 2 : ℝ) * α ^ 2 + p.c₁ * (x - p.c₂ * m) ^ 2 + p.c₃ * (x - p.c₄) ^ 2 +
        p.c₁Tilde * (x - p.c₂Tilde * mLoc) ^ 2 + p.c₅Tilde * mLoc ^ 2 := rfl

/-- Pointwise evaluation of `asymRunningCost`. -/
@[simp, grind =]
lemma asymRunningCost_apply (p : AsymptoticLQParams) (x α m mLoc : ℝ) :
    asymRunningCost p x α m mLoc =
      (1 / 2 : ℝ) * α ^ 2 + p.c₁ * (x - p.c₂ * m) ^ 2 + p.c₃ * (x - p.c₄) ^ 2 +
        p.c₁Tilde * (x - p.c₂Tilde * mLoc) ^ 2 + p.c₅Tilde * mLoc ^ 2 := rfl

end ParametersAndCost

/-! ### Hamiltonian minimization, measure derivative, and HJB residual -/

section HamiltonianAndHJB

/-- Control-dependent pre-Hamiltonian
$\alpha v' + \frac{1}{2}\sigma^2 v'' + f(x, \alpha, m, m_{\mathrm{loc}})$
appearing inside the HJB infimum over actions $\alpha \in \mathbb{R}$. -/
noncomputable def asymPreHamiltonian (p : AsymptoticLQParams) (x α m mLoc v' v'' : ℝ) : ℝ :=
  α * v' + (1 / 2 : ℝ) * p.σ ^ 2 * v'' + asymRunningCost p x α m mLoc

/-- Definitional function equality for `asymPreHamiltonian`. -/
lemma asymPreHamiltonian_def (p : AsymptoticLQParams) :
    asymPreHamiltonian p = fun x α m mLoc v' v'' ↦
      α * v' + (1 / 2 : ℝ) * p.σ ^ 2 * v'' + asymRunningCost p x α m mLoc := rfl

/-- Pointwise evaluation of `asymPreHamiltonian`. -/
@[simp, grind =]
lemma asymPreHamiltonian_apply (p : AsymptoticLQParams) (x α m mLoc v' v'' : ℝ) :
    asymPreHamiltonian p x α m mLoc v' v'' =
      α * v' + (1 / 2 : ℝ) * p.σ ^ 2 * v'' + asymRunningCost p x α m mLoc := rfl

/-- Minimized Hamiltonian
$H(x, m, m_{\mathrm{loc}}, v', v'') = -\frac{1}{2}(v')^2 + \frac{1}{2}\sigma^2 v'' +
c_1(x - c_2 m)^2 + c_3(x - c_4)^2 + \tilde{c}_1(x - \tilde{c}_2 m_{\mathrm{loc}})^2 +
\tilde{c}_5 m_{\mathrm{loc}}^2$. -/
noncomputable def asymHamiltonian (p : AsymptoticLQParams) (x m mLoc v' v'' : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * v' ^ 2 + (1 / 2 : ℝ) * p.σ ^ 2 * v'' + p.c₁ * (x - p.c₂ * m) ^ 2 +
    p.c₃ * (x - p.c₄) ^ 2 + p.c₁Tilde * (x - p.c₂Tilde * mLoc) ^ 2 + p.c₅Tilde * mLoc ^ 2

/-- Definitional function equality for `asymHamiltonian`. -/
lemma asymHamiltonian_def (p : AsymptoticLQParams) :
    asymHamiltonian p = fun x m mLoc v' v'' ↦
      -(1 / 2 : ℝ) * v' ^ 2 + (1 / 2 : ℝ) * p.σ ^ 2 * v'' + p.c₁ * (x - p.c₂ * m) ^ 2 +
        p.c₃ * (x - p.c₄) ^ 2 + p.c₁Tilde * (x - p.c₂Tilde * mLoc) ^ 2 +
        p.c₅Tilde * mLoc ^ 2 := rfl

/-- Pointwise evaluation of `asymHamiltonian`. -/
@[simp, grind =]
lemma asymHamiltonian_apply (p : AsymptoticLQParams) (x m mLoc v' v'' : ℝ) :
    asymHamiltonian p x m mLoc v' v'' =
      -(1 / 2 : ℝ) * v' ^ 2 + (1 / 2 : ℝ) * p.σ ^ 2 * v'' + p.c₁ * (x - p.c₂ * m) ^ 2 +
        p.c₃ * (x - p.c₄) ^ 2 + p.c₁Tilde * (x - p.c₂Tilde * mLoc) ^ 2 +
        p.c₅Tilde * mLoc ^ 2 := rfl

/-- Exact quadratic gap between the pre-Hamiltonian at control $\alpha$ and the minimized
Hamiltonian: $\frac{1}{2}(\alpha + v')^2$. -/
lemma asymPreHamiltonian_sub_asymHamiltonian (p : AsymptoticLQParams) (x α m mLoc v' v'' : ℝ) :
    asymPreHamiltonian p x α m mLoc v' v'' - asymHamiltonian p x m mLoc v' v'' =
      (1 / 2 : ℝ) * (α + v') ^ 2 := by
  simp only [asymPreHamiltonian_apply, asymRunningCost_apply, asymHamiltonian_apply]
  ring

/-- The minimized Hamiltonian `asymHamiltonian` is the exact least value of the pre-Hamiltonian
over all controls $\alpha \in \mathbb{R}$, attained at $\alpha = -v'$. -/
theorem isLeast_asymHamiltonian (p : AsymptoticLQParams) (x m mLoc v' v'' : ℝ) :
    IsLeast (range fun α : ℝ ↦ asymPreHamiltonian p x α m mLoc v' v'')
      (asymHamiltonian p x m mLoc v' v'') := by
  refine ⟨⟨-v', ?_⟩, ?_⟩
  · have h := asymPreHamiltonian_sub_asymHamiltonian p x (-v') m mLoc v' v''
    linarith [show (-v' + v') ^ 2 = 0 by ring]
  · rintro _ ⟨α, rfl⟩
    have h := asymPreHamiltonian_sub_asymHamiltonian p x α m mLoc v' v''
    nlinarith [sq_nonneg (α + v')]

/-- Uniqueness of the Hamiltonian minimizer: the pre-Hamiltonian attains `asymHamiltonian` if and
only if $\alpha = -v'$. -/
theorem asymPreHamiltonian_eq_asymHamiltonian_iff (p : AsymptoticLQParams) (x α m mLoc v' v'' : ℝ) :
    asymPreHamiltonian p x α m mLoc v' v'' = asymHamiltonian p x m mLoc v' v'' ↔ α = -v' := by
  have h := asymPreHamiltonian_sub_asymHamiltonian p x α m mLoc v' v''
  constructor
  · intro heq
    have hsq : (α + v') ^ 2 = 0 := by linarith
    have hzero : α + v' = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro hα
    subst hα
    linarith [show (-v' + v') ^ 2 = 0 by ring]

/-- Infimum identity expressing `asymHamiltonian` via `sInf` over all real controls $\alpha$. -/
theorem sInf_asymPreHamiltonian_eq (p : AsymptoticLQParams) (x m mLoc v' v'' : ℝ) :
    sInf (range fun α : ℝ ↦ asymPreHamiltonian p x α m mLoc v' v'') =
      asymHamiltonian p x m mLoc v' v'' :=
  (isLeast_asymHamiltonian p x m mLoc v' v'').csInf_eq

/-- Local-mean-dependent portion of the running cost,
$F(h, m_{\mathrm{loc}}) = \tilde{c}_1(h - \tilde{c}_2 m_{\mathrm{loc}})^2 +
\tilde{c}_5 m_{\mathrm{loc}}^2$. -/
def asymLocalCost (p : AsymptoticLQParams) (h mLoc : ℝ) : ℝ :=
  p.c₁Tilde * (h - p.c₂Tilde * mLoc) ^ 2 + p.c₅Tilde * mLoc ^ 2

/-- Definitional function equality for `asymLocalCost`. -/
lemma asymLocalCost_def (p : AsymptoticLQParams) :
    asymLocalCost p = fun h mLoc ↦
      p.c₁Tilde * (h - p.c₂Tilde * mLoc) ^ 2 + p.c₅Tilde * mLoc ^ 2 := rfl

/-- Pointwise evaluation of `asymLocalCost`. -/
@[simp, grind =]
lemma asymLocalCost_apply (p : AsymptoticLQParams) (h mLoc : ℝ) :
    asymLocalCost p h mLoc = p.c₁Tilde * (h - p.c₂Tilde * mLoc) ^ 2 + p.c₅Tilde * mLoc ^ 2 := rfl

/-- Flat measure derivative of the local-mean running cost terms evaluated at state $h$, local
mean $m_{\mathrm{loc}}$, and perturbation point $x$:
$(-2\tilde{c}_1\tilde{c}_2(h - \tilde{c}_2 m_{\mathrm{loc}}) + 2\tilde{c}_5 m_{\mathrm{loc}}) x$. -/
def asymLocalCostMeasureDeriv (p : AsymptoticLQParams) (h mLoc x : ℝ) : ℝ :=
  (-2 * p.c₁Tilde * p.c₂Tilde * (h - p.c₂Tilde * mLoc) + 2 * p.c₅Tilde * mLoc) * x

/-- Definitional function equality for `asymLocalCostMeasureDeriv`. -/
lemma asymLocalCostMeasureDeriv_def (p : AsymptoticLQParams) :
    asymLocalCostMeasureDeriv p = fun h mLoc x ↦
      (-2 * p.c₁Tilde * p.c₂Tilde * (h - p.c₂Tilde * mLoc) + 2 * p.c₅Tilde * mLoc) * x := rfl

/-- Pointwise evaluation of `asymLocalCostMeasureDeriv`. -/
@[simp, grind =]
lemma asymLocalCostMeasureDeriv_apply (p : AsymptoticLQParams) (h mLoc x : ℝ) :
    asymLocalCostMeasureDeriv p h mLoc x =
      (-2 * p.c₁Tilde * p.c₂Tilde * (h - p.c₂Tilde * mLoc) + 2 * p.c₅Tilde * mLoc) * x := rfl

/-- Gateaux directional derivative of the local-mean cost along the Dirac-mass mean perturbation
$m_{\mathrm{loc}} \mapsto m_{\mathrm{loc}} + \varepsilon x$ at $\varepsilon = 0$. -/
theorem hasDerivAt_asymLocalCost_perturbation (p : AsymptoticLQParams) (h mLoc x : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ asymLocalCost p h (mLoc + ε * x))
      (asymLocalCostMeasureDeriv p h mLoc x) 0 := by
  have hm : HasDerivAt (fun ε : ℝ ↦ mLoc + ε * x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add mLoc
  have h1 : HasDerivAt (fun ε : ℝ ↦ p.c₁Tilde * (h - p.c₂Tilde * (mLoc + ε * x)) ^ 2)
      (p.c₁Tilde * (2 * (h - p.c₂Tilde * (mLoc + 0 * x)) ^ (2 - 1) * -(p.c₂Tilde * x))) 0 :=
    (((hm.const_mul p.c₂Tilde).const_sub h).pow 2).const_mul p.c₁Tilde
  have h2 : HasDerivAt (fun ε : ℝ ↦ p.c₅Tilde * (mLoc + ε * x) ^ 2)
      (p.c₅Tilde * (2 * (mLoc + 0 * x) ^ (2 - 1) * x)) 0 :=
    (hm.pow 2).const_mul p.c₅Tilde
  have hsum : HasDerivAt
      (fun ε : ℝ ↦ p.c₁Tilde * (h - p.c₂Tilde * (mLoc + ε * x)) ^ 2 +
        p.c₅Tilde * (mLoc + ε * x) ^ 2)
      (p.c₁Tilde * (2 * (h - p.c₂Tilde * (mLoc + 0 * x)) ^ (2 - 1) * -(p.c₂Tilde * x)) +
        p.c₅Tilde * (2 * (mLoc + 0 * x) ^ (2 - 1) * x)) 0 :=
    h1.fun_add h2
  simp only [asymLocalCost_apply, asymLocalCostMeasureDeriv_apply]
  convert hsum using 1
  ring

/-- `deriv` form of the Gateaux directional derivative of `asymLocalCost`. -/
lemma deriv_asymLocalCost_perturbation (p : AsymptoticLQParams) (h mLoc x : ℝ) :
    deriv (fun ε : ℝ ↦ asymLocalCost p h (mLoc + ε * x)) 0 =
      asymLocalCostMeasureDeriv p h mLoc x :=
  (hasDerivAt_asymLocalCost_perturbation p h mLoc x).deriv

/-- Integrating the flat measure derivative `asymLocalCostMeasureDeriv` against any probability
measure `μLoc` with integrable identity and mean `mLoc = ∫ h, h ∂μLoc` yields
$(-2\tilde{c}_1\tilde{c}_2(1 - \tilde{c}_2) + 2\tilde{c}_5) x m_{\mathrm{loc}}$. -/
theorem integral_asymLocalCostMeasureDeriv (p : AsymptoticLQParams) (μLoc : Measure ℝ)
    [IsProbabilityMeasure μLoc] (hint : Integrable (fun h : ℝ ↦ h) μLoc)
    {mLoc : ℝ} (hm : ∫ h, h ∂μLoc = mLoc) (x : ℝ) :
    ∫ h, asymLocalCostMeasureDeriv p h mLoc x ∂μLoc =
      (-2 * p.c₁Tilde * p.c₂Tilde * (1 - p.c₂Tilde) + 2 * p.c₅Tilde) * x * mLoc := by
  let a : ℝ := -2 * p.c₁Tilde * p.c₂Tilde * x
  let b : ℝ := (2 * p.c₁Tilde * p.c₂Tilde ^ 2 * mLoc + 2 * p.c₅Tilde * mLoc) * x
  have hfn : (fun h : ℝ ↦ asymLocalCostMeasureDeriv p h mLoc x) = fun h ↦ a * h + b := by
    funext h
    simp only [asymLocalCostMeasureDeriv_apply, a, b]
    ring
  rw [hfn, integral_add (hint.const_mul a) (integrable_const b), integral_const_mul,
    integral_const, probReal_univ, one_smul, hm]
  dsimp only [a, b]
  ring

/-- Residual of the asymptotic MFCG Hamilton–Jacobi–Bellman equation evaluated at a value function
$V : \mathbb{R} \to \mathbb{R}$ and state $x \in \mathbb{R}$ using `deriv V x` and
`deriv (deriv V) x`. -/
noncomputable def asymHJBResidual (p : AsymptoticLQParams) (m mLoc : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  p.β * V x - asymHamiltonian p x m mLoc (deriv V x) (deriv (deriv V) x) -
    (-2 * p.c₁Tilde * p.c₂Tilde * (1 - p.c₂Tilde) + 2 * p.c₅Tilde) * x * mLoc

/-- Definitional function equality for `asymHJBResidual`. -/
lemma asymHJBResidual_def (p : AsymptoticLQParams) (m mLoc : ℝ) (V : ℝ → ℝ) :
    asymHJBResidual p m mLoc V = fun x ↦
      p.β * V x - asymHamiltonian p x m mLoc (deriv V x) (deriv (deriv V) x) -
        (-2 * p.c₁Tilde * p.c₂Tilde * (1 - p.c₂Tilde) + 2 * p.c₅Tilde) * x * mLoc := rfl

/-- Pointwise evaluation of `asymHJBResidual`. -/
@[simp, grind =]
lemma asymHJBResidual_apply (p : AsymptoticLQParams) (m mLoc : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    asymHJBResidual p m mLoc V x =
      p.β * V x - asymHamiltonian p x m mLoc (deriv V x) (deriv (deriv V) x) -
        (-2 * p.c₁Tilde * p.c₂Tilde * (1 - p.c₂Tilde) + 2 * p.c₅Tilde) * x * mLoc := rfl

/-- Expanded algebraic form of the HJB residual. -/
lemma asymHJBResidual_eq_expanded (p : AsymptoticLQParams) (m mLoc : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    asymHJBResidual p m mLoc V x =
      p.β * V x + (1 / 2 : ℝ) * (deriv V x) ^ 2 - (1 / 2 : ℝ) * p.σ ^ 2 * deriv (deriv V) x -
        p.c₁ * (x - p.c₂ * m) ^ 2 - p.c₃ * (x - p.c₄) ^ 2 -
        p.c₁Tilde * (x - p.c₂Tilde * mLoc) ^ 2 - p.c₅Tilde * mLoc ^ 2 +
        2 * p.c₁Tilde * p.c₂Tilde * (1 - p.c₂Tilde) * x * mLoc - 2 * p.c₅Tilde * x * mLoc := by
  simp only [asymHJBResidual_apply, asymHamiltonian_apply]
  ring

/-- Identification of `asymHJBResidual` with the measure-derivative integral form of the HJB
equation for any probability measure `μLoc` with integrable identity and mean `mLoc`. -/
theorem asymHJBResidual_eq_sub_integral (p : AsymptoticLQParams) (μLoc : Measure ℝ)
    [IsProbabilityMeasure μLoc] (hint : Integrable (fun h : ℝ ↦ h) μLoc)
    {mLoc : ℝ} (hm : ∫ h, h ∂μLoc = mLoc) (m : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    asymHJBResidual p m mLoc V x =
      p.β * V x - asymHamiltonian p x m mLoc (deriv V x) (deriv (deriv V) x) -
        ∫ h, asymLocalCostMeasureDeriv p h mLoc x ∂μLoc := by
  rw [asymHJBResidual_apply, integral_asymLocalCostMeasureDeriv p μLoc hint hm x]

end HamiltonianAndHJB

/-! ### Closed-form quadratic value function and HJB solution -/

section ValueFunctionAnsatz

/-- Quadratic Riccati coefficient
$\Gamma_2 = \frac{-\beta + \sqrt{\beta^2 + 8(c_1 + c_3 + \tilde{c}_1)}}{4}$. -/
noncomputable def asymGamma2 (p : AsymptoticLQParams) : ℝ :=
  (-p.β + Real.sqrt (p.β ^ 2 + 8 * (p.c₁ + p.c₃ + p.c₁Tilde))) / 4

/-- Definitional equality for `asymGamma2`. -/
lemma asymGamma2_def :
    asymGamma2 = fun p : AsymptoticLQParams ↦
      (-p.β + Real.sqrt (p.β ^ 2 + 8 * (p.c₁ + p.c₃ + p.c₁Tilde))) / 4 := rfl

/-- Pointwise evaluation of `asymGamma2`. -/
@[grind =]
lemma asymGamma2_apply (p : AsymptoticLQParams) :
    asymGamma2 p = (-p.β + Real.sqrt (p.β ^ 2 + 8 * (p.c₁ + p.c₃ + p.c₁Tilde))) / 4 := rfl

/-- Linear value-function coefficient
$\Gamma_1(m, m_{\mathrm{loc}}) =
\frac{2\tilde{c}_5 m_{\mathrm{loc}} - 2\tilde{c}_1\tilde{c}_2(2 - \tilde{c}_2) m_{\mathrm{loc}} -
2 c_1 c_2 m - 2 c_3 c_4}{\beta + 2\Gamma_2}$. -/
noncomputable def asymGamma1 (p : AsymptoticLQParams) (m mLoc : ℝ) : ℝ :=
  (2 * p.c₅Tilde * mLoc - 2 * p.c₁Tilde * p.c₂Tilde * (2 - p.c₂Tilde) * mLoc -
    2 * p.c₁ * p.c₂ * m - 2 * p.c₃ * p.c₄) / (p.β + 2 * asymGamma2 p)

/-- Definitional function equality for `asymGamma1`. -/
lemma asymGamma1_def (p : AsymptoticLQParams) :
    asymGamma1 p = fun m mLoc ↦
      (2 * p.c₅Tilde * mLoc - 2 * p.c₁Tilde * p.c₂Tilde * (2 - p.c₂Tilde) * mLoc -
        2 * p.c₁ * p.c₂ * m - 2 * p.c₃ * p.c₄) / (p.β + 2 * asymGamma2 p) := rfl

/-- Pointwise evaluation of `asymGamma1`. -/
@[grind =]
lemma asymGamma1_apply (p : AsymptoticLQParams) (m mLoc : ℝ) :
    asymGamma1 p m mLoc =
      (2 * p.c₅Tilde * mLoc - 2 * p.c₁Tilde * p.c₂Tilde * (2 - p.c₂Tilde) * mLoc -
        2 * p.c₁ * p.c₂ * m - 2 * p.c₃ * p.c₄) / (p.β + 2 * asymGamma2 p) := rfl

/-- Constant value-function coefficient
$\Gamma_0(m, m_{\mathrm{loc}}) =
\frac{c_1 c_2^2 m^2 + (\tilde{c}_1\tilde{c}_2^2 + \tilde{c}_5) m_{\mathrm{loc}}^2 +
\sigma^2 \Gamma_2 - \frac{1}{2}\Gamma_1^2 + c_3 c_4^2}{\beta}$. -/
noncomputable def asymGamma0 (p : AsymptoticLQParams) (m mLoc : ℝ) : ℝ :=
  (p.c₁ * p.c₂ ^ 2 * m ^ 2 + (p.c₁Tilde * p.c₂Tilde ^ 2 + p.c₅Tilde) * mLoc ^ 2 +
    p.σ ^ 2 * asymGamma2 p - (1 / 2 : ℝ) * asymGamma1 p m mLoc ^ 2 + p.c₃ * p.c₄ ^ 2) / p.β

/-- Definitional function equality for `asymGamma0`. -/
lemma asymGamma0_def (p : AsymptoticLQParams) :
    asymGamma0 p = fun m mLoc ↦
      (p.c₁ * p.c₂ ^ 2 * m ^ 2 + (p.c₁Tilde * p.c₂Tilde ^ 2 + p.c₅Tilde) * mLoc ^ 2 +
        p.σ ^ 2 * asymGamma2 p - (1 / 2 : ℝ) * asymGamma1 p m mLoc ^ 2 + p.c₃ * p.c₄ ^ 2) /
          p.β := rfl

/-- Pointwise evaluation of `asymGamma0`. -/
@[grind =]
lemma asymGamma0_apply (p : AsymptoticLQParams) (m mLoc : ℝ) :
    asymGamma0 p m mLoc =
      (p.c₁ * p.c₂ ^ 2 * m ^ 2 + (p.c₁Tilde * p.c₂Tilde ^ 2 + p.c₅Tilde) * mLoc ^ 2 +
        p.σ ^ 2 * asymGamma2 p - (1 / 2 : ℝ) * asymGamma1 p m mLoc ^ 2 + p.c₃ * p.c₄ ^ 2) /
          p.β := rfl

/-- Quadratic value function ansatz
$V(x) = \Gamma_2 x^2 + \Gamma_1(m, m_{\mathrm{loc}}) x + \Gamma_0(m, m_{\mathrm{loc}})$. -/
noncomputable def asymValueFun (p : AsymptoticLQParams) (m mLoc x : ℝ) : ℝ :=
  asymGamma2 p * x ^ 2 + asymGamma1 p m mLoc * x + asymGamma0 p m mLoc

/-- Definitional function equality for `asymValueFun`. -/
lemma asymValueFun_def (p : AsymptoticLQParams) (m mLoc : ℝ) :
    asymValueFun p m mLoc = fun x ↦
      asymGamma2 p * x ^ 2 + asymGamma1 p m mLoc * x + asymGamma0 p m mLoc := rfl

/-- Pointwise evaluation of `asymValueFun`. -/
@[simp, grind =]
lemma asymValueFun_apply (p : AsymptoticLQParams) (m mLoc x : ℝ) :
    asymValueFun p m mLoc x =
      asymGamma2 p * x ^ 2 + asymGamma1 p m mLoc * x + asymGamma0 p m mLoc := rfl

/-- Positivity of the quadratic Riccati coefficient $\Gamma_2 > 0$ whenever
$c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem asymGamma2_pos {p : AsymptoticLQParams} (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) :
    0 < asymGamma2 p := by
  rw [asymGamma2_apply]
  have hlt : |p.β| < Real.sqrt (p.β ^ 2 + 8 * (p.c₁ + p.c₃ + p.c₁Tilde)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg p.β) (by linarith)
  linarith [le_abs_self p.β]

/-- Positivity of the linear-coefficient denominator $\beta + 2\Gamma_2 > 0$ whenever
$c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem beta_add_two_mul_asymGamma2_pos {p : AsymptoticLQParams}
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) :
    0 < p.β + 2 * asymGamma2 p := by
  rw [asymGamma2_apply]
  have hlt : |p.β| < Real.sqrt (p.β ^ 2 + 8 * (p.c₁ + p.c₃ + p.c₁Tilde)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg p.β) (by linarith)
  linarith [neg_le_abs p.β]

/-- Algebraic Riccati equation $\beta\Gamma_2 + 2\Gamma_2^2 = c_1 + c_3 + \tilde{c}_1$ whenever
the discriminant $\beta^2 + 8(c_1 + c_3 + \tilde{c}_1)$ is nonnegative. -/
theorem asymGamma2_quadratic {p : AsymptoticLQParams}
    (hdisc : 0 ≤ p.β ^ 2 + 8 * (p.c₁ + p.c₃ + p.c₁Tilde)) :
    p.β * asymGamma2 p + 2 * asymGamma2 p ^ 2 = p.c₁ + p.c₃ + p.c₁Tilde := by
  rw [asymGamma2_apply]
  have hsq : Real.sqrt (p.β ^ 2 + 8 * (p.c₁ + p.c₃ + p.c₁Tilde)) ^ 2 =
      p.β ^ 2 + 8 * (p.c₁ + p.c₃ + p.c₁Tilde) := Real.sq_sqrt hdisc
  nlinarith

/-- First derivative of `asymValueFun` at $x$ via `HasDerivAt`. -/
theorem hasDerivAt_asymValueFun (p : AsymptoticLQParams) (m mLoc x : ℝ) :
    HasDerivAt (asymValueFun p m mLoc) (2 * asymGamma2 p * x + asymGamma1 p m mLoc) x := by
  rw [asymValueFun_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ asymGamma2 p * y ^ 2)
      (asymGamma2 p * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (asymGamma2 p)
  have h2 : HasDerivAt (fun y : ℝ ↦ asymGamma1 p m mLoc * y) (asymGamma1 p m mLoc * 1) x :=
    (hasDerivAt_id x).const_mul (asymGamma1 p m mLoc)
  have h12 := (h1.fun_add h2).add_const (asymGamma0 p m mLoc)
  convert h12 using 1
  ring

/-- First derivative $\dot{V}(x) = 2\Gamma_2 x + \Gamma_1$ of `asymValueFun`. -/
lemma deriv_asymValueFun (p : AsymptoticLQParams) (m mLoc x : ℝ) :
    deriv (asymValueFun p m mLoc) x = 2 * asymGamma2 p * x + asymGamma1 p m mLoc :=
  (hasDerivAt_asymValueFun p m mLoc x).deriv

/-- Second derivative $\ddot{V}(x) = 2\Gamma_2$ of `asymValueFun`. -/
lemma deriv_deriv_asymValueFun (p : AsymptoticLQParams) (m mLoc x : ℝ) :
    deriv (deriv (asymValueFun p m mLoc)) x = 2 * asymGamma2 p := by
  have hfn : deriv (asymValueFun p m mLoc) =
      fun y ↦ 2 * asymGamma2 p * y + asymGamma1 p m mLoc :=
    funext (deriv_asymValueFun p m mLoc)
  rw [hfn]
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * asymGamma2 p * y + asymGamma1 p m mLoc)
      (2 * asymGamma2 p * 1) x :=
    ((hasDerivAt_id x).const_mul (2 * asymGamma2 p)).add_const (asymGamma1 p m mLoc)
  simp [hd.deriv]

/-- Optimal feedback control $-\dot{V}(x) = -2\Gamma_2 x - \Gamma_1$ associated with the quadratic
value function ansatz `asymValueFun`. -/
theorem asymOptimalControl_eq (p : AsymptoticLQParams) (m mLoc x : ℝ) :
    -deriv (asymValueFun p m mLoc) x = -2 * asymGamma2 p * x - asymGamma1 p m mLoc := by
  rw [deriv_asymValueFun]
  ring

/-- The quadratic value function `asymValueFun` solves the asymptotic MFCG HJB equation identically
whenever $\beta \ne 0$ and $c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem asymHJBResidual_asymValueFun_eq_zero {p : AsymptoticLQParams} (hβ : p.β ≠ 0)
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) (m mLoc x : ℝ) :
    asymHJBResidual p m mLoc (asymValueFun p m mLoc) x = 0 := by
  rw [asymHJBResidual_eq_expanded, asymValueFun_apply, deriv_asymValueFun, deriv_deriv_asymValueFun]
  have hq : p.β * asymGamma2 p + 2 * asymGamma2 p ^ 2 = p.c₁ + p.c₃ + p.c₁Tilde :=
    asymGamma2_quadratic (by nlinarith [sq_nonneg p.β])
  have hden : p.β + 2 * asymGamma2 p ≠ 0 := (beta_add_two_mul_asymGamma2_pos hc).ne'
  have hg1 : (p.β + 2 * asymGamma2 p) * asymGamma1 p m mLoc =
      2 * p.c₅Tilde * mLoc - 2 * p.c₁Tilde * p.c₂Tilde * (2 - p.c₂Tilde) * mLoc -
        2 * p.c₁ * p.c₂ * m - 2 * p.c₃ * p.c₄ := by
    rw [asymGamma1_apply]
    exact mul_div_cancel₀ _ hden
  have hg0 : p.β * asymGamma0 p m mLoc =
      p.c₁ * p.c₂ ^ 2 * m ^ 2 + (p.c₁Tilde * p.c₂Tilde ^ 2 + p.c₅Tilde) * mLoc ^ 2 +
        p.σ ^ 2 * asymGamma2 p - (1 / 2 : ℝ) * asymGamma1 p m mLoc ^ 2 + p.c₃ * p.c₄ ^ 2 := by
    rw [asymGamma0_apply]
    exact mul_div_cancel₀ _ hβ
  have hsplit :
      p.β * (asymGamma2 p * x ^ 2 + asymGamma1 p m mLoc * x + asymGamma0 p m mLoc) +
          (1 / 2 : ℝ) * (2 * asymGamma2 p * x + asymGamma1 p m mLoc) ^ 2 -
          (1 / 2 : ℝ) * p.σ ^ 2 * (2 * asymGamma2 p) - p.c₁ * (x - p.c₂ * m) ^ 2 -
          p.c₃ * (x - p.c₄) ^ 2 - p.c₁Tilde * (x - p.c₂Tilde * mLoc) ^ 2 - p.c₅Tilde * mLoc ^ 2 +
          2 * p.c₁Tilde * p.c₂Tilde * (1 - p.c₂Tilde) * x * mLoc - 2 * p.c₅Tilde * x * mLoc =
        (p.β * asymGamma2 p + 2 * asymGamma2 p ^ 2 - (p.c₁ + p.c₃ + p.c₁Tilde)) * x ^ 2 +
          ((p.β + 2 * asymGamma2 p) * asymGamma1 p m mLoc -
            (2 * p.c₅Tilde * mLoc - 2 * p.c₁Tilde * p.c₂Tilde * (2 - p.c₂Tilde) * mLoc -
              2 * p.c₁ * p.c₂ * m - 2 * p.c₃ * p.c₄)) * x +
          (p.β * asymGamma0 p m mLoc -
            (p.c₁ * p.c₂ ^ 2 * m ^ 2 + (p.c₁Tilde * p.c₂Tilde ^ 2 + p.c₅Tilde) * mLoc ^ 2 +
              p.σ ^ 2 * asymGamma2 p - (1 / 2 : ℝ) * asymGamma1 p m mLoc ^ 2 + p.c₃ * p.c₄ ^ 2)) :=
    by ring
  rw [hsplit, hq, hg1, hg0]
  ring

end ValueFunctionAnsatz

/-! ### Mean ODE, asymptotic limit, equilibrium fixed point, and optimal control -/

section MeanODEAndEquilibrium

/-- Exact solution to the controlled state-mean ODE $\dot{m}_t = -2\Gamma_2 m_t - \Gamma_1$
with initial condition $m_0$:
$m_t = -\frac{\Gamma_1}{2\Gamma_2} + \left(m_0 + \frac{\Gamma_1}{2\Gamma_2}\right)
e^{-2\Gamma_2 t}$. -/
noncomputable def asymMeanTraj (p : AsymptoticLQParams) (m mLoc m₀ t : ℝ) : ℝ :=
  -(asymGamma1 p m mLoc) / (2 * asymGamma2 p) +
    (m₀ + asymGamma1 p m mLoc / (2 * asymGamma2 p)) * Real.exp (-2 * asymGamma2 p * t)

/-- Definitional function equality for `asymMeanTraj`. -/
lemma asymMeanTraj_def (p : AsymptoticLQParams) (m mLoc m₀ : ℝ) :
    asymMeanTraj p m mLoc m₀ = fun t ↦
      -(asymGamma1 p m mLoc) / (2 * asymGamma2 p) +
        (m₀ + asymGamma1 p m mLoc / (2 * asymGamma2 p)) * Real.exp (-2 * asymGamma2 p * t) := rfl

/-- Pointwise evaluation of `asymMeanTraj`. -/
@[simp, grind =]
lemma asymMeanTraj_apply (p : AsymptoticLQParams) (m mLoc m₀ t : ℝ) :
    asymMeanTraj p m mLoc m₀ t =
      -(asymGamma1 p m mLoc) / (2 * asymGamma2 p) +
        (m₀ + asymGamma1 p m mLoc / (2 * asymGamma2 p)) * Real.exp (-2 * asymGamma2 p * t) := rfl

/-- Initial condition $m_0$: at $t = 0$, `asymMeanTraj` equals $m_0$. -/
lemma asymMeanTraj_zero (p : AsymptoticLQParams) (m mLoc m₀ : ℝ) :
    asymMeanTraj p m mLoc m₀ 0 = m₀ := by
  simp only [asymMeanTraj_apply, mul_zero, Real.exp_zero, mul_one]
  ring

/-- `asymMeanTraj` satisfies the linear mean ODE $\dot{m}_t = -2\Gamma_2 m_t - \Gamma_1$ whenever
$c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem hasDerivAt_asymMeanTraj {p : AsymptoticLQParams} (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde)
    (m mLoc m₀ t : ℝ) :
    HasDerivAt (asymMeanTraj p m mLoc m₀)
      (-2 * asymGamma2 p * asymMeanTraj p m mLoc m₀ t - asymGamma1 p m mLoc) t := by
  have hg2 : asymGamma2 p ≠ 0 := (asymGamma2_pos hc).ne'
  rw [asymMeanTraj_def]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * asymGamma2 p * s))
      (Real.exp (-2 * asymGamma2 p * t) * (-2 * asymGamma2 p)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2 * asymGamma2 p)).exp
  have hd := (hexp.const_mul (m₀ + asymGamma1 p m mLoc / (2 * asymGamma2 p))).const_add
    (-(asymGamma1 p m mLoc) / (2 * asymGamma2 p))
  convert hd using 1
  field_simp [hg2]
  ring

/-- Long-time convergence of the state-mean trajectory `asymMeanTraj` to
$-\Gamma_1 / (2\Gamma_2)$ as $t \to \infty$ whenever $c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem tendsto_asymMeanTraj {p : AsymptoticLQParams} (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde)
    (m mLoc m₀ : ℝ) :
    Tendsto (asymMeanTraj p m mLoc m₀) atTop
      (𝓝 (-(asymGamma1 p m mLoc) / (2 * asymGamma2 p))) := by
  have hneg : -2 * asymGamma2 p < 0 := by linarith [asymGamma2_pos hc]
  have hlin : Tendsto (fun t : ℝ ↦ -2 * asymGamma2 p * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg hneg tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * asymGamma2 p * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hmul : Tendsto
      (fun t : ℝ ↦ (m₀ + asymGamma1 p m mLoc / (2 * asymGamma2 p)) *
        Real.exp (-2 * asymGamma2 p * t))
      atTop (𝓝 0) := by
    simpa using hexp.const_mul (m₀ + asymGamma1 p m mLoc / (2 * asymGamma2 p))
  simpa [asymMeanTraj_def] using
    (tendsto_const_nhds (x := -(asymGamma1 p m mLoc) / (2 * asymGamma2 p))).add hmul

/-- Discrepancy witness for the un-repaired ODE formula with transient coefficient
$m_0 + \Gamma_1 / \Gamma_2$ instead of $m_0 + \Gamma_1 / (2\Gamma_2)$: at $t = 0$, it evaluates to
$m_0 + \Gamma_1 / (2\Gamma_2)$, which differs from $m_0$ whenever $\Gamma_1 \ne 0$ and
$\Gamma_2 \ne 0$. -/
theorem paper_asymMeanTraj_zero_ne {p : AsymptoticLQParams} {m mLoc : ℝ}
    (hg2 : asymGamma2 p ≠ 0) (hg1 : asymGamma1 p m mLoc ≠ 0) (m₀ : ℝ) :
    -(asymGamma1 p m mLoc) / (2 * asymGamma2 p) +
      (m₀ + asymGamma1 p m mLoc / asymGamma2 p) * Real.exp (-2 * asymGamma2 p * 0) ≠ m₀ := by
  simp only [mul_zero, Real.exp_zero, mul_one]
  intro heq
  have hdiff : asymGamma1 p m mLoc / (2 * asymGamma2 p) = 0 := by
    have : -(asymGamma1 p m mLoc) / (2 * asymGamma2 p) +
        (m₀ + asymGamma1 p m mLoc / asymGamma2 p) - m₀ =
        asymGamma1 p m mLoc / (2 * asymGamma2 p) := by
      field_simp [hg2]
      ring
    linarith
  exact div_ne_zero hg1 (mul_ne_zero two_ne_zero hg2) hdiff

/-- Denominator $c_1(1 - c_2) + \tilde{c}_1(1 - \tilde{c}_2)^2 + c_3 + \tilde{c}_5$ of the
equilibrium fixed-point mean $\hat{m}$. -/
def asymFixedPointDenom (p : AsymptoticLQParams) : ℝ :=
  p.c₁ * (1 - p.c₂) + p.c₁Tilde * (1 - p.c₂Tilde) ^ 2 + p.c₃ + p.c₅Tilde

/-- Definitional equality for `asymFixedPointDenom`. -/
lemma asymFixedPointDenom_def :
    asymFixedPointDenom = fun p : AsymptoticLQParams ↦
      p.c₁ * (1 - p.c₂) + p.c₁Tilde * (1 - p.c₂Tilde) ^ 2 + p.c₃ + p.c₅Tilde := rfl

/-- Pointwise evaluation of `asymFixedPointDenom`. -/
@[grind =]
lemma asymFixedPointDenom_apply (p : AsymptoticLQParams) :
    asymFixedPointDenom p =
      p.c₁ * (1 - p.c₂) + p.c₁Tilde * (1 - p.c₂Tilde) ^ 2 + p.c₃ + p.c₅Tilde := rfl

/-- Closed-form equilibrium mean
$\hat{m} = \frac{c_3 c_4}{c_1(1 - c_2) + \tilde{c}_1(1 - \tilde{c}_2)^2 + c_3 + \tilde{c}_5}$. -/
noncomputable def asymEquilMean (p : AsymptoticLQParams) : ℝ :=
  p.c₃ * p.c₄ / asymFixedPointDenom p

/-- Definitional equality for `asymEquilMean`. -/
lemma asymEquilMean_def :
    asymEquilMean = fun p : AsymptoticLQParams ↦ p.c₃ * p.c₄ / asymFixedPointDenom p := rfl

/-- Pointwise evaluation of `asymEquilMean`. -/
@[grind =]
lemma asymEquilMean_apply (p : AsymptoticLQParams) :
    asymEquilMean p = p.c₃ * p.c₄ / asymFixedPointDenom p := rfl

/-- Fixed-point characterization of the equilibrium mean: under $\beta > 0$,
$c_1 + c_3 + \tilde{c}_1 > 0$, and non-vanishing fixed-point denominator, a real number $m$ solves
the asymptotic consistency condition $m = -\Gamma_1(m, m) / (2\Gamma_2)$ if and only if
$m = \hat{m}$. -/
theorem asymEquilMean_iff {p : AsymptoticLQParams} (hβ : 0 < p.β)
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) (hd : asymFixedPointDenom p ≠ 0) (m : ℝ) :
    m = -(asymGamma1 p m m) / (2 * asymGamma2 p) ↔ m = asymEquilMean p := by
  have hg2 : 0 < asymGamma2 p := asymGamma2_pos hc
  have hden : 0 < p.β + 2 * asymGamma2 p := by linarith
  have hq : p.β * asymGamma2 p + 2 * asymGamma2 p ^ 2 = p.c₁ + p.c₃ + p.c₁Tilde :=
    asymGamma2_quadratic (by nlinarith [sq_nonneg p.β])
  have hprod : 2 * asymGamma2 p * (p.β + 2 * asymGamma2 p) = 2 * (p.c₁ + p.c₃ + p.c₁Tilde) := by
    linarith [show 2 * asymGamma2 p * (p.β + 2 * asymGamma2 p) =
      2 * (p.β * asymGamma2 p + 2 * asymGamma2 p ^ 2) by ring]
  have hstep1 :
      m = -(asymGamma1 p m m) / (2 * asymGamma2 p) ↔
        asymFixedPointDenom p * m = p.c₃ * p.c₄ := by
    rw [asymGamma1_apply, eq_div_iff (by positivity : (2 * asymGamma2 p : ℝ) ≠ 0),
      ← neg_div, eq_div_iff hden.ne', mul_assoc, hprod, asymFixedPointDenom_apply]
    constructor <;> intro h <;> linarith
  rw [hstep1, asymEquilMean_apply, eq_div_iff hd, mul_comm]

/-- Equilibrium optimal feedback control $\hat{\alpha}(x) = -\dot{V}_{\hat{m},\hat{m}}(x)$
evaluated at the equilibrium value function. -/
noncomputable def asymEquilOptimalControl (p : AsymptoticLQParams) (x : ℝ) : ℝ :=
  -deriv (asymValueFun p (asymEquilMean p) (asymEquilMean p)) x

/-- Definitional function equality for `asymEquilOptimalControl`. -/
lemma asymEquilOptimalControl_def (p : AsymptoticLQParams) :
    asymEquilOptimalControl p = fun x ↦
      -deriv (asymValueFun p (asymEquilMean p) (asymEquilMean p)) x := rfl

/-- Pointwise evaluation of `asymEquilOptimalControl`. -/
@[simp, grind =]
lemma asymEquilOptimalControl_apply (p : AsymptoticLQParams) (x : ℝ) :
    asymEquilOptimalControl p x =
      -deriv (asymValueFun p (asymEquilMean p) (asymEquilMean p)) x := rfl

/-- Explicit mean-reverting linear form $\hat{\alpha}(x) = -2\Gamma_2(x - \hat{m})$ of the
equilibrium optimal control under $\beta > 0$, $c_1 + c_3 + \tilde{c}_1 > 0$, and
`asymFixedPointDenom p ≠ 0`. -/
theorem asymEquilOptimalControl_eq {p : AsymptoticLQParams} (hβ : 0 < p.β)
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) (hd : asymFixedPointDenom p ≠ 0) (x : ℝ) :
    asymEquilOptimalControl p x = -2 * asymGamma2 p * (x - asymEquilMean p) := by
  rw [asymEquilOptimalControl_apply, asymOptimalControl_eq]
  have hfp : asymEquilMean p =
      -(asymGamma1 p (asymEquilMean p) (asymEquilMean p)) / (2 * asymGamma2 p) :=
    (asymEquilMean_iff hβ hc hd (asymEquilMean p)).mpr rfl
  have hg2 : (2 * asymGamma2 p : ℝ) ≠ 0 := by linarith [asymGamma2_pos hc]
  have hlin : -(asymGamma1 p (asymEquilMean p) (asymEquilMean p)) =
      2 * asymGamma2 p * asymEquilMean p := by
    have := (eq_div_iff hg2).mp hfp
    linarith
  linarith

/-- Identification of the equilibrium controlled diffusion generator with
`ProbabilityTheory.ornsteinUhlenbeckGenerator` at rate $2\Gamma_2$, long-run mean $\hat{m}$, and
volatility $\sigma$. -/
theorem ornsteinUhlenbeckGenerator_asymEquil {p : AsymptoticLQParams} (hβ : 0 < p.β)
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) (hd : asymFixedPointDenom p ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator (asymEquilOptimalControl p) (fun _ ↦ p.σ ^ 2) f x =
      ornsteinUhlenbeckGenerator (2 * asymGamma2 p) (asymEquilMean p) p.σ f x := by
  rw [diffusionGenerator_apply, ornsteinUhlenbeckGenerator_apply,
    asymEquilOptimalControl_eq hβ hc hd x]
  ring

end MeanODEAndEquilibrium

/-! ### Ornstein–Uhlenbeck limiting distribution -/

section OrnsteinUhlenbeckLimit

/-- Stationary equilibrium distribution of the controlled Ornstein–Uhlenbeck state process,
defined via `ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure` with mean-reversion rate
$2\Gamma_2$, long-run mean $\hat{m}$, and volatility $\sigma$. -/
noncomputable def asymEquilMeasure (p : AsymptoticLQParams) : Measure ℝ :=
  ornsteinUhlenbeckStationaryMeasure (2 * asymGamma2 p) (asymEquilMean p) p.σ

/-- Definitional measure equality for `asymEquilMeasure`. -/
lemma asymEquilMeasure_def (p : AsymptoticLQParams) :
    asymEquilMeasure p =
      ornsteinUhlenbeckStationaryMeasure (2 * asymGamma2 p) (asymEquilMean p) p.σ := rfl

/-- `asymEquilMeasure p` is a probability measure on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$. -/
instance instIsProbabilityMeasureAsymEquilMeasure (p : AsymptoticLQParams) :
    IsProbabilityMeasure (asymEquilMeasure p) := by
  rw [asymEquilMeasure_def]
  infer_instance

/-- Exact Gaussian identification
$\mu^{\hat{\alpha},\hat{\mu}} = \mathcal{N}(\hat{m}, \sigma^2 / (4\Gamma_2))$ for the
equilibrium Ornstein–Uhlenbeck stationary measure whenever $c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem asymEquilMeasure_eq_gaussianReal {p : AsymptoticLQParams}
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) :
    ornsteinUhlenbeckStationaryMeasure (2 * asymGamma2 p) (asymEquilMean p) p.σ =
      gaussianReal (asymEquilMean p)
        (NNReal.mk (p.σ ^ 2 / (4 * asymGamma2 p))
          (div_nonneg (sq_nonneg p.σ) (by linarith [asymGamma2_pos hc]))) := by
  rw [ornsteinUhlenbeckStationaryMeasure_def]
  congr 1
  apply NNReal.coe_injective
  have hv : 0 ≤ p.σ ^ 2 / (2 * (2 * asymGamma2 p)) :=
    div_nonneg (sq_nonneg p.σ) (by linarith [asymGamma2_pos hc])
  rw [Real.coe_toNNReal _ hv, NNReal.coe_mk]
  ring

/-- Stationarity of `ornsteinUhlenbeckStationaryMeasure (2 * asymGamma2 p) (asymEquilMean p) p.σ`
under the Ornstein–Uhlenbeck Markov transition kernel for every $t \ge 0$ when
$c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem invariant_ornsteinUhlenbeckKernel_asymEquil {p : AsymptoticLQParams}
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) {t : ℝ} (ht : 0 ≤ t) :
    (ornsteinUhlenbeckKernel (2 * asymGamma2 p) (asymEquilMean p) p.σ t).Invariant
      (ornsteinUhlenbeckStationaryMeasure (2 * asymGamma2 p) (asymEquilMean p) p.σ) :=
  invariant_ornsteinUhlenbeckKernel (by linarith [asymGamma2_pos hc]) ht _ _

/-- The mean of the equilibrium Ornstein–Uhlenbeck stationary measure equals $\hat{m}$. -/
theorem integral_id_asymEquilMeasure (p : AsymptoticLQParams) :
    ∫ x, x ∂(ornsteinUhlenbeckStationaryMeasure (2 * asymGamma2 p) (asymEquilMean p) p.σ) =
      asymEquilMean p := by
  rw [ornsteinUhlenbeckStationaryMeasure_def, integral_id_gaussianReal]

/-- The variance of the equilibrium Ornstein–Uhlenbeck stationary measure equals
$\sigma^2 / (4\Gamma_2)$ whenever $c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem variance_id_asymEquilMeasure {p : AsymptoticLQParams}
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) :
    Var[id; ornsteinUhlenbeckStationaryMeasure (2 * asymGamma2 p) (asymEquilMean p) p.σ] =
      p.σ ^ 2 / (4 * asymGamma2 p) := by
  rw [asymEquilMeasure_eq_gaussianReal hc, variance_id_gaussianReal, NNReal.coe_mk]

/-- At equilibrium $m = m_{\mathrm{loc}} = \hat{m}$, the mean ODE trajectory `asymMeanTraj`
coincides pointwise with `ProbabilityTheory.ornsteinUhlenbeckMean`. -/
theorem asymMeanTraj_equil_eq_ornsteinUhlenbeckMean {p : AsymptoticLQParams} (hβ : 0 < p.β)
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) (hd : asymFixedPointDenom p ≠ 0) (m₀ t : ℝ) :
    asymMeanTraj p (asymEquilMean p) (asymEquilMean p) m₀ t =
      ornsteinUhlenbeckMean (2 * asymGamma2 p) (asymEquilMean p) t m₀ := by
  have hfp : asymEquilMean p =
      -(asymGamma1 p (asymEquilMean p) (asymEquilMean p)) / (2 * asymGamma2 p) :=
    (asymEquilMean_iff hβ hc hd (asymEquilMean p)).mpr rfl
  rw [asymMeanTraj_apply, ornsteinUhlenbeckMean_apply]
  have hneg : asymGamma1 p (asymEquilMean p) (asymEquilMean p) / (2 * asymGamma2 p) =
      -asymEquilMean p := by
    rw [neg_div] at hfp
    linarith
  rw [← hfp, hneg]
  have hexp : Real.exp (-2 * asymGamma2 p * t) = Real.exp (-(2 * asymGamma2 p) * t) := by
    congr 1; ring
  rw [hexp]
  ring

/-- Convergence of the Ornstein–Uhlenbeck conditional mean to the equilibrium mean $\hat{m}$ as
$t \to \infty$ whenever $c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem tendsto_ornsteinUhlenbeckMean_asymEquil {p : AsymptoticLQParams}
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ ornsteinUhlenbeckMean (2 * asymGamma2 p) (asymEquilMean p) t x) atTop
      (𝓝 (asymEquilMean p)) := by
  have hneg : -(2 * asymGamma2 p) < 0 := by linarith [asymGamma2_pos hc]
  have hlin : Tendsto (fun t : ℝ ↦ -(2 * asymGamma2 p) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg hneg tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * asymGamma2 p) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hmul : Tendsto
      (fun t : ℝ ↦ Real.exp (-(2 * asymGamma2 p) * t) * (x - asymEquilMean p)) atTop (𝓝 0) := by
    simpa using hexp.mul_const (x - asymEquilMean p)
  simpa [ornsteinUhlenbeckMean_apply] using
    (tendsto_const_nhds (x := asymEquilMean p)).add hmul

/-- Convergence of the real-valued Ornstein–Uhlenbeck conditional variance to
$\sigma^2 / (4\Gamma_2)$ as $t \to \infty$ whenever $c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem tendsto_coe_ornsteinUhlenbeckVar_asymEquil {p : AsymptoticLQParams}
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) :
    Tendsto (fun t : ℝ ↦ (ornsteinUhlenbeckVar (2 * asymGamma2 p) p.σ t : ℝ)) atTop
      (𝓝 (p.σ ^ 2 / (4 * asymGamma2 p))) := by
  have hγ : 0 < 2 * asymGamma2 p := by linarith [asymGamma2_pos hc]
  have hneg : -2 * (2 * asymGamma2 p) < 0 := by linarith
  have hlin : Tendsto (fun t : ℝ ↦ -2 * (2 * asymGamma2 p) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg hneg tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * (2 * asymGamma2 p) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hmain : Tendsto
      (fun t : ℝ ↦ (p.σ ^ 2 / (2 * (2 * asymGamma2 p))) *
        (1 - Real.exp (-2 * (2 * asymGamma2 p) * t)))
      atTop (𝓝 (p.σ ^ 2 / (4 * asymGamma2 p))) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * (2 * asymGamma2 p) * t)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    have h2 := h1.const_mul (p.σ ^ 2 / (2 * (2 * asymGamma2 p)))
    simpa [show p.σ ^ 2 / (2 * (2 * asymGamma2 p)) * 1 = p.σ ^ 2 / (4 * asymGamma2 p) by ring]
      using h2
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (coe_ornsteinUhlenbeckVar hγ ht p.σ).symm

/-- Convergence of the `ℝ≥0`-valued Ornstein–Uhlenbeck conditional variance to
$\sigma^2 / (4\Gamma_2)$ as $t \to \infty$ whenever $c_1 + c_3 + \tilde{c}_1 > 0$. -/
theorem tendsto_ornsteinUhlenbeckVar_asymEquil {p : AsymptoticLQParams}
    (hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde) :
    Tendsto (ornsteinUhlenbeckVar (2 * asymGamma2 p) p.σ) atTop
      (𝓝 (NNReal.mk (p.σ ^ 2 / (4 * asymGamma2 p))
        (div_nonneg (sq_nonneg p.σ) (by linarith [asymGamma2_pos hc])))) :=
  NNReal.tendsto_coe.mp (tendsto_coe_ornsteinUhlenbeckVar_asymEquil hc)

end OrnsteinUhlenbeckLimit

/-! ### Benchmark parameter witness -/

section BenchmarkWitness

/-- Numerical benchmark parameters for the asymptotic LQ MFCG:
$c_1 = 0.5$, $c_2 = 1.5$, $c_3 = 0.5$, $c_4 = 0.25$, $\tilde{c}_1 = 0.3$, $\tilde{c}_2 = 1.25$,
$\tilde{c}_5 = 0.25$, $\beta = 1$, and $\sigma = 0.5$. -/
noncomputable def benchmarkAsymLQParams : AsymptoticLQParams where
  c₁ := 1 / 2
  c₂ := 3 / 2
  c₃ := 1 / 2
  c₄ := 1 / 4
  c₁Tilde := 3 / 10
  c₂Tilde := 5 / 4
  c₅Tilde := 1 / 4
  β := 1
  σ := 1 / 2

/-- Exact rational evaluation of `asymFixedPointDenom` at `benchmarkAsymLQParams`:
$\frac{1}{2}(1 - \frac{3}{2}) + \frac{3}{10}(1 - \frac{5}{4})^2 + \frac{1}{2} + \frac{1}{4} =
\frac{83}{160}$. -/
theorem asymFixedPointDenom_benchmark :
    asymFixedPointDenom benchmarkAsymLQParams = 83 / 160 := by
  rw [asymFixedPointDenom_apply]
  dsimp only [benchmarkAsymLQParams]
  norm_num

/-- Exact rational evaluation of the equilibrium mean $\hat{m}$ at `benchmarkAsymLQParams`:
$\hat{m} = \frac{(1/2)(1/4)}{83/160} = \frac{20}{83}$. -/
theorem asymEquilMean_benchmark :
    asymEquilMean benchmarkAsymLQParams = 20 / 83 := by
  rw [asymEquilMean_apply, asymFixedPointDenom_benchmark]
  dsimp only [benchmarkAsymLQParams]
  norm_num

/-- Simultaneous verification of all positivity and nondegeneracy hypotheses at
`benchmarkAsymLQParams`. -/
theorem benchmarkAsymLQParams_valid :
    0 < benchmarkAsymLQParams.c₁ ∧
    0 < benchmarkAsymLQParams.c₃ ∧
    0 < benchmarkAsymLQParams.c₁Tilde ∧
    0 < benchmarkAsymLQParams.c₅Tilde ∧
    0 < benchmarkAsymLQParams.β ∧
    0 < benchmarkAsymLQParams.σ ∧
    0 < benchmarkAsymLQParams.c₁ + benchmarkAsymLQParams.c₃ + benchmarkAsymLQParams.c₁Tilde ∧
    asymFixedPointDenom benchmarkAsymLQParams ≠ 0 := by
  rw [asymFixedPointDenom_benchmark]
  dsimp only [benchmarkAsymLQParams]
  norm_num

/-- Concrete discrepancy witness at `benchmarkAsymLQParams`: evaluating the un-repaired ODE formula
(with $+ \Gamma_1 / \Gamma_2$ instead of $+ \Gamma_1 / (2\Gamma_2)$) at the benchmark equilibrium
$m = m_{\mathrm{loc}} = \hat{m} = 20/83$ and $t = 0$ yields $m_0 - 20/83 \ne m_0$ for every
initial mean $m_0 \in \mathbb{R}$. -/
theorem paper_asymMeanTraj_initial_discrepancy (m₀ : ℝ) :
    -(asymGamma1 benchmarkAsymLQParams (asymEquilMean benchmarkAsymLQParams)
        (asymEquilMean benchmarkAsymLQParams)) /
      (2 * asymGamma2 benchmarkAsymLQParams) +
      (m₀ + asymGamma1 benchmarkAsymLQParams (asymEquilMean benchmarkAsymLQParams)
        (asymEquilMean benchmarkAsymLQParams) / asymGamma2 benchmarkAsymLQParams) *
        Real.exp (-2 * asymGamma2 benchmarkAsymLQParams * 0) = m₀ - 20 / 83 ∧
    -(asymGamma1 benchmarkAsymLQParams (asymEquilMean benchmarkAsymLQParams)
        (asymEquilMean benchmarkAsymLQParams)) /
      (2 * asymGamma2 benchmarkAsymLQParams) +
      (m₀ + asymGamma1 benchmarkAsymLQParams (asymEquilMean benchmarkAsymLQParams)
        (asymEquilMean benchmarkAsymLQParams) / asymGamma2 benchmarkAsymLQParams) *
        Real.exp (-2 * asymGamma2 benchmarkAsymLQParams * 0) ≠ m₀ := by
  set p := benchmarkAsymLQParams
  set m := asymEquilMean p
  have hvalid := benchmarkAsymLQParams_valid
  have hβ : 0 < p.β := hvalid.2.2.2.2.1
  have hc : 0 < p.c₁ + p.c₃ + p.c₁Tilde := hvalid.2.2.2.2.2.2.1
  have hd : asymFixedPointDenom p ≠ 0 := hvalid.2.2.2.2.2.2.2
  have hg2 : asymGamma2 p ≠ 0 := (asymGamma2_pos hc).ne'
  have hfp : m = -(asymGamma1 p m m) / (2 * asymGamma2 p) :=
    (asymEquilMean_iff hβ hc hd m).mpr rfl
  have hm : m = 20 / 83 := asymEquilMean_benchmark
  have hval : -(asymGamma1 p m m) / (2 * asymGamma2 p) +
      (m₀ + asymGamma1 p m m / asymGamma2 p) * Real.exp (-2 * asymGamma2 p * 0) =
      m₀ - 20 / 83 := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hg1 : asymGamma1 p m m = -2 * asymGamma2 p * m := by
      have := (eq_div_iff (mul_ne_zero two_ne_zero hg2)).mp hfp
      linarith
    rw [hg1, hm]
    field_simp [hg2]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

end BenchmarkWitness

end Papers.arxiv_2205_02330
