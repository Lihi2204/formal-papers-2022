module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chentong Li, Changsheng Zhou, Junmin Liu,
   Yao Rong, "Application of neural-network hybrid models in estimating the infection functions
   of nonlinear epidemic models", arXiv:2203.05018 (v1), https://arxiv.org/abs/2203.05018.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2203_05018.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Numerical Discretization, Epidemic Models (SIS, SIR), and Non-Vacuity Witness

This module formalizes the numerical discretization schemes and concrete epidemic models studied in
Sections 4, 5, and 6 of Li, Zhou, Liu, and Rong (`arXiv:2203.05018v1`), and constructs an
intended-domain non-vacuity witness showing that Conditions (C1)–(C6) and Theorem 1–2 hypotheses
are jointly satisfiable on a genuine nonlinear epidemic system:

1. **Numerical discretization & discrete loss (Section 4)**: explicit Euler rollout, fourth-order
   Runge–Kutta rollout (via `rk4Step` and `rk4Trajectory`), and the discrete MSE + bifurcation
   loss functional (`\eqref{eq:descrete}`).
2. **SIS model with demography and periodic incidence (Section 5, `\eqref{eq:SIS}`)**: vector
   field, disease-free equilibrium $(S^*, 0) = (\lambda / d, 0)$, Condition (C3) incidence
   injectivity, discrete and continuous reproduction numbers $R_0$, and periodic incidence
   functions $\beta_1(t)$ and $\beta_2(t)$.
3. **SIR models with nonlinear incidence $\beta(S) I$ and $\beta(I) S$ (Section 5,
   `\eqref{eq:SIRS}`, `\eqref{eq:SIRI}`)**: vector fields, total population conservation,
   disease-free equilibria, Holling-type incidence $\beta(u) = 0.2 u / (u + 20)$, and reproduction
   numbers $R_0$.
4. **Normalized SIR model (Section 6, `\eqref{eq:6.2}`)**: rescaling equivalence from
   $(\hat{S}, I) = (M s, M i)$ with $\beta_M = M \beta$ and dissipation of $s + i$.
5. **Intended-domain non-vacuity witness**: an explicit nonlinear epidemic system satisfying
   Conditions (C1)–(C6) and `InfectedDecoupled` with a strictly positive infected trajectory.

## Main declarations

- `eulerStep`, `eulerTrajectory`, `rk4HybridStep`, `rk4HybridTrajectory`,
  `discreteBifurcationLoss`: Section 4 integrators and discrete loss (`\eqref{eq:descrete}`).
- `SISParams`, `sisVectorField`, `sisDfeSusceptible`, `sisDiscreteR0`, `sisMeanR0`,
  `betaSimple`, `betaComplex`: Section 5 SIS model (`\eqref{eq:SIS}`) and periodic functions.
- `sirSVectorField`, `sirSR0`, `sirIVectorField`, `sirIR0`, `hollingIncidence`: Section 5 SIR
  models (`\eqref{eq:SIRS}`, `\eqref{eq:SIRI}`) and Holling incidence.
- `normSirVectorField`, `normSir_rescaling_equiv`: Section 6 normalized SIR (`\eqref{eq:6.2}`).
- `saturatedWitnessSys`, `saturatedWitnessConditions`, `exists_nonvacuous_hybrid_system`:
  concrete non-vacuity witness for Conditions (C1)–(C6) and Theorems 1–2.
- `bifurcatingWitnessSys`, `bifurcatingWitnessR0`, `bifurcatingWitnessConditions`:
  concrete witness realizing both `R₀ < 1` and `1 < R₀` (non-vacuously witnessing
  `unstable_of_gt_one` and Theorem 2's supercritical hypothesis).

## Source correspondence

From `main.tex` (`arXiv:2203.05018v1`, Sections 4–6):

- Section 4 (`\eqref{eq:descrete}`, lines 222–230): `eulerStep`, `eulerTrajectory`,
  `rk4HybridStep`, `rk4HybridTrajectory`, `discreteBifurcationLoss`.
- Section 5 (`\eqref{eq:SIS}`, lines 269–280): `SISParams`, `sisVectorField`,
  `sisDfeSusceptible`, `sis_dfe_equilibrium`, `sis_infected_injective`, `sisDiscreteR0`,
  `sisMeanR0`, `betaSimple`, `betaComplex`.
- Section 5 (`\eqref{eq:SIRS}`, `\eqref{eq:SIRI}`, lines 311–331): `sirSVectorField`,
  `sirS_mass_conservation`, `sirSR0`, `sirIVectorField`, `sirI_mass_conservation`, `sirIR0`,
  `hollingIncidence`.
- Section 6 (`\eqref{eq:6.2}`, lines 351–367): `normSirVectorField`, `normSir_rescaling_equiv`,
  `normSir_sum_deriv_nonpos`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2203_05018

/-! ### Section 4: Euler, Fourth-Order Runge–Kutta, and Discrete Bifurcation Loss -/

section NumericalMethods

section Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the explicit Euler discretization $y_{i+1} = y_i + \Delta t \, v(t, y_i)$
(`arXiv:2203.05018v1`, Section 4). -/
def eulerStep (v : ℝ → E → E) (dt t : ℝ) (y : E) : E :=
  y + dt • v t y

/-- Explicit Euler trajectory rollout on a uniform grid $t_n = t_0 + n \, \Delta t$. -/
def eulerTrajectory (v : ℝ → E → E) (dt t₀ : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | n + 1 => eulerStep v dt (t₀ + n * dt) (eulerTrajectory v dt t₀ y₀ n)

@[simp]
lemma eulerTrajectory_zero (v : ℝ → E → E) (dt t₀ : ℝ) (y₀ : E) :
    eulerTrajectory v dt t₀ y₀ 0 = y₀ := rfl

@[simp]
lemma eulerTrajectory_succ (v : ℝ → E → E) (dt t₀ : ℝ) (y₀ : E) (n : ℕ) :
    eulerTrajectory v dt t₀ y₀ (n + 1) =
      eulerStep v dt (t₀ + n * dt) (eulerTrajectory v dt t₀ y₀ n) := rfl

end Euler

/-- One fixed-step fourth-order Runge–Kutta update for a hybrid epidemic system `sys` driven by
control function `f : ℝ → ℝ` (`arXiv:2203.05018v1`, Section 4). -/
noncomputable def rk4HybridStep {m₁ m₂ : ℕ} (sys : HybridEpidemicSystem m₁ m₂)
    (f : ℝ → ℝ) (dt t : ℝ) (x : HybridState m₁ m₂) : HybridState m₁ m₂ :=
  rk4Step (fun s z ↦ sys.g z (f s)) dt t x

/-- Fourth-order Runge–Kutta trajectory rollout for `sys` on a uniform grid
$t_n = n \, \Delta t$. -/
noncomputable def rk4HybridTrajectory {m₁ m₂ : ℕ} (sys : HybridEpidemicSystem m₁ m₂)
    (f : ℝ → ℝ) (dt : ℝ) (x₀ : HybridState m₁ m₂) : ℕ → HybridState m₁ m₂ :=
  rk4Trajectory (fun s z ↦ sys.g z (f s)) dt 0 x₀

section DiscreteLoss

variable {E : Type*} [NormedAddCommGroup E]

/-- Discrete MSE + bifurcation loss functional (`arXiv:2203.05018v1`, Equation
`\eqref{eq:descrete}`, line 226):
$$L_{\theta,\mathrm{disc}} = \frac{1}{M} \sum_{i=1}^M \|y_{i,\theta} - D_i\|^2 +
\alpha \max(1 - R_0(f_\theta), 0).$$ -/
noncomputable def discreteBifurcationLoss (M : ℕ) (y D : ℕ → E)
    (R₀ : (ℝ → ℝ) → ℝ) (α : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 M, ‖y i - D i‖ ^ 2) / (M : ℝ) + bifurcationPenalty R₀ α f

/-- Nonnegativity of `discreteBifurcationLoss` when `0 ≤ α`. -/
theorem discreteBifurcationLoss_nonneg (M : ℕ) (y D : ℕ → E)
    (R₀ : (ℝ → ℝ) → ℝ) {α : ℝ} (hα : 0 ≤ α) (f : ℝ → ℝ) :
    0 ≤ discreteBifurcationLoss M y D R₀ α f := by
  unfold discreteBifurcationLoss
  rw [bifurcationPenalty_def]
  refine add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M)) ?_
  exact mul_nonneg hα (le_max_right _ _)

/-- When $R_0(f) \ge 1$, `discreteBifurcationLoss` reduces to the discrete mean-squared error. -/
theorem discreteBifurcationLoss_eq_mse_of_one_le (M : ℕ) (y D : ℕ → E)
    (R₀ : (ℝ → ℝ) → ℝ) (α : ℝ) {f : ℝ → ℝ} (hR : 1 ≤ R₀ f) :
    discreteBifurcationLoss M y D R₀ α f =
      (∑ i ∈ Finset.Icc 1 M, ‖y i - D i‖ ^ 2) / (M : ℝ) := by
  simp [discreteBifurcationLoss, bifurcationPenalty_eq_zero_of_one_le hR]

end DiscreteLoss

end NumericalMethods

/-! ### Section 5: Concrete SIS and SIR Epidemic Models -/

section ConcreteEpidemicModels

/-- Positive demographic and recovery parameters $(\lambda, \gamma, d)$ for the SIS model
(`\eqref{eq:SIS}`, line 269). -/
structure SISParams where
  /-- Constant recruitment / birth rate $\lambda > 0$. -/
  lam : ℝ
  /-- Recovery rate $\gamma > 0$. -/
  gamma : ℝ
  /-- Natural death rate $d > 0$. -/
  d : ℝ
  /-- Positivity of birth rate $\lambda$. -/
  hlam : 0 < lam
  /-- Positivity of recovery rate $\gamma$. -/
  hgamma : 0 < gamma
  /-- Positivity of death rate $d$. -/
  hd : 0 < d

/-- Vector field of the SIS model with demography (`arXiv:2203.05018v1`, Equation `\eqref{eq:SIS}`):
$$S' = \lambda - \beta S I + \gamma I - d S, \qquad I' = \beta S I - \gamma I - d I.$$ -/
def sisVectorField (p : SISParams) (S I β : ℝ) : ℝ × ℝ :=
  (p.lam - β * S * I + p.gamma * I - p.d * S, β * S * I - p.gamma * I - p.d * I)

/-- Disease-free susceptible equilibrium $S^* = \lambda / d > 0$ of the SIS model. -/
noncomputable def sisDfeSusceptible (p : SISParams) : ℝ := p.lam / p.d

lemma sisDfeSusceptible_pos (p : SISParams) : 0 < sisDfeSusceptible p :=
  div_pos p.hlam p.hd

/-- **Conditions (C4) and (C5) for the SIS model**: $(S^*, 0) = (\lambda/d, 0)$ is the unique
disease-free equilibrium for every $\beta \in \mathbb{R}$. -/
theorem sis_dfe_equilibrium (p : SISParams) (S β : ℝ) :
    sisVectorField p S 0 β = (0, 0) ↔ S = sisDfeSusceptible p := by
  simp only [sisVectorField, sisDfeSusceptible, mul_zero, sub_zero, add_zero,
    Prod.mk.injEq, and_true, sub_eq_zero]
  constructor
  · intro h
    rw [eq_div_iff p.hd.ne']
    linarith
  · rintro rfl
    rw [mul_div_cancel₀ p.lam p.hd.ne']

/-- **Condition (C3) for the SIS model**: whenever $S > 0$ and $I > 0$, the infected rate
$\beta \mapsto \beta S I - \gamma I - d I$ is strictly injective in $\beta$. -/
theorem sis_infected_injective (p : SISParams) {S I : ℝ} (hS : 0 < S) (hI : 0 < I) :
    Function.Injective (fun β : ℝ ↦ (sisVectorField p S I β).2) := by
  intro β₁ β₂ heq
  simp only [sisVectorField] at heq
  have hmul : (β₁ - β₂) * (S * I) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hsub | hSI
  · exact sub_eq_zero.mp hsub
  · exact absurd hSI (mul_pos hS hI).ne'

/-- Discrete quadrature reproduction number
$R_0 = \frac{\sum_{i=1}^M \beta_\theta(i \Delta t)}{M(\gamma + d)}$
used in the SIS experiments (`arXiv:2203.05018v1`, line 279). -/
noncomputable def sisDiscreteR0 (p : SISParams) (M : ℕ) (dt : ℝ) (βθ : ℝ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 M, βθ ((i : ℝ) * dt)) / ((M : ℝ) * (p.gamma + p.d))

lemma sisDiscreteR0_pos (p : SISParams) {M : ℕ} (hM : 0 < M) (dt : ℝ) {βθ : ℝ → ℝ}
    (hβ : ∀ t, 0 < βθ t) : 0 < sisDiscreteR0 p M dt βθ := by
  unfold sisDiscreteR0
  refine div_pos ?_ ?_
  · refine Finset.sum_pos (fun i _ ↦ hβ _) ?_
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hgd : 0 < p.gamma + p.d := add_pos p.hgamma p.hd
    positivity

/-- Continuous-time mean reproduction number $R_0 = \frac{\lambda \bar{\beta}}{d (\gamma + d)}$
of the demographic SIS model. -/
noncomputable def sisMeanR0 (p : SISParams) (βMean : ℝ) : ℝ :=
  p.lam * βMean / (p.d * (p.gamma + p.d))

lemma sisMeanR0_pos (p : SISParams) {βMean : ℝ} (hβ : 0 < βMean) : 0 < sisMeanR0 p βMean := by
  unfold sisMeanR0
  have hnum : 0 < p.lam * βMean := mul_pos p.hlam hβ
  have hden : 0 < p.d * (p.gamma + p.d) := mul_pos p.hd (add_pos p.hgamma p.hd)
  positivity

/-- Simple periodic infection function $\beta_1(t) = 0.5 (\cos(t / 11) + 1)$
(`arXiv:2203.05018v1`, Section 5, line 277). -/
noncomputable def betaSimple (t : ℝ) : ℝ :=
  0.5 * (Real.cos (t / 11) + 1)

theorem betaSimple_nonneg (t : ℝ) : 0 ≤ betaSimple t := by
  unfold betaSimple
  have hcos : -1 ≤ Real.cos (t / 11) := Real.neg_one_le_cos _
  linarith

theorem betaSimple_le_one (t : ℝ) : betaSimple t ≤ 1 := by
  unfold betaSimple
  have hcos : Real.cos (t / 11) ≤ 1 := Real.cos_le_one _
  linarith

theorem continuous_betaSimple : Continuous betaSimple := by
  unfold betaSimple
  fun_prop

/-- Complex periodic infection function
$\beta_2(t) = 0.125 (-\cos(t/11) - \sin(t/11) - 2.5\cos(2t/11) + 0.5\sin(2t/11)) + 0.5$
(`arXiv:2203.05018v1`, Section 5, line 279). -/
noncomputable def betaComplex (t : ℝ) : ℝ :=
  0.125 * (-Real.cos (t / 11) - Real.sin (t / 11) - 2.5 * Real.cos (2 * t / 11) +
    0.5 * Real.sin (2 * t / 11)) + 0.5

theorem continuous_betaComplex : Continuous betaComplex := by
  unfold betaComplex
  fun_prop

/-- Holling-type saturated incidence function $\beta(u) = \frac{0.2 u}{u + 20}$ used in the third
and fourth experiments (`arXiv:2203.05018v1`, Section 5, line 330). -/
noncomputable def hollingIncidence (u : ℝ) : ℝ :=
  0.2 * u / (u + 20)

theorem hollingIncidence_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ hollingIncidence u := by
  unfold hollingIncidence
  positivity

theorem hollingIncidence_lt {u : ℝ} (hu : 0 ≤ u) : hollingIncidence u < 0.2 := by
  unfold hollingIncidence
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Vector field of the SIR model with susceptible-dependent incidence $\beta(S) I$
(`arXiv:2203.05018v1`, Equation `\eqref{eq:SIRS}`, line 311):
$S' = -y I$, $I' = y I - \gamma I$, $R' = \gamma I$. -/
def sirSVectorField (gamma _S I _R y : ℝ) : ℝ × ℝ × ℝ :=
  (-y * I, y * I - gamma * I, gamma * I)

/-- Total population conservation $S' + I' + R' = 0$ for `\eqref{eq:SIRS}`. -/
theorem sirS_mass_conservation (gamma S I R y : ℝ) :
    (sirSVectorField gamma S I R y).1 + (sirSVectorField gamma S I R y).2.1 +
      (sirSVectorField gamma S I R y).2.2 = 0 := by
  simp only [sirSVectorField]
  ring

/-- Condition (C3) for `\eqref{eq:SIRS}`: when $I \neq 0$, $y \mapsto y I - \gamma I$
is injective. -/
theorem sirS_infected_injective (gamma _S _R : ℝ) {I : ℝ} (hI : I ≠ 0) :
    Function.Injective (fun y : ℝ ↦ (sirSVectorField gamma _S I _R y).2.1) := by
  intro y₁ y₂ heq
  simp only [sirSVectorField] at heq
  have hmul : (y₁ - y₂) * I = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hsub | hI0
  · exact sub_eq_zero.mp hsub
  · exact absurd hI0 hI

/-- Basic reproduction number $R_0 = \beta_\theta(S_0) / \gamma$ for `\eqref{eq:SIRS}`
(`arXiv:2203.05018v1`, line 330). -/
noncomputable def sirSR0 (gamma S₀ : ℝ) (βθ : ℝ → ℝ) : ℝ :=
  βθ S₀ / gamma

/-- Vector field of the SIR model with infected-dependent incidence $\beta(I) S$
(`arXiv:2203.05018v1`, Equation `\eqref{eq:SIRI}`, line 321):
$S' = -y S$, $I' = y S - \gamma I$, $R' = \gamma I$. -/
def sirIVectorField (gamma S I _R y : ℝ) : ℝ × ℝ × ℝ :=
  (-y * S, y * S - gamma * I, gamma * I)

/-- Total population conservation $S' + I' + R' = 0$ for `\eqref{eq:SIRI}`. -/
theorem sirI_mass_conservation (gamma S I R y : ℝ) :
    (sirIVectorField gamma S I R y).1 + (sirIVectorField gamma S I R y).2.1 +
      (sirIVectorField gamma S I R y).2.2 = 0 := by
  simp only [sirIVectorField]
  ring

/-- Basic reproduction number $R_0 = \frac{10 (\beta_\theta(0.1) - \beta_\theta(0)) S_0}{\gamma}$
for `\eqref{eq:SIRI}` (`arXiv:2203.05018v1`, line 330). -/
noncomputable def sirIR0 (gamma S₀ : ℝ) (βθ : ℝ → ℝ) : ℝ :=
  10 * (βθ 0.1 - βθ 0) * S₀ / gamma

end ConcreteEpidemicModels

/-! ### Section 6: Normalized SIR Model and Intended-Domain Non-Vacuity Witness -/

section NormalizedSIRAndNonVacuity

/-- Vector field of the normalized SIR model (`arXiv:2203.05018v1`, Equation `\eqref{eq:6.2}`,
line 359):
$$s' = -\beta_M s i, \qquad i' = \beta_M s i - (\gamma + d) i.$$ -/
def normSirVectorField (gamma d s i βM : ℝ) : ℝ × ℝ :=
  (-βM * s * i, βM * s * i - (gamma + d) * i)

/-- **Rescaling equivalence for `\eqref{eq:6.2}`**: under $\hat{S} = M s$, $I = M i$, and
$\beta_M = M \beta$ ($M > 0$), the unnormalized $(\hat{S}, I)$ vector field equals $M$ times
the normalized $(s, i)$ vector field. -/
theorem normSir_rescaling_equiv (gamma d M s i β : ℝ) :
    (-β * (M * s) * (M * i), β * (M * s) * (M * i) - (gamma + d) * (M * i)) =
      (M * (normSirVectorField gamma d s i (M * β)).1,
       M * (normSirVectorField gamma d s i (M * β)).2) := by
  simp only [normSirVectorField]
  ext <;> ring

/-- **Dissipation of total normalized mass $s + i$**: when $0 \le \gamma + d$ and $0 \le i$,
the sum of derivatives $s' + i' = -(\gamma + d) i$ is nonpositive. -/
theorem normSir_sum_deriv_nonpos {gamma d s i βM : ℝ} (hgd : 0 ≤ gamma + d) (hi : 0 ≤ i) :
    (normSirVectorField gamma d s i βM).1 + (normSirVectorField gamma d s i βM).2 ≤ 0 := by
  simp only [normSirVectorField]
  have heq : -βM * s * i + (βM * s * i - (gamma + d) * i) = -((gamma + d) * i) := by ring
  rw [heq, neg_nonpos]
  exact mul_nonneg hgd hi

/-- Smoothly saturated scalar clamp $\phi(z) = z / (1 + |z|)$, which is $1$-Lipschitz, bounded by
$1$ on all of $\mathbb{R}$, and vanishes only at $z = 0$. -/
noncomputable def satUnit (z : ℝ) : ℝ := z / (1 + |z|)

lemma abs_satUnit_le_one (z : ℝ) : |satUnit z| ≤ 1 := by
  unfold satUnit
  have hden : 0 < 1 + |z| := by linarith [abs_nonneg z]
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  linarith

lemma satUnit_eq_zero_iff (z : ℝ) : satUnit z = 0 ↔ z = 0 := by
  unfold satUnit
  have hden : 1 + |z| ≠ 0 := by positivity
  simp [hden]

lemma abs_satUnit_sub_le (z₁ z₂ : ℝ) : |satUnit z₁ - satUnit z₂| ≤ |z₁ - z₂| := by
  unfold satUnit
  have hd₁ : 0 < 1 + |z₁| := by positivity
  have hd₂ : 0 < 1 + |z₂| := by positivity
  have hdiff : z₁ / (1 + |z₁|) - z₂ / (1 + |z₂|) =
      ((z₁ - z₂) + (z₁ * |z₂| - z₂ * |z₁|)) / ((1 + |z₁|) * (1 + |z₂|)) := by
    field_simp [hd₁.ne', hd₂.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hd₁ hd₂), div_le_iff₀ (mul_pos hd₁ hd₂)]
  have hcross : abs (z₁ * |z₂| - z₂ * |z₁|) ≤ |z₁ - z₂| * (|z₁| + |z₂| + |z₁| * |z₂|) := by
    rcases le_total 0 z₁ with hz₁ | hz₁ <;> rcases le_total 0 z₂ with hz₂ | hz₂
    · rw [abs_of_nonneg hz₁, abs_of_nonneg hz₂]
      have heq : z₁ * z₂ - z₂ * z₁ = 0 := by ring
      rw [heq, abs_zero]
      positivity
    · have h1 : |z₁| = z₁ := abs_of_nonneg hz₁
      have h2 : |z₂| = -z₂ := abs_of_nonpos hz₂
      have h12 : |z₁ - z₂| = z₁ - z₂ := abs_of_nonneg (by linarith)
      have hcr : abs (z₁ * |z₂| - z₂ * |z₁|) = 2 * z₁ * (-z₂) := by
        rw [h1, h2]
        have heq : z₁ * -z₂ - z₂ * z₁ = 2 * z₁ * (-z₂) := by ring
        rw [heq]
        exact abs_of_nonneg (by nlinarith)
      rw [hcr, h1, h2, h12]
      have hexp : (z₁ - z₂) * (z₁ + -z₂ + z₁ * -z₂) - 2 * z₁ * -z₂ =
          z₁ * z₁ + (-z₂) * (-z₂) + (z₁ - z₂) * z₁ * (-z₂) := by ring
      have hpos_exp : 0 ≤ z₁ * z₁ + (-z₂) * (-z₂) + (z₁ - z₂) * z₁ * (-z₂) := by nlinarith
      linarith
    · have h1 : |z₁| = -z₁ := abs_of_nonpos hz₁
      have h2 : |z₂| = z₂ := abs_of_nonneg hz₂
      have h12 : |z₁ - z₂| = z₂ - z₁ := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have hcr : abs (z₁ * |z₂| - z₂ * |z₁|) = 2 * (-z₁) * z₂ := by
        rw [h1, h2]
        have heq : z₁ * z₂ - z₂ * -z₁ = -(2 * (-z₁) * z₂) := by ring
        rw [heq, abs_neg]
        exact abs_of_nonneg (by nlinarith)
      rw [hcr, h1, h2, h12]
      have hexp : (z₂ - z₁) * (-z₁ + z₂ + -z₁ * z₂) - 2 * -z₁ * z₂ =
          (-z₁) * (-z₁) + z₂ * z₂ + (z₂ - z₁) * (-z₁) * z₂ := by ring
      have hpos_exp : 0 ≤ (-z₁) * (-z₁) + z₂ * z₂ + (z₂ - z₁) * (-z₁) * z₂ := by nlinarith
      linarith
    · rw [abs_of_nonpos hz₁, abs_of_nonpos hz₂]
      have heq : z₁ * -z₂ - z₂ * -z₁ = 0 := by ring
      rw [heq, abs_zero]
      have hneg1 : 0 ≤ -z₁ := by linarith
      have hneg2 : 0 ≤ -z₂ := by linarith
      positivity
  calc
    abs ((z₁ - z₂) + (z₁ * |z₂| - z₂ * |z₁|))
      ≤ |z₁ - z₂| + abs (z₁ * |z₂| - z₂ * |z₁|) := abs_add_le _ _
    _ ≤ |z₁ - z₂| + |z₁ - z₂| * (|z₁| + |z₂| + |z₁| * |z₂|) := by linarith
    _ = |z₁ - z₂| * ((1 + |z₁|) * (1 + |z₂|)) := by ring

/-- Nontrivial nonlinear hybrid epidemic system on $\mathbb{R}^1 \times \mathbb{R}^1$:
$g_S((S, I), y) = 1 - S$ and $g_I((S, I), y) = (\arctan y - 3) \frac{I}{1 + |I|}$,
constructed to demonstrate joint satisfiability of Conditions (C1)–(C6) and `InfectedDecoupled`.
-/
noncomputable def saturatedWitnessSys : HybridEpidemicSystem 1 1 where
  gS x _ := WithLp.toLp 2 fun _ ↦ 1 - x.1.ofLp 0
  gI x y := WithLp.toLp 2 fun _ ↦ (Real.arctan y - 3) * satUnit (x.2.ofLp 0)

/-- The witness system satisfies `InfectedDecoupled` (`gI` depends only on `x_I` and `y`). -/
theorem saturatedWitnessSys_infectedDecoupled : InfectedDecoupled saturatedWitnessSys :=
  fun _ _ _ _ ↦ rfl

private lemma abs_arctan_le_pi_div_two (y : ℝ) : |Real.arctan y| ≤ Real.pi / 2 :=
  abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan y).le, (Real.arctan_lt_pi_div_two y).le⟩

private lemma norm_eucl1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma ofLp_sub0 (u v : EuclideanSpace ℝ (Fin 1)) :
    (u - v).ofLp 0 = u.ofLp 0 - v.ofLp 0 := rfl

/-- **Intended-domain non-vacuity witness**: `saturatedWitnessSys` satisfies all six structural
conditions (C1)–(C6) (`HybridEpidemicConditions`) with unique positive disease-free equilibrium
$S^* = (1)$ and subcritical reproduction functional
$R_0(f) = \frac{3 + \arctan(f(0))}{3 + \pi / 2} \in (0, 1)$. -/
noncomputable def saturatedWitnessConditions : HybridEpidemicConditions saturatedWitnessSys where
  L₁ := 5
  L₂ := 1
  hC1 := by
    refine ⟨by norm_num, fun y x₁ x₂ ↦ ?_⟩
    rw [Prod.norm_def]
    simp only [saturatedWitnessSys, HybridEpidemicSystem.g_def, Prod.fst_sub, Prod.snd_sub,
      norm_eucl1, ofLp_sub0]
    refine max_le ?_ ?_
    · have hS : |(1 - x₁.1.ofLp 0) - (1 - x₂.1.ofLp 0)| = |x₁.1.ofLp 0 - x₂.1.ofLp 0| := by
        rw [show (1 - x₁.1.ofLp 0) - (1 - x₂.1.ofLp 0) = -(x₁.1.ofLp 0 - x₂.1.ofLp 0) by ring,
          abs_neg]
      rw [hS]
      have h1 : |x₁.1.ofLp 0 - x₂.1.ofLp 0| ≤ ‖x₁ - x₂‖ := by
        calc
          |x₁.1.ofLp 0 - x₂.1.ofLp 0| = ‖x₁.1 - x₂.1‖ := by
            simp [norm_eucl1]
          _ ≤ ‖x₁ - x₂‖ := norm_fst_le (x₁ - x₂)
      linarith [norm_nonneg (x₁ - x₂)]
    · have hfac : |(Real.arctan y - 3) * satUnit (x₁.2.ofLp 0) -
          (Real.arctan y - 3) * satUnit (x₂.2.ofLp 0)| ≤ 5 * |x₁.2.ofLp 0 - x₂.2.ofLp 0| := by
        rw [← mul_sub, abs_mul]
        have harc : |Real.arctan y - 3| ≤ 5 := by
          have hb := abs_arctan_le_pi_div_two y
          have hpi : Real.pi ≤ 4 := Real.pi_le_four
          rw [abs_le] at hb ⊢
          constructor <;> linarith
        exact mul_le_mul harc (abs_satUnit_sub_le _ _) (abs_nonneg _) (by norm_num)
      have h2 : |x₁.2.ofLp 0 - x₂.2.ofLp 0| ≤ ‖x₁ - x₂‖ := by
        calc
          |x₁.2.ofLp 0 - x₂.2.ofLp 0| = ‖x₁.2 - x₂.2‖ := by
            simp [norm_eucl1]
          _ ≤ ‖x₁ - x₂‖ := norm_snd_le (x₁ - x₂)
      linarith
  hC2 := by
    refine ⟨zero_lt_one, fun x y₁ y₂ ↦ ?_⟩
    rw [Prod.norm_def]
    simp only [saturatedWitnessSys, HybridEpidemicSystem.g_def, Prod.fst_sub, Prod.snd_sub,
      norm_eucl1, ofLp_sub0, sub_self, one_mul]
    refine max_le ?_ ?_
    · simp
    · rw [← sub_mul, sub_sub_sub_cancel_right, abs_mul]
      have harc : |Real.arctan y₁ - Real.arctan y₂| ≤ |y₁ - y₂| := by
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.arctan) (f' := fun y ↦ 1 / (1 + y ^ 2))
          (fun y _ ↦ (Real.hasDerivAt_arctan y).hasDerivWithinAt)
          (fun y _ ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
            exact div_le_one_of_le₀ (by linarith [sq_nonneg y]) (by positivity))
          convex_univ (mem_univ y₂) (mem_univ y₁)
        simpa [Real.norm_eq_abs] using hmvt
      calc
        |Real.arctan y₁ - Real.arctan y₂| * |satUnit (x.2.ofLp 0)|
          ≤ |y₁ - y₂| * 1 := mul_le_mul harc (abs_satUnit_le_one _) (abs_nonneg _) (abs_nonneg _)
        _ = |y₁ - y₂| := mul_one _
  hC3 := by
    intro x hx y₁ y₂ hne
    have hx0 : x.2.ofLp 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      exact h0
    have hsat : satUnit (x.2.ofLp 0) ≠ 0 := fun hs ↦ hx0 ((satUnit_eq_zero_iff _).mp hs)
    simp only [saturatedWitnessSys, norm_eucl1, ofLp_sub0, ← sub_mul, abs_mul, mul_pos_iff]
    left
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr ?_), abs_pos.mpr hsat⟩
    exact fun heq ↦ hne (Real.arctan_injective (sub_left_inj.mp heq))
  SStar := WithLp.toLp 2 fun _ ↦ 1
  hC4 := by
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ ?_, fun S _ hS ↦ ?_⟩
    · ext i
      fin_cases i
      simp [saturatedWitnessSys]
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hS 0)
      simp only [saturatedWitnessSys, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero] at h0
      ext i
      fin_cases i
      exact h0.symm
  hC5 := fun _ _ ↦ by
    ext i
    fin_cases i
    simp [saturatedWitnessSys, satUnit]
  hC6 := {
    R₀ := fun f ↦ (3 + Real.arctan (f 0)) / (3 + Real.pi / 2)
    R₀_pos := fun f _ ↦ by
      have hb := abs_arctan_le_pi_div_two (f 0)
      rw [abs_le] at hb
      have hpi : Real.pi ≤ 4 := Real.pi_le_four
      refine div_pos (by linarith) (by linarith)
    stable_of_lt_one := fun f _ _ ε hε ↦ by
      refine ⟨ε / (2 * Real.exp (5 * 1) + 1), div_pos hε (by positivity),
        fun x₀ hx₀ T hT x hx t ht ↦ ?_⟩
      have hV_deriv : ∀ s ∈ Ioo 0 T,
          HasDerivAt (fun r ↦ (x r).1.ofLp 0 - 1) (-((x s).1.ofLp 0 - 1)) s ∧
          HasDerivAt (fun r ↦ (x r).2.ofLp 0)
            ((Real.arctan (f s) - 3) * satUnit ((x s).2.ofLp 0)) s := by
        intro s hs
        have hds := hx.2.2.2 s hs
        refine ⟨?_, ?_⟩
        · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt s
            hds.fst
          simpa [saturatedWitnessSys] using h1.sub_const (1 : ℝ)
        · have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt s
            hds.snd
          exact h2
      let V : ℝ → ℝ := fun r ↦ ((x r).1.ofLp 0 - 1) ^ 2 + ((x r).2.ofLp 0) ^ 2
      have hV_cont : ContinuousOn V (Icc 0 T) := by
        have hc1 : ContinuousOn (fun r ↦ (x r).1.ofLp 0 - 1) (Icc 0 T) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
            (continuous_fst.comp_continuousOn hx.1)).sub continuousOn_const
        have hc2 : ContinuousOn (fun r ↦ (x r).2.ofLp 0) (Icc 0 T) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
            (continuous_snd.comp_continuousOn hx.1)
        exact (hc1.pow 2).add (hc2.pow 2)
      have hV_anti : AntitoneOn V (Icc 0 T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hV_cont ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs
          have hd := ((hV_deriv s hs).1.pow 2).add ((hV_deriv s hs).2.pow 2)
          exact hd.differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hd : HasDerivAt (fun r ↦ ((x r).1.ofLp 0 - 1) ^ 2 + (x r).2.ofLp 0 ^ 2)
              (2 * ((x s).1.ofLp 0 - 1) ^ (2 - 1) * -((x s).1.ofLp 0 - 1) +
                2 * (x s).2.ofLp 0 ^ (2 - 1) *
                  ((Real.arctan (f s) - 3) * satUnit ((x s).2.ofLp 0))) s :=
            ((hV_deriv s hs).1.pow 2).add ((hV_deriv s hs).2.pow 2)
          norm_num at hd
          rw [hd.deriv]
          have harc : Real.arctan (f s) - 3 ≤ 0 := by
            have hb := abs_arctan_le_pi_div_two (f s)
            rw [abs_le] at hb
            have hpi : Real.pi ≤ 4 := Real.pi_le_four
            linarith
          have hterm1 : 2 * ((x s).1.ofLp 0 - 1) * (1 - (x s).1.ofLp 0) ≤ 0 := by
            nlinarith [sq_nonneg ((x s).1.ofLp 0 - 1)]
          have hterm2 :
              2 * (x s).2.ofLp 0 * ((Real.arctan (f s) - 3) * satUnit ((x s).2.ofLp 0)) ≤ 0 := by
            have hsq : 0 ≤ ((x s).2.ofLp 0) ^ 2 / (1 + |(x s).2.ofLp 0|) := by positivity
            have heq :
                2 * (x s).2.ofLp 0 * ((Real.arctan (f s) - 3) * satUnit ((x s).2.ofLp 0)) =
                  2 * (Real.arctan (f s) - 3) *
                    (((x s).2.ofLp 0) ^ 2 / (1 + |(x s).2.ofLp 0|)) := by
              unfold satUnit; ring
            rw [heq]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hsq
          linarith
      have hVt : V t ≤ V 0 := hV_anti ⟨le_rfl, hT.le⟩ ht ht.1
      let xDfe : HybridState 1 1 := HybridEpidemicSystem.dfe (WithLp.toLp 2 fun _ ↦ 1)
      have hnorm_sq : ‖x t - xDfe‖ ^ 2 ≤ V t := by
        rw [Prod.norm_def]
        simp only [V, xDfe, HybridEpidemicSystem.dfe_def, Prod.fst_sub, Prod.snd_sub,
          norm_eucl1, ofLp_sub0, sub_zero]
        have hmax : (max |(x t).1.ofLp 0 - 1| |(x t).2.ofLp 0|) ^ 2 =
            max (|(x t).1.ofLp 0 - 1| ^ 2) (|(x t).2.ofLp 0| ^ 2) := by
          rcases le_total |(x t).1.ofLp 0 - 1| |(x t).2.ofLp 0| with hle | hle
          · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) hle 2)]
          · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (abs_nonneg _) hle 2)]
        rw [hmax, sq_abs, sq_abs]
        exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
      have hV0_le : V 0 ≤ 2 * ‖x₀ - xDfe‖ ^ 2 := by
        dsimp only [V]
        rw [hx.2.1, Prod.norm_def]
        simp only [xDfe, HybridEpidemicSystem.dfe_def, Prod.fst_sub, Prod.snd_sub,
          norm_eucl1, ofLp_sub0, sub_zero]
        have hc1 : |(x₀.1.ofLp 0 - 1)| ≤ max |(x₀.1.ofLp 0 - 1)| |(x₀.2.ofLp 0)| :=
          le_max_left _ _
        have hc2 : |(x₀.2.ofLp 0)| ≤ max |(x₀.1.ofLp 0 - 1)| |(x₀.2.ofLp 0)| :=
          le_max_right _ _
        nlinarith [sq_abs (x₀.1.ofLp 0 - 1), sq_abs (x₀.2.ofLp 0),
          abs_nonneg (x₀.1.ofLp 0 - 1), abs_nonneg (x₀.2.ofLp 0)]
      have hchain : ‖x t - xDfe‖ ^ 2 ≤ 2 * ‖x₀ - xDfe‖ ^ 2 :=
        hnorm_sq.trans (hVt.trans hV0_le)
      have hnorm_le : ‖x t - xDfe‖ ≤ 2 * ‖x₀ - xDfe‖ := by
        have hsq_le : ‖x t - xDfe‖ ^ 2 ≤ (2 * ‖x₀ - xDfe‖) ^ 2 := by
          nlinarith [norm_nonneg (x₀ - xDfe)]
        nlinarith [norm_nonneg (x t - xDfe), norm_nonneg (x₀ - xDfe)]
      have hδ_lt : 2 * ‖x₀ - xDfe‖ < ε := by
        have hpos_d : (0 : ℝ) < 2 * Real.exp (5 * 1) + 1 := by positivity
        have h2le : (2 : ℝ) ≤ 2 * Real.exp (5 * 1) + 1 := by
          have hexp1 : 1 ≤ Real.exp (5 * 1) := Real.one_le_exp (by norm_num)
          linarith
        calc
          2 * ‖x₀ - xDfe‖ ≤ (2 * Real.exp (5 * 1) + 1) * ‖x₀ - xDfe‖ :=
            mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
          _ < (2 * Real.exp (5 * 1) + 1) * (ε / (2 * Real.exp (5 * 1) + 1)) :=
            mul_lt_mul_of_pos_left hx₀ hpos_d
          _ = ε := mul_div_cancel₀ ε hpos_d.ne'
      exact hnorm_le.trans_lt hδ_lt
    unstable_of_gt_one := fun f _ hgt ↦ by
      exfalso
      have hb := abs_arctan_le_pi_div_two (f 0)
      rw [abs_le] at hb
      have hpi : 0 < 3 + Real.pi / 2 := by linarith [Real.pi_pos]
      rw [lt_div_iff₀ hpi] at hgt
      linarith
  }

/-- Joint non-vacuity theorem: there exists a nontrivial nonlinear hybrid epidemic system
satisfying all structural Conditions (C1)–(C6) and `InfectedDecoupled`. -/
theorem exists_nonvacuous_hybrid_system :
    ∃ sys : HybridEpidemicSystem 1 1,
      Nonempty (HybridEpidemicConditions sys) ∧ InfectedDecoupled sys :=
  ⟨saturatedWitnessSys, ⟨saturatedWitnessConditions⟩, saturatedWitnessSys_infectedDecoupled⟩

/-- Nontrivial nonlinear hybrid epidemic system on $\mathbb{R}^1 \times \mathbb{R}^1$ realizing
both subcritical ($R_0 < 1$) and supercritical ($R_0 > 1$) regimes:
$g_S((S, I), y) = 1 - S$ and $g_I((S, I), y) = (2 \arctan y - 1) \frac{I}{1 + |I|}$. -/
noncomputable def bifurcatingWitnessSys : HybridEpidemicSystem 1 1 where
  gS x _ := WithLp.toLp 2 fun _ ↦ 1 - x.1.ofLp 0
  gI x y := WithLp.toLp 2 fun _ ↦ (2 * Real.arctan y - 1) * satUnit (x.2.ofLp 0)

/-- `bifurcatingWitnessSys` satisfies `InfectedDecoupled`. -/
theorem bifurcatingWitnessSys_infectedDecoupled : InfectedDecoupled bifurcatingWitnessSys :=
  fun _ _ _ _ ↦ rfl

/-- Threshold reproduction functional `R₀` for `bifurcatingWitnessSys` that realizes `1 / 2 < 1`
in the subcritical regime (`∀ t ≥ 0, f t ≤ 0`), `2 > 1` in the uniformly supercritical regime
(`∃ c > 0, ∀ t ≥ 0, c ≤ 2 * arctan (f t) - 1`), and `1` on the transition boundary. -/
noncomputable def bifurcatingWitnessR0 (f : ℝ → ℝ) : ℝ := by
  classical
  exact if ∀ t : ℝ, 0 ≤ t → f t ≤ 0 then 1 / 2
    else if ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c ≤ 2 * Real.arctan (f t) - 1 then 2
    else 1

theorem bifurcatingWitnessR0_zero : bifurcatingWitnessR0 (fun _ ↦ 0) = 1 / 2 := by
  classical
  simp [bifurcatingWitnessR0]

theorem bifurcatingWitnessR0_one : bifurcatingWitnessR0 (fun _ ↦ 1) = 2 := by
  classical
  have h1 : ¬ ∀ t : ℝ, 0 ≤ t → (1 : ℝ) ≤ 0 := fun h ↦ by linarith [h 0 le_rfl]
  have hpi : 3 ≤ Real.pi := by
    have hsin := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 6)
    rw [Real.sin_pi_div_six] at hsin
    linarith
  have h2 : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c ≤ 2 * (Real.pi / 4) - 1 :=
    ⟨1 / 2, by norm_num, fun _ _ ↦ by linarith⟩
  simp [bifurcatingWitnessR0, h1, h2]

theorem bifurcatingWitnessR0_above_one_near_one {T : ℝ} (hT : 0 ≤ T) :
    ∃ η₁ > 0, ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ Icc 0 T, |f t - 1| < η₁) →
      1 ≤ bifurcatingWitnessR0 f := by
  refine ⟨1 / 2, by norm_num, fun f _ hclose ↦ ?_⟩
  have hf0 : ¬ ∀ t : ℝ, 0 ≤ t → f t ≤ 0 := by
    intro hle
    have h0 := hclose 0 ⟨le_rfl, hT⟩
    rw [abs_lt] at h0
    linarith [hle 0 le_rfl]
  classical
  simp only [bifurcatingWitnessR0, hf0, ↓reduceIte]
  split_ifs <;> norm_num

lemma bifurcatingWitness_hC1 : LipschitzInState bifurcatingWitnessSys 5 := by
  refine ⟨by norm_num, fun y x₁ x₂ ↦ ?_⟩
  rw [Prod.norm_def]
  simp only [bifurcatingWitnessSys, HybridEpidemicSystem.g_def, Prod.fst_sub, Prod.snd_sub,
    norm_eucl1, ofLp_sub0]
  refine max_le ?_ ?_
  · have hS : |(1 - x₁.1.ofLp 0) - (1 - x₂.1.ofLp 0)| = |x₁.1.ofLp 0 - x₂.1.ofLp 0| := by
      rw [show (1 - x₁.1.ofLp 0) - (1 - x₂.1.ofLp 0) = -(x₁.1.ofLp 0 - x₂.1.ofLp 0) by ring,
        abs_neg]
    rw [hS]
    have h1 : |x₁.1.ofLp 0 - x₂.1.ofLp 0| ≤ ‖x₁ - x₂‖ := by
      calc
        |x₁.1.ofLp 0 - x₂.1.ofLp 0| = ‖x₁.1 - x₂.1‖ := by simp [norm_eucl1]
        _ ≤ ‖x₁ - x₂‖ := norm_fst_le (x₁ - x₂)
    linarith [norm_nonneg (x₁ - x₂)]
  · have hfac : |(2 * Real.arctan y - 1) * satUnit (x₁.2.ofLp 0) -
        (2 * Real.arctan y - 1) * satUnit (x₂.2.ofLp 0)| ≤
        5 * |x₁.2.ofLp 0 - x₂.2.ofLp 0| := by
      rw [← mul_sub, abs_mul]
      have harc : |2 * Real.arctan y - 1| ≤ 5 := by
        have hb := abs_arctan_le_pi_div_two y
        have hpi : Real.pi ≤ 4 := Real.pi_le_four
        rw [abs_le] at hb ⊢
        constructor <;> linarith
      exact mul_le_mul harc (abs_satUnit_sub_le _ _) (abs_nonneg _) (by norm_num)
    have h2 : |x₁.2.ofLp 0 - x₂.2.ofLp 0| ≤ ‖x₁ - x₂‖ := by
      calc
        |x₁.2.ofLp 0 - x₂.2.ofLp 0| = ‖x₁.2 - x₂.2‖ := by simp [norm_eucl1]
        _ ≤ ‖x₁ - x₂‖ := norm_snd_le (x₁ - x₂)
    linarith

lemma bifurcatingWitness_hC2 : LipschitzInControl bifurcatingWitnessSys 2 := by
  refine ⟨by norm_num, fun x y₁ y₂ ↦ ?_⟩
  rw [Prod.norm_def]
  simp only [bifurcatingWitnessSys, HybridEpidemicSystem.g_def, Prod.fst_sub, Prod.snd_sub,
    norm_eucl1, ofLp_sub0, sub_self]
  refine max_le ?_ ?_
  · simp
  · have hdiff : (2 * Real.arctan y₁ - 1) * satUnit (x.2.ofLp 0) -
        (2 * Real.arctan y₂ - 1) * satUnit (x.2.ofLp 0) =
        2 * (Real.arctan y₁ - Real.arctan y₂) * satUnit (x.2.ofLp 0) := by ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have harc : |Real.arctan y₁ - Real.arctan y₂| ≤ |y₁ - y₂| := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.arctan) (f' := fun y ↦ 1 / (1 + y ^ 2))
        (fun y _ ↦ (Real.hasDerivAt_arctan y).hasDerivWithinAt)
        (fun y _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ (by linarith [sq_nonneg y]) (by positivity))
        convex_univ (mem_univ y₂) (mem_univ y₁)
      simpa [Real.norm_eq_abs] using hmvt
    calc
      2 * |Real.arctan y₁ - Real.arctan y₂| * |satUnit (x.2.ofLp 0)|
        ≤ 2 * |y₁ - y₂| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left harc (by norm_num))
            (abs_satUnit_le_one _) (abs_nonneg _) (by positivity)
      _ = 2 * |y₁ - y₂| := mul_one _

/-- **Bifurcating non-vacuity witness**: `bifurcatingWitnessSys` satisfies all six structural
conditions (C1)–(C6) (`HybridEpidemicConditions`) with unique positive disease-free equilibrium
$S^* = (1)$, realizing both `R₀ < 1` (at `f = 0`) and `1 < R₀` (at `f = 1`, non-vacuously
witnessing `unstable_of_gt_one` and Theorem 2's supercritical hypothesis). -/
noncomputable def bifurcatingWitnessConditions :
    HybridEpidemicConditions bifurcatingWitnessSys where
  L₁ := 5
  L₂ := 2
  hC1 := bifurcatingWitness_hC1
  hC2 := bifurcatingWitness_hC2
  hC3 := by
    intro x hx y₁ y₂ hne
    have hx0 : x.2.ofLp 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      exact h0
    have hsat : satUnit (x.2.ofLp 0) ≠ 0 := fun hs ↦ hx0 ((satUnit_eq_zero_iff _).mp hs)
    simp only [bifurcatingWitnessSys, norm_eucl1, ofLp_sub0, ← sub_mul, abs_mul, mul_pos_iff]
    left
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr ?_), abs_pos.mpr hsat⟩
    intro heq
    exact hne (Real.arctan_injective (by linarith))
  SStar := WithLp.toLp 2 fun _ ↦ 1
  hC4 := by
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ ?_, fun S _ hS ↦ ?_⟩
    · ext i
      fin_cases i
      simp [bifurcatingWitnessSys]
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hS 0)
      simp only [bifurcatingWitnessSys, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero] at h0
      ext i
      fin_cases i
      exact h0.symm
  hC5 := fun _ _ ↦ by
    ext i
    fin_cases i
    simp [bifurcatingWitnessSys, satUnit]
  hC6 := {
    R₀ := bifurcatingWitnessR0
    R₀_pos := fun f _ ↦ by
      classical
      dsimp only [bifurcatingWitnessR0]
      split_ifs <;> norm_num
    stable_of_lt_one := fun f _ hlt ε hε ↦ by
      have hf_le : ∀ t : ℝ, 0 ≤ t → f t ≤ 0 := by
        classical
        by_contra hnot
        simp only [bifurcatingWitnessR0, hnot, ↓reduceIte] at hlt
        split_ifs at hlt <;> norm_num at hlt
      refine ⟨ε / (2 * Real.exp (5 * 1) + 1), div_pos hε (by positivity),
        fun x₀ hx₀ T hT x hx t ht ↦ ?_⟩
      have hV_deriv : ∀ s ∈ Ioo 0 T,
          HasDerivAt (fun r ↦ (x r).1.ofLp 0 - 1) (-((x s).1.ofLp 0 - 1)) s ∧
          HasDerivAt (fun r ↦ (x r).2.ofLp 0)
            ((2 * Real.arctan (f s) - 1) * satUnit ((x s).2.ofLp 0)) s := by
        intro s hs
        have hds := hx.2.2.2 s hs
        refine ⟨?_, ?_⟩
        · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt s
            hds.fst
          simpa [bifurcatingWitnessSys] using h1.sub_const (1 : ℝ)
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt s hds.snd
      let V : ℝ → ℝ := fun r ↦ ((x r).1.ofLp 0 - 1) ^ 2 + ((x r).2.ofLp 0) ^ 2
      have hV_cont : ContinuousOn V (Icc 0 T) := by
        have hc1 : ContinuousOn (fun r ↦ (x r).1.ofLp 0 - 1) (Icc 0 T) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
            (continuous_fst.comp_continuousOn hx.1)).sub continuousOn_const
        have hc2 : ContinuousOn (fun r ↦ (x r).2.ofLp 0) (Icc 0 T) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
            (continuous_snd.comp_continuousOn hx.1)
        exact (hc1.pow 2).add (hc2.pow 2)
      have hV_anti : AntitoneOn V (Icc 0 T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hV_cont ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs
          exact (((hV_deriv s hs).1.pow 2).add
            ((hV_deriv s hs).2.pow 2)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hd : HasDerivAt (fun r ↦ ((x r).1.ofLp 0 - 1) ^ 2 + (x r).2.ofLp 0 ^ 2)
              (2 * ((x s).1.ofLp 0 - 1) ^ (2 - 1) * -((x s).1.ofLp 0 - 1) +
                2 * (x s).2.ofLp 0 ^ (2 - 1) *
                  ((2 * Real.arctan (f s) - 1) * satUnit ((x s).2.ofLp 0))) s :=
            ((hV_deriv s hs).1.pow 2).add ((hV_deriv s hs).2.pow 2)
          norm_num at hd
          rw [hd.deriv]
          have harc : 2 * Real.arctan (f s) - 1 ≤ 0 := by
            have hle0 : Real.arctan (f s) ≤ 0 := by
              simpa [Real.arctan_zero] using Real.arctan_mono (hf_le s hs.1.le)
            linarith
          have hterm1 : 2 * ((x s).1.ofLp 0 - 1) * (1 - (x s).1.ofLp 0) ≤ 0 := by
            nlinarith [sq_nonneg ((x s).1.ofLp 0 - 1)]
          have hterm2 : 2 * (x s).2.ofLp 0 *
              ((2 * Real.arctan (f s) - 1) * satUnit ((x s).2.ofLp 0)) ≤ 0 := by
            have hsq : 0 ≤ ((x s).2.ofLp 0) ^ 2 / (1 + |(x s).2.ofLp 0|) := by positivity
            have heq : 2 * (x s).2.ofLp 0 *
                ((2 * Real.arctan (f s) - 1) * satUnit ((x s).2.ofLp 0)) =
                2 * (2 * Real.arctan (f s) - 1) *
                  (((x s).2.ofLp 0) ^ 2 / (1 + |(x s).2.ofLp 0|)) := by
              unfold satUnit; ring
            rw [heq]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hsq
          linarith
      have hVt : V t ≤ V 0 := hV_anti ⟨le_rfl, hT.le⟩ ht ht.1
      let xDfe : HybridState 1 1 := HybridEpidemicSystem.dfe (WithLp.toLp 2 fun _ ↦ 1)
      have hnorm_sq : ‖x t - xDfe‖ ^ 2 ≤ V t := by
        rw [Prod.norm_def]
        simp only [V, xDfe, HybridEpidemicSystem.dfe_def, Prod.fst_sub, Prod.snd_sub,
          norm_eucl1, ofLp_sub0, sub_zero]
        have hmax : (max |(x t).1.ofLp 0 - 1| |(x t).2.ofLp 0|) ^ 2 =
            max (|(x t).1.ofLp 0 - 1| ^ 2) (|(x t).2.ofLp 0| ^ 2) := by
          rcases le_total |(x t).1.ofLp 0 - 1| |(x t).2.ofLp 0| with hle | hle
          · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) hle 2)]
          · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (abs_nonneg _) hle 2)]
        rw [hmax, sq_abs, sq_abs]
        exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
      have hV0_le : V 0 ≤ 2 * ‖x₀ - xDfe‖ ^ 2 := by
        dsimp only [V]
        rw [hx.2.1, Prod.norm_def]
        simp only [xDfe, HybridEpidemicSystem.dfe_def, Prod.fst_sub, Prod.snd_sub,
          norm_eucl1, ofLp_sub0, sub_zero]
        have hc1 : |(x₀.1.ofLp 0 - 1)| ≤ max |(x₀.1.ofLp 0 - 1)| |(x₀.2.ofLp 0)| :=
          le_max_left _ _
        have hc2 : |(x₀.2.ofLp 0)| ≤ max |(x₀.1.ofLp 0 - 1)| |(x₀.2.ofLp 0)| :=
          le_max_right _ _
        nlinarith [sq_abs (x₀.1.ofLp 0 - 1), sq_abs (x₀.2.ofLp 0),
          abs_nonneg (x₀.1.ofLp 0 - 1), abs_nonneg (x₀.2.ofLp 0)]
      have hchain : ‖x t - xDfe‖ ^ 2 ≤ 2 * ‖x₀ - xDfe‖ ^ 2 :=
        hnorm_sq.trans (hVt.trans hV0_le)
      have hnorm_le : ‖x t - xDfe‖ ≤ 2 * ‖x₀ - xDfe‖ := by
        have hsq_le : ‖x t - xDfe‖ ^ 2 ≤ (2 * ‖x₀ - xDfe‖) ^ 2 := by
          nlinarith [norm_nonneg (x₀ - xDfe)]
        nlinarith [norm_nonneg (x t - xDfe), norm_nonneg (x₀ - xDfe)]
      have hδ_lt : 2 * ‖x₀ - xDfe‖ < ε := by
        have hpos_d : (0 : ℝ) < 2 * Real.exp (5 * 1) + 1 := by positivity
        have h2le : (2 : ℝ) ≤ 2 * Real.exp (5 * 1) + 1 := by
          have hexp1 : 1 ≤ Real.exp (5 * 1) := Real.one_le_exp (by norm_num)
          linarith
        calc
          2 * ‖x₀ - xDfe‖ ≤ (2 * Real.exp (5 * 1) + 1) * ‖x₀ - xDfe‖ :=
            mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
          _ < (2 * Real.exp (5 * 1) + 1) * (ε / (2 * Real.exp (5 * 1) + 1)) :=
            mul_lt_mul_of_pos_left hx₀ hpos_d
          _ = ε := mul_div_cancel₀ ε hpos_d.ne'
      exact hnorm_le.trans_lt hδ_lt
    unstable_of_gt_one := fun f hf hgt ↦ by
      have hpos_c : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c ≤ 2 * Real.arctan (f t) - 1 := by
        classical
        by_contra hnot
        dsimp only [bifurcatingWitnessR0] at hgt
        split_ifs at hgt <;> norm_num at hgt
      obtain ⟨c, hc_pos, hc_le⟩ := hpos_c
      refine ⟨1 / 2, by norm_num, fun δ hδ ↦ ?_⟩
      let i₀ : ℝ := min (δ / 2) (1 / 2)
      have hi₀_pos : 0 < i₀ := lt_min (half_pos hδ) (by norm_num)
      have hi₀_lt : i₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      let x₀ : HybridState 1 1 := (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ i₀)
      have hx₀_dist : ‖x₀ - HybridEpidemicSystem.dfe (WithLp.toLp 2 fun _ ↦ 1)‖ < δ := by
        rw [Prod.norm_def]
        simp [x₀, HybridEpidemicSystem.dfe_def, norm_eucl1, abs_of_pos hi₀_pos, hi₀_lt, hδ]
      let T : ℝ := (1 + i₀) / (c * i₀)
      have hT_pos : 0 < T := div_pos (by linarith) (mul_pos hc_pos hi₀_pos)
      obtain ⟨x, hx_sol, _⟩ :=
        existsUnique_hybridSol bifurcatingWitness_hC1 bifurcatingWitness_hC2 hT_pos.le x₀ hf
      let u : ℝ → ℝ := fun t ↦ (x t).2.ofLp 0
      have hu_cont : ContinuousOn u (Icc 0 T) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
          (continuous_snd.comp_continuousOn hx_sol.1)
      have hu_deriv : ∀ s ∈ Ioo 0 T,
          HasDerivAt u ((2 * Real.arctan (f s) - 1) * satUnit (u s)) s := by
        intro s hs
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt s
          (hx_sol.2.2.2 s hs).snd
      have hu0 : u 0 = i₀ := by simp [u, hx_sol.2.1, x₀]
      have hu_pos : ∀ t ∈ Icc 0 T, 0 < u t := by
        by_contra hneg
        push Not at hneg
        let S : Set ℝ := {t ∈ Icc 0 T | u t ≤ 0}
        have hS_ne : S.Nonempty := hneg
        have hS_closed : IsClosed S :=
          hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
        let t₁ : ℝ := sInf S
        have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have ht₁_pos : 0 < t₁ := by
          rcases eq_or_lt_of_le ht₁_mem.1.1 with h0 | hpos
          · exfalso
            have := ht₁_mem.2
            rw [← h0, hu0] at this
            linarith
          · exact hpos
        have hu_mono : MonotoneOn u (Icc 0 t₁) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
            (hu_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2)) ?_ ?_
          · intro s hs
            rw [interior_Icc] at hs
            exact (hu_deriv s
              ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩).differentiableAt.differentiableWithinAt
          · intro s hs
            rw [interior_Icc] at hs
            rw [(hu_deriv s ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩).deriv]
            have hs_not : s ∉ S := notMem_of_lt_csInf hs.2 hS_bdd
            have hs_pos_u : 0 < u s := by
              by_contra hle
              push Not at hle
              exact hs_not ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩, hle⟩
            have hsat_nn : 0 ≤ satUnit (u s) := by
              unfold satUnit
              exact div_nonneg hs_pos_u.le (by positivity)
            exact mul_nonneg (hc_pos.le.trans (hc_le s hs.1.le)) hsat_nn
        have hle0 : u 0 ≤ u t₁ := hu_mono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
        linarith [ht₁_mem.2]
      have hu_mono : MonotoneOn u (Icc 0 T) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hu_cont ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs
          exact (hu_deriv s hs).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hu_deriv s hs).deriv]
          have hsat_nn : 0 ≤ satUnit (u s) := by
            unfold satUnit
            exact div_nonneg (hu_pos s (Ioo_subset_Icc_self hs)).le (by positivity)
          exact mul_nonneg (hc_pos.le.trans (hc_le s hs.1.le)) hsat_nn
      have hu_ge : ∀ t ∈ Icc 0 T, i₀ ≤ u t := fun t ht ↦ by
        rw [← hu0]
        exact hu_mono ⟨le_rfl, hT_pos.le⟩ ht ht.1
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u
        (fun s ↦ (2 * Real.arctan (f s) - 1) * satUnit (u s)) hT_pos hu_cont hu_deriv
      have hsat_ge : i₀ / (1 + i₀) ≤ satUnit (u ξ) := by
        unfold satUnit
        have huξ_ge : i₀ ≤ u ξ := hu_ge ξ (Ioo_subset_Icc_self hξ)
        have huξ_pos : 0 < u ξ := hu_pos ξ (Ioo_subset_Icc_self hξ)
        rw [abs_of_pos huξ_pos, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hderiv_ge : c * (i₀ / (1 + i₀)) ≤ (2 * Real.arctan (f ξ) - 1) * satUnit (u ξ) :=
        mul_le_mul (hc_le ξ hξ.1.le) hsat_ge (by positivity) (hc_pos.le.trans (hc_le ξ hξ.1.le))
      have huT_ge : 1 / 2 ≤ u T := by
        rw [hslope, hu0, sub_zero, le_div_iff₀ hT_pos] at hderiv_ge
        have hT_mul : c * (i₀ / (1 + i₀)) * T = 1 := by
          dsimp only [T]
          field_simp [hc_pos.ne', hi₀_pos.ne']
        linarith
      refine ⟨x₀, hx₀_dist, T, hT_pos, x, hx_sol, T, ⟨hT_pos.le, le_rfl⟩, ?_⟩
      have hcomp : u T ≤ ‖x T - HybridEpidemicSystem.dfe (WithLp.toLp 2 fun _ ↦ 1)‖ := by
        have h2 : |u T| ≤ ‖x T - HybridEpidemicSystem.dfe (WithLp.toLp 2 fun _ ↦ 1)‖ := by
          rw [Prod.norm_def]
          simp [u, HybridEpidemicSystem.dfe_def, norm_eucl1]
        exact (le_abs_self (u T)).trans h2
      linarith
  }

end NormalizedSIRAndNonVacuity

end Papers.arxiv_2203_05018
