module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth

/-!
# Core Definitions for Weak Collocation Regression (WCR)

Core mathematical objects for the Weak Collocation Regression (WCR) method of Lu, Zeng, Jiang,
Zhu, and Hu (`arXiv:2209.02628`): multivariate Gaussian test kernels, Fokker-Planck adjoint
generator action (via `ProbabilityTheory.coordPartial`), continuous and discrete weak-form residuals
on `LinearMultistep`, flattened dictionary regression matrices, canonical vector/matrix infinity
norms (`Pi.norm_def` and `Matrix.Norms.Operator`), canonical Moore-Penrose pseudoinverse
(`Matrix.pinv`), and algebraic growth (`ProbabilityTheory.HasPolynomialGrowth`).

## Main declarations

- `Papers.arxiv_2209_02628.gaussianKernel`: product Gaussian test function
  $\phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma})$ (eq. `eq.gauss`).
- `Papers.arxiv_2209_02628.generatorAction`: Kolmogorov/Fokker-Planck backward generator
  $\boldsymbol{\mu} \cdot \nabla \psi + \sum_{r,s} D_{sr} \partial_{rs} \psi$.
- `Papers.arxiv_2209_02628.weakResidual` and `discreteWeakResidual`: continuous-time and
  LMM discrete-time weak-form residuals $\mathcal{R}$ and $\mathcal{R}_{\Delta t}$.
- `Papers.arxiv_2209_02628.CoeffIdx`, `evalDrift`, `evalDiffusion`, `snapshotMatrix`,
  `lmmBlockMatrix`, `stackedMatrix`, `popStackedMatrix`, `stackedRhs`: WCR linear system assembly.
- `Papers.arxiv_2209_02628.HasAlgebraicGrowth`: abbreviation for canonical
  `ProbabilityTheory.HasPolynomialGrowth`.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory LinearMultistep
open scoped BigOperators NNReal ENNReal Matrix

/-! ### 1. Gaussian Test Kernel and Fokker-Planck Weak Form -/

/-- Multivariate product Gaussian test function
$\phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma}) =
\prod_{i=1}^d \frac{1}{\gamma_i \sqrt{2\pi}}
\exp\!\left(-\frac{1}{2}\left(\frac{x_i - \rho_i}{\gamma_i}\right)^2\right)$
(eq. `eq.gauss`, `main.tex:239`). -/
noncomputable def gaussianKernel {d : ℕ} (ρ γ x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (1 / (γ i * Real.sqrt (2 * Real.pi))) *
    Real.exp (-(1 / 2 : ℝ) * ((x i - ρ i) / γ i) ^ 2)

lemma gaussianKernel_def {d : ℕ} (ρ γ : Fin d → ℝ) :
    gaussianKernel ρ γ = fun x ↦
      ∏ i : Fin d, (1 / (γ i * Real.sqrt (2 * Real.pi))) *
        Real.exp (-(1 / 2 : ℝ) * ((x i - ρ i) / γ i) ^ 2) := by
  rfl

@[simp]
lemma gaussianKernel_apply {d : ℕ} (ρ γ x : Fin d → ℝ) :
    gaussianKernel ρ γ x =
      ∏ i : Fin d, (1 / (γ i * Real.sqrt (2 * Real.pi))) *
        Real.exp (-(1 / 2 : ℝ) * ((x i - ρ i) / γ i) ^ 2) := by
  rfl

/-- The diffusion matrix $D = \frac{1}{2} \boldsymbol{\sigma} \boldsymbol{\sigma}^T$ associated
to a diffusion coefficient $\boldsymbol{\sigma} : \mathbb{R}^d \times \mathbb{R} \to
\mathbb{R}^{d \times w}$ (Lemma 1, `main.tex:225`). -/
noncomputable def diffusionOfSigma {d w : ℕ} (σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ)
    (x : Fin d → ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (σ x t * (σ x t)ᵀ)

lemma diffusionOfSigma_def {d w : ℕ} (σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ) :
    diffusionOfSigma σ = fun x t ↦ (1 / 2 : ℝ) • (σ x t * (σ x t)ᵀ) := by
  rfl

@[simp]
lemma diffusionOfSigma_apply {d w : ℕ} (σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ)
    (x : Fin d → ℝ) (t : ℝ) (i j : Fin d) :
    diffusionOfSigma σ x t i j = (1 / 2 : ℝ) * ∑ k : Fin w, σ x t i k * σ x t j k := by
  simp [diffusionOfSigma, Matrix.mul_apply]

/-- The diffusion matrix $D = \frac{1}{2}\sigma\sigma^T$ is symmetric. -/
theorem diffusionOfSigma_isSymm {d w : ℕ} (σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ)
    (x : Fin d → ℝ) (t : ℝ) :
    (diffusionOfSigma σ x t).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Spatial generator action on a test function $\psi$:
$(\mathcal{L}^* \psi)(\mathbf{x}, t) =
\boldsymbol{\mu}(\mathbf{x}, t) \cdot \nabla \psi(\mathbf{x}) +
\sum_{r, s = 1}^d D_{sr}(\mathbf{x}, t) \, \partial_{x_r x_s} \psi(\mathbf{x})$
(eq. `eq.integral`, `main.tex:248`). -/
noncomputable def generatorAction {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  (∑ r : Fin d, μ x t r * coordPartial r ψ x) +
    ∑ r : Fin d, ∑ s : Fin d, D x t s r * coordPartial r (coordPartial s ψ) x

lemma generatorAction_def {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ψ : (Fin d → ℝ) → ℝ) :
    generatorAction μ D ψ = fun x t ↦
      (∑ r : Fin d, μ x t r * coordPartial r ψ x) +
        ∑ r : Fin d, ∑ s : Fin d, D x t s r * coordPartial r (coordPartial s ψ) x := by
  rfl

@[simp]
lemma generatorAction_apply {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    generatorAction μ D ψ x t =
      (∑ r : Fin d, μ x t r * coordPartial r ψ x) +
        ∑ r : Fin d, ∑ s : Fin d, D x t s r * coordPartial r (coordPartial s ψ) x := by
  rfl

/-- Spatial expectation of a function $g$ against a density $\rho(\cdot, t)$ on $\mathbb{R}^d$. -/
noncomputable def densityExpectation {d : ℕ}
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (g : (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Fin d → ℝ, ρ x t * g x

lemma densityExpectation_def {d : ℕ}
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (g : (Fin d → ℝ) → ℝ) :
    densityExpectation ρ g = fun t ↦ ∫ x : Fin d → ℝ, ρ x t * g x := by
  rfl

@[simp]
lemma densityExpectation_apply {d : ℕ}
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (g : (Fin d → ℝ) → ℝ) (t : ℝ) :
    densityExpectation ρ g t = ∫ x : Fin d → ℝ, ρ x t * g x := by
  rfl

/-- Empirical sample average $\frac{1}{N} \sum_{n=1}^N g(\mathbf{x}^n)$ for a finite snapshot
of $N$ samples (Section 2.2, `main.tex:264`). -/
noncomputable def empiricalAvg {d N : ℕ} (samples : Fin N → Fin d → ℝ)
    (g : (Fin d → ℝ) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, g (samples n)

lemma empiricalAvg_def {d N : ℕ} (samples : Fin N → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) :
    empiricalAvg samples g = (N : ℝ)⁻¹ * ∑ n : Fin N, g (samples n) := by
  rfl

@[simp]
lemma empiricalAvg_apply {d N : ℕ} (samples : Fin N → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) :
    empiricalAvg samples g = (N : ℝ)⁻¹ * ∑ n : Fin N, g (samples n) := by
  rfl

/-! ### 2. Continuous and LMM Discrete Weak-Form Residuals -/

/-- Left-hand LMM discrete temporal difference operator
$\mathcal{D}_t^L y(t) = \frac{1}{\Delta t} \sum_{j=0}^k \alpha_j y(t + j \Delta t)$
for a `LinearMultistep k` method (Appendix A, `main.tex:1111`). Note that `LinearMultistep`
uses the standard convention $\sum_{j=0}^k \alpha_j y_{n+j} = \Delta t \sum_{j=0}^k \beta_j
f_{n+j}$ with $\alpha_k = 1$ (so $\alpha_j = -\alpha_j^{\text{paper}}$ for $j < k$). -/
noncomputable def lmmLeftOp {k : ℕ} (M : LinearMultistep k) (y : ℝ → ℝ) (t Δt : ℝ) : ℝ :=
  (1 / Δt) * ∑ j : Fin (k + 1), M.alpha j * y (t + (j : ℕ) * Δt)

lemma lmmLeftOp_def {k : ℕ} (M : LinearMultistep k) (y : ℝ → ℝ) :
    lmmLeftOp M y = fun t Δt ↦
      (1 / Δt) * ∑ j : Fin (k + 1), M.alpha j * y (t + (j : ℕ) * Δt) := by
  rfl

@[simp]
lemma lmmLeftOp_apply {k : ℕ} (M : LinearMultistep k) (y : ℝ → ℝ) (t Δt : ℝ) :
    lmmLeftOp M y t Δt =
      (1 / Δt) * ∑ j : Fin (k + 1), M.alpha j * y (t + (j : ℕ) * Δt) := by
  rfl

/-- Right-hand LMM discrete averaging operator
$\mathcal{D}_t^R f(t) = \sum_{j=0}^k \beta_j f(t + j \Delta t)$
(Appendix A, `main.tex:1111`). -/
noncomputable def lmmRightOp {k : ℕ} (M : LinearMultistep k) (f : ℝ → ℝ) (t Δt : ℝ) : ℝ :=
  ∑ j : Fin (k + 1), M.beta j * f (t + (j : ℕ) * Δt)

lemma lmmRightOp_def {k : ℕ} (M : LinearMultistep k) (f : ℝ → ℝ) :
    lmmRightOp M f = fun t Δt ↦ ∑ j : Fin (k + 1), M.beta j * f (t + (j : ℕ) * Δt) := by
  rfl

@[simp]
lemma lmmRightOp_apply {k : ℕ} (M : LinearMultistep k) (f : ℝ → ℝ) (t Δt : ℝ) :
    lmmRightOp M f t Δt = ∑ j : Fin (k + 1), M.beta j * f (t + (j : ℕ) * Δt) := by
  rfl

/-- Relation between `lmmLeftOp`, `lmmRightOp`, and `LinearMultistep.multistepDefect`:
$\mathcal{D}_t^L y(t) - \mathcal{D}_t^R f(t) = \frac{1}{\Delta t} \mathcal{L}_M[y, f; t, \Delta t]$
for $\Delta t \neq 0$. -/
theorem lmmLeftOp_sub_lmmRightOp_eq_div_multistepDefect {k : ℕ} (M : LinearMultistep k)
    (y f : ℝ → ℝ) (t : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    lmmLeftOp M y t Δt - lmmRightOp M f t Δt =
      (1 / Δt) * M.multistepDefect y f t Δt := by
  simp only [lmmLeftOp_apply, lmmRightOp_apply, multistepDefect_apply, smul_eq_mul,
    Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hΔt]

/-- Continuous-time weak-form residual
$\mathcal{R}(\rho(\cdot, t), \psi) = \frac{d}{dt} \int_{\mathbb{R}^d} \rho(\mathbf{x}, t)
\psi(\mathbf{x}) \, d\mathbf{x} - \int_{\mathbb{R}^d} \rho(\mathbf{x}, t)
(\mathcal{L}^* \psi)(\mathbf{x}, t) \, d\mathbf{x}$
(Appendix A, `main.tex:1157`). -/
noncomputable def weakResidual {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  deriv (densityExpectation ρ ψ) t -
    ∫ x : Fin d → ℝ, ρ x t * generatorAction μ D ψ x t

lemma weakResidual_def {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ) :
    weakResidual μ D ρ ψ = fun t ↦
      deriv (densityExpectation ρ ψ) t -
        ∫ x : Fin d → ℝ, ρ x t * generatorAction μ D ψ x t := by
  rfl

@[simp]
lemma weakResidual_apply {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ) (t : ℝ) :
    weakResidual μ D ρ ψ t =
      deriv (densityExpectation ρ ψ) t -
        ∫ x : Fin d → ℝ, ρ x t * generatorAction μ D ψ x t := by
  rfl

/-- Discrete-time LMM weak-form residual
$\mathcal{R}_{\Delta t}(\rho(\cdot, t), \psi) =
\mathcal{D}_t^L \left(s \mapsto \int \rho(\mathbf{x}, s) \psi(\mathbf{x}) \, d\mathbf{x}\right)(t)
- \mathcal{D}_t^R \left(s \mapsto \int \rho(\mathbf{x}, s)
(\mathcal{L}^*\psi)(\mathbf{x}, s) \, d\mathbf{x}\right)(t)$
(Appendix A, `main.tex:1164`). -/
noncomputable def discreteWeakResidual {d k : ℕ} (M : LinearMultistep k)
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ) (t Δt : ℝ) : ℝ :=
  lmmLeftOp M (densityExpectation ρ ψ) t Δt -
    lmmRightOp M (fun s ↦ ∫ x : Fin d → ℝ, ρ x s * generatorAction μ D ψ x s) t Δt

lemma discreteWeakResidual_def {d k : ℕ} (M : LinearMultistep k)
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ) :
    discreteWeakResidual M μ D ρ ψ = fun t Δt ↦
      lmmLeftOp M (densityExpectation ρ ψ) t Δt -
        lmmRightOp M (fun s ↦ ∫ x : Fin d → ℝ, ρ x s * generatorAction μ D ψ x s) t Δt := by
  rfl

@[simp]
lemma discreteWeakResidual_apply {d k : ℕ} (M : LinearMultistep k)
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ) (t Δt : ℝ) :
    discreteWeakResidual M μ D ρ ψ t Δt =
      lmmLeftOp M (densityExpectation ρ ψ) t Δt -
        lmmRightOp M (fun s ↦ ∫ x : Fin d → ℝ, ρ x s * generatorAction μ D ψ x s) t Δt := by
  rfl

/-- Empirical discrete-time weak-form residual $\mathcal{R}_{\Delta t}(p^N, \psi)$ evaluated on
discrete snapshot samples `samples : Fin L → Fin N → Fin d → ℝ` at uniform spacing $\Delta t$
starting from step index `i` (Appendix A, `main.tex:1204, 1253`). -/
noncomputable def empiricalDiscreteResidual {d k L N : ℕ} (M : LinearMultistep k)
    (μ : (Fin d → ℝ) → Fin d → ℝ)
    (D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (Δt : ℝ) (i : Fin (L - k)) : ℝ :=
  (1 / Δt) * (∑ j : Fin (k + 1),
      M.alpha j * empiricalAvg (samples ⟨i.1 + j.1, by omega⟩) ψ) -
    ∑ j : Fin (k + 1), M.beta j *
      empiricalAvg (samples ⟨i.1 + j.1, by omega⟩)
        (fun x ↦ generatorAction (fun y _ ↦ μ y) (fun y _ ↦ D y) ψ x 0)

lemma empiricalDiscreteResidual_def {d k L N : ℕ} (M : LinearMultistep k)
    (μ : (Fin d → ℝ) → Fin d → ℝ)
    (D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ) (Δt : ℝ) :
    empiricalDiscreteResidual M μ D samples ψ Δt = fun i ↦
      (1 / Δt) * (∑ j : Fin (k + 1),
          M.alpha j * empiricalAvg (samples ⟨i.1 + j.1, by omega⟩) ψ) -
        ∑ j : Fin (k + 1), M.beta j *
          empiricalAvg (samples ⟨i.1 + j.1, by omega⟩)
            (fun x ↦ generatorAction (fun y _ ↦ μ y) (fun y _ ↦ D y) ψ x 0) := by
  rfl

@[simp]
lemma empiricalDiscreteResidual_apply {d k L N : ℕ} (M : LinearMultistep k)
    (μ : (Fin d → ℝ) → Fin d → ℝ)
    (D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ) (Δt : ℝ) (i : Fin (L - k)) :
    empiricalDiscreteResidual M μ D samples ψ Δt i =
      (1 / Δt) * (∑ j : Fin (k + 1),
          M.alpha j * empiricalAvg (samples ⟨i.1 + j.1, by omega⟩) ψ) -
        ∑ j : Fin (k + 1), M.beta j *
          empiricalAvg (samples ⟨i.1 + j.1, by omega⟩)
            (fun x ↦ generatorAction (fun y _ ↦ μ y) (fun y _ ↦ D y) ψ x 0) := by
  rfl

/-! ### 3. Dictionary Representation and WCR Linear System Assembly -/

/-- Flattened index type for the drift coefficients $\{\zeta^\mu_{i,j}\}$ ($1 \le i \le d$,
$1 \le j \le b$) and diffusion coefficients $\{\zeta^D_{r,s,q}\}$ ($1 \le r, s \le d$,
$1 \le q \le b$), having total cardinality $db + d^2 b$ (eq. `eq.zeta`, `main.tex:350`). -/
abbrev CoeffIdx (d b : ℕ) := (Fin d × Fin b) ⊕ (Fin d × Fin d × Fin b)

/-- Total number of flattened drift and diffusion coefficients is $db + d^2 b$. -/
theorem card_coeffIdx (d b : ℕ) : Fintype.card (CoeffIdx d b) = d * b + d * d * b := by
  simp [CoeffIdx, mul_assoc]

/-- Reconstruct the time-independent drift vector $\boldsymbol{\mu}(\mathbf{x})$ from a
dictionary $\Lambda : \mathrm{Fin}\, b \to (\mathbb{R}^d \to \mathbb{R})$ and flattened
coefficient vector $\boldsymbol{\zeta}$ (eq. `eq.expan`, `main.tex:339`). -/
def evalDrift {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (ζ : CoeffIdx d b → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin b, ζ (Sum.inl (i, j)) * Λ j x

lemma evalDrift_def {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζ : CoeffIdx d b → ℝ) :
    evalDrift Λ ζ = fun x i ↦ ∑ j : Fin b, ζ (Sum.inl (i, j)) * Λ j x := by
  rfl

@[simp]
lemma evalDrift_apply {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (ζ : CoeffIdx d b → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    evalDrift Λ ζ x i = ∑ j : Fin b, ζ (Sum.inl (i, j)) * Λ j x := by
  rfl

/-- Reconstruct the time-independent diffusion matrix $D(\mathbf{x})$ from a dictionary
$\Lambda$ and flattened coefficient vector $\boldsymbol{\zeta}$ (eq. `eq.expan`, `main.tex:340`). -/
def evalDiffusion {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (ζ : CoeffIdx d b → ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r s ↦ ∑ q : Fin b, ζ (Sum.inr (r, s, q)) * Λ q x

lemma evalDiffusion_def {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζ : CoeffIdx d b → ℝ) :
    evalDiffusion Λ ζ = fun x ↦ Matrix.of fun r s ↦
      ∑ q : Fin b, ζ (Sum.inr (r, s, q)) * Λ q x := by
  rfl

@[simp]
lemma evalDiffusion_apply {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (ζ : CoeffIdx d b → ℝ) (x : Fin d → ℝ) (r s : Fin d) :
    evalDiffusion Λ ζ x r s = ∑ q : Fin b, ζ (Sum.inr (r, s, q)) * Λ q x := by
  rfl

/-- Elementary basis-test integrand for column `col : CoeffIdx d b` and test function `ψ`:
$\Lambda_j(\mathbf{x}) \, \partial_{x_r} \psi(\mathbf{x})$ for drift column `(r, j)` and
$\Lambda_q(\mathbf{x}) \, \partial_{x_r x_s} \psi(\mathbf{x})$ for diffusion column `(s, r, q)`
(matching $D_{sr} \partial_{rs}\psi$ in `eq.integral` and `eq.B`). -/
noncomputable def basisTestFeature {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (col : CoeffIdx d b) (x : Fin d → ℝ) : ℝ :=
  match col with
  | Sum.inl (r, j) => Λ j x * coordPartial r ψ x
  | Sum.inr (s, r, q) => Λ q x * coordPartial r (coordPartial s ψ) x

lemma basisTestFeature_def {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (col : CoeffIdx d b) :
    basisTestFeature Λ ψ col = fun x ↦ match col with
      | Sum.inl (r, j) => Λ j x * coordPartial r ψ x
      | Sum.inr (s, r, q) => Λ q x * coordPartial r (coordPartial s ψ) x := by
  rfl

@[simp]
lemma basisTestFeature_inl {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (r : Fin d) (j : Fin b) (x : Fin d → ℝ) :
    basisTestFeature Λ ψ (Sum.inl (r, j)) x = Λ j x * coordPartial r ψ x := by
  rfl

@[simp]
lemma basisTestFeature_inr {d b : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (s r : Fin d) (q : Fin b) (x : Fin d → ℝ) :
    basisTestFeature Λ ψ (Sum.inr (s, r, q)) x =
      Λ q x * coordPartial r (coordPartial s ψ) x := by
  rfl

/-- Snapshot regression matrix $B(\mathbb{X}) \in \mathbb{R}^{L \times (db + d^2 b)}$ for a
single test function $\psi$ (eq. `eq.B`, `main.tex:346, 392`). -/
noncomputable def snapshotMatrix {d b L N : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ) :
    Matrix (Fin L) (CoeffIdx d b) ℝ :=
  Matrix.of fun l col ↦ empiricalAvg (samples l) (basisTestFeature Λ ψ col)

lemma snapshotMatrix_def {d b L N : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ) :
    snapshotMatrix Λ samples ψ =
      Matrix.of fun l col ↦ empiricalAvg (samples l) (basisTestFeature Λ ψ col) := by
  rfl

@[simp]
lemma snapshotMatrix_apply {d b L N : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ)
    (l : Fin L) (col : CoeffIdx d b) :
    snapshotMatrix Λ samples ψ l col =
      empiricalAvg (samples l) (basisTestFeature Λ ψ col) := by
  rfl

/-- Single-kernel LMM block matrix $\mathbf{A}_m \in \mathbb{R}^{(L-k) \times (db + d^2 b)}$
(Appendix A, `main.tex:1141–1151`). -/
noncomputable def lmmBlockMatrix {d b k L N : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) : Matrix (Fin (L - k)) (CoeffIdx d b) ℝ :=
  Matrix.of fun i col ↦
    ∑ j : Fin (k + 1), M.beta j * snapshotMatrix Λ samples ψ ⟨i.1 + j.1, by omega⟩ col

lemma lmmBlockMatrix_def {d b k L N : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) :
    lmmBlockMatrix M Λ samples ψ = Matrix.of fun i col ↦
      ∑ j : Fin (k + 1), M.beta j * snapshotMatrix Λ samples ψ ⟨i.1 + j.1, by omega⟩ col := by
  rfl

@[simp]
lemma lmmBlockMatrix_apply {d b k L N : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) (i : Fin (L - k)) (col : CoeffIdx d b) :
    lmmBlockMatrix M Λ samples ψ i col =
      ∑ j : Fin (k + 1), M.beta j * snapshotMatrix Λ samples ψ ⟨i.1 + j.1, by omega⟩ col := by
  rfl

/-- Stacked empirical regression matrix $\mathbf{A} \in \mathbb{R}^{(M_{\text{test}}(L-k)) \times
(db + d^2 b)}$ over $M_{\text{test}}$ collocation test functions $\{\psi_m\}$
(eq. `eq.large`, `main.tex:461, 1147`). -/
noncomputable def stackedMatrix {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) :
    Matrix (Fin Mtest × Fin (L - k)) (CoeffIdx d b) ℝ :=
  Matrix.of fun r col ↦ lmmBlockMatrix M Λ samples (ψ r.1) r.2 col

lemma stackedMatrix_def {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) :
    stackedMatrix M Λ samples ψ =
      Matrix.of fun r col ↦ lmmBlockMatrix M Λ samples (ψ r.1) r.2 col := by
  rfl

@[simp]
lemma stackedMatrix_apply {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (r : Fin Mtest × Fin (L - k)) (col : CoeffIdx d b) :
    stackedMatrix M Λ samples ψ r col = lmmBlockMatrix M Λ samples (ψ r.1) r.2 col := by
  rfl

/-- Stacked empirical right-hand side vector $\mathbf{b} \in \mathbb{R}^{M_{\text{test}}(L-k)}$
with entries $b_{m,i} = \mathcal{D}_t^L \bar{\psi}_m(t_i)$ (Appendix A, `main.tex:1253`). -/
noncomputable def stackedRhs {d k L N Mtest : ℕ} (M : LinearMultistep k)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (Δt : ℝ) :
    Fin Mtest × Fin (L - k) → ℝ :=
  fun r ↦ (1 / Δt) * ∑ j : Fin (k + 1),
    M.alpha j * empiricalAvg (samples ⟨r.2.1 + j.1, by omega⟩) (ψ r.1)

lemma stackedRhs_def {d k L N Mtest : ℕ} (M : LinearMultistep k)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (Δt : ℝ) :
    stackedRhs M samples ψ Δt = fun r ↦ (1 / Δt) * ∑ j : Fin (k + 1),
      M.alpha j * empiricalAvg (samples ⟨r.2.1 + j.1, by omega⟩) (ψ r.1) := by
  rfl

@[simp]
lemma stackedRhs_apply {d k L N Mtest : ℕ} (M : LinearMultistep k)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (Δt : ℝ)
    (r : Fin Mtest × Fin (L - k)) :
    stackedRhs M samples ψ Δt r = (1 / Δt) * ∑ j : Fin (k + 1),
      M.alpha j * empiricalAvg (samples ⟨r.2.1 + j.1, by omega⟩) (ψ r.1) := by
  rfl

/-- Population (true-value) stacked regression matrix $\overline{\mathbf{A}}$ obtained by
replacing empirical averages with exact spatial expectations against $p(\cdot, t_l)$
(Appendix A, `main.tex:1113–1122`). -/
noncomputable def popStackedMatrix {d b k L Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℝ → ℝ)
    (times : Fin L → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) :
    Matrix (Fin Mtest × Fin (L - k)) (CoeffIdx d b) ℝ :=
  Matrix.of fun r col ↦
    ∑ j : Fin (k + 1), M.beta j *
      densityExpectation p (basisTestFeature Λ (ψ r.1) col) (times ⟨r.2.1 + j.1, by omega⟩)

lemma popStackedMatrix_def {d b k L Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℝ → ℝ)
    (times : Fin L → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) :
    popStackedMatrix M Λ p times ψ = Matrix.of fun r col ↦
      ∑ j : Fin (k + 1), M.beta j *
        densityExpectation p (basisTestFeature Λ (ψ r.1) col) (times ⟨r.2.1 + j.1, by omega⟩) := by
  rfl

@[simp]
lemma popStackedMatrix_apply {d b k L Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℝ → ℝ)
    (times : Fin L → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ)
    (r : Fin Mtest × Fin (L - k)) (col : CoeffIdx d b) :
    popStackedMatrix M Λ p times ψ r col =
      ∑ j : Fin (k + 1), M.beta j *
        densityExpectation p (basisTestFeature Λ (ψ r.1) col) (times ⟨r.2.1 + j.1, by omega⟩) := by
  rfl

/-! ### 4. Algebraic Growth Predicate -/

/-- Algebraic growth predicate on $\mathbb{R}^d$ (Assumption 1(3), `main.tex:1132`), defined as
canonical `ProbabilityTheory.HasPolynomialGrowth`. -/
abbrev HasAlgebraicGrowth {d : ℕ} (g : (Fin d → ℝ) → ℝ) : Prop :=
  ProbabilityTheory.HasPolynomialGrowth g

lemma hasAlgebraicGrowth_def {d : ℕ} (g : (Fin d → ℝ) → ℝ) :
    HasAlgebraicGrowth g = ProbabilityTheory.HasPolynomialGrowth g := by
  rfl

lemma hasAlgebraicGrowth_iff {d : ℕ} {g : (Fin d → ℝ) → ℝ} :
    HasAlgebraicGrowth g ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ x : Fin d → ℝ, |g x| ≤ C * (1 + ‖x‖) ^ m := by
  rw [hasAlgebraicGrowth_def, ProbabilityTheory.hasPolynomialGrowth_real_iff]
  constructor
  · rintro ⟨C, m, hC, hg⟩
    refine ⟨2 * C, by positivity, m, fun x ↦ (hg x).trans ?_⟩
    have hge1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ m := one_le_pow₀ hge1
    have h2 : ‖x‖ ^ m ≤ (1 + ‖x‖) ^ m :=
      pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) m
    nlinarith
  · rintro ⟨C, hC, m, hg⟩
    refine ⟨C * (2 : ℝ) ^ m, m, by positivity, fun x ↦ (hg x).trans ?_⟩
    have hle : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      linarith [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]
    have hpow : (1 + ‖x‖) ^ m ≤ (2 : ℝ) ^ m * (max 1 ‖x‖) ^ m := by
      calc (1 + ‖x‖) ^ m ≤ (2 * max 1 ‖x‖) ^ m :=
            pow_le_pow_left₀ (by positivity) hle m
        _ = (2 : ℝ) ^ m * (max 1 ‖x‖) ^ m := mul_pow _ _ _
    have hmax : (max 1 ‖x‖) ^ m ≤ 1 + ‖x‖ ^ m := by
      rcases le_total 1 ‖x‖ with h1x | hx1
      · rw [max_eq_right h1x]; linarith
      · rw [max_eq_left hx1, one_pow]; linarith [pow_nonneg (norm_nonneg x) m]
    calc C * (1 + ‖x‖) ^ m
        ≤ C * ((2 : ℝ) ^ m * (max 1 ‖x‖) ^ m) := mul_le_mul_of_nonneg_left hpow hC
      _ ≤ C * ((2 : ℝ) ^ m * (1 + ‖x‖ ^ m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (by positivity)) hC
      _ = C * (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := by ring

/-- Constant functions have algebraic growth. -/
theorem hasAlgebraicGrowth_const {d : ℕ} (c : ℝ) :
    HasAlgebraicGrowth (fun _ : Fin d → ℝ ↦ c) :=
  ProbabilityTheory.hasPolynomialGrowth_const c

/-- Linear combinations of algebraic-growth functions have algebraic growth. -/
theorem hasAlgebraicGrowth_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (g : ι → (Fin d → ℝ) → ℝ)
    (hg : ∀ i ∈ s, HasAlgebraicGrowth (g i)) :
    HasAlgebraicGrowth (fun x ↦ ∑ i ∈ s, a i * g i x) := by
  classical
  rw [hasAlgebraicGrowth_iff]
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, 0, fun _ ↦ by simp⟩
  | @insert j s hj ih =>
    obtain ⟨C₁, hC₁, m₁, h1⟩ := hasAlgebraicGrowth_iff.mp (hg j (Finset.mem_insert_self j s))
    obtain ⟨C₂, hC₂, m₂, h2⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    refine ⟨|a j| * C₁ + C₂, by positivity, max m₁ m₂, fun x ↦ ?_⟩
    rw [Finset.sum_insert hj]
    have hge1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have hp1 : (1 + ‖x‖) ^ m₁ ≤ (1 + ‖x‖) ^ max m₁ m₂ :=
      pow_le_pow_right₀ hge1 (le_max_left m₁ m₂)
    have hp2 : (1 + ‖x‖) ^ m₂ ≤ (1 + ‖x‖) ^ max m₁ m₂ :=
      pow_le_pow_right₀ hge1 (le_max_right m₁ m₂)
    calc
      |a j * g j x + ∑ i ∈ s, a i * g i x|
        ≤ |a j * g j x| + |∑ i ∈ s, a i * g i x| := abs_add_le _ _
      _ = |a j| * |g j x| + |∑ i ∈ s, a i * g i x| := by rw [abs_mul]
      _ ≤ |a j| * (C₁ * (1 + ‖x‖) ^ m₁) + C₂ * (1 + ‖x‖) ^ m₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (h1 x) (abs_nonneg _)) (h2 x)
      _ ≤ |a j| * (C₁ * (1 + ‖x‖) ^ max m₁ m₂) + C₂ * (1 + ‖x‖) ^ max m₁ m₂ :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hp1 hC₁) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hp2 hC₂)
      _ = (|a j| * C₁ + C₂) * (1 + ‖x‖) ^ max m₁ m₂ := by ring

end Papers.arxiv_2209_02628
