module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.LargeDeviations.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Quadratic Functionals of Stable Gauss–Markov Chains

This module defines the shared mathematical objects for `arXiv:2204.08059` under standard Lean
axioms:
- forward and time-reversed finite-horizon path laws and the entropy production rate `e_N`;
- centered multivariate Gauss–Markov chains `X_{n+1} = S X_n + G_n` and their stationary
  covariance `Σ_s`;
- quasi-Toeplitz quadratic functionals `W_N` and the entropy-production specialization;
- Hermitian block tridiagonal quasi-Toeplitz (HQT) matrix sequences `Q_N`, bulk Toeplitz
  matrices `T_N`, Schur-complement boundary matrices `S_N`, matrix symbols `F(θ)`, inverse
  Fourier coefficients `Φ(n)`, and limit boundary blocks `L`, `R`;
- the spectral symbol `F_λ(θ)`, Rayleigh infimum `f_λ`, asymptotic cumulant generating function
  `φ(λ)`, boundary matrices `H_λ`, `K_λ`, `L_λ`, `R_λ`, effective domain `(λ_-, λ_+)`, and
  Fenchel–Legendre rate function `I(w)`.

## Main declarations

- `Papers.arxiv_2204_08059.entropyProductionRateEReal`,
  `Papers.arxiv_2204_08059.entropyProductionRate`
- `Papers.arxiv_2204_08059.IsCenteredGaussMarkovChain`,
  `Papers.arxiv_2204_08059.stationaryCov`
- `Papers.arxiv_2204_08059.quadraticFunctional`
- `Papers.arxiv_2204_08059.rayleighMin`, `Papers.arxiv_2204_08059.hqtMatrix`,
  `Papers.arxiv_2204_08059.hqtBulk`, `Papers.arxiv_2204_08059.hqtBoundary`,
  `Papers.arxiv_2204_08059.IsHQTSeq`, `Papers.arxiv_2204_08059.hqtSymbol`,
  `Papers.arxiv_2204_08059.hqtLimitBoundary`
- `Papers.arxiv_2204_08059.symbolMatrix`, `Papers.arxiv_2204_08059.symbolInf`,
  `Papers.arxiv_2204_08059.asymptoticCGF`, `Papers.arxiv_2204_08059.invSymbolFourier`,
  `Papers.arxiv_2204_08059.boundaryLeft`, `Papers.arxiv_2204_08059.boundaryRight`,
  `Papers.arxiv_2204_08059.lambdaMinus`, `Papers.arxiv_2204_08059.lambdaPlus`,
  `Papers.arxiv_2204_08059.rateFunction`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1: `forwardTrajLaw`, `reverseTrajLaw`,
    `entropyProductionRateEReal`, `entropyProductionRate`, `IsCenteredGaussMarkovChain`,
    `stationaryCov`, `quadraticFunctional`.
  - Section 1.1:
    `symbolMatrix`, `symbolInf`, `asymptoticCGF`, `invSymbolFourier`, `techH`, `techK`,
    `boundaryLeft`, `boundaryRight`, `effectiveDomainSet`, `lambdaMinus`, `lambdaPlus`,
    `rateFunction`, and entropy-production specializations.
  - Section 2.1: `rayleighMin`, `hqtBulk`, `hqtMatrix`, `IsHQTSeq`, `hqtColEmbed`,
    `hqtRowEmbed`, `hqtBoundary`, `hqtSymbol`, `hqtSymbolInf`, `hqtInvFourier`, `hqtH`, `hqtK`,
    `hqtLimitLeft`, `hqtLimitRight`, `hqtLimitBoundary`.
  - Section 2.2: `invTrajectoryCov`, `quadMatrix`.
  - Section 2.3: `tiltedProb`, `tiltedLimsupCGF`,
    `tiltedRate`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Path Laws, Entropy Production Rate, and Centered Gauss–Markov Chains -/

section TrajTupleDefs

variable {𝒳 Ω : Type*}

/-- Forward path tuple `(X_0, ..., X_{N-1})` corresponding to `(X_1, ..., X_N)` in 1-based time. -/
def forwardTraj (X : ℕ → Ω → 𝒳) (N : ℕ) (ω : Ω) : Fin N → 𝒳 :=
  fun i ↦ X i.1 ω

theorem forwardTraj_def (X : ℕ → Ω → 𝒳) (N : ℕ) :
    forwardTraj X N = fun ω i ↦ X i.1 ω := by rfl

@[simp]
theorem forwardTraj_apply (X : ℕ → Ω → 𝒳) (N : ℕ) (ω : Ω) (i : Fin N) :
    forwardTraj X N ω i = X i.1 ω := by rfl

/-- Time-reversed path tuple `(X_{N-1}, ..., X_0)` corresponding to `(X_N, ..., X_1)`. -/
def reverseTraj (X : ℕ → Ω → 𝒳) (N : ℕ) (ω : Ω) : Fin N → 𝒳 :=
  fun i ↦ X (Fin.rev i).1 ω

theorem reverseTraj_def (X : ℕ → Ω → 𝒳) (N : ℕ) :
    reverseTraj X N = fun ω i ↦ X (Fin.rev i).1 ω := by rfl

@[simp]
theorem reverseTraj_apply (X : ℕ → Ω → 𝒳) (N : ℕ) (ω : Ω) (i : Fin N) :
    reverseTraj X N ω i = X (Fin.rev i).1 ω := by rfl

end TrajTupleDefs

section ProcessDefs

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- Direct finite-horizon path law `μ_N^+ := P[(X_1, ..., X_N) ∈ ·]`. -/
def forwardTrajLaw (X : ℕ → Ω → 𝒳) (P : Measure Ω) (N : ℕ) : Measure (Fin N → 𝒳) :=
  P.map (forwardTraj X N)

theorem forwardTrajLaw_def (X : ℕ → Ω → 𝒳) (P : Measure Ω) (N : ℕ) :
    forwardTrajLaw X P N = P.map (forwardTraj X N) := by rfl

/-- Time-reversed finite-horizon path law `μ_N^- := P[(X_N, ..., X_1) ∈ ·]`. -/
def reverseTrajLaw (X : ℕ → Ω → 𝒳) (P : Measure Ω) (N : ℕ) : Measure (Fin N → 𝒳) :=
  P.map (reverseTraj X N)

theorem reverseTrajLaw_def (X : ℕ → Ω → 𝒳) (P : Measure Ω) (N : ℕ) :
    reverseTrajLaw X P N = P.map (reverseTraj X N) := by rfl

/-- Extended-real entropy production rate up to horizon `N`:
`e_N = (1/N) ln (dμ_N^+ / dμ_N^- (X_1, ..., X_N))` if `μ_N^+ ≪ μ_N^-`, and `+∞` otherwise. -/
def entropyProductionRateEReal (X : ℕ → Ω → 𝒳) (P : Measure Ω) (N : ℕ) (ω : Ω) : EReal := by
  classical
  exact if forwardTrajLaw X P N ≪ reverseTrajLaw X P N then
    (((N : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((forwardTrajLaw X P N).rnDeriv (reverseTrajLaw X P N) (forwardTraj X N ω))
  else
    ⊤

@[simp]
theorem entropyProductionRateEReal_of_ac {X : ℕ → Ω → 𝒳} {P : Measure Ω} {N : ℕ}
    (h : forwardTrajLaw X P N ≪ reverseTrajLaw X P N) (ω : Ω) :
    entropyProductionRateEReal X P N ω =
      (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log
          ((forwardTrajLaw X P N).rnDeriv (reverseTrajLaw X P N) (forwardTraj X N ω)) := by
  simp only [entropyProductionRateEReal, h, ↓reduceIte]

@[simp]
theorem entropyProductionRateEReal_of_not_ac {X : ℕ → Ω → 𝒳} {P : Measure Ω} {N : ℕ}
    (h : ¬ forwardTrajLaw X P N ≪ reverseTrajLaw X P N) (ω : Ω) :
    entropyProductionRateEReal X P N ω = ⊤ := by
  simp only [entropyProductionRateEReal, h, ↓reduceIte]

/-- Real-valued entropy production rate random variable `e_N` obtained via `EReal.toReal` (agreeing
almost surely with `entropyProductionRateEReal` whenever `μ_N^+` and `μ_N^-` are mutually
absolutely continuous). -/
def entropyProductionRate (X : ℕ → Ω → 𝒳) (P : Measure Ω) (N : ℕ) (ω : Ω) : ℝ :=
  (entropyProductionRateEReal X P N ω).toReal

theorem entropyProductionRate_def (X : ℕ → Ω → 𝒳) (P : Measure Ω) (N : ℕ) :
    entropyProductionRate X P N = fun ω ↦ (entropyProductionRateEReal X P N ω).toReal := by rfl

@[simp]
theorem entropyProductionRate_apply (X : ℕ → Ω → 𝒳) (P : Measure Ω) (N : ℕ) (ω : Ω) :
    entropyProductionRate X P N ω = (entropyProductionRateEReal X P N ω).toReal := by rfl

end ProcessDefs

section GaussMarkovPureDefs

variable {d : ℕ}

/-- Complexification of a real `d × d` matrix, viewing `ℝ^{d×d} ⊆ ℂ^{d×d}`. -/
def toComplexMatrix (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  M.map Complex.ofRealHom

theorem toComplexMatrix_def (M : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix M = M.map Complex.ofRealHom := by rfl

@[simp]
theorem toComplexMatrix_apply (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    toComplexMatrix M i j = (M i j : ℂ) := by rfl

/-- Complex spectral radius `ρ(S)` of a real `d × d` matrix `S`, valued in `ℝ≥0∞`. -/
def realMatrixSpectralRadius (S : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (toComplexMatrix S)

theorem realMatrixSpectralRadius_def (S : Matrix (Fin d) (Fin d) ℝ) :
    realMatrixSpectralRadius S = spectralRadius ℂ (toComplexMatrix S) := by rfl

/-- Stability condition `ρ(S) < 1` for a real drift matrix `S ∈ ℝ^{d×d}`. -/
def IsStableDrift (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  realMatrixSpectralRadius S < 1

@[simp]
theorem isStableDrift_iff (S : Matrix (Fin d) (Fin d) ℝ) :
    IsStableDrift S ↔ spectralRadius ℂ (toComplexMatrix S) < 1 := by
  rfl

/-- Stationary covariance matrix `Σ_s := ∑'_{k=0}^∞ S^k (Sᵀ)^k` of a stable Gauss–Markov chain. -/
def stationaryCov (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑' k : ℕ, S ^ k * (Sᵀ) ^ k

theorem stationaryCov_def (S : Matrix (Fin d) (Fin d) ℝ) :
    stationaryCov S = ∑' k : ℕ, S ^ k * (Sᵀ) ^ k := by rfl

/-- Left boundary coefficient matrix `L = I - Σ₀⁻¹ - Sᵀ S` for the entropy production `N e_N`. -/
def eprLeft (S S₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - S₀⁻¹ - Sᵀ * S

@[simp]
theorem eprLeft_def (S S₀ : Matrix (Fin d) (Fin d) ℝ) :
    eprLeft S S₀ = 1 - S₀⁻¹ - Sᵀ * S := by rfl

/-- Right boundary coefficient matrix `R = Σ₀⁻¹ + Sᵀ S - I` for the entropy production `N e_N`. -/
def eprRight (S S₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  S₀⁻¹ + Sᵀ * S - 1

@[simp]
theorem eprRight_def (S S₀ : Matrix (Fin d) (Fin d) ℝ) :
    eprRight S S₀ = S₀⁻¹ + Sᵀ * S - 1 := by rfl

/-- Cross-step coefficient matrix `V = S - Sᵀ` for the entropy production `N e_N`. -/
def eprCross (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  S - Sᵀ

@[simp]
theorem eprCross_def (S : Matrix (Fin d) (Fin d) ℝ) :
    eprCross S = S - Sᵀ := by rfl

/-- Quasi-Toeplitz quadratic functional `W_N` up to horizon `N ≥ 1` (written in 0-based time
`X 0, ..., X (N - 1)` matching `X_1, ..., X_N`):
`W_N = (1/2)⟨X_1, L X_1⟩ + (1/2)∑_{n=2}^{N-1} ⟨X_n, U X_n⟩ + (1/2)⟨X_N, R X_N⟩
  + ∑_{n=2}^N ⟨X_n, V X_{n-1}⟩`. -/
def quadraticFunctional {Ω : Type*} (L U R V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (X 0 ω) (L.toEuclideanLin (X 0 ω)) +
    (1 / 2 : ℝ) *
      (∑ k : Fin (N - 2), inner ℝ (X (k.1 + 1) ω) (U.toEuclideanLin (X (k.1 + 1) ω))) +
    (1 / 2 : ℝ) * inner ℝ (X (N - 1) ω) (R.toEuclideanLin (X (N - 1) ω)) +
    ∑ k : Fin (N - 1), inner ℝ (X (k.1 + 1) ω) (V.toEuclideanLin (X k.1 ω))

theorem quadraticFunctional_def {Ω : Type*} (L U R V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    quadraticFunctional L U R V X N = fun ω ↦
      (1 / 2 : ℝ) * inner ℝ (X 0 ω) (L.toEuclideanLin (X 0 ω)) +
        (1 / 2 : ℝ) *
          (∑ k : Fin (N - 2), inner ℝ (X (k.1 + 1) ω) (U.toEuclideanLin (X (k.1 + 1) ω))) +
        (1 / 2 : ℝ) * inner ℝ (X (N - 1) ω) (R.toEuclideanLin (X (N - 1) ω)) +
        ∑ k : Fin (N - 1), inner ℝ (X (k.1 + 1) ω) (V.toEuclideanLin (X k.1 ω)) := by rfl

@[simp]
theorem quadraticFunctional_apply {Ω : Type*} (L U R V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) :
    quadraticFunctional L U R V X N ω =
      (1 / 2 : ℝ) * inner ℝ (X 0 ω) (L.toEuclideanLin (X 0 ω)) +
        (1 / 2 : ℝ) *
          (∑ k : Fin (N - 2), inner ℝ (X (k.1 + 1) ω) (U.toEuclideanLin (X (k.1 + 1) ω))) +
        (1 / 2 : ℝ) * inner ℝ (X (N - 1) ω) (R.toEuclideanLin (X (N - 1) ω)) +
        ∑ k : Fin (N - 1), inner ℝ (X (k.1 + 1) ω) (V.toEuclideanLin (X k.1 ω)) := by rfl

end GaussMarkovPureDefs

section GaussMarkovMeasurableDefs

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A `d`-dimensional centered Gauss–Markov chain `{X_n}_{n ≥ 0}` (corresponding to `{X_n}_{n ≥ 1}`
in 1-based indexing) on `(Ω, P)` with drift matrix `S` and initial covariance `S₀`:
`X_0 ~ N(0, S₀)` and `X_{n+1} = S X_n + G_n` for an i.i.d. sequence `{G_n}` of standard Gaussian
vectors in `ℝ^d` independent of `X_0`. -/
structure IsCenteredGaussMarkovChain (P : Measure Ω) (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- All state variables `X_n` are measurable. -/
  measurable_X : ∀ n : ℕ, Measurable (X n)
  /-- `X_0` has centered multivariate Gaussian law with covariance `S₀`. -/
  hasLaw_zero : HasLaw (X 0) (multivariateGaussian 0 S₀) P
  /-- Existence of i.i.d. standard Gaussian innovations `G_n` independent of `X_0` driving the
  autoregressive recursion `X_{n+1} = S X_n + G_n`. -/
  exists_innovation :
    ∃ G : ℕ → Ω → EuclideanSpace ℝ (Fin d),
      (∀ n : ℕ, Measurable (G n)) ∧
      (∀ n : ℕ, HasLaw (G n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) ∧
      iIndepFun G P ∧
      IndepFun (X 0) (fun ω n ↦ G n ω) P ∧
      ∀ (n : ℕ) (ω : Ω), X (n + 1) ω = S.toEuclideanLin (X n ω) + G n ω

end GaussMarkovMeasurableDefs

/-! ### 2. Rayleigh Infimum and Hermitian Block Tridiagonal Quasi-Toeplitz (HQT) Matrices -/

section HQTDefs

/-- Infimum of the complex Rayleigh quotient `r(A) := inf_{z ≠ 0} Re⟨z, A z⟩ / ⟨z, z⟩` for a
complex square matrix `A` on a finite index type `ι`. -/
def rayleighMin {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  sInf ((fun z : EuclideanSpace ℂ ι ↦ (inner ℂ z (A.toEuclideanLin z)).re / ‖z‖ ^ 2) ''
    {z : EuclideanSpace ℂ ι | z ≠ 0})

theorem rayleighMin_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    rayleighMin A =
      sInf ((fun z : EuclideanSpace ℂ ι ↦ (inner ℂ z (A.toEuclideanLin z)).re / ‖z‖ ^ 2) ''
        {z : EuclideanSpace ℂ ι | z ≠ 0}) := by rfl

/-- Bulk block-tridiagonal Toeplitz matrix `T_N ∈ BL_{N, N}` generated by diagonal block `D` and
subdiagonal block `E`. -/
def hqtBulk {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ :=
  Matrix.of fun (i, a) (j, b) ↦
    if i.1 = j.1 then D a b
    else if i.1 + 1 = j.1 then (Eᴴ) a b
    else if j.1 + 1 = i.1 then E a b
    else 0

theorem hqtBulk_def {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    hqtBulk D E N = Matrix.of fun (i, a) (j, b) ↦
      if i.1 = j.1 then D a b
      else if i.1 + 1 = j.1 then (Eᴴ) a b
      else if j.1 + 1 = i.1 then E a b
      else 0 := by rfl

@[simp]
theorem hqtBulk_apply {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ)
    (p q : Fin N × Fin d) :
    hqtBulk D E N p q =
      if p.1.1 = q.1.1 then D p.2 q.2
      else if p.1.1 + 1 = q.1.1 then (Eᴴ) p.2 q.2
      else if q.1.1 + 1 = p.1.1 then E p.2 q.2
      else 0 := by rfl

/-- Block tridiagonal quasi-Toeplitz matrix `Q_N ∈ BL_{N+2, N+2}` with corner blocks `A`, `B`,
bulk diagonal block `D`, and subdiagonal block `E`. -/
def hqtMatrix {d : ℕ} (A D B E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    Matrix (Fin (N + 2) × Fin d) (Fin (N + 2) × Fin d) ℂ :=
  Matrix.of fun (i, a) (j, b) ↦
    if i.1 = 0 ∧ j.1 = 0 then A a b
    else if i.1 = N + 1 ∧ j.1 = N + 1 then B a b
    else if i.1 = j.1 then D a b
    else if i.1 + 1 = j.1 then (Eᴴ) a b
    else if j.1 + 1 = i.1 then E a b
    else 0

theorem hqtMatrix_def {d : ℕ} (A D B E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    hqtMatrix A D B E N = Matrix.of fun (i, a) (j, b) ↦
      if i.1 = 0 ∧ j.1 = 0 then A a b
      else if i.1 = N + 1 ∧ j.1 = N + 1 then B a b
      else if i.1 = j.1 then D a b
      else if i.1 + 1 = j.1 then (Eᴴ) a b
      else if j.1 + 1 = i.1 then E a b
      else 0 := by rfl

@[simp]
theorem hqtMatrix_apply {d : ℕ} (A D B E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ)
    (p q : Fin (N + 2) × Fin d) :
    hqtMatrix A D B E N p q =
      if p.1.1 = 0 ∧ q.1.1 = 0 then A p.2 q.2
      else if p.1.1 = N + 1 ∧ q.1.1 = N + 1 then B p.2 q.2
      else if p.1.1 = q.1.1 then D p.2 q.2
      else if p.1.1 + 1 = q.1.1 then (Eᴴ) p.2 q.2
      else if q.1.1 + 1 = p.1.1 then E p.2 q.2
      else 0 := by rfl

/-- Predicate characterizing a Hermitian block tridiagonal quasi-Toeplitz (HQT) matrix sequence
`{Q_N}_{N ≥ 1}` generated by Hermitian blocks `A`, `D`, `B` and off-diagonal block `E`. -/
def IsHQTSeq {d : ℕ}
    (Q : (N : ℕ) → Matrix (Fin (N + 2) × Fin d) (Fin (N + 2) × Fin d) ℂ) : Prop :=
  ∃ A D B E : Matrix (Fin d) (Fin d) ℂ,
    A.IsHermitian ∧ D.IsHermitian ∧ B.IsHermitian ∧
    ∀ N : ℕ, 1 ≤ N → Q N = hqtMatrix A D B E N

@[simp]
theorem isHQTSeq_iff {d : ℕ}
    (Q : (N : ℕ) → Matrix (Fin (N + 2) × Fin d) (Fin (N + 2) × Fin d) ℂ) :
    IsHQTSeq Q ↔
      ∃ A D B E : Matrix (Fin d) (Fin d) ℂ,
        A.IsHermitian ∧ D.IsHermitian ∧ B.IsHermitian ∧
        ∀ N : ℕ, 1 ≤ N → Q N = hqtMatrix A D B E N := by rfl

/-- Top-block column embedding `C ∈ BL_{N, 1}` placing `I_d` in block row `0` and `0` elsewhere. -/
def hqtColEmbed (d N : ℕ) : Matrix (Fin N × Fin d) (Fin d) ℂ :=
  Matrix.of fun (i, a) b ↦ if i.1 = 0 ∧ a = b then 1 else 0

@[simp]
theorem hqtColEmbed_apply (d N : ℕ) (p : Fin N × Fin d) (b : Fin d) :
    hqtColEmbed d N p b = if p.1.1 = 0 ∧ p.2 = b then 1 else 0 := by rfl

/-- Bottom-block row projection `R ∈ BL_{1, N}` placing `I_d` in block column `N - 1`. -/
def hqtRowEmbed (d N : ℕ) : Matrix (Fin d) (Fin N × Fin d) ℂ :=
  Matrix.of fun a (j, b) ↦ if j.1 + 1 = N ∧ a = b then 1 else 0

@[simp]
theorem hqtRowEmbed_apply (d N : ℕ) (a : Fin d) (q : Fin N × Fin d) :
    hqtRowEmbed d N a q = if q.1.1 + 1 = N ∧ a = q.2 then 1 else 0 := by rfl

/-- Boundary Schur-complement matrix `S_N ∈ BL_{2, 2}` of `Q_N` with respect to its bulk `T_N`. -/
def hqtBoundary {d : ℕ} (A D B E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
  let C := hqtColEmbed d N
  let R := hqtRowEmbed d N
  let Tinv := (hqtBulk D E N)⁻¹
  Matrix.fromBlocks
    (A - Eᴴ * Cᴴ * Tinv * C * E)
    (-(Eᴴ * Cᴴ * Tinv * Rᴴ * Eᴴ))
    (-(E * R * Tinv * C * E))
    (B - E * R * Tinv * Rᴴ * Eᴴ)

theorem hqtBoundary_def {d : ℕ} (A D B E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    hqtBoundary A D B E N =
      Matrix.fromBlocks
        (A - Eᴴ * (hqtColEmbed d N)ᴴ * (hqtBulk D E N)⁻¹ * hqtColEmbed d N * E)
        (-(Eᴴ * (hqtColEmbed d N)ᴴ * (hqtBulk D E N)⁻¹ * (hqtRowEmbed d N)ᴴ * Eᴴ))
        (-(E * hqtRowEmbed d N * (hqtBulk D E N)⁻¹ * hqtColEmbed d N * E))
        (B - E * hqtRowEmbed d N * (hqtBulk D E N)⁻¹ * (hqtRowEmbed d N)ᴴ * Eᴴ) := by rfl

/-- Matrix symbol `F(θ) := E e^{-iθ} + D + Eᴴ e^{iθ} ∈ ℂ^{d×d}` of a HQT sequence. -/
def hqtSymbol {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Complex.exp (-Complex.I * (θ : ℂ)) • E + D + Complex.exp (Complex.I * (θ : ℂ)) • Eᴴ

theorem hqtSymbol_def {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    hqtSymbol D E θ =
      Complex.exp (-Complex.I * (θ : ℂ)) • E + D + Complex.exp (Complex.I * (θ : ℂ)) • Eᴴ := by
  rfl

@[simp]
theorem hqtSymbol_apply {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) (a b : Fin d) :
    hqtSymbol D E θ a b =
      Complex.exp (-Complex.I * (θ : ℂ)) * E a b + D a b +
        Complex.exp (Complex.I * (θ : ℂ)) * (Eᴴ) a b := by
  simp [hqtSymbol_def, add_assoc]

/-- Infimum `inf_{θ ∈ [0, 2π]} r(F(θ))` of the Rayleigh quotient of the symbol `F`. -/
def hqtSymbolInf {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf ((fun θ : ℝ ↦ rayleighMin (hqtSymbol D E θ)) '' Set.Icc 0 (2 * Real.pi))

theorem hqtSymbolInf_def {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) :
    hqtSymbolInf D E =
      sInf ((fun θ : ℝ ↦ rayleighMin (hqtSymbol D E θ)) '' Set.Icc 0 (2 * Real.pi)) := by rfl

/-- Inverse-symbol Fourier coefficient `Φ(n) := (1 / 2π) ∫_0^{2π} F(θ)⁻¹ e^{-i n θ} dθ`. -/
def hqtInvFourier {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (n : ℤ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (hqtSymbol D E θ)⁻¹ a b * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))

theorem hqtInvFourier_def {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (n : ℤ) :
    hqtInvFourier D E n = Matrix.of fun a b ↦
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (hqtSymbol D E θ)⁻¹ a b * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by rfl

@[simp]
theorem hqtInvFourier_apply {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (n : ℤ) (a b : Fin d) :
    hqtInvFourier D E n a b =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (hqtSymbol D E θ)⁻¹ a b * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by rfl

/-- Auxiliary matrix `H := I - E Φ(1)` of a HQT sequence. -/
def hqtH {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  1 - E * hqtInvFourier D E 1

theorem hqtH_def {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) :
    hqtH D E = 1 - E * hqtInvFourier D E 1 := by rfl

/-- Auxiliary matrix `K := I - Φ(1) E` of a HQT sequence. -/
def hqtK {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  1 - hqtInvFourier D E 1 * E

theorem hqtK_def {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) :
    hqtK D E = 1 - hqtInvFourier D E 1 * E := by rfl

/-- Upper-left limit boundary block `L := A - Eᴴ Φ(0) H⁻¹ E`. -/
def hqtLimitLeft {d : ℕ} (A D E : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A - Eᴴ * hqtInvFourier D E 0 * (hqtH D E)⁻¹ * E

theorem hqtLimitLeft_def {d : ℕ} (A D E : Matrix (Fin d) (Fin d) ℂ) :
    hqtLimitLeft A D E = A - Eᴴ * hqtInvFourier D E 0 * (hqtH D E)⁻¹ * E := by rfl

/-- Lower-right limit boundary block `R := B - E K⁻¹ Φ(0) Eᴴ`. -/
def hqtLimitRight {d : ℕ} (D B E : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  B - E * (hqtK D E)⁻¹ * hqtInvFourier D E 0 * Eᴴ

theorem hqtLimitRight_def {d : ℕ} (D B E : Matrix (Fin d) (Fin d) ℂ) :
    hqtLimitRight D B E = B - E * (hqtK D E)⁻¹ * hqtInvFourier D E 0 * Eᴴ := by rfl

/-- Limit boundary matrix `S_∞ := diag(L, R) ∈ BL_{2, 2}` of a HQT sequence. -/
def hqtLimitBoundary {d : ℕ} (A D B E : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
  Matrix.fromBlocks (hqtLimitLeft A D E) 0 0 (hqtLimitRight D B E)

theorem hqtLimitBoundary_def {d : ℕ} (A D B E : Matrix (Fin d) (Fin d) ℂ) :
    hqtLimitBoundary A D B E =
      Matrix.fromBlocks (hqtLimitLeft A D E) 0 0 (hqtLimitRight D B E) := by rfl

end HQTDefs

/-! ### 3. Precision/Quadratic Matrices, Spectral Symbol, CGF, Effective Domain, and Rate Function
-/

section SpectralAndRateDefs

variable {d : ℕ}

/-- Precision matrix `Σ_N⁻¹ ∈ BL_{N+2, N+2}` of the Gauss–Markov trajectory `(X_1, ..., X_{N+2})`.
-/
def invTrajectoryCov (S S₀ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    Matrix (Fin (N + 2) × Fin d) (Fin (N + 2) × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if i.1 = 0 ∧ j.1 = 0 then (S₀⁻¹ + Sᵀ * S) a b
    else if i.1 = N + 1 ∧ j.1 = N + 1 then (1 : Matrix (Fin d) (Fin d) ℝ) a b
    else if i.1 = j.1 then (1 + Sᵀ * S) a b
    else if i.1 + 1 = j.1 then (-Sᵀ) a b
    else if j.1 + 1 = i.1 then (-S) a b
    else 0

@[simp]
theorem invTrajectoryCov_apply (S S₀ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (p q : Fin (N + 2) × Fin d) :
    invTrajectoryCov S S₀ N p q =
      if p.1.1 = 0 ∧ q.1.1 = 0 then (S₀⁻¹ + Sᵀ * S) p.2 q.2
      else if p.1.1 = N + 1 ∧ q.1.1 = N + 1 then (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
      else if p.1.1 = q.1.1 then (1 + Sᵀ * S) p.2 q.2
      else if p.1.1 + 1 = q.1.1 then (-Sᵀ) p.2 q.2
      else if q.1.1 + 1 = p.1.1 then (-S) p.2 q.2
      else 0 := by rfl

/-- Symmetric block-tridiagonal matrix `M_N ∈ BL_{N+2, N+2}` representing the quadratic form
`W_{N+2} = (1/2)⟨X, M_N X⟩`. -/
def quadMatrix (L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    Matrix (Fin (N + 2) × Fin d) (Fin (N + 2) × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if i.1 = 0 ∧ j.1 = 0 then L a b
    else if i.1 = N + 1 ∧ j.1 = N + 1 then R a b
    else if i.1 = j.1 then U a b
    else if i.1 + 1 = j.1 then (Vᵀ) a b
    else if j.1 + 1 = i.1 then V a b
    else 0

@[simp]
theorem quadMatrix_apply (L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (p q : Fin (N + 2) × Fin d) :
    quadMatrix L U R V N p q =
      if p.1.1 = 0 ∧ q.1.1 = 0 then L p.2 q.2
      else if p.1.1 = N + 1 ∧ q.1.1 = N + 1 then R p.2 q.2
      else if p.1.1 = q.1.1 then U p.2 q.2
      else if p.1.1 + 1 = q.1.1 then (Vᵀ) p.2 q.2
      else if q.1.1 + 1 = p.1.1 then V p.2 q.2
      else 0 := by rfl

/-- Spectral symbol `F_λ(θ) := (I - Sᵀ e^{iθ})(I - S e^{-iθ}) - λ (U + V e^{-iθ} + Vᵀ e^{iθ})`. -/
def symbolMatrix (S U V : Matrix (Fin d) (Fin d) ℝ) (lam θ : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  let Sc := toComplexMatrix S
  let Uc := toComplexMatrix U
  let Vc := toComplexMatrix V
  let ei := Complex.exp (Complex.I * (θ : ℂ))
  let emi := Complex.exp (-Complex.I * (θ : ℂ))
  (1 - ei • Scᴴ) * (1 - emi • Sc) - (lam : ℂ) • (Uc + emi • Vc + ei • Vcᴴ)

theorem symbolMatrix_def (S U V : Matrix (Fin d) (Fin d) ℝ) (lam θ : ℝ) :
    symbolMatrix S U V lam θ =
      (1 - Complex.exp (Complex.I * (θ : ℂ)) • (toComplexMatrix S)ᴴ) *
        (1 - Complex.exp (-Complex.I * (θ : ℂ)) • toComplexMatrix S) -
      (lam : ℂ) • (toComplexMatrix U +
        Complex.exp (-Complex.I * (θ : ℂ)) • toComplexMatrix V +
        Complex.exp (Complex.I * (θ : ℂ)) • (toComplexMatrix V)ᴴ) := by rfl

/-- Minimum Rayleigh quotient `f_λ := inf_{θ ∈ [0, 2π]} inf_{z ≠ 0} Re⟨z, F_λ(θ) z⟩ / ⟨z, z⟩`. -/
def symbolInf (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : ℝ :=
  sInf ((fun θ : ℝ ↦ rayleighMin (symbolMatrix S U V lam θ)) '' Set.Icc 0 (2 * Real.pi))

theorem symbolInf_def (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    symbolInf S U V lam =
      sInf ((fun θ : ℝ ↦ rayleighMin (symbolMatrix S U V lam θ)) '' Set.Icc 0 (2 * Real.pi)) := by
  rfl

/-- Asymptotic cumulant generating function
`φ(λ) := -(1 / (4π)) ∫_0^{2π} ln det F_λ(θ) dθ`. -/
def asymptoticCGF (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : ℝ :=
  -(1 / (4 * Real.pi)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ((symbolMatrix S U V lam θ).det.re)

theorem asymptoticCGF_def (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    asymptoticCGF S U V lam =
      -(1 / (4 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ((symbolMatrix S U V lam θ).det.re) := by rfl

/-- Inverse-symbol Fourier coefficient `Φ_λ(n) := (1 / (2π)) ∫_0^{2π} F_λ(θ)⁻¹ e^{-i n θ} dθ`. -/
def invSymbolFourier (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (n : ℤ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (symbolMatrix S U V lam θ)⁻¹ a b * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))

theorem invSymbolFourier_def (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (n : ℤ) :
    invSymbolFourier S U V lam n = Matrix.of fun a b ↦
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (symbolMatrix S U V lam θ)⁻¹ a b * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rfl

@[simp]
theorem invSymbolFourier_apply (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (n : ℤ)
    (a b : Fin d) :
    invSymbolFourier S U V lam n a b =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (symbolMatrix S U V lam θ)⁻¹ a b * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rfl

/-- Auxiliary matrix `H_λ := I + (S + λ V) Φ_λ(1) ∈ ℂ^{d×d}`. -/
def techH (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  1 + toComplexMatrix (S + lam • V) * invSymbolFourier S U V lam 1

theorem techH_def (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    techH S U V lam = 1 + toComplexMatrix (S + lam • V) * invSymbolFourier S U V lam 1 := by rfl

/-- Auxiliary matrix `K_λ := I + Φ_λ(1) (S + λ V) ∈ ℂ^{d×d}`. -/
def techK (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  1 + invSymbolFourier S U V lam 1 * toComplexMatrix (S + lam • V)

theorem techK_def (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    techK S U V lam = 1 + invSymbolFourier S U V lam 1 * toComplexMatrix (S + lam • V) := by rfl

/-- Left limit boundary matrix
`L_λ := Σ₀⁻¹ + Sᵀ S - λ L - (Sᵀ + λ Vᵀ) Φ_λ(0) H_λ⁻¹ (S + λ V) ∈ ℂ^{d×d}`. -/
def boundaryLeft (S S₀ L U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  toComplexMatrix (S₀⁻¹ + Sᵀ * S - lam • L) -
    (toComplexMatrix (S + lam • V))ᴴ * invSymbolFourier S U V lam 0 *
      (techH S U V lam)⁻¹ * toComplexMatrix (S + lam • V)

theorem boundaryLeft_def (S S₀ L U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    boundaryLeft S S₀ L U V lam =
      toComplexMatrix (S₀⁻¹ + Sᵀ * S - lam • L) -
        (toComplexMatrix (S + lam • V))ᴴ * invSymbolFourier S U V lam 0 *
          (techH S U V lam)⁻¹ * toComplexMatrix (S + lam • V) := by rfl

/-- Right limit boundary matrix
`R_λ := I - λ R - (S + λ V) K_λ⁻¹ Φ_λ(0) (Sᵀ + λ Vᵀ) ∈ ℂ^{d×d}`. -/
def boundaryRight (S U R V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  toComplexMatrix (1 - lam • R) -
    toComplexMatrix (S + lam • V) * (techK S U V lam)⁻¹ *
      invSymbolFourier S U V lam 0 * (toComplexMatrix (S + lam • V))ᴴ

theorem boundaryRight_def (S U R V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    boundaryRight S U R V lam =
      toComplexMatrix (1 - lam • R) -
        toComplexMatrix (S + lam • V) * (techK S U V lam)⁻¹ *
          invSymbolFourier S U V lam 0 * (toComplexMatrix (S + lam • V))ᴴ := by rfl

/-- Effective positivity set `Λ := {λ ∈ ℝ | f_λ > 0 ∧ L_λ ≻ 0 ∧ R_λ ≻ 0}`. -/
def effectiveDomainSet (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {lam : ℝ | 0 < symbolInf S U V lam ∧
    (boundaryLeft S S₀ L U V lam).PosDef ∧
    (boundaryRight S U R V lam).PosDef}

@[simp]
theorem mem_effectiveDomainSet_iff (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    lam ∈ effectiveDomainSet S S₀ L U R V ↔
      0 < symbolInf S U V lam ∧
        (boundaryLeft S S₀ L U V lam).PosDef ∧
        (boundaryRight S U R V lam).PosDef := by rfl

/-- Lower effective-domain endpoint `λ_- := inf Λ ∈ [-∞, +∞]`. -/
def lambdaMinus (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) : EReal :=
  sInf (((↑) : ℝ → EReal) '' effectiveDomainSet S S₀ L U R V)

theorem lambdaMinus_def (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    lambdaMinus S S₀ L U R V =
      sInf (((↑) : ℝ → EReal) '' effectiveDomainSet S S₀ L U R V) := by rfl

/-- Upper effective-domain endpoint `λ_+ := sup Λ ∈ [-∞, +∞]`. -/
def lambdaPlus (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) : EReal :=
  sSup (((↑) : ℝ → EReal) '' effectiveDomainSet S S₀ L U R V)

theorem lambdaPlus_def (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    lambdaPlus S S₀ L U R V =
      sSup (((↑) : ℝ → EReal) '' effectiveDomainSet S S₀ L U R V) := by rfl

/-- Open effective interval `(λ_-, λ_+) := {λ ∈ ℝ | λ_- < λ < λ_+}`. -/
def openEffectiveDomain (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧ (lam : EReal) < lambdaPlus S S₀ L U R V}

@[simp]
theorem mem_openEffectiveDomain_iff (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    lam ∈ openEffectiveDomain S S₀ L U R V ↔
      lambdaMinus S S₀ L U R V < (lam : EReal) ∧
        (lam : EReal) < lambdaPlus S S₀ L U R V := by rfl

/-- Rate function `I(w) := sup_{λ ∈ (λ_-, λ_+)} {w λ - φ(λ)}` valued in `ℝ≥0∞` (matching
`TauCeti.Probability.HasLDP` and `TauCeti.Probability.IsGoodRateFunction`; since `0 ∈ (λ_-, λ_+)`
and `φ(0) = 0`, the supremum in `[-∞, +∞]` is always nonnegative). -/
def rateFunction (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (w : ℝ) : ℝ≥0∞ :=
  sSup ((fun lam : ℝ ↦ ENNReal.ofReal (w * lam - asymptoticCGF S U V lam)) ''
    openEffectiveDomain S S₀ L U R V)

theorem rateFunction_def (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (w : ℝ) :
    rateFunction S S₀ L U R V w =
      sSup ((fun lam : ℝ ↦ ENNReal.ofReal (w * lam - asymptoticCGF S U V lam)) ''
        openEffectiveDomain S S₀ L U R V) := by rfl

/-- Entropy-production symbol `F_λ(θ)` associated with `L = I - Σ₀⁻¹ - Sᵀ S`, `U = 0`,
`R = Σ₀⁻¹ + Sᵀ S - I`, `V = S - Sᵀ`. -/
def eprSymbolMatrix (S : Matrix (Fin d) (Fin d) ℝ) (lam θ : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  symbolMatrix S 0 (eprCross S) lam θ

theorem eprSymbolMatrix_def (S : Matrix (Fin d) (Fin d) ℝ) (lam θ : ℝ) :
    eprSymbolMatrix S lam θ = symbolMatrix S 0 (eprCross S) lam θ := by rfl

/-- Entropy-production lower endpoint `λ_-` associated with `e_N`. -/
def eprLambdaMinus (S S₀ : Matrix (Fin d) (Fin d) ℝ) : EReal :=
  lambdaMinus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S)

theorem eprLambdaMinus_def (S S₀ : Matrix (Fin d) (Fin d) ℝ) :
    eprLambdaMinus S S₀ = lambdaMinus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) := by
  rfl

/-- Entropy-production upper endpoint `λ_+` associated with `e_N`. -/
def eprLambdaPlus (S S₀ : Matrix (Fin d) (Fin d) ℝ) : EReal :=
  lambdaPlus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S)

theorem eprLambdaPlus_def (S S₀ : Matrix (Fin d) (Fin d) ℝ) :
    eprLambdaPlus S S₀ = lambdaPlus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) := by rfl

/-- Entropy-production rate function `I` associated with `e_N`. -/
def eprRateFunction (S S₀ : Matrix (Fin d) (Fin d) ℝ) (w : ℝ) : ℝ≥0∞ :=
  rateFunction S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) w

theorem eprRateFunction_def (S S₀ : Matrix (Fin d) (Fin d) ℝ) (w : ℝ) :
    eprRateFunction S S₀ w =
      rateFunction S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) w := by rfl

end SpectralAndRateDefs

/-! ### 4. Exponentially Tilted Measure and Fenchel–Legendre Transform -/

section TiltingDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exponentially tilted probability measure `dP_{η, N} / dP := e^{η W_N} / E[e^{η W_N}]`. -/
def tiltedProb (P : Measure Ω) (W : ℕ → Ω → ℝ) (η : ℝ) (N : ℕ) : Measure Ω :=
  P.tilted (fun ω ↦ η * W N ω)

theorem tiltedProb_def (P : Measure Ω) (W : ℕ → Ω → ℝ) (η : ℝ) (N : ℕ) :
    tiltedProb P W η N = P.tilted (fun ω ↦ η * W N ω) := by rfl

/-- Upper asymptotic cumulant generating function under `P_{η, N}`:
`φ_η(λ) := limsup_{N → ∞} (1 / N) ln E_{η, N}[e^{λ W_N}] ∈ [-∞, +∞]`. -/
def tiltedLimsupCGF (P : Measure Ω) (W : ℕ → Ω → ℝ) (η lam : ℝ) : EReal :=
  limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * W N ω)) ∂tiltedProb P W η N)) atTop

theorem tiltedLimsupCGF_def (P : Measure Ω) (W : ℕ → Ω → ℝ) (η lam : ℝ) :
    tiltedLimsupCGF P W η lam =
      limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * W N ω)) ∂tiltedProb P W η N)) atTop :=
  by rfl

/-- Fenchel–Legendre transform `I_η(w) := sup_{λ ∈ ℝ} {w λ - φ_η(λ)}` valued in `ℝ≥0∞`. -/
def tiltedRate (P : Measure Ω) (W : ℕ → Ω → ℝ) (η w : ℝ) : ℝ≥0∞ :=
  ⨆ lam : ℝ, (((w * lam : ℝ) : EReal) - tiltedLimsupCGF P W η lam).toENNReal

theorem tiltedRate_def (P : Measure Ω) (W : ℕ → Ω → ℝ) (η w : ℝ) :
    tiltedRate P W η w =
      ⨆ lam : ℝ, (((w * lam : ℝ) : EReal) - tiltedLimsupCGF P W η lam).toENNReal := by rfl

end TiltingDefs

end Papers.arxiv_2204_08059
