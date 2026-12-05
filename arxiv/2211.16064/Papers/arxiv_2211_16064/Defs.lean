module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Andrey Y. Lokhov, Melvyn
   Tyloo, Marc Vuffray, "Locating the source of forced oscillations in transmission power
   grids", arXiv:2211.16064 (v1), https://arxiv.org/abs/2211.16064, DOI:
   https://doi.org/10.1103/PRXEnergy.2.023009. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions for SALO Forced Oscillation Localization

Core definitions and definitional APIs for the System Agnostic Localization of Oscillations
(SALO) framework (`arXiv:2211.16064v1`, *Methods* and *Supplementary Information* S1–S3).

## Main declarations

- `Papers.arxiv_2211_16064.weightedLaplacian`: Susceptance-weighted negative-semidefinite
  grid Laplacian matrix (`eq:swing`, `eq:dyn`).
- `Papers.arxiv_2211_16064.swingStateMatrix`: First-order block state-space matrix
  $\begin{pmatrix} 0 & I \\ M^{-1} L & -M^{-1} D \end{pmatrix}$ (`eq:dyn`).
- `Papers.arxiv_2211_16064.swingDrift`: Deterministic second-order linearized swing vector
  field (`eq:swing`).
- `Papers.arxiv_2211_16064.naiveNegLogLikelihood`: Discrete-time Gaussian negative
  log-likelihood objective $L(A, \gamma, l, k, \phi)$ (`eq:L_naive`).
- `Papers.arxiv_2211_16064.dftPoint`: Normalized discrete Fourier transform at frequency
  bin $k$ (`eq:likelihood_app_term1`–`eq:likelihood_app_term3`).
- `Papers.arxiv_2211_16064.empCovXX`, `Papers.arxiv_2211_16064.empCovXDelta`: Empirical
  state covariance $\Sigma_0$ and state-increment cross-covariance $\Sigma_1$.
- `Papers.arxiv_2211_16064.dftCovMatrix`, `Papers.arxiv_2211_16064.dftCrossRow`,
  `Papers.arxiv_2211_16064.dftResidualPower`: Frequency-domain quadratic statistics
  $F(k)$, $f_l(k)$, and $g_l(k)$.
- `Papers.arxiv_2211_16064.saloRadicand`: Squared frequency-domain residual norm
  $\mathrm{Tr}(A_{l,\cdot}^\top A_{l,\cdot} F(k)) - 2 f_l(k) A_{l,\cdot}^\top + g_l(k)$.
- `Papers.arxiv_2211_16064.saloObjective`: Phase-marginalized partial negative
  log-likelihood $L_{\mathrm{SALO}}(A, \gamma, l, k)$ (`eq:L0_smart`, `eq:SALO_app`).
- `Papers.arxiv_2211_16064.saloRelaxedObjective`: Spatially relaxed objective
  $L_{\mathrm{SALOr}}(A, \bm{\gamma}, k)$ (`eq:L1_smart`, `eq:SALO_relaxed_app`).
- `Papers.arxiv_2211_16064.saloRelaxedUnscaledPaper`: Unscaled relaxed expression from
  `eq:L1_smart` / `eq:SALO_relaxed_app` omitting the factor of $2$ in the cross-term.
- `Papers.arxiv_2211_16064.threeNodeTestMatrix`: Explicit $6 \times 6$ state matrix for
  the three-node resonance benchmark (`eq:3nodes`).

## Source correspondence

- `final-arxiv.tex`, Methods (`eq:dynamics_linear_formulation`, `dyn_disc`, `eq:L_naive`,
  `eq:L0_smart`, `eq:L1_smart`)
- `final-arxiv.tex`, Appendix S1 (`app:swing_equations`, `eq:swing`, `eq:dyn`)
- `final-arxiv.tex`, Appendix S2 (`app:test_cases_details`, `eq:3nodes`)
- `final-arxiv.tex`, Appendix S3 (`app:derivation`, `eq:SALO_app`, `eq:SALO_app_equiv`,
  `eq:SALO_relaxed_app`)
-/

@[expose] public section

namespace Papers.arxiv_2211_16064

open scoped BigOperators Matrix

section SwingSystem

/-- Susceptance-weighted negative-semidefinite Laplacian matrix $L$ of an $n$-node grid,
with off-diagonal entries $L_{ij} = b_{ij}$ ($i \ne j$) and diagonal entries
$L_{ii} = -\sum_{k \ne i} b_{ik}$. -/
noncomputable def weightedLaplacian {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, b i k else b i j

theorem weightedLaplacian_def {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) :
    weightedLaplacian b =
      Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, b i k else b i j :=
  rfl

@[simp]
theorem weightedLaplacian_apply_diag {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    weightedLaplacian b i i = -∑ k ∈ Finset.univ.erase i, b i k := by
  simp [weightedLaplacian]

@[simp]
theorem weightedLaplacian_apply_ne {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    weightedLaplacian b i j = b i j := by
  simp [weightedLaplacian, hij]

/-- First-order block state-space matrix
$\bm{A} = \begin{pmatrix} \bm{0} & \mathbb{I}_n \\ \bm{M}^{-1}\bm{L} & -\bm{M}^{-1}\bm{D}
\end{pmatrix}$ for inertias $m_i$, dampings $d_i$, and susceptance matrix $b_{ij}$. -/
noncomputable def swingStateMatrix {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ)
    (Matrix.diagonal (fun i ↦ (m i)⁻¹) * weightedLaplacian b)
    (-Matrix.diagonal (fun i ↦ (m i)⁻¹ * d i))

theorem swingStateMatrix_def {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ) :
    swingStateMatrix m d b =
      Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ)
        (Matrix.diagonal (fun i ↦ (m i)⁻¹) * weightedLaplacian b)
        (-Matrix.diagonal (fun i ↦ (m i)⁻¹ * d i)) :=
  rfl

@[simp]
theorem swingStateMatrix_apply₁₁ {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    swingStateMatrix m d b (Sum.inl i) (Sum.inl j) = 0 := by
  simp [swingStateMatrix]

@[simp]
theorem swingStateMatrix_apply₁₂ {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    swingStateMatrix m d b (Sum.inl i) (Sum.inr j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  simp [swingStateMatrix]

@[simp]
theorem swingStateMatrix_apply₂₁ {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    swingStateMatrix m d b (Sum.inr i) (Sum.inl j) =
      (m i)⁻¹ * weightedLaplacian b i j := by
  simp [swingStateMatrix, Matrix.mul_apply, Matrix.diagonal_apply]

@[simp]
theorem swingStateMatrix_apply₂₂ {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    swingStateMatrix m d b (Sum.inr i) (Sum.inr j) =
      if i = j then -((m i)⁻¹ * d i) else 0 := by
  simp [swingStateMatrix, Matrix.diagonal_apply]

/-- Deterministic second-order linearized swing vector field
$(\dot{\theta}_i, \dot{\omega}_i) = (\omega_i, m_i^{-1}(-\sum_j b_{ij}(\theta_i - \theta_j)
- d_i \omega_i))$. -/
noncomputable def swingDrift {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ)
    (θ ω : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (ω, fun i ↦ (m i)⁻¹ * (-∑ j : Fin n, b i j * (θ i - θ j) - d i * ω i))

theorem swingDrift_def {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ)
    (θ ω : Fin n → ℝ) :
    swingDrift m d b θ ω =
      (ω, fun i ↦ (m i)⁻¹ * (-∑ j : Fin n, b i j * (θ i - θ j) - d i * ω i)) :=
  rfl

@[simp]
theorem swingDrift_fst {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ)
    (θ ω : Fin n → ℝ) :
    (swingDrift m d b θ ω).1 = ω :=
  rfl

@[simp]
theorem swingDrift_snd_apply {n : ℕ} (m d : Fin n → ℝ) (b : Matrix (Fin n) (Fin n) ℝ)
    (θ ω : Fin n → ℝ) (i : Fin n) :
    (swingDrift m d b θ ω).2 i =
      (m i)⁻¹ * (-∑ j : Fin n, b i j * (θ i - θ j) - d i * ω i) :=
  rfl

/-- Explicit $6 \times 6$ state matrix for the three-node resonance benchmark (`eq:3nodes`). -/
noncomputable def threeNodeTestMatrix : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix.of fun i j : Fin 3 ↦
      match i.val, j.val with
      | 0, 0 => -(417 / 17 : ℝ)
      | 0, 1 => (40 / 17 : ℝ)
      | 0, 2 => -(40 / 17 : ℝ)
      | 1, 0 => (40 / 17 : ℝ)
      | 1, 1 => -(21 / 17 : ℝ)
      | 1, 2 => (4 / 17 : ℝ)
      | 2, 0 => -(40 / 17 : ℝ)
      | 2, 1 => (4 / 17 : ℝ)
      | 2, 2 => -(21 / 17 : ℝ)
      | _, _ => 0)
    (-Matrix.diagonal (![(1 / 10 : ℝ), 1, 10]))

theorem threeNodeTestMatrix_def :
    threeNodeTestMatrix =
      Matrix.fromBlocks 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
        (Matrix.of fun i j : Fin 3 ↦
          match i.val, j.val with
          | 0, 0 => -(417 / 17 : ℝ)
          | 0, 1 => (40 / 17 : ℝ)
          | 0, 2 => -(40 / 17 : ℝ)
          | 1, 0 => (40 / 17 : ℝ)
          | 1, 1 => -(21 / 17 : ℝ)
          | 1, 2 => (4 / 17 : ℝ)
          | 2, 0 => -(40 / 17 : ℝ)
          | 2, 1 => (4 / 17 : ℝ)
          | 2, 2 => -(21 / 17 : ℝ)
          | _, _ => 0)
        (-Matrix.diagonal (![(1 / 10 : ℝ), 1, 10])) :=
  rfl

end SwingSystem

section SALOObjectives

/-- Discrete-time Gaussian negative log-likelihood objective
$L(A, \gamma, l, k, \phi) = \frac{1}{N} \sum_{j=0}^{N-1}
\|\Delta_{t_j} - A X_{t_j} - \gamma e_l \mathrm{Re}(e^{2\pi i (\frac{k}{N} j + \phi)})\|^2$
(`eq:L_naive`). -/
noncomputable def naiveNegLogLikelihood {N d : ℕ}
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ) (l : Fin d) (k : ℤ) (φ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N,
    ‖Δ j - WithLp.toLp 2 (A *ᵥ (X j).ofLp) -
      EuclideanSpace.single l
        (γ * (Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re)‖ ^ 2

theorem naiveNegLogLikelihood_def {N d : ℕ}
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ) (l : Fin d) (k : ℤ) (φ : ℝ) :
    naiveNegLogLikelihood X Δ A γ l k φ =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        ‖Δ j - WithLp.toLp 2 (A *ᵥ (X j).ofLp) -
          EuclideanSpace.single l
            (γ * (Complex.exp (2 * Real.pi * Complex.I *
              (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re)‖ ^ 2 :=
  rfl

/-- Normalized discrete Fourier transform $\widetilde{\bm{Y}}(k) =
\frac{1}{\sqrt{N}} \sum_{j=0}^{N-1} e^{2\pi i \frac{k}{N} j} \bm{Y}_{t_j}$ at bin $k$. -/
noncomputable def dftPoint {N d : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin d))
    (k : ℤ) (a : Fin d) : ℂ :=
  ((Real.sqrt N : ℂ))⁻¹ * ∑ j : Fin N,
    Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ))) *
      ((Y j a : ℝ) : ℂ)

theorem dftPoint_def {N d : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℤ) (a : Fin d) :
    dftPoint Y k a =
      ((Real.sqrt N : ℂ))⁻¹ * ∑ j : Fin N,
        Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) / (N : ℝ)) * (j.val : ℝ))) * ((Y j a : ℝ) : ℂ) :=
  rfl

/-- Empirical state covariance matrix
$\Sigma_0 = \frac{1}{N} \sum_{j=0}^{N-1} X_{t_j} X_{t_j}^\top$. -/
noncomputable def empCovXX {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, X j a * X j b

theorem empCovXX_def {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    empCovXX X = Matrix.of fun a b ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, X j a * X j b :=
  rfl

@[simp]
theorem empCovXX_apply {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    empCovXX X a b = (N : ℝ)⁻¹ * ∑ j : Fin N, X j a * X j b :=
  rfl

/-- Empirical state-increment cross-covariance matrix
$\Sigma_1 = \frac{1}{N} \sum_{j=0}^{N-1} X_{t_j} \Delta_{t_j}^\top$. -/
noncomputable def empCovXDelta {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, X j a * Δ j b

theorem empCovXDelta_def {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) :
    empCovXDelta X Δ = Matrix.of fun a b ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, X j a * Δ j b :=
  rfl

@[simp]
theorem empCovXDelta_apply {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    empCovXDelta X Δ a b = (N : ℝ)⁻¹ * ∑ j : Fin N, X j a * Δ j b :=
  rfl

/-- Frequency-domain Hermitian real covariance matrix
$F(k) = \mathrm{Re}(\widetilde{\bm{X}}(k)\widetilde{\bm{X}}(k)^\dagger)$. -/
noncomputable def dftCovMatrix {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (k : ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ (dftPoint X k a * star (dftPoint X k b)).re

theorem dftCovMatrix_def {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℤ) :
    dftCovMatrix X k = Matrix.of fun a b ↦ (dftPoint X k a * star (dftPoint X k b)).re :=
  rfl

@[simp]
theorem dftCovMatrix_apply {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (a b : Fin d) :
    dftCovMatrix X k a b = (dftPoint X k a * star (dftPoint X k b)).re :=
  rfl

/-- Frequency-domain cross-spectrum row vector
$f_l(k) = \mathrm{Re}([\widetilde{\bm{\Delta}}(k)]_l \widetilde{\bm{X}}(k)^\dagger)$. -/
noncomputable def dftCrossRow {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (l : Fin d) (k : ℤ) (a : Fin d) : ℝ :=
  (dftPoint Δ k l * star (dftPoint X k a)).re

theorem dftCrossRow_def {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (l : Fin d) (k : ℤ) (a : Fin d) :
    dftCrossRow X Δ l k a = (dftPoint Δ k l * star (dftPoint X k a)).re :=
  rfl

/-- Frequency-domain increment power $g_l(k) = |[\widetilde{\bm{\Delta}}(k)]_l|^2$. -/
noncomputable def dftResidualPower {N d : ℕ} (Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (l : Fin d) (k : ℤ) : ℝ :=
  Complex.normSq (dftPoint Δ k l)

theorem dftResidualPower_def {N d : ℕ} (Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (l : Fin d) (k : ℤ) :
    dftResidualPower Δ l k = Complex.normSq (dftPoint Δ k l) :=
  rfl

/-- Row extraction $A_{l,\cdot}$ as a $1 \times d$ matrix. -/
def rowMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d) :
    Matrix (Fin 1) (Fin d) ℝ :=
  Matrix.of fun _ a ↦ A l a

theorem rowMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d) :
    rowMatrix A l = Matrix.of fun _ a ↦ A l a :=
  rfl

@[simp]
theorem rowMatrix_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d)
    (i : Fin 1) (a : Fin d) :
    rowMatrix A l i a = A l a :=
  rfl

/-- Frequency-domain residual quadratic form
$\mathrm{Tr}(A_{l,\cdot}^\top A_{l,\cdot} F(k)) - 2 f_l(k) A_{l,\cdot}^\top + g_l(k)$. -/
noncomputable def saloRadicand {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d) (k : ℤ) : ℝ :=
  Matrix.trace ((rowMatrix A l)ᵀ * rowMatrix A l * dftCovMatrix X k) -
    2 * ∑ a : Fin d, dftCrossRow X Δ l k a * A l a + dftResidualPower Δ l k

theorem saloRadicand_def {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d) (k : ℤ) :
    saloRadicand X Δ A l k =
      Matrix.trace ((rowMatrix A l)ᵀ * rowMatrix A l * dftCovMatrix X k) -
        2 * ∑ a : Fin d, dftCrossRow X Δ l k a * A l a + dftResidualPower Δ l k :=
  rfl

/-- Phase-marginalized SALO partial negative log-likelihood objective
$L_{\mathrm{SALO}}(A, \gamma, l, k) = \mathrm{Tr}(A^\top A \Sigma_0) - 2 \mathrm{Tr}(A \Sigma_1) +
\frac{1}{2} \gamma^2 - \frac{2\gamma}{\sqrt{N}} \sqrt{\mathrm{saloRadicand}(X, \Delta, A, l, k)}$
(`eq:L0_smart`, `eq:SALO_app`). -/
noncomputable def saloObjective {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) (l : Fin d) (k : ℤ) : ℝ :=
  Matrix.trace (Aᵀ * A * empCovXX X) - 2 * Matrix.trace (A * empCovXDelta X Δ) +
    (1 / 2 : ℝ) * γ ^ 2 -
    (2 * γ / Real.sqrt N) * Real.sqrt (saloRadicand X Δ A l k)

theorem saloObjective_def {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) (l : Fin d) (k : ℤ) :
    saloObjective X Δ A γ l k =
      Matrix.trace (Aᵀ * A * empCovXX X) - 2 * Matrix.trace (A * empCovXDelta X Δ) +
        (1 / 2 : ℝ) * γ ^ 2 -
        (2 * γ / Real.sqrt N) * Real.sqrt (saloRadicand X Δ A l k) :=
  rfl

/-- Spatially relaxed SALO objective $L_{\mathrm{SALOr}}(A, \bm{\gamma}, k)$ with the
corrected factor of $2$ in the linear cross-term inside each node's radical. -/
noncomputable def saloRelaxedObjective {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (γ : Fin d → ℝ) (k : ℤ) : ℝ :=
  Matrix.trace (Aᵀ * A * empCovXX X) - 2 * Matrix.trace (A * empCovXDelta X Δ) +
    ∑ l : Fin d, ((γ l) ^ 2 / 2 - (2 * γ l / Real.sqrt N) * Real.sqrt (saloRadicand X Δ A l k))

theorem saloRelaxedObjective_def {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (γ : Fin d → ℝ) (k : ℤ) :
    saloRelaxedObjective X Δ A γ k =
      Matrix.trace (Aᵀ * A * empCovXX X) - 2 * Matrix.trace (A * empCovXDelta X Δ) +
        ∑ l : Fin d,
          ((γ l) ^ 2 / 2 - (2 * γ l / Real.sqrt N) * Real.sqrt (saloRadicand X Δ A l k)) :=
  rfl

/-- Literal transcription of the relaxed objective from `eq:L1_smart` / `eq:SALO_relaxed_app`
in `arXiv:2211.16064v1`, omitting the factor of $2$ in $-f_l(k) A_{l,\cdot}^\top$. -/
noncomputable def saloRelaxedUnscaledPaper {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (γ : Fin d → ℝ) (k : ℤ) : ℝ :=
  Matrix.trace (Aᵀ * A * empCovXX X) - 2 * Matrix.trace (A * empCovXDelta X Δ) +
    ∑ l : Fin d, ((γ l) ^ 2 / 2 -
      (2 * γ l / Real.sqrt N) *
        Real.sqrt (Matrix.trace ((rowMatrix A l)ᵀ * rowMatrix A l * dftCovMatrix X k) -
          ∑ a : Fin d, dftCrossRow X Δ l k a * A l a + dftResidualPower Δ l k))

theorem saloRelaxedUnscaledPaper_def {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (γ : Fin d → ℝ) (k : ℤ) :
    saloRelaxedUnscaledPaper X Δ A γ k =
      Matrix.trace (Aᵀ * A * empCovXX X) - 2 * Matrix.trace (A * empCovXDelta X Δ) +
        ∑ l : Fin d, ((γ l) ^ 2 / 2 -
          (2 * γ l / Real.sqrt N) *
            Real.sqrt (Matrix.trace ((rowMatrix A l)ᵀ * rowMatrix A l * dftCovMatrix X k) -
              ∑ a : Fin d, dftCrossRow X Δ l k a * A l a + dftResidualPower Δ l k)) :=
  rfl

end SALOObjectives

end Papers.arxiv_2211_16064
