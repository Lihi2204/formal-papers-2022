module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Kumar Vijay Mishra,
   Arian Eamaz, Mojtaba Soltanalian, "Cramer-Rao Lower Bound Optimization for Hidden Moving
   Target Sensing via Multi-IRS-Aided Radar", arXiv:2210.05812 (v1),
   https://arxiv.org/abs/2210.05812, DOI: https://doi.org/10.1109/LSP.2022.3224681. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multi-IRS-Aided Pulse-Doppler Radar System Model

This module formalizes the signal model of Section II of Esmaeilbeig, Mishra,
Eamaz, and Soltanalian (`arXiv:2210.05812v1`), including the pulse train, intelligent reflecting
surface (IRS) phase-shift matrix, uniform linear array (ULA) steering vector, double-bounce
radar–IRS–target–IRS–radar non-line-of-sight (NLoS) channel coefficient and its quadratic
reformulation, Doppler steering vector and derivative, sensing matrix Hadamard factorization,
linear observation model, and LoS-to-NLoS link strength ratio (LSR).

## Main declarations

- `Papers.arxiv_2210_05812.pulseTrain`, `Papers.arxiv_2210_05812.slowTimeSamples`:
  coherent pulse train and slow-time sample vector.
- `Papers.arxiv_2210_05812.irsPhaseMatrix`, `Papers.arxiv_2210_05812.unitModulusIrsPhaseMatrix`,
  `Papers.arxiv_2210_05812.ulaSteeringVec`: IRS reflection matrix and ULA steering vector.
- `Papers.arxiv_2210_05812.nlosChannelGain`, `Papers.arxiv_2210_05812.nlosPathKernel`,
  `Papers.arxiv_2210_05812.nlosChannelGain_eq_quad`: double-bounce NLoS channel gain and its
  quadratic form representation.
- `Papers.arxiv_2210_05812.dopplerSteeringVec`, `Papers.arxiv_2210_05812.dopplerSteeringDeriv`,
  `Papers.arxiv_2210_05812.hasDerivAt_dopplerSteeringVec`: Doppler steering vector and derivative.
- `Papers.arxiv_2210_05812.sensingMatrix`, `Papers.arxiv_2210_05812.sensingMatrix_eq_hadamard`,
  `Papers.arxiv_2210_05812.receivedSignal`, `Papers.arxiv_2210_05812.losToNlosRatio`:
  sensing matrix, received signal vector, and LoS-to-NLoS link strength ratio.

## Source correspondence

Corresponds to `CRLB_IRS.tex` (`\label{sec_1}`, lines 136–212, and
`\label{Nega3}`, line 389):
- `\label{eq:1}` (lines 142–144): `pulseTrain`, `slowTimeSamples`.
- `\label{eq:4}` (lines 149–151): `irsPhaseMatrix`, `unitModulusIrsPhaseMatrix`.
- `\label{eq:str}` (lines 160–162): `ulaSteeringVec`.
- `\label{eq:CSI-vec}` (lines 154–157) & `\label{Nega3}` (line 389): `nlosChannelGain`,
  `nlosPathKernel`, `nlosChannelGain_eq_quad`.
- `\label{eq:2}` (lines 181–186): `dopplerSteeringVec`, `dopplerSteeringDeriv`,
  `hasDerivAt_dopplerSteeringVec`, `dopplerMatrix`, `dopplerDerivMatrix`.
- `\label{eq:SISO}` (lines 190–194): `sensingCol`, `sensingMatrix`, `sensingMatrix_eq_hadamard`,
  `receivedSignal`.
- LSR formula (line 200): `losToNlosRatio`.

## Formalization Notes

In `CRLB_IRS.tex` line 389, the radar–IRS angle in
$\mathbf{S}_k = (\mathbf{b}(\theta_{ri,k})\odot\mathbf{b}(\theta_{ti,k}))
(\mathbf{b}(\theta_{ri,k})\odot\mathbf{b}(\theta_{ti,k}))^{\top}$ is written $\theta_{ri,k}$
whereas line 156 writes $\theta_{ir,k}$ (reciprocity $\theta_{ri,k} =
\theta_{ir,k}$). We formalize `nlosPathKernel` with general vectors `b_ir` and `b_ti`.
-/

public section

open Complex Matrix
open scoped BigOperators

namespace Papers.arxiv_2210_05812

/-! ### 1. Pulse Train and Slow-Time Sampling -/

/-- Coherent train of `N` uniformly spaced pulses `s(t - n T_p)` for `n = 0, …, N - 1`. -/
def pulseTrain (s : ℝ → ℂ) (N : ℕ) (T_p t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, s (t - (n : ℝ) * T_p)

/-- Definitional expansion of `pulseTrain`. -/
lemma pulseTrain_def (s : ℝ → ℂ) (N : ℕ) (T_p t : ℝ) :
    pulseTrain s N T_p t = ∑ n ∈ Finset.range N, s (t - (n : ℝ) * T_p) := by
  unfold pulseTrain; rfl

/-- Slow-time sample vector `[x(0), x(T_p), …, x((N - 1) T_p)]ᵀ` across `N` pulse repetition
intervals of duration `T_p`. -/
def slowTimeSamples (x : ℝ → ℂ) (N : ℕ) (T_p : ℝ) : Fin N → ℂ :=
  fun n ↦ x ((n : ℝ) * T_p)

/-- Entrywise evaluation of `slowTimeSamples`. -/
@[simp, grind =]
lemma slowTimeSamples_apply (x : ℝ → ℂ) (N : ℕ) (T_p : ℝ) (n : Fin N) :
    slowTimeSamples x N T_p n = x ((n : ℝ) * T_p) := by
  unfold slowTimeSamples; rfl

/-! ### 2. IRS Phase-Shift Matrix and ULA Steering Vector -/

/-- Diagonal reflection matrix `\mathrm{Diag}(\beta_1 e^{j \phi_1}, …, \beta_M e^{j \phi_M})`
of an `M`-element intelligent reflecting surface (IRS). -/
noncomputable def irsPhaseMatrix {M : ℕ} (β φ : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (fun m ↦ (β m : ℂ) * Complex.exp (Complex.I * (φ m : ℂ)))

/-- Definitional expansion of `irsPhaseMatrix`. -/
lemma irsPhaseMatrix_def {M : ℕ} (β φ : Fin M → ℝ) :
    irsPhaseMatrix β φ =
      Matrix.diagonal (fun m ↦ (β m : ℂ) * Complex.exp (Complex.I * (φ m : ℂ))) := by
  unfold irsPhaseMatrix; rfl

/-- Entrywise evaluation of `irsPhaseMatrix`. -/
@[simp, grind =]
lemma irsPhaseMatrix_apply {M : ℕ} (β φ : Fin M → ℝ) (i j : Fin M) :
    irsPhaseMatrix β φ i j =
      if i = j then (β i : ℂ) * Complex.exp (Complex.I * (φ i : ℂ)) else 0 := by
  simp [irsPhaseMatrix_def, Matrix.diagonal_apply]

/-- Unit-modulus IRS phase-shift matrix (`\beta_m = 1` for all `m`). -/
noncomputable def unitModulusIrsPhaseMatrix {M : ℕ} (φ : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  irsPhaseMatrix (fun _ ↦ 1) φ

/-- Definitional expansion of `unitModulusIrsPhaseMatrix`. -/
lemma unitModulusIrsPhaseMatrix_def {M : ℕ} (φ : Fin M → ℝ) :
    unitModulusIrsPhaseMatrix φ = irsPhaseMatrix (fun _ ↦ 1) φ := by
  unfold unitModulusIrsPhaseMatrix; rfl

/-- Every diagonal entry of `unitModulusIrsPhaseMatrix` has unit complex norm. -/
lemma norm_unitModulusIrsPhaseMatrix_diag {M : ℕ} (φ : Fin M → ℝ) (m : Fin M) :
    ‖unitModulusIrsPhaseMatrix φ m m‖ = 1 := by
  simp [unitModulusIrsPhaseMatrix_def, Complex.norm_exp_I_mul_ofReal]

/-- Uniform linear array (ULA) steering vector
`[1, e^{j (2π d / λ) sin θ}, …, e^{j (2π d / λ) (M - 1) sin θ}]ᵀ` with `M` elements,
inter-element spacing `d`, wavelength `λ`, and angle `θ`. -/
noncomputable def ulaSteeringVec (M : ℕ) (d lam θ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I * (((2 * Real.pi * d / lam) * (m : ℝ) * Real.sin θ : ℝ) : ℂ))

/-- Entrywise evaluation of `ulaSteeringVec`. -/
@[simp, grind =]
lemma ulaSteeringVec_apply (M : ℕ) (d lam θ : ℝ) (m : Fin M) :
    ulaSteeringVec M d lam θ m =
      Complex.exp (Complex.I * (((2 * Real.pi * d / lam) * (m : ℝ) * Real.sin θ : ℝ) : ℂ)) := by
  unfold ulaSteeringVec; rfl

/-- Every entry of `ulaSteeringVec` has unit complex norm. -/
lemma norm_ulaSteeringVec_apply (M : ℕ) (d lam θ : ℝ) (m : Fin M) :
    ‖ulaSteeringVec M d lam θ m‖ = 1 := by
  rw [ulaSteeringVec_apply, Complex.norm_exp_I_mul_ofReal]

/-! ### 3. Radar–IRS–Target–IRS–Radar NLoS Channel Coefficient -/

/-- Double-bounce radar–IRS–target–IRS–radar NLoS channel gain
`h_{\mathrm{NLoS},k} = b_{ir}^{\top} \Phi b_{ti} b_{ti}^{\top} \Phi b_{ir}`. -/
def nlosChannelGain {M : ℕ} (b_ir b_ti : Fin M → ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) : ℂ :=
  (Matrix.replicateRow (Fin 1) b_ir * Φ * Matrix.replicateCol (Fin 1) b_ti *
    Matrix.replicateRow (Fin 1) b_ti * Φ * Matrix.replicateCol (Fin 1) b_ir) 0 0

/-- Definitional expansion of `nlosChannelGain`. -/
lemma nlosChannelGain_def {M : ℕ} (b_ir b_ti : Fin M → ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) :
    nlosChannelGain b_ir b_ti Φ =
      (Matrix.replicateRow (Fin 1) b_ir * Φ * Matrix.replicateCol (Fin 1) b_ti *
        Matrix.replicateRow (Fin 1) b_ti * Φ * Matrix.replicateCol (Fin 1) b_ir) 0 0 := by
  unfold nlosChannelGain; rfl

/-- Rank-one path kernel `\mathbf{S}_k = (\mathbf{b}_{ir} \odot \mathbf{b}_{ti})
(\mathbf{b}_{ir} \odot \mathbf{b}_{ti})^{\top}` appearing in the quadratic NLoS constraint. -/
def nlosPathKernel {M : ℕ} (b_ir b_ti : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.replicateCol (Fin 1) (b_ir * b_ti) * Matrix.replicateRow (Fin 1) (b_ir * b_ti)

/-- Entrywise evaluation of `nlosPathKernel`. -/
@[simp, grind =]
lemma nlosPathKernel_apply {M : ℕ} (b_ir b_ti : Fin M → ℂ) (i j : Fin M) :
    nlosPathKernel b_ir b_ti i j = (b_ir i * b_ti i) * (b_ir j * b_ti j) := by
  unfold nlosPathKernel
  simp [Matrix.mul_apply]

/-- Quadratic form evaluation `\mathbf{v}^{\top} \mathbf{S}_k \mathbf{v}` for a phase-shift
vector `v : Fin M → ℂ`. -/
def nlosQuadForm {M : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) : ℂ :=
  (Matrix.replicateRow (Fin 1) v * S * Matrix.replicateCol (Fin 1) v) 0 0

/-- Entrywise sum expansion of `nlosQuadForm`. -/
lemma nlosQuadForm_eq_sum {M : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) :
    nlosQuadForm S v = ∑ i : Fin M, ∑ j : Fin M, v i * S i j * v j := by
  unfold nlosQuadForm
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Algebraic equivalence between the double-bounce channel gain `nlosChannelGain` with diagonal
phase-shift matrix `\mathrm{Diag}(v)` and the quadratic form `v^{\top} S_k v`. -/
theorem nlosChannelGain_eq_quad {M : ℕ} (b_ir b_ti v : Fin M → ℂ) :
    nlosChannelGain b_ir b_ti (Matrix.diagonal v) =
      nlosQuadForm (nlosPathKernel b_ir b_ti) v := by
  rw [nlosChannelGain_def, nlosQuadForm_eq_sum]
  have h1 : (Matrix.replicateRow (Fin 1) b_ir * Matrix.diagonal v *
      Matrix.replicateCol (Fin 1) b_ti) 0 0 =
      ∑ i : Fin M, v i * (b_ir i * b_ti i) := by
    simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 : (Matrix.replicateRow (Fin 1) b_ti * Matrix.diagonal v *
      Matrix.replicateCol (Fin 1) b_ir) 0 0 =
      ∑ j : Fin M, v j * (b_ir j * b_ti j) := by
    simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hassoc :
      (Matrix.replicateRow (Fin 1) b_ir * Matrix.diagonal v * Matrix.replicateCol (Fin 1) b_ti *
        Matrix.replicateRow (Fin 1) b_ti * Matrix.diagonal v *
        Matrix.replicateCol (Fin 1) b_ir) 0 0 =
      ((Matrix.replicateRow (Fin 1) b_ir * Matrix.diagonal v * Matrix.replicateCol (Fin 1) b_ti) *
        (Matrix.replicateRow (Fin 1) b_ti * Matrix.diagonal v *
          Matrix.replicateCol (Fin 1) b_ir)) 0 0 := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
  change (Matrix.replicateRow (Fin 1) b_ir * Matrix.diagonal v *
      Matrix.replicateCol (Fin 1) b_ti) 0 0 *
    (Matrix.replicateRow (Fin 1) b_ti * Matrix.diagonal v *
      Matrix.replicateCol (Fin 1) b_ir) 0 0 = _
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [nlosPathKernel_apply]
  ring

/-! ### 4. Doppler Steering Vector, Sensing Matrix, and Signal Model -/

/-- Generic Doppler steering vector `\mathbf{p}(\nu) = [1, e^{j\nu}, …, e^{j(N-1)\nu}]^{\top}`. -/
noncomputable def dopplerSteeringVec (N : ℕ) (ν : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (Complex.I * (((n : ℝ) * ν : ℝ) : ℂ))

/-- Entrywise evaluation of `dopplerSteeringVec`. -/
@[simp, grind =]
lemma dopplerSteeringVec_apply (N : ℕ) (ν : ℝ) (n : Fin N) :
    dopplerSteeringVec N ν n = Complex.exp (Complex.I * (((n : ℝ) * ν : ℝ) : ℂ)) := by
  unfold dopplerSteeringVec; rfl

/-- Derivative `\dot{\mathbf{p}}(\nu) = \partial \mathbf{p}(\nu) / \partial \nu` with `n`-th
entry `j n e^{j n \nu}`. -/
noncomputable def dopplerSteeringDeriv (N : ℕ) (ν : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.I * (n : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * ν : ℝ) : ℂ))

/-- Entrywise evaluation of `dopplerSteeringDeriv`. -/
@[simp, grind =]
lemma dopplerSteeringDeriv_apply (N : ℕ) (ν : ℝ) (n : Fin N) :
    dopplerSteeringDeriv N ν n =
      Complex.I * (n : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * ν : ℝ) : ℂ)) := by
  unfold dopplerSteeringDeriv; rfl

/-- Entrywise differentiability of the Doppler steering vector with respect to normalized Doppler
shift `\nu`. -/
theorem hasDerivAt_dopplerSteeringVec (N : ℕ) (ν : ℝ) (n : Fin N) :
    HasDerivAt (fun u : ℝ ↦ dopplerSteeringVec N u n) (dopplerSteeringDeriv N ν n) ν := by
  have h1 : HasDerivAt (fun u : ℝ ↦ ((n : ℝ) * u : ℝ)) (n : ℝ) ν := by
    simpa using (hasDerivAt_id ν).const_mul (n : ℝ)
  have h2 : HasDerivAt (fun u : ℝ ↦ (((n : ℝ) * u : ℝ) : ℂ)) (n : ℂ) ν := by
    simpa using h1.ofReal_comp
  have h3 : HasDerivAt (fun u : ℝ ↦ Complex.I * (((n : ℝ) * u : ℝ) : ℂ))
      (Complex.I * (n : ℂ)) ν :=
    h2.const_mul Complex.I
  simpa [dopplerSteeringVec_apply, dopplerSteeringDeriv_apply, mul_comm, mul_left_comm] using
    h3.cexp

/-- Doppler shift matrix `\mathbf{P}(\boldsymbol{\nu}) = [\mathbf{p}(\nu_0), …, \mathbf{p}(\nu_K)]`
of size `N × (K + 1)`. -/
noncomputable def dopplerMatrix (N K : ℕ) (ν : Fin (K + 1) → ℝ) :
    Matrix (Fin N) (Fin (K + 1)) ℂ :=
  fun n k ↦ dopplerSteeringVec N (ν k) n

/-- Entrywise evaluation of `dopplerMatrix`. -/
@[simp, grind =]
lemma dopplerMatrix_apply (N K : ℕ) (ν : Fin (K + 1) → ℝ) (n : Fin N) (k : Fin (K + 1)) :
    dopplerMatrix N K ν n k = dopplerSteeringVec N (ν k) n := by
  unfold dopplerMatrix; rfl

/-- Columnwise Doppler derivative matrix
`\dot{\mathbf{P}}(\boldsymbol{\nu}) = [\dot{\mathbf{p}}(\nu_0), …, \dot{\mathbf{p}}(\nu_K)]`
of size `N × (K + 1)`. -/
noncomputable def dopplerDerivMatrix (N K : ℕ) (ν : Fin (K + 1) → ℝ) :
    Matrix (Fin N) (Fin (K + 1)) ℂ :=
  fun n k ↦ dopplerSteeringDeriv N (ν k) n

/-- Entrywise evaluation of `dopplerDerivMatrix`. -/
@[simp, grind =]
lemma dopplerDerivMatrix_apply (N K : ℕ) (ν : Fin (K + 1) → ℝ) (n : Fin N) (k : Fin (K + 1)) :
    dopplerDerivMatrix N K ν n k = dopplerSteeringDeriv N (ν k) n := by
  unfold dopplerDerivMatrix; rfl

/-- Single-path sensing column `\mathbf{a}_k = h_k (\mathbf{x} \odot \mathbf{p}(\nu_k))`. -/
noncomputable def sensingCol {N : ℕ} (x : Fin N → ℂ) (h : ℂ) (ν : ℝ) : Fin N → ℂ :=
  fun n ↦ h * (x n * dopplerSteeringVec N ν n)

/-- Entrywise evaluation of `sensingCol`. -/
@[simp, grind =]
lemma sensingCol_apply {N : ℕ} (x : Fin N → ℂ) (h : ℂ) (ν : ℝ) (n : Fin N) :
    sensingCol x h ν n = h * (x n * dopplerSteeringVec N ν n) := by
  unfold sensingCol; rfl

/-- Sensing matrix `\mathbf{A} = [\mathbf{a}_0, \mathbf{a}_1, …, \mathbf{a}_K]` of size
`N × (K + 1)`. -/
noncomputable def sensingMatrix {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) : Matrix (Fin N) (Fin (K + 1)) ℂ :=
  fun n k ↦ sensingCol x (h k) (ν k) n

/-- Entrywise evaluation of `sensingMatrix`. -/
@[simp, grind =]
lemma sensingMatrix_apply {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (n : Fin N) (k : Fin (K + 1)) :
    sensingMatrix x h ν n k = sensingCol x (h k) (ν k) n := by
  unfold sensingMatrix; rfl

/-- Hadamard product factorization
`\mathbf{A} = (\mathbf{x} \mathbf{h}^{\top}) \odot \mathbf{P}(\boldsymbol{\nu})`. -/
theorem sensingMatrix_eq_hadamard {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) :
    sensingMatrix x h ν =
      Matrix.hadamard (Matrix.replicateCol (Fin 1) x * Matrix.replicateRow (Fin 1) h)
        (dopplerMatrix N K ν) := by
  ext n k
  simp [sensingMatrix_apply, sensingCol_apply, Matrix.hadamard_apply, Matrix.mul_apply, mul_assoc,
    mul_left_comm]

/-- Received slow-time signal vector `\mathbf{y} = \mathbf{A} \boldsymbol{\alpha} + \mathbf{w}`
in a fixed range bin. -/
def receivedSignal {N K : ℕ} (A : Matrix (Fin N) (Fin (K + 1)) ℂ) (α : Fin (K + 1) → ℂ)
    (w : Fin N → ℂ) : Fin N → ℂ :=
  A *ᵥ α + w

/-- Definitional expansion of `receivedSignal`. -/
lemma receivedSignal_def {N K : ℕ} (A : Matrix (Fin N) (Fin (K + 1)) ℂ) (α : Fin (K + 1) → ℂ)
    (w : Fin N → ℂ) :
    receivedSignal A α w = A *ᵥ α + w := by
  unfold receivedSignal; rfl

/-- Entrywise expansion of `receivedSignal` as the superposition of the LoS echo and the `K`
IRS-assisted NLoS echoes plus noise. -/
theorem receivedSignal_apply_eq_sum {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (w : Fin N → ℂ) (n : Fin N) :
    receivedSignal (sensingMatrix x h ν) α w n =
      α 0 * h 0 * (x n * dopplerSteeringVec N (ν 0) n) +
        (∑ k ∈ Finset.univ.erase 0, α k * h k * (x n * dopplerSteeringVec N (ν k) n)) + w n := by
  simp only [receivedSignal_def, Pi.add_apply, Matrix.mulVec, dotProduct, sensingMatrix_apply,
    sensingCol_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (K + 1)))]
  congr 1
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### 5. LoS-to-NLoS Link Strength Ratio (LSR) -/

/-- LoS-to-NLoS link strength ratio (LSR)
`\gamma = |\alpha_0 h_{\mathrm{LoS}}|^2 / \sum_{k=1}^K |\alpha_k h_{\mathrm{NLoS},k}|^2`. -/
noncomputable def losToNlosRatio {K : ℕ} (α h : Fin (K + 1) → ℂ) : ℝ :=
  ‖α 0 * h 0‖ ^ 2 / ∑ k ∈ Finset.univ.erase 0, ‖α k * h k‖ ^ 2

/-- Definitional expansion of `losToNlosRatio`. -/
lemma losToNlosRatio_def {K : ℕ} (α h : Fin (K + 1) → ℂ) :
    losToNlosRatio α h = ‖α 0 * h 0‖ ^ 2 / ∑ k ∈ Finset.univ.erase 0, ‖α k * h k‖ ^ 2 := by
  unfold losToNlosRatio; rfl

/-- Nonnegativity of `losToNlosRatio`. -/
lemma losToNlosRatio_nonneg {K : ℕ} (α h : Fin (K + 1) → ℂ) :
    0 ≤ losToNlosRatio α h := by
  rw [losToNlosRatio_def]
  exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When the LoS power is `\gamma` and the total NLoS power is normalized to `1`, the LSR
equals `\gamma`. -/
theorem losToNlosRatio_eq_of_unit_nlos {K : ℕ} (α h : Fin (K + 1) → ℂ) (γ : ℝ)
    (h_los : ‖α 0 * h 0‖ ^ 2 = γ)
    (h_nlos : ∑ k ∈ Finset.univ.erase 0, ‖α k * h k‖ ^ 2 = 1) :
    losToNlosRatio α h = γ := by
  rw [losToNlosRatio_def, h_los, h_nlos, div_one]

end Papers.arxiv_2210_05812
