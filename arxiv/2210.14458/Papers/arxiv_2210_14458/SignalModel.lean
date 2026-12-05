module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, and Mojtaba Soltanalian, "Joint Waveform and
Passive Beamformer Design in Multi-IRS-Aided Radar", arXiv:2210.14458 (v3),
https://arxiv.org/abs/2210.14458. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Multi-IRS-Aided MIMO Radar Signal Model

This module formalizes Section II of `arXiv:2210.14458v3` (*Joint Waveform and Passive Beamformer
Design in Multi-IRS-Aided Radar*, `ICASSP_2023.tex`):

- Complex unimodular vector and matrix sets $\Omega^n$ and $\Omega^{N_t \times N}$.
- Uniform linear array (ULA) transmit, receive, and IRS steering vectors $\mathbf{a}_t$,
  $\mathbf{a}_r$, and $\mathbf{b}_m$.
- Line-of-sight (LoS) and multi-IRS non-line-of-sight (NLoS) channel matrices $\mathbf{H}_{tr}$,
  $\mathbf{H}_{rt}$, $\mathbf{H}_{rtr}$, $\mathbf{H}_{ri,m}$, $\mathbf{H}_{it,m}$,
  $\mathbf{H}_{ti,m}$, $\mathbf{H}_{ir,m}$, and $\mathbf{H}_m$.
- Full LoS+NLoS continuous-time received signal (Eq. 1) and NLoS specialization under LoS
  blockage (Eq. 2).
- Column-major matrix vectorization `Matrix.vecCol`, Kronecker-product identities
  (`kronecker_one_mulVec_vecCol`, `transpose_kronecker_one_mulVec_vecCol`), commutation
  matrix $\mathbf{P}$, and the slow-time received signal matrix $\mathbf{Y}$ and vectorized model
  (Eqs. 3–4).
- Equivalence between NLoS DoA vector estimation and scalar LoS DoA estimation under known
  angular offsets (`doaShiftEquiv`, Remark 1).

## Main declarations

- `Papers.arxiv_2210_14458.unimodularVec`, `Papers.arxiv_2210_14458.unimodularMat`: complex
  unimodular sets.
- `Papers.arxiv_2210_14458.txSteering`, `Papers.arxiv_2210_14458.rxSteering`,
  `Papers.arxiv_2210_14458.irsSteering`: ULA steering vectors.
- `Papers.arxiv_2210_14458.losChannel`, `Papers.arxiv_2210_14458.irsChannel`: LoS and NLoS
  multi-IRS channel matrices.
- `Papers.arxiv_2210_14458.fullContinuousReceivedSignal`,
  `Papers.arxiv_2210_14458.nlosContinuousReceivedSignal`: continuous-time received signal models.
- `Papers.arxiv_2210_14458.kronecker_one_mulVec_vecCol`,
  `Papers.arxiv_2210_14458.transpose_kronecker_one_mulVec_vecCol`,
  `Papers.arxiv_2210_14458.commutationMatrix`: Kronecker vectorization identities and commutation
  matrix for column-major vectorization `Matrix.vecCol`.
- `Papers.arxiv_2210_14458.receivedVec`, `Papers.arxiv_2210_14458.receivedMatrix`,
  `Papers.arxiv_2210_14458.signalMeanVec`, `Papers.arxiv_2210_14458.vecCol_receivedMatrix`:
  slow-time MIMO radar signal model.
- `Papers.arxiv_2210_14458.doaShiftMap`, `Papers.arxiv_2210_14458.doaShiftEquiv`: NLoS-to-LoS
  DoA bijection.

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2210.14458v3`):
  - Section II: `unimodularVec`, `unimodularMat`, `mem_unimodularVec_iff_exists_angle`.
  - Section II, steering vectors and channels: `txSteering`, `rxSteering`, `irsSteering`,
    `losChannel`, `losChannel_eq_vecMulVec`, `irsChannel`, `irsChannel_eq_sq_smul_vecMulVec`.
  - Section II, Eqs. (1)–(2): `fullContinuousReceivedSignal`, `nlosContinuousReceivedSignal`,
    `fullContinuousReceivedSignal_eq_nlos`.
  - Section II, Eqs. (3)–(4) (`eq_1`, `eq:vec_y`): `receivedVec`, `receivedMatrix`,
    `receivedMatrix_col`, `signalMeanVec`, `vecCol_receivedMatrix`.
  - Section II, Remark 1 (`rmk:one`): `doaShiftMap`, `injective_doaShiftMap_iff`,
    `doaShiftEquiv`.
-/

public section

open Complex Matrix Real

namespace Papers.arxiv_2210_14458

/-! ### Complex Unimodular Vectors and Matrices -/

section Unimodular

/-- The set of complex unimodular vectors $\Omega^n = \{ s \in \mathbb{C}^n \mid \|s_i\| = 1 \}$. -/
def unimodularVec (n : ℕ) : Set (Fin n → ℂ) := { s | ∀ i, ‖s i‖ = 1 }

theorem unimodularVec_def (n : ℕ) : unimodularVec n = { s | ∀ i, ‖s i‖ = 1 } := by rfl

@[simp, grind =] theorem mem_unimodularVec_iff {n : ℕ} {s : Fin n → ℂ} :
    s ∈ unimodularVec n ↔ ∀ i, ‖s i‖ = 1 := by rfl

/-- Complex unimodular vector constructed from real phase angles $\omega \in \mathbb{R}^n$. -/
noncomputable def unitComplexVec {n : ℕ} (ω : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ Complex.exp (Complex.I * (ω i : ℂ))

theorem unitComplexVec_def {n : ℕ} (ω : Fin n → ℝ) :
    unitComplexVec ω = fun i ↦ Complex.exp (Complex.I * (ω i : ℂ)) := by rfl

@[simp, grind =] theorem unitComplexVec_apply {n : ℕ} (ω : Fin n → ℝ) (i : Fin n) :
    unitComplexVec ω i = Complex.exp (Complex.I * (ω i : ℂ)) := by rfl

/-- Every vector of unit-modulus complex exponentials lies in $\Omega^n$. -/
theorem unitComplexVec_mem_unimodularVec {n : ℕ} (ω : Fin n → ℝ) :
    unitComplexVec ω ∈ unimodularVec n := by
  rw [mem_unimodularVec_iff]; intro i
  rw [unitComplexVec_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Exact equivalence between entrywise unit modulus and phase-angle parameterization on
$[0, 2\pi]^n$. -/
theorem mem_unimodularVec_iff_exists_angle {n : ℕ} (s : Fin n → ℂ) :
    s ∈ unimodularVec n ↔
      ∃ ω : Fin n → ℝ, (∀ i, ω i ∈ Set.Icc 0 (2 * Real.pi)) ∧ s = unitComplexVec ω := by
  constructor
  · intro hs
    rw [mem_unimodularVec_iff] at hs
    refine ⟨fun i ↦ if Complex.arg (s i) < 0
      then Complex.arg (s i) + 2 * Real.pi else Complex.arg (s i), fun i ↦ ?_, ?_⟩
    · have hlt := Complex.neg_pi_lt_arg (s i)
      have hle := Complex.arg_le_pi (s i)
      by_cases hneg : Complex.arg (s i) < 0 <;> simp only [hneg, ↓reduceIte]
      · exact ⟨by linarith [Real.pi_pos], by linarith⟩
      · exact ⟨not_lt.mp hneg, by linarith [Real.pi_pos]⟩
    · ext i
      rw [unitComplexVec_apply]
      by_cases hneg : Complex.arg (s i) < 0 <;> simp only [hneg, ↓reduceIte]
      · push_cast
        have hadd : Complex.I * ((Complex.arg (s i) : ℂ) + 2 * Real.pi) =
            (Complex.arg (s i) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by ring
        rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        simpa [hs i, mul_comm] using (Complex.norm_mul_exp_arg_mul_I (s i)).symm
      · have hcomm : Complex.I * (Complex.arg (s i) : ℂ) =
            (Complex.arg (s i) : ℂ) * Complex.I := by ring
        rw [hcomm]
        simpa [hs i] using (Complex.norm_mul_exp_arg_mul_I (s i)).symm
  · rintro ⟨ω, _, rfl⟩
    exact unitComplexVec_mem_unimodularVec ω

/-- The constant vector $\mathbf{1}_n$ belongs to $\Omega^n$. -/
theorem one_mem_unimodularVec (n : ℕ) : (1 : Fin n → ℂ) ∈ unimodularVec n := by simp

/-- For $s \in \Omega^n$, each coordinate satisfies $s_i^{\ast} s_i = 1$. -/
theorem star_mul_self_of_mem_unimodularVec {n : ℕ} {s : Fin n → ℂ}
    (hs : s ∈ unimodularVec n) (i : Fin n) : star (s i) * s i = 1 := by
  rw [mem_unimodularVec_iff] at hs
  rw [Complex.star_def, Complex.conj_mul', hs i]; norm_num

/-- For $s \in \Omega^n$, the squared $\ell_2$ norm is $s^{\mathrm{H}} s = n$. -/
theorem dotProduct_self_of_mem_unimodularVec {n : ℕ} {s : Fin n → ℂ}
    (hs : s ∈ unimodularVec n) : star s ⬝ᵥ s = n := by
  simp only [dotProduct, Pi.star_apply, star_mul_self_of_mem_unimodularVec hs]; simp

/-- The set of complex unimodular $N_t \times N$ matrices $\Omega^{N_t \times N}$. -/
def unimodularMat (Nt N : ℕ) : Set (Matrix (Fin Nt) (Fin N) ℂ) := { X | ∀ i j, ‖X i j‖ = 1 }

theorem unimodularMat_def (Nt N : ℕ) : unimodularMat Nt N = { X | ∀ i j, ‖X i j‖ = 1 } := by rfl

@[simp, grind =] theorem mem_unimodularMat_iff {Nt N : ℕ} {X : Matrix (Fin Nt) (Fin N) ℂ} :
    X ∈ unimodularMat Nt N ↔ ∀ i j, ‖X i j‖ = 1 := by rfl

end Unimodular

/-! ### Uniform Linear Array (ULA) Steering Vectors and Channels -/

section Channels

/-- Uniform linear array steering vector of length `n` with inter-element spacing `spacing`,
carrier wavelength `wavelength`, and angle `theta`. -/
noncomputable def steeringVec (spacing wavelength : ℝ) (n : ℕ) (theta : ℝ) : Fin n → ℂ :=
  fun k ↦ Complex.exp (Complex.I *
    ((2 * Real.pi / wavelength * spacing * (k : ℝ) * Real.sin theta : ℝ) : ℂ))

theorem steeringVec_def (d lam : ℝ) (n : ℕ) (theta : ℝ) :
    steeringVec d lam n theta = fun k : Fin n ↦ Complex.exp (Complex.I *
      ((2 * Real.pi / lam * d * (k : ℝ) * Real.sin theta : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem steeringVec_apply (d lam : ℝ) (n : ℕ) (theta : ℝ) (k : Fin n) :
    steeringVec d lam n theta k = Complex.exp (Complex.I *
      ((2 * Real.pi / lam * d * (k : ℝ) * Real.sin theta : ℝ) : ℂ)) := by rfl

/-- Every ULA steering vector is unimodular. -/
theorem steeringVec_mem_unimodularVec (d lam : ℝ) (n : ℕ) (theta : ℝ) :
    steeringVec d lam n theta ∈ unimodularVec n := by
  rw [mem_unimodularVec_iff]; intro k
  rw [steeringVec_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Radar transmit ULA steering vector $\mathbf{a}_t(\theta) \in \mathbb{C}^{N_t}$. -/
noncomputable def txSteering (d lam : ℝ) (Nt : ℕ) (theta : ℝ) : Fin Nt → ℂ :=
  steeringVec d lam Nt theta
theorem txSteering_def (d lam : ℝ) (Nt : ℕ) (theta : ℝ) :
    txSteering d lam Nt theta = steeringVec d lam Nt theta := by rfl
@[simp, grind =] theorem txSteering_apply (d lam : ℝ) (Nt : ℕ) (theta : ℝ) (k : Fin Nt) :
    txSteering d lam Nt theta k = Complex.exp (Complex.I *
      ((2 * Real.pi / lam * d * (k : ℝ) * Real.sin theta : ℝ) : ℂ)) := by rfl

/-- Radar receive ULA steering vector $\mathbf{a}_r(\theta) \in \mathbb{C}^{N_r}$. -/
noncomputable def rxSteering (d lam : ℝ) (Nr : ℕ) (theta : ℝ) : Fin Nr → ℂ :=
  steeringVec d lam Nr theta
theorem rxSteering_def (d lam : ℝ) (Nr : ℕ) (theta : ℝ) :
    rxSteering d lam Nr theta = steeringVec d lam Nr theta := by rfl
@[simp, grind =] theorem rxSteering_apply (d lam : ℝ) (Nr : ℕ) (theta : ℝ) (k : Fin Nr) :
    rxSteering d lam Nr theta k = Complex.exp (Complex.I *
      ((2 * Real.pi / lam * d * (k : ℝ) * Real.sin theta : ℝ) : ℂ)) := by rfl

/-- $m$-th IRS ULA steering vector $\mathbf{b}_m(\theta) \in \mathbb{C}^{N_m}$. -/
noncomputable def irsSteering (dm lam : ℝ) (Nm : ℕ) (theta : ℝ) : Fin Nm → ℂ :=
  steeringVec dm lam Nm theta
theorem irsSteering_def (dm lam : ℝ) (Nm : ℕ) (theta : ℝ) :
    irsSteering dm lam Nm theta = steeringVec dm lam Nm theta := by rfl
@[simp, grind =] theorem irsSteering_apply (dm lam : ℝ) (Nm : ℕ) (theta : ℝ) (k : Fin Nm) :
    irsSteering dm lam Nm theta k = Complex.exp (Complex.I *
      ((2 * Real.pi / lam * dm * (k : ℝ) * Real.sin theta : ℝ) : ℂ)) := by rfl

/-- Target-to-radar channel column vector $\mathbf{H}_{tr} = \mathbf{a}_r(\theta_{tr}) \in
\mathbb{C}^{N_r \times 1}$. -/
noncomputable def losRxChannel (d lam : ℝ) (Nr : ℕ) (thetaTr : ℝ) : Matrix (Fin Nr) Unit ℂ :=
  Matrix.replicateCol Unit (rxSteering d lam Nr thetaTr)
theorem losRxChannel_def (d lam : ℝ) (Nr : ℕ) (thetaTr : ℝ) :
    losRxChannel d lam Nr thetaTr = Matrix.replicateCol Unit (rxSteering d lam Nr thetaTr) := by rfl
@[simp, grind =] theorem losRxChannel_apply (d lam : ℝ) (Nr : ℕ) (thetaTr : ℝ) (i : Fin Nr)
    (u : Unit) : losRxChannel d lam Nr thetaTr i u = rxSteering d lam Nr thetaTr i := by rfl

/-- Radar-to-target channel row vector $\mathbf{H}_{rt} = \mathbf{a}_t(\theta_{tr})^{\top} \in
\mathbb{C}^{1 \times N_t}$. -/
noncomputable def losTxChannel (d lam : ℝ) (Nt : ℕ) (thetaTr : ℝ) : Matrix Unit (Fin Nt) ℂ :=
  Matrix.replicateRow Unit (txSteering d lam Nt thetaTr)
theorem losTxChannel_def (d lam : ℝ) (Nt : ℕ) (thetaTr : ℝ) :
    losTxChannel d lam Nt thetaTr = Matrix.replicateRow Unit (txSteering d lam Nt thetaTr) := by rfl
@[simp, grind =] theorem losTxChannel_apply (d lam : ℝ) (Nt : ℕ) (thetaTr : ℝ) (u : Unit)
    (j : Fin Nt) : losTxChannel d lam Nt thetaTr u j = txSteering d lam Nt thetaTr j := by rfl

/-- Direct line-of-sight radar-target-radar channel matrix
$\mathbf{H}_{rtr} = \mathbf{a}_r(\theta_{tr}) \mathbf{a}_t(\theta_{tr})^{\top} \in
\mathbb{C}^{N_r \times N_t}$. -/
noncomputable def losChannel (d lam : ℝ) (Nr Nt : ℕ) (thetaTr : ℝ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  losRxChannel d lam Nr thetaTr * losTxChannel d lam Nt thetaTr
theorem losChannel_def (d lam : ℝ) (Nr Nt : ℕ) (thetaTr : ℝ) :
    losChannel d lam Nr Nt thetaTr =
      losRxChannel d lam Nr thetaTr * losTxChannel d lam Nt thetaTr := by rfl

/-- Outer-product representation of the direct LoS channel $\mathbf{H}_{rtr}$. -/
theorem losChannel_eq_vecMulVec (d lam : ℝ) (Nr Nt : ℕ) (thetaTr : ℝ) :
    losChannel d lam Nr Nt thetaTr =
      Matrix.vecMulVec (rxSteering d lam Nr thetaTr) (txSteering d lam Nt thetaTr) := by
  exact (Matrix.vecMulVec_eq Unit _ _).symm

@[simp, grind =] theorem losChannel_apply (d lam : ℝ) (Nr Nt : ℕ) (thetaTr : ℝ) (i : Fin Nr)
    (j : Fin Nt) : losChannel d lam Nr Nt thetaTr i j =
      rxSteering d lam Nr thetaTr i * txSteering d lam Nt thetaTr j := by
  rw [losChannel_eq_vecMulVec, Matrix.vecMulVec_apply]

/-- Radar-to-IRS$_m$ channel matrix
$\mathbf{H}_{ri,m} = \mathbf{b}_m(\theta_{ri,m}) \mathbf{a}_t(\theta_{ri,m})^{\top} \in
\mathbb{C}^{N_m \times N_t}$. -/
noncomputable def txIrsChannel (d dm lam : ℝ) (Nm Nt : ℕ) (thetaRi : ℝ) :
    Matrix (Fin Nm) (Fin Nt) ℂ :=
  Matrix.vecMulVec (irsSteering dm lam Nm thetaRi) (txSteering d lam Nt thetaRi)
theorem txIrsChannel_def (d dm lam : ℝ) (Nm Nt : ℕ) (thetaRi : ℝ) :
    txIrsChannel d dm lam Nm Nt thetaRi =
      Matrix.vecMulVec (irsSteering dm lam Nm thetaRi) (txSteering d lam Nt thetaRi) := by rfl
@[simp, grind =] theorem txIrsChannel_apply (d dm lam : ℝ) (Nm Nt : ℕ) (thetaRi : ℝ)
    (k : Fin Nm) (j : Fin Nt) : txIrsChannel d dm lam Nm Nt thetaRi k j =
      irsSteering dm lam Nm thetaRi k * txSteering d lam Nt thetaRi j := by rfl

/-- IRS$_m$-to-target channel row vector
$\mathbf{H}_{it,m} = \mathbf{b}_m(\theta_{ti,m})^{\top} \in \mathbb{C}^{1 \times N_m}$. -/
noncomputable def irsTargetChannel (dm lam : ℝ) (Nm : ℕ) (thetaTi : ℝ) : Matrix Unit (Fin Nm) ℂ :=
  Matrix.replicateRow Unit (irsSteering dm lam Nm thetaTi)
theorem irsTargetChannel_def (dm lam : ℝ) (Nm : ℕ) (thetaTi : ℝ) :
    irsTargetChannel dm lam Nm thetaTi =
      Matrix.replicateRow Unit (irsSteering dm lam Nm thetaTi) := by rfl
@[simp, grind =] theorem irsTargetChannel_apply (dm lam : ℝ) (Nm : ℕ) (thetaTi : ℝ) (u : Unit)
    (k : Fin Nm) : irsTargetChannel dm lam Nm thetaTi u k = irsSteering dm lam Nm thetaTi k := by
  rfl

/-- Target-to-IRS$_m$ channel column vector
$\mathbf{H}_{ti,m} = \mathbf{b}_m(\theta_{ti,m}) \in \mathbb{C}^{N_m \times 1}$. -/
noncomputable def targetIrsChannel (dm lam : ℝ) (Nm : ℕ) (thetaTi : ℝ) : Matrix (Fin Nm) Unit ℂ :=
  Matrix.replicateCol Unit (irsSteering dm lam Nm thetaTi)
theorem targetIrsChannel_def (dm lam : ℝ) (Nm : ℕ) (thetaTi : ℝ) :
    targetIrsChannel dm lam Nm thetaTi =
      Matrix.replicateCol Unit (irsSteering dm lam Nm thetaTi) := by rfl
@[simp, grind =] theorem targetIrsChannel_apply (dm lam : ℝ) (Nm : ℕ) (thetaTi : ℝ) (k : Fin Nm)
    (u : Unit) : targetIrsChannel dm lam Nm thetaTi k u = irsSteering dm lam Nm thetaTi k := by rfl

/-- IRS$_m$-to-radar channel matrix
$\mathbf{H}_{ir,m} = \mathbf{a}_r(\theta_{ri,m}) \mathbf{b}_m(\theta_{ri,m})^{\top} \in
\mathbb{C}^{N_r \times N_m}$. -/
noncomputable def irsRxChannel (d dm lam : ℝ) (Nr Nm : ℕ) (thetaRi : ℝ) :
    Matrix (Fin Nr) (Fin Nm) ℂ :=
  Matrix.vecMulVec (rxSteering d lam Nr thetaRi) (irsSteering dm lam Nm thetaRi)
theorem irsRxChannel_def (d dm lam : ℝ) (Nr Nm : ℕ) (thetaRi : ℝ) :
    irsRxChannel d dm lam Nr Nm thetaRi =
      Matrix.vecMulVec (rxSteering d lam Nr thetaRi) (irsSteering dm lam Nm thetaRi) := by rfl
@[simp, grind =] theorem irsRxChannel_apply (d dm lam : ℝ) (Nr Nm : ℕ) (thetaRi : ℝ)
    (i : Fin Nr) (k : Fin Nm) : irsRxChannel d dm lam Nr Nm thetaRi i k =
      rxSteering d lam Nr thetaRi i * irsSteering dm lam Nm thetaRi k := by rfl

/-- Collocated ULA channel reciprocity: when $N_r = N_t$ and transmit/receive share the
radar-to-IRS$_m$ angle $\theta_{ri,m}$, $\mathbf{H}_{ir,m} = \mathbf{H}_{ri,m}^{\top}$. -/
theorem irsRxChannel_eq_transpose_txIrsChannel (d dm lam : ℝ) (Nt Nm : ℕ) (thetaRi : ℝ) :
    irsRxChannel d dm lam Nt Nm thetaRi = (txIrsChannel d dm lam Nm Nt thetaRi)ᵀ := by
  ext i k; simp [rxSteering_apply, txSteering_apply, mul_comm]

/-- Diagonal IRS passive phase-shift matrix $\boldsymbol{\Phi}_m = \mathrm{Diag}(\mathbf{v}_m)$. -/
def phaseShiftDiag {Nm : ℕ} (v : Fin Nm → ℂ) : Matrix (Fin Nm) (Fin Nm) ℂ := Matrix.diagonal v
theorem phaseShiftDiag_def {Nm : ℕ} (v : Fin Nm → ℂ) :
    phaseShiftDiag v = Matrix.diagonal v := by rfl
@[simp, grind =] theorem phaseShiftDiag_apply {Nm : ℕ} (v : Fin Nm → ℂ) (i j : Fin Nm) :
    phaseShiftDiag v i j = if i = j then v i else 0 := by simp [phaseShiftDiag, diagonal_apply]

/-- Complete NLoS radar-IRS$_m$-target-IRS$_m$-radar channel matrix
$\mathbf{H}_m = \mathbf{H}_{ir,m} \boldsymbol{\Phi}_m \mathbf{H}_{ti,m}
\mathbf{H}_{it,m} \boldsymbol{\Phi}_m \mathbf{H}_{ri,m}$. -/
noncomputable def irsChannel (d dm lam : ℝ) (Nr Nt Nm : ℕ) (thetaRi thetaTi : ℝ)
    (vm : Fin Nm → ℂ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  irsRxChannel d dm lam Nr Nm thetaRi * phaseShiftDiag vm * targetIrsChannel dm lam Nm thetaTi *
    irsTargetChannel dm lam Nm thetaTi * phaseShiftDiag vm * txIrsChannel d dm lam Nm Nt thetaRi
theorem irsChannel_def (d dm lam : ℝ) (Nr Nt Nm : ℕ) (thetaRi thetaTi : ℝ) (vm : Fin Nm → ℂ) :
    irsChannel d dm lam Nr Nt Nm thetaRi thetaTi vm =
      irsRxChannel d dm lam Nr Nm thetaRi * phaseShiftDiag vm *
        targetIrsChannel dm lam Nm thetaTi * irsTargetChannel dm lam Nm thetaTi *
        phaseShiftDiag vm * txIrsChannel d dm lam Nm Nt thetaRi := by rfl

/-- Combined scalar complex gain across the $N_m$ reflecting elements of IRS$_m$. -/
noncomputable def irsScalarFactor (dm lam : ℝ) (Nm : ℕ) (thetaRi thetaTi : ℝ)
    (vm : Fin Nm → ℂ) : ℂ :=
  ∑ k : Fin Nm, vm k * irsSteering dm lam Nm thetaRi k * irsSteering dm lam Nm thetaTi k
theorem irsScalarFactor_def (dm lam : ℝ) (Nm : ℕ) (thetaRi thetaTi : ℝ) (vm : Fin Nm → ℂ) :
    irsScalarFactor dm lam Nm thetaRi thetaTi vm =
      ∑ k : Fin Nm, vm k * irsSteering dm lam Nm thetaRi k * irsSteering dm lam Nm thetaTi k := by
  rfl

/-- Rank-one scalar factorization of the NLoS multi-IRS channel matrix:
$\mathbf{H}_m = s_m(\theta, \mathbf{v}_m)^2 \mathbf{a}_r(\theta_{ri,m})
\mathbf{a}_t(\theta_{ri,m})^{\top}$. -/
theorem irsChannel_eq_sq_smul_vecMulVec (d dm lam : ℝ) (Nr Nt Nm : ℕ) (thetaRi thetaTi : ℝ)
    (vm : Fin Nm → ℂ) :
    irsChannel d dm lam Nr Nt Nm thetaRi thetaTi vm =
      irsScalarFactor dm lam Nm thetaRi thetaTi vm ^ 2 •
        Matrix.vecMulVec (rxSteering d lam Nr thetaRi) (txSteering d lam Nt thetaRi) := by
  ext i j
  simp only [irsChannel, Matrix.mul_apply, irsRxChannel_apply, phaseShiftDiag_apply,
    targetIrsChannel_apply, irsTargetChannel_apply, txIrsChannel_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fintype.sum_unique, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    irsScalarFactor, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

end Channels

/-! ### Continuous-Time Received Signal Models -/

section ContinuousSignal

/-- Full continuous-time received signal $\mathbf{y}(t) \in \mathbb{C}^{N_r}$ combining the direct
LoS path, single-bounce radar-IRS-target-radar and radar-target-IRS-radar paths, double-bounce
radar-IRS-target-IRS-radar paths, and additive noise $\mathbf{w}(t)$. -/
noncomputable def fullContinuousReceivedSignal {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaTr : ℝ) (thetaRi thetaTi : Fin M → ℝ) (v : Fin M → Fin Nm → ℂ)
    (alphaRtr : ℂ) (alphaRitr alphaRtir alphaRitir : Fin M → ℂ)
    (tauRtr : ℝ) (tauRitr tauRtir tauRitir : Fin M → ℝ)
    (x : ℝ → Fin Nt → ℂ) (w : ℝ → Fin Nr → ℂ) (t : ℝ) : Fin Nr → ℂ :=
  alphaRtr • (losChannel d lam Nr Nt thetaTr *ᵥ x (t - tauRtr)) +
    (∑ m : Fin M, alphaRitr m •
      ((losRxChannel d lam Nr thetaTr * irsTargetChannel (dm m) lam Nm (thetaTi m) *
        phaseShiftDiag (v m) * txIrsChannel d (dm m) lam Nm Nt (thetaRi m)) *ᵥ
        x (t - tauRitr m))) +
    (∑ m : Fin M, alphaRtir m •
      ((irsRxChannel d (dm m) lam Nr Nm (thetaRi m) * phaseShiftDiag (v m) *
        targetIrsChannel (dm m) lam Nm (thetaTi m) * losTxChannel d lam Nt thetaTr) *ᵥ
        x (t - tauRtir m))) +
    (∑ m : Fin M, alphaRitir m •
      (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (thetaTi m) (v m) *ᵥ x (t - tauRitir m))) +
    w t

theorem fullContinuousReceivedSignal_def {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaTr : ℝ) (thetaRi thetaTi : Fin M → ℝ) (v : Fin M → Fin Nm → ℂ)
    (alphaRtr : ℂ) (alphaRitr alphaRtir alphaRitir : Fin M → ℂ)
    (tauRtr : ℝ) (tauRitr tauRtir tauRitir : Fin M → ℝ)
    (x : ℝ → Fin Nt → ℂ) (w : ℝ → Fin Nr → ℂ) (t : ℝ) :
    fullContinuousReceivedSignal d lam dm thetaTr thetaRi thetaTi v
        alphaRtr alphaRitr alphaRtir alphaRitir tauRtr tauRitr tauRtir tauRitir x w t =
      alphaRtr • (losChannel d lam Nr Nt thetaTr *ᵥ x (t - tauRtr)) +
        (∑ m : Fin M, alphaRitr m •
          ((losRxChannel d lam Nr thetaTr * irsTargetChannel (dm m) lam Nm (thetaTi m) *
            phaseShiftDiag (v m) * txIrsChannel d (dm m) lam Nm Nt (thetaRi m)) *ᵥ
            x (t - tauRitr m))) +
        (∑ m : Fin M, alphaRtir m •
          ((irsRxChannel d (dm m) lam Nr Nm (thetaRi m) * phaseShiftDiag (v m) *
            targetIrsChannel (dm m) lam Nm (thetaTi m) * losTxChannel d lam Nt thetaTr) *ᵥ
            x (t - tauRtir m))) +
        (∑ m : Fin M, alphaRitir m •
          (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (thetaTi m) (v m) *ᵥ
            x (t - tauRitir m))) +
        w t := by rfl

/-- NLoS-only continuous-time received signal $\mathbf{y}(t) \in \mathbb{C}^{N_r}$ under LoS and
single-bounce blockage. -/
noncomputable def nlosContinuousReceivedSignal {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi thetaTi : Fin M → ℝ) (v : Fin M → Fin Nm → ℂ)
    (alpha : Fin M → ℂ) (tau : Fin M → ℝ)
    (x : ℝ → Fin Nt → ℂ) (w : ℝ → Fin Nr → ℂ) (t : ℝ) : Fin Nr → ℂ :=
  (∑ m : Fin M, alpha m •
    (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (thetaTi m) (v m) *ᵥ x (t - tau m))) + w t
theorem nlosContinuousReceivedSignal_def {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi thetaTi : Fin M → ℝ) (v : Fin M → Fin Nm → ℂ)
    (alpha : Fin M → ℂ) (tau : Fin M → ℝ)
    (x : ℝ → Fin Nt → ℂ) (w : ℝ → Fin Nr → ℂ) (t : ℝ) :
    nlosContinuousReceivedSignal d lam dm thetaRi thetaTi v alpha tau x w t =
      (∑ m : Fin M, alpha m •
        (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (thetaTi m) (v m) *ᵥ x (t - tau m))) +
        w t := by rfl

/-- Under LoS and single-bounce blockage ($\alpha_{rtr} = \alpha_{ritr,m} = \alpha_{rtir,m} = 0$),
the full continuous-time signal reduces identically to the NLoS continuous-time signal. -/
theorem fullContinuousReceivedSignal_eq_nlos {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaTr : ℝ) (thetaRi thetaTi : Fin M → ℝ) (v : Fin M → Fin Nm → ℂ)
    (alphaRitir : Fin M → ℂ) (tauRtr : ℝ) (tauRitr tauRtir tauRitir : Fin M → ℝ)
    (x : ℝ → Fin Nt → ℂ) (w : ℝ → Fin Nr → ℂ) (t : ℝ) :
    fullContinuousReceivedSignal d lam dm thetaTr thetaRi thetaTi v
        0 0 0 alphaRitir tauRtr tauRitr tauRtir tauRitir x w t =
      nlosContinuousReceivedSignal d lam dm thetaRi thetaTi v alphaRitir tauRitir x w t := by
  simp [fullContinuousReceivedSignal, nlosContinuousReceivedSignal]

end ContinuousSignal

/-! ### Column-Major Vectorization, Kronecker Products, and Commutation Matrix -/

section Vectorization

private lemma vecCol_sum {ι r c : Type*} (s : Finset ι) (f : ι → Matrix r c ℂ) :
    Matrix.vecCol (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.vecCol (f i) := by
  ext p; simp [Matrix.vecCol_apply, Matrix.sum_apply]

/-- Mixed-product column-major Kronecker identity:
$(\mathbf{B}^{\top} \otimes \mathbf{M}) \mathrm{vec}(\mathbf{X}) =
\mathrm{vec}(\mathbf{M}\mathbf{X}\mathbf{B})$. -/
theorem transpose_kronecker_mulVec_vecCol {p q n k : ℕ}
    (M : Matrix (Fin p) (Fin q) ℂ) (X : Matrix (Fin q) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin k) ℂ) :
    Matrix.kroneckerMap (· * ·) Bᵀ M *ᵥ Matrix.vecCol X = Matrix.vecCol (M * X * B) := by
  ext ⟨c, r⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ (i : Fin n) (j : Fin q),
      Matrix.kroneckerMap (· * ·) Bᵀ M (c, r) (i, j) * Matrix.vecCol X (i, j) =
        M r j * X j i * B i c := fun i j ↦ by simp [Matrix.kroneckerMap_apply]; ring
  simp_rw [hterm, Matrix.vecCol_apply, Matrix.mul_apply, Finset.sum_mul]

/-- Left-multiplication column-major Kronecker identity:
$(\mathbf{I}_n \otimes \mathbf{M}) \mathrm{vec}(\mathbf{X}) =
\mathrm{vec}(\mathbf{M}\mathbf{X})$. -/
theorem kronecker_one_mulVec_vecCol {p q n : ℕ}
    (M : Matrix (Fin p) (Fin q) ℂ) (X : Matrix (Fin q) (Fin n) ℂ) :
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) M *ᵥ Matrix.vecCol X =
      Matrix.vecCol (M * X) := by
  simpa using transpose_kronecker_mulVec_vecCol M X (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Right-multiplication column-major Kronecker identity:
$(\mathbf{B}^{\top} \otimes \mathbf{I}_p) \mathrm{vec}(\mathbf{X}) =
\mathrm{vec}(\mathbf{X}\mathbf{B})$. -/
theorem transpose_kronecker_one_mulVec_vecCol {p q k : ℕ}
    (X : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin q) (Fin k) ℂ) :
    Matrix.kroneckerMap (· * ·) Bᵀ (1 : Matrix (Fin p) (Fin p) ℂ) *ᵥ Matrix.vecCol X =
      Matrix.vecCol (X * B) := by
  simpa using transpose_kronecker_mulVec_vecCol (1 : Matrix (Fin p) (Fin p) ℂ) X B

/-- Product of $(\mathbf{v} \otimes \mathbf{I}_n)$ with a column vector $\mathbf{w}$. -/
theorem col_kronecker_one_mulVec {n : ℕ} (v w : Fin n → ℂ) (p : Fin n × Fin n) :
    (Matrix.kroneckerMap (· * ·) (Matrix.replicateCol Unit v)
      (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun q : Unit × Fin n ↦ w q.2) p =
      v p.1 * w p.2 := by
  simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

/-- Product of $(\mathbf{I}_n \otimes \mathbf{v})$ with a column vector $\mathbf{w}$. -/
theorem one_kronecker_col_mulVec {n : ℕ} (v w : Fin n → ℂ) (p : Fin n × Fin n) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ)
      (Matrix.replicateCol Unit v) *ᵥ fun q : Fin n × Unit ↦ w q.1) p =
      w p.1 * v p.2 := by
  simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_comm]

/-- Left Kronecker-vectorization identity for rank-one outer products:
$\mathrm{vec}(\mathbf{v}\mathbf{v}^{\top}) = (\mathbf{v} \otimes \mathbf{I}_n)\mathbf{v}$. -/
theorem vecCol_vecMulVec_self_eq_col_kronecker_one {n : ℕ} (v : Fin n → ℂ) :
    Matrix.vecCol (Matrix.vecMulVec v v) =
      Matrix.kroneckerMap (· * ·) (Matrix.replicateCol Unit v)
        (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun q : Unit × Fin n ↦ v q.2 := by
  ext p; rw [col_kronecker_one_mulVec]; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Right Kronecker-vectorization identity for rank-one outer products:
$\mathrm{vec}(\mathbf{v}\mathbf{v}^{\top}) = (\mathbf{I}_n \otimes \mathbf{v})\mathbf{v}$. -/
theorem vecCol_vecMulVec_self_eq_one_kronecker_col {n : ℕ} (v : Fin n → ℂ) :
    Matrix.vecCol (Matrix.vecMulVec v v) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.replicateCol Unit v) *ᵥ fun q : Fin n × Unit ↦ v q.1 := by
  ext p; rw [one_kronecker_col_mulVec]; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Symmetry identity for Kronecker-vectorized outer-product operators:
$(\mathbf{v}_1 \otimes \mathbf{I}_n)\mathbf{v}_2 =
(\mathbf{I}_n \otimes \mathbf{v}_2)\mathbf{v}_1$. -/
theorem col_kronecker_one_mulVec_eq_one_kronecker_col_mulVec {n : ℕ} (v₁ v₂ : Fin n → ℂ) :
    (Matrix.kroneckerMap (· * ·) (Matrix.replicateCol Unit v₁)
        (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun q : Unit × Fin n ↦ v₂ q.2) =
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.replicateCol Unit v₂) *ᵥ fun q : Fin n × Unit ↦ v₁ q.1) := by
  ext p; rw [col_kronecker_one_mulVec, one_kronecker_col_mulVec]

/-- The commutation matrix $\mathbf{P} \in \mathbb{C}^{(q \times p) \times (p \times q)}$ sending
a vector indexed by `(a, b)` to `(b, a)`. -/
def commutationMatrix (p q : ℕ) : Matrix (Fin q × Fin p) (Fin p × Fin q) ℂ :=
  Matrix.of fun a b ↦ if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0
theorem commutationMatrix_def (p q : ℕ) :
    commutationMatrix p q = Matrix.of fun a b ↦ if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0 := by rfl
@[simp, grind =] theorem commutationMatrix_apply (p q : ℕ) (a : Fin q × Fin p)
    (b : Fin p × Fin q) : commutationMatrix p q a b = if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0 := by
  rfl

/-- Multiplication by the commutation matrix transposes coordinate pairs. -/
@[simp, grind =] theorem commutationMatrix_mulVec (p q : ℕ) (v : Fin p × Fin q → ℂ)
    (a : Fin q × Fin p) : (commutationMatrix p q *ᵥ v) a = v (a.2, a.1) := by
  simp only [Matrix.mulVec, dotProduct, commutationMatrix_apply, Fintype.sum_prod_type]
  have hrew : ∀ (x : Fin p) (y : Fin q),
      (if a.1 = y ∧ a.2 = x then (1 : ℂ) else 0) * v (x, y) =
        if y = a.1 then if x = a.2 then v (x, y) else 0 else 0 := fun x y ↦ by
    by_cases hy : y = a.1 <;> by_cases hx : x = a.2 <;> simp [hx, hy, eq_comm]
  simp_rw [hrew]; simp

/-- Defining property of the commutation matrix:
$\mathbf{P} \mathrm{vec}(\mathbf{A}) = \mathrm{vec}(\mathbf{A}^{\top})$. -/
theorem commutationMatrix_mulVec_vecCol {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    commutationMatrix q p *ᵥ Matrix.vecCol A = Matrix.vecCol Aᵀ := by ext ⟨a₁, a₂⟩; simp

end Vectorization

/-! ### Discrete-Time Slow-Time Received Signal Model and Angle-Offset Parameterization -/

section ReceivedSignal

/-- Discrete-time slow-time received signal vector at a single pulse sample:
$\mathbf{y}[n] = \sum_{m=1}^{M} \alpha_m \mathbf{H}_m \mathbf{x}[n] + \mathbf{w}[n] \in
\mathbb{C}^{N_r}$. -/
noncomputable def receivedVec {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (x : Fin Nt → ℂ) (w : Fin Nr → ℂ) : Fin Nr → ℂ :=
  (∑ m : Fin M, alpha m •
    (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m) *ᵥ x)) + w
theorem receivedVec_def {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (x : Fin Nt → ℂ) (w : Fin Nr → ℂ) :
    receivedVec d lam dm thetaRi offsets theta v alpha x w =
      (∑ m : Fin M, alpha m •
        (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m) *ᵥ x)) + w := by
  rfl
@[simp, grind =] theorem receivedVec_apply {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (x : Fin Nt → ℂ) (w : Fin Nr → ℂ) (i : Fin Nr) :
    receivedVec d lam dm thetaRi offsets theta v alpha x w i =
      (∑ m : Fin M, alpha m *
        (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m) *ᵥ x) i) +
        w i := by simp [receivedVec]

/-- Discrete-time slow-time received signal matrix
$\mathbf{Y} = \sum_{m} \alpha_m \mathbf{H}_m \mathbf{X} + \mathbf{W} \in
\mathbb{C}^{N_r \times N}$. -/
noncomputable def receivedMatrix {M Nr Nt N : ℕ} (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (W : Matrix (Fin Nr) (Fin N) ℂ) :
    Matrix (Fin Nr) (Fin N) ℂ :=
  (∑ m : Fin M, alpha m •
    irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m) * X) + W
theorem receivedMatrix_def {M Nr Nt N : ℕ} (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (W : Matrix (Fin Nr) (Fin N) ℂ) :
    receivedMatrix d lam dm Nm thetaRi offsets theta v alpha X W =
      (∑ m : Fin M, alpha m •
        irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m) * X) + W := by rfl
@[simp, grind =] theorem receivedMatrix_apply {M Nr Nt N : ℕ} (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (W : Matrix (Fin Nr) (Fin N) ℂ) (i : Fin Nr) (n : Fin N) :
    receivedMatrix d lam dm Nm thetaRi offsets theta v alpha X W i n =
      (∑ m : Fin M, alpha m *
        (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m) * X) i n) +
        W i n := by simp [receivedMatrix, Matrix.sum_apply, Matrix.smul_mul]

/-- Column `n` of `receivedMatrix` equals `receivedVec` applied to column `n` of `X` and `W`. -/
theorem receivedMatrix_col {M Nr Nt N : ℕ} (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (W : Matrix (Fin Nr) (Fin N) ℂ) (n : Fin N) (i : Fin Nr) :
    receivedMatrix d lam dm Nm thetaRi offsets theta v alpha X W i n =
      receivedVec d lam dm thetaRi offsets theta v alpha (fun j ↦ X j n) (fun r ↦ W r n) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Effective Kronecker-structured transmit waveform matrix
$\tilde{\mathbf{X}} = \mathbf{X}^{\top} \otimes \mathbf{I}_{N_r}$. -/
def effectiveWaveformMat {Nt N : ℕ} (X : Matrix (Fin Nt) (Fin N) ℂ) (Nr : ℕ) :
    Matrix (Fin N × Fin Nr) (Fin Nt × Fin Nr) ℂ :=
  Matrix.kroneckerMap (· * ·) Xᵀ (1 : Matrix (Fin Nr) (Fin Nr) ℂ)
theorem effectiveWaveformMat_def {Nt N : ℕ} (X : Matrix (Fin Nt) (Fin N) ℂ) (Nr : ℕ) :
    effectiveWaveformMat X Nr =
      Matrix.kroneckerMap (· * ·) Xᵀ (1 : Matrix (Fin Nr) (Fin Nr) ℂ) := by rfl
@[simp, grind =] theorem effectiveWaveformMat_apply {Nt N : ℕ} (X : Matrix (Fin Nt) (Fin N) ℂ)
    (Nr : ℕ) (p : Fin N × Fin Nr) (q : Fin Nt × Fin Nr) :
    effectiveWaveformMat X Nr p q = X q.1 p.1 * if p.2 = q.2 then 1 else 0 := by
  simp [effectiveWaveformMat, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Concatenated vectorized channel matrix
$\tilde{\mathbf{H}}(\theta) = [\tilde{\mathbf{H}}_1, \dots, \tilde{\mathbf{H}}_M]$ whose $m$-th
column is $\mathrm{vec}(\mathbf{H}_m(\theta))$. -/
noncomputable def channelStackMat {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) : Matrix (Fin Nt × Fin Nr) (Fin M) ℂ :=
  Matrix.of fun p m ↦
    Matrix.vecCol (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m)) p
theorem channelStackMat_def {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ) (v : Fin M → Fin Nm → ℂ) :
    channelStackMat d lam dm thetaRi offsets theta v = Matrix.of fun p m ↦
      Matrix.vecCol (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m)) p := by
  rfl
@[simp, grind =] theorem channelStackMat_apply {M Nr Nt Nm : ℕ} (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (p : Fin Nt × Fin Nr) (m : Fin M) :
    channelStackMat d lam dm thetaRi offsets theta v p m =
      Matrix.vecCol (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m)) p := by
  rfl

/-- Signal mean vector $\boldsymbol{\mu}(\theta) = \tilde{\mathbf{X}} \tilde{\mathbf{H}}(\theta)
\boldsymbol{\alpha} \in \mathbb{C}^{N \times N_r}$. -/
noncomputable def signalMeanVec {M Nr Nt N : ℕ} (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) : Fin N × Fin Nr → ℂ :=
  effectiveWaveformMat X Nr *ᵥ (channelStackMat d lam dm thetaRi offsets theta v *ᵥ alpha)
theorem signalMeanVec_def {M Nr Nt N : ℕ} (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) :
    signalMeanVec d lam dm Nm thetaRi offsets theta v alpha X =
      effectiveWaveformMat X Nr *ᵥ (channelStackMat d lam dm thetaRi offsets theta v *ᵥ alpha) := by
  rfl

/-- Exact vectorized slow-time signal model:
$\mathrm{vec}(\mathbf{Y}) = \tilde{\mathbf{X}} \tilde{\mathbf{H}}(\theta) \boldsymbol{\alpha} +
\mathrm{vec}(\mathbf{W})$. -/
theorem vecCol_receivedMatrix {M Nr Nt N : ℕ} (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (W : Matrix (Fin Nr) (Fin N) ℂ) :
    Matrix.vecCol (receivedMatrix d lam dm Nm thetaRi offsets theta v alpha X W) =
      signalMeanVec d lam dm Nm thetaRi offsets theta v alpha X + Matrix.vecCol W := by
  have hcol : channelStackMat d lam dm thetaRi offsets theta v *ᵥ alpha =
      ∑ m : Fin M, alpha m •
        Matrix.vecCol (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m)) := by
    ext p
    simp only [Matrix.mulVec, dotProduct, channelStackMat_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [signalMeanVec, hcol, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul]
  have hterm (m : Fin M) :
      effectiveWaveformMat X Nr *ᵥ
          Matrix.vecCol (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m)) =
        Matrix.vecCol
          (irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m) * X) :=
    transpose_kronecker_one_mulVec_vecCol _ X
  simp_rw [hterm]
  rw [receivedMatrix, Matrix.vecCol_add, vecCol_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.vecCol_smul]

/-- Affine NLoS target-angle vector map
$\theta \mapsto [\theta + \theta_1, \dots, \theta + \theta_M]^{\top}$. -/
def doaShiftMap {M : ℕ} (offsets : Fin M → ℝ) (theta : ℝ) : Fin M → ℝ := fun m ↦ theta + offsets m
theorem doaShiftMap_def {M : ℕ} (offsets : Fin M → ℝ) (theta : ℝ) :
    doaShiftMap offsets theta = fun m ↦ theta + offsets m := by rfl
@[simp, grind =] theorem doaShiftMap_apply {M : ℕ} (offsets : Fin M → ℝ) (theta : ℝ) (m : Fin M) :
    doaShiftMap offsets theta m = theta + offsets m := by rfl

/-- Exact injectivity criterion for the NLoS DoA map `doaShiftMap`: it is injective if and
only if at least one IRS platform is present ($0 < M$). -/
theorem injective_doaShiftMap_iff {M : ℕ} (offsets : Fin M → ℝ) :
    Function.Injective (doaShiftMap offsets) ↔ 0 < M := by
  constructor
  · intro hinj
    by_contra hM
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos hM
    subst hM0
    have h01 : (0 : ℝ) = 1 := hinj (funext fun m ↦ m.elim0)
    norm_num at h01
  · intro hM θ₁ θ₂ h
    have h0 := congr_fun h ⟨0, hM⟩
    simp only [doaShiftMap_apply] at h0
    linarith

/-- For any non-empty multi-IRS configuration ($M \ge 1$) with known angular offsets $\theta_m$,
the map $\theta \mapsto (\theta + \theta_m)_{m=1}^M$ defines a homeomorphism between $\mathbb{R}$
and the range of NLoS target DoAs, identifying NLoS DoA vector estimation with scalar LoS DoA
estimation. -/
def doaShiftEquiv {M : ℕ} [NeZero M] (offsets : Fin M → ℝ) :
    ℝ ≃ₜ Set.range (doaShiftMap offsets) :=
  let i0 : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
  { toFun := fun theta ↦ ⟨doaShiftMap offsets theta, theta, rfl⟩
    invFun := fun z ↦ z.1 i0 - offsets i0
    left_inv := fun theta ↦ by simp
    right_inv := fun z ↦ by
      obtain ⟨θ, hθ⟩ := z.2
      ext m
      simp [← hθ]
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_pi fun m ↦ continuous_id.add continuous_const
    continuous_invFun :=
      ((continuous_apply i0).comp continuous_subtype_val).sub continuous_const }

@[simp, grind =] theorem doaShiftEquiv_apply {M : ℕ} [NeZero M] (offsets : Fin M → ℝ) (theta : ℝ) :
    (doaShiftEquiv offsets theta).1 = doaShiftMap offsets theta := by rfl

@[simp, grind =] theorem doaShiftEquiv_symm_apply {M : ℕ} [NeZero M] (offsets : Fin M → ℝ)
    (z : Set.range (doaShiftMap offsets)) :
    (doaShiftEquiv offsets).symm z = z.1 ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩ -
      offsets ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩ := by rfl

end ReceivedSignal

end Papers.arxiv_2210_14458
