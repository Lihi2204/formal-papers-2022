module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea L. Miller, Peter J. Smith, Pawel A.
   Dmochowski, "Optimal Phase Design for RIS Channel Estimation", arXiv:2210.09605 (v1),
   https://arxiv.org/abs/2210.09605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.ComplexHutchinson
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2210_09605.SystemModel
public import Papers.arxiv_2210_09605.VuraInterpolation
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Two-Stage Uplink Channel Estimation Protocol and Error Covariance Decomposition

This module formalizes the two-stage RIS-assisted uplink channel estimation protocol from
Chelsea L. Miller, Peter J. Smith, and Pawel A. Dmochowski, *Optimal Phase Design for RIS Channel
Estimation* (`arXiv:2210.09605v1`), including Stage 1 pilot stacking, LMMSE estimation,
decomposition into RIS-BS scattering error $\boldsymbol{\epsilon}_1$ and processed noise
$\boldsymbol{\epsilon}_2$, exact complex-Gaussian covariance identities on
`TauCeti.Probability.properComplexGaussianMeasure` and `Matrix.matrixExpectation`, and Stage 2
total-channel refinement and re-estimation (re-exporting VURA column interpolation from
`Papers.arxiv_2210_09605.VuraInterpolation`). All declarations and proofs hold under standard
Lean axioms.

## Main declarations

* `IsUnitModulusMatrix`, `trainingPhaseCol`, `trainingPhaseDiag`, `phaseCorrMatrix`,
  `isHermitian_phaseCorrMatrix`, `posSemidef_phaseCorrMatrix`, `trace_phaseCorrMatrix`,
  `phaseSumVec`, `quadFormVec`, and `schurScalar`: RIS training phase matrix $\boldsymbol{\Phi}$,
  diagonal slot matrices $\boldsymbol{\Psi}_t$, positive-semidefinite correlation matrix
  $\boldsymbol{\Omega}$ with trace $\tau_1 N$, sum vector $\boldsymbol{\omega}$, and Schur scalar
  $\alpha = \tau_1 - \boldsymbol{\omega}^\dagger \boldsymbol{\Omega}^{-1} \boldsymbol{\omega}$.
* `obsSlotBlock`, `obsMatrix`, `estObsMatrix`, `errObsMatrix`, `stage1ReceivedVec`,
  `lmmseEstimatorMatrix`, `stage1Estimate`, `scatteringError`, `noiseError`, and
  `stage1Estimate_eq_add_errors`: Stage 1 pilot observation decomposition
  $\mathbf{V} = \hat{\mathbf{V}} + \tilde{\mathbf{V}}$, LMMSE estimator, and error split
  $\hat{\mathbf{h}} = \mathbf{h} + \boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2$.
* `bsNoiseMeasure`, `integral_noiseError_eq_zero`, `matrixExpect_noiseError_outer`,
  `matrixExpect_noiseError_lmmse_eq_inv`, and `matrixExpect_totalError_outer_eq_add`: standard
  circularly symmetric complex Gaussian BS noise
  $\mathbf{n} \sim \mathcal{CN}(0, \mathbf{I}_{M\tau_1})$, proof of
  $\mathbb{E}[\boldsymbol{\epsilon}_2 \boldsymbol{\epsilon}_2^\dagger] =
  (\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1}$ using canonical `Matrix.matrixExpectation`,
  and exact covariance decomposition
  $\mathbb{E}[(\boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2)
  (\boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2)^\dagger] =
  \mathbb{E}[\boldsymbol{\epsilon}_1 \boldsymbol{\epsilon}_1^\dagger] +
  \mathbb{E}[\boldsymbol{\epsilon}_2 \boldsymbol{\epsilon}_2^\dagger]$.
* `stage1TotalChannelEst`, `stage2ReceivedSlot`, `stage2TotalChannelEst`, `refineWeight1`,
  `refineWeight2`, `reestimateWeight1`, `reestimateWeight2`, and
  `stage2TotalChannelEst_reestimate_with_noise`: Stage 1 total channel estimate
  $\hat{\mathbf{h}}^{\mathrm{TOT}}_{\tau_1}$ and Stage 2 pilot measurements with weighted
  refinement / re-estimation protocol.

## Source correspondence

* Section III-A, Eqs. (8)–(13):
  `obsMatrix`, `estObsMatrix`, `errObsMatrix`, `stage1ReceivedVec`, `stage1Estimate`,
  `scatteringError`, `noiseError`, `stage1Estimate_eq_add_errors`,
  `matrixExpect_totalError_outer_eq_add`, `stage1TotalChannelEst`.
* Section III-B, Eqs. (14)–(15): `stage2ReceivedSlot`,
  `stage2TotalChannelEst`, `refineWeight1`, `refineWeight2`,
  `stage2TotalChannelEst_reestimate_with_noise`, `stage2TotalChannelEst_reestimate_noiseless`.
* Section IV-A, Eq. (16), and Appendix A, Eq. (46): `phaseCorrMatrix`, `trace_phaseCorrMatrix`,
  `phaseSumVec`, `quadFormVec`, `schurScalar`, `matrixExpect_noiseError_lmmse_eq_inv`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open MeasureTheory TauCeti.Probability
open scoped BigOperators Matrix ComplexConjugate ENNReal ComplexOrder

/-! ### RIS Training Phase Matrix and Correlation Summary Operators -/

/-- Predicate asserting that every entry of an $N \times \tau_1$ RIS training phase matrix
$\boldsymbol{\Phi}$ has unit modulus $\|\Phi_{i,t}\| = 1$. -/
def IsUnitModulusMatrix {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) : Prop :=
  ∀ i : Fin N, ∀ t : Fin tau1, ‖Phi i t‖ = 1

@[simp] theorem isUnitModulusMatrix_iff {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    IsUnitModulusMatrix Phi ↔ ∀ i : Fin N, ∀ t : Fin tau1, ‖Phi i t‖ = 1 := by rfl

/-- The $t$-th training phase column vector $\boldsymbol{\psi}_t \in \mathbb{C}^N$ extracted from
the $N \times \tau_1$ training phase matrix $\boldsymbol{\Phi}$. -/
def trainingPhaseCol {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) (t : Fin tau1) :
    Fin N → ℂ :=
  fun i ↦ Phi i t

@[simp] theorem trainingPhaseCol_apply {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (t : Fin tau1) (i : Fin N) : trainingPhaseCol Phi t i = Phi i t := by rfl

/-- Each column $\boldsymbol{\psi}_t$ of a unit-modulus training phase matrix $\boldsymbol{\Phi}$
is a unit-modulus vector. -/
theorem isUnitModulusVec_trainingPhaseCol {N tau1 : ℕ} {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hPhi : IsUnitModulusMatrix Phi) (t : Fin tau1) :
    IsUnitModulusVec (trainingPhaseCol Phi t) := by
  rw [isUnitModulusVec_iff]
  exact fun i ↦ hPhi i t

/-- Diagonal RIS training phase matrix $\boldsymbol{\Psi}_t = \mathrm{diag}(\boldsymbol{\psi}_t)
\in \mathbb{C}^{N \times N}$ applied during pilot time slot $t$. -/
def trainingPhaseDiag {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) (t : Fin tau1) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (trainingPhaseCol Phi t)

/-- Unfolding identity for `trainingPhaseDiag`. -/
theorem trainingPhaseDiag_def {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) (t : Fin tau1) :
    trainingPhaseDiag Phi t = Matrix.diagonal (trainingPhaseCol Phi t) := by rfl

@[simp] theorem trainingPhaseDiag_apply {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (t : Fin tau1) (i j : Fin N) :
    trainingPhaseDiag Phi t i j = if i = j then Phi i t else 0 := by
  exact Matrix.diagonal_apply (trainingPhaseCol Phi t) i j

@[simp] theorem conjTranspose_trainingPhaseDiag {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (t : Fin tau1) :
    (trainingPhaseDiag Phi t).conjTranspose =
      Matrix.diagonal (fun i ↦ star (Phi i t)) := by
  rw [trainingPhaseDiag_def, Matrix.diagonal_conjTranspose]
  rfl

/-- Unitarity $\boldsymbol{\Psi}_t \boldsymbol{\Psi}_t^\dagger = \mathbf{I}_N$ of each diagonal slot
phase matrix for a unit-modulus training matrix $\boldsymbol{\Phi}$. -/
theorem trainingPhaseDiag_mul_conjTranspose {N tau1 : ℕ} {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hPhi : IsUnitModulusMatrix Phi) (t : Fin tau1) :
    trainingPhaseDiag Phi t * (trainingPhaseDiag Phi t).conjTranspose = 1 := by
  rw [trainingPhaseDiag_def, ← risSteeringDiag_def]
  exact risSteeringDiag_mul_conjTranspose (isUnitModulusVec_trainingPhaseCol hPhi t)

/-- Unitarity $\boldsymbol{\Psi}_t^\dagger \boldsymbol{\Psi}_t = \mathbf{I}_N$ of each diagonal slot
phase matrix for a unit-modulus training matrix $\boldsymbol{\Phi}$. -/
theorem conjTranspose_mul_trainingPhaseDiag {N tau1 : ℕ} {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hPhi : IsUnitModulusMatrix Phi) (t : Fin tau1) :
    (trainingPhaseDiag Phi t).conjTranspose * trainingPhaseDiag Phi t = 1 := by
  rw [trainingPhaseDiag_def, ← risSteeringDiag_def]
  exact conjTranspose_mul_risSteeringDiag (isUnitModulusVec_trainingPhaseCol hPhi t)

/-- Training phase correlation matrix $\boldsymbol{\Omega} = \sum_{t=1}^{\tau_1}
\boldsymbol{\psi}_t^* \boldsymbol{\psi}_t^{\mathrm{T}} = (\boldsymbol{\Phi}
\boldsymbol{\Phi}^\dagger)^* \in \mathbb{C}^{N \times N}$, with $(i, k)$-entry
$\sum_{t=1}^{\tau_1} \Phi_{i,t}^* \Phi_{k,t}$. -/
def phaseCorrMatrix {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Phi.transpose.conjTranspose * Phi.transpose

/-- Unfolding identity for `phaseCorrMatrix`. -/
theorem phaseCorrMatrix_def {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    phaseCorrMatrix Phi = Phi.transpose.conjTranspose * Phi.transpose := by rfl

@[simp] theorem phaseCorrMatrix_apply {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (i k : Fin N) :
    phaseCorrMatrix Phi i k = ∑ t : Fin tau1, star (Phi i t) * Phi k t := by
  simp [phaseCorrMatrix, Matrix.mul_apply]

/-- The training phase correlation matrix $\boldsymbol{\Omega}$ is Hermitian:
$\boldsymbol{\Omega}^\dagger = \boldsymbol{\Omega}$. -/
@[simp] theorem conjTranspose_phaseCorrMatrix {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    (phaseCorrMatrix Phi).conjTranspose = phaseCorrMatrix Phi := by
  ext i k
  simp [Matrix.conjTranspose_apply, phaseCorrMatrix_apply, mul_comm]

/-- `Matrix.IsHermitian` witness for `phaseCorrMatrix Phi`. -/
theorem isHermitian_phaseCorrMatrix {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    (phaseCorrMatrix Phi).IsHermitian :=
  conjTranspose_phaseCorrMatrix Phi

/-- Every training phase correlation matrix $\boldsymbol{\Omega} =
(\boldsymbol{\Phi}^{\mathrm{T}})^\dagger \boldsymbol{\Phi}^{\mathrm{T}}$ is positive
semidefinite. -/
theorem posSemidef_phaseCorrMatrix {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    (phaseCorrMatrix Phi).PosSemidef := by
  rw [phaseCorrMatrix_def]
  exact Matrix.posSemidef_conjTranspose_mul_self Phi.transpose

/-- For any unit-modulus training phase matrix $\boldsymbol{\Phi}$, every diagonal entry of
$\boldsymbol{\Omega}$ equals $\tau_1$. -/
theorem phaseCorrMatrix_diag_of_isUnitModulusMatrix {N tau1 : ℕ}
    {Phi : Matrix (Fin N) (Fin tau1) ℂ} (hPhi : IsUnitModulusMatrix Phi) (i : Fin N) :
    phaseCorrMatrix Phi i i = (tau1 : ℂ) := by
  rw [phaseCorrMatrix_apply]
  calc
    (∑ t : Fin tau1, star (Phi i t) * Phi i t) = ∑ _t : Fin tau1, (1 : ℂ) :=
      Finset.sum_congr rfl fun t _ ↦ star_mul_self_of_norm_eq_one (hPhi i t)
    _ = (tau1 : ℂ) := by simp

/-- Trace identity $\mathrm{tr}(\boldsymbol{\Omega}) = \tau_1 N$ for every unit-modulus $N \times
\tau_1$ training phase matrix $\boldsymbol{\Phi}$. -/
theorem trace_phaseCorrMatrix {N tau1 : ℕ} {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hPhi : IsUnitModulusMatrix Phi) :
    Matrix.trace (phaseCorrMatrix Phi) = (tau1 : ℂ) * (N : ℂ) := by
  rw [Matrix.trace]
  calc
    (∑ i : Fin N, Matrix.diag (phaseCorrMatrix Phi) i) = ∑ _i : Fin N, (tau1 : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ phaseCorrMatrix_diag_of_isUnitModulusMatrix hPhi i
    _ = (tau1 : ℂ) * (N : ℂ) := by simp [mul_comm]

/-- Conjugate training phase sum vector $\boldsymbol{\omega} = \sum_{t=1}^{\tau_1}
\boldsymbol{\psi}_t^* \in \mathbb{C}^N$. -/
def phaseSumVec {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) : Fin N → ℂ :=
  fun i ↦ ∑ t : Fin tau1, star (Phi i t)

@[simp] theorem phaseSumVec_apply {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) (i : Fin N) :
    phaseSumVec Phi i = ∑ t : Fin tau1, star (Phi i t) := by rfl

/-- The sum $\sum_{t=1}^{\tau_1} \boldsymbol{\Psi}_t$ of the diagonal slot phase matrices equals
$\mathrm{diag}(\boldsymbol{\omega}^*)$. -/
theorem sum_trainingPhaseDiag {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    (∑ t : Fin tau1, trainingPhaseDiag Phi t) =
      Matrix.diagonal (fun i ↦ star (phaseSumVec Phi i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.sum_apply, trainingPhaseDiag_apply, phaseSumVec_apply]
  · simp [Matrix.sum_apply, trainingPhaseDiag_apply, hij]

/-- Hermitian quadratic form $\mathbf{v}^\dagger \mathbf{P} \mathbf{v} =
\sum_{i=1}^N \sum_{k=1}^N v_i^* P_{i,k} v_k = \mathbf{v}^* \cdot (\mathbf{P} \mathbf{v})$ on
$\mathbb{C}^N$. -/
def quadFormVec {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) : ℂ :=
  star v ⬝ᵥ P.mulVec v

/-- Explicit double-sum unfolding of `quadFormVec`. -/
theorem quadFormVec_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    quadFormVec P v = ∑ i : Fin N, ∑ k : Fin N, star (v i) * P i k * v k := by
  simp only [quadFormVec, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

@[simp] theorem quadFormVec_zero {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    quadFormVec P 0 = 0 := by
  simp [quadFormVec]

/-- Schur-complement scalar $\alpha = \tau_1 - \boldsymbol{\omega}^\dagger \boldsymbol{\Omega}^{-1}
\boldsymbol{\omega}$ governing the rank-one partitioned inverse blocks in Stage 1 noise covariance
analysis. -/
def schurScalar {N : ℕ} (tau1 : ℕ) (omega : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (tau1 : ℂ) - quadFormVec OmegaInv omega

/-- Definitional unfolding of `schurScalar`. -/
theorem schurScalar_def {N : ℕ} (tau1 : ℕ) (omega : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) :
    schurScalar tau1 omega OmegaInv = (tau1 : ℂ) - quadFormVec OmegaInv omega := by rfl

@[simp] theorem schurScalar_zero_omega {N : ℕ} (tau1 : ℕ) (OmegaInv : Matrix (Fin N) (Fin N) ℂ) :
    schurScalar tau1 0 OmegaInv = (tau1 : ℂ) := by
  rw [schurScalar_def, quadFormVec_zero, sub_zero]

/-! ### Section III-A: Stage 1 Pilot Observation Matrices, LMMSE Estimation, and Error Split -/

/-- Single-slot $M \times (N + M)$ pilot observation block
$\sqrt{\rho}\,\begin{bmatrix} \mathbf{H}^{\mathrm{BR}'} \boldsymbol{\Psi}_t s_t &
\mathbf{I}_M s_t \end{bmatrix}$ during pilot symbol $s_t$. -/
noncomputable def obsSlotBlock {M N : ℕ} (rho : ℝ) (HBR : Matrix (Fin M) (Fin N) ℂ)
    (Psi_t : Matrix (Fin N) (Fin N) ℂ) (s_t : ℂ) : Matrix (Fin M) (Fin N ⊕ Fin M) ℂ :=
  Matrix.of fun m j ↦
    ↑(Real.sqrt rho) * s_t *
      Sum.elim (fun n ↦ (HBR * Psi_t) m n) (fun m' ↦ (1 : Matrix (Fin M) (Fin M) ℂ) m m') j

@[simp] theorem obsSlotBlock_apply_inl {M N : ℕ} (rho : ℝ) (HBR : Matrix (Fin M) (Fin N) ℂ)
    (Psi_t : Matrix (Fin N) (Fin N) ℂ) (s_t : ℂ) (m : Fin M) (n : Fin N) :
    obsSlotBlock rho HBR Psi_t s_t m (Sum.inl n) =
      ↑(Real.sqrt rho) * s_t * (HBR * Psi_t) m n := by rfl

@[simp] theorem obsSlotBlock_apply_inr {M N : ℕ} (rho : ℝ) (HBR : Matrix (Fin M) (Fin N) ℂ)
    (Psi_t : Matrix (Fin N) (Fin N) ℂ) (s_t : ℂ) (m m' : Fin M) :
    obsSlotBlock rho HBR Psi_t s_t m (Sum.inr m') =
      ↑(Real.sqrt rho) * s_t * (1 : Matrix (Fin M) (Fin M) ℂ) m m' := by rfl

/-- Stacked $M\tau_1 \times (N + M)$ Stage 1 pilot observation matrix
$\mathbf{V} = \sqrt{\rho}\begin{bmatrix} \mathbf{H}^{\mathrm{BR}'}\boldsymbol{\Psi}_1 &
\mathbf{I}_M \\ \vdots & \vdots \\ \mathbf{H}^{\mathrm{BR}'}\boldsymbol{\Psi}_{\tau_1} &
\mathbf{I}_M \end{bmatrix}$ with unit pilot symbols $s_t = 1$. -/
noncomputable def obsMatrix {M N tau1 : ℕ} (rho : ℝ) (HBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ :=
  Matrix.of fun tm j ↦ obsSlotBlock rho HBR (trainingPhaseDiag Phi tm.1) 1 tm.2 j

@[simp] theorem obsMatrix_apply_inl {M N tau1 : ℕ} (rho : ℝ) (HBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (tm : Fin tau1 × Fin M) (n : Fin N) :
    obsMatrix rho HBR Phi tm (Sum.inl n) =
      ↑(Real.sqrt rho) * (HBR * trainingPhaseDiag Phi tm.1) tm.2 n := by
  simp [obsMatrix]

@[simp] theorem obsMatrix_apply_inr {M N tau1 : ℕ} (rho : ℝ) (HBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (tm : Fin tau1 × Fin M) (m' : Fin M) :
    obsMatrix rho HBR Phi tm (Sum.inr m') =
      ↑(Real.sqrt rho) * (1 : Matrix (Fin M) (Fin M) ℂ) tm.2 m' := by
  simp [obsMatrix]

/-- Known LoS observation matrix $\hat{\mathbf{V}}$ at the BS formed from the specular component
$\bar{\mathbf{H}}^{\mathrm{BR}'}$. -/
noncomputable def estObsMatrix {M N tau1 : ℕ} (rho : ℝ) (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ :=
  obsMatrix rho HbarBR Phi

/-- Unfolding identity for `estObsMatrix`. -/
theorem estObsMatrix_def {M N tau1 : ℕ} (rho : ℝ) (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    estObsMatrix rho HbarBR Phi = obsMatrix rho HbarBR Phi := by rfl

@[simp] theorem estObsMatrix_apply_inl {M N tau1 : ℕ} (rho : ℝ) (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (tm : Fin tau1 × Fin M) (n : Fin N) :
    estObsMatrix rho HbarBR Phi tm (Sum.inl n) =
      ↑(Real.sqrt rho) * (HbarBR * trainingPhaseDiag Phi tm.1) tm.2 n := by
  simp [estObsMatrix]

@[simp] theorem estObsMatrix_apply_inr {M N tau1 : ℕ} (rho : ℝ) (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (tm : Fin tau1 × Fin M) (m' : Fin M) :
    estObsMatrix rho HbarBR Phi tm (Sum.inr m') =
      ↑(Real.sqrt rho) * (1 : Matrix (Fin M) (Fin M) ℂ) tm.2 m' := by
  simp [estObsMatrix]

/-- Unknown scattered observation perturbation matrix
$\tilde{\mathbf{V}} = \mathbf{V} - \hat{\mathbf{V}}$ formed from the scattered RIS-BS component
$\tilde{\mathbf{H}}^{\mathrm{BR}'}$ in the RIS block and zero in the direct BS identity block. -/
noncomputable def errObsMatrix {M N tau1 : ℕ} (rho : ℝ) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ :=
  Matrix.of fun tm j ↦
    Sum.elim
      (fun n ↦ ↑(Real.sqrt rho) * (HtildeBR * trainingPhaseDiag Phi tm.1) tm.2 n)
      (fun _m' ↦ 0) j

@[simp] theorem errObsMatrix_apply_inl {M N tau1 : ℕ} (rho : ℝ)
    (HtildeBR : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (tm : Fin tau1 × Fin M) (n : Fin N) :
    errObsMatrix rho HtildeBR Phi tm (Sum.inl n) =
      ↑(Real.sqrt rho) * (HtildeBR * trainingPhaseDiag Phi tm.1) tm.2 n := by rfl

@[simp] theorem errObsMatrix_apply_inr {M N tau1 : ℕ} (rho : ℝ)
    (HtildeBR : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (tm : Fin tau1 × Fin M) (m' : Fin M) :
    errObsMatrix rho HtildeBR Phi tm (Sum.inr m') = 0 := by rfl

/-- Additive decomposition $\mathbf{V} = \hat{\mathbf{V}} + \tilde{\mathbf{V}}$ of the Stage 1
observation matrix under $\mathbf{H}^{\mathrm{BR}} = \tilde{\mathbf{H}}^{\mathrm{BR}} +
\bar{\mathbf{H}}^{\mathrm{BR}}$. -/
theorem obsMatrix_eq_estObsMatrix_add_errObsMatrix {M N tau1 : ℕ} (rho : ℝ)
    (Htilde Hbar : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    obsMatrix rho (Htilde + Hbar) Phi =
      estObsMatrix rho Hbar Phi + errObsMatrix rho Htilde Phi := by
  ext tm j
  cases j with
  | inl n => simp [Matrix.add_mul]; ring
  | inr m' => simp

/-- Difference identity $\tilde{\mathbf{V}} = \mathbf{V} - \hat{\mathbf{V}}$. -/
theorem errObsMatrix_eq_obsMatrix_sub_estObsMatrix {M N tau1 : ℕ} (rho : ℝ)
    (Htilde Hbar : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    errObsMatrix rho Htilde Phi =
      obsMatrix rho (Htilde + Hbar) Phi - estObsMatrix rho Hbar Phi := by
  rw [obsMatrix_eq_estObsMatrix_add_errObsMatrix, add_sub_cancel_left]

/-- Stacked active channel vector $\begin{bmatrix} \mathbf{h}^{\mathrm{RU}'} \\
\mathbf{h}^{\mathrm{BU}} \end{bmatrix} \in \mathbb{C}^{N + M}$. -/
def stackedChannelVec {M N : ℕ} (hRU : Fin N → ℂ) (hBU : Fin M → ℂ) : Fin N ⊕ Fin M → ℂ :=
  Sum.elim hRU hBU

@[simp] theorem stackedChannelVec_inl {M N : ℕ} (hRU : Fin N → ℂ) (hBU : Fin M → ℂ) (n : Fin N) :
    stackedChannelVec hRU hBU (Sum.inl n) = hRU n := by rfl

@[simp] theorem stackedChannelVec_inr {M N : ℕ} (hRU : Fin N → ℂ) (hBU : Fin M → ℂ) (m : Fin M) :
    stackedChannelVec hRU hBU (Sum.inr m) = hBU m := by rfl

/-- Stacked $M\tau_1 \times 1$ received pilot signal $\mathbf{r} = \mathbf{V}\mathbf{h} +
\mathbf{n}$ at the BS during Stage 1. -/
def stage1ReceivedVec {M N tau1 : ℕ} (V : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ)
    (h : Fin N ⊕ Fin M → ℂ) (n : Fin tau1 × Fin M → ℂ) : Fin tau1 × Fin M → ℂ :=
  V.mulVec h + n

/-- Definitional unfolding of `stage1ReceivedVec`. -/
theorem stage1ReceivedVec_def {M N tau1 : ℕ}
    (V : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ) (h : Fin N ⊕ Fin M → ℂ)
    (n : Fin tau1 × Fin M → ℂ) :
    stage1ReceivedVec V h n = V.mulVec h + n := by rfl

/-- Stage 1 linear minimum mean-squared error (LMMSE) estimator matrix
$\mathbf{L} = (\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1} \hat{\mathbf{V}}^\dagger$
formed from the inverse Gram matrix $\mathbf{G}^{-1} = (\hat{\mathbf{V}}^\dagger
\hat{\mathbf{V}})^{-1}$. -/
def lmmseEstimatorMatrix {M N tau1 : ℕ}
    (Vhat : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ)
    (GInv : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ) :
    Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ :=
  GInv * Vhat.conjTranspose

/-- Definitional unfolding of `lmmseEstimatorMatrix`. -/
theorem lmmseEstimatorMatrix_def {M N tau1 : ℕ}
    (Vhat : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ)
    (GInv : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ) :
    lmmseEstimatorMatrix Vhat GInv = GInv * Vhat.conjTranspose := by rfl

/-- Whenever $\mathbf{G}^{-1} (\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}) = \mathbf{I}_{N+M}$, the
LMMSE estimator matrix $\mathbf{L} = \mathbf{G}^{-1} \hat{\mathbf{V}}^\dagger$ is a left inverse of
$\hat{\mathbf{V}}$. -/
theorem lmmseEstimatorMatrix_mul_self {M N tau1 : ℕ}
    (Vhat : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ)
    (GInv : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ)
    (hGInv : GInv * (Vhat.conjTranspose * Vhat) = 1) :
    lmmseEstimatorMatrix Vhat GInv * Vhat = 1 := by
  rw [lmmseEstimatorMatrix_def, Matrix.mul_assoc, hGInv]

/-- Stage 1 channel estimate $\hat{\mathbf{h}} = \mathbf{L}\mathbf{r} =
(\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1} \hat{\mathbf{V}}^\dagger \mathbf{r}$. -/
def stage1Estimate {M N tau1 : ℕ}
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ) (r : Fin tau1 × Fin M → ℂ) :
    Fin N ⊕ Fin M → ℂ :=
  L.mulVec r

/-- Definitional unfolding of `stage1Estimate`. -/
theorem stage1Estimate_def {M N tau1 : ℕ}
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ) (r : Fin tau1 × Fin M → ℂ) :
    stage1Estimate L r = L.mulVec r := by rfl

/-- Stage 1 channel estimation error $\boldsymbol{\epsilon}_1 =
(\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1} \hat{\mathbf{V}}^\dagger \tilde{\mathbf{V}}
\mathbf{h}$ arising from unknown scattering $\tilde{\mathbf{H}}^{\mathrm{BR}'}$ in the RIS-BS
channel. -/
def scatteringError {M N tau1 : ℕ}
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ)
    (Vtilde : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ)
    (h : Fin N ⊕ Fin M → ℂ) : Fin N ⊕ Fin M → ℂ :=
  (L * Vtilde).mulVec h

/-- Definitional unfolding of `scatteringError`. -/
theorem scatteringError_def {M N tau1 : ℕ}
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ)
    (Vtilde : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ)
    (h : Fin N ⊕ Fin M → ℂ) :
    scatteringError L Vtilde h = (L * Vtilde).mulVec h := by rfl

/-- Stage 1 channel estimation error $\boldsymbol{\epsilon}_2 =
(\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1} \hat{\mathbf{V}}^\dagger \mathbf{n}$ arising from
processed additive noise at the BS. -/
def noiseError {M N tau1 : ℕ}
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ)
    (n : Fin tau1 × Fin M → ℂ) : Fin N ⊕ Fin M → ℂ :=
  L.mulVec n

/-- Definitional unfolding of `noiseError`. -/
theorem noiseError_def {M N tau1 : ℕ}
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ)
    (n : Fin tau1 × Fin M → ℂ) :
    noiseError L n = L.mulVec n := by rfl

/-- Fundamental Stage 1 channel estimate decomposition:
$\hat{\mathbf{h}} = \mathbf{h} + \boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2$ whenever the
estimator matrix $\mathbf{L} = (\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1}
\hat{\mathbf{V}}^\dagger$ satisfies $\mathbf{L} \hat{\mathbf{V}} = \mathbf{I}_{N+M}$. -/
theorem stage1Estimate_eq_add_errors {M N tau1 : ℕ} (rho : ℝ)
    (Htilde Hbar : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ)
    (hL : L * estObsMatrix rho Hbar Phi = 1)
    (h : Fin N ⊕ Fin M → ℂ) (n : Fin tau1 × Fin M → ℂ) :
    stage1Estimate L (stage1ReceivedVec (obsMatrix rho (Htilde + Hbar) Phi) h n) =
      h + scatteringError L (errObsMatrix rho Htilde Phi) h + noiseError L n := by
  rw [stage1Estimate_def, stage1ReceivedVec_def,
    obsMatrix_eq_estObsMatrix_add_errObsMatrix, Matrix.mulVec_add, Matrix.add_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec,
    scatteringError_def, noiseError_def]

/-- Under pure LoS RIS-BS propagation ($\tilde{\mathbf{H}}^{\mathrm{BR}} = 0$), the unknown
scattering error $\boldsymbol{\epsilon}_1$ vanishes identically. -/
@[simp] theorem scatteringError_zero_scattered {M N tau1 : ℕ} (rho : ℝ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ)
    (h : Fin N ⊕ Fin M → ℂ) :
    scatteringError L (errObsMatrix rho (0 : Matrix (Fin M) (Fin N) ℂ) Phi) h = 0 := by
  have herr : errObsMatrix rho (0 : Matrix (Fin M) (Fin N) ℂ) Phi = 0 := by
    ext tm j; cases j <;> simp
  rw [herr, scatteringError_def, Matrix.mul_zero, Matrix.zero_mulVec]

/-! ### Complex Gaussian BS Noise and Exact Error Covariance Identities -/

/-- Standard circularly symmetric complex Gaussian BS pilot noise distribution
$\mathbf{n} \sim \mathcal{CN}(0, \mathbf{I}_{M\tau_1})$ on $\mathbb{C}^{M\tau_1}$. -/
noncomputable def bsNoiseMeasure (tau1 M : ℕ) : Measure (Fin tau1 × Fin M → ℂ) :=
  properComplexGaussianMeasure 0 (1 : Matrix (Fin tau1 × Fin M) (Fin tau1 × Fin M) ℂ)

instance instIsProbabilityMeasureBsNoise (tau1 M : ℕ) :
    IsProbabilityMeasure (bsNoiseMeasure tau1 M) := by
  unfold bsNoiseMeasure
  infer_instance

private theorem integrable_coord_bsNoise (tau1 M : ℕ) (p : Fin tau1 × Fin M) :
    Integrable (fun n : Fin tau1 × Fin M → ℂ ↦ n p) (bsNoiseMeasure tau1 M) :=
  (memLp_apply_properComplexGaussianMeasure 0 1 p 1 ENNReal.one_ne_top).integrable le_rfl

private theorem integral_coord_bsNoise_eq_zero (tau1 M : ℕ) (p : Fin tau1 × Fin M) :
    ∫ n : Fin tau1 × Fin M → ℂ, n p ∂bsNoiseMeasure tau1 M = 0 := by
  have hId := integral_id_properComplexGaussianMeasure (0 : Fin tau1 × Fin M → ℂ)
    (1 : Matrix (Fin tau1 × Fin M) (Fin tau1 × Fin M) ℂ)
  have heval : ContinuousLinearMap.proj (R := ℝ) p
      (∫ n, n ∂properComplexGaussianMeasure (0 : Fin tau1 × Fin M → ℂ) 1) =
      ∫ n, n p ∂properComplexGaussianMeasure (0 : Fin tau1 × Fin M → ℂ) 1 := by
    symm
    exact (ContinuousLinearMap.proj (R := ℝ) p).integral_comp_comm
      (integrable_pi_iff.mpr fun q ↦ integrable_coord_bsNoise tau1 M q)
  rw [bsNoiseMeasure, ← heval, hId]
  rfl

private theorem integrable_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) mu) :
    Integrable (fun w ↦ ∑ i ∈ s, f i w) mu := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun w ↦ ∑ i ∈ Finset.cons a s ha, f i w) =
        fun w ↦ f a w + ∑ i ∈ s, f i w := funext fun _ ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) mu) :
    (∫ w, (∑ i ∈ s, f i w) ∂mu) = ∑ i ∈ s, ∫ w, f i w ∂mu := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun w ↦ ∑ i ∈ s, f i w) mu :=
      integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun w ↦ ∑ i ∈ Finset.cons a s ha, f i w) =
        fun w ↦ f a w + ∑ i ∈ s, f i w := funext fun _ ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Each component of the processed noise error $\boldsymbol{\epsilon}_2(\mathbf{n}) =
\mathbf{L}\mathbf{n}$ is integrable under
$\mathbf{n} \sim \mathcal{CN}(0, \mathbf{I}_{M\tau_1})$. -/
theorem integrable_noiseError {M N tau1 : ℕ}
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ) (i : Fin N ⊕ Fin M) :
    Integrable (fun n ↦ noiseError L n i) (bsNoiseMeasure tau1 M) := by
  simp only [noiseError_def, Matrix.mulVec, dotProduct]
  exact integrable_sum_finset _ fun p _ ↦ (integrable_coord_bsNoise tau1 M p).const_mul (L i p)

/-- The processed noise error $\boldsymbol{\epsilon}_2(\mathbf{n}) = \mathbf{L}\mathbf{n}$ has zero
mean under $\mathbf{n} \sim \mathcal{CN}(0, \mathbf{I}_{M\tau_1})$. -/
theorem integral_noiseError_eq_zero {M N tau1 : ℕ}
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ) (i : Fin N ⊕ Fin M) :
    ∫ n, noiseError L n i ∂bsNoiseMeasure tau1 M = 0 := by
  simp only [noiseError_def, Matrix.mulVec, dotProduct]
  rw [integral_sum_finset _ fun p _ ↦ (integrable_coord_bsNoise tau1 M p).const_mul (L i p)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [integral_const_mul, integral_coord_bsNoise_eq_zero, mul_zero]

/-- Exact second-moment identity for the processed BS noise error: under
$\mathbf{n} \sim \mathcal{CN}(0, \mathbf{I}_{M\tau_1})$,
$\mathbb{E}[\boldsymbol{\epsilon}_2 \boldsymbol{\epsilon}_2^\dagger] =
\mathbf{L}\mathbf{L}^\dagger$. -/
theorem matrixExpect_noiseError_outer {M N tau1 : ℕ}
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ) :
    Matrix.matrixExpectation (bsNoiseMeasure tau1 M)
        (fun n ↦ Matrix.vecMulVec (noiseError L n) (star (noiseError L n))) =
      L * L.conjTranspose := by
  have h1PSD : (1 : Matrix (Fin tau1 × Fin M) (Fin tau1 × Fin M) ℂ).PosSemidef :=
    Matrix.PosSemidef.one
  ext i j
  rw [Matrix.matrixExpectation_apply]
  have hexpand :
      (fun n : Fin tau1 × Fin M → ℂ ↦
          Matrix.vecMulVec (noiseError L n) (star (noiseError L n)) i j) =
        fun n ↦ ∑ p : Fin tau1 × Fin M, ∑ q : Fin tau1 × Fin M,
          (L i p * star (L j q)) * (n p * star (n q)) := by
    ext n
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, noiseError_def, Matrix.mulVec, dotProduct]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [star_mul']
    ring
  have hint : ∀ p q : Fin tau1 × Fin M,
      Integrable (fun n : Fin tau1 × Fin M → ℂ ↦ n p * star (n q)) (bsNoiseMeasure tau1 M) := by
    intro p q
    simpa [bsNoiseMeasure] using
      integrable_mul_conj_sub_properComplexGaussianMeasure
        (0 : Fin tau1 × Fin M → ℂ) (1 : Matrix (Fin tau1 × Fin M) (Fin tau1 × Fin M) ℂ) p q
  have hcov : ∀ p q : Fin tau1 × Fin M,
      (∫ n, n p * star (n q) ∂bsNoiseMeasure tau1 M) =
        (1 : Matrix (Fin tau1 × Fin M) (Fin tau1 × Fin M) ℂ) p q := by
    intro p q
    simpa [bsNoiseMeasure] using
      integral_mul_conj_sub_properComplexGaussianMeasure
        (m := (0 : Fin tau1 × Fin M → ℂ)) h1PSD p q
  rw [hexpand,
    integral_sum_finset _ fun p _ ↦ integrable_sum_finset _ fun q _ ↦ (hint p q).const_mul _]
  calc
    (∑ p : Fin tau1 × Fin M,
        ∫ n, ∑ q : Fin tau1 × Fin M, (L i p * star (L j q)) * (n p * star (n q))
          ∂bsNoiseMeasure tau1 M) =
      ∑ p : Fin tau1 × Fin M, L i p * star (L j p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_sum_finset _ fun q _ ↦ (hint p q).const_mul _]
      simp_rw [integral_const_mul, hcov]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Matrix.one_apply_ne hqp.symm]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    _ = (L * L.conjTranspose) i j := by
      rw [Matrix.mul_apply]; rfl

/-- Stage 1 processed-noise covariance identity: when $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$
is invertible (`IsUnit`), the LMMSE estimator $\mathbf{L} =
(\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1} \hat{\mathbf{V}}^\dagger$ satisfies
$\mathbb{E}[\boldsymbol{\epsilon}_2 \boldsymbol{\epsilon}_2^\dagger] =
(\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1}$. -/
theorem matrixExpect_noiseError_lmmse_eq_inv {M N tau1 : ℕ}
    (Vhat : Matrix (Fin tau1 × Fin M) (Fin N ⊕ Fin M) ℂ)
    (hUnit : IsUnit (Vhat.conjTranspose * Vhat)) :
    Matrix.matrixExpectation (bsNoiseMeasure tau1 M)
        (fun n ↦ Matrix.vecMulVec
          (noiseError (lmmseEstimatorMatrix Vhat (Vhat.conjTranspose * Vhat)⁻¹) n)
          (star (noiseError (lmmseEstimatorMatrix Vhat (Vhat.conjTranspose * Vhat)⁻¹) n))) =
      (Vhat.conjTranspose * Vhat)⁻¹ := by
  rw [matrixExpect_noiseError_outer, lmmseEstimatorMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  set G := Vhat.conjTranspose * Vhat
  have hGHerm : G.conjTranspose = G := by
    simp [G, Matrix.conjTranspose_mul]
  have hGInvHerm : G⁻¹.conjTranspose = G⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hGHerm]
  calc
    G⁻¹ * Vhat.conjTranspose * (Vhat * G⁻¹.conjTranspose) =
        (G⁻¹ * G) * G⁻¹ := by
      rw [hGInvHerm]; simp only [G, Matrix.mul_assoc]
    _ = G⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUnit), Matrix.one_mul]

/-- Exact Stage 1 error covariance decomposition under independent channel randomness and BS noise
$\mathbf{n} \sim \mathcal{CN}(0, \mathbf{I}_{M\tau_1})$:
$\mathbb{E}[(\boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2)
(\boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2)^\dagger] =
\mathbb{E}[\boldsymbol{\epsilon}_1 \boldsymbol{\epsilon}_1^\dagger] +
\mathbb{E}[\boldsymbol{\epsilon}_2 \boldsymbol{\epsilon}_2^\dagger]$. -/
theorem matrixExpect_totalError_outer_eq_add {M N tau1 : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (muCh : Measure Ω) [IsProbabilityMeasure muCh]
    (e1 : Ω → Fin N ⊕ Fin M → ℂ)
    (he1_int : ∀ i, Integrable (fun w ↦ e1 w i) muCh)
    (he1_sq : ∀ i j, Integrable (fun w ↦ e1 w i * star (e1 w j)) muCh)
    (L : Matrix (Fin N ⊕ Fin M) (Fin tau1 × Fin M) ℂ) :
    Matrix.matrixExpectation (muCh.prod (bsNoiseMeasure tau1 M))
        (fun p ↦ Matrix.vecMulVec (e1 p.1 + noiseError L p.2)
          (star (e1 p.1 + noiseError L p.2))) =
      Matrix.matrixExpectation muCh (fun w ↦ Matrix.vecMulVec (e1 w) (star (e1 w))) +
        Matrix.matrixExpectation (bsNoiseMeasure tau1 M)
          (fun n ↦ Matrix.vecMulVec (noiseError L n) (star (noiseError L n))) := by
  have he2_sq : ∀ i j : Fin N ⊕ Fin M,
      Integrable (fun n ↦ noiseError L n i * star (noiseError L n j))
        (bsNoiseMeasure tau1 M) := by
    intro i j
    have hexpand :
        (fun n : Fin tau1 × Fin M → ℂ ↦ noiseError L n i * star (noiseError L n j)) =
          fun n ↦ ∑ p : Fin tau1 × Fin M, ∑ q : Fin tau1 × Fin M,
            (L i p * star (L j q)) * (n p * star (n q)) := by
      ext n
      simp only [noiseError_def, Matrix.mulVec, dotProduct]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [star_mul']
      ring
    rw [hexpand]
    refine integrable_sum_finset _ fun p _ ↦ integrable_sum_finset _ fun q _ ↦ ?_
    refine Integrable.const_mul ?_ _
    simpa [bsNoiseMeasure] using
      integrable_mul_conj_sub_properComplexGaussianMeasure
        (0 : Fin tau1 × Fin M → ℂ) (1 : Matrix (Fin tau1 × Fin M) (Fin tau1 × Fin M) ℂ) p q
  ext i j
  simp only [Matrix.matrixExpectation_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.star_apply, star_add]
  let f11 : Ω × (Fin tau1 × Fin M → ℂ) → ℂ := fun p ↦ e1 p.1 i * star (e1 p.1 j) * (1 : ℂ)
  let f22 : Ω × (Fin tau1 × Fin M → ℂ) → ℂ :=
    fun p ↦ (1 : ℂ) * (noiseError L p.2 i * star (noiseError L p.2 j))
  let f12 : Ω × (Fin tau1 × Fin M → ℂ) → ℂ := fun p ↦ e1 p.1 i * star (noiseError L p.2 j)
  let f21 : Ω × (Fin tau1 × Fin M → ℂ) → ℂ := fun p ↦ star (e1 p.1 j) * noiseError L p.2 i
  have hsplit :
      (fun p : Ω × (Fin tau1 × Fin M → ℂ) ↦
          (e1 p.1 i + noiseError L p.2 i) * (star (e1 p.1 j) + star (noiseError L p.2 j))) =
        fun p ↦ ((f11 p + f22 p) + f12 p) + f21 p := by
    ext p; dsimp [f11, f22, f12, f21]; ring
  have hint11 : Integrable f11 (muCh.prod (bsNoiseMeasure tau1 M)) :=
    (he1_sq i j).mul_prod (integrable_const (1 : ℂ))
  have hint22 : Integrable f22 (muCh.prod (bsNoiseMeasure tau1 M)) :=
    (integrable_const (1 : ℂ)).mul_prod (he2_sq i j)
  have hint12 : Integrable f12 (muCh.prod (bsNoiseMeasure tau1 M)) :=
    (he1_int i).mul_prod (Complex.conjCLE.integrable_comp_iff.mpr (integrable_noiseError L j))
  have hint21 : Integrable f21 (muCh.prod (bsNoiseMeasure tau1 M)) :=
    (Complex.conjCLE.integrable_comp_iff.mpr (he1_int j)).mul_prod (integrable_noiseError L i)
  have hint1122 : Integrable (fun p ↦ f11 p + f22 p) (muCh.prod (bsNoiseMeasure tau1 M)) :=
    hint11.add hint22
  have hint112212 :
      Integrable (fun p ↦ (f11 p + f22 p) + f12 p) (muCh.prod (bsNoiseMeasure tau1 M)) :=
    hint1122.add hint12
  rw [hsplit, integral_add hint112212 hint21, integral_add hint1122 hint12,
    integral_add hint11 hint22]
  dsimp only [f11, f22, f12, f21]
  rw [integral_prod_mul (fun w ↦ e1 w i * star (e1 w j)) (fun _ ↦ (1 : ℂ)),
    integral_prod_mul (fun _ ↦ (1 : ℂ)) (fun n ↦ noiseError L n i * star (noiseError L n j)),
    integral_prod_mul (fun w ↦ e1 w i) (fun n ↦ star (noiseError L n j)),
    integral_prod_mul (fun w ↦ star (e1 w j)) (fun n ↦ noiseError L n i)]
  have hstar0 : ∫ n, star (noiseError L n j) ∂bsNoiseMeasure tau1 M = 0 := by
    have hc : ∫ n, star (noiseError L n j) ∂bsNoiseMeasure tau1 M =
        star (∫ n, noiseError L n j ∂bsNoiseMeasure tau1 M) :=
      Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_noiseError L j)
    rw [hc, integral_noiseError_eq_zero, star_zero]
  rw [integral_noiseError_eq_zero, hstar0]
  simp

/-! ### Section III-A: Stage 1 Total Channel Estimate -/

/-- Stage 1 total channel estimate $\hat{\mathbf{h}}^{\mathrm{TOT}}_{\tau_1} =
\bar{\mathbf{H}}^{\mathrm{BR}} \bar{\boldsymbol{\Phi}} \hat{\mathbf{h}}^{\mathrm{RU}} +
\hat{\mathbf{h}}^{\mathrm{BU}} \in \mathbb{C}^M$ formed from the known specular RIS-BS channel,
configured RIS transmission phases $\bar{\boldsymbol{\Phi}}$, and Stage 1 channel estimates. -/
def stage1TotalChannelEst {M N : ℕ} (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (PhiBar : Matrix (Fin N) (Fin N) ℂ) (hRUHat : Fin N → ℂ) (hBUHat : Fin M → ℂ) :
    Fin M → ℂ :=
  (HbarBR * PhiBar).mulVec hRUHat + hBUHat

/-- Definitional unfolding of `stage1TotalChannelEst`. -/
theorem stage1TotalChannelEst_def {M N : ℕ} (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (PhiBar : Matrix (Fin N) (Fin N) ℂ) (hRUHat : Fin N → ℂ) (hBUHat : Fin M → ℂ) :
    stage1TotalChannelEst HbarBR PhiBar hRUHat hBUHat =
      (HbarBR * PhiBar).mulVec hRUHat + hBUHat := by rfl

/-- Stage 1 total channel estimate instantiated with an interpolated VURA estimate (`interp1Pt`,
`interp2Pt`, `interp3Pt`, or `interpNzPt`) flattened via `flattenVuraEst`. -/
theorem stage1TotalChannelEst_vura {M Ny Nz : ℕ}
    (HbarBR : Matrix (Fin M) (Fin (Ny * Nz)) ℂ)
    (PhiBar : Matrix (Fin (Ny * Nz)) (Fin (Ny * Nz)) ℂ)
    (hVura : Fin Ny × Fin Nz → ℂ) (hBUHat : Fin M → ℂ) (m : Fin M) :
    stage1TotalChannelEst HbarBR PhiBar (flattenVuraEst hVura) hBUHat m =
      (∑ k : Fin Ny, ∑ l : Fin Nz,
        (HbarBR * PhiBar) m (finProdFinEquiv (k, l)) * hVura (k, l)) + hBUHat m := by
  rw [stage1TotalChannelEst_def, Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  have heq : (∑ i : Fin (Ny * Nz), (HbarBR * PhiBar) m i * flattenVuraEst hVura i) =
      ∑ p : Fin Ny × Fin Nz, (HbarBR * PhiBar) m (finProdFinEquiv p) * hVura p :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i ↦ by
      rw [flattenVuraEst_apply, finProdFinEquiv.apply_symm_apply]
  rw [heq, Fintype.sum_prod_type]

/-- Decomposition of the Stage 1 total channel estimation error
$\mathbf{h}^{\mathrm{TOT}} - \hat{\mathbf{h}}^{\mathrm{TOT}}_{\tau_1}$ into the scattered RIS-BS
contribution, the RIS-UE estimation error contribution, and the BS-UE estimation error
contribution. -/
theorem totalChannel_sub_stage1TotalChannelEst {M N : ℕ}
    (Htilde Hbar : Matrix (Fin M) (Fin N) ℂ) (PhiBar : Matrix (Fin N) (Fin N) ℂ)
    (hRU hRUHat : Fin N → ℂ) (hBU hBUHat : Fin M → ℂ) :
    totalChannel (channelBR Htilde Hbar) PhiBar hRU hBU -
        stage1TotalChannelEst Hbar PhiBar hRUHat hBUHat =
      (Htilde * PhiBar).mulVec hRU +
        (Hbar * PhiBar).mulVec (hRU - hRUHat) +
        (hBU - hBUHat) := by
  rw [totalChannel_channelBR, stage1TotalChannelEst_def, Matrix.mulVec_sub]
  ext m; simp; ring

/-! ### Section III-B: Stage 2 Total Channel Refinement and Re-Estimation -/

/-- Stage 2 received pilot vector $\mathbf{y}_t = \sqrt{\rho}\,\mathbf{h}^{\mathrm{TOT}} +
\mathbf{n}_t \in \mathbb{C}^M$ at pilot slot $t \in \{\tau_1 + 1, \dots, \tau_1 + \tau_2\}$ with
unit pilot symbol $s_t = 1$. -/
noncomputable def stage2ReceivedSlot {M : ℕ} (rho : ℝ) (hTOT : Fin M → ℂ) (n_t : Fin M → ℂ) :
    Fin M → ℂ :=
  (↑(Real.sqrt rho) : ℂ) • hTOT + n_t

/-- Definitional unfolding of `stage2ReceivedSlot`. -/
theorem stage2ReceivedSlot_def {M : ℕ} (rho : ℝ) (hTOT : Fin M → ℂ) (n_t : Fin M → ℂ) :
    stage2ReceivedSlot rho hTOT n_t = (↑(Real.sqrt rho) : ℂ) • hTOT + n_t := by rfl

/-- Stage 2 total channel estimate
$\hat{\mathbf{h}}^{\mathrm{TOT}}_\tau = \omega_1 \hat{\mathbf{h}}^{\mathrm{TOT}}_{\tau_1} +
\frac{\omega_2}{\tau_2 \sqrt{\rho}} \sum_{t=\tau_1+1}^\tau \mathbf{y}_t$ combining the Stage 1
estimate with $\tau_2$ additional total-channel pilot measurements. -/
noncomputable def stage2TotalChannelEst {M tau2 : ℕ} (w1 w2 : ℂ) (rho : ℝ)
    (hTOTTau1 : Fin M → ℂ) (y : Fin tau2 → Fin M → ℂ) : Fin M → ℂ :=
  w1 • hTOTTau1 + (w2 / ((tau2 : ℂ) * ↑(Real.sqrt rho))) • (∑ t : Fin tau2, y t)

/-- Definitional unfolding of `stage2TotalChannelEst`. -/
theorem stage2TotalChannelEst_def {M tau2 : ℕ} (w1 w2 : ℂ) (rho : ℝ)
    (hTOTTau1 : Fin M → ℂ) (y : Fin tau2 → Fin M → ℂ) :
    stage2TotalChannelEst w1 w2 rho hTOTTau1 y =
      w1 • hTOTTau1 + (w2 / ((tau2 : ℂ) * ↑(Real.sqrt rho))) • (∑ t : Fin tau2, y t) := by rfl

/-- Stage 2 refinement weight $\omega_1 = 1 / (\tau_2 + 1)$ placed on the initial Stage 1 total
channel estimate. -/
noncomputable def refineWeight1 (tau2 : ℕ) : ℂ :=
  1 / ((tau2 : ℂ) + 1)

/-- Stage 2 refinement weight $\omega_2 = \tau_2 / (\tau_2 + 1)$ placed on the Stage 2 pilot
average. -/
noncomputable def refineWeight2 (tau2 : ℕ) : ℂ :=
  (tau2 : ℂ) / ((tau2 : ℂ) + 1)

/-- The Stage 2 refinement weights $\omega_1 = 1 / (\tau_2 + 1)$ and
$\omega_2 = \tau_2 / (\tau_2 + 1)$ form a convex combination summing to $1$. -/
theorem refineWeight1_add_refineWeight2 (tau2 : ℕ) :
    refineWeight1 tau2 + refineWeight2 tau2 = 1 := by
  rw [refineWeight1, refineWeight2, ← add_div, add_comm]
  have hne : (tau2 : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero tau2
  exact div_self hne

/-- Stage 2 re-estimation weight $\omega_1 = 0$ discarding the Stage 1 estimate after RIS phase
configuration. -/
def reestimateWeight1 : ℂ := 0

/-- Stage 2 re-estimation weight $\omega_2 = 1$ using the Stage 2 pilot average exclusively. -/
def reestimateWeight2 : ℂ := 1

@[simp] theorem reestimateWeight1_add_reestimateWeight2 :
    reestimateWeight1 + reestimateWeight2 = 1 := by
  exact zero_add 1

/-- Under the re-estimation weights $(\omega_1, \omega_2) = (0, 1)$ with $\tau_2 > 0$ and training
SNR $\rho > 0$, the Stage 2 total channel estimate equals the true total channel
$\mathbf{h}^{\mathrm{TOT}}$ plus the sample-averaged noise
$(\tau_2 \sqrt{\rho})^{-1} \sum_{t=1}^{\tau_2} \mathbf{n}_t$. -/
theorem stage2TotalChannelEst_reestimate_with_noise {M tau2 : ℕ} (htau2 : tau2 ≠ 0)
    {rho : ℝ} (hrho : 0 < rho) (hTOTTau1 hTOT : Fin M → ℂ) (n : Fin tau2 → Fin M → ℂ) :
    stage2TotalChannelEst 0 1 rho hTOTTau1 (fun t ↦ stage2ReceivedSlot rho hTOT (n t)) =
      hTOT + ((tau2 : ℂ) * ↑(Real.sqrt rho))⁻¹ • (∑ t : Fin tau2, n t) := by
  have htau2C : (tau2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau2
  have hsqrtC : (↑(Real.sqrt rho) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hrho)
  have hprod : (tau2 : ℂ) * ↑(Real.sqrt rho) ≠ 0 := mul_ne_zero htau2C hsqrtC
  rw [stage2TotalChannelEst_def, zero_smul, zero_add, one_div]
  have hsum :
      (∑ t : Fin tau2, stage2ReceivedSlot rho hTOT (n t)) =
        ((tau2 : ℂ) * ↑(Real.sqrt rho)) • hTOT + ∑ t : Fin tau2, n t := by
    ext m; simp [stage2ReceivedSlot_def, Finset.sum_add_distrib]; ring
  rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hprod, one_smul]

/-- Under the re-estimation weights $(\omega_1, \omega_2) = (0, 1)$ with $\tau_2 > 0$, $\rho > 0$,
and noiseless Stage 2 pilots ($\mathbf{n}_t = \mathbf{0}$), the Stage 2 estimate exactly recovers
the true end-to-end channel $\mathbf{h}^{\mathrm{TOT}}$. -/
theorem stage2TotalChannelEst_reestimate_noiseless {M tau2 : ℕ} (htau2 : tau2 ≠ 0)
    {rho : ℝ} (hrho : 0 < rho) (hTOTTau1 hTOT : Fin M → ℂ) :
    stage2TotalChannelEst 0 1 rho hTOTTau1
        (fun _ : Fin tau2 ↦ stage2ReceivedSlot rho hTOT 0) = hTOT := by
  rw [stage2TotalChannelEst_reestimate_with_noise htau2 hrho hTOTTau1 hTOT (fun _ ↦ 0)]
  simp

/-- Under the refinement weights $(\omega_1, \omega_2) = (1/(\tau_2+1), \tau_2/(\tau_2+1))$ with
$\tau_2 > 0$, $\rho > 0$, and noiseless Stage 2 pilots, the Stage 2 estimate is the weighted
average $\omega_1 \hat{\mathbf{h}}^{\mathrm{TOT}}_{\tau_1} + \omega_2 \mathbf{h}^{\mathrm{TOT}}$. -/
theorem stage2TotalChannelEst_refine_noiseless {M tau2 : ℕ} (htau2 : tau2 ≠ 0)
    {rho : ℝ} (hrho : 0 < rho) (hTOTTau1 hTOT : Fin M → ℂ) :
    stage2TotalChannelEst (refineWeight1 tau2) (refineWeight2 tau2) rho hTOTTau1
        (fun _ : Fin tau2 ↦ stage2ReceivedSlot rho hTOT 0) =
      refineWeight1 tau2 • hTOTTau1 + refineWeight2 tau2 • hTOT := by
  have htau2C : (tau2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau2
  have hsqrtC : (↑(Real.sqrt rho) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hrho)
  have hprod : (tau2 : ℂ) * ↑(Real.sqrt rho) ≠ 0 := mul_ne_zero htau2C hsqrtC
  rw [stage2TotalChannelEst_def]
  have hsum :
      (∑ _t : Fin tau2, stage2ReceivedSlot rho hTOT 0) =
        ((tau2 : ℂ) * ↑(Real.sqrt rho)) • hTOT := by
    ext m; simp [stage2ReceivedSlot_def]; ring
  rw [hsum, smul_smul, div_mul_cancel₀ _ hprod]

end Papers.arxiv_2210_09605
