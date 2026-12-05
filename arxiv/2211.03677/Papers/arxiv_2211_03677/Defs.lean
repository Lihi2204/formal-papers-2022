module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Wu, "Impedance Variation Detection
   at MISO Receivers", arXiv:2211.03677 (v1), https://arxiv.org/abs/2211.03677v1, DOI:
   https://doi.org/10.1109/LCOMM.2022.3208875. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselCorrelationKernel
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# MISO Impedance Variation Detection: Core Definitions and Canonical Carriers

This module collects the shared definitions, carrier structures, probability density expressions,
log-likelihood objectives, and statistical functionals for Shaohan Wu, *"Impedance Variation
Detection at MISO Receivers"* (`arXiv:2211.03677v1`).

## Main declarations

- Training signal model and matched-filter sufficient statistic: `receivedTrainingSignal`,
  `IsOrthogonalEqualEnergy`, `dftTrainingMatrix`, `matchedFilterStatistic`,
  `matchedFilterNoise`, `effectiveNoiseVar`.
- Multi-packet observations, impedance voltage divider, and hypothesis test:
  `packetObsMatrix`, `voltageDividerFactor`, `channelFromPathGain`, `channelVarFromImpedance`,
  `packetObsCovMatrix`, `TwoGroupVarianceParam`, `NullHypothesis`, `AlternativeHypothesis`.
- Vectorized covariance, eigendecomposition, and sufficient statistics:
  `vecObsCovMatrix`, `IsUnitaryEigenDecomp`, `eigenCovScale`, `decorrelatedSampleCovComplex`,
  `decorrelatedSampleCov`, `TwoGroupSufficientStat`, `TwoGroupSufficientStat.ofObs`.
- Appendix probability density representations:
  `obsPdfVec`, `obsPdfTrace`, `obsPdfEigenTrace`, `obsPdfSufficientStat`.
- Single-group and two-group likelihoods, detectors, and channel correlation:
  `singleGroupLLF`, `singleGroupLLFConst`, `IsSingleGroupMLE`, `llfGrad`, `sampleMean`, `mleIid`,
  `twoGroupJointPdf`, `twoGroupLLF`, `avgSufficientStat`, `glrtStatistic`, `bartlettStatistic`,
  `bartlettStatisticFromStat`, `postDetectionSymbolSNR`, `maxDopplerFreq`,
  `clarkeCorrelationMatrix`.

## Source correspondence

Definitions track Equations (1)–(28) and Appendix Equations (29)–(30) of
`MISOdet_v10_11_7_2022.tex`.

## Formalization Notes

None in the shared definitions; see `README.md#formalization-notes` for discrepancies in
Section III-A.2 and Corollary 1.
-/

public section

namespace Papers.arxiv_2211_03677

open Matrix Complex
open scoped Kronecker Matrix ComplexConjugate

/-! ### Section II: Training Model, Matched Filter, and Voltage Divider -/

section TrainingAndChannelDefs

variable {N T L : ℕ}

/-- Received training signal vector $\mathbf{u} = \mathbf{h}^T \mathbf{X} + \mathbf{n}_L$ at a
single-antenna MISO receiver across $T$ training symbols with $N$ transmit antennas. -/
def receivedTrainingSignal (h : Fin N → ℂ) (X : Matrix (Fin N) (Fin T) ℂ)
    (n_L : Fin T → ℂ) : Fin T → ℂ :=
  h ᵥ* X + n_L

theorem receivedTrainingSignal_def (h : Fin N → ℂ) (X : Matrix (Fin N) (Fin T) ℂ)
    (n_L : Fin T → ℂ) :
    receivedTrainingSignal h X n_L = h ᵥ* X + n_L := by rfl

@[simp]
theorem receivedTrainingSignal_apply (h : Fin N → ℂ) (X : Matrix (Fin N) (Fin T) ℂ)
    (n_L : Fin T → ℂ) (t : Fin T) :
    receivedTrainingSignal h X n_L t = (h ᵥ* X) t + n_L t := by rfl

/-- Orthogonal equal-energy training sequence predicate
$\mathbf{X} \mathbf{X}^H = \frac{P T}{N} \mathbf{I}_N$ with total transmit power $P$. -/
def IsOrthogonalEqualEnergy (X : Matrix (Fin N) (Fin T) ℂ) (P : ℝ) : Prop :=
  X * Xᴴ = (((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

@[simp]
theorem isOrthogonalEqualEnergy_iff (X : Matrix (Fin N) (Fin T) ℂ) (P : ℝ) :
    IsOrthogonalEqualEnergy X P ↔
      X * Xᴴ = (((P * (T : ℝ) / (N : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) :=
  Iff.rfl

/-- Normalized DFT training matrix formed by taking the first $N$ rows of the canonical unitary
$T \times T$ DFT matrix `Matrix.dftMatrix T` scaled by $\sqrt{P T / N}$. -/
noncomputable def dftTrainingMatrix (N T : ℕ) (P : ℝ) : Matrix (Fin N) (Fin T) ℂ :=
  (((Real.sqrt (P * (T : ℝ) / (N : ℝ)) : ℝ) : ℂ)) •
    Matrix.of fun (m : Fin N) (t : Fin T) ↦
      if h : m.val < T then Matrix.dftMatrix T ⟨m.val, h⟩ t else 0

theorem dftTrainingMatrix_def (N T : ℕ) (P : ℝ) :
    dftTrainingMatrix N T P =
      (((Real.sqrt (P * (T : ℝ) / (N : ℝ)) : ℝ) : ℂ)) •
        Matrix.of fun (m : Fin N) (t : Fin T) ↦
          if h : m.val < T then Matrix.dftMatrix T ⟨m.val, h⟩ t else 0 := by rfl

@[simp]
theorem dftTrainingMatrix_apply {N T : ℕ} (P : ℝ) (m : Fin N) (t : Fin T) (h : m.val < T) :
    dftTrainingMatrix N T P m t =
      ((Real.sqrt (P * (T : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Matrix.dftMatrix T ⟨m.val, h⟩ t := by
  simp [dftTrainingMatrix, h]

/-- Matched-filter sufficient statistic
$\mathbf{y} \triangleq \frac{N}{P T} (\mathbf{u} \mathbf{X}^H)^T$. -/
noncomputable def matchedFilterStatistic (P : ℝ) (u : Fin T → ℂ)
    (X : Matrix (Fin N) (Fin T) ℂ) : Fin N → ℂ :=
  (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) • (u ᵥ* Xᴴ)

theorem matchedFilterStatistic_def (P : ℝ) (u : Fin T → ℂ)
    (X : Matrix (Fin N) (Fin T) ℂ) :
    matchedFilterStatistic P u X =
      (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) • (u ᵥ* Xᴴ) := by rfl

@[simp]
theorem matchedFilterStatistic_apply (P : ℝ) (u : Fin T → ℂ)
    (X : Matrix (Fin N) (Fin T) ℂ) (m : Fin N) :
    matchedFilterStatistic P u X m =
      (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) * (u ᵥ* Xᴴ) m := by rfl

/-- Matched-filter projected noise vector
$\mathbf{n} \triangleq \frac{N}{P T} (\mathbf{n}_L \mathbf{X}^H)^T$. -/
noncomputable def matchedFilterNoise (P : ℝ) (n_L : Fin T → ℂ)
    (X : Matrix (Fin N) (Fin T) ℂ) : Fin N → ℂ :=
  matchedFilterStatistic P n_L X

theorem matchedFilterNoise_def (P : ℝ) (n_L : Fin T → ℂ)
    (X : Matrix (Fin N) (Fin T) ℂ) :
    matchedFilterNoise P n_L X =
      (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) • (n_L ᵥ* Xᴴ) := by rfl

@[simp]
theorem matchedFilterNoise_apply (P : ℝ) (n_L : Fin T → ℂ)
    (X : Matrix (Fin N) (Fin T) ℂ) (m : Fin N) :
    matchedFilterNoise P n_L X m =
      (((N : ℝ) / (P * (T : ℝ)) : ℝ) : ℂ) * (n_L ᵥ* Xᴴ) m := by rfl

/-- Effective post-matched-filter noise variance $\sigma_n^2 = \frac{N \sigma_L^2}{T P}$. -/
noncomputable def effectiveNoiseVar (N T : ℕ) (P σ_L_sq : ℝ) : ℝ :=
  (N : ℝ) * σ_L_sq / ((T : ℝ) * P)

theorem effectiveNoiseVar_def (N T : ℕ) (P σ_L_sq : ℝ) :
    effectiveNoiseVar N T P σ_L_sq = (N : ℝ) * σ_L_sq / ((T : ℝ) * P) := by rfl

/-- Multi-packet observation matrix
$\mathbf{Y}_i = [\mathbf{y}_{i,1} \ \cdots \ \mathbf{y}_{i,L}]$ formed from channel and noise
vectors $\mathbf{h}_{i,k}$ and $\mathbf{n}_{i,k}$. -/
def packetObsMatrix (h n : Fin L → Fin N → ℂ) : Matrix (Fin N) (Fin L) ℂ :=
  Matrix.of fun (m : Fin N) (k : Fin L) ↦ h k m + n k m

theorem packetObsMatrix_def (h n : Fin L → Fin N → ℂ) :
    packetObsMatrix h n = Matrix.of fun (m : Fin N) (k : Fin L) ↦ h k m + n k m := by rfl

@[simp]
theorem packetObsMatrix_apply (h n : Fin L → Fin N → ℂ) (m : Fin N) (k : Fin L) :
    packetObsMatrix h n m k = h k m + n k m := by rfl

/-- Complex voltage-divider transfer factor $\frac{Z_L}{Z_A + Z_L}$ for antenna impedance $Z_A$
and load impedance $Z_L$. -/
noncomputable def voltageDividerFactor (Z_A Z_L : ℂ) : ℂ :=
  Z_L / (Z_A + Z_L)

theorem voltageDividerFactor_def (Z_A Z_L : ℂ) :
    voltageDividerFactor Z_A Z_L = Z_L / (Z_A + Z_L) := by rfl

/-- Effective channel vector $\mathbf{h}_{i,k} = \frac{Z_L}{Z_{A,i} + Z_L} \mathbf{g}_{i,k}$ from
physical propagation path gains $\mathbf{g}_{i,k}$. -/
noncomputable def channelFromPathGain (Z_A Z_L : ℂ) (g : Fin N → ℂ) : Fin N → ℂ :=
  voltageDividerFactor Z_A Z_L • g

theorem channelFromPathGain_def (Z_A Z_L : ℂ) (g : Fin N → ℂ) :
    channelFromPathGain Z_A Z_L g = (Z_L / (Z_A + Z_L)) • g := by rfl

@[simp]
theorem channelFromPathGain_apply (Z_A Z_L : ℂ) (g : Fin N → ℂ) (m : Fin N) :
    channelFromPathGain Z_A Z_L g m = (Z_L / (Z_A + Z_L)) * g m := by rfl

/-- Effective channel variance $\sigma_{h,i}^2 = \left|\frac{Z_L}{Z_{A,i} + Z_L}\right|^2
\sigma_{g,i}^2$. -/
noncomputable def channelVarFromImpedance (Z_A Z_L : ℂ) (σ_g_sq : ℝ) : ℝ :=
  ‖voltageDividerFactor Z_A Z_L‖ ^ 2 * σ_g_sq

theorem channelVarFromImpedance_def (Z_A Z_L : ℂ) (σ_g_sq : ℝ) :
    channelVarFromImpedance Z_A Z_L σ_g_sq = ‖Z_L / (Z_A + Z_L)‖ ^ 2 * σ_g_sq := by rfl

/-- Per-packet observation covariance matrix $(\sigma_{h,i}^2 + \sigma_n^2) \mathbf{I}_N$. -/
def packetObsCovMatrix (N : ℕ) (σ_h_sq σ_n_sq : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (((σ_h_sq + σ_n_sq : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

theorem packetObsCovMatrix_def (N : ℕ) (σ_h_sq σ_n_sq : ℝ) :
    packetObsCovMatrix N σ_h_sq σ_n_sq =
      (((σ_h_sq + σ_n_sq : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl

@[simp]
theorem packetObsCovMatrix_apply (N : ℕ) (σ_h_sq σ_n_sq : ℝ) (i j : Fin N) :
    packetObsCovMatrix N σ_h_sq σ_n_sq i j =
      if i = j then ((σ_h_sq + σ_n_sq : ℝ) : ℂ) else 0 := by
  simp [packetObsCovMatrix, Matrix.one_apply]

/-- Two-group channel variance parameter vector
$\boldsymbol{\theta} = [\theta_1, \theta_2]^T = [\sigma_{h,1}^2, \sigma_{h,2}^2]^T$. -/
@[ext]
structure TwoGroupVarianceParam where
  /-- Channel variance $\theta_1 = \sigma_{h,1}^2$ in packet group $1$. -/
  θ₁ : ℝ
  /-- Channel variance $\theta_2 = \sigma_{h,2}^2$ in packet group $2$. -/
  θ₂ : ℝ

/-- Null hypothesis $H_0 : \sigma_{h,1}^2 = \sigma_{h,2}^2$ (antenna impedance unchanged). -/
def NullHypothesis (θ : TwoGroupVarianceParam) : Prop :=
  θ.θ₁ = θ.θ₂

@[simp]
theorem nullHypothesis_iff (θ : TwoGroupVarianceParam) :
    NullHypothesis θ ↔ θ.θ₁ = θ.θ₂ := Iff.rfl

/-- Alternative hypothesis $H_1 : \sigma_{h,1}^2 \neq \sigma_{h,2}^2$ (antenna impedance changed).
-/
def AlternativeHypothesis (θ : TwoGroupVarianceParam) : Prop :=
  θ.θ₁ ≠ θ.θ₂

@[simp]
theorem alternativeHypothesis_iff (θ : TwoGroupVarianceParam) :
    AlternativeHypothesis θ ↔ θ.θ₁ ≠ θ.θ₂ := Iff.rfl

theorem not_nullHypothesis_iff (θ : TwoGroupVarianceParam) :
    ¬NullHypothesis θ ↔ AlternativeHypothesis θ := Iff.rfl

end TrainingAndChannelDefs

/-! ### Section III & Appendix: Covariance, Sufficient Statistics, and PDFs -/

section VectorizedAndPdfDefs

variable {N L : ℕ}

/-- Vectorized observation covariance matrix
$\mathbf{\Sigma}_{\mathbf{y}} = \sigma_h^2 (\mathbf{C} \otimes \mathbf{I}_N) +
\sigma_n^2 \mathbf{I}_{NL}$. -/
def vecObsCovMatrix (N : ℕ) (σ_h_sq σ_n_sq : ℝ)
    (C : Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ :=
  ((σ_h_sq : ℂ)) • (C ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) +
    ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ)

theorem vecObsCovMatrix_def (N : ℕ) (σ_h_sq σ_n_sq : ℝ)
    (C : Matrix (Fin L) (Fin L) ℂ) :
    vecObsCovMatrix N σ_h_sq σ_n_sq C =
      ((σ_h_sq : ℂ)) • (C ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) +
        ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ) := by rfl

/-- Unitary eigendecomposition $\mathbf{C} = \mathbf{Q} \mathbf{\Lambda} \mathbf{Q}^H$ of a
temporal correlation matrix $\mathbf{C} \in \mathbb{C}^{L \times L}$ with unitary eigenvector
matrix $\mathbf{Q}$ and real eigenvalues $\lambda_1, \dots, \lambda_L$. -/
structure IsUnitaryEigenDecomp (C Q : Matrix (Fin L) (Fin L) ℂ) (lam : Fin L → ℝ) : Prop where
  /-- Matrix factorization
  $\mathbf{C} = \mathbf{Q} \mathrm{diag}(\lambda_1, \dots, \lambda_L) \mathbf{Q}^H$. -/
  eq_mul_diagonal : C = Q * diagonal (fun k ↦ (lam k : ℂ)) * Qᴴ
  /-- Left unitarity $\mathbf{Q}^H \mathbf{Q} = \mathbf{I}_L$. -/
  conjTranspose_mul_self : Qᴴ * Q = 1
  /-- Right unitarity $\mathbf{Q} \mathbf{Q}^H = \mathbf{I}_L$. -/
  mul_conjTranspose_self : Q * Qᴴ = 1

/-- Shifted eigenvalue $\beta_k = \lambda_k \sigma_h^2 + \sigma_n^2$. -/
def eigenCovScale (lam : Fin L → ℝ) (σ_h_sq σ_n_sq : ℝ) (k : Fin L) : ℝ :=
  lam k * σ_h_sq + σ_n_sq

@[simp]
theorem eigenCovScale_apply (lam : Fin L → ℝ) (σ_h_sq σ_n_sq : ℝ) (k : Fin L) :
    eigenCovScale lam σ_h_sq σ_n_sq k = lam k * σ_h_sq + σ_n_sq := by rfl

/-- Complex diagonal of the decorrelated sample covariance matrix
$\mathbf{s}_i = \mathrm{diag}\left(\frac{1}{N}
\mathbf{Q}^H \mathbf{Y}_i^T \mathbf{Y}_i^* \mathbf{Q}\right)$. -/
noncomputable def decorrelatedSampleCovComplex (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) : Fin L → ℂ :=
  Matrix.diag ((((1 / (N : ℝ) : ℝ) : ℂ)) • (Qᴴ * Yᵀ * Y.map star * Q))

theorem decorrelatedSampleCovComplex_def (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) :
    decorrelatedSampleCovComplex Q Y =
      Matrix.diag ((((1 / (N : ℝ) : ℝ) : ℂ)) • (Qᴴ * Yᵀ * Y.map star * Q)) := by rfl

/-- Real-valued decorrelated sample covariance sufficient statistic
$s_{i,k} = \frac{1}{N} (\mathbf{Q}^H \mathbf{Y}_i^T \mathbf{Y}_i^* \mathbf{Q})_{k,k}$. -/
noncomputable def decorrelatedSampleCov (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) (k : Fin L) : ℝ :=
  (decorrelatedSampleCovComplex Q Y k).re

theorem decorrelatedSampleCov_apply (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) (k : Fin L) :
    decorrelatedSampleCov Q Y k = (decorrelatedSampleCovComplex Q Y k).re := by rfl

/-- Two-group sufficient statistic $\mathbf{s} = [\mathbf{s}_1, \mathbf{s}_2]^T$ pairing the
decorrelated sample covariance vectors of packet groups $1$ and $2$. -/
@[ext]
structure TwoGroupSufficientStat (L : ℕ) where
  /-- Decorrelated sample covariance vector $\mathbf{s}_1 \in \mathbb{R}^L$ of group $1$. -/
  s₁ : Fin L → ℝ
  /-- Decorrelated sample covariance vector $\mathbf{s}_2 \in \mathbb{R}^L$ of group $2$. -/
  s₂ : Fin L → ℝ

/-- Constructor assembling `TwoGroupSufficientStat` from observation matrices
$\mathbf{Y}_1, \mathbf{Y}_2 \in \mathbb{C}^{N \times L}$ and unitary matrix $\mathbf{Q}$. -/
noncomputable def TwoGroupSufficientStat.ofObs (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y₁ Y₂ : Matrix (Fin N) (Fin L) ℂ) : TwoGroupSufficientStat L :=
  ⟨decorrelatedSampleCov Q Y₁, decorrelatedSampleCov Q Y₂⟩

@[simp]
theorem TwoGroupSufficientStat.ofObs_s₁ (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y₁ Y₂ : Matrix (Fin N) (Fin L) ℂ) :
    (TwoGroupSufficientStat.ofObs Q Y₁ Y₂).s₁ = decorrelatedSampleCov Q Y₁ := by rfl

@[simp]
theorem TwoGroupSufficientStat.ofObs_s₂ (Q : Matrix (Fin L) (Fin L) ℂ)
    (Y₁ Y₂ : Matrix (Fin N) (Fin L) ℂ) :
    (TwoGroupSufficientStat.ofObs Q Y₁ Y₂).s₂ = decorrelatedSampleCov Q Y₂ := by rfl

/-- Vectorized complex Gaussian probability density function
$p(\mathbf{y}) = \det(\pi \mathbf{\Sigma}_{\mathbf{y}})^{-1}
\exp\left(-\mathbf{y}^H \mathbf{\Sigma}_{\mathbf{y}}^{-1} \mathbf{y}\right)$. -/
noncomputable def obsPdfVec (Y : Matrix (Fin N) (Fin L) ℂ)
    (C : Matrix (Fin L) (Fin L) ℂ) (σ_h_sq σ_n_sq : ℝ) : ℝ :=
  (((Real.pi : ℂ) • vecObsCovMatrix N σ_h_sq σ_n_sq C).det.re)⁻¹ *
    Real.exp
      (-(star (vec Y) ⬝ᵥ (vecObsCovMatrix N σ_h_sq σ_n_sq C)⁻¹ *ᵥ vec Y).re)

theorem obsPdfVec_def (Y : Matrix (Fin N) (Fin L) ℂ)
    (C : Matrix (Fin L) (Fin L) ℂ) (σ_h_sq σ_n_sq : ℝ) :
    obsPdfVec Y C σ_h_sq σ_n_sq =
      (((Real.pi : ℂ) • vecObsCovMatrix N σ_h_sq σ_n_sq C).det.re)⁻¹ *
        Real.exp
          (-(star (vec Y) ⬝ᵥ (vecObsCovMatrix N σ_h_sq σ_n_sq C)⁻¹ *ᵥ vec Y).re) := by rfl

/-- Matrix-trace form of the complex Gaussian observation PDF:
$\pi^{-NL} \det(\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L)^{-N}
\exp\left(-\mathrm{Tr}\left[\mathbf{Y}^* (\sigma_h^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L)^{-1}
\mathbf{Y}^T\right]\right)$. -/
noncomputable def obsPdfTrace (Y : Matrix (Fin N) (Fin L) ℂ)
    (C : Matrix (Fin L) (Fin L) ℂ) (σ_h_sq σ_n_sq : ℝ) : ℝ :=
  Real.pi ^ (-((N * L : ℕ) : ℤ)) *
    (((((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ)).det.re) ^ N)⁻¹ *
    Real.exp
      (-(Y.map star *
          (((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ))⁻¹ *
          Yᵀ).trace.re)

theorem obsPdfTrace_def (Y : Matrix (Fin N) (Fin L) ℂ)
    (C : Matrix (Fin L) (Fin L) ℂ) (σ_h_sq σ_n_sq : ℝ) :
    obsPdfTrace Y C σ_h_sq σ_n_sq =
      Real.pi ^ (-((N * L : ℕ) : ℤ)) *
        (((((σ_h_sq : ℂ)) • C +
            ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ)).det.re) ^ N)⁻¹ *
        Real.exp
          (-(Y.map star *
              (((σ_h_sq : ℂ)) • C + ((σ_n_sq : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ))⁻¹ *
              Yᵀ).trace.re) := by rfl

/-- Eigendecomposed matrix-trace form of the observation PDF. -/
noncomputable def obsPdfEigenTrace (Y : Matrix (Fin N) (Fin L) ℂ)
    (Q : Matrix (Fin L) (Fin L) ℂ) (lam : Fin L → ℝ) (σ_h_sq σ_n_sq : ℝ) : ℝ :=
  Real.pi ^ (-((N * L : ℕ) : ℤ)) *
    (((diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ))).det.re) ^ N)⁻¹ *
    Real.exp
      (-(((diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)))⁻¹ *
          (Qᴴ * Yᵀ * Y.map star * Q)).trace.re))

theorem obsPdfEigenTrace_def (Y : Matrix (Fin N) (Fin L) ℂ)
    (Q : Matrix (Fin L) (Fin L) ℂ) (lam : Fin L → ℝ) (σ_h_sq σ_n_sq : ℝ) :
    obsPdfEigenTrace Y Q lam σ_h_sq σ_n_sq =
      Real.pi ^ (-((N * L : ℕ) : ℤ)) *
        (((diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ))).det.re) ^ N)⁻¹ *
        Real.exp
          (-(((diagonal (fun k ↦ ((eigenCovScale lam σ_h_sq σ_n_sq k : ℝ) : ℂ)))⁻¹ *
              (Qᴴ * Yᵀ * Y.map star * Q)).trace.re)) := by rfl

/-- Factored sufficient-statistic PDF
$p(\mathbf{s}) = \pi^{-NL} \left(\prod_{k=1}^L \beta_k^{-N}\right)
\exp\left(-N \sum_{k=1}^L \frac{s_k}{\beta_k}\right)$ with
$\beta_k = \lambda_k \sigma_h^2 + \sigma_n^2$. -/
noncomputable def obsPdfSufficientStat (N : ℕ) (s lam : Fin L → ℝ)
    (σ_h_sq σ_n_sq : ℝ) : ℝ :=
  Real.pi ^ (-((N * L : ℕ) : ℤ)) *
    (∏ k : Fin L, (eigenCovScale lam σ_h_sq σ_n_sq k) ^ (-(N : ℤ))) *
    Real.exp (-(N : ℝ) * ∑ k : Fin L, s k / eigenCovScale lam σ_h_sq σ_n_sq k)

theorem obsPdfSufficientStat_def (N : ℕ) (s lam : Fin L → ℝ)
    (σ_h_sq σ_n_sq : ℝ) :
    obsPdfSufficientStat N s lam σ_h_sq σ_n_sq =
      Real.pi ^ (-((N * L : ℕ) : ℤ)) *
        (∏ k : Fin L, (eigenCovScale lam σ_h_sq σ_n_sq k) ^ (-(N : ℤ))) *
        Real.exp (-(N : ℝ) * ∑ k : Fin L, s k / eigenCovScale lam σ_h_sq σ_n_sq k) := by rfl

end VectorizedAndPdfDefs

/-! ### Section III-A, Section III-B, and Section IV Shared Functionals -/

section LikelihoodAndDetectorDefs

variable {L : ℕ}

/-- Single-group log-likelihood function
$\mathcal{L}(\theta; \mathbf{s}) = c - N \sum_{k=1}^L \left[\ln(\lambda_k \theta + \sigma_n^2) +
\frac{s_k}{\lambda_k \theta + \sigma_n^2}\right]$. -/
noncomputable def singleGroupLLF (c : ℝ) (N : ℕ) (lam s : Fin L → ℝ)
    (σ_n_sq θ : ℝ) : ℝ :=
  c - (N : ℝ) * ∑ k : Fin L,
    (Real.log (lam k * θ + σ_n_sq) + s k / (lam k * θ + σ_n_sq))

theorem singleGroupLLF_def (c : ℝ) (N : ℕ) (lam s : Fin L → ℝ)
    (σ_n_sq θ : ℝ) :
    singleGroupLLF c N lam s σ_n_sq θ =
      c - (N : ℝ) * ∑ k : Fin L,
        (Real.log (lam k * θ + σ_n_sq) + s k / (lam k * θ + σ_n_sq)) := by rfl

/-- Canonical normalization constant $c = -N L \ln \pi$ in $\ln p(\mathbf{s}; \theta)$. -/
noncomputable def singleGroupLLFConst (N L : ℕ) : ℝ :=
  -((N * L : ℕ) : ℝ) * Real.log Real.pi

theorem singleGroupLLFConst_def (N L : ℕ) :
    singleGroupLLFConst N L = -((N * L : ℕ) : ℝ) * Real.log Real.pi := by rfl

/-- Non-negative maximum-likelihood estimator predicate
$\hat{\theta} \in \arg\max_{\theta \ge 0} \mathcal{L}(\theta; \mathbf{s})$. -/
def IsSingleGroupMLE (c : ℝ) (N : ℕ) (lam s : Fin L → ℝ) (σ_n_sq θ_hat : ℝ) : Prop :=
  0 ≤ θ_hat ∧ ∀ θ : ℝ, 0 ≤ θ →
    singleGroupLLF c N lam s σ_n_sq θ ≤ singleGroupLLF c N lam s σ_n_sq θ_hat

@[simp]
theorem isSingleGroupMLE_iff (c : ℝ) (N : ℕ) (lam s : Fin L → ℝ) (σ_n_sq θ_hat : ℝ) :
    IsSingleGroupMLE c N lam s σ_n_sq θ_hat ↔
      0 ≤ θ_hat ∧ ∀ θ : ℝ, 0 ≤ θ →
        singleGroupLLF c N lam s σ_n_sq θ ≤ singleGroupLLF c N lam s σ_n_sq θ_hat :=
  Iff.rfl

/-- Normalized gradient of the single-group log-likelihood function:
$$\nabla \mathcal{L}(\theta) = \sum_{k=1}^L \left[\frac{s_k \lambda_k}{(\lambda_k \theta +
\sigma_n^2)^2} - \frac{\lambda_k}{\lambda_k \theta + \sigma_n^2}\right] .$$ -/
noncomputable def llfGrad (lam s : Fin L → ℝ) (σ_n_sq θ : ℝ) : ℝ :=
  ∑ k : Fin L,
    (s k * lam k / (lam k * θ + σ_n_sq) ^ 2 - lam k / (lam k * θ + σ_n_sq))

theorem llfGrad_def (lam s : Fin L → ℝ) (σ_n_sq θ : ℝ) :
    llfGrad lam s σ_n_sq θ =
      ∑ k : Fin L,
        (s k * lam k / (lam k * θ + σ_n_sq) ^ 2 - lam k / (lam k * θ + σ_n_sq)) := by rfl

/-- Sample mean $\bar{s} = \frac{1}{L} \sum_{k=1}^L s_k$. -/
noncomputable def sampleMean (s : Fin L → ℝ) : ℝ :=
  (∑ k : Fin L, s k) / (L : ℝ)

theorem sampleMean_def (s : Fin L → ℝ) :
    sampleMean s = (∑ k : Fin L, s k) / (L : ℝ) := by rfl

/-- Closed-form MLE under i.i.d. fading:
$\hat{\theta}_{\mathrm{ML,iid}} = \max\left\{\frac{1}{L} \sum_{k=1}^L s_k - \sigma_n^2, 0\right\}$.
-/
noncomputable def mleIid (s : Fin L → ℝ) (σ_n_sq : ℝ) : ℝ :=
  max (sampleMean s - σ_n_sq) 0

theorem mleIid_def (s : Fin L → ℝ) (σ_n_sq : ℝ) :
    mleIid s σ_n_sq = max (sampleMean s - σ_n_sq) 0 := by rfl

@[simp]
theorem mleIid_nonneg (s : Fin L → ℝ) (σ_n_sq : ℝ) :
    0 ≤ mleIid s σ_n_sq := by
  rw [mleIid_def]
  exact le_max_right _ _

/-- Joint PDF $p(\mathbf{Y}_1, \mathbf{Y}_2; \boldsymbol{\theta}) =
p(\mathbf{Y}_1; \theta_1) p(\mathbf{Y}_2; \theta_2)$ of two independent packet groups. -/
noncomputable def twoGroupJointPdf {N : ℕ} (C : Matrix (Fin L) (Fin L) ℂ) (σ_n_sq : ℝ)
    (Y₁ Y₂ : Matrix (Fin N) (Fin L) ℂ) (θ : TwoGroupVarianceParam) : ℝ :=
  obsPdfVec Y₁ C θ.θ₁ σ_n_sq * obsPdfVec Y₂ C θ.θ₂ σ_n_sq

theorem twoGroupJointPdf_def {N : ℕ} (C : Matrix (Fin L) (Fin L) ℂ) (σ_n_sq : ℝ)
    (Y₁ Y₂ : Matrix (Fin N) (Fin L) ℂ) (θ : TwoGroupVarianceParam) :
    twoGroupJointPdf C σ_n_sq Y₁ Y₂ θ =
      obsPdfVec Y₁ C θ.θ₁ σ_n_sq * obsPdfVec Y₂ C θ.θ₂ σ_n_sq := by rfl

/-- Two-group log-likelihood function
$\mathcal{L}(\boldsymbol{\theta}) = c - N \sum_{i=1}^2 \sum_{k=1}^L
\left[\ln(\lambda_k \theta_i + \sigma_n^2) +
\frac{s_{i,k}}{\lambda_k \theta_i + \sigma_n^2}\right]$. -/
noncomputable def twoGroupLLF (c : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) (σ_n_sq : ℝ) (θ : TwoGroupVarianceParam) : ℝ :=
  c - (N : ℝ) *
    ((∑ k : Fin L, (Real.log (lam k * θ.θ₁ + σ_n_sq) + s.s₁ k / (lam k * θ.θ₁ + σ_n_sq))) +
     (∑ k : Fin L, (Real.log (lam k * θ.θ₂ + σ_n_sq) + s.s₂ k / (lam k * θ.θ₂ + σ_n_sq))))

theorem twoGroupLLF_def (c : ℝ) (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) (σ_n_sq : ℝ) (θ : TwoGroupVarianceParam) :
    twoGroupLLF c N lam s σ_n_sq θ =
      c - (N : ℝ) *
        ((∑ k : Fin L, (Real.log (lam k * θ.θ₁ + σ_n_sq) + s.s₁ k / (lam k * θ.θ₁ + σ_n_sq))) +
         (∑ k : Fin L,
           (Real.log (lam k * θ.θ₂ + σ_n_sq) + s.s₂ k / (lam k * θ.θ₂ + σ_n_sq)))) := by rfl

/-- Group-averaged sufficient statistic $\bar{\mathbf{s}}_k = \frac{s_{1,k} + s_{2,k}}{2}$. -/
noncomputable def avgSufficientStat (s : TwoGroupSufficientStat L) : Fin L → ℝ :=
  fun k ↦ (s.s₁ k + s.s₂ k) / 2

@[simp]
theorem avgSufficientStat_apply (s : TwoGroupSufficientStat L) (k : Fin L) :
    avgSufficientStat s k = (s.s₁ k + s.s₂ k) / 2 := by rfl

/-- Generalized likelihood ratio test (GLRT) statistic $t_{\mathrm{GLRT}}$. -/
noncomputable def glrtStatistic (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) (σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ : ℝ) : ℝ :=
  (N : ℝ) * (∑ k : Fin L,
    (2 * Real.log (lam k * θ_tilde₁ + σ_n_sq) +
      (s.s₁ k + s.s₂ k) / (lam k * θ_tilde₁ + σ_n_sq))) -
  (N : ℝ) *
    ((∑ k : Fin L,
        (Real.log (lam k * θ_hat₁ + σ_n_sq) + s.s₁ k / (lam k * θ_hat₁ + σ_n_sq))) +
     (∑ k : Fin L,
        (Real.log (lam k * θ_hat₂ + σ_n_sq) + s.s₂ k / (lam k * θ_hat₂ + σ_n_sq))))

theorem glrtStatistic_def (N : ℕ) (lam : Fin L → ℝ)
    (s : TwoGroupSufficientStat L) (σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ : ℝ) :
    glrtStatistic N lam s σ_n_sq θ_hat₁ θ_hat₂ θ_tilde₁ =
      (N : ℝ) * (∑ k : Fin L,
        (2 * Real.log (lam k * θ_tilde₁ + σ_n_sq) +
          (s.s₁ k + s.s₂ k) / (lam k * θ_tilde₁ + σ_n_sq))) -
      (N : ℝ) *
        ((∑ k : Fin L,
            (Real.log (lam k * θ_hat₁ + σ_n_sq) + s.s₁ k / (lam k * θ_hat₁ + σ_n_sq))) +
         (∑ k : Fin L,
            (Real.log (lam k * θ_hat₂ + σ_n_sq) + s.s₂ k / (lam k * θ_hat₂ + σ_n_sq)))) := by rfl

/-- Bartlett's test statistic $t_{\mathrm{BT}}(s_1, s_2) = \ln\left[\frac{(s_1 + s_2)^2}
{4 s_1 s_2}\right]$. -/
noncomputable def bartlettStatistic (s₁ s₂ : ℝ) : ℝ :=
  Real.log ((s₁ + s₂) ^ 2 / (4 * s₁ * s₂))

theorem bartlettStatistic_def (s₁ s₂ : ℝ) :
    bartlettStatistic s₁ s₂ = Real.log ((s₁ + s₂) ^ 2 / (4 * s₁ * s₂)) := by rfl

/-- Bartlett's test statistic evaluated on `TwoGroupSufficientStat`. -/
noncomputable def bartlettStatisticFromStat (s : TwoGroupSufficientStat L) : ℝ :=
  bartlettStatistic (sampleMean s.s₁) (sampleMean s.s₂)

theorem bartlettStatisticFromStat_def (s : TwoGroupSufficientStat L) :
    bartlettStatisticFromStat s = bartlettStatistic (sampleMean s.s₁) (sampleMean s.s₂) := by rfl

/-- Average post-detection symbol SNR $\rho = \frac{P \sigma_{h,i}^2}{\sigma_L^2}$. -/
noncomputable def postDetectionSymbolSNR (P σ_h_sq σ_L_sq : ℝ) : ℝ :=
  P * σ_h_sq / σ_L_sq

theorem postDetectionSymbolSNR_def (P σ_h_sq σ_L_sq : ℝ) :
    postDetectionSymbolSNR P σ_h_sq σ_L_sq = P * σ_h_sq / σ_L_sq := by rfl

/-- Maximum Doppler frequency $f_d \triangleq v / \lambda$ in Clarke's model. -/
noncomputable def maxDopplerFreq (v lam : ℝ) : ℝ :=
  v / lam

theorem maxDopplerFreq_def (v lam : ℝ) :
    maxDopplerFreq v lam = v / lam := by rfl

/-- Clarke's temporal Rayleigh fading correlation matrix
$C_{i,j} = J_0(2 \pi f_d T_s |i - j|)$ over $\mathbb{C}$ built from
`Real.besselZeroKernelMatrix`. -/
noncomputable def clarkeCorrelationMatrix (L : ℕ) (v lam T_s : ℝ) :
    Matrix (Fin L) (Fin L) ℂ :=
  (Real.besselZeroKernelMatrix (2 * Real.pi * maxDopplerFreq v lam * T_s)
    (fun k : Fin L ↦ (k.val : ℝ))).map Complex.ofReal

theorem clarkeCorrelationMatrix_def (L : ℕ) (v lam T_s : ℝ) :
    clarkeCorrelationMatrix L v lam T_s =
      (Real.besselZeroKernelMatrix (2 * Real.pi * maxDopplerFreq v lam * T_s)
        (fun k : Fin L ↦ (k.val : ℝ))).map Complex.ofReal := by rfl

@[simp]
theorem clarkeCorrelationMatrix_apply (L : ℕ) (v lam T_s : ℝ) (i j : Fin L) :
    clarkeCorrelationMatrix L v lam T_s i j =
      ((Real.besselJ 0
        (2 * Real.pi * maxDopplerFreq v lam * T_s * ((i.val : ℝ) - (j.val : ℝ))) : ℝ) : ℂ) := by
  rfl

end LikelihoodAndDetectorDefs

end Papers.arxiv_2211_03677
