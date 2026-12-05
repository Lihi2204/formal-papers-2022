module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, and Mojtaba Soltanalian, "Joint Waveform and
Passive Beamformer Design in Multi-IRS-Aided Radar", arXiv:2210.14458 (v3),
https://arxiv.org/abs/2210.14458. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_14458.SignalModel
public import Papers.arxiv_2210_14458.SlepianBangs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Multi-IRS Fisher Information, Cramér–Rao Bound, and Waveform Quadratic Form

This module formalizes Section III (Theorem 1, Remark 2, and Proposition 1) of
`arXiv:2210.14458v3` (*Joint Waveform and Passive Beamformer Design in Multi-IRS-Aided Radar*,
`ICASSP_2023.tex`):

- Distributional identification of the vectorized slow-time received signal with a proper complex
  circularly symmetric Gaussian law `TauCeti.Probability.properComplexGaussianMeasure` with mean
  $\boldsymbol{\mu}(\theta) = \tilde{\mathbf{X}}\tilde{\mathbf{H}}(\theta)\boldsymbol{\alpha}$ and
  covariance $\sigma^2 \mathbf{I}_{N N_r}$, including derivation from independent identically
  distributed columns $\mathbf{w}[n] \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_{N_r})$
  (`hasLaw_vecCol_receivedMatrix_of_iid_cols`, Eq. 4 `eq:vec_y`).
- Exact channel derivative $\dot{\mathbf{H}}_m(\theta)$, Theorem 1
  (`fisherInfo_eq_measureFisherInfo`, `crlb_le_variance`, `crlb_le_mse`) with the corrected
  phase-rate factor $b_m(\theta) = \mathrm{j}\frac{2\pi d_m}{\lambda}\cos(\theta + \theta_m)$, and
  a compiling counterexample (`theorem1_literal_counterexample`) to the literal $\cos(\theta_m)$
  factor in Theorem 1 (see `README.md#formalization-notes`).
- Remark 2 line-of-sight derivative $\dot{\mathbf{H}}_{rtr}(\theta)$ and Fisher information
  $F_{\theta}^{\mathrm{LoS}}$.
- Proposition 1 unimodular quadratic reformulation (Eq. 7 `eq:neg_crlb1`)
  $F_{\theta}(\mathbf{X}) = \mathrm{Re}(\mathrm{vec}(\mathbf{X})^{\mathrm{H}}(\mathbf{I}_N \otimes
  \mathbf{B})^{\mathrm{H}}(\mathbf{I}_N \otimes \mathbf{B})\mathrm{vec}(\mathbf{X}))$ and
  unscaled Algorithm 1 scaling identity (`waveformQuadMatrix_eq_smul_unscaled`).

## Main declarations

- `Papers.arxiv_2210_14458.receivedSignalLaw`,
  `Papers.arxiv_2210_14458.hasLaw_vecCol_receivedMatrix_of_iid_cols`: proper complex Gaussian law
  $\mathcal{CN}(\boldsymbol{\mu}(\theta), \sigma^2 \mathbf{I}_{N N_r})$.
- `Papers.arxiv_2210_14458.irsChannelDeriv`, `Papers.arxiv_2210_14458.hasDerivAt_irsChannel`:
  exact derivative of $\mathbf{H}_m(\theta + \theta_m)$ with respect to $\theta$.
- `Papers.arxiv_2210_14458.fisherInfo`, `Papers.arxiv_2210_14458.crlb`,
  `Papers.arxiv_2210_14458.fisherInfo_eq_measureFisherInfo`,
  `Papers.arxiv_2210_14458.crlb_le_variance`, `Papers.arxiv_2210_14458.crlb_le_mse`: Theorem 1
  and Cramér–Rao lower bounds.
- `Papers.arxiv_2210_14458.losChannelDeriv`, `Papers.arxiv_2210_14458.fisherInfo_los_eq`:
  Remark 2 LoS Fisher information.
- `Papers.arxiv_2210_14458.waveformQuadFactor`, `Papers.arxiv_2210_14458.waveformQuadMatrix`,
  `Papers.arxiv_2210_14458.fisherInfo_eq_waveformQuad`,
  `Papers.arxiv_2210_14458.waveformQuadMatrix_eq_smul_unscaled`: Proposition 1.
- `Papers.arxiv_2210_14458.theorem1_literal_counterexample`: counterexample to literal
  $\cos(\theta_m)$ in Theorem 1.

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2210.14458v3`):
  - Section II–III, Gaussian noise model (Eq. 4 `eq:vec_y`): `receivedSignalLaw`,
    `hasLaw_vecCol_receivedMatrix`, `hasLaw_vecCol_receivedMatrix_of_iid_cols`.
  - Section III, Theorem 1 (`theorem1`, Eq. 5 `eq:fisher`): `irsChannelDeriv`,
    `hasDerivAt_irsChannel`, `fisherInfo`, `crlb`, `fisherInfo_eq_measureFisherInfo`,
    `crlb_le_variance`, `crlb_le_mse`.
  - Section III, Remark 2: `losChannelDeriv`, `hasDerivAt_losChannel`, `fisherInfo_los_eq`.
  - Section III, Proposition 1 (`Neg_prop1`, Eqs. 7–8 `eq:neg_crlb1`, `Negr_A1`):
    `waveformQuadFactor`, `waveformQuadMatrix`, `signalMeanVecDeriv_eq_kronecker_mulVec`,
    `smul_signalMeanVecDeriv_eq_kronecker_mulVec`, `fisherInfo_eq_waveformQuad`,
    `waveformQuadMatrix_eq_smul_unscaled`.
-/

public section

open Complex Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Real
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology ComplexOrder MatrixOrder

namespace Papers.arxiv_2210_14458

private lemma re_dotProduct_star_self_eq {κ : Type*} [Fintype κ] (z : κ → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i : κ, ‖z i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, Complex.ofReal_re]

/-! ### Multi-IRS Received Signal Law and Channel Derivatives -/

section TheoremOne

/-- Complex circularly symmetric Gaussian law $\mathcal{CN}(\boldsymbol{\mu}(\theta),
\sigma^2 \mathbf{I}_{N N_r})$ of the vectorized received slow-time signal $\mathrm{vec}(\mathbf{Y})$
(Eq. 6). -/
noncomputable def receivedSignalLaw (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) : Measure (Fin N × Fin Nr → ℂ) :=
  properComplexGaussianMeasure
    (signalMeanVec d lam dm Nm thetaRi offsets theta v alpha X)
    ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ))

/-- Definitional formula for `receivedSignalLaw`. -/
theorem receivedSignalLaw_def (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ =
      properComplexGaussianMeasure
        (signalMeanVec d lam dm Nm thetaRi offsets theta v alpha X)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ)) := by
  rfl

/-- Under circularly symmetric complex white Gaussian noise $\mathrm{vec}(\mathbf{W}) \sim
\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_{N N_r})$, the vectorized received signal matrix
$\mathrm{vec}(\mathbf{Y})$ has law `receivedSignalLaw`. -/
theorem hasLaw_vecCol_receivedMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    {W : Ω → Matrix (Fin Nr) (Fin N) ℂ}
    (hW : HasLaw (fun ω ↦ vecCol (W ω))
      (properComplexGaussianMeasure 0
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ))) P) :
    HasLaw (fun ω ↦ vecCol (receivedMatrix d lam dm Nm thetaRi offsets theta v alpha X (W ω)))
      (receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ) P := by
  have hC : ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ)).PosSemidef := by
    have h1 : (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ).PosSemidef :=
      Matrix.PosSemidef.one
    simpa [Complex.ofReal_pow] using h1.smul (Complex.zero_le_real.mpr (sq_nonneg σ))
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N × Fin Nr → ℂ) hC
    (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ)
    (signalMeanVec d lam dm Nm thetaRi offsets theta v alpha X)
  have hlaw : HasLaw (fun z : Fin N × Fin Nr → ℂ ↦
        signalMeanVec d lam dm Nm thetaRi offsets theta v alpha X + z)
      (receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ)
      (properComplexGaussianMeasure 0
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [receivedSignalLaw]
    simp only [Matrix.one_mulVec, Matrix.mulVec_zero, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one] at haff
    rw [zero_add] at haff
    simpa only [add_comm] using haff
  simpa only [Function.comp_def, vecCol_receivedMatrix] using hlaw.comp hW

/-- Under independent identically distributed complex circularly symmetric white Gaussian noise
columns $\mathbf{w}[n] \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_{N_r})$ across
slow-time samples $n = 0, \dots, N-1$, stacking $\mathbf{W}$ yields $\mathrm{vec}(\mathbf{Y})
\sim \mathcal{CN}(\boldsymbol{\mu}(\theta), \sigma^2 \mathbf{I}_{N N_r})$ (Eq. 6). -/
theorem hasLaw_vecCol_receivedMatrix_of_iid_cols {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    {W : Ω → Matrix (Fin Nr) (Fin N) ℂ}
    (hW_indep : iIndepFun (fun (n : Fin N) ω (i : Fin Nr) ↦ W ω i n) P)
    (hW_col : ∀ n : Fin N, HasLaw (fun ω (i : Fin Nr) ↦ W ω i n)
      (properComplexGaussianMeasure 0 ((σ ^ 2 : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ))) P) :
    HasLaw (fun ω ↦ vecCol (receivedMatrix d lam dm Nm thetaRi offsets theta v alpha X (W ω)))
      (receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ) P := by
  have hunc : Measurable (Function.uncurry : (Fin N → Fin Nr → ℂ) → (Fin N × Fin Nr → ℂ)) :=
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)).measurable
  have hae_pi : AEMeasurable (fun ω (n : Fin N) (i : Fin Nr) ↦ W ω i n) P :=
    aemeasurable_pi_iff.mpr fun n ↦ (hW_col n).aemeasurable
  have hmap_pi : Measure.map (fun ω (n : Fin N) (i : Fin Nr) ↦ W ω i n) P =
      Measure.pi fun _ : Fin N ↦
        properComplexGaussianMeasure 0 ((σ ^ 2 : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun n ↦ (hW_col n).aemeasurable).mp hW_indep]
    congr 1
    funext n
    exact (hW_col n).map_eq
  have hpi : HasLaw (fun ω (n : Fin N) (i : Fin Nr) ↦ W ω i n)
      (Measure.pi fun _ : Fin N ↦
        properComplexGaussianMeasure 0 ((σ ^ 2 : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ))) P :=
    ⟨hae_pi, hmap_pi⟩
  have hzero : Function.uncurry (0 : Fin N → Fin Nr → ℂ) = 0 := by
    ext ⟨n, i⟩
    rfl
  have hstack_map := pi_properComplexGaussianMeasure_eq (0 : Fin N → Fin Nr → ℂ) σ
  simp only [Pi.zero_apply, hzero] at hstack_map
  have hstack : HasLaw Function.uncurry
      (properComplexGaussianMeasure 0
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ)))
      (Measure.pi fun _ : Fin N ↦
        properComplexGaussianMeasure 0 ((σ ^ 2 : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ))) :=
    ⟨hunc.aemeasurable, hstack_map⟩
  have hcomp_W : (fun ω ↦ vecCol (W ω)) =
      Function.uncurry ∘ fun ω (n : Fin N) (i : Fin Nr) ↦ W ω i n := by
    ext ω ⟨n, i⟩
    rfl
  have hW_vec : HasLaw (fun ω ↦ vecCol (W ω))
      (properComplexGaussianMeasure 0
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ))) P := by
    rw [hcomp_W]
    exact hstack.comp hpi
  exact hasLaw_vecCol_receivedMatrix M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ
    hW_vec

/-- Angular derivative coefficient $b_m(\vartheta) = \mathrm{j} \frac{2\pi d_m}{\lambda}
\cos(\vartheta)$ (amended from $\cos(\theta_m)$ in `arXiv:2210.14458v3` Theorem 1, where
$\vartheta = \theta + \theta_m$). -/
noncomputable def irsPhaseCoeff (dm lam vartheta : ℝ) : ℂ :=
  Complex.I * ((2 * Real.pi / lam * dm * Real.cos vartheta : ℝ) : ℂ)

/-- Evaluation of `irsPhaseCoeff`. -/
@[simp, grind =]
theorem irsPhaseCoeff_apply (dm lam vartheta : ℝ) :
    irsPhaseCoeff dm lam vartheta =
      Complex.I * ((2 * Real.pi / lam * dm * Real.cos vartheta : ℝ) : ℂ) := by
  rfl

/-- Element-index vector $\mathbf{d} = [0, 1, \dots, N_m - 1]^{\top} \in \mathbb{C}^{N_m}$. -/
def irsIndexVec (Nm : ℕ) : Fin Nm → ℂ :=
  fun k ↦ ((k : ℝ) : ℂ)

/-- Entrywise evaluation of `irsIndexVec`. -/
@[simp, grind =]
theorem irsIndexVec_apply (Nm : ℕ) (k : Fin Nm) :
    irsIndexVec Nm k = ((k : ℝ) : ℂ) := by
  rfl

/-- Derivative of the $m$-th IRS steering vector $\dot{\mathbf{b}}_m(\vartheta) =
b_m(\vartheta) (\mathbf{d} \odot \mathbf{b}_m(\vartheta))$. -/
noncomputable def irsSteeringDeriv (dm lam : ℝ) (Nm : ℕ) (vartheta : ℝ) : Fin Nm → ℂ :=
  fun k ↦ irsPhaseCoeff dm lam vartheta * (irsIndexVec Nm k * irsSteering dm lam Nm vartheta k)

/-- Entrywise evaluation of `irsSteeringDeriv`. -/
@[simp, grind =]
theorem irsSteeringDeriv_apply (dm lam : ℝ) (Nm : ℕ) (vartheta : ℝ) (k : Fin Nm) :
    irsSteeringDeriv dm lam Nm vartheta k =
      irsPhaseCoeff dm lam vartheta * (irsIndexVec Nm k * irsSteering dm lam Nm vartheta k) := by
  rfl

/-- Coordinatewise derivative of $t \mapsto \mathbf{b}_m(t + \theta_m)$ at $t = \theta$. -/
theorem hasDerivAt_irsSteering (dm lam : ℝ) (Nm : ℕ) (offset theta : ℝ) (k : Fin Nm) :
    HasDerivAt (fun t ↦ irsSteering dm lam Nm (t + offset) k)
      (irsSteeringDeriv dm lam Nm (theta + offset) k) theta := by
  let c : ℝ := 2 * Real.pi / lam * dm * (k : ℝ)
  have harg : HasDerivAt (fun t ↦ c * Real.sin (t + offset))
      (c * Real.cos (theta + offset)) theta := by
    have h1 := ((hasDerivAt_id theta).add_const offset).sin
    simpa [c] using h1.const_mul c
  have hcpx : HasDerivAt
      (fun t ↦ Complex.I * ((c * Real.sin (t + offset) : ℝ) : ℂ))
      (Complex.I * ((c * Real.cos (theta + offset) : ℝ) : ℂ)) theta :=
    harg.ofReal_comp.const_mul Complex.I
  have hfun : (fun t ↦ irsSteering dm lam Nm (t + offset) k) =
      fun t ↦ Complex.exp (Complex.I * ((c * Real.sin (t + offset) : ℝ) : ℂ)) := by
    ext t
    simp [irsSteering_apply, c, mul_assoc]
  rw [hfun]
  convert hcpx.cexp using 1
  simp only [irsSteeringDeriv_apply, irsPhaseCoeff_apply, irsIndexVec_apply, irsSteering_apply, c]
  push_cast
  ring

/-- Derivative $\dot{\mathbf{H}}_m(\theta) = \frac{\partial \mathbf{H}_m}{\partial \theta}$ of the
$m$-th NLoS IRS channel matrix with respect to LoS DoA $\theta$:
$$\dot{\mathbf{H}}_m(\theta) = b_m(\theta_{ti,m}) \mathbf{H}_{ir,m}\boldsymbol{\Phi}_m
\left(\mathbf{b}_m(\theta_{ti,m})(\mathbf{d}\odot\mathbf{b}_m(\theta_{ti,m}))^{\top} +
(\mathbf{d}\odot\mathbf{b}_m(\theta_{ti,m}))\mathbf{b}_m(\theta_{ti,m})^{\top}\right)
\boldsymbol{\Phi}_m \mathbf{H}_{ri,m}.$$ -/
noncomputable def irsChannelDeriv (d dm lam : ℝ) (Nr Nt Nm : ℕ) (thetaRi thetaTi : ℝ)
    (vm : Fin Nm → ℂ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  irsPhaseCoeff dm lam thetaTi •
    (irsRxChannel d dm lam Nr Nm thetaRi * phaseShiftDiag vm *
      (Matrix.vecMulVec (irsSteering dm lam Nm thetaTi)
          (fun k ↦ irsIndexVec Nm k * irsSteering dm lam Nm thetaTi k) +
        Matrix.vecMulVec (fun k ↦ irsIndexVec Nm k * irsSteering dm lam Nm thetaTi k)
          (irsSteering dm lam Nm thetaTi)) *
      phaseShiftDiag vm * txIrsChannel d dm lam Nm Nt thetaRi)

/-- Definitional formula for `irsChannelDeriv`. -/
theorem irsChannelDeriv_def (d dm lam : ℝ) (Nr Nt Nm : ℕ) (thetaRi thetaTi : ℝ)
    (vm : Fin Nm → ℂ) :
    irsChannelDeriv d dm lam Nr Nt Nm thetaRi thetaTi vm =
      irsPhaseCoeff dm lam thetaTi •
        (irsRxChannel d dm lam Nr Nm thetaRi * phaseShiftDiag vm *
          (Matrix.vecMulVec (irsSteering dm lam Nm thetaTi)
              (fun k ↦ irsIndexVec Nm k * irsSteering dm lam Nm thetaTi k) +
            Matrix.vecMulVec (fun k ↦ irsIndexVec Nm k * irsSteering dm lam Nm thetaTi k)
              (irsSteering dm lam Nm thetaTi)) *
          phaseShiftDiag vm * txIrsChannel d dm lam Nm Nt thetaRi) := by
  rfl

/-- Entrywise evaluation of `irsChannelDeriv`. -/
theorem irsChannelDeriv_apply (d dm lam : ℝ) (Nr Nt Nm : ℕ) (thetaRi thetaTi : ℝ)
    (vm : Fin Nm → ℂ) (i : Fin Nr) (j : Fin Nt) :
    irsChannelDeriv d dm lam Nr Nt Nm thetaRi thetaTi vm i j =
      irsPhaseCoeff dm lam thetaTi *
        (irsScalarFactor dm lam Nm thetaRi thetaTi vm *
          (∑ k : Fin Nm, vm k * irsSteering dm lam Nm thetaRi k *
            (irsIndexVec Nm k * irsSteering dm lam Nm thetaTi k)) +
          (∑ k : Fin Nm, vm k * irsSteering dm lam Nm thetaRi k *
            (irsIndexVec Nm k * irsSteering dm lam Nm thetaTi k)) *
          irsScalarFactor dm lam Nm thetaRi thetaTi vm) *
        (rxSteering d lam Nr thetaRi i * txSteering d lam Nt thetaRi j) := by
  simp only [irsChannelDeriv, Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply,
    irsRxChannel_apply, phaseShiftDiag_apply, Matrix.vecMulVec_apply, txIrsChannel_apply,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    irsScalarFactor_def]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Entrywise derivative of $t \mapsto \mathbf{H}_m(t + \theta_m)$ at $t = \theta$. -/
theorem hasDerivAt_irsChannel (d dm lam : ℝ) (Nr Nt Nm : ℕ) (thetaRi offset theta : ℝ)
    (vm : Fin Nm → ℂ) (i : Fin Nr) (j : Fin Nt) :
    HasDerivAt (fun t ↦ irsChannel d dm lam Nr Nt Nm thetaRi (t + offset) vm i j)
      (irsChannelDeriv d dm lam Nr Nt Nm thetaRi (theta + offset) vm i j) theta := by
  have hsc : HasDerivAt
      (fun t ↦ irsScalarFactor dm lam Nm thetaRi (t + offset) vm)
      (irsPhaseCoeff dm lam (theta + offset) *
        ∑ k : Fin Nm, vm k * irsSteering dm lam Nm thetaRi k *
          (irsIndexVec Nm k * irsSteering dm lam Nm (theta + offset) k)) theta := by
    have hterm : ∀ k : Fin Nm, HasDerivAt
        (fun t ↦ vm k * irsSteering dm lam Nm thetaRi k *
          irsSteering dm lam Nm (t + offset) k)
        (vm k * irsSteering dm lam Nm thetaRi k *
          irsSteeringDeriv dm lam Nm (theta + offset) k) theta := fun k ↦
      (hasDerivAt_irsSteering dm lam Nm offset theta k).const_mul _
    simp only [irsScalarFactor_def]
    convert HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k using 1
    · ext t
      simp
    · simp only [irsSteeringDeriv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsq : HasDerivAt
      (fun t ↦ irsScalarFactor dm lam Nm thetaRi (t + offset) vm ^ 2 *
        (rxSteering d lam Nr thetaRi i * txSteering d lam Nt thetaRi j))
      ((2 * irsScalarFactor dm lam Nm thetaRi (theta + offset) vm *
        (irsPhaseCoeff dm lam (theta + offset) *
          ∑ k : Fin Nm, vm k * irsSteering dm lam Nm thetaRi k *
            (irsIndexVec Nm k * irsSteering dm lam Nm (theta + offset) k))) *
        (rxSteering d lam Nr thetaRi i * txSteering d lam Nt thetaRi j)) theta := by
    convert (hsc.pow 2).mul_const
      (rxSteering d lam Nr thetaRi i * txSteering d lam Nt thetaRi j) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hfun : (fun t ↦ irsChannel d dm lam Nr Nt Nm thetaRi (t + offset) vm i j) =
      fun t ↦ irsScalarFactor dm lam Nm thetaRi (t + offset) vm ^ 2 *
        (rxSteering d lam Nr thetaRi i * txSteering d lam Nt thetaRi j) := by
    ext t
    rw [irsChannel_eq_sq_smul_vecMulVec]
    simp [Matrix.vecMulVec_apply]
  rw [hfun, irsChannelDeriv_apply]
  convert hsq using 1
  ring

/-- Derivative of the concatenated vectorized channel matrix
$\dot{\tilde{\mathbf{H}}}(\theta) = [\dot{\tilde{\mathbf{H}}}_1, \dots,
\dot{\tilde{\mathbf{H}}}_M] \in \mathbb{C}^{(N_t N_r) \times M}$. -/
noncomputable def channelStackDerivMat (M Nr Nt Nm : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) : Matrix (Fin Nt × Fin Nr) (Fin M) ℂ :=
  Matrix.of fun p m ↦
    vecCol (irsChannelDeriv d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m)) p

/-- Entrywise evaluation of `channelStackDerivMat`. -/
@[simp, grind =]
theorem channelStackDerivMat_apply (M Nr Nt Nm : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (p : Fin Nt × Fin Nr) (m : Fin M) :
    channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v p m =
      vecCol (irsChannelDeriv d (dm m) lam Nr Nt Nm (thetaRi m) (theta + offsets m) (v m)) p := by
  rfl

/-- Derivative of the signal mean vector
$\dot{\boldsymbol{\mu}}(\theta) = \tilde{\mathbf{X}} \dot{\tilde{\mathbf{H}}}(\theta)
\boldsymbol{\alpha}$. -/
noncomputable def signalMeanVecDeriv (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) : Fin N × Fin Nr → ℂ :=
  effectiveWaveformMat X Nr *ᵥ
    (channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v *ᵥ alpha)

/-- Definitional formula for `signalMeanVecDeriv`. -/
theorem signalMeanVecDeriv_def (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X =
      effectiveWaveformMat X Nr *ᵥ
        (channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v *ᵥ alpha) := by
  rfl

/-- Entrywise derivative of $t \mapsto \boldsymbol{\mu}(t)$ at $t = \theta$. -/
theorem hasDerivAt_signalMeanVec (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (q : Fin N × Fin Nr) :
    HasDerivAt (fun t ↦ signalMeanVec d lam dm Nm thetaRi offsets t v alpha X q)
      (signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X q) theta := by
  have hcol : ∀ p : Fin Nt × Fin Nr,
      HasDerivAt
        (fun s ↦ (channelStackMat d lam dm thetaRi offsets s v *ᵥ alpha) p)
        ((channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v *ᵥ alpha) p) theta := by
    intro p
    simp only [Matrix.mulVec, dotProduct, channelStackMat_apply, channelStackDerivMat_apply,
      vecCol_apply]
    convert HasDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
      (hasDerivAt_irsChannel d (dm m) lam Nr Nt Nm (thetaRi m) (offsets m) theta (v m)
        p.2 p.1).mul_const (alpha m) using 1
    ext s
    simp only [Finset.sum_apply]
  simp only [signalMeanVec_def, signalMeanVecDeriv, Matrix.mulVec, dotProduct]
  convert HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦
    (hcol p).const_mul (effectiveWaveformMat X Nr q p) using 1
  · ext t
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
  · simp only [Matrix.mulVec, dotProduct]

/-- Closed-form Fisher information $F_{\theta}$ of the LoS DoA $\theta$ (Theorem 1, Eq. 7):
$$F_{\theta} = \frac{2}{\sigma^2} \mathrm{Re}\!\left(\boldsymbol{\alpha}^{\mathrm{H}}
\dot{\tilde{\mathbf{H}}}(\theta)^{\mathrm{H}} \tilde{\mathbf{X}}^{\mathrm{H}}
\tilde{\mathbf{X}} \dot{\tilde{\mathbf{H}}}(\theta) \boldsymbol{\alpha}\right).$$ -/
noncomputable def fisherInfo (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) : ℝ :=
  (2 / σ ^ 2) *
    Complex.re (star (signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X) ⬝ᵥ
      signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X)

/-- Definitional formula for `fisherInfo`. -/
theorem fisherInfo_def (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    fisherInfo M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ =
      (2 / σ ^ 2) *
        Complex.re
          (star
              (signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X) ⬝ᵥ
            signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X) := by
  rfl

/-- Cramér–Rao lower bound $\mathrm{CRLB}(\theta) = F_{\theta}^{-1}$ for estimating $\theta$. -/
noncomputable def crlb (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) : ℝ :=
  (fisherInfo M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ)⁻¹

/-- Definitional formula for `crlb`. -/
theorem crlb_def (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    crlb M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ =
      (fisherInfo M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ)⁻¹ := by
  rfl

/-- Nonnegativity of `fisherInfo`. -/
theorem fisherInfo_nonneg (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    0 ≤ fisherInfo M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ := by
  rw [fisherInfo, re_dotProduct_star_self_eq]
  positivity

/-- Nonnegativity of `crlb`. -/
theorem crlb_nonneg (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    0 ≤ crlb M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ :=
  inv_nonneg.mpr (fisherInfo_nonneg M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ)

/-- Explicit bilinear-product expansion of `fisherInfo` matching Eq. (7):
$F_{\theta} = \frac{2}{\sigma^2} \mathrm{Re}\!\left(\boldsymbol{\alpha}^{\mathrm{H}}
\dot{\tilde{\mathbf{H}}}^{\mathrm{H}} \tilde{\mathbf{X}}^{\mathrm{H}} \tilde{\mathbf{X}}
\dot{\tilde{\mathbf{H}}} \boldsymbol{\alpha}\right)$. -/
theorem fisherInfo_eq_bilinear (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    let Hdot := channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v
    let Xtilde := effectiveWaveformMat X Nr
    fisherInfo M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ =
      (2 / σ ^ 2) *
        Complex.re (star alpha ⬝ᵥ ((Hdotᴴ * (Xtildeᴴ * Xtilde) * Hdot) *ᵥ alpha)) := by
  intro Hdot Xtilde
  rw [fisherInfo]
  congr 2
  symm
  calc
    star alpha ⬝ᵥ ((Hdotᴴ * (Xtildeᴴ * Xtilde) * Hdot) *ᵥ alpha)
        = star alpha ⬝ᵥ (Hdotᴴ *ᵥ (Xtildeᴴ *ᵥ (Xtilde *ᵥ (Hdot *ᵥ alpha)))) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = star (Xtilde *ᵥ (Hdot *ᵥ alpha)) ⬝ᵥ (Xtilde *ᵥ (Hdot *ᵥ alpha)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

/-- **Theorem 1 (Multi-IRS Fisher Information)**: for any positive noise standard deviation
$\sigma > 0$, the measure-theoretic parametric Fisher information of the received slow-time model
`receivedSignalLaw` at LoS DoA $\theta$ equals `fisherInfo`. -/
theorem fisherInfo_eq_measureFisherInfo (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) {σ : ℝ} (hσ : 0 < σ) :
    (InformationTheory.fisherInfo
        (fun t ↦ receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets t v alpha X σ)
        theta).toReal =
      fisherInfo M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ := by
  simp only [receivedSignalLaw, fisherInfo]
  exact slepianBangs_fisherInfo_eq hσ
    (hasDerivAt_signalMeanVec M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X)

/-- **Theorem 1 Cramér–Rao Inequality**: for any measurable locally unbiased estimator $T$ of the
LoS DoA $\theta$ with finite second moment near $\theta$,
$\mathrm{Var}(T) \ge \mathrm{CRLB}(\theta) = F_{\theta}^{-1}$. -/
theorem crlb_le_variance (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) {σ : ℝ} (hσ : 0 < σ)
    {T : (Fin N × Fin Nr → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 theta,
      MemLp T 2 (receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets t v alpha X σ))
    (hT_cont : ContinuousAt (fun t ↦
        ∫ z, T z ^ 2 ∂(receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets t v alpha X σ))
      theta)
    (hunb : ∀ᶠ t in 𝓝 theta,
      ∫ z, T z ∂(receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets t v alpha X σ) = t) :
    crlb M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ ≤
      ProbabilityTheory.variance T
        (receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ) := by
  simp only [receivedSignalLaw, crlb, fisherInfo]
  exact slepianBangs_cramerRao hσ
    (hasDerivAt_signalMeanVec M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X)
    hT_meas hT_lp hT_cont hunb

/-- **Theorem 1 Mean-Squared Error Cramér–Rao Inequality** (`ICASSP_2023.tex`, Section III): for
any measurable point-unbiased estimator $T$ at $\theta$ with unit mean derivative at $\theta$,
$\mathbb{E}_\theta[(T - \theta)^2] \ge \mathrm{CRLB}(\theta) = F_{\theta}^{-1}$. -/
theorem crlb_le_mse (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) {σ : ℝ} (hσ : 0 < σ)
    {T : (Fin N × Fin Nr → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 theta,
      MemLp T 2 (receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets t v alpha X σ))
    (hT_cont : ContinuousAt (fun t ↦
        ∫ z, T z ^ 2 ∂(receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets t v alpha X σ))
      theta)
    (hderiv : HasDerivAt (fun t ↦
        ∫ z, T z ∂(receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets t v alpha X σ))
      1 theta)
    (hunb : ∫ z, T z ∂(receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ) =
      theta) :
    crlb M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ ≤
      ∫ z, (T z - theta) ^ 2
        ∂(receivedSignalLaw M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ) := by
  simp only [receivedSignalLaw, crlb, fisherInfo]
  exact slepianBangs_cramerRao_mse hσ
    (hasDerivAt_signalMeanVec M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X)
    hT_meas hT_lp hT_cont hderiv hunb

end TheoremOne

/-! ### Remark 2 (LoS-Only Fisher Information) and Proposition 1 (Waveform UQP) -/

section RemarkTwoAndPropOne

/-- Derivative $\dot{\mathbf{H}}_{rtr}(\theta) = \frac{\partial \mathbf{H}_{rtr}}{\partial \theta}$
of the direct LoS channel matrix (Remark 2):
$$\dot{\mathbf{H}}_{rtr}(\theta) = \mathrm{j}\frac{2\pi d}{\lambda}\cos(\theta)
\left((\mathbf{d}' \odot \mathbf{a}_r(\theta))\mathbf{a}_t(\theta)^{\top} +
\mathbf{a}_r(\theta)(\mathbf{d}' \odot \mathbf{a}_t(\theta))^{\top}\right).$$ -/
noncomputable def losChannelDeriv (d lam : ℝ) (Nr Nt : ℕ) (theta : ℝ) :
    Matrix (Fin Nr) (Fin Nt) ℂ :=
  irsPhaseCoeff d lam theta •
    (Matrix.vecMulVec (fun i ↦ irsIndexVec Nr i * rxSteering d lam Nr theta i)
        (txSteering d lam Nt theta) +
      Matrix.vecMulVec (rxSteering d lam Nr theta)
        (fun j ↦ irsIndexVec Nt j * txSteering d lam Nt theta j))

/-- Definitional formula for `losChannelDeriv`. -/
theorem losChannelDeriv_def (d lam : ℝ) (Nr Nt : ℕ) (theta : ℝ) :
    losChannelDeriv d lam Nr Nt theta =
      irsPhaseCoeff d lam theta •
        (Matrix.vecMulVec (fun i ↦ irsIndexVec Nr i * rxSteering d lam Nr theta i)
            (txSteering d lam Nt theta) +
          Matrix.vecMulVec (rxSteering d lam Nr theta)
            (fun j ↦ irsIndexVec Nt j * txSteering d lam Nt theta j)) := by
  rfl

/-- Entrywise evaluation of `losChannelDeriv`. -/
@[simp, grind =]
theorem losChannelDeriv_apply (d lam : ℝ) (Nr Nt : ℕ) (theta : ℝ) (i : Fin Nr) (j : Fin Nt) :
    losChannelDeriv d lam Nr Nt theta i j =
      irsPhaseCoeff d lam theta *
        (irsIndexVec Nr i + irsIndexVec Nt j) *
        (rxSteering d lam Nr theta i * txSteering d lam Nt theta j) := by
  simp only [losChannelDeriv, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  ring

/-- Entrywise derivative of $t \mapsto \mathbf{H}_{rtr}(t)$ at $t = \theta$. -/
theorem hasDerivAt_losChannel (d lam : ℝ) (Nr Nt : ℕ) (theta : ℝ) (i : Fin Nr) (j : Fin Nt) :
    HasDerivAt (fun t ↦ losChannel d lam Nr Nt t i j)
      (losChannelDeriv d lam Nr Nt theta i j) theta := by
  have hi : HasDerivAt (fun t ↦ rxSteering d lam Nr t i)
      (irsSteeringDeriv d lam Nr theta i) theta := by
    simpa [add_zero, rxSteering_apply, irsSteering_apply] using
      hasDerivAt_irsSteering d lam Nr 0 theta i
  have hj : HasDerivAt (fun t ↦ txSteering d lam Nt t j)
      (irsSteeringDeriv d lam Nt theta j) theta := by
    simpa [add_zero, txSteering_apply, irsSteering_apply] using
      hasDerivAt_irsSteering d lam Nt 0 theta j
  have hfun : (fun t ↦ losChannel d lam Nr Nt t i j) =
      fun t ↦ rxSteering d lam Nr t i * txSteering d lam Nt t j := by
    ext t
    rw [losChannel_eq_vecMulVec, Matrix.vecMulVec_apply]
  rw [hfun]
  convert hi.mul hj using 1
  simp only [losChannelDeriv_apply, irsSteeringDeriv_apply, rxSteering_apply, txSteering_apply,
    irsSteering_apply]
  ring

/-- Direct line-of-sight received signal mean vector
$\boldsymbol{\mu}_{\mathrm{LoS}}(\theta) = \tilde{\mathbf{X}} (\alpha_{rtr} \mathrm{vec}
(\mathbf{H}_{rtr}(\theta)))$. -/
noncomputable def losSignalMeanVec (Nr Nt N : ℕ) (d lam : ℝ) (theta : ℝ) (alphaRtr : ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) : Fin N × Fin Nr → ℂ :=
  effectiveWaveformMat X Nr *ᵥ (alphaRtr • vecCol (losChannel d lam Nr Nt theta))

/-- Definitional formula for `losSignalMeanVec`. -/
theorem losSignalMeanVec_def (Nr Nt N : ℕ) (d lam : ℝ) (theta : ℝ) (alphaRtr : ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    losSignalMeanVec Nr Nt N d lam theta alphaRtr X =
      effectiveWaveformMat X Nr *ᵥ (alphaRtr • vecCol (losChannel d lam Nr Nt theta)) := by
  rfl

/-- Closed-form LoS Fisher information (Remark 2):
$$F_{\theta}^{\mathrm{LoS}} = \frac{2 |\alpha_{rtr}|^2}{\sigma^2}
\|\tilde{\mathbf{X}} \dot{\tilde{\mathbf{H}}}_{rtr}\|_2^2.$$ -/
noncomputable def fisherInfoLoS (Nr Nt N : ℕ) (d lam : ℝ) (theta : ℝ) (alphaRtr : ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) : ℝ :=
  (2 * ‖alphaRtr‖ ^ 2 / σ ^ 2) *
    ∑ q : Fin N × Fin Nr,
      ‖(effectiveWaveformMat X Nr *ᵥ vecCol (losChannelDeriv d lam Nr Nt theta)) q‖ ^ 2

/-- Definitional formula for `fisherInfoLoS`. -/
theorem fisherInfoLoS_def (Nr Nt N : ℕ) (d lam : ℝ) (theta : ℝ) (alphaRtr : ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    fisherInfoLoS Nr Nt N d lam theta alphaRtr X σ =
      (2 * ‖alphaRtr‖ ^ 2 / σ ^ 2) *
        ∑ q : Fin N × Fin Nr,
          ‖(effectiveWaveformMat X Nr *ᵥ vecCol (losChannelDeriv d lam Nr Nt theta)) q‖ ^ 2 := by
  rfl

/-- **Remark 2 (LoS-Only Fisher Information)**: in the absence of IRS platforms ($\sigma > 0$),
the measure-theoretic Fisher information of the LoS signal model equals `fisherInfoLoS`. -/
theorem fisherInfo_los_eq (Nr Nt N : ℕ) (d lam : ℝ) (theta : ℝ) (alphaRtr : ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) {σ : ℝ} (hσ : 0 < σ) :
    (InformationTheory.fisherInfo
        (fun t ↦ properComplexGaussianMeasure
          (losSignalMeanVec Nr Nt N d lam t alphaRtr X)
          ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N × Fin Nr) (Fin N × Fin Nr) ℂ))) theta).toReal =
      fisherInfoLoS Nr Nt N d lam theta alphaRtr X σ := by
  let muDeriv : Fin N × Fin Nr → ℂ :=
    alphaRtr • (effectiveWaveformMat X Nr *ᵥ vecCol (losChannelDeriv d lam Nr Nt theta))
  have hmu : ∀ q : Fin N × Fin Nr,
      HasDerivAt (fun t ↦ losSignalMeanVec Nr Nt N d lam t alphaRtr X q)
        (muDeriv q) theta := by
    intro q
    simp only [losSignalMeanVec, muDeriv, Matrix.mulVec, dotProduct, Pi.smul_apply,
      vecCol_apply, smul_eq_mul, Finset.mul_sum]
    convert HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦
      ((hasDerivAt_losChannel d lam Nr Nt theta p.2 p.1).const_mul alphaRtr).const_mul
        (effectiveWaveformMat X Nr q p) using 1
    · ext t
      simp
    · refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [slepianBangs_fisherInfo_eq hσ hmu, fisherInfoLoS, re_dotProduct_star_self_eq]
  have hterm : ∀ q : Fin N × Fin Nr, ‖muDeriv q‖ ^ 2 = ‖alphaRtr‖ ^ 2 *
      ‖(effectiveWaveformMat X Nr *ᵥ vecCol (losChannelDeriv d lam Nr Nt theta)) q‖ ^ 2 :=
    fun q ↦ by
      simp [muDeriv, mul_pow]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Scaled matrix factor $\mathbf{B} = \frac{\sqrt{2}}{\sigma} \mathrm{vec}_{N_r, N_t}^{-1}
(\dot{\tilde{\mathbf{H}}}\boldsymbol{\alpha}) \in \mathbb{C}^{N_r \times N_t}$ (Proposition 1). -/
noncomputable def waveformQuadFactor (M Nr Nt : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ : ℝ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  ((Real.sqrt 2 / σ : ℝ) : ℂ) •
    Matrix.unvecCol (channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v *ᵥ alpha)

/-- Definitional formula for `waveformQuadFactor`. -/
theorem waveformQuadFactor_def (M Nr Nt : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ : ℝ) :
    waveformQuadFactor M Nr Nt d lam dm Nm thetaRi offsets theta v alpha σ =
      ((Real.sqrt 2 / σ : ℝ) : ℂ) •
        Matrix.unvecCol
          (channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v *ᵥ alpha) := by
  rfl

/-- Hermitian positive-semidefinite waveform design matrix
$\mathbf{G}(\boldsymbol{\nu}) = (\mathbf{I}_N \otimes \mathbf{B})^{\mathrm{H}}
(\mathbf{I}_N \otimes \mathbf{B})$ (Proposition 1, Eq. 9). -/
noncomputable def waveformQuadMatrix (M Nr Nt : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm N : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ : ℝ) :
    Matrix (Fin N × Fin Nt) (Fin N × Fin Nt) ℂ :=
  let IB := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ)
    (waveformQuadFactor M Nr Nt d lam dm Nm thetaRi offsets theta v alpha σ)
  IBᴴ * IB

/-- Definitional formula for `waveformQuadMatrix`. -/
theorem waveformQuadMatrix_def (M Nr Nt : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm N : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ : ℝ) :
    waveformQuadMatrix M Nr Nt d lam dm Nm N thetaRi offsets theta v alpha σ =
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ)
          (waveformQuadFactor M Nr Nt d lam dm Nm thetaRi offsets theta v alpha σ))ᴴ *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ)
          (waveformQuadFactor M Nr Nt d lam dm Nm thetaRi offsets theta v alpha σ) := by
  rfl

/-- `waveformQuadMatrix` is Hermitian. -/
theorem isHermitian_waveformQuadMatrix (M Nr Nt : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm N : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ : ℝ) :
    (waveformQuadMatrix M Nr Nt d lam dm Nm N thetaRi offsets theta v alpha σ).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self _

/-- `waveformQuadMatrix` is Hermitian positive semidefinite. -/
theorem posSemidef_waveformQuadMatrix (M Nr Nt : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm N : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ : ℝ) :
    (waveformQuadMatrix M Nr Nt d lam dm Nm N thetaRi offsets theta v alpha σ).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- Unscaled Kronecker reshaping identity from the proof of Proposition 1 (`ICASSP_2023.tex`,
Section III):
$$(\mathbf{X}^{\top} \otimes \mathbf{I}_{N_r}) \dot{\tilde{\mathbf{H}}} \boldsymbol{\alpha} =
\left(\mathbf{I}_N \otimes \mathrm{vec}_{N_r, N_t}^{-1}(\dot{\tilde{\mathbf{H}}}
\boldsymbol{\alpha})\right) \mathrm{vec}(\mathbf{X}).$$ -/
theorem signalMeanVecDeriv_eq_kronecker_mulVec (M Nr Nt N : ℕ)
    (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    let B₀ : Matrix (Fin Nr) (Fin Nt) ℂ :=
      Matrix.unvecCol (channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v *ᵥ alpha)
    signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ) B₀ *ᵥ vecCol X := by
  intro B₀
  have hB₀ : vecCol B₀ =
      channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v *ᵥ alpha :=
    vecCol_unvecCol _
  rw [signalMeanVecDeriv, effectiveWaveformMat_def, ← hB₀,
    transpose_kronecker_one_mulVec_vecCol, kronecker_one_mulVec_vecCol]

/-- Core Kronecker reshaping identity from Proposition 1:
$$\frac{\sqrt{2}}{\sigma} (\mathbf{X}^{\top} \otimes \mathbf{I}_{N_r})
\dot{\tilde{\mathbf{H}}} \boldsymbol{\alpha} =
(\mathbf{I}_N \otimes \mathbf{B}) \mathrm{vec}(\mathbf{X}).$$ -/
theorem smul_signalMeanVecDeriv_eq_kronecker_mulVec (M Nr Nt N : ℕ)
    (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    ((Real.sqrt 2 / σ : ℝ) : ℂ) •
        signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ)
        (waveformQuadFactor M Nr Nt d lam dm Nm thetaRi offsets theta v alpha σ) *ᵥ
          vecCol X := by
  let B₀ : Matrix (Fin Nr) (Fin Nt) ℂ :=
    Matrix.unvecCol (channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v *ᵥ alpha)
  have h1 : signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X =
      vecCol (B₀ * X) := by
    rw [signalMeanVecDeriv_eq_kronecker_mulVec, kronecker_one_mulVec_vecCol]
  have h2 : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ)
      (waveformQuadFactor M Nr Nt d lam dm Nm thetaRi offsets theta v alpha σ) *ᵥ vecCol X =
      vecCol (waveformQuadFactor M Nr Nt d lam dm Nm thetaRi offsets theta v alpha σ * X) :=
    kronecker_one_mulVec_vecCol _ X
  rw [h1, h2, waveformQuadFactor, Matrix.smul_mul, vecCol_smul]

/-- Unscaled Algorithm 1 quadratic matrix identity (`ICASSP_2023.tex`, Section IV, Algorithm 1):
$$\mathbf{G}(\boldsymbol{\nu}) = \frac{2}{\sigma^2} (\mathbf{I}_N \otimes \mathbf{B}_0)^{\mathrm{H}}
(\mathbf{I}_N \otimes \mathbf{B}_0), \quad \mathbf{B}_0 = \mathrm{vec}_{N_r, N_t}^{-1}
(\dot{\tilde{\mathbf{H}}}\boldsymbol{\alpha}).$$ -/
theorem waveformQuadMatrix_eq_smul_unscaled (M Nr Nt : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm N : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ : ℝ) :
    let B₀ : Matrix (Fin Nr) (Fin Nt) ℂ :=
      Matrix.unvecCol (channelStackDerivMat M Nr Nt Nm d lam dm thetaRi offsets theta v *ᵥ alpha)
    let IB₀ := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ) B₀
    waveformQuadMatrix M Nr Nt d lam dm Nm N thetaRi offsets theta v alpha σ =
      ((2 / σ ^ 2 : ℝ) : ℂ) • (IB₀ᴴ * IB₀) := by
  intro B₀ IB₀
  let c : ℝ := Real.sqrt 2 / σ
  have hkron : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ)
      (waveformQuadFactor M Nr Nt d lam dm Nm thetaRi offsets theta v alpha σ) =
      (c : ℂ) • IB₀ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [waveformQuadFactor, Matrix.kroneckerMap_apply, IB₀, B₀, c, mul_left_comm]
  rw [waveformQuadMatrix_def, hkron, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  congr 1
  simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]

/-- **Proposition 1 (`Neg_prop1`, Eq. 9)**: the DoA Fisher information $F_{\theta}$ is a convex
homogeneous quadratic form in the vectorized transmit waveform $\mathrm{vec}(\mathbf{X})$:
$$F_{\theta}(\mathbf{X}) = \mathrm{Re}\!\left(\mathrm{vec}(\mathbf{X})^{\mathrm{H}}
(\mathbf{I}_N \otimes \mathbf{B})^{\mathrm{H}} (\mathbf{I}_N \otimes \mathbf{B})
\mathrm{vec}(\mathbf{X})\right).$$ -/
theorem fisherInfo_eq_waveformQuad (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    fisherInfo M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ =
      Complex.re (star (vecCol X) ⬝ᵥ
        (waveformQuadMatrix M Nr Nt d lam dm Nm N thetaRi offsets theta v alpha σ *ᵥ
          vecCol X)) := by
  let IB := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ)
    (waveformQuadFactor M Nr Nt d lam dm Nm thetaRi offsets theta v alpha σ)
  let c : ℝ := Real.sqrt 2 / σ
  have hc2 : c ^ 2 = 2 / σ ^ 2 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hquad : star (vecCol X) ⬝ᵥ ((IBᴴ * IB) *ᵥ vecCol X) =
      star ((c : ℂ) •
          signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X) ⬝ᵥ
        ((c : ℂ) •
          signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      ← smul_signalMeanVecDeriv_eq_kronecker_mulVec]
  rw [waveformQuadMatrix]
  change fisherInfo M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ =
    Complex.re (star (vecCol X) ⬝ᵥ ((IBᴴ * IB) *ᵥ vecCol X))
  rw [hquad, fisherInfo, re_dotProduct_star_self_eq, re_dotProduct_star_self_eq]
  have hterm : ∀ q : Fin N × Fin Nr,
      ‖((c : ℂ) • signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X) q‖ ^ 2 =
        c ^ 2 * ‖signalMeanVecDeriv M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X q‖ ^ 2 :=
    fun q ↦ by
      simp [Complex.norm_real, Real.norm_eq_abs, mul_pow]
  simp_rw [hterm, ← Finset.mul_sum, hc2]

/-- Complex-valued Proposition 1 identity without taking `.re` (valid since `waveformQuadMatrix`
is Hermitian positive semidefinite). -/
theorem fisherInfo_complex_eq_waveformQuad (M Nr Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    let G := waveformQuadMatrix M Nr Nt d lam dm Nm N thetaRi offsets theta v alpha σ
    (fisherInfo M Nr Nt N d lam dm Nm thetaRi offsets theta v alpha X σ : ℂ) =
      star (vecCol X) ⬝ᵥ (G *ᵥ vecCol X) := by
  intro G
  have hnonneg : 0 ≤ star (vecCol X) ⬝ᵥ (G *ᵥ vecCol X) :=
    (posSemidef_waveformQuadMatrix M Nr Nt d lam dm Nm N thetaRi offsets theta v alpha
      σ).dotProduct_mulVec_nonneg (vecCol X)
  have him : (star (vecCol X) ⬝ᵥ (G *ᵥ vecCol X)).im = 0 :=
    (Complex.nonneg_iff.mp hnonneg).2.symm
  rw [fisherInfo_eq_waveformQuad]
  exact Complex.ext rfl (by simp [him])

end RemarkTwoAndPropOne

/-! ### Erratum #1 Counterexample (Literal Eq. 7) -/

section ErratumOne

/-- Literal channel derivative expression from `arXiv:2210.14458v3` (`ICASSP_2023.tex`, Theorem 1),
where the angular rate factor is written with $\cos(\theta_m)$ in place of
$\cos(\theta + \theta_m)$. -/
noncomputable def literalIrsChannelDeriv (d dm lam : ℝ) (Nr Nt Nm : ℕ)
    (thetaRi offset theta : ℝ) (vm : Fin Nm → ℂ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  irsPhaseCoeff dm lam offset •
    (irsRxChannel d dm lam Nr Nm thetaRi * phaseShiftDiag vm *
      (Matrix.vecMulVec (irsSteering dm lam Nm (theta + offset))
          (fun k ↦ irsIndexVec Nm k * irsSteering dm lam Nm (theta + offset) k) +
        Matrix.vecMulVec (fun k ↦ irsIndexVec Nm k * irsSteering dm lam Nm (theta + offset) k)
          (irsSteering dm lam Nm (theta + offset))) *
      phaseShiftDiag vm * txIrsChannel d dm lam Nm Nt thetaRi)

/-- Definitional formula for `literalIrsChannelDeriv`. -/
theorem literalIrsChannelDeriv_def (d dm lam : ℝ) (Nr Nt Nm : ℕ)
    (thetaRi offset theta : ℝ) (vm : Fin Nm → ℂ) :
    literalIrsChannelDeriv d dm lam Nr Nt Nm thetaRi offset theta vm =
      irsPhaseCoeff dm lam offset •
        (irsRxChannel d dm lam Nr Nm thetaRi * phaseShiftDiag vm *
          (Matrix.vecMulVec (irsSteering dm lam Nm (theta + offset))
              (fun k ↦ irsIndexVec Nm k * irsSteering dm lam Nm (theta + offset) k) +
            Matrix.vecMulVec (fun k ↦ irsIndexVec Nm k * irsSteering dm lam Nm (theta + offset) k)
              (irsSteering dm lam Nm (theta + offset))) *
          phaseShiftDiag vm * txIrsChannel d dm lam Nm Nt thetaRi) := by
  rfl

private theorem literalIrsChannelDeriv_apply (d dm lam : ℝ) (Nr Nt Nm : ℕ)
    (thetaRi offset theta : ℝ) (vm : Fin Nm → ℂ) (i : Fin Nr) (j : Fin Nt) :
    literalIrsChannelDeriv d dm lam Nr Nt Nm thetaRi offset theta vm i j =
      irsPhaseCoeff dm lam offset *
        (2 * irsScalarFactor dm lam Nm thetaRi (theta + offset) vm *
          ∑ k : Fin Nm, vm k * irsSteering dm lam Nm thetaRi k *
            (irsIndexVec Nm k * irsSteering dm lam Nm (theta + offset) k)) *
        (rxSteering d lam Nr thetaRi i * txSteering d lam Nt thetaRi j) := by
  simp only [literalIrsChannelDeriv, Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply,
    irsRxChannel_apply, phaseShiftDiag_apply, Matrix.vecMulVec_apply, txIrsChannel_apply,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    irsScalarFactor_def]
  rw [show ∀ a b : ℂ, 2 * a * b = a * b + b * a from fun a b ↦ by ring]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Theorem 1 Literal Counterexample**: in `arXiv:2210.14458v3` (`ICASSP_2023.tex`, Theorem 1),
replacing $b_m(\theta) = \mathrm{j}\frac{2\pi d_m}{\lambda}\cos(\theta + \theta_m)$ by
$\mathrm{j}\frac{2\pi d_m}{\lambda}\cos(\theta_m)$ makes the formula diverge from the true
measure-theoretic Fisher information even on a standard single-IRS ($M=1$), two-antenna
($N_r=N_t=2$), two-pulse ($N=2$), two-element ($N_m=2$) radar with positive physical parameters
and unit unimodular waveform and phase shifts. -/
theorem theorem1_literal_counterexample :
    let d : ℝ := 1
    let dm : Fin 1 → ℝ := fun _ ↦ 1
    let lam : ℝ := 2 * Real.pi
    let thetaRi : Fin 1 → ℝ := fun _ ↦ 0
    let offsets : Fin 1 → ℝ := fun _ ↦ 0
    let theta : ℝ := Real.pi / 2
    let v : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 1
    let alpha : Fin 1 → ℂ := fun _ ↦ 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
    let σ : ℝ := 1
    let HdotLit : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ := Matrix.of fun p m ↦
      vecCol (literalIrsChannelDeriv d (dm m) lam 2 2 2 (thetaRi m) (offsets m) theta (v m)) p
    let litFisher : ℝ := (2 / σ ^ 2) * Complex.re
      (star (effectiveWaveformMat X 2 *ᵥ (HdotLit *ᵥ alpha)) ⬝ᵥ
        (effectiveWaveformMat X 2 *ᵥ (HdotLit *ᵥ alpha)))
    0 < d ∧ (∀ m, 0 < dm m) ∧ 0 < lam ∧ 0 < σ ∧
      (∀ m, v m ∈ unimodularVec 2) ∧ X ∈ unimodularMat 2 2 ∧
      (InformationTheory.fisherInfo
          (fun t ↦ receivedSignalLaw 1 2 2 2 d lam dm 2 thetaRi offsets t v alpha X σ)
          theta).toReal = 0 ∧
      0 < litFisher := by
  intro d dm lam thetaRi offsets theta v alpha X σ HdotLit litFisher
  refine ⟨by norm_num, fun _ ↦ by norm_num, by positivity, by norm_num,
    fun _ ↦ by simp [v], by rw [mem_unimodularMat_iff]; simp [X], ?_, ?_⟩
  · rw [fisherInfo_eq_measureFisherInfo 1 2 2 2 d lam dm 2 thetaRi offsets theta v alpha X
      (by norm_num : (0 : ℝ) < σ), fisherInfo]
    have hcoeff0 : irsPhaseCoeff (dm 0) lam (theta + offsets 0) = 0 := by
      simp [dm, lam, theta, offsets, irsPhaseCoeff, Real.cos_pi_div_two]
    have hderiv0 : signalMeanVecDeriv 1 2 2 2 d lam dm 2 thetaRi offsets theta v alpha X = 0 := by
      ext q
      simp only [signalMeanVecDeriv, Matrix.mulVec, dotProduct, channelStackDerivMat_apply,
        vecCol_apply, irsChannelDeriv, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, hcoeff0, zero_smul, Matrix.zero_apply]
      simp
    simp [hderiv0]
  · let u : Fin 2 × Fin 2 → ℂ := effectiveWaveformMat X 2 *ᵥ (HdotLit *ᵥ alpha)
    have hlit_entry : ∀ j : Fin 2,
        literalIrsChannelDeriv d (dm 0) lam 2 2 2 (thetaRi 0) (offsets 0) theta (v 0) 0 j =
          2 * Complex.I * Complex.exp Complex.I * (1 + Complex.exp Complex.I) := by
      intro j
      rw [literalIrsChannelDeriv_apply]
      simp [irsPhaseCoeff_apply, irsScalarFactor_def, rxSteering_apply, txSteering_apply,
        irsSteering_apply, irsIndexVec_apply, dm, lam, thetaRi, offsets, theta, d, v]
      ring
    have hu00 : u (0, 0) =
        4 * Complex.I * Complex.exp Complex.I * (1 + Complex.exp Complex.I) := by
      dsimp only [u]
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [effectiveWaveformMat_apply]
      simp [HdotLit, alpha, X, Matrix.mulVec, dotProduct, hlit_entry]
      ring
    have hre_pos : 0 < (1 + Complex.exp Complex.I).re := by
      have h1 : (Complex.exp Complex.I).re = Real.cos 1 := by
        simpa [mul_comm] using Complex.exp_ofReal_mul_I_re 1
      have hcos : 0 < Real.cos 1 :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      simp [h1]
      linarith
    have hne : u (0, 0) ≠ 0 := by
      rw [hu00]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Complex.exp_ne_zero _)) ?_
      intro h0
      rw [h0, Complex.zero_re] at hre_pos
      exact lt_irrefl 0 hre_pos
    have hnorm_pos : 0 < ‖u (0, 0)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hle_sum : ‖u (0, 0)‖ ^ 2 ≤ ∑ q : Fin 2 × Fin 2, ‖u q‖ ^ 2 :=
      Finset.single_le_sum (f := fun q ↦ ‖u q‖ ^ 2) (fun q _ ↦ sq_nonneg _)
        (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2))
    have hlit_eq : litFisher = 2 * ∑ q : Fin 2 × Fin 2, ‖u q‖ ^ 2 := by
      change (2 / σ ^ 2) * (star u ⬝ᵥ u).re = 2 * ∑ q : Fin 2 × Fin 2, ‖u q‖ ^ 2
      rw [re_dotProduct_star_self_eq]
      simp [σ]
    linarith

end ErratumOne

end Papers.arxiv_2210_14458
