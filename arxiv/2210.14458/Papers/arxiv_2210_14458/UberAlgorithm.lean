module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, and Mojtaba Soltanalian, "Joint Waveform and
Passive Beamformer Design in Multi-IRS-Aided Radar", arXiv:2210.14458 (v3),
https://arxiv.org/abs/2210.14458. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_14458.UnimodularQuadratic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# UBeR Alternating Waveform and Passive Beamforming Algorithm

This module formalizes Section IV (Eq. 15 `eq:UQP_it2`, Algorithm 1 `algorithm_1`: *Unimodular
waveform and beamforming design for multi-IRS radar*, UBeR) and a Section V intended-domain
non-vacuity witness of `arXiv:2210.14458v3` (*Joint Waveform and Passive Beamformer Design in
Multi-IRS-Aided Radar*, `ICASSP_2023.tex`):

- Unimodular waveform PMLI step `waveformPmliStep` (Eq. 15, `eq:UQP_it2`) using `Matrix.unvecCol`,
  positive-scaling invariance (`waveformPmliStep_eq_unscaled`, linking Eq. 15 to Algorithm 1),
  unimodularity, and Fisher information ascent `fisherInfo_le_waveformPmliStep`.
- Both inner IRS beamforming updates from Section IV on $\mathcal{P}_2$ (Eq. 20, `neg13`):
  1. The projected PMLI update `beamformerProjectedStep` (Algorithm 1, `neg170` / `neg160`), proving
     unimodularity, global linear optimality `beamformerProjectedStep_linear_optimal`, and penalized
     objective descent `penalizedBiQuadObj_le_beamformerProjectedStep` (Eq. 19, `neg11`).
  2. The gauge-normalized full augmented PMLI update `beamformerAugPmliStep`, proving unimodularity
     and monotonic descent `penalizedBiQuadObj_le_beamformerAugPmliStep` of Eq. (19).
  3. The canonical spectral-loading step `beamformerCanonicalStep` using `beamformerMaxEig` and
     `beamformerPenaltyMaxEig`, proving monotonic ascent of the penalized bi-quadratic surrogate
     $g(\boldsymbol{\nu}_j, \boldsymbol{\nu}_i) -
     \eta\|\boldsymbol{\nu}_i - \boldsymbol{\nu}_j\|_2^2$
     (`biQuadObj_sub_penalty_le_beamformerCanonicalStep`).
- Complete cyclic UBeR algorithm `uberAlgorithm` (`uberInnerLoop`, `uberOuterStep`), proving
  unimodularity of all iterates (`uberAlgorithm_mem_unimodular`), inner surrogate monotonicity for
  all $\Gamma_2$ (`uberInnerLoop_surrogate_monotone`, `uberInnerLoop_from_diag_le`), and
  outer-step Fisher information ascent and CRLB decrease
  (`jointDesignObj_le_uberOuterStep_waveform`, `crlb_uberOuterStep_waveform_le`).
- Concrete $M = 3$ multi-IRS radar witness `section5_multiIrs_radar_nonvacuous` verifying joint
  satisfiability of all physical, statistical, unimodularity, and algorithmic hypotheses.

## Main declarations

- `Papers.arxiv_2210_14458.waveformPmliStep`,
  `Papers.arxiv_2210_14458.waveformPmliStep_eq_unscaled`,
  `Papers.arxiv_2210_14458.fisherInfo_le_waveformPmliStep`: waveform PMLI update (Eq. 15).
- `Papers.arxiv_2210_14458.beamformerProjectedStep`,
  `Papers.arxiv_2210_14458.beamformerProjectedStep_linear_optimal`,
  `Papers.arxiv_2210_14458.beamformerCanonicalStep`,
  `Papers.arxiv_2210_14458.biQuadObj_sub_penalty_le_beamformerCanonicalStep`: projected inner
  step.
- `Papers.arxiv_2210_14458.beamformerAugPmliStep`,
  `Papers.arxiv_2210_14458.penalizedBiQuadObj_le_beamformerAugPmliStep`: augmented PMLI descent.
- `Papers.arxiv_2210_14458.uberInnerLoop`, `Papers.arxiv_2210_14458.uberOuterStep`,
  `Papers.arxiv_2210_14458.uberAlgorithm`,
  `Papers.arxiv_2210_14458.uberInnerLoop_surrogate_monotone`,
  `Papers.arxiv_2210_14458.uberAlgorithm_mem_unimodular`: UBeR algorithm (Algorithm 1).
- `Papers.arxiv_2210_14458.section5_multiIrs_radar_nonvacuous`: intended-domain witness.

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2210.14458v3`):
  - Section IV, Eq. (15) (`eq:UQP_it2`) and Algorithm 1: `waveformPmliStep`,
    `phaseAlignVec_smul_pos`, `waveformPmliStep_eq_unscaled`, `waveformPmliStep_mem_unimodularMat`,
    `fisherInfo_le_waveformPmliStep`, `fisherInfo_le_waveformPmliStep_of_nonneg`.
  - Section IV, Algorithm 1 (`algorithm_1`): `beamformerProjectedStep`,
    `beamformerProjectedStep_mem_unimodular`, `beamformerProjectedStep_linear_optimal`,
    `penalizedBiQuadObj_le_beamformerProjectedStep`, `beamformerAugPmliStep`,
    `penalizedBiQuadObj_le_beamformerAugPmliStep`, `beamformerCanonicalStep`,
    `biQuadObj_sub_penalty_le_beamformerCanonicalStep`, `uberInnerLoop`,
    `uberInnerLoop_surrogate_monotone`, `uberInnerLoop_from_diag_le`, `uberOuterStep`,
    `uberAlgorithm`, `uberAlgorithm_mem_unimodular`, `jointDesignObj_le_uberOuterStep_waveform`,
    `crlb_uberOuterStep_waveform_le`.
  - Section V, Simulation results setup: `section5_multiIrs_radar_nonvacuous`.
-/

public section

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2210_14458

/-! ### Matrix Unvectorization and Waveform PMLI Update (Eq. 17) -/

section WaveformPMLI

/-- Unvectorized matrix unimodularity equivalence:
$\mathrm{vec}_{N_r, N}^{-1}(\mathbf{v}) \in \Omega^{N_r \times N} \iff
\forall k,\, \|\mathbf{v}_k\| = 1$. -/
theorem unvecCol_mem_unimodularMat_iff {Nr N : ℕ} (v : Fin N × Fin Nr → ℂ) :
    Matrix.unvecCol v ∈ unimodularMat Nr N ↔ ∀ idx, ‖v idx‖ = 1 := by
  simp only [mem_unimodularMat_iff, Matrix.unvecCol_apply, Prod.forall]
  exact ⟨fun h j i ↦ h i j, fun h i j ↦ h j i⟩

/-- One PMLI update for the unimodular waveform $\mathbf{X} \in \Omega^{N_t \times N}$
(Eq. 17, `eq:UQP_it2`):
$$\mathbf{X}^{(t+1)} = \mathrm{vec}_{N_t, N}^{-1}\!\left(
e^{\mathrm{j}\arg\left((\mathbf{G}(\boldsymbol{\nu}) + \lambda_m \mathbf{I})
\mathrm{vec}(\mathbf{X}^{(t)})\right)}\right).$$ -/
noncomputable def waveformPmliStep (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ lamMin : ℝ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) : Matrix (Fin Nt) (Fin N) ℂ :=
  let G := diagLoadPosSemidef
    (waveformQuadMatrix M Nt Nt d lam dm Nm N thetaRi offsets theta (beamformerBlock nu)
      alpha σ) lamMin
  Matrix.unvecCol (pmliStep G (Matrix.vecCol X))

/-- Definitional formula for `waveformPmliStep`. -/
theorem waveformPmliStep_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ lamMin : ℝ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    waveformPmliStep M Nt N d lam dm Nm thetaRi offsets theta nu alpha σ lamMin X =
      Matrix.unvecCol (pmliStep (diagLoadPosSemidef
        (waveformQuadMatrix M Nt Nt d lam dm Nm N thetaRi offsets theta (beamformerBlock nu)
          alpha σ) lamMin) (Matrix.vecCol X)) := by
  rfl

/-- Positive real scaling leaves the phase-alignment vector invariant:
$e^{\mathrm{j}\arg(c\mathbf{w})} = e^{\mathrm{j}\arg(\mathbf{w})}$ for $c > 0$. -/
theorem phaseAlignVec_smul_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (w : ι → ℂ) :
    phaseAlignVec ((c : ℂ) • w) = phaseAlignVec w := by
  ext i
  simp only [phaseAlignVec_apply, Pi.smul_apply, smul_eq_mul, Complex.arg_real_mul _ hc]

/-- Equivalence between Eq. (15) (`waveformPmliStep`) at $\lambda_m = 0$ and the unscaled
Algorithm 1 waveform step (`ICASSP_2023.tex`, Algorithm 1): because $\mathbf{G}(\boldsymbol{\nu}) =
\frac{2}{\sigma^2}(\mathbf{I}_N \otimes \mathbf{B}_0)^{\mathrm{H}}
(\mathbf{I}_N \otimes \mathbf{B}_0)$ with $\frac{2}{\sigma^2} > 0$ for $\sigma > 0$,
scaling by $\frac{2}{\sigma^2}$ leaves the PMLI phase unchanged. -/
theorem waveformPmliStep_eq_unscaled (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ) {σ : ℝ} (hσ : 0 < σ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    let B₀ : Matrix (Fin Nt) (Fin Nt) ℂ :=
      Matrix.unvecCol (channelStackDerivMat M Nt Nt Nm d lam dm thetaRi offsets theta
        (beamformerBlock nu) *ᵥ alpha)
    let Gtilde := (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ) B₀)ᴴ *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℂ) B₀
    waveformPmliStep M Nt N d lam dm Nm thetaRi offsets theta nu alpha σ 0 X =
      Matrix.unvecCol (pmliStep Gtilde (Matrix.vecCol X)) := by
  intro B₀ Gtilde
  have hdiag : diagLoadPosSemidef (waveformQuadMatrix M Nt Nt d lam dm Nm N thetaRi offsets theta
      (beamformerBlock nu) alpha σ) 0 =
      ((2 / σ ^ 2 : ℝ) : ℂ) • Gtilde := by
    rw [diagLoadPosSemidef_def, Complex.ofReal_zero, zero_smul, add_zero]
    exact waveformQuadMatrix_eq_smul_unscaled M Nt Nt d lam dm Nm N thetaRi offsets theta
      (beamformerBlock nu) alpha σ
  rw [waveformPmliStep_def, hdiag, pmliStep_def, pmliStep_def, Matrix.smul_mulVec]
  exact congrArg Matrix.unvecCol (phaseAlignVec_smul_pos (by positivity) _)

/-- The waveform PMLI update always produces a unimodular matrix in $\Omega^{N_t \times N}$. -/
theorem waveformPmliStep_mem_unimodularMat (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ lamMin : ℝ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    waveformPmliStep M Nt N d lam dm Nm thetaRi offsets theta nu alpha σ lamMin X ∈
      unimodularMat Nt N := by
  rw [waveformPmliStep, unvecCol_mem_unimodularMat_iff]
  exact norm_pmliStep _ (Matrix.vecCol X)

/-- Monotonicity of DoA Fisher information under the waveform PMLI update (Eq. 17) with
arbitrary diagonal loading $\lambda_m \ge -\lambda_{\min}(\mathbf{G})$ (including
$\lambda_m = 0$, as $\mathbf{G}$ is already positive semidefinite):
$$F_{\theta}(\boldsymbol{\nu}, \mathbf{X}) \le
F_{\theta}(\boldsymbol{\nu}, \mathbf{X}_{\mathrm{next}}).$$ -/
theorem fisherInfo_le_waveformPmliStep {M Nt N : ℕ} (hNt : 0 < Nt) (hN : 0 < N)
    (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ lamMin : ℝ)
    {X : Matrix (Fin Nt) (Fin N) ℂ} (hX : X ∈ unimodularMat Nt N)
    (hlam : -@Matrix.IsHermitian.minEigenvalue _ _ _ _ _
        (Nonempty.intro (⟨0, hN⟩, ⟨0, hNt⟩)) _
        (posSemidef_waveformQuadMatrix M Nt Nt d lam dm Nm N thetaRi offsets theta
          (beamformerBlock nu) alpha σ).isHermitian ≤ lamMin) :
    jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X nu ≤
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ
        (waveformPmliStep M Nt N d lam dm Nm thetaRi offsets theta nu alpha σ lamMin X) nu := by
  let _ : Nonempty (Fin N × Fin Nt) := Nonempty.intro (⟨0, hN⟩, ⟨0, hNt⟩)
  set G₀ := waveformQuadMatrix M Nt Nt d lam dm Nm N thetaRi offsets theta
    (beamformerBlock nu) alpha σ
  set G := diagLoadPosSemidef G₀ lamMin
  have hG : G.PosSemidef := posSemidef_diagLoadPosSemidef _ hlam
  have hvecX : ∀ idx : Fin N × Fin Nt, ‖Matrix.vecCol X idx‖ = 1 :=
    fun ⟨j, i⟩ ↦ (mem_unimodularMat_iff.mp hX) i j
  have hstep := uqpObj_le_uqpObj_pmliStep hG hvecX
  have hmono : uqpObj G (Matrix.vecCol X) ≤ uqpObj G (pmliStep G (Matrix.vecCol X)) :=
    hstep.1.trans hstep.2
  have hnext_unimod : ∀ idx : Fin N × Fin Nt, ‖pmliStep G (Matrix.vecCol X) idx‖ = 1 :=
    norm_pmliStep G (Matrix.vecCol X)
  rw [uqpObj_diagLoadPosSemidef G₀ lamMin hvecX,
    uqpObj_diagLoadPosSemidef G₀ lamMin hnext_unimod] at hmono
  have hF₁ : uqpObj G₀ (Matrix.vecCol X) =
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X nu := by
    rw [uqpObj_def, jointDesignObj_def, ← fisherInfo_eq_waveformQuad]
  have hF₂ : uqpObj G₀ (pmliStep G (Matrix.vecCol X)) =
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ
        (waveformPmliStep M Nt N d lam dm Nm thetaRi offsets theta nu alpha σ lamMin X) nu := by
    rw [waveformPmliStep]
    change uqpObj G₀ (pmliStep G (Matrix.vecCol X)) =
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ
        (Matrix.unvecCol (pmliStep G (Matrix.vecCol X))) nu
    rw [uqpObj_def, jointDesignObj_def, fisherInfo_eq_waveformQuad, Matrix.vecCol_unvecCol]
  linarith

/-- Nonnegative diagonal loading ($\lambda_m \ge 0$, in particular $\lambda_m = 0$) always
satisfies the spectral loading condition $\lambda_m \ge -\lambda_{\min}(\mathbf{G})$ because
$\mathbf{G} = (\mathbf{I}_N \otimes \mathbf{B})^{\mathrm{H}}(\mathbf{I}_N \otimes \mathbf{B})$
is positive semidefinite. -/
theorem fisherInfo_le_waveformPmliStep_of_nonneg {M Nt N : ℕ} (hNt : 0 < Nt) (hN : 0 < N)
    (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ) (σ : ℝ)
    {lamMin : ℝ} (hlam : 0 ≤ lamMin)
    {X : Matrix (Fin Nt) (Fin N) ℂ} (hX : X ∈ unimodularMat Nt N) :
    jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X nu ≤
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ
        (waveformPmliStep M Nt N d lam dm Nm thetaRi offsets theta nu alpha σ lamMin X) nu := by
  let _ : Nonempty (Fin N × Fin Nt) := Nonempty.intro (⟨0, hN⟩, ⟨0, hNt⟩)
  have hmin : 0 ≤ (posSemidef_waveformQuadMatrix M Nt Nt d lam dm Nm N thetaRi offsets theta
      (beamformerBlock nu) alpha σ).isHermitian.minEigenvalue :=
    (posSemidef_waveformQuadMatrix M Nt Nt d lam dm Nm N thetaRi offsets theta
      (beamformerBlock nu) alpha σ).isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp
      (posSemidef_waveformQuadMatrix M Nt Nt d lam dm Nm N thetaRi offsets theta
        (beamformerBlock nu) alpha σ)
  exact fisherInfo_le_waveformPmliStep hNt hN d lam dm Nm thetaRi offsets theta nu alpha σ
    lamMin hX (by linarith)

end WaveformPMLI

/-! ### Inner Beamforming Updates (Algorithm 1 Projected Step & Augmented PMLI Step) -/

section BeamformerUpdates

/-- Projected PMLI inner step from Algorithm 1 (`ICASSP_2023.tex`, `neg170` / `neg160`):
$$\boldsymbol{\nu}_{\mathrm{next}} = e^{\mathrm{j}\arg\left(
\begin{bmatrix}\mathbf{I}_{M N_m} & \mathbf{0}_{M N_m}\end{bmatrix}
\hat{\mathbf{E}}(\boldsymbol{\nu}_i, \mathbf{X}) \bar{\boldsymbol{\nu}}_j\right)}.$$ -/
noncomputable def beamformerProjectedStep (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) : Fin M × Fin Nm → ℂ :=
  let Ehat := beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
    lamHat η nuᵢ
  phaseAlignVec (fun idx ↦ (Ehat *ᵥ augmentBeamformer nuⱼ) (Sum.inl idx))

/-- Definitional formula for `beamformerProjectedStep`. -/
theorem beamformerProjectedStep_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) :
    beamformerProjectedStep M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
        nuᵢ nuⱼ =
      phaseAlignVec (fun idx ↦
        (beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η nuᵢ
          *ᵥ augmentBeamformer nuⱼ) (Sum.inl idx)) := by
  rfl

/-- `beamformerProjectedStep` always yields a unimodular vector in $\Omega^{M \times N_m}$. -/
theorem beamformerProjectedStep_mem_unimodular (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) :
    beamformerProjectedStep M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
      nuᵢ nuⱼ ∈ unimodularBeamformer M Nm := by
  rw [beamformerProjectedStep, mem_unimodularBeamformer]
  exact fun idx ↦ norm_phaseAlignVec _ idx

/-- Global linear surrogate optimality of the Algorithm 1 projected update: among all unimodular
vectors $\mathbf{u} \in \Omega^{M \times N_m}$, $\boldsymbol{\nu}_{\mathrm{next}} =
\mathrm{beamformerProjectedStep}(\boldsymbol{\nu}_i, \boldsymbol{\nu}_j)$ globally maximizes
$\mathrm{Re}(\bar{\mathbf{u}}^{\mathrm{H}} \hat{\mathbf{E}}(\boldsymbol{\nu}_i)
\bar{\boldsymbol{\nu}}_j)$. -/
theorem beamformerProjectedStep_linear_optimal (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ u : Fin M × Fin Nm → ℂ) (hu : u ∈ unimodularBeamformer M Nm) :
    let Ehat := beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
      lamHat η nuᵢ
    let nuNext := beamformerProjectedStep M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
      lamMax lamHat η nuᵢ nuⱼ
    Complex.re (star (augmentBeamformer u) ⬝ᵥ (Ehat *ᵥ augmentBeamformer nuⱼ)) ≤
      Complex.re (star (augmentBeamformer nuNext) ⬝ᵥ (Ehat *ᵥ augmentBeamformer nuⱼ)) := by
  intro Ehat nuNext
  let w : Fin M × Fin Nm → ℂ := fun idx ↦ (Ehat *ᵥ augmentBeamformer nuⱼ) (Sum.inl idx)
  have hsplit : ∀ v : Fin M × Fin Nm → ℂ,
      Complex.re (star (augmentBeamformer v) ⬝ᵥ (Ehat *ᵥ augmentBeamformer nuⱼ)) =
        Complex.re (star v ⬝ᵥ w) +
          Complex.re ((Ehat *ᵥ augmentBeamformer nuⱼ) (Sum.inr ())) := by
    intro v
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
      Pi.star_apply, augmentBeamformer_inl, augmentBeamformer_inr, star_one, one_mul,
      Complex.add_re, w]
  rw [hsplit u, hsplit nuNext]
  have hopt : Complex.re (star u ⬝ᵥ w) ≤ Complex.re (star nuNext ⬝ᵥ w) :=
    re_dotProduct_star_le_phaseAlignVec w u (mem_unimodularBeamformer.mp hu)
  linarith

/-- Monotonic descent of the penalized bi-quadratic objective Eq. (19) (`neg11`) under the
Algorithm 1 projected step `beamformerProjectedStep` (`ICASSP_2023.tex`, `neg170` / `neg160`)
whenever $\hat{\lambda}_M \ge \lambda_{\max}(\mathcal{E}(\boldsymbol{\nu}_i))$:
$$\boldsymbol{\nu}_{\mathrm{next}}^{\mathrm{H}} \tilde{\mathbf{E}}(\boldsymbol{\nu}_i)
\boldsymbol{\nu}_{\mathrm{next}} +
\eta \|\boldsymbol{\nu}_i - \boldsymbol{\nu}_{\mathrm{next}}\|_2^2 \le
\boldsymbol{\nu}_j^{\mathrm{H}} \tilde{\mathbf{E}}(\boldsymbol{\nu}_i) \boldsymbol{\nu}_j +
\eta \|\boldsymbol{\nu}_i - \boldsymbol{\nu}_j\|_2^2.$$ -/
theorem penalizedBiQuadObj_le_beamformerProjectedStep (M Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ)
    (hnuᵢ : nuᵢ ∈ unimodularBeamformer M Nm) (hnuⱼ : nuⱼ ∈ unimodularBeamformer M Nm)
    (hlam : beamformerPenaltyMaxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η
      nuᵢ ≤ lamHat) :
    let nuNext := beamformerProjectedStep M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
      lamMax lamHat η nuᵢ nuⱼ
    penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ nuNext ≤
      penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ nuⱼ := by
  intro nuNext
  set Ehat := beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
    lamHat η nuᵢ
  have hEhat : Ehat.PosSemidef := posSemidef_beamformerAugMat M Nt N d lam dm Nm thetaRi
    offsets theta alpha X σ lamMax lamHat η nuᵢ hlam
  set zNext := augmentBeamformer nuNext
  set zCur := augmentBeamformer nuⱼ
  have hlin : uqpObj Ehat zCur ≤ Complex.re (star zNext ⬝ᵥ (Ehat *ᵥ zCur)) :=
    beamformerProjectedStep_linear_optimal M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
      lamMax lamHat η nuᵢ nuⱼ nuⱼ hnuⱼ
  have hquad_nonneg : 0 ≤ Complex.re (star (zNext - zCur) ⬝ᵥ (Ehat *ᵥ (zNext - zCur))) :=
    (Complex.nonneg_iff.mp (hEhat.dotProduct_mulVec_nonneg (zNext - zCur))).1
  have hsymm : Complex.re (star zCur ⬝ᵥ (Ehat *ᵥ zNext)) =
      Complex.re (star zNext ⬝ᵥ (Ehat *ᵥ zCur)) := by
    have h1 : star (star zNext ⬝ᵥ (Ehat *ᵥ zCur)) = star zCur ⬝ᵥ (Ehat *ᵥ zNext) := by
      have hH : Ehatᴴ = Ehat := hEhat.isHermitian
      calc
        star (star zNext ⬝ᵥ (Ehat *ᵥ zCur)) = star (Ehat *ᵥ zCur) ⬝ᵥ zNext := by
          rw [star_dotProduct, star_star, dotProduct_comm]
        _ = (star zCur ᵥ* Ehatᴴ) ⬝ᵥ zNext := by rw [Matrix.star_mulVec]
        _ = (star zCur ᵥ* Ehat) ⬝ᵥ zNext := by rw [hH]
        _ = star zCur ⬝ᵥ (Ehat *ᵥ zNext) := (Matrix.dotProduct_mulVec _ _ _).symm
    rw [← h1, Complex.star_def, Complex.conj_re]
  have hexp : Complex.re (star (zNext - zCur) ⬝ᵥ (Ehat *ᵥ (zNext - zCur))) =
      uqpObj Ehat zNext - 2 * Complex.re (star zNext ⬝ᵥ (Ehat *ᵥ zCur)) + uqpObj Ehat zCur := by
    have hvec : star (zNext - zCur) ⬝ᵥ (Ehat *ᵥ (zNext - zCur)) =
        star zNext ⬝ᵥ (Ehat *ᵥ zNext) - star zNext ⬝ᵥ (Ehat *ᵥ zCur) -
          star zCur ⬝ᵥ (Ehat *ᵥ zNext) + star zCur ⬝ᵥ (Ehat *ᵥ zCur) := by
      simp only [Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub]
      ring
    rw [hvec, Complex.add_re, Complex.sub_re, Complex.sub_re, hsymm, uqpObj_def, uqpObj_def]
    ring
  rw [hexp] at hquad_nonneg
  have hascent : uqpObj Ehat zCur ≤ uqpObj Ehat zNext := by linarith
  have hnuNext_unimod : nuNext ∈ unimodularBeamformer M Nm :=
    beamformerProjectedStep_mem_unimodular M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
      lamMax lamHat η nuᵢ nuⱼ
  rw [uqpObj_beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
      nuᵢ nuⱼ hnuᵢ hnuⱼ,
    uqpObj_beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
      nuᵢ nuNext hnuᵢ hnuNext_unimod] at hascent
  linarith

/-- Gauge-normalized full augmented PMLI update on UQP $\mathcal{P}_2$ (Eq. 23, `neg13`):
applies one $(M N_m + 1)$-dimensional PMLI step to
$\hat{\mathbf{E}}(\boldsymbol{\nu}_i) \bar{\boldsymbol{\nu}}_j$ and normalizes by the
unit-modulus $(M N_m + 1)$-th coordinate. -/
noncomputable def beamformerAugPmliStep (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) : Fin M × Fin Nm → ℂ :=
  let Ehat := beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
    lamHat η nuᵢ
  let zNext := pmliStep Ehat (augmentBeamformer nuⱼ)
  fun idx ↦ star (zNext (Sum.inr ())) * zNext (Sum.inl idx)

/-- Definitional formula for `beamformerAugPmliStep`. -/
theorem beamformerAugPmliStep_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) :
    beamformerAugPmliStep M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
        nuᵢ nuⱼ =
      fun idx ↦
        star (pmliStep (beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
          lamHat η nuᵢ) (augmentBeamformer nuⱼ) (Sum.inr ())) *
          pmliStep (beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
            lamHat η nuᵢ) (augmentBeamformer nuⱼ) (Sum.inl idx) := by
  rfl

/-- `beamformerAugPmliStep` always yields a unimodular vector in $\Omega^{M \times N_m}$. -/
theorem beamformerAugPmliStep_mem_unimodular (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) :
    beamformerAugPmliStep M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
      nuᵢ nuⱼ ∈ unimodularBeamformer M Nm := by
  rw [mem_unimodularBeamformer]
  intro idx
  rw [beamformerAugPmliStep, norm_mul, norm_star, norm_pmliStep, norm_pmliStep, mul_one]

/-- Monotonic descent of the penalized bi-quadratic objective Eq. (21) (`neg11`) under the
gauge-normalized augmented PMLI step `beamformerAugPmliStep` whenever
$\hat{\lambda}_M \ge \lambda_{\max}(\mathcal{E}(\boldsymbol{\nu}_i))$:
$$\boldsymbol{\nu}_{\mathrm{next}}^{\mathrm{H}} \tilde{\mathbf{E}}(\boldsymbol{\nu}_i)
\boldsymbol{\nu}_{\mathrm{next}} +
\eta \|\boldsymbol{\nu}_i - \boldsymbol{\nu}_{\mathrm{next}}\|_2^2 \le
\boldsymbol{\nu}_j^{\mathrm{H}} \tilde{\mathbf{E}}(\boldsymbol{\nu}_i) \boldsymbol{\nu}_j +
\eta \|\boldsymbol{\nu}_i - \boldsymbol{\nu}_j\|_2^2.$$ -/
theorem penalizedBiQuadObj_le_beamformerAugPmliStep (M Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ)
    (hnuᵢ : nuᵢ ∈ unimodularBeamformer M Nm) (hnuⱼ : nuⱼ ∈ unimodularBeamformer M Nm)
    (hlam : beamformerPenaltyMaxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η
      nuᵢ ≤ lamHat) :
    let nuNext := beamformerAugPmliStep M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
      lamMax lamHat η nuᵢ nuⱼ
    penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ nuNext ≤
      penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ nuⱼ := by
  intro nuNext
  set Ehat := beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
    lamHat η nuᵢ
  have hEhat : Ehat.PosSemidef := posSemidef_beamformerAugMat M Nt N d lam dm Nm thetaRi
    offsets theta alpha X σ lamMax lamHat η nuᵢ hlam
  set zNext := pmliStep Ehat (augmentBeamformer nuⱼ)
  set c : ℂ := zNext (Sum.inr ())
  have hc_norm : ‖c‖ = 1 := norm_pmliStep Ehat (augmentBeamformer nuⱼ) (Sum.inr ())
  have hc_mul : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc_norm]
    norm_num
  have hz_eq : zNext = c • augmentBeamformer nuNext := by
    ext k
    cases k with
    | inl idx =>
      simp only [Pi.smul_apply, smul_eq_mul, augmentBeamformer_inl, nuNext, beamformerAugPmliStep]
      calc
        zNext (Sum.inl idx) = (star c * c) * zNext (Sum.inl idx) := by rw [hc_mul, one_mul]
        _ = c * (star c * zNext (Sum.inl idx)) := by ring
    | inr u =>
      cases u
      simp [c]
  have hgauge : uqpObj Ehat zNext = uqpObj Ehat (augmentBeamformer nuNext) := by
    rw [hz_eq, uqpObj_def, uqpObj_def]
    have hquad : star (c • augmentBeamformer nuNext) ⬝ᵥ (Ehat *ᵥ (c • augmentBeamformer nuNext)) =
        (star c * c) * (star (augmentBeamformer nuNext) ⬝ᵥ (Ehat *ᵥ augmentBeamformer nuNext)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hquad, hc_mul, one_mul]
  have hstep := uqpObj_le_uqpObj_pmliStep hEhat (norm_augmentBeamformer hnuⱼ)
  have hascent : uqpObj Ehat (augmentBeamformer nuⱼ) ≤ uqpObj Ehat (augmentBeamformer nuNext) :=
    hgauge ▸ (hstep.1.trans hstep.2)
  have hnuNext_unimod : nuNext ∈ unimodularBeamformer M Nm :=
    beamformerAugPmliStep_mem_unimodular M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
      lamMax lamHat η nuᵢ nuⱼ
  rw [uqpObj_beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
      nuᵢ nuⱼ hnuᵢ hnuⱼ,
    uqpObj_beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
      nuᵢ nuNext hnuᵢ hnuNext_unimod] at hascent
  linarith

/-- Canonical Algorithm 1 inner beamforming step using the exact spectral bounds
$\lambda_M = \lambda_{\max}(\mathbf{E}(\boldsymbol{\nu}_i))$ (`beamformerMaxEig`) and
$\hat{\lambda}_M = \lambda_{\max}(\mathcal{E}(\boldsymbol{\nu}_i))$
(`beamformerPenaltyMaxEig`). -/
noncomputable def beamformerCanonicalStep {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) : Fin M × Fin Nm → ℂ :=
  let lamMax := beamformerMaxEig hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ nuᵢ
  let lamHat := beamformerPenaltyMaxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
    lamMax η nuᵢ
  beamformerProjectedStep M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
    nuᵢ nuⱼ

/-- Definitional formula for `beamformerCanonicalStep`. -/
theorem beamformerCanonicalStep_def {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) :
    beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η nuᵢ nuⱼ =
      beamformerProjectedStep M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
        (beamformerMaxEig hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ nuᵢ)
        (beamformerPenaltyMaxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
          (beamformerMaxEig hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ nuᵢ) η nuᵢ)
        η nuᵢ nuⱼ := by
  rfl

/-- `beamformerCanonicalStep` always returns a unimodular vector in $\Omega^{M \times N_m}$. -/
theorem beamformerCanonicalStep_mem_unimodular {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) :
    beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η nuᵢ nuⱼ ∈
      unimodularBeamformer M Nm :=
  beamformerProjectedStep_mem_unimodular M Nt N d lam dm Nm thetaRi offsets theta alpha X σ _ _ η
    nuᵢ nuⱼ

/-- Monotonic ascent of the penalized bi-quadratic surrogate
$g(\boldsymbol{\nu}_j, \boldsymbol{\nu}_i) - \eta\|\boldsymbol{\nu}_i - \boldsymbol{\nu}_j\|_2^2$
under `beamformerCanonicalStep` (Eqs. 20–23). -/
theorem biQuadObj_sub_penalty_le_beamformerCanonicalStep {M : ℕ} (hM : 0 < M) (Nt N : ℕ)
    (d lam : ℝ) (dm : Fin M → ℝ) {Nm : ℕ} (hNm : 0 < Nm)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ)
    (hnuᵢ : nuᵢ ∈ unimodularBeamformer M Nm) (hnuⱼ : nuⱼ ∈ unimodularBeamformer M Nm) :
    let nuNext := beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
      nuᵢ nuⱼ
    biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nuⱼ nuᵢ -
        η * ∑ idx : Fin M × Fin Nm, ‖nuᵢ idx - nuⱼ idx‖ ^ 2 ≤
      biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nuNext nuᵢ -
        η * ∑ idx : Fin M × Fin Nm, ‖nuᵢ idx - nuNext idx‖ ^ 2 := by
  intro nuNext
  let lamMax := beamformerMaxEig hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ nuᵢ
  let lamHat := beamformerPenaltyMaxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
    lamMax η nuᵢ
  have hdesc : penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ
      nuNext ≤
      penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ nuⱼ :=
    penalizedBiQuadObj_le_beamformerProjectedStep M Nt N d lam dm Nm thetaRi offsets theta alpha X
      σ lamMax lamHat η nuᵢ nuⱼ hnuᵢ hnuⱼ le_rfl
  have hnuNext : nuNext ∈ unimodularBeamformer M Nm :=
    beamformerCanonicalStep_mem_unimodular hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
      nuᵢ nuⱼ
  rw [penalizedBiQuadObj_def, penalizedBiQuadObj_def,
    uqpObj_beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax nuᵢ
      nuⱼ hnuⱼ,
    uqpObj_beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax nuᵢ
      nuNext hnuNext] at hdesc
  linarith

end BeamformerUpdates

/-! ### Complete Cyclic UBeR Algorithm (Algorithm 1) -/

section UberAlgorithm

/-- Inner bi-quadratic PMLI loop of Algorithm 1 (`ICASSP_2023.tex`, Section IV), running
`Γ₂` alternating projected steps on $(\boldsymbol{\nu}_1, \boldsymbol{\nu}_2)$ with dynamically
updated spectral bounds $\lambda_M, \hat{\lambda}_M$ for fixed waveform $\mathbf{X}$. -/
noncomputable def uberInnerLoop {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ) :
    ℕ → (Fin M × Fin Nm → ℂ) × (Fin M × Fin Nm → ℂ) →
      (Fin M × Fin Nm → ℂ) × (Fin M × Fin Nm → ℂ)
  | 0, state => state
  | t₂ + 1, state =>
    let next := uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η t₂ state
    let nu₁' := beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
      next.2 next.1
    let nu₂' := beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
      nu₁' next.2
    (nu₁', nu₂')

/-- Base step of `uberInnerLoop`. -/
@[simp, grind =]
theorem uberInnerLoop_zero {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ)
    (state : (Fin M × Fin Nm → ℂ) × (Fin M × Fin Nm → ℂ)) :
    uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η 0 state = state := by
  rfl

/-- Recursive step of `uberInnerLoop`. -/
@[simp, grind =]
theorem uberInnerLoop_succ {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ) (t₂ : ℕ)
    (state : (Fin M × Fin Nm → ℂ) × (Fin M × Fin Nm → ℂ)) :
    uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η (t₂ + 1) state =
      let next := uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η t₂ state
      let nu₁' := beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
        next.2 next.1
      let nu₂' := beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
        nu₁' next.2
      (nu₁', nu₂') := by
  rfl

/-- Both beamformer vectors produced by `uberInnerLoop` remain unimodular. -/
theorem uberInnerLoop_mem_unimodular {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ)
    (Γ₂ : ℕ) {nu₁ nu₂ : Fin M × Fin Nm → ℂ}
    (h₁ : nu₁ ∈ unimodularBeamformer M Nm) (h₂ : nu₂ ∈ unimodularBeamformer M Nm) :
    let out := uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η Γ₂ (nu₁, nu₂)
    out.1 ∈ unimodularBeamformer M Nm ∧ out.2 ∈ unimodularBeamformer M Nm := by
  induction Γ₂ with
  | zero => exact ⟨h₁, h₂⟩
  | succ k _ =>
    exact ⟨beamformerCanonicalStep_mem_unimodular hM Nt N d lam dm hNm thetaRi offsets theta alpha X
        σ η _ _,
      beamformerCanonicalStep_mem_unimodular hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
        _ _⟩

/-- **Inner Loop Surrogate Monotonicity**: along `uberInnerLoop`, the penalized bi-quadratic
surrogate $g(\boldsymbol{\nu}_1^{(t_2)}, \boldsymbol{\nu}_2^{(t_2)}) -
\eta \|\boldsymbol{\nu}_1^{(t_2)} - \boldsymbol{\nu}_2^{(t_2)}\|_2^2$ is monotonically
nondecreasing for all $t_2 \in \mathbb{N}$ (and hence for every iteration count $\Gamma_2$). -/
theorem uberInnerLoop_surrogate_monotone {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ)
    {nu₁ nu₂ : Fin M × Fin Nm → ℂ}
    (h₁ : nu₁ ∈ unimodularBeamformer M Nm) (h₂ : nu₂ ∈ unimodularBeamformer M Nm) :
    Monotone (fun t₂ ↦
      let st := uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η t₂ (nu₁, nu₂)
      biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ st.1 st.2 -
        η * ∑ idx : Fin M × Fin Nm, ‖st.1 idx - st.2 idx‖ ^ 2) := by
  refine monotone_nat_of_le_succ fun t₂ ↦ ?_
  set st := uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η t₂ (nu₁, nu₂)
  have hst := uberInnerLoop_mem_unimodular hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
    t₂ h₁ h₂
  set nu₁' := beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
    st.2 st.1
  have hnu₁' : nu₁' ∈ unimodularBeamformer M Nm :=
    beamformerCanonicalStep_mem_unimodular hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
      st.2 st.1
  set nu₂' := beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
    nu₁' st.2
  have hstep1 := biQuadObj_sub_penalty_le_beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi
    offsets theta alpha X σ η st.2 st.1 hst.2 hst.1
  have hstep2 := biQuadObj_sub_penalty_le_beamformerCanonicalStep hM Nt N d lam dm hNm thetaRi
    offsets theta alpha X σ η nu₁' st.2 hnu₁' hst.2
  dsimp only at hstep1 hstep2
  have hpen1 : ∑ idx : Fin M × Fin Nm, ‖st.2 idx - st.1 idx‖ ^ 2 =
      ∑ idx : Fin M × Fin Nm, ‖st.1 idx - st.2 idx‖ ^ 2 :=
    Finset.sum_congr rfl fun idx _ ↦ by rw [norm_sub_rev]
  have hpen2 : ∑ idx : Fin M × Fin Nm, ‖st.2 idx - nu₁' idx‖ ^ 2 =
      ∑ idx : Fin M × Fin Nm, ‖nu₁' idx - st.2 idx‖ ^ 2 :=
    Finset.sum_congr rfl fun idx _ ↦ by rw [norm_sub_rev]
  have hsym1 : biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₁' st.2 =
      biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ st.2 nu₁' :=
    biQuadObj_symm M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₁' st.2
  have hsym2 : biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₂' nu₁' =
      biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₁' nu₂' :=
    biQuadObj_symm M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₂' nu₁'
  rw [hpen1, hpen2, hsym1] at hstep1
  rw [hsym2] at hstep2
  exact hstep1.trans hstep2

/-- Starting the inner UBeR loop from the diagonal $(\boldsymbol{\nu}, \boldsymbol{\nu})$, the
final surrogate value after $\Gamma_2$ iterations bounds the initial Fisher information from above:
$$F_{\theta}(\boldsymbol{\nu}, \mathbf{X}) \le
g(\boldsymbol{\nu}_1^{(\Gamma_2)}, \boldsymbol{\nu}_2^{(\Gamma_2)}) -
\eta \|\boldsymbol{\nu}_1^{(\Gamma_2)} - \boldsymbol{\nu}_2^{(\Gamma_2)}\|_2^2.$$ -/
theorem uberInnerLoop_from_diag_le {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ η : ℝ) (Γ₂ : ℕ)
    {nu : Fin M × Fin Nm → ℂ} (hnu : nu ∈ unimodularBeamformer M Nm) :
    let out := uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η Γ₂ (nu, nu)
    jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X nu ≤
      biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ out.1 out.2 -
        η * ∑ idx : Fin M × Fin Nm, ‖out.1 idx - out.2 idx‖ ^ 2 := by
  have hmono := uberInnerLoop_surrogate_monotone hM Nt N d lam dm hNm thetaRi offsets theta alpha X
    σ η hnu hnu (Nat.zero_le Γ₂)
  simpa [uberInnerLoop_zero, biQuadObj_self] using hmono

/-- One outer iteration $t_1$ of the UBeR algorithm (`ICASSP_2023.tex`, Section IV, Algorithm 1),
updating the passive beamformers via `uberInnerLoop` and the transmit waveform via
`waveformPmliStep`. -/
noncomputable def uberOuterStep {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ lamMin η : ℝ) (Γ₂ : ℕ) (useSecond : Bool)
    (nu : Fin M × Fin Nm → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) :
    (Fin M × Fin Nm → ℂ) × Matrix (Fin Nt) (Fin N) ℂ :=
  let pair := uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η Γ₂ (nu, nu)
  let nuNext := if useSecond then pair.2 else pair.1
  let XNext := waveformPmliStep M Nt N d lam dm Nm thetaRi offsets theta nuNext alpha σ lamMin X
  (nuNext, XNext)

/-- Definitional formula for `uberOuterStep`. -/
theorem uberOuterStep_def {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ lamMin η : ℝ) (Γ₂ : ℕ) (useSecond : Bool)
    (nu : Fin M × Fin Nm → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) :
    uberOuterStep hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η Γ₂ useSecond nu X =
      let pair := uberInnerLoop hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η Γ₂ (nu, nu)
      let nuNext := if useSecond then pair.2 else pair.1
      (nuNext,
        waveformPmliStep M Nt N d lam dm Nm thetaRi offsets theta nuNext alpha σ lamMin X) := by
  rfl

/-- Complete UBeR alternating optimization algorithm (Algorithm 1, `algorithm_1`), executing `Γ₁`
outer iterations starting from $(\boldsymbol{\nu}^{(0)}, \mathbf{X}^{(0)})$. -/
noncomputable def uberAlgorithm {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ lamMin η : ℝ) (Γ₁ Γ₂ : ℕ) (useSecond : Bool)
    (nu₀ : Fin M × Fin Nm → ℂ) (X₀ : Matrix (Fin Nt) (Fin N) ℂ) :
    (Fin M × Fin Nm → ℂ) × Matrix (Fin Nt) (Fin N) ℂ :=
  Nat.iterate
    (fun st ↦ uberOuterStep hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η Γ₂
      useSecond st.1 st.2)
    Γ₁ (nu₀, X₀)

/-- Definitional formula for `uberAlgorithm`. -/
theorem uberAlgorithm_def {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ lamMin η : ℝ) (Γ₁ Γ₂ : ℕ) (useSecond : Bool)
    (nu₀ : Fin M × Fin Nm → ℂ) (X₀ : Matrix (Fin Nt) (Fin N) ℂ) :
    uberAlgorithm hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η Γ₁ Γ₂ useSecond
        nu₀ X₀ =
      Nat.iterate
        (fun st ↦ uberOuterStep hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η Γ₂
          useSecond st.1 st.2)
        Γ₁ (nu₀, X₀) := by
  rfl

/-- Feasibility preservation for `uberOuterStep`: unimodularity of both the passive beamformer
$\boldsymbol{\nu}$ and the transmit waveform $\mathbf{X}$ is preserved. -/
theorem uberOuterStep_mem_unimodular {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ lamMin η : ℝ) (Γ₂ : ℕ) (useSecond : Bool)
    {nu : Fin M × Fin Nm → ℂ} (X : Matrix (Fin Nt) (Fin N) ℂ)
    (hnu : nu ∈ unimodularBeamformer M Nm) :
    let out := uberOuterStep hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η Γ₂
      useSecond nu X
    out.1 ∈ unimodularBeamformer M Nm ∧ out.2 ∈ unimodularMat Nt N := by
  have hpair := uberInnerLoop_mem_unimodular hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ η
    Γ₂ hnu hnu
  refine ⟨?_, waveformPmliStep_mem_unimodularMat M Nt N d lam dm Nm thetaRi offsets theta _ alpha σ
    lamMin X⟩
  cases useSecond <;> simp [uberOuterStep, hpair.1, hpair.2]

/-- **Feasibility of UBeR Algorithm (`algorithm_1`)**: for any number of outer iterations
$\Gamma_1$ and inner iterations $\Gamma_2$, starting from unimodular $(\boldsymbol{\nu}^{(0)},
\mathbf{X}^{(0)}) \in \Omega^{M N_m} \times \Omega^{N_t \times N}$, the UBeR output
$(\boldsymbol{\nu}^{\star}, \mathbf{X}^{\star})$ satisfies $\boldsymbol{\nu}^{\star} \in
\Omega^{M N_m}$ and $\mathbf{X}^{\star} \in \Omega^{N_t \times N}$. -/
theorem uberAlgorithm_mem_unimodular {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ lamMin η : ℝ) (Γ₁ Γ₂ : ℕ) (useSecond : Bool)
    {nu₀ : Fin M × Fin Nm → ℂ} {X₀ : Matrix (Fin Nt) (Fin N) ℂ}
    (hnu₀ : nu₀ ∈ unimodularBeamformer M Nm) (hX₀ : X₀ ∈ unimodularMat Nt N) :
    let out := uberAlgorithm hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η Γ₁ Γ₂
      useSecond nu₀ X₀
    out.1 ∈ unimodularBeamformer M Nm ∧ out.2 ∈ unimodularMat Nt N := by
  induction Γ₁ with
  | zero => exact ⟨hnu₀, hX₀⟩
  | succ k ih =>
    rw [uberAlgorithm, Function.iterate_succ_apply']
    exact uberOuterStep_mem_unimodular hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η
      Γ₂ useSecond _ ih.1

/-- Outer waveform update monotonicity in UBeR: given the updated beamformer $\boldsymbol{\nu}'$,
the waveform update $\mathbf{X}'$ increases $F_{\theta}(\boldsymbol{\nu}', \mathbf{X}) \le
F_{\theta}(\boldsymbol{\nu}', \mathbf{X}')$. -/
theorem jointDesignObj_le_uberOuterStep_waveform {M Nt N Nm : ℕ} (hM : 0 < M) (hNt : 0 < Nt)
    (hN : 0 < N) (hNm : 0 < Nm) (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ : ℝ) {lamMin : ℝ} (hlam : 0 ≤ lamMin) (η : ℝ)
    (Γ₂ : ℕ) (useSecond : Bool)
    (nu : Fin M × Fin Nm → ℂ) {X : Matrix (Fin Nt) (Fin N) ℂ} (hX : X ∈ unimodularMat Nt N) :
    let out := uberOuterStep hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η Γ₂
      useSecond nu X
    jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X out.1 ≤
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ out.2 out.1 :=
  fisherInfo_le_waveformPmliStep_of_nonneg hNt hN d lam dm Nm thetaRi offsets theta _ alpha σ
    hlam hX

/-- Outer waveform update decreases (or preserves) the DoA Cramér–Rao lower bound
$\mathrm{CRLB}(\theta)$ whenever $F_{\theta}(\boldsymbol{\nu}', \mathbf{X}) > 0$. -/
theorem crlb_uberOuterStep_waveform_le {M Nt N Nm : ℕ} (hM : 0 < M) (hNt : 0 < Nt)
    (hN : 0 < N) (hNm : 0 < Nm) (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ : ℝ) {lamMin : ℝ} (hlam : 0 ≤ lamMin) (η : ℝ)
    (Γ₂ : ℕ) (useSecond : Bool)
    (nu : Fin M × Fin Nm → ℂ) {X : Matrix (Fin Nt) (Fin N) ℂ} (hX : X ∈ unimodularMat Nt N)
    (hF : 0 < jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X
      (uberOuterStep hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η Γ₂ useSecond
        nu X).1) :
    crlb M Nt Nt N d lam dm Nm thetaRi offsets theta
        (beamformerBlock (uberOuterStep hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin
          η Γ₂ useSecond nu X).1) alpha
        (uberOuterStep hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin η Γ₂ useSecond
          nu X).2 σ ≤
      crlb M Nt Nt N d lam dm Nm thetaRi offsets theta
        (beamformerBlock (uberOuterStep hM Nt N d lam dm hNm thetaRi offsets theta alpha σ lamMin
          η Γ₂ useSecond nu X).1) alpha X σ :=
  crlb_antitone_of_jointDesignObj_le M Nt N d lam dm Nm thetaRi offsets theta alpha σ X _ _ _ hF
    (jointDesignObj_le_uberOuterStep_waveform hM hNt hN hNm d lam dm thetaRi offsets theta alpha
      σ hlam η Γ₂ useSecond nu hX)

end UberAlgorithm

/-! ### Section V Multi-IRS Radar Non-Vacuity Witness -/

section NonVacuity

/-- **Intended-Domain Joint Non-Vacuity Witness (Section V)**: a multi-IRS radar configuration
with $M = 3$ IRS platforms, $N_r = N_t = 2$ collocated antennas, $N = 2$ slow-time pulses,
$N_m = 2$ reflecting elements per IRS, positive physical spacings $d = d_m = 1$, wavelength
$\lambda = 2\pi$, noise variance $\sigma^2 = 1/10$ ($\sigma > 0$), penalty $\eta = 1/10$, and
$\Gamma_1 = 50, \Gamma_2 = 20$ dynamic UBeR iterations satisfies all physical, statistical,
unimodularity, strict Fisher information positivity, spectral loading PSD, inner surrogate
monotonicity, outer waveform CRLB decrease, and CRLB positivity requirements simultaneously. -/
theorem section5_multiIrs_radar_nonvacuous :
    let M : ℕ := 3
    let Nt : ℕ := 2
    let N : ℕ := 2
    let Nm : ℕ := 2
    let d : ℝ := 1
    let dm : Fin M → ℝ := fun _ ↦ 1
    let lam : ℝ := 2 * Real.pi
    let thetaRi : Fin M → ℝ := fun _ ↦ 0
    let offsets : Fin M → ℝ := fun _ ↦ 0
    let theta : ℝ := 0
    let alpha : Fin M → ℂ := fun _ ↦ 1
    let σ : ℝ := 1 / Real.sqrt 10
    let η : ℝ := 1 / 10
    let nu₀ : Fin M × Fin Nm → ℂ := fun _ ↦ 1
    let X₀ : Matrix (Fin Nt) (Fin N) ℂ := fun _ _ ↦ 1
    let lamMax : ℝ := beamformerMaxEig (by decide) Nt N d lam dm (by decide) thetaRi offsets
      theta alpha X₀ σ nu₀
    let lamHat : ℝ := beamformerPenaltyMaxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X₀ σ
      lamMax η nu₀
    let out := uberAlgorithm (by decide) Nt N d lam dm (by decide) thetaRi offsets theta alpha σ
      0 η 50 20 false nu₀ X₀
    let step₁ := uberOuterStep (by decide) Nt N d lam dm (by decide) thetaRi offsets theta alpha σ
      0 η 20 false nu₀ X₀
    let X₁ := waveformPmliStep M Nt N d lam dm Nm thetaRi offsets theta nu₀ alpha σ 0 X₀
    0 < M ∧ 0 < Nt ∧ 0 < N ∧ 0 < Nm ∧ 0 < d ∧ (∀ m, 0 < dm m) ∧ 0 < lam ∧ 0 < σ ∧
      σ ^ 2 = 1 / 10 ∧ nu₀ ∈ unimodularBeamformer M Nm ∧ X₀ ∈ unimodularMat Nt N ∧
      out.1 ∈ unimodularBeamformer M Nm ∧ out.2 ∈ unimodularMat Nt N ∧
      (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X₀ σ lamMax
        nu₀).PosSemidef ∧
      (beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X₀ σ lamMax lamHat η
        nu₀).PosSemidef ∧
      penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X₀ σ lamMax η nu₀
        (beamformerCanonicalStep (by decide) Nt N d lam dm (by decide) thetaRi offsets theta alpha
          X₀ σ η nu₀ nu₀) ≤
        penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X₀ σ lamMax η nu₀
          nu₀ ∧
      Monotone (fun t₂ ↦
        let st := uberInnerLoop (by decide) Nt N d lam dm (by decide) thetaRi offsets theta alpha
          X₀ σ η t₂ (nu₀, nu₀)
        biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X₀ σ st.1 st.2 -
          η * ∑ idx : Fin M × Fin Nm, ‖st.1 idx - st.2 idx‖ ^ 2) ∧
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X₀ step₁.1 ≤
        jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ step₁.2 step₁.1 ∧
      0 < jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X₀ nu₀ ∧
      0 < crlb M Nt Nt N d lam dm Nm thetaRi offsets theta
        (beamformerBlock nu₀) alpha X₀ σ ∧
      crlb M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu₀) alpha X₁ σ ≤
        crlb M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu₀) alpha X₀ σ := by
  intro M Nt N Nm d dm lam thetaRi offsets theta alpha σ η nu₀ X₀ lamMax lamHat out step₁ X₁
  have hσ_pos : 0 < σ := by positivity
  have hσ_sq : σ ^ 2 = 1 / 10 := by
    dsimp [σ]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hnu₀ : nu₀ ∈ unimodularBeamformer M Nm := mem_unimodularBeamformer.mpr fun _ ↦ by simp [nu₀]
  have hX₀ : X₀ ∈ unimodularMat Nt N := mem_unimodularMat_iff.mpr fun _ _ ↦ by simp [X₀]
  have hout := uberAlgorithm_mem_unimodular (by decide) Nt N d lam dm (by decide) thetaRi offsets
    theta alpha σ 0 η 50 20 false hnu₀ hX₀
  have hNegPSD : (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X₀ σ
      lamMax nu₀).PosSemidef :=
    posSemidef_beamformerNegLoadedMat_maxEig (by decide) Nt N d lam dm (by decide) thetaRi offsets
      theta alpha X₀ σ nu₀
  have hAugPSD : (beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X₀ σ lamMax
      lamHat η nu₀).PosSemidef :=
    posSemidef_beamformerAugMat_maxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X₀ σ lamMax η
      nu₀
  have hInnerDesc := penalizedBiQuadObj_le_beamformerProjectedStep M Nt N d lam dm Nm thetaRi
    offsets theta alpha X₀ σ lamMax lamHat η nu₀ nu₀ hnu₀ hnu₀ le_rfl
  have hSurrMono := uberInnerLoop_surrogate_monotone (by decide) Nt N d lam dm (by decide) thetaRi
    offsets theta alpha X₀ σ η hnu₀ hnu₀
  have hStep1Mono := jointDesignObj_le_uberOuterStep_waveform (by decide) (by decide) (by decide)
    (by decide) d lam dm thetaRi offsets theta alpha σ (le_refl 0) η 20 false nu₀ hX₀
  have hF_pos : 0 < jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X₀ nu₀ := by
    rw [jointDesignObj_def, fisherInfo_def]
    have hH : ∀ (m : Fin 3) (i j : Fin 2),
        irsChannelDeriv d (dm m) lam 2 2 2 (thetaRi m) (theta + offsets m)
          (beamformerBlock nu₀ m) i j = 4 * Complex.I := by
      intro m i j
      rw [irsChannelDeriv_apply, irsScalarFactor_def]
      simp [irsPhaseCoeff_apply, rxSteering_apply, txSteering_apply, irsSteering_apply,
        irsIndexVec_apply, beamformerBlock_apply, dm, lam, thetaRi, offsets, theta, nu₀]
      ring
    have h00 : signalMeanVecDeriv 3 2 2 2 d lam dm 2 thetaRi offsets theta
        (beamformerBlock nu₀) alpha X₀ (0, 0) = 24 * Complex.I := by
      rw [signalMeanVecDeriv_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [effectiveWaveformMat_apply, Matrix.mulVec, dotProduct, channelStackDerivMat_apply,
        vecCol_apply, alpha]
      dsimp [X₀]
      simp [hH]
      ring
    have hre : Complex.re
        (star (signalMeanVecDeriv 3 2 2 2 d lam dm 2 thetaRi offsets theta
            (beamformerBlock nu₀) alpha X₀) ⬝ᵥ
          signalMeanVecDeriv 3 2 2 2 d lam dm 2 thetaRi offsets theta
            (beamformerBlock nu₀) alpha X₀) =
        ∑ q : Fin 2 × Fin 2,
          ‖signalMeanVecDeriv 3 2 2 2 d lam dm 2 thetaRi offsets theta
            (beamformerBlock nu₀) alpha X₀ q‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hterm : 0 < ‖signalMeanVecDeriv 3 2 2 2 d lam dm 2 thetaRi offsets theta
        (beamformerBlock nu₀) alpha X₀ (0, 0)‖ ^ 2 := by
      rw [h00]; norm_num
    have hle := Finset.single_le_sum
      (f := fun q : Fin 2 × Fin 2 ↦
        ‖signalMeanVecDeriv 3 2 2 2 d lam dm 2 thetaRi offsets theta
          (beamformerBlock nu₀) alpha X₀ q‖ ^ 2)
      (fun q _ ↦ sq_nonneg _) (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2))
    rw [hre]
    exact mul_pos (by positivity) (lt_of_lt_of_le hterm hle)
  have hCRLB_pos :
      0 < crlb M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu₀) alpha X₀ σ := by
    rw [crlb_def, ← jointDesignObj_def]
    exact inv_pos.mpr hF_pos
  have hCRLB_le :
      crlb M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu₀) alpha X₁ σ ≤
        crlb M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu₀) alpha X₀ σ :=
    crlb_antitone_of_jointDesignObj_le M Nt N d lam dm Nm thetaRi offsets theta alpha σ X₀ X₁ nu₀
      nu₀ hF_pos (fisherInfo_le_waveformPmliStep_of_nonneg (by decide) (by decide) d lam dm Nm
        thetaRi offsets theta nu₀ alpha σ (le_refl 0) hX₀)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, by positivity, hσ_pos, hσ_sq, hnu₀, hX₀, hout.1, hout.2, hNegPSD,
    hAugPSD, hInnerDesc, hSurrMono, hStep1Mono, hF_pos, hCRLB_pos, hCRLB_le⟩

end NonVacuity

end Papers.arxiv_2210_14458
