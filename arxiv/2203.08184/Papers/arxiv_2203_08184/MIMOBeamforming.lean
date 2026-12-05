module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Ibrahim
   Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, Lajos Hanzo, "Reconfigurable
   Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices", arXiv:2203.08184 (v1),
   https://arxiv.org/abs/2203.08184. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08184.Defs
public import Papers.arxiv_2203_08184.SISOBeamforming
public import Papers.arxiv_2203_08184.MISOBeamforming
public import PaperLib.LinearAlgebra.Quaternion.EckartYoung
public import PaperLib.Optimization.Waterfilling
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Multi-User MIMO Beamforming Design for Non-Diagonal RIS (`arXiv:2203.08184v1`)

This module formalizes Section III-C ("Beamforming Design for Multi-user MIMO Systems",
`TAMS.tex:515–570`), equations `beamforming_design_mimo_A0`–`beamforming_design_mimo_A2`,
`beamforming_design_mimo_A2_1`–`beamforming_design_miso_8`, and the two-stage SDR + SVD
water-filling design of Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard,
Alain A. M. Mourad, Bruno Clerckx, and Lajos Hanzo, *Reconfigurable Intelligent Surfaces Relying
on Non-Diagonal Phase Shift Matrices* (`arXiv:2203.08184v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_08184.mimoEquivalentChannel`, `mimoTransmitCov`, `mimoRateMatrix`,
  `mimoAchievableRate`, `IsMIMOFeasible`: multi-user MIMO equivalent channel, transmit
  covariance, positive-definite rate matrix, achievable rate, and `(P3.a)` feasibility.
* `Papers.arxiv_2203_08184.mimoSumChannelGain`, `mimoPhiMatrix`, `mimoSDRWeight`,
  `phaseConjVec`, `mimoSumChannelGain_eq_quadForm`: Stage I sum-channel-gain QCQP
  reformulation.
* `Papers.arxiv_2203_08184.mimoMeanAbsCols`, `mimoMeanAbsRows`, `mimoSuboptLeftPerm`,
  `mimoSuboptRightPerm`: sub-optimal amplitude-averaging sorting permutations $\mathbf{J}_t$ and
  $\mathbf{J}_r$.
* `Papers.arxiv_2203_08184.IsUnitModulusVec`, `IsSDRFeasible`, `sdrObjective`,
  `sdrObjective_vecMulVec_star`, `exists_phase_attains_sdrOpt_of_rank_le_one`,
  `sdrRankOneApproxVec`: Stage I semidefinite relaxation `(P3.b3)`, relaxation dominance, exact
  rank-$1$ recovery, and top-eigenpair rank-$1$ approximation.
* `Papers.arxiv_2203_08184.svdTBFMatrix`, `svd_eigenchannel_diagonalization`,
  `mimoAchievableRate_svdTBFMatrix`, `mimoWaterfillingAlloc`,
  `isMaxOn_mimoAchievableRate_mimoWaterfillingAlloc`: Stage II SVD beamforming, parallel
  eigenchannel rate decoupling, and water-filling global optimality.
* `Papers.arxiv_2203_08184.exists_mimo_twoStage_witness`: joint non-vacuity witness on a
  $2 \times 2 \times 2$ multi-user MIMO system.

## Source correspondence

* Section III-C (`TAMS.tex:515–570`):
  * MIMO signal model, rate, and `(P3.a)`
    (`beamforming_design_mimo_A0`–`beamforming_design_mimo_A2`, `beamforming_design_miso_8`) →
    `mimoEquivalentChannel`, `mimoTransmitCov`, `mimoRateMatrix`, `mimoAchievableRate`,
    `IsMIMOFeasible`.
  * Stage I QCQP `(P3.b1)`/`(P3.b2)` (`beamforming_design_mimo_A2_1`–`beamforming_design_miso_6`)
    → `mimoSumChannelGain`, `mimoPhiMatrix`, `mimoSDRWeight`, `phaseConjVec`,
    `mimoSumChannelGain_eq_quadForm`.
  * Sub-optimal sorting permutations (`TAMS.tex:551`) → `mimoMeanAbsCols`, `mimoMeanAbsRows`,
    `mimoSuboptLeftPerm`, `mimoSuboptRightPerm`.
  * Stage I SDR `(P3.b3)` and rank-$1$ extraction (`beamforming_design_miso_7`, `TAMS.tex:553–561`)
    → `IsUnitModulusVec`, `IsSDRFeasible`, `sdrObjective`, `sdrObjective_vecMulVec_star`,
    `quadForm_le_of_isMaxOn_sdrObjective`, `exists_phase_attains_sdrOpt_of_rank_le_one`,
    `sdrRankOneApproxVec`.
  * Stage II SVD eigenchannel decoupling and water-filling (`TAMS.tex:562–569`) →
    `svdTBFMatrix`, `svd_eigenchannel_diagonalization`, `mimoAchievableRate_svdTBFMatrix`,
    `mimoWaterfillingAlloc`, `isMaxOn_mimoAchievableRate_mimoWaterfillingAlloc`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_08184

open Matrix
open scoped ComplexOrder

/-! ### Multi-User MIMO Achievable Rate and Problem `(P3.a)` -/

/-- Equivalent cascaded BS-RIS-users channel matrix
$\mathbf{H}_{\mathrm{equ}} = \mathbf{H}\widetilde{\mathbf{\Theta}}\mathbf{G} \in
\mathbb{C}^{K \times M}$, where $\mathbf{H} = [\mathbf{h}_1, \dots, \mathbf{h}_K]^{\mathrm{H}}
\in \mathbb{C}^{K \times N}$ stores the $K$ conjugate-transposed user channel rows. -/
def mimoEquivalentChannel {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin K) (Fin M) ℂ :=
  H * Θ * G

theorem mimoEquivalentChannel_def {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    mimoEquivalentChannel H Θ G = H * Θ * G := by
  rfl

@[simp]
theorem mimoEquivalentChannel_apply {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (k : Fin K) (m : Fin M) :
    mimoEquivalentChannel H Θ G k m = (H * Θ * G) k m := by
  rfl

/-- Active transmit covariance matrix
$\mathbf{C} = \mathbf{W}\mathbf{\Lambda}\mathbf{W}^{\mathrm{H}} \in \mathbb{C}^{M \times M}$. -/
def mimoTransmitCov {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) (lam : Fin K → ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  W * powerDiagMatrix lam * Wᴴ

theorem mimoTransmitCov_def {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) (lam : Fin K → ℝ) :
    mimoTransmitCov W lam = W * powerDiagMatrix lam * Wᴴ := by
  rfl

/-- For nonnegative user power allocations $\lambda_k \ge 0$, `mimoTransmitCov W lam` is positive
semidefinite. -/
theorem mimoTransmitCov_posSemidef {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) {lam : Fin K → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) :
    (mimoTransmitCov W lam).PosSemidef := by
  rw [mimoTransmitCov_def, ← sqrtPowerDiagMatrix_mul_conjTranspose hlam]
  have hmul :
      W * (sqrtPowerDiagMatrix lam * (sqrtPowerDiagMatrix lam)ᴴ) * Wᴴ =
        (W * sqrtPowerDiagMatrix lam) * (W * sqrtPowerDiagMatrix lam)ᴴ := by
    simp [Matrix.mul_assoc]
  rw [hmul]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Multi-user MIMO rate matrix
$\mathbf{I}_K + \frac{P_t}{\sigma_n^2}\mathbf{H}_{\mathrm{equ}}\mathbf{C}
\mathbf{H}_{\mathrm{equ}}^{\mathrm{H}}$. -/
noncomputable def mimoRateMatrix {N M K : ℕ} (P_t σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (lam : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  1 + ((P_t / σ_n ^ 2 : ℝ) : ℂ) •
    (mimoEquivalentChannel H Θ G * mimoTransmitCov W lam * (mimoEquivalentChannel H Θ G)ᴴ)

theorem mimoRateMatrix_def {N M K : ℕ} (P_t σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (lam : Fin K → ℝ) :
    mimoRateMatrix P_t σ_n H Θ G W lam =
      1 + ((P_t / σ_n ^ 2 : ℝ) : ℂ) •
        (mimoEquivalentChannel H Θ G * mimoTransmitCov W lam * (mimoEquivalentChannel H Θ G)ᴴ) := by
  rfl

private lemma complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

/-- For $P_t \ge 0$ and $\lambda_k \ge 0$, the multi-user MIMO rate matrix is positive definite.
-/
theorem mimoRateMatrix_posDef {N M K : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    (mimoRateMatrix P_t σ_n H Θ G W lam).PosDef := by
  rw [mimoRateMatrix_def]
  have hcov :
      (mimoEquivalentChannel H Θ G * mimoTransmitCov W lam *
        (mimoEquivalentChannel H Θ G)ᴴ).PosSemidef :=
    (mimoTransmitCov_posSemidef W hlam).mul_mul_conjTranspose_same _
  exact Matrix.PosDef.one.add_posSemidef
    (hcov.smul (complex_ofReal_nonneg (div_nonneg hPt (sq_nonneg σ_n))))

/-- For $P_t \ge 0$ and $\lambda_k \ge 0$, `mimoRateMatrix` is Hermitian. -/
theorem mimoRateMatrix_isHermitian {N M K : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    (mimoRateMatrix P_t σ_n H Θ G W lam).IsHermitian :=
  (mimoRateMatrix_posDef hPt σ_n H Θ G W hlam).isHermitian

private lemma one_le_det_re_one_add_posSemidef {K : ℕ} {A : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.PosSemidef) :
    1 ≤ (1 + A).det.re ∧ (1 + A).det.im = 0 := by
  have hH : (1 + A).IsHermitian := (Matrix.PosDef.one.add_posSemidef hA).isHermitian
  let U : Matrix (Fin K) (Fin K) ℂ := (hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℂ)
  have hspec' : 1 + A = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop)
  have hdiag :
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) = 1 + Uᴴ * A * U := by
    calc
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))
          = (Uᴴ * U) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) * U := by
            simp [Matrix.mul_assoc]
      _ = Uᴴ * (1 + A) * U := by rw [← hspec']
      _ = Uᴴ * U + Uᴴ * A * U := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      _ = 1 + Uᴴ * A * U := by rw [hU_mul]
  have heig_ge : ∀ i : Fin K, 1 ≤ hH.eigenvalues i := by
    intro i
    have hEntry := congr_fun (congr_fun hdiag i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.one_apply_eq] at hEntry
    have hre := congr_arg Complex.re hEntry
    simp only [Complex.ofReal_re, Complex.add_re, Complex.one_re] at hre
    have hnonneg : 0 ≤ ((Uᴴ * A * U) i i).re :=
      (Complex.nonneg_iff.mp (hA.conjTranspose_mul_mul_same U).diag_nonneg).1
    linarith
  have hprod_ge : ∀ s : Finset (Fin K),
      (∀ i ∈ s, 1 ≤ hH.eigenvalues i) → 1 ≤ ∏ i ∈ s, hH.eigenvalues i := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hs a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  have hdet : (1 + A).det = ((∏ i : Fin K, hH.eigenvalues i : ℝ) : ℂ) := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [Complex.ofReal_prod]
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hprod_ge Finset.univ fun i _ ↦ heig_ge i, rfl⟩

/-- When $P_t \ge 0$ and $\lambda_k \ge 0$, the determinant of `mimoRateMatrix` is real and at
least $1$. -/
theorem one_le_mimoRateMatrix_det_re {N M K : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    1 ≤ (mimoRateMatrix P_t σ_n H Θ G W lam).det.re := by
  rw [mimoRateMatrix_def]
  have hcov :
      (mimoEquivalentChannel H Θ G * mimoTransmitCov W lam *
        (mimoEquivalentChannel H Θ G)ᴴ).PosSemidef :=
    (mimoTransmitCov_posSemidef W hlam).mul_mul_conjTranspose_same _
  exact (one_le_det_re_one_add_posSemidef
    (hcov.smul (complex_ofReal_nonneg (div_nonneg hPt (sq_nonneg σ_n))))).1

/-- When $P_t \ge 0$ and $\lambda_k \ge 0$, the determinant of `mimoRateMatrix` has zero imaginary
part. -/
theorem mimoRateMatrix_det_im {N M K : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    (mimoRateMatrix P_t σ_n H Θ G W lam).det.im = 0 := by
  rw [mimoRateMatrix_def]
  have hcov :
      (mimoEquivalentChannel H Θ G * mimoTransmitCov W lam *
        (mimoEquivalentChannel H Θ G)ᴴ).PosSemidef :=
    (mimoTransmitCov_posSemidef W hlam).mul_mul_conjTranspose_same _
  exact (one_le_det_re_one_add_posSemidef
    (hcov.smul (complex_ofReal_nonneg (div_nonneg hPt (sq_nonneg σ_n))))).2

/-- Multi-user MIMO achievable rate
$R_{\mathrm{MIMO}} = \log_2 \det\!\left(\mathbf{I}_K + \frac{P_t}{\sigma_n^2}
\mathbf{H}\widetilde{\mathbf{\Theta}}\mathbf{G}\mathbf{W}\mathbf{\Lambda}
\mathbf{W}^{\mathrm{H}}\mathbf{G}^{\mathrm{H}}\widetilde{\mathbf{\Theta}}^{\mathrm{H}}
\mathbf{H}^{\mathrm{H}}\right)$. -/
noncomputable def mimoAchievableRate {N M K : ℕ} (P_t σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (lam : Fin K → ℝ) : ℝ :=
  Real.logb 2 (mimoRateMatrix P_t σ_n H Θ G W lam).det.re

theorem mimoAchievableRate_def {N M K : ℕ} (P_t σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (lam : Fin K → ℝ) :
    mimoAchievableRate P_t σ_n H Θ G W lam =
      Real.logb 2 (mimoRateMatrix P_t σ_n H Θ G W lam).det.re := by
  rfl

/-- Covariance form of `mimoAchievableRate` matching `(\ref{beamforming_design_miso_8})`. -/
theorem mimoAchievableRate_eq_cov {N M K : ℕ} (P_t σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (lam : Fin K → ℝ) :
    mimoAchievableRate P_t σ_n H Θ G W lam =
      Real.logb 2
        (1 + ((P_t / σ_n ^ 2 : ℝ) : ℂ) •
          (mimoEquivalentChannel H Θ G * mimoTransmitCov W lam *
            (mimoEquivalentChannel H Θ G)ᴴ)).det.re := by
  rfl

/-- Expanded form of `mimoAchievableRate` matching `(\ref{beamforming_design_mimo_A1})`. -/
theorem mimoAchievableRate_eq_expanded {N M K : ℕ} (P_t σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (lam : Fin K → ℝ) :
    mimoAchievableRate P_t σ_n H Θ G W lam =
      Real.logb 2
        (1 + ((P_t / σ_n ^ 2 : ℝ) : ℂ) •
          (H * Θ * G * W * powerDiagMatrix lam * Wᴴ * Gᴴ * Θᴴ * Hᴴ)).det.re := by
  rw [mimoAchievableRate_eq_cov, mimoEquivalentChannel_def, mimoTransmitCov_def]
  congr 3
  simp [Matrix.mul_assoc, Matrix.conjTranspose_mul]

/-- For $P_t \ge 0$ and $\lambda_k \ge 0$, the multi-user MIMO achievable rate is nonnegative. -/
theorem mimoAchievableRate_nonneg {N M K : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    0 ≤ mimoAchievableRate P_t σ_n H Θ G W lam :=
  Real.logb_nonneg (by norm_num) (one_le_mimoRateMatrix_det_re hPt σ_n H Θ G W hlam)

/-- Specialization of `mimoAchievableRate` to $K = 1$, single-column TBF matrix
$\mathbf{W} = [\mathbf{w}]$, and unit power allocation $\lambda_0 = 1$ recovers
`misoAchievableRate`. -/
theorem mimoAchievableRate_singleUser {N M : ℕ} (P_t σ_n : ℝ)
    (H : Matrix (Fin 1) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    mimoAchievableRate P_t σ_n H Θ G (Matrix.of fun m _ ↦ w m) (fun _ ↦ 1) =
      misoAchievableRate P_t σ_n (H 0) Θ G w := by
  rw [mimoAchievableRate_def, misoAchievableRate_def, misoChannelGain_def]
  congr 1
  rw [Matrix.det_fin_one]
  simp only [mimoRateMatrix_def, Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re,
    Complex.one_re]
  change 1 + (((P_t / σ_n ^ 2 : ℝ) : ℂ) *
      (mimoEquivalentChannel H Θ G *
        mimoTransmitCov (Matrix.of fun m (_ : Fin 1) ↦ w m) (fun _ ↦ 1) *
        (mimoEquivalentChannel H Θ G)ᴴ) 0 0).re =
    1 + P_t / σ_n ^ 2 * ‖H 0 ⬝ᵥ (Θ *ᵥ (G *ᵥ w))‖ ^ 2
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 2
  have hHw : (mimoEquivalentChannel H Θ G * Matrix.of fun m (_ : Fin 1) ↦ w m) 0 0 =
      H 0 ⬝ᵥ (Θ *ᵥ (G *ᵥ w)) := by
    simp only [mimoEquivalentChannel_def, Matrix.mul_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      arg 2
      ext j
      rw [Finset.sum_comm]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2
      ext m
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hpow : powerDiagMatrix (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [powerDiagMatrix_apply_same]
  have hprod :
      mimoEquivalentChannel H Θ G *
        mimoTransmitCov (Matrix.of fun m (_ : Fin 1) ↦ w m) (fun _ ↦ 1) *
        (mimoEquivalentChannel H Θ G)ᴴ =
      (mimoEquivalentChannel H Θ G * Matrix.of fun m (_ : Fin 1) ↦ w m) *
        (mimoEquivalentChannel H Θ G * Matrix.of fun m (_ : Fin 1) ↦ w m)ᴴ := by
    rw [mimoTransmitCov_def, hpow, Matrix.mul_one, Matrix.conjTranspose_mul]
    simp [Matrix.mul_assoc]
  rw [hprod, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
    Matrix.conjTranspose_apply]
  change ((mimoEquivalentChannel H Θ G * Matrix.of fun m (_ : Fin 1) ↦ w m) 0 0 *
    star ((mimoEquivalentChannel H Θ G * Matrix.of fun m (_ : Fin 1) ↦ w m) 0 0)).re =
    ‖H 0 ⬝ᵥ (Θ *ᵥ (G *ᵥ w))‖ ^ 2
  rw [hHw, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Specialization of `mimoAchievableRate` to $K = M = 1$, $\mathbf{W} = \mathbf{1}$, and
$\lambda_0 = 1$ recovers `sisoAchievableRate`. -/
theorem mimoAchievableRate_one_one {N : ℕ} (P_t σ_n : ℝ)
    (H : Matrix (Fin 1) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin 1) ℂ) :
    mimoAchievableRate P_t σ_n H Θ G (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ 1) =
      sisoAchievableRate P_t σ_n (H 0) Θ (fun i ↦ G i 0) := by
  have hW1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.of fun m (_ : Fin 1) ↦ (1 : Fin 1 → ℂ) m := by
    ext a b
    fin_cases a; fin_cases b
    simp
  have hG1 : G *ᵥ (1 : Fin 1 → ℂ) = fun i ↦ G i 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [hW1, mimoAchievableRate_singleUser, misoAchievableRate_eq_sisoAchievableRate, hG1]

/-- Feasible set of the joint multi-user MIMO beamforming problem `(P3.a)`
(`beamforming_design_mimo_A2`). -/
def IsMIMOFeasible {N M K : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) (lam : Fin K → ℝ) : Prop :=
  Θ ∈ nonDiagPhaseMatrices N ∧ IsUnitTBFColumns W ∧ IsSimplexPowerAlloc lam

theorem isMIMOFeasible_def {N M K : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) (lam : Fin K → ℝ) :
    IsMIMOFeasible Θ W lam =
      (Θ ∈ nonDiagPhaseMatrices N ∧ IsUnitTBFColumns W ∧ IsSimplexPowerAlloc lam) := by
  rfl

@[simp]
theorem isMIMOFeasible_iff {N M K : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    {W : Matrix (Fin M) (Fin K) ℂ} {lam : Fin K → ℝ} :
    IsMIMOFeasible Θ W lam ↔
      Θ ∈ nonDiagPhaseMatrices N ∧ IsUnitTBFColumns W ∧ IsSimplexPowerAlloc lam := by
  exact Iff.rfl

/-! ### Stage I: Sum-Channel-Gain QCQP `(P3.b1)`/`(P3.b2)` and SDR `(P3.b3)` -/

/-- Sum of squared cascaded channel gains across all $K$ users
$\sum_{k=1}^{K} \|\mathbf{h}_k^{\mathrm{H}}\widetilde{\mathbf{\Theta}}\mathbf{G}\|_2^2$
in `(P3.b1)` (`beamforming_design_mimo_A2_1`). -/
noncomputable def mimoSumChannelGain {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, ‖(H * Θ * G) k m‖ ^ 2

theorem mimoSumChannelGain_def {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    mimoSumChannelGain H Θ G = ∑ k : Fin K, ∑ m : Fin M, ‖(H * Θ * G) k m‖ ^ 2 := by
  rfl

theorem mimoSumChannelGain_nonneg {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    0 ≤ mimoSumChannelGain H Θ G :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Row-wise cascaded gain identity
$\sum_{k=1}^K \sum_{m=1}^M |(\mathbf{H}\mathbf{\Theta}\mathbf{G})_{k,m}|^2 =
\sum_{k=1}^K \|\mathbf{h}_k^{\mathrm{H}}\mathbf{\Theta}\mathbf{G}\|_2^2$. -/
theorem mimoSumChannelGain_eq_vecMul {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    mimoSumChannelGain H Θ G = ∑ k : Fin K, ∑ m : Fin M, ‖(H k ᵥ* (Θ * G)) m‖ ^ 2 := by
  rw [mimoSumChannelGain_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_assoc]
  rfl

/-- Per-user quadratic-form kernel matrix
$\mathbf{\Phi}_k = \mathrm{diag}\{\mathbf{h}_k^{\mathrm{H}}\mathbf{J}_r\}\mathbf{J}_t\mathbf{G}
\in \mathbb{C}^{N \times M}$ (`TAMS.tex:546`). -/
def mimoPhiMatrix {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (J_r J_t : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (k : Fin K) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.diagonal (H k ᵥ* J_r) * (J_t * G)

theorem mimoPhiMatrix_def {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (J_r J_t : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (k : Fin K) :
    mimoPhiMatrix H J_r J_t G k = Matrix.diagonal (H k ᵥ* J_r) * (J_t * G) := by
  rfl

@[simp]
theorem mimoPhiMatrix_apply {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (J_r J_t : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (k : Fin K) (i : Fin N) (m : Fin M) :
    mimoPhiMatrix H J_r J_t G k i m = (H k ᵥ* J_r) i * (J_t * G) i m := by
  rw [mimoPhiMatrix_def, Matrix.diagonal_mul]

/-- Aggregate Hermitian weight matrix
$\sum_{k=1}^{K} \mathbf{\Phi}_k \mathbf{\Phi}_k^{\mathrm{H}} \in \mathbb{C}^{N \times N}$
for the Stage I QCQP `(P3.b2)` and SDR `(P3.b3)` (`beamforming_design_miso_5`–
`beamforming_design_miso_7`). -/
def mimoSDRWeight {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (J_r J_t : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin K, mimoPhiMatrix H J_r J_t G k * (mimoPhiMatrix H J_r J_t G k)ᴴ

theorem mimoSDRWeight_def {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (J_r J_t : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    mimoSDRWeight H J_r J_t G =
      ∑ k : Fin K, mimoPhiMatrix H J_r J_t G k * (mimoPhiMatrix H J_r J_t G k)ᴴ := by
  rfl

/-- The aggregate SDR weight matrix $\sum_{k=1}^{K} \mathbf{\Phi}_k \mathbf{\Phi}_k^{\mathrm{H}}$
is positive semidefinite. -/
theorem mimoSDRWeight_posSemidef {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (J_r J_t : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    (mimoSDRWeight H J_r J_t G).PosSemidef := by
  rw [mimoSDRWeight_def]
  refine Finset.sum_induction _ (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Conjugate phase column vector
$\mathbf{q} = [e^{j\theta_1}, \dots, e^{j\theta_N}]^{\mathrm{H}} =
[e^{-j\theta_1}, \dots, e^{-j\theta_N}]^{\mathsf{T}}$ (`TAMS.tex:539`). -/
noncomputable def phaseConjVec {N : ℕ} (θ : Fin N → ℝ) : Fin N → ℂ :=
  fun i ↦ Complex.exp (-(Complex.I * (θ i : ℂ)))

theorem phaseConjVec_def {N : ℕ} (θ : Fin N → ℝ) :
    phaseConjVec θ = fun i ↦ Complex.exp (-(Complex.I * (θ i : ℂ))) := by
  rfl

@[simp]
theorem phaseConjVec_apply {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    phaseConjVec θ i = Complex.exp (-(Complex.I * (θ i : ℂ))) := by
  rfl

theorem star_phaseConjVec_apply {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    star (phaseConjVec θ) i = Complex.exp (Complex.I * (θ i : ℂ)) := by
  simp [phaseConjVec_apply, ← Complex.exp_conj]

/-- Complex quadratic-form identity `(\ref{beamforming_design_miso_5})`:
$\sum_{k=1}^{K} \|\mathbf{h}_k^{\mathrm{H}}\mathbf{J}_r\overline{\mathbf{\Theta}}\mathbf{J}_t
\mathbf{G}\|_2^2 = \mathbf{q}^{\mathrm{H}}\!\left(\sum_{k=1}^{K}\mathbf{\Phi}_k
\mathbf{\Phi}_k^{\mathrm{H}}\right)\mathbf{q}$. -/
theorem mimoSumChannelGain_eq_quadForm_complex {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (J_r J_t : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (θ : Fin N → ℝ) :
    (mimoSumChannelGain H (J_r * diagPhaseMatrix θ * J_t) G : ℂ) =
      star (phaseConjVec θ) ⬝ᵥ (mimoSDRWeight H J_r J_t G *ᵥ phaseConjVec θ) := by
  rw [mimoSumChannelGain_eq_vecMul, mimoSDRWeight_def, Complex.ofReal_sum]
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : ∀ m : Fin M,
      (H k ᵥ* (J_r * diagPhaseMatrix θ * J_t * G)) m =
        ∑ i : Fin N, star (phaseConjVec θ) i * mimoPhiMatrix H J_r J_t G k i m := by
    intro m
    have hassoc :
        (H k ᵥ* (J_r * diagPhaseMatrix θ * J_t * G)) m =
          ((H k ᵥ* J_r) ᵥ* (diagPhaseMatrix θ * (J_t * G))) m := by
      simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [hassoc, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mimoPhiMatrix_apply, star_phaseConjVec_apply, diagPhaseMatrix_def, Matrix.diagonal_mul]
    ring
  rw [Complex.ofReal_sum]
  have hnorm :
      ∑ m : Fin M, ((‖(H k ᵥ* (J_r * diagPhaseMatrix θ * J_t * G)) m‖ ^ 2 : ℝ) : ℂ) =
        ∑ m : Fin M,
          (H k ᵥ* (J_r * diagPhaseMatrix θ * J_t * G)) m *
            star ((H k ᵥ* (J_r * diagPhaseMatrix θ * J_t * G)) m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  simp_rw [hentry]
  simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, dotProduct,
    Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hss : (starRingEnd ℂ) (star (phaseConjVec θ) i) = phaseConjVec θ i := star_star _
  rw [hss]
  ring

/-- Real-part quadratic-form identity `(\ref{beamforming_design_miso_5})`. -/
theorem mimoSumChannelGain_eq_quadForm {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (J_r J_t : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (θ : Fin N → ℝ) :
    mimoSumChannelGain H (J_r * diagPhaseMatrix θ * J_t) G =
      (star (phaseConjVec θ) ⬝ᵥ (mimoSDRWeight H J_r J_t G *ᵥ phaseConjVec θ)).re := by
  have h := congr_arg Complex.re (mimoSumChannelGain_eq_quadForm_complex H J_r J_t G θ)
  simpa using h

/-- Imaginary part of the Stage I quadratic form vanishes identically. -/
theorem im_quadForm_mimoSDRWeight_eq_zero {N M K : ℕ} (H : Matrix (Fin K) (Fin N) ℂ)
    (J_r J_t : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (θ : Fin N → ℝ) :
    (star (phaseConjVec θ) ⬝ᵥ (mimoSDRWeight H J_r J_t G *ᵥ phaseConjVec θ)).im = 0 := by
  have h := congr_arg Complex.im (mimoSumChannelGain_eq_quadForm_complex H J_r J_t G θ)
  simpa using h.symm

/-! #### Sub-Optimal Sorting Permutation Matrices (`TAMS.tex:551`) -/

/-- Column-averaged BS-RIS channel element magnitudes
$[\mathbf{g}']_i = \frac{1}{M}\sum_{m=1}^{M} |[\mathbf{g}_m]_i|$ (`TAMS.tex:551`). -/
noncomputable def mimoMeanAbsCols {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (i : Fin N) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, ‖G i m‖

theorem mimoMeanAbsCols_def {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) :
    mimoMeanAbsCols G = fun i ↦ (1 / (M : ℝ)) * ∑ m : Fin M, ‖G i m‖ := by
  rfl

@[simp]
theorem mimoMeanAbsCols_apply {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (i : Fin N) :
    mimoMeanAbsCols G i = (1 / (M : ℝ)) * ∑ m : Fin M, ‖G i m‖ := by
  rfl

/-- User-averaged RIS-user channel element magnitudes
$[\mathbf{h}']_i = \frac{1}{K}\sum_{k=1}^{K} |[\mathbf{h}_k]_i|$ (`TAMS.tex:551`). -/
noncomputable def mimoMeanAbsRows {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℂ) (i : Fin N) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ‖H k i‖

theorem mimoMeanAbsRows_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℂ) :
    mimoMeanAbsRows H = fun i ↦ (1 / (K : ℝ)) * ∑ k : Fin K, ‖H k i‖ := by
  rfl

@[simp]
theorem mimoMeanAbsRows_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℂ) (i : Fin N) :
    mimoMeanAbsRows H i = (1 / (K : ℝ)) * ∑ k : Fin K, ‖H k i‖ := by
  rfl

/-- Sub-optimal left permutation matrix $\mathbf{J}_t$ sorting $\mathbf{g}'$ in ascending
order (`TAMS.tex:551`). -/
noncomputable def mimoSuboptLeftPerm {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  sortLeftPermMatrix (Tuple.sort (mimoMeanAbsCols G))

theorem mimoSuboptLeftPerm_def {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) :
    mimoSuboptLeftPerm G = sortLeftPermMatrix (Tuple.sort (mimoMeanAbsCols G)) := by
  rfl

/-- Sub-optimal right permutation matrix $\mathbf{J}_r$ sorting $\mathbf{h}'^{\mathrm{H}}$ in
ascending order (`TAMS.tex:551`). -/
noncomputable def mimoSuboptRightPerm {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  sortRightPermMatrix (Tuple.sort (mimoMeanAbsRows H))

theorem mimoSuboptRightPerm_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℂ) :
    mimoSuboptRightPerm H = sortRightPermMatrix (Tuple.sort (mimoMeanAbsRows H)) := by
  rfl

theorem mimoSuboptLeftPerm_mem_unitaryGroup {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) :
    mimoSuboptLeftPerm G ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [mimoSuboptLeftPerm_def, sortLeftPermMatrix_def]
  exact Matrix.permMatrix_mem_unitary _

theorem mimoSuboptRightPerm_mem_unitaryGroup {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℂ) :
    mimoSuboptRightPerm H ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [mimoSuboptRightPerm_def, sortRightPermMatrix_def]
  exact Matrix.permMatrix_mem_unitary _

/-- Left-multiplying $\mathbf{G}$ by `mimoSuboptLeftPerm G` sorts its column-averaged magnitudes
$\mathbf{g}'$ in ascending order. -/
theorem monotone_mimoMeanAbsCols_suboptLeftPerm {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) :
    Monotone (mimoMeanAbsCols (mimoSuboptLeftPerm G * G)) := by
  have heq : mimoMeanAbsCols (mimoSuboptLeftPerm G * G) =
      mimoMeanAbsCols G ∘ Tuple.sort (mimoMeanAbsCols G) := by
    ext i
    have hentry : ∀ m : Fin M,
        (mimoSuboptLeftPerm G * G) i m = G (Tuple.sort (mimoMeanAbsCols G) i) m := by
      intro m
      rw [mimoSuboptLeftPerm_def, sortLeftPermMatrix_def, Matrix.mul_apply]
      have hp : ∀ r : Fin N,
          ((Tuple.sort (mimoMeanAbsCols G)).permMatrix ℂ) i r =
            if r = Tuple.sort (mimoMeanAbsCols G) i then 1 else 0 := by
        intro r
        change PEquiv.toMatrix (Equiv.toPEquiv (Tuple.sort (mimoMeanAbsCols G))) i r = _
        rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        simp [eq_comm]
      simp_rw [hp]
      simp
    simp [mimoMeanAbsCols_apply, hentry]
  rw [heq]
  exact Tuple.monotone_sort (mimoMeanAbsCols G)

/-- Right-multiplying $\mathbf{H}$ by `mimoSuboptRightPerm H` sorts its user-averaged magnitudes
$\mathbf{h}'$ in ascending order. -/
theorem monotone_mimoMeanAbsRows_suboptRightPerm {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℂ) :
    Monotone (mimoMeanAbsRows (H * mimoSuboptRightPerm H)) := by
  have heq : mimoMeanAbsRows (H * mimoSuboptRightPerm H) =
      mimoMeanAbsRows H ∘ Tuple.sort (mimoMeanAbsRows H) := by
    ext i
    have hentry : ∀ k : Fin K,
        (H * mimoSuboptRightPerm H) k i = H k (Tuple.sort (mimoMeanAbsRows H) i) := by
      intro k
      rw [mimoSuboptRightPerm_def, sortRightPermMatrix_def, Matrix.mul_apply]
      have hp : ∀ r : Fin N,
          (((Tuple.sort (mimoMeanAbsRows H))⁻¹).permMatrix ℂ) r i =
            if r = Tuple.sort (mimoMeanAbsRows H) i then 1 else 0 := by
        intro r
        change PEquiv.toMatrix (Equiv.toPEquiv (Tuple.sort (mimoMeanAbsRows H))⁻¹) r i = _
        rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
        simp [eq_comm, (Tuple.sort (mimoMeanAbsRows H)).eq_symm_apply]
      simp_rw [hp]
      simp
    simp [mimoMeanAbsRows_apply, hentry]
  rw [heq]
  exact Tuple.monotone_sort (mimoMeanAbsRows H)

/-! #### Semidefinite Relaxation `(P3.b3)` and Rank-1 Extraction (`TAMS.tex:553–561`) -/

/-- Unit-modulus constraint $|[\mathbf{q}]_i| = 1$ for all $i \in \{1, \dots, N\}$ in `(P3.b2)`
(`beamforming_design_miso_6`). -/
def IsUnitModulusVec {N : ℕ} (q : Fin N → ℂ) : Prop :=
  ∀ i : Fin N, ‖q i‖ = 1

theorem isUnitModulusVec_def {N : ℕ} (q : Fin N → ℂ) :
    IsUnitModulusVec q = (∀ i : Fin N, ‖q i‖ = 1) := by
  rfl

@[simp]
theorem isUnitModulusVec_iff {N : ℕ} {q : Fin N → ℂ} :
    IsUnitModulusVec q ↔ ∀ i : Fin N, ‖q i‖ = 1 := by
  exact Iff.rfl

theorem isUnitModulusVec_phaseConjVec {N : ℕ} (θ : Fin N → ℝ) :
    IsUnitModulusVec (phaseConjVec θ) := by
  rw [isUnitModulusVec_iff]
  intro i
  rw [phaseConjVec_apply, show -(Complex.I * (θ i : ℂ)) = ((-θ i : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-θ i)

/-- Feasible set of the Stage I semidefinite relaxation `(P3.b3)` (`beamforming_design_miso_7`):
$\mathbf{Q} \succeq 0$ and $\mathbf{Q}_{i,i} = 1$ for all $i$. -/
def IsSDRFeasible {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Q.PosSemidef ∧ ∀ i : Fin N, Q i i = 1

theorem isSDRFeasible_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) :
    IsSDRFeasible Q = (Q.PosSemidef ∧ ∀ i : Fin N, Q i i = 1) := by
  rfl

@[simp]
theorem isSDRFeasible_iff {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} :
    IsSDRFeasible Q ↔ Q.PosSemidef ∧ ∀ i : Fin N, Q i i = 1 := by
  exact Iff.rfl

theorem IsSDRFeasible.posSemidef {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (h : IsSDRFeasible Q) : Q.PosSemidef :=
  h.1

theorem IsSDRFeasible.diag_eq_one {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (h : IsSDRFeasible Q) (i : Fin N) : Q i i = 1 :=
  h.2 i

/-- Every SDR-feasible matrix satisfies $|[\mathbf{Q}]_{i,i}| = 1$ (`beamforming_design_miso_7`).
-/
theorem IsSDRFeasible.norm_diag_eq_one {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (h : IsSDRFeasible Q) (i : Fin N) : ‖Q i i‖ = 1 := by
  rw [h.diag_eq_one i, norm_one]

/-- Linear SDR objective $\mathrm{Re}\,\mathrm{Tr}(\mathbf{M}\mathbf{Q})$ in `(P3.b3)`
(`beamforming_design_miso_7`). -/
noncomputable def sdrObjective {N : ℕ} (M Q : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (M * Q).trace.re

theorem sdrObjective_def {N : ℕ} (M Q : Matrix (Fin N) (Fin N) ℂ) :
    sdrObjective M Q = (M * Q).trace.re := by
  rfl

private lemma vecMulVec_star_eq_singleCol {N : ℕ} (q : Fin N → ℂ) :
    Matrix.vecMulVec q (star q) =
      (Matrix.of fun i (_ : Fin 1) ↦ q i) * (Matrix.of fun i (_ : Fin 1) ↦ q i)ᴴ := by
  ext i j
  simp [Matrix.vecMulVec, Matrix.mul_apply]

/-- For every unit-modulus vector $\mathbf{q}$, the lifted rank-$1$ matrix
$\mathbf{Q} = \mathbf{q}\mathbf{q}^{\mathrm{H}}$ is SDR-feasible. -/
theorem isSDRFeasible_vecMulVec_star {N : ℕ} {q : Fin N → ℂ} (hq : IsUnitModulusVec q) :
    IsSDRFeasible (Matrix.vecMulVec q (star q)) := by
  rw [isSDRFeasible_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [vecMulVec_star_eq_singleCol]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · simp only [Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq i]
    norm_num

/-- Every rank-$1$ outer product $\mathbf{q}\mathbf{q}^{\mathrm{H}}$ has matrix rank at most $1$.
-/
theorem rank_vecMulVec_star_le_one {N : ℕ} (q : Fin N → ℂ) :
    (Matrix.vecMulVec q (star q)).rank ≤ 1 := by
  rw [vecMulVec_star_eq_singleCol]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa using Matrix.rank_le_width (Matrix.of fun i (_ : Fin 1) ↦ q i))

/-- For $N \ge 1$ and unit-modulus $\mathbf{q}$, $\mathrm{Rank}(\mathbf{q}\mathbf{q}^{\mathrm{H}})
= 1$. -/
theorem rank_vecMulVec_star_eq_one {N : ℕ} (hN : 1 ≤ N) {q : Fin N → ℂ}
    (hq : IsUnitModulusVec q) :
    (Matrix.vecMulVec q (star q)).rank = 1 := by
  have hle := rank_vecMulVec_star_le_one q
  have hne : (Matrix.vecMulVec q (star q)).rank ≠ 0 := by
    intro h0
    have hbot : LinearMap.range (Matrix.vecMulVec q (star q)).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    let i₀ : Fin N := ⟨0, hN⟩
    have hmem : (Matrix.vecMulVec q (star q)).mulVecLin (Pi.single i₀ 1) ∈
        LinearMap.range (Matrix.vecMulVec q (star q)).mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    have h00 := congr_fun hmem i₀
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, Pi.zero_apply] at h00
    have hdiag := (isSDRFeasible_vecMulVec_star hq).diag_eq_one i₀
    rw [h00] at hdiag
    exact zero_ne_one hdiag
  omega

/-- Exact trace lifting $\mathrm{Tr}(\mathbf{M}\mathbf{q}\mathbf{q}^{\mathrm{H}}) =
\mathbf{q}^{\mathrm{H}}\mathbf{M}\mathbf{q}$ connecting `(P3.b2)` and `(P3.b3)`. -/
theorem sdrObjective_vecMulVec_star {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (q : Fin N → ℂ) :
    sdrObjective M (Matrix.vecMulVec q (star q)) = (star q ⬝ᵥ (M *ᵥ q)).re := by
  rw [sdrObjective_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- SDR relaxation dominance: any global maximizer $\mathbf{Q}_{\mathrm{opt}}$ of `(P3.b3)`
upper-bounds the Stage I QCQP objective $\mathbf{q}^{\mathrm{H}}\mathbf{M}\mathbf{q}$ over all
unit-modulus $\mathbf{q}$. -/
theorem quadForm_le_of_isMaxOn_sdrObjective {N : ℕ} {M Q_opt : Matrix (Fin N) (Fin N) ℂ}
    (hmax : IsMaxOn (sdrObjective M) {Q | IsSDRFeasible Q} Q_opt)
    {q : Fin N → ℂ} (hq : IsUnitModulusVec q) :
    (star q ⬝ᵥ (M *ᵥ q)).re ≤ sdrObjective M Q_opt := by
  rw [← sdrObjective_vecMulVec_star]
  exact hmax (isSDRFeasible_vecMulVec_star hq)

/-- Exact rank-$1$ factorization of any SDR-feasible matrix $\mathbf{Q}$ with
$\mathrm{Rank}(\mathbf{Q}) \le 1$ when $N \ge 1$. -/
theorem exists_unitModulusVec_of_isSDRFeasible_rank_le_one {N : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : IsSDRFeasible Q) (hrank : Q.rank ≤ 1) :
    ∃ q : Fin N → ℂ, IsUnitModulusVec q ∧ Q = Matrix.vecMulVec q (star q) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let q : Fin N → ℂ := fun i ↦ Q i i₀
  have hq0 : q i₀ = 1 := hQ.diag_eq_one i₀
  have hq_ne : q ≠ 0 := by
    intro h0
    have := congr_fun h0 i₀
    rw [hq0] at this
    exact one_ne_zero this
  have hq_mem : q ∈ LinearMap.range Q.mulVecLin := by
    refine ⟨Pi.single i₀ 1, ?_⟩
    ext i
    simp [q, Matrix.mulVec_single]
  have hspan_le : Submodule.span ℂ ({q} : Set (Fin N → ℂ)) ≤ LinearMap.range Q.mulVecLin :=
    (Submodule.span_singleton_le_iff_mem q _).mpr hq_mem
  have hfinrank_span : Module.finrank ℂ (Submodule.span ℂ ({q} : Set (Fin N → ℂ))) = 1 :=
    finrank_span_singleton hq_ne
  have hspan_eq : Submodule.span ℂ ({q} : Set (Fin N → ℂ)) = LinearMap.range Q.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le hspan_le ?_
    rw [hfinrank_span]
    exact hrank
  have hcol : ∀ j : Fin N, ∃ c : ℂ, ∀ i : Fin N, Q i j = c * q i := by
    intro j
    have hj_mem : (fun i ↦ Q i j) ∈ Submodule.span ℂ ({q} : Set (Fin N → ℂ)) := by
      rw [hspan_eq]
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec_single]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hj_mem
    exact ⟨c, fun i ↦ (congr_fun hc i).symm⟩
  have hQ_eq : Q = Matrix.vecMulVec q (star q) := by
    ext i j
    obtain ⟨c, hc⟩ := hcol j
    have hc_val : c = star (q j) := by
      have hi0 := hc i₀
      rw [hq0, mul_one] at hi0
      have hherm : star (Q j i₀) = Q i₀ j := by
        simpa using congr_fun (congr_fun hQ.posSemidef.isHermitian.eq i₀) j
      rw [← hi0, ← hherm]
    rw [hc i, hc_val, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply, mul_comm]
  refine ⟨q, ?_, hQ_eq⟩
  rw [isUnitModulusVec_iff]
  intro i
  have hdiag := hQ.diag_eq_one i
  rw [hQ_eq, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at hdiag
  have hsq : ‖q i‖ ^ 2 = 1 := by exact_mod_cast hdiag
  nlinarith [norm_nonneg (q i)]

/-- Exact phase-shift extraction and zero-relaxation-gap attainment: when $N \ge 1$ and an SDR
optimum $\mathbf{Q}_{\mathrm{opt}}$ has $\mathrm{Rank}(\mathbf{Q}_{\mathrm{opt}}) \le 1$,
there exist phases $\theta_i \in [0, 2\pi)$ such that
$\widetilde{\mathbf{\Theta}}_{\mathrm{opt}} = \mathbf{J}_r \mathrm{diag}\{e^{j\theta_1}, \dots,
e^{j\theta_N}\} \mathbf{J}_t \in \mathrm{nonDiagPhaseMatrices}\,N$ attains the exact SDR optimum
objective. -/
theorem exists_phase_attains_sdrOpt_of_rank_le_one {N M K : ℕ} (hN : 1 ≤ N)
    (H : Matrix (Fin K) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (σ_r σ_t : Equiv.Perm (Fin N)) {Q_opt : Matrix (Fin N) (Fin N) ℂ}
    (hQ : IsSDRFeasible Q_opt) (hrank : Q_opt.rank ≤ 1) :
    ∃ θ : Fin N → ℝ,
      (∀ i : Fin N, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      sortRightPermMatrix σ_r * diagPhaseMatrix θ * sortLeftPermMatrix σ_t ∈
        nonDiagPhaseMatrices N ∧
      mimoSumChannelGain H
          (sortRightPermMatrix σ_r * diagPhaseMatrix θ * sortLeftPermMatrix σ_t) G =
        sdrObjective (mimoSDRWeight H (sortRightPermMatrix σ_r) (sortLeftPermMatrix σ_t) G)
          Q_opt := by
  obtain ⟨q, hq, hQ_eq⟩ := exists_unitModulusVec_of_isSDRFeasible_rank_le_one hN hQ hrank
  let θ : Fin N → ℝ := fun i ↦ phaseWrap2Pi (Complex.arg (star (q i)))
  have hq_eq : phaseConjVec θ = q := by
    ext i
    refine star_injective ?_
    change star (phaseConjVec θ) i = star (q i)
    rw [star_phaseConjVec_apply, exp_I_mul_phaseWrap2Pi]
    have harg := Complex.norm_mul_exp_arg_mul_I (star (q i))
    have hnorm : ‖star (q i)‖ = 1 := by simpa using hq i
    rw [hnorm, Complex.ofReal_one, one_mul] at harg
    rw [mul_comm Complex.I]
    exact harg
  refine ⟨θ, fun i ↦ phaseWrap2Pi_mem_Ico _, ?_, ?_⟩
  · rw [sortRightPermMatrix_mul_diagPhaseMatrix_mul_sortLeftPermMatrix]
    exact nonDiagPhaseMatrix_mem_nonDiagPhaseMatrices _ _
  · rw [mimoSumChannelGain_eq_quadForm, hq_eq, hQ_eq, sdrObjective_vecMulVec_star]

/-- Index of a largest eigenvalue of a Hermitian matrix on a nonempty finite index set ($N \ge 1$).
-/
noncomputable def sdrTopEigenIndex {N : ℕ} (hN : 1 ≤ N) {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.IsHermitian) : Fin N :=
  (Finset.exists_max_image Finset.univ hQ.eigenvalues
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩).choose

/-- Top eigenvalue $\nu_1$ of a Hermitian matrix (`TAMS.tex:559`). -/
noncomputable def sdrTopEigenvalue {N : ℕ} (hN : 1 ≤ N) {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.IsHermitian) : ℝ :=
  hQ.eigenvalues (sdrTopEigenIndex hN hQ)

/-- Unit top eigenvector $\mathbf{q}_1$ associated with $\nu_1$ (`TAMS.tex:559`). -/
noncomputable def sdrTopEigenvector {N : ℕ} (hN : 1 ≤ N) {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.IsHermitian) : Fin N → ℂ :=
  fun r ↦ (hQ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) r (sdrTopEigenIndex hN hQ)

/-- Eigenvalue-decomposition rank-$1$ approximation vector
$\mathbf{q}_{\mathrm{opt}} = \sqrt{\nu_1}\mathbf{q}_1$ when
$\mathrm{Rank}(\mathbf{Q}_{\mathrm{opt}}) > 1$ (`TAMS.tex:559`). -/
noncomputable def sdrRankOneApproxVec {N : ℕ} (hN : 1 ≤ N) {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.IsHermitian) : Fin N → ℂ :=
  (Real.sqrt (sdrTopEigenvalue hN hQ) : ℂ) • sdrTopEigenvector hN hQ

theorem sdrTopEigenvalue_ge {N : ℕ} (hN : 1 ≤ N) {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.IsHermitian) (i : Fin N) :
    hQ.eigenvalues i ≤ sdrTopEigenvalue hN hQ :=
  (Finset.exists_max_image Finset.univ hQ.eigenvalues
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)

/-- The rank-$1$ spectral approximant
$\mathbf{q}_{\mathrm{opt}}\mathbf{q}_{\mathrm{opt}}^{\mathrm{H}}$ is dominated by $\mathbf{Q}$ in
the Loewner positive semidefinite order:
$\mathbf{Q} - \mathbf{q}_{\mathrm{opt}}\mathbf{q}_{\mathrm{opt}}^{\mathrm{H}} \succeq 0$. -/
theorem posSemidef_sub_vecMulVec_sdrRankOneApproxVec {N : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef) :
    (Q - Matrix.vecMulVec (sdrRankOneApproxVec hN hQ.isHermitian)
      (star (sdrRankOneApproxVec hN hQ.isHermitian))).PosSemidef := by
  let hH := hQ.isHermitian
  let i₀ := sdrTopEigenIndex hN hH
  let U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hspec : Q = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hν_nonneg : 0 ≤ hH.eigenvalues i₀ := hQ.eigenvalues_nonneg i₀
  have hrank1 :
      Matrix.vecMulVec (sdrRankOneApproxVec hN hH) (star (sdrRankOneApproxVec hN hH)) =
        U * Matrix.diagonal (fun i ↦ if i = i₀ then (hH.eigenvalues i₀ : ℂ) else 0) * Uᴴ := by
    ext r c
    have hmul :
        (U * Matrix.diagonal (fun i ↦ if i = i₀ then (hH.eigenvalues i₀ : ℂ) else 0) * Uᴴ) r c =
          U r i₀ * (hH.eigenvalues i₀ : ℂ) * star (U c i₀) := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hmul, Matrix.vecMulVec, Matrix.of_apply]
    dsimp [sdrRankOneApproxVec, sdrTopEigenvector, sdrTopEigenvalue, i₀, U]
    rw [map_mul, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (hH.eigenvalues i₀) : ℂ) * (Real.sqrt (hH.eigenvalues i₀) : ℂ)) =
        (hH.eigenvalues i₀ : ℂ) := by
      norm_cast
      rw [← sq, Real.sq_sqrt hν_nonneg]
    calc
      (Real.sqrt (hH.eigenvalues i₀) : ℂ) * U r i₀ *
          ((Real.sqrt (hH.eigenvalues i₀) : ℂ) * (starRingEnd ℂ) (U c i₀))
          = U r i₀ * ((Real.sqrt (hH.eigenvalues i₀) : ℂ) *
              (Real.sqrt (hH.eigenvalues i₀) : ℂ)) * (starRingEnd ℂ) (U c i₀) := by ring
      _ = U r i₀ * (hH.eigenvalues i₀ : ℂ) * star (U c i₀) := by rw [hsq]; rfl
  have hdiff :
      Q - Matrix.vecMulVec (sdrRankOneApproxVec hN hH) (star (sdrRankOneApproxVec hN hH)) =
        U * Matrix.diagonal (fun i ↦
          ((if i = i₀ then 0 else hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    calc
      Q - Matrix.vecMulVec (sdrRankOneApproxVec hN hH) (star (sdrRankOneApproxVec hN hH))
          = (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) -
              (U * Matrix.diagonal (fun i ↦ if i = i₀ then (hH.eigenvalues i₀ : ℂ) else 0) *
                Uᴴ) := congrArg₂ (· - ·) hspec hrank1
      _ = U * (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) -
            Matrix.diagonal (fun i ↦ if i = i₀ then (hH.eigenvalues i₀ : ℂ) else 0)) * Uᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * Matrix.diagonal (fun i ↦
            ((if i = i₀ then 0 else hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              by_cases hi : i = i₀ <;> simp [hi]
            · simp [hij]
  rw [hdiff]
  have hdiag_psd :
      (Matrix.diagonal (fun i : Fin N ↦
        ((if i = i₀ then 0 else hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases hi : i = i₀
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      exact complex_ofReal_nonneg (hQ.eigenvalues_nonneg i)
  exact hdiag_psd.mul_mul_conjTranspose_same U

/-- Monotonicity of `sdrObjective` under the spectral rank-$1$ approximation when
$\mathbf{M} \succeq 0$. -/
theorem sdrObjective_vecMulVec_sdrRankOneApproxVec_le {N : ℕ} (hN : 1 ≤ N)
    {M Q : Matrix (Fin N) (Fin N) ℂ} (hM : M.PosSemidef) (hQ : Q.PosSemidef) :
    sdrObjective M
        (Matrix.vecMulVec (sdrRankOneApproxVec hN hQ.isHermitian)
          (star (sdrRankOneApproxVec hN hQ.isHermitian))) ≤
      sdrObjective M Q := by
  let Q₁ := Matrix.vecMulVec (sdrRankOneApproxVec hN hQ.isHermitian)
    (star (sdrRankOneApproxVec hN hQ.isHermitian))
  have hsub_psd : (Q - Q₁).PosSemidef := posSemidef_sub_vecMulVec_sdrRankOneApproxVec hN hQ
  let hH := hsub_psd.isHermitian
  let U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hspec : Q - Q₁ = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have htrace_sub :
      sdrObjective M Q - sdrObjective M Q₁ =
        ∑ i : Fin N, ((Uᴴ * M * U) i i).re * hH.eigenvalues i := by
    calc
      sdrObjective M Q - sdrObjective M Q₁
          = (M * (Q - Q₁)).trace.re := by
              rw [sdrObjective_def, sdrObjective_def, ← Complex.sub_re, ← Matrix.trace_sub,
                ← Matrix.mul_sub]
      _ = (M * (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ)).trace.re :=
            congrArg (fun X ↦ (M * X).trace.re) hspec
      _ = ((Uᴴ * M * U) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace.re := by
            congr 1
            calc
              (M * (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ)).trace
                  = ((M * U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))) * Uᴴ).trace := by
                    simp [Matrix.mul_assoc]
              _ = (Uᴴ * (M * U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)))).trace :=
                    Matrix.trace_mul_comm _ _
              _ = ((Uᴴ * M * U) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace := by
                    simp [Matrix.mul_assoc]
      _ = ∑ i : Fin N, ((Uᴴ * M * U) i i).re * hH.eigenvalues i := by
            rw [Matrix.trace, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hnonneg : 0 ≤ sdrObjective M Q - sdrObjective M Q₁ := by
    rw [htrace_sub]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hdiag_nonneg : 0 ≤ ((Uᴴ * M * U) i i).re :=
      (Complex.nonneg_iff.mp (hM.conjTranspose_mul_mul_same U).diag_nonneg).1
    exact mul_nonneg hdiag_nonneg (hsub_psd.eigenvalues_nonneg i)
  linarith

/-! ### Stage II: SVD Eigenchannel Decoupling and Water-Filling Optimality (`TAMS.tex:562–569`) -/

/-- Optimal active transmit beamforming matrix $\mathbf{W}_{\mathrm{opt}} = \mathbf{V}^{(1:K)}
\in \mathbb{C}^{M \times K}$ formed by the first $K$ columns of the right singular matrix
$\mathbf{V} \in \mathrm{U}(M)$ when $K \le M$ (`TAMS.tex:562`). -/
def svdTBFMatrix {M K : ℕ} (V : Matrix (Fin M) (Fin M) ℂ) (hKM : K ≤ M) :
    Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ V m ⟨k.1, Nat.lt_of_lt_of_le k.2 hKM⟩

theorem svdTBFMatrix_def {M K : ℕ} (V : Matrix (Fin M) (Fin M) ℂ) (hKM : K ≤ M) :
    svdTBFMatrix V hKM = Matrix.of fun m k ↦ V m ⟨k.1, Nat.lt_of_lt_of_le k.2 hKM⟩ := by
  rfl

@[simp]
theorem svdTBFMatrix_apply {M K : ℕ} (V : Matrix (Fin M) (Fin M) ℂ) (hKM : K ≤ M)
    (m : Fin M) (k : Fin K) :
    svdTBFMatrix V hKM m k = V m ⟨k.1, Nat.lt_of_lt_of_le k.2 hKM⟩ := by
  rfl

/-- Semi-unitarity $\mathbf{W}_{\mathrm{opt}}^{\mathrm{H}} \mathbf{W}_{\mathrm{opt}} =
\mathbf{I}_K$ of the truncated right singular matrix $\mathbf{V}^{(1:K)}$. -/
theorem conjTranspose_svdTBFMatrix_mul_self {M K : ℕ} {V : Matrix (Fin M) (Fin M) ℂ}
    (hV : V ∈ unitary (Matrix (Fin M) (Fin M) ℂ)) (hKM : K ≤ M) :
    (svdTBFMatrix V hKM)ᴴ * svdTBFMatrix V hKM = 1 := by
  have hVV : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hV).1
  ext k₁ k₂
  have hEntry := congr_fun (congr_fun hVV ⟨k₁.1, Nat.lt_of_lt_of_le k₁.2 hKM⟩)
    ⟨k₂.1, Nat.lt_of_lt_of_le k₂.2 hKM⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, svdTBFMatrix_apply] at hEntry ⊢
  by_cases hk : k₁ = k₂
  · subst hk
    simpa using hEntry
  · have hne : (⟨k₁.1, Nat.lt_of_lt_of_le k₁.2 hKM⟩ : Fin M) ≠
        ⟨k₂.1, Nat.lt_of_lt_of_le k₂.2 hKM⟩ := by
      intro h
      exact hk (Fin.ext (congr_arg (Fin.val : Fin M → ℕ) h))
    rw [Matrix.one_apply_ne hne] at hEntry
    rw [Matrix.one_apply_ne hk]
    exact hEntry

/-- Every truncated right singular matrix $\mathbf{W}_{\mathrm{opt}} = \mathbf{V}^{(1:K)}$
satisfies the unit-norm TBF column constraint $\|\mathbf{w}_k\|_2 = 1$ in `(P3.a)`. -/
theorem isUnitTBFColumns_svdTBFMatrix {M K : ℕ} {V : Matrix (Fin M) (Fin M) ℂ}
    (hV : V ∈ unitary (Matrix (Fin M) (Fin M) ℂ)) (hKM : K ≤ M) :
    IsUnitTBFColumns (svdTBFMatrix V hKM) := by
  rw [isUnitTBFColumns_iff]
  intro k
  have hEntry := congr_fun (congr_fun (conjTranspose_svdTBFMatrix_mul_self hV hKM) k) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    RCLike.star_def] at hEntry
  have hsum :
      (∑ m : Fin M, starRingEnd ℂ (svdTBFMatrix V hKM m k) * svdTBFMatrix V hKM m k) =
        ((∑ m : Fin M, ‖svdTBFMatrix V hKM m k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum] at hEntry
  exact_mod_cast hEntry

/-- Exact Stage II SVD eigenchannel diagonalization: for
$\mathbf{H}_{\mathrm{equ}} = \mathbf{U}\mathbf{\Sigma}\mathbf{V}^{\mathrm{H}}$ and
$\mathbf{W}_{\mathrm{opt}} = \mathbf{V}^{(1:K)}$ ($K \le M$),
$\mathbf{H}_{\mathrm{equ}}\mathbf{W}_{\mathrm{opt}}\mathbf{\Lambda}
\mathbf{W}_{\mathrm{opt}}^{\mathrm{H}}\mathbf{H}_{\mathrm{equ}}^{\mathrm{H}} =
\mathbf{U}\,\mathrm{diag}(\lambda_1\sigma_1^2, \dots,
\lambda_K\sigma_K^2)\,\mathbf{U}^{\mathrm{H}}$.
-/
theorem svd_eigenchannel_diagonalization {M K : ℕ}
    {H_equ : Matrix (Fin K) (Fin M) ℂ} {U : Matrix (Fin K) (Fin K) ℂ}
    {V : Matrix (Fin M) (Fin M) ℂ} {σ : Fin (min K M) → ℝ}
    (hV : V ∈ unitary (Matrix (Fin M) (Fin M) ℂ)) (hKM : K ≤ M)
    (hsvd : H_equ = U * Matrix.rectDiagonal K M (fun i ↦ (σ i : ℂ)) * Vᴴ)
    (lam : Fin K → ℝ) :
    H_equ * mimoTransmitCov (svdTBFMatrix V hKM) lam * H_equᴴ =
      U * Matrix.diagonal (fun k : Fin K ↦
        ((lam k * (σ ⟨k.1, Nat.lt_min.mpr ⟨k.2, Nat.lt_of_lt_of_le k.2 hKM⟩⟩) ^ 2 : ℝ) : ℂ)) *
        Uᴴ := by
  have hVV : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hV).1
  let σK : Fin K → ℝ := fun k ↦ σ ⟨k.1, Nat.lt_min.mpr ⟨k.2, Nat.lt_of_lt_of_le k.2 hKM⟩⟩
  have hHW : H_equ * svdTBFMatrix V hKM = U * Matrix.diagonal (fun k ↦ (σK k : ℂ)) := by
    rw [hsvd, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    ext j k
    have hVW : (Vᴴ * svdTBFMatrix V hKM) =
        Matrix.of fun m (k' : Fin K) ↦ if m.1 = k'.1 then (1 : ℂ) else 0 := by
      ext m k'
      have hEntry := congr_fun (congr_fun hVV m) ⟨k'.1, Nat.lt_of_lt_of_le k'.2 hKM⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, svdTBFMatrix_apply,
        Matrix.of_apply] at hEntry ⊢
      by_cases hmk : m.1 = k'.1
      · have hm : m = ⟨k'.1, Nat.lt_of_lt_of_le k'.2 hKM⟩ := Fin.ext hmk
        subst hm
        simpa using hEntry
      · have hm : m ≠ ⟨k'.1, Nat.lt_of_lt_of_le k'.2 hKM⟩ :=
          fun h ↦ hmk (congr_arg (Fin.val : Fin M → ℕ) h)
        rw [Matrix.one_apply_ne hm] at hEntry
        simp only [hmk, ↓reduceIte]
        exact hEntry
    rw [hVW, Matrix.mul_apply]
    simp only [Matrix.rectDiagonal_def, Matrix.of_apply, Matrix.diagonal_apply, σK]
    rw [Finset.sum_eq_single ⟨k.1, Nat.lt_of_lt_of_le k.2 hKM⟩]
    · by_cases hjk : j = k
      · subst hjk
        simp [Nat.lt_of_lt_of_le j.2 hKM]
      · have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
        simp [hjk, hne]
    · intro m _ hm
      have hmk : m.1 ≠ k.1 := fun h ↦ hm (Fin.ext h)
      simp [hmk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  calc
    H_equ * mimoTransmitCov (svdTBFMatrix V hKM) lam * H_equᴴ
        = (H_equ * svdTBFMatrix V hKM) * powerDiagMatrix lam *
            (H_equ * svdTBFMatrix V hKM)ᴴ := by
          rw [mimoTransmitCov_def, Matrix.conjTranspose_mul]
          simp [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (fun k ↦ (σK k : ℂ))) * powerDiagMatrix lam *
          (Matrix.diagonal (fun k ↦ ((σK k : ℝ) : ℂ)) * Uᴴ) := by
          rw [hHW, Matrix.conjTranspose_mul]
          congr 1
          congr 1
          ext a b
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, RCLike.star_def,
              Complex.conj_ofReal]
          · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hab,
              Matrix.diagonal_apply_ne _ (Ne.symm hab), star_zero]
    _ = U * (Matrix.diagonal (fun k ↦ (σK k : ℂ)) * powerDiagMatrix lam *
          Matrix.diagonal (fun k ↦ (σK k : ℂ))) * Uᴴ := by
          simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun k ↦ ((lam k * (σK k) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          congr 2
          ext a b
          rw [powerDiagMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq]
            push_cast
            ring
          · simp [hab]

/-- Parallel eigenchannel rate decoupling (`TAMS.tex:562–569`): under
$\mathbf{W}_{\mathrm{opt}} = \mathbf{V}^{(1:K)}$, the multi-user MIMO achievable rate decomposes
into the sum of $K$ parallel scalar subchannel rates
$R_{\mathrm{MIMO}} = \sum_{k=1}^{K} \log_2\!\left(1 + \frac{P_t}{\sigma_n^2}\sigma_k^2
\lambda_k\right)$. -/
theorem mimoAchievableRate_svdTBFMatrix {N M K : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {U : Matrix (Fin K) (Fin K) ℂ}
    {V : Matrix (Fin M) (Fin M) ℂ} {σ : Fin (min K M) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin K) (Fin K) ℂ))
    (hV : V ∈ unitary (Matrix (Fin M) (Fin M) ℂ)) (hKM : K ≤ M)
    (hsvd : mimoEquivalentChannel H Θ G =
      U * Matrix.rectDiagonal K M (fun i ↦ (σ i : ℂ)) * Vᴴ)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    mimoAchievableRate P_t σ_n H Θ G (svdTBFMatrix V hKM) lam =
      ∑ k : Fin K, Real.logb 2
        (1 + (P_t / σ_n ^ 2) *
          (σ ⟨k.1, Nat.lt_min.mpr ⟨k.2, Nat.lt_of_lt_of_le k.2 hKM⟩⟩) ^ 2 * lam k) := by
  let σK : Fin K → ℝ := fun k ↦ σ ⟨k.1, Nat.lt_min.mpr ⟨k.2, Nat.lt_of_lt_of_le k.2 hKM⟩⟩
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2
  have hdiag_mat :
      mimoRateMatrix P_t σ_n H Θ G (svdTBFMatrix V hKM) lam =
        U * Matrix.diagonal (fun k : Fin K ↦
          ((1 + (P_t / σ_n ^ 2) * (σK k) ^ 2 * lam k : ℝ) : ℂ)) * Uᴴ := by
    rw [mimoRateMatrix_def, svd_eigenchannel_diagonalization hV hKM hsvd lam]
    calc
      1 + ((P_t / σ_n ^ 2 : ℝ) : ℂ) •
          (U * Matrix.diagonal (fun k ↦ ((lam k * (σK k) ^ 2 : ℝ) : ℂ)) * Uᴴ)
          = U * 1 * Uᴴ +
              U * (((P_t / σ_n ^ 2 : ℝ) : ℂ) •
                Matrix.diagonal (fun k ↦ ((lam k * (σK k) ^ 2 : ℝ) : ℂ))) * Uᴴ := by
              rw [Matrix.mul_one, hUU]
              simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
      _ = U * (1 + ((P_t / σ_n ^ 2 : ℝ) : ℂ) •
            Matrix.diagonal (fun k ↦ ((lam k * (σK k) ^ 2 : ℝ) : ℂ))) * Uᴴ := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun k ↦
            ((1 + (P_t / σ_n ^ 2) * (σK k) ^ 2 * lam k : ℝ) : ℂ)) * Uᴴ := by
            congr 2
            ext a b
            by_cases hab : a = b
            · subst hab
              simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
                Matrix.diagonal_apply_eq, smul_eq_mul]
              push_cast
              ring
            · simp [hab]
  have hdet :
      (mimoRateMatrix P_t σ_n H Θ G (svdTBFMatrix V hKM) lam).det =
        ((∏ k : Fin K, (1 + (P_t / σ_n ^ 2) * (σK k) ^ 2 * lam k) : ℝ) : ℂ) := by
    rw [hdiag_mat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
    simp [Complex.ofReal_prod]
  rw [mimoAchievableRate_def, hdet, Complex.ofReal_re, Real.logb_prod]
  intro k _
  have hterm : 0 ≤ (P_t / σ_n ^ 2) * (σK k) ^ 2 * lam k :=
    mul_nonneg (mul_nonneg (div_nonneg hPt (sq_nonneg σ_n)) (sq_nonneg _)) (hlam k)
  linarith

/-- Water-filling power allocation $\lambda_k^{\mathrm{opt}} = \max\!\left(0, \frac{1}{\mu} -
\frac{\sigma_n^2}{P_t \sigma_k^2}\right)$ for Stage II (`TAMS.tex:562`). -/
noncomputable def mimoWaterfillingAlloc {K : ℕ} (P_t σ_n : ℝ) (σK : Fin K → ℝ) (μ : ℝ) :
    Fin K → ℝ :=
  Optimization.waterfillingAlloc (fun _ ↦ 1) (fun k ↦ (P_t / σ_n ^ 2) * (σK k) ^ 2) μ

theorem mimoWaterfillingAlloc_def {K : ℕ} (P_t σ_n : ℝ) (σK : Fin K → ℝ) (μ : ℝ) :
    mimoWaterfillingAlloc P_t σ_n σK μ =
      Optimization.waterfillingAlloc (fun _ ↦ 1) (fun k ↦ (P_t / σ_n ^ 2) * (σK k) ^ 2) μ := by
  rfl

/-- Existence and uniqueness of the water-filling Lagrange multiplier $\mu > 0$ satisfying
$\sum_{k=1}^{K} \lambda_k^{\mathrm{opt}}(\mu) = 1$ when $K \ge 1$, $P_t > 0$, $\sigma_n \ne 0$,
and $\sigma_k > 0$. -/
theorem existsUnique_mimoWaterLevel {K : ℕ} (hK : 1 ≤ K) {P_t σ_n : ℝ}
    (hPt : 0 < P_t) (hσn : σ_n ≠ 0) {σK : Fin K → ℝ} (hσ : ∀ k : Fin K, 0 < σK k) :
    ∃! μ : ℝ, 0 < μ ∧ IsSimplexPowerAlloc (mimoWaterfillingAlloc P_t σ_n σK μ) := by
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hg : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < (P_t / σ_n ^ 2) * (σK k) ^ 2 :=
    fun k _ ↦ mul_pos (div_pos hPt (sq_pos_iff.mpr hσn)) (sq_pos_of_pos (hσ k))
  obtain ⟨μ, ⟨hμ_pos, hμ_tot⟩, huniq⟩ :=
    Optimization.existsUnique_waterLevel hs (fun _ _ ↦ zero_lt_one) hg zero_lt_one
  simp only [isSimplexPowerAlloc_iff, mimoWaterfillingAlloc_def, Optimization.sum_waterfillingAlloc]
  refine ⟨μ, ⟨hμ_pos, fun k ↦ Optimization.waterfillingAlloc_nonneg _ _ _ k, hμ_tot⟩, ?_⟩
  rintro μ' ⟨hμ'_pos, _, hμ'_sum⟩
  exact huniq μ' ⟨hμ'_pos, hμ'_sum⟩

/-- Global optimality and uniqueness of water-filling power allocation over the simplex
$\{\boldsymbol{\lambda} \mid \lambda_k \ge 0,\ \sum_{k=1}^K \lambda_k = 1\}$ (`TAMS.tex:562`).
-/
theorem isMaxOn_mimoAchievableRate_mimoWaterfillingAlloc {N M K : ℕ}
    {P_t σ_n : ℝ} (hPt : 0 < P_t) (hσn : σ_n ≠ 0)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {U : Matrix (Fin K) (Fin K) ℂ}
    {V : Matrix (Fin M) (Fin M) ℂ} {σ : Fin (min K M) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin K) (Fin K) ℂ))
    (hV : V ∈ unitary (Matrix (Fin M) (Fin M) ℂ)) (hKM : K ≤ M)
    (hsvd : mimoEquivalentChannel H Θ G =
      U * Matrix.rectDiagonal K M (fun i ↦ (σ i : ℂ)) * Vᴴ)
    (hσ : ∀ k : Fin K, 0 < σ ⟨k.1, Nat.lt_min.mpr ⟨k.2, Nat.lt_of_lt_of_le k.2 hKM⟩⟩)
    {μ : ℝ} (hμ : 0 < μ)
    (hμ_simp : IsSimplexPowerAlloc
      (mimoWaterfillingAlloc P_t σ_n
        (fun k : Fin K ↦ σ ⟨k.1, Nat.lt_min.mpr ⟨k.2, Nat.lt_of_lt_of_le k.2 hKM⟩⟩) μ)) :
    let σK : Fin K → ℝ := fun k ↦ σ ⟨k.1, Nat.lt_min.mpr ⟨k.2, Nat.lt_of_lt_of_le k.2 hKM⟩⟩
    IsMaxOn (mimoAchievableRate P_t σ_n H Θ G (svdTBFMatrix V hKM))
      {lam | IsSimplexPowerAlloc lam} (mimoWaterfillingAlloc P_t σ_n σK μ) ∧
      ∀ lam : Fin K → ℝ, IsSimplexPowerAlloc lam →
        mimoAchievableRate P_t σ_n H Θ G (svdTBFMatrix V hKM) lam =
          mimoAchievableRate P_t σ_n H Θ G (svdTBFMatrix V hKM)
            (mimoWaterfillingAlloc P_t σ_n σK μ) →
        lam = mimoWaterfillingAlloc P_t σ_n σK μ := by
  intro σK
  let g : Fin K → ℝ := fun k ↦ (P_t / σ_n ^ 2) * (σK k) ^ 2
  have hg : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < g k :=
    fun k _ ↦ mul_pos (div_pos hPt (sq_pos_iff.mpr hσn)) (sq_pos_of_pos (hσ k))
  have htot : Optimization.waterLevelTotal (fun _ : Fin K ↦ 1) g Finset.univ μ = 1 := by
    rw [← Optimization.sum_waterfillingAlloc]
    exact hμ_simp.sum_eq_one
  have hmax := Optimization.isMaxOn_waterfillingAlloc_logb
    (fun _ _ ↦ zero_lt_one) hg hμ htot
  refine ⟨fun lam hlam ↦ ?_, fun lam hlam heq ↦ ?_⟩
  · dsimp only [Set.mem_ofPred_eq]
    have hfeas : lam ∈ {p : Fin K → ℝ |
        (∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ p k) ∧ ∑ k ∈ Finset.univ, p k ≤ 1} :=
      ⟨fun k _ ↦ hlam.nonneg k, le_of_eq hlam.sum_eq_one⟩
    have hstep :
        (∑ k ∈ Finset.univ, (1 : ℝ) * Real.logb 2 (1 + g k * lam k)) ≤
          ∑ k ∈ Finset.univ,
            (1 : ℝ) * Real.logb 2 (1 + g k * Optimization.waterfillingAlloc (fun _ ↦ 1) g μ k) :=
      hmax hfeas
    rw [mimoAchievableRate_svdTBFMatrix hPt.le σ_n H Θ G hU hV hKM hsvd hlam.nonneg,
      mimoAchievableRate_svdTBFMatrix hPt.le σ_n H Θ G hU hV hKM hsvd hμ_simp.nonneg]
    simpa [g, σK, mimoWaterfillingAlloc_def, mul_comm, mul_left_comm, mul_assoc] using hstep
  · have hfeas : lam ∈ {p : Fin K → ℝ |
        (∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ p k) ∧ ∑ k ∈ Finset.univ, p k ≤ 1} :=
      ⟨fun k _ ↦ hlam.nonneg k, le_of_eq hlam.sum_eq_one⟩
    have hlam_eq :
        (∑ k ∈ Finset.univ, (1 : ℝ) * Real.logb 2 (1 + g k * lam k)) =
          ∑ k ∈ Finset.univ,
            (1 : ℝ) * Real.logb 2 (1 + g k * Optimization.waterfillingAlloc (fun _ ↦ 1) g μ k) := by
      have h1 := mimoAchievableRate_svdTBFMatrix hPt.le σ_n H Θ G hU hV hKM hsvd hlam.nonneg
      have h2 := mimoAchievableRate_svdTBFMatrix hPt.le σ_n H Θ G hU hV hKM hsvd hμ_simp.nonneg
      have h3 := h1.symm.trans (heq.trans h2)
      simpa [g, σK, mimoWaterfillingAlloc_def, mul_comm, mul_left_comm, mul_assoc] using h3
    have hmax_lam :
        IsMaxOn (fun q : Fin K → ℝ ↦ ∑ k ∈ Finset.univ, (1 : ℝ) * Real.logb 2 (1 + g k * q k))
          {q | (∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ q k) ∧ ∑ k ∈ Finset.univ, q k ≤ 1}
          lam := by
      intro q hq
      have hq_step :
          (∑ k ∈ Finset.univ, (1 : ℝ) * Real.logb 2 (1 + g k * q k)) ≤
            ∑ k ∈ Finset.univ,
              (1 : ℝ) * Real.logb 2 (1 + g k * Optimization.waterfillingAlloc (fun _ ↦ 1) g μ k) :=
        hmax hq
      dsimp only [Set.mem_ofPred_eq]
      linarith
    have heqOn := Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb
      (fun _ _ ↦ zero_lt_one) hg hμ htot hfeas hmax_lam
    ext k
    exact heqOn (Finset.mem_univ k)

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness confirming that all Stage I and Stage II hypotheses on a
$2 \times 2 \times 2$ multi-user MIMO RIS system ($N = 2, M = 2, K = 2$, $P_t = 1$,
$\sigma_n = 1$, $\mathbf{H} = \mathbf{I}_2$, $\mathbf{G} = \mathbf{I}_2$,
$\widetilde{\mathbf{\Theta}} = \mathbf{I}_2$, $\mathbf{W}_{\mathrm{opt}} = \mathbf{I}_2$,
$\boldsymbol{\lambda}_{\mathrm{opt}} = (\frac{1}{2}, \frac{1}{2})$, $\mu = \frac{2}{3}$) are
simultaneously satisfied with strictly positive sum channel gain and achievable rate. -/
theorem exists_mimo_twoStage_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (Θ : Matrix (Fin 2) (Fin 2) ℂ)
      (G : Matrix (Fin 2) (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ)
      (lam : Fin 2 → ℝ) (μ : ℝ),
      IsMIMOFeasible Θ W lam ∧
      0 < μ ∧
      lam = mimoWaterfillingAlloc 1 1 (fun _ : Fin 2 ↦ 1) μ ∧
      0 < mimoSumChannelGain H Θ G ∧
      0 < mimoAchievableRate 1 1 H Θ G W lam ∧
      IsMaxOn (mimoAchievableRate 1 1 H Θ G W) {lam' | IsSimplexPowerAlloc lam'} lam := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Θ₀ : Matrix (Fin 2) (Fin 2) ℂ := nonDiagPhaseMatrix 1 0
  let μ₀ : ℝ := 2 / 3
  let lam₀ : Fin 2 → ℝ := mimoWaterfillingAlloc 1 1 (fun _ : Fin 2 ↦ 1) μ₀
  have hΘ₀ : Θ₀ = I₂ := by
    simp [Θ₀, I₂, nonDiagPhaseMatrix_one]
  have hW_eq : svdTBFMatrix I₂ (le_rfl : 2 ≤ 2) = I₂ := by
    ext m k
    fin_cases m <;> fin_cases k <;> simp [I₂, svdTBFMatrix_apply]
  have hlam₀_val : ∀ k : Fin 2, lam₀ k = 1 / 2 := by
    intro k
    simp only [lam₀, mimoWaterfillingAlloc_def, Optimization.waterfillingAlloc_apply, μ₀]
    norm_num
  have hlam₀_simp : IsSimplexPowerAlloc lam₀ := by
    rw [isSimplexPowerAlloc_iff]
    refine ⟨fun k ↦ by rw [hlam₀_val]; norm_num, ?_⟩
    simp [hlam₀_val]
  have hI₂_unit : I₂ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := Submonoid.one_mem _
  have hsvd : mimoEquivalentChannel I₂ Θ₀ I₂ =
      I₂ * Matrix.rectDiagonal 2 2 (fun _ : Fin (min 2 2) ↦ ((1 : ℝ) : ℂ)) * I₂ᴴ := by
    ext i j
    rw [mimoEquivalentChannel_def, hΘ₀]
    fin_cases i <;> fin_cases j <;> simp [I₂, Matrix.rectDiagonal_def, Matrix.of_apply]
  refine ⟨I₂, Θ₀, I₂, I₂, lam₀, μ₀, ?_, by norm_num, rfl, ?_, ?_, ?_⟩
  · rw [isMIMOFeasible_iff]
    refine ⟨nonDiagPhaseMatrix_mem_nonDiagPhaseMatrices 1 0, ?_, hlam₀_simp⟩
    rw [← hW_eq]
    exact isUnitTBFColumns_svdTBFMatrix hI₂_unit le_rfl
  · rw [mimoSumChannelGain_def, hΘ₀, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [I₂]
  · have hrate := mimoAchievableRate_svdTBFMatrix zero_le_one 1 I₂ Θ₀ I₂ hI₂_unit hI₂_unit
      le_rfl hsvd hlam₀_simp.nonneg
    rw [hW_eq] at hrate
    rw [hrate, Fin.sum_univ_two]
    simp only [hlam₀_val]
    have hpos : 0 < Real.logb 2 (1 + 1 / 1 ^ 2 * 1 ^ 2 * (1 / 2)) :=
      Real.logb_pos (by norm_num) (by norm_num)
    linarith
  · have hopt := (isMaxOn_mimoAchievableRate_mimoWaterfillingAlloc zero_lt_one one_ne_zero
      I₂ Θ₀ I₂ hI₂_unit hI₂_unit le_rfl hsvd (fun _ ↦ zero_lt_one) (by norm_num : 0 < μ₀)
      hlam₀_simp).1
    rw [hW_eq] at hopt
    exact hopt

end Papers.arxiv_2203_08184
