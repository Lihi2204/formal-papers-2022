module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Performance of Downlink and Uplink Integrated Sensing and Communications (ISAC) Systems",
   arXiv:2202.06207 (v2), https://arxiv.org/abs/2202.06207. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2202_06207.SystemModel
public import Papers.arxiv_2202_06207.GaussianMI

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Downlink ISAC and FDSAC Performance Analysis

This module formalizes the high-SNR outage probability, diversity order, ergodic communication
rate (ECR), radar sensing mutual information, water-filling maximal sensing rate (SR), and
frequency-division sensing and communications (FDSAC) performance benchmarks for downlink
integrated sensing and communications (D-ISAC) systems of Ouyang, Liu, and Yang
(arXiv:2202.06207v2), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_06207.downlinkOutageProb_isBigO` and
  `Papers.arxiv_2202_06207.downlinkDiversityOrder` — high-SNR decay
  $P_{\mathrm{d}} = \mathcal{O}(p_{\mathrm{c}}^{-MK})$ and communication diversity order $KM$
  under common positive-definite spatial correlation $\mathbf{R}_k = \mathbf{R}$.
* `Papers.arxiv_2202_06207.downlinkECR_sub_log_tendsto`,
  `Papers.arxiv_2202_06207.downlinkECR_highSNR_slope`,
  `Papers.arxiv_2202_06207.downlinkECR_asymptotic_const_iid`, and
  `Papers.arxiv_2202_06207.downlinkECR_sub_log_tendsto_iid` — high-SNR downlink ECR expansion
  $\mathcal{R}_{\mathrm{d}, \mathrm{c}} - K \log_2(p_{\mathrm{c}} / K) \to
  \mathbb{E}[\log_2 \det(\mathbf{H}_{\mathrm{d}}^{\mathsf{H}} \mathbf{H}_{\mathrm{d}})]$,
  high-SNR slope $K$, and closed-form i.i.d. Rayleigh constant
  $(\ln 2)^{-1} \sum_{t=0}^{K-1} (\sum_{a=1}^{M-t-1} a^{-1} - \gamma)$.
* `Papers.arxiv_2202_06207.downlinkSensing_noise_cov`,
  `Papers.arxiv_2202_06207.downlinkSensingMI_eq`,
  `Papers.arxiv_2202_06207.eigenvectorUnitaryLeft`,
  `Papers.arxiv_2202_06207.downlinkMaxSR_eq_waterFilling`,
  `Papers.arxiv_2202_06207.exists_downlinkWaveform_achieving_maxSR`,
  `Papers.arxiv_2202_06207.downlinkMaxSR_sub_highSNR_tendsto`, and
  `Papers.arxiv_2202_06207.downlinkMaxSR_highSNR_slope` — downlink aggregate
  interference-plus-noise covariance, sensing mutual information $\mathcal{I}_{\mathrm{d}, L}$,
  water-filling maximal sensing rate $\mathcal{R}_{\mathrm{d}, \mathrm{s}}$, optimal waveform
  construction, and high-SNR slope $NM / L$.
* `Papers.arxiv_2202_06207.downlinkFDSACECR_sub_log_tendsto`,
  `Papers.arxiv_2202_06207.downlinkFDSACECR_highSNR_slope`,
  `Papers.arxiv_2202_06207.downlinkFDSACECR_slope_lt`,
  `Papers.arxiv_2202_06207.downlinkFDSACMaxSR_highSNR_slope`,
  `Papers.arxiv_2202_06207.downlinkFDSACMaxSR_slope_lt`,
  `Papers.arxiv_2202_06207.downlinkFDSACOutageProb`,
  `Papers.arxiv_2202_06207.downlinkFDSACOutageProb_isBigO`, and
  `Papers.arxiv_2202_06207.downlinkFDSACDiversityOrder` — downlink FDSAC high-SNR slopes
  $\alpha K < K$ and $(1 - \alpha) NM / L < NM / L$, outage decay, and diversity order $MK$.

## Source correspondence

* Section III-A-1 and Appendix A (Theorem 1 and Remark 1): `downlinkOutageProb_isBigO` and
  `downlinkDiversityOrder`.
* Section III-A-2 and Appendix B (Theorem 2, Corollary 1, and Remark 2):
  `downlinkECR_sub_log_tendsto`, `downlinkECR_highSNR_slope`,
  `downlinkECR_asymptotic_const_iid`, and `downlinkECR_sub_log_tendsto_iid`.
* Section III-B, Appendix C, and Appendix D (Lemma 1, Theorem 3 (Eqs. (7)–(8)), and Remark 3):
  `downlinkSensing_noise_cov`, `downlinkSensingMI_eq`, `eigenvectorUnitaryLeft`,
  `downlinkMaxSR_eq_waterFilling`, `exists_downlinkWaveform_achieving_maxSR`,
  `downlinkMaxSR_sub_highSNR_tendsto`, and `downlinkMaxSR_highSNR_slope`.
* Section III-C (D-FDSAC performance): `downlinkFDSACECR_sub_log_tendsto`,
  `downlinkFDSACECR_highSNR_slope`, `downlinkFDSACECR_slope_lt`,
  `downlinkFDSACMaxSR_highSNR_slope`, `downlinkFDSACMaxSR_slope_lt`,
  `downlinkFDSACOutageProb`, `downlinkFDSACOutageProb_isBigO`, and
  `downlinkFDSACDiversityOrder`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexOrder Matrix MatrixOrder ENNReal Topology

namespace Papers.arxiv_2202_06207

/-! ### 0. Internal spectral, determinant, and asymptotic helpers -/

private lemma integral_finsetSum {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def posDefSqrt {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    Matrix (Fin M) (Fin M) ℂ :=
  (hR.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) *
    Matrix.diagonal (fun m ↦ (Real.sqrt (hR.isHermitian.eigenvalues m) : ℂ)) *
    (hR.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ

private lemma posDefSqrt_conjTranspose {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    (posDefSqrt hR)ᴴ = posDefSqrt hR := by
  let U : Matrix (Fin M) (Fin M) ℂ := hR.isHermitian.eigenvectorUnitary
  let D : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun m ↦ (Real.sqrt (hR.isHermitian.eigenvalues m) : ℂ))
  have hD : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hD, Matrix.mul_assoc]

private lemma posDefSqrt_mul_conjTranspose {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    posDefSqrt hR * (posDefSqrt hR)ᴴ = R := by
  let U : Matrix (Fin M) (Fin M) ℂ := hR.isHermitian.eigenvectorUnitary
  let ev : Fin M → ℝ := hR.isHermitian.eigenvalues
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (Real.sqrt (ev m) : ℂ))
  have hU_mul : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  have hD_sq : D * D = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hR.eigenvalues_pos i).le,
        RCLike.ofReal_eq_complex_ofReal]
    · simp [hij]
  have hR_spec : R = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hR.isHermitian.spectral_theorem
  rw [posDefSqrt_conjTranspose]
  change (U * D * Uᴴ) * (U * D * Uᴴ) = R
  have hassoc : (U * D * Uᴴ) * (U * D * Uᴴ) = U * (D * (Uᴴ * U) * D) * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hU_mul, Matrix.mul_one, hD_sq, ← hR_spec]

private lemma posDefSqrt_conjTranspose_mul {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    (posDefSqrt hR)ᴴ * posDefSqrt hR = R := by
  calc (posDefSqrt hR)ᴴ * posDefSqrt hR
      = posDefSqrt hR * posDefSqrt hR := by rw [posDefSqrt_conjTranspose]
    _ = posDefSqrt hR * (posDefSqrt hR)ᴴ := by rw [posDefSqrt_conjTranspose]
    _ = R := posDefSqrt_mul_conjTranspose hR

private lemma map_posDefSqrt_stdComplexGaussianMatrixMeasure {M K : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    (stdComplexGaussianMatrixMeasure M K).map (fun tildeCols k ↦ posDefSqrt hR *ᵥ tildeCols k) =
      complexGaussianMatrixMeasure M K (fun _ ↦ R) := by
  let A : Matrix (Fin M) (Fin M) ℂ := posDefSqrt hR
  have hcol_meas : Measurable (fun v : Fin M → ℂ ↦ A *ᵥ v) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable
  have hcol_map :
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)).map
        (fun v : Fin M → ℂ ↦ A *ᵥ v) =
      TauCeti.Probability.properComplexGaussianMeasure 0 R := by
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ)
      Matrix.PosDef.one.posSemidef A 0
    have hcov : A * (1 : Matrix (Fin M) (Fin M) ℂ) * Aᴴ = R := by
      rw [Matrix.mul_one]
      exact posDefSqrt_mul_conjTranspose hR
    rw [hcov] at haff
    simpa only [Matrix.mulVec_zero, add_zero] using haff
  rw [stdComplexGaussianMatrixMeasure_def, complexGaussianMatrixMeasure_def]
  have (k : Fin K) : IsProbabilityMeasure
      ((TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin M) (Fin M) ℂ)).map (fun v : Fin M → ℂ ↦ A *ᵥ v)) :=
    (Measure.isProbabilityMeasure_map_iff hcol_meas.aemeasurable).mpr inferInstance
  rw [Measure.pi_map_pi (fun _ ↦ hcol_meas.aemeasurable)]
  exact congrArg Measure.pi (funext fun _ ↦ hcol_map)

private lemma frobNormSq_map_posDefSqrt_bounds {M K : ℕ} (hM : 1 ≤ M)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    ∃ (lamMin lamMax : ℝ), 0 < lamMin ∧ 0 < lamMax ∧
      ∀ tildeCols : Fin K → Fin M → ℂ,
        lamMin * frobNormSq tildeCols ≤ frobNormSq (fun k ↦ posDefSqrt hR *ᵥ tildeCols k) ∧
        frobNormSq (fun k ↦ posDefSqrt hR *ᵥ tildeCols k) ≤ lamMax * frobNormSq tildeCols := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  let ev : Fin M → ℝ := hR.isHermitian.eigenvalues
  let lamMin : ℝ := Finset.univ.inf' hne ev
  let lamMax : ℝ := Finset.univ.sup' hne ev
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff hne).mpr fun m _ ↦ hR.eigenvalues_pos m
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le (hR.eigenvalues_pos ⟨0, hM⟩) (Finset.le_sup' ev (Finset.mem_univ ⟨0, hM⟩))
  let U : Matrix (Fin M) (Fin M) ℂ := hR.isHermitian.eigenvectorUnitary
  let A : Matrix (Fin M) (Fin M) ℂ := posDefSqrt hR
  have hU_mul : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  have hR_spec : R = U * Matrix.diagonal (fun m ↦ (ev m : ℂ)) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hR.isHermitian.spectral_theorem
  have hvec_bounds : ∀ v : Fin M → ℂ,
      lamMin * (∑ m : Fin M, ‖v m‖ ^ 2) ≤ (∑ m : Fin M, ‖(A *ᵥ v) m‖ ^ 2) ∧
        (∑ m : Fin M, ‖(A *ᵥ v) m‖ ^ 2) ≤ lamMax * (∑ m : Fin M, ‖v m‖ ^ 2) := by
    intro v
    have hnorm_sum : ∀ u : Fin M → ℂ, (∑ m : Fin M, ‖u m‖ ^ 2) = (star u ⬝ᵥ u).re := by
      intro u
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    let w : Fin M → ℂ := Uᴴ *ᵥ v
    have hstar_w : star w = star v ᵥ* U := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have hv_norm : (star v ⬝ᵥ v).re = ∑ m : Fin M, ‖w m‖ ^ 2 := by
      have heq : star v ⬝ᵥ v = star w ⬝ᵥ w := by
        rw [hstar_w, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_mul, Matrix.vecMul_one]
      rw [heq, ← hnorm_sum]
    have hAv_norm : (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re = ∑ m : Fin M, ev m * ‖w m‖ ^ 2 := by
      have hquad1 : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ R *ᵥ v := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          posDefSqrt_conjTranspose_mul hR]
      have hquad2 : star v ⬝ᵥ R *ᵥ v =
          star w ⬝ᵥ Matrix.diagonal (fun m ↦ (ev m : ℂ)) *ᵥ w := by
        rw [hR_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec (star v) U, ← hstar_w]
      rw [hquad1, hquad2, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Pi.star_apply, Matrix.mulVec_diagonal, mul_left_comm (star (w m)),
        Complex.re_ofReal_mul]
      have hm : (star (w m) * w m).re = ‖w m‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hm]
    rw [hnorm_sum v, hnorm_sum (A *ᵥ v), hv_norm, hAv_norm, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le ev (Finset.mem_univ m)) (sq_nonneg _),
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (Finset.le_sup' ev (Finset.mem_univ m)) (sq_nonneg _)⟩
  refine ⟨lamMin, lamMax, hlamMin_pos, hlamMax_pos, fun tildeCols ↦ ?_⟩
  simp only [frobNormSq_def]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ ↦ (hvec_bounds (tildeCols k)).1,
    Finset.sum_le_sum fun k _ ↦ (hvec_bounds (tildeCols k)).2⟩

private lemma trace_dpcOuter_equal_power {M K : ℕ} (cols : Fin K → Fin M → ℂ) (q : ℝ) :
    (∑ k : Fin K, (q : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))).trace.re =
      q * frobNormSq cols := by
  rw [Matrix.trace_sum, Complex.re_sum, frobNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma posSemidef_dpcOuter {M K : ℕ} (cols : Fin K → Fin M → ℂ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) :
    (∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))).PosSemidef := by
  let H : Matrix (Fin M) (Fin K) ℂ := colsToMatrix cols
  let Dsqrt : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal (fun k ↦ (Real.sqrt (p k) : ℂ))
  have hH_col : ∀ k : Fin K, (fun i ↦ H i k) = cols k := fun _ ↦ rfl
  have hsum : (∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))) =
      H * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Hᴴ := by
    simpa only [hH_col] using sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose H p
  have hD_herm : Dsqrtᴴ = Dsqrt := by
    ext i j
    simp only [Dsqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hD : Dsqrt * Dsqrtᴴ = Matrix.diagonal (fun k ↦ (p k : ℂ)) := by
    rw [hD_herm, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
    · simp [hij]
  have hfactor : H * (Dsqrt * Dsqrtᴴ) * Hᴴ = (H * Dsqrt) * (H * Dsqrt)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hsum, ← hD, hfactor]
  exact Matrix.posSemidef_self_mul_conjTranspose (H * Dsqrt)

private lemma downlinkSumCRFromCols_le_M_logb {M K : ℕ}
    (cols : Fin K → Fin M → ℂ) {p_c : ℝ} (hpc : 0 ≤ p_c) :
    downlinkSumCRFromCols cols p_c ≤ (M : ℝ) * Real.logb 2 (1 + p_c * frobNormSq cols) := by
  rw [← downlinkSumCR_colsToMatrix]
  refine downlinkSumCR_le_of_forall (colsToMatrix cols) hpc fun p hp ↦ ?_
  let B : Matrix (Fin M) (Fin M) ℂ :=
    ∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))
  have hB : B.PosSemidef := posSemidef_dpcOuter cols hp.1
  have htr_le : B.trace.re ≤ p_c * frobNormSq cols := by
    dsimp only [B]
    rw [Matrix.trace_sum, Complex.re_sum, frobNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hvec : (Matrix.vecMulVec (cols k) (star (cols k))).trace.re =
        ∑ m : Fin M, ‖cols k m‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hvec]
    exact mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k)).trans hp.2)
      (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
  let C : ℝ := 1 + p_c * frobNormSq cols
  have hC_pos : 0 < C := by
    have : 0 ≤ p_c * frobNormSq cols := mul_nonneg hpc (frobNormSq_nonneg cols)
    linarith
  have h1B : (1 + B).PosSemidef := Matrix.PosSemidef.one.add hB
  have h1B_det_pos : 0 < (1 + B).det.re := by
    have htr0 : 0 ≤ B.trace.re := (Complex.le_def.mp hB.trace_nonneg).1
    linarith [one_add_trace_le_det_one_add hB]
  have hle_mat : 1 + B ≤ (C : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    have h1 : B ≤ (B.trace.re : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
      posSemidef_le_trace_smul_one hB
    have h2 : (B.trace.re : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) ≤
        ((p_c * frobNormSq cols : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      rw [Matrix.le_iff]
      have heq : ((p_c * frobNormSq cols : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
          (B.trace.re : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
          ((p_c * frobNormSq cols - B.trace.re : ℝ) : ℂ) •
            (1 : Matrix (Fin M) (Fin M) ℂ) := by
        rw [← sub_smul, Complex.ofReal_sub]
      rw [heq]
      exact Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨sub_nonneg.mpr htr_le, rfl⟩)
    have h3 : (1 : Matrix (Fin M) (Fin M) ℂ) +
        ((p_c * frobNormSq cols : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        (C : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      dsimp only [C]
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    exact h3 ▸ add_le_add_right (h1.trans h2) 1
  have hdet_le : (1 + B).det.re ≤ C ^ M := by
    have h := posSemidef_det_le_of_le h1B hle_mat
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h
    exact h
  calc Real.logb 2 (1 + B).det.re
      ≤ Real.logb 2 (C ^ M) := Real.logb_le_logb_of_le one_lt_two h1B_det_pos hdet_le
    _ = (M : ℝ) * Real.logb 2 C := Real.logb_pow 2 C M

private lemma tendsto_const_div_log_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c / Real.log x) atTop (nhds 0) := by
  simpa [div_eq_mul_inv] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)

private lemma tendsto_div_logb_of_sub_tendsto {f : ℝ → ℝ} {s c : ℝ}
    (h : Tendsto (fun x : ℝ ↦ f x - s * Real.logb 2 x) atTop (nhds c)) :
    Tendsto (fun x : ℝ ↦ f x / Real.logb 2 x) atTop (nhds s) := by
  have hinv : Tendsto (fun x : ℝ ↦ (Real.logb 2 x)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_logb_atTop one_lt_two)
  have hprod : Tendsto (fun x : ℝ ↦ (f x - s * Real.logb 2 x) / Real.logb 2 x + s)
      atTop (nhds s) := by
    simpa [div_eq_mul_inv] using (h.mul hinv).add tendsto_const_nhds
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : Real.logb 2 x ≠ 0 := (Real.logb_pos one_lt_two hx).ne'
  rw [sub_div, mul_div_cancel_right₀ s hlog, sub_add_cancel]

private lemma tendsto_logb_div_const_div_logb {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ Real.logb 2 (x / α) / Real.logb 2 x) atTop (nhds 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 - Real.logb 2 α * (Real.logb 2 x)⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_inv_atTop_zero.comp (Real.tendsto_logb_atTop one_lt_two)).const_mul
        (Real.logb 2 α))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hlog : Real.logb 2 x ≠ 0 := (Real.logb_pos one_lt_two hx).ne'
  rw [Real.logb_div hx_pos.ne' hα.ne', sub_div, div_self hlog, div_eq_mul_inv]

/-! ### 1. Downlink outage probability asymptotic and diversity order (Theorem 1 & Remark 1) -/

/-- High-SNR asymptotic decay of the downlink communication outage probability under common
positive-definite spatial correlation $\mathbf{R}_k = \mathbf{R}$:
$P_{\mathrm{d}} = \mathcal{O}(p_{\mathrm{c}}^{-MK})$ as $p_{\mathrm{c}} \to \infty$. -/
theorem downlinkOutageProb_isBigO {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) (targetRate : ℝ) :
    Asymptotics.IsBigO atTop
      (fun p_c : ℝ ↦ downlinkOutageProb M K (fun _ ↦ R) p_c targetRate)
      (fun p_c : ℝ ↦ p_c ^ (-((M * K : ℕ) : ℝ))) := by
  obtain ⟨lamMin, _, hlamMin_pos, _, hnorm_bounds⟩ :=
    frobNormSq_map_posDefSqrt_bounds (K := K) hM hR
  let A : Matrix (Fin M) (Fin M) ℂ := posDefSqrt hR
  let φ : (Fin K → Fin M → ℂ) → (Fin K → Fin M → ℂ) := fun tildeCols k ↦ A *ᵥ tildeCols k
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun k ↦
      ((Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable).comp (measurable_pi_apply k)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMK : 1 ≤ M * K := Nat.mul_pos hM hK
  let C : ℝ := ((K : ℝ) * (2 : ℝ) ^ targetRate / lamMin) ^ (M * K) / ((M * K).factorial : ℝ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p_c hpc
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ targetRate := Real.rpow_pos_of_pos zero_lt_two targetRate
  let u : ℝ := (K : ℝ) * (2 : ℝ) ^ targetRate / (p_c * lamMin)
  have hu_nonneg : 0 ≤ u := by positivity
  have hsub :
      {tildeCols : Fin K → Fin M → ℂ | downlinkSumCRFromCols (φ tildeCols) p_c < targetRate} ⊆
        {tildeCols : Fin K → Fin M → ℂ | frobNormSq tildeCols ≤ u} := by
    intro tildeCols hlt
    simp only [Set.mem_ofPred_eq] at hlt ⊢
    let cols : Fin K → Fin M → ℂ := φ tildeCols
    let q : ℝ := p_c / (K : ℝ)
    have hq_nonneg : 0 ≤ q := div_nonneg hpc.le hK_pos.le
    have hp_mem : (fun _ : Fin K ↦ q) ∈ powerSimplex K p_c := by
      refine ⟨fun _ ↦ hq_nonneg, ?_⟩
      simp [q, mul_div_cancel₀ p_c hK_pos.ne']
    let B : Matrix (Fin M) (Fin M) ℂ :=
      ∑ k : Fin K, (q : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))
    have hB_psd : B.PosSemidef := posSemidef_dpcOuter cols (fun _ ↦ hq_nonneg)
    have htrB : B.trace.re = q * frobNormSq cols := trace_dpcOuter_equal_power cols q
    have hdet_ge : 1 + q * frobNormSq cols ≤ (1 + B).det.re := by
      linarith [one_add_trace_le_det_one_add hB_psd]
    have hdet_pos : 0 < (1 + B).det.re := by
      have : 0 ≤ q * frobNormSq cols := mul_nonneg hq_nonneg (frobNormSq_nonneg cols)
      linarith
    have hrate_ge : Real.logb 2 (1 + B).det.re ≤ downlinkSumCRFromCols cols p_c :=
      downlinkSumCR_ge_of_mem_powerSimplex (colsToMatrix cols) hp_mem
    have hlog_lt : Real.logb 2 (1 + B).det.re < targetRate := hrate_ge.trans_lt hlt
    have hdet_lt : (1 + B).det.re < (2 : ℝ) ^ targetRate :=
      (Real.logb_lt_iff_lt_rpow one_lt_two hdet_pos).mp hlog_lt
    have hprod_le : q * frobNormSq cols ≤ (2 : ℝ) ^ targetRate := by linarith
    have hcols_le : frobNormSq cols ≤ (K : ℝ) * (2 : ℝ) ^ targetRate / p_c := by
      dsimp only [q] at hprod_le
      rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos] at hprod_le
      rw [le_div_iff₀ hpc]
      linarith
    have htilde_le : lamMin * frobNormSq tildeCols ≤ (K : ℝ) * (2 : ℝ) ^ targetRate / p_c :=
      (hnorm_bounds tildeCols).1.trans hcols_le
    rw [le_div_iff₀ (mul_pos hpc hlamMin_pos)]
    calc frobNormSq tildeCols * (p_c * lamMin)
        = (lamMin * frobNormSq tildeCols) * p_c := by ring
      _ ≤ ((K : ℝ) * (2 : ℝ) ^ targetRate / p_c) * p_c :=
          mul_le_mul_of_nonneg_right htilde_le hpc.le
      _ = (K : ℝ) * (2 : ℝ) ^ targetRate := div_mul_cancel₀ _ hpc.ne'
  have hmeas_out : MeasurableSet
      {cols : Fin K → Fin M → ℂ | downlinkSumCRFromCols cols p_c < targetRate} :=
    isOpen_Iio.measurableSet.preimage (measurable_downlinkSumCRFromCols p_c)
  have hlaw := hasLaw_frobNormSq_stdComplexGaussianMatrixMeasure (d := M) (K := K) hM hK
  have hprob_le : downlinkOutageProb M K (fun _ ↦ R) p_c targetRate ≤
      u ^ (M * K) / ((M * K).factorial : ℝ) := by
    rw [downlinkOutageProb_def, ← map_posDefSqrt_stdComplexGaussianMatrixMeasure hR,
      measureReal_def, Measure.map_apply hφ_meas hmeas_out]
    calc ((stdComplexGaussianMatrixMeasure M K)
            (φ ⁻¹' {cols | downlinkSumCRFromCols cols p_c < targetRate})).toReal
        = (stdComplexGaussianMatrixMeasure M K).real
            (φ ⁻¹' {cols | downlinkSumCRFromCols cols p_c < targetRate}) := rfl
      _ ≤ (stdComplexGaussianMatrixMeasure M K).real
            {tildeCols : Fin K → Fin M → ℂ | frobNormSq tildeCols ≤ u} :=
          measureReal_mono hsub
      _ = (gammaMeasure ((M * K : ℕ) : ℝ) 1).real (Set.Iic u) := by
          rw [← hlaw.map_eq, measureReal_def, measureReal_def,
            Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]
          rfl
      _ ≤ u ^ (M * K) / ((M * K).factorial : ℝ) :=
          gammaMeasure_Iic_le_pow_div_factorial hMK hu_nonneg
  have hu_pow : u ^ (M * K) / ((M * K).factorial : ℝ) = C * p_c ^ (-((M * K : ℕ) : ℝ)) := by
    have hu_eq : u = ((K : ℝ) * (2 : ℝ) ^ targetRate / lamMin) * p_c⁻¹ := by
      dsimp only [u]
      ring
    rw [hu_eq, mul_pow, inv_pow, ← Real.rpow_natCast p_c (M * K), ← Real.rpow_neg hpc.le]
    dsimp only [C]
    ring
  rw [Real.norm_of_nonneg (downlinkOutageProb_nonneg M K (fun _ ↦ R) p_c targetRate),
    Real.norm_of_nonneg (Real.rpow_nonneg hpc.le _)]
  exact hprob_le.trans_eq hu_pow

/-- Communication diversity order $KM$ of the downlink DPC sum rate for any positive target
rate $\mathcal{R} > 0$ under common positive-definite spatial correlation
$\mathbf{R}_k = \mathbf{R}$:
$\lim_{p_{\mathrm{c}} \to \infty} (-\ln P_{\mathrm{d}} / \ln p_{\mathrm{c}}) = KM$. -/
theorem downlinkDiversityOrder {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) {targetRate : ℝ} (htarget : 0 < targetRate) :
    Tendsto
      (fun p_c : ℝ ↦
        -Real.log (downlinkOutageProb M K (fun _ ↦ R) p_c targetRate) / Real.log p_c)
      atTop (nhds ((M * K : ℕ) : ℝ)) := by
  obtain ⟨cHigh, hcHigh_pos, hev_high⟩ :=
    Asymptotics.isBigO_iff'.mp (downlinkOutageProb_isBigO hM hK hR targetRate)
  obtain ⟨lamMin, lamMax, _, hlamMax_pos, hnorm_bounds⟩ :=
    frobNormSq_map_posDefSqrt_bounds (K := K) hM hR
  let A : Matrix (Fin M) (Fin M) ℂ := posDefSqrt hR
  let φ : (Fin K → Fin M → ℂ) → (Fin K → Fin M → ℂ) := fun tildeCols k ↦ A *ᵥ tildeCols k
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun k ↦
      ((Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable).comp (measurable_pi_apply k)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMK : 1 ≤ M * K := Nat.mul_pos hM hK
  let δ : ℝ := (2 : ℝ) ^ (targetRate / (M : ℝ)) - 1
  have hδ_pos : 0 < δ := by
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (targetRate / (M : ℝ)) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (div_pos htarget hM_pos)
    linarith
  let cLow : ℝ :=
    Real.exp (-1) * ((δ / 2) / lamMax) ^ (M * K) / ((M * K).factorial : ℝ)
  have hcLow_pos : 0 < cLow := by
    have : 0 < ((M * K).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (M * K))
    positivity
  have hev_low : ∀ᶠ p_c : ℝ in atTop,
      cLow * p_c ^ (-((M * K : ℕ) : ℝ)) ≤ downlinkOutageProb M K (fun _ ↦ R) p_c targetRate := by
    have hbound_pc : ∀ᶠ p_c : ℝ in atTop, max 1 ((δ / 2) / lamMax) < p_c :=
      eventually_gt_atTop _
    filter_upwards [hbound_pc] with p_c hpc_gt
    have hpc_gt1 : 1 < p_c := (le_max_left 1 _).trans_lt hpc_gt
    have hpc_pos : 0 < p_c := zero_lt_one.trans hpc_gt1
    let u : ℝ := (δ / 2) / (p_c * lamMax)
    have hu_nonneg : 0 ≤ u := by positivity
    have hu_le1 : u ≤ 1 := by
      rw [div_le_one (mul_pos hpc_pos hlamMax_pos)]
      have h1 : (δ / 2) / lamMax < p_c := (le_max_right 1 _).trans_lt hpc_gt
      rw [div_lt_iff₀ hlamMax_pos] at h1
      linarith
    have hsub : {tildeCols : Fin K → Fin M → ℂ | frobNormSq tildeCols ≤ u} ⊆
        {tildeCols : Fin K → Fin M → ℂ | downlinkSumCRFromCols (φ tildeCols) p_c < targetRate} := by
      intro tildeCols hle
      simp only [Set.mem_ofPred_eq] at hle ⊢
      let cols : Fin K → Fin M → ℂ := φ tildeCols
      have harg_lt : 1 + p_c * frobNormSq cols < (2 : ℝ) ^ (targetRate / (M : ℝ)) := by
        have hcols_le : frobNormSq cols ≤ lamMax * frobNormSq tildeCols :=
          (hnorm_bounds tildeCols).2
        have hmul_le : p_c * frobNormSq cols ≤ p_c * (lamMax * u) :=
          mul_le_mul_of_nonneg_left
            (hcols_le.trans (mul_le_mul_of_nonneg_left hle hlamMax_pos.le)) hpc_pos.le
        have hcancel : p_c * (lamMax * u) = δ / 2 := by
          dsimp only [u]
          field_simp [hpc_pos.ne', hlamMax_pos.ne']
        have h1 : 1 + p_c * frobNormSq cols ≤ 1 + δ / 2 := by linarith
        have h2 : 1 + δ / 2 < (2 : ℝ) ^ (targetRate / (M : ℝ)) := by
          dsimp only [δ]
          linarith
        exact h1.trans_lt h2
      have harg_pos : 0 < 1 + p_c * frobNormSq cols := by
        have : 0 ≤ p_c * frobNormSq cols := mul_nonneg hpc_pos.le (frobNormSq_nonneg cols)
        linarith
      have hlog_lt : Real.logb 2 (1 + p_c * frobNormSq cols) < targetRate / (M : ℝ) :=
        (Real.logb_lt_iff_lt_rpow one_lt_two harg_pos).mpr harg_lt
      calc downlinkSumCRFromCols cols p_c
          ≤ (M : ℝ) * Real.logb 2 (1 + p_c * frobNormSq cols) :=
            downlinkSumCRFromCols_le_M_logb cols hpc_pos.le
        _ < (M : ℝ) * (targetRate / (M : ℝ)) := mul_lt_mul_of_pos_left hlog_lt hM_pos
        _ = targetRate := mul_div_cancel₀ targetRate hM_pos.ne'
    have hmeas_frob : MeasurableSet
        {tildeCols : Fin K → Fin M → ℂ | frobNormSq tildeCols ≤ u} :=
      measurableSet_Iic.preimage measurable_frobNormSq
    have hlaw := hasLaw_frobNormSq_stdComplexGaussianMatrixMeasure (d := M) (K := K) hM hK
    have hprob_ge : Real.exp (-1) * u ^ (M * K) / ((M * K).factorial : ℝ) ≤
        downlinkOutageProb M K (fun _ ↦ R) p_c targetRate := by
      have hmeas_out : MeasurableSet
          {cols : Fin K → Fin M → ℂ | downlinkSumCRFromCols cols p_c < targetRate} :=
        isOpen_Iio.measurableSet.preimage (measurable_downlinkSumCRFromCols p_c)
      rw [downlinkOutageProb_def, ← map_posDefSqrt_stdComplexGaussianMatrixMeasure hR,
        measureReal_def, Measure.map_apply hφ_meas hmeas_out]
      calc Real.exp (-1) * u ^ (M * K) / ((M * K).factorial : ℝ)
          ≤ (gammaMeasure ((M * K : ℕ) : ℝ) 1).real (Set.Iic u) :=
            pow_div_factorial_le_gammaMeasure_Iic hMK hu_nonneg hu_le1
        _ = (stdComplexGaussianMatrixMeasure M K).real
              {tildeCols : Fin K → Fin M → ℂ | frobNormSq tildeCols ≤ u} := by
            rw [← hlaw.map_eq, measureReal_def, measureReal_def,
              Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]
            rfl
        _ ≤ ((stdComplexGaussianMatrixMeasure M K)
              (φ ⁻¹' {cols | downlinkSumCRFromCols cols p_c < targetRate})).toReal :=
            measureReal_mono hsub
    have hu_pow : Real.exp (-1) * u ^ (M * K) / ((M * K).factorial : ℝ) =
        cLow * p_c ^ (-((M * K : ℕ) : ℝ)) := by
      have hu_eq : u = ((δ / 2) / lamMax) * p_c⁻¹ := by
        dsimp only [u]
        ring
      rw [hu_eq, mul_pow, inv_pow, ← Real.rpow_natCast p_c (M * K), ← Real.rpow_neg hpc_pos.le]
      dsimp only [cLow]
      ring
    exact hu_pow ▸ hprob_ge
  let d : ℝ := ((M * K : ℕ) : ℝ)
  have hlim_low : Tendsto (fun p_c : ℝ ↦ d - Real.log cHigh / Real.log p_c) atTop (nhds d) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_log_atTop (Real.log cHigh))
  have hlim_high : Tendsto (fun p_c : ℝ ↦ d - Real.log cLow / Real.log p_c) atTop (nhds d) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_log_atTop (Real.log cLow))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_high ?_ ?_
  · filter_upwards [hev_high, hev_low, eventually_gt_atTop (1 : ℝ)] with p_c hhigh hlow hpc_gt1
    have hpc_pos : 0 < p_c := zero_lt_one.trans hpc_gt1
    have hlog_pos : 0 < Real.log p_c := Real.log_pos hpc_gt1
    have hrpow_pos : 0 < p_c ^ (-d) := Real.rpow_pos_of_pos hpc_pos (-d)
    have hp_pos : 0 < downlinkOutageProb M K (fun _ ↦ R) p_c targetRate :=
      lt_of_lt_of_le (mul_pos hcLow_pos hrpow_pos) hlow
    rw [Real.norm_of_nonneg hp_pos.le, Real.norm_of_nonneg hrpow_pos.le] at hhigh
    have hlog_le : Real.log (downlinkOutageProb M K (fun _ ↦ R) p_c targetRate) ≤
        Real.log cHigh - d * Real.log p_c := by
      calc Real.log (downlinkOutageProb M K (fun _ ↦ R) p_c targetRate)
          ≤ Real.log (cHigh * p_c ^ (-d)) := Real.log_le_log hp_pos hhigh
        _ = Real.log cHigh + Real.log (p_c ^ (-d)) :=
            Real.log_mul hcHigh_pos.ne' hrpow_pos.ne'
        _ = Real.log cHigh + (-d) * Real.log p_c := by rw [Real.log_rpow hpc_pos]
        _ = Real.log cHigh - d * Real.log p_c := by ring
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hlog_pos]
    linarith
  · filter_upwards [hev_low, eventually_gt_atTop (1 : ℝ)] with p_c hlow hpc_gt1
    have hpc_pos : 0 < p_c := zero_lt_one.trans hpc_gt1
    have hlog_pos : 0 < Real.log p_c := Real.log_pos hpc_gt1
    have hrpow_pos : 0 < p_c ^ (-d) := Real.rpow_pos_of_pos hpc_pos (-d)
    have hprod_pos : 0 < cLow * p_c ^ (-d) := mul_pos hcLow_pos hrpow_pos
    have hlog_ge : Real.log cLow - d * Real.log p_c ≤
        Real.log (downlinkOutageProb M K (fun _ ↦ R) p_c targetRate) := by
      calc Real.log cLow - d * Real.log p_c
          = Real.log cLow + (-d) * Real.log p_c := by ring
        _ = Real.log cLow + Real.log (p_c ^ (-d)) := by rw [Real.log_rpow hpc_pos]
        _ = Real.log (cLow * p_c ^ (-d)) := (Real.log_mul hcLow_pos.ne' hrpow_pos.ne').symm
        _ ≤ Real.log (downlinkOutageProb M K (fun _ ↦ R) p_c targetRate) :=
            Real.log_le_log hprod_pos hlow
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hlog_pos]
    linarith

/-! ### 2. Downlink ergodic communication rate asymptotic and Corollary 1 -/

private lemma downlinkSumCRFromCols_ge_equal_power {M K : ℕ} (hK : 1 ≤ K)
    {cols : Fin K → Fin M → ℂ} (hW : ((colsToMatrix cols)ᴴ * colsToMatrix cols).PosDef)
    {p_c : ℝ} (hpc : 0 < p_c) :
    (K : ℝ) * Real.logb 2 (p_c / (K : ℝ)) +
      Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re ≤
      downlinkSumCRFromCols cols p_c := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let q : ℝ := p_c / (K : ℝ)
  have hq_pos : 0 < q := div_pos hpc hK_pos
  have hp_mem : (fun _ : Fin K ↦ q) ∈ powerSimplex K p_c := by
    refine ⟨fun _ ↦ hq_pos.le, ?_⟩
    simp [q, mul_div_cancel₀ p_c hK_pos.ne']
  have hdet_pos : 0 < ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re :=
    (Complex.pos_iff.mp hW.det_pos).1
  have hpow_pos : 0 < q ^ K := pow_pos hq_pos K
  have hdet_ge := det_one_add_sum_outer_ge_equal_power hK (colsToMatrix cols) hpc.le
  have hrate_ge : Real.logb 2 (1 + ∑ k : Fin K, (q : ℂ) •
      Matrix.vecMulVec (cols k) (star (cols k))).det.re ≤ downlinkSumCRFromCols cols p_c :=
    downlinkSumCR_ge_of_mem_powerSimplex (colsToMatrix cols) hp_mem
  have hlog_le : Real.logb 2 (q ^ K * ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re) ≤
      Real.logb 2 (1 + ∑ k : Fin K, (q : ℂ) •
        Matrix.vecMulVec (cols k) (star (cols k))).det.re :=
    Real.logb_le_logb_of_le one_lt_two (mul_pos hpow_pos hdet_pos) hdet_ge
  rw [Real.logb_mul hpow_pos.ne' hdet_pos.ne', Real.logb_pow] at hlog_le
  exact hlog_le.trans hrate_ge

private lemma downlinkSumCRFromCols_le_hadamard {M K : ℕ} (hK : 1 ≤ K)
    {cols : Fin K → Fin M → ℂ} (hW : ((colsToMatrix cols)ᴴ * colsToMatrix cols).PosDef)
    {p_c : ℝ} (hpc : 0 < p_c) :
    downlinkSumCRFromCols cols p_c ≤
      (K : ℝ) * Real.logb 2 (p_c / (K : ℝ)) +
        Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re +
        (K : ℝ) * Real.logb 2
          (1 + ((colsToMatrix cols)ᴴ * colsToMatrix cols)⁻¹.trace.re / p_c) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨p, hp, heq⟩ := exists_powerSimplex_eq_downlinkSumCRFromCols cols hpc.le
  let W : Matrix (Fin K) (Fin K) ℂ := (colsToMatrix cols)ᴴ * colsToMatrix cols
  let B : Matrix (Fin M) (Fin M) ℂ :=
    ∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))
  have hB : B.PosSemidef := posSemidef_dpcOuter cols hp.1
  have h1B_pos : 0 < (1 + B).det.re := by
    have : 0 ≤ B.trace.re := (Complex.le_def.mp hB.trace_nonneg).1
    linarith [one_add_trace_le_det_one_add hB]
  have hhadamard := det_one_add_sum_outer_le_hadamard hK hW hp.1 hpc hp.2
  have hq_pos : 0 < (p_c / (K : ℝ)) ^ K := pow_pos (div_pos hpc hK_pos) K
  have hW_det_pos : 0 < W.det.re := (Complex.pos_iff.mp hW.det_pos).1
  have hinv_tr_nonneg : 0 ≤ W⁻¹.trace.re := (Complex.le_def.mp hW.inv.posSemidef.trace_nonneg).1
  have h1_inv_pos : 0 < 1 + W⁻¹.trace.re / p_c := by
    have : 0 ≤ W⁻¹.trace.re / p_c := div_nonneg hinv_tr_nonneg hpc.le
    linarith
  have h1_inv_pow_pos : 0 < (1 + W⁻¹.trace.re / p_c) ^ K := pow_pos h1_inv_pos K
  rw [← heq]
  calc Real.logb 2 (1 + B).det.re
      ≤ Real.logb 2 ((p_c / (K : ℝ)) ^ K * W.det.re * (1 + W⁻¹.trace.re / p_c) ^ K) :=
        Real.logb_le_logb_of_le one_lt_two h1B_pos hhadamard
    _ = Real.logb 2 ((p_c / (K : ℝ)) ^ K * W.det.re) +
          Real.logb 2 ((1 + W⁻¹.trace.re / p_c) ^ K) :=
        Real.logb_mul (mul_pos hq_pos hW_det_pos).ne' h1_inv_pow_pos.ne'
    _ = (K : ℝ) * Real.logb 2 (p_c / (K : ℝ)) + Real.logb 2 W.det.re +
          (K : ℝ) * Real.logb 2 (1 + W⁻¹.trace.re / p_c) := by
        rw [Real.logb_mul hq_pos.ne' hW_det_pos.ne', Real.logb_pow, Real.logb_pow]

private lemma logb_one_add_inv_trace_le {K : ℕ} (hK : 1 ≤ K)
    {W : Matrix (Fin K) (Fin K) ℂ} (hW : W.PosDef) :
    Real.logb 2 (1 + W⁻¹.trace.re) ≤
      (Real.log (1 + (K : ℝ)) + (K : ℝ) * W.trace.re + |Real.log W.det.re|) / Real.log 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hD_pos : 0 < W.det.re := (Complex.pos_iff.mp hW.det_pos).1
  have hT_nonneg : 0 ≤ W.trace.re := (Complex.le_def.mp hW.posSemidef.trace_nonneg).1
  have hinv_nonneg : 0 ≤ W⁻¹.trace.re := (Complex.le_def.mp hW.inv.posSemidef.trace_nonneg).1
  have h1T_ge1 : 1 ≤ 1 + W.trace.re := by linarith
  have h1T_pos : 0 < 1 + W.trace.re := zero_lt_one.trans_le h1T_ge1
  have hD_le : W.det.re ≤ (1 + W.trace.re) ^ K := by
    calc W.det.re ≤ (W.trace.re / (K : ℝ)) ^ K := posSemidef_det_le_trace_div_pow hK hW.posSemidef
      _ ≤ (W.trace.re) ^ K :=
          pow_le_pow_left₀ (div_nonneg hT_nonneg hK_pos.le) (div_le_self hT_nonneg hK_ge1) K
      _ ≤ (1 + W.trace.re) ^ K := pow_le_pow_left₀ hT_nonneg (by linarith) K
  have hT_pow_le : (W.trace.re) ^ (K - 1) ≤ (1 + W.trace.re) ^ K := by
    calc (W.trace.re) ^ (K - 1)
        ≤ (1 + W.trace.re) ^ (K - 1) := pow_le_pow_left₀ hT_nonneg (by linarith) (K - 1)
      _ ≤ (1 + W.trace.re) ^ K := pow_le_pow_right₀ h1T_ge1 (Nat.sub_le K 1)
  have hinv_le := posDef_inv_trace_le hK hW
  have h1_inv_le : 1 + W⁻¹.trace.re ≤ ((1 + (K : ℝ)) * (1 + W.trace.re) ^ K) / W.det.re := by
    calc 1 + W⁻¹.trace.re
        ≤ 1 + (K : ℝ) * (W.trace.re) ^ (K - 1) / W.det.re := by linarith
      _ = (W.det.re + (K : ℝ) * (W.trace.re) ^ (K - 1)) / W.det.re := by
          rw [one_add_div hD_pos.ne']
      _ ≤ ((1 + (K : ℝ)) * (1 + W.trace.re) ^ K) / W.det.re := by
          refine div_le_div_of_nonneg_right ?_ hD_pos.le
          have hmul : (K : ℝ) * (W.trace.re) ^ (K - 1) ≤ (K : ℝ) * (1 + W.trace.re) ^ K :=
            mul_le_mul_of_nonneg_left hT_pow_le hK_pos.le
          linarith [show (1 + (K : ℝ)) * (1 + W.trace.re) ^ K =
            (1 + W.trace.re) ^ K + (K : ℝ) * (1 + W.trace.re) ^ K by ring]
  have h1_inv_pos : 0 < 1 + W⁻¹.trace.re := by linarith
  have h1K_pos : 0 < 1 + (K : ℝ) := by linarith
  have hpow_pos : 0 < (1 + W.trace.re) ^ K := pow_pos h1T_pos K
  have hlog_le : Real.log (1 + W⁻¹.trace.re) ≤
      Real.log (1 + (K : ℝ)) + (K : ℝ) * W.trace.re + |Real.log W.det.re| := by
    calc Real.log (1 + W⁻¹.trace.re)
        ≤ Real.log (((1 + (K : ℝ)) * (1 + W.trace.re) ^ K) / W.det.re) :=
          Real.log_le_log h1_inv_pos h1_inv_le
      _ = Real.log (1 + (K : ℝ)) + (K : ℝ) * Real.log (1 + W.trace.re) - Real.log W.det.re := by
          rw [Real.log_div (mul_pos h1K_pos hpow_pos).ne' hD_pos.ne',
            Real.log_mul h1K_pos.ne' hpow_pos.ne', Real.log_pow]
      _ ≤ Real.log (1 + (K : ℝ)) + (K : ℝ) * W.trace.re + |Real.log W.det.re| := by
          have hlog1T : Real.log (1 + W.trace.re) ≤ W.trace.re :=
            (Real.log_le_sub_one_of_pos h1T_pos).trans (by linarith)
          have hmul : (K : ℝ) * Real.log (1 + W.trace.re) ≤ (K : ℝ) * W.trace.re :=
            mul_le_mul_of_nonneg_left hlog1T hK_pos.le
          linarith [neg_le_abs (Real.log W.det.re)]
  rw [Real.logb]
  exact div_le_div_of_nonneg_right hlog_le (Real.log_pos one_lt_two).le

/-- High-SNR asymptotic limit of the downlink ergodic communication rate:
as $p_{\mathrm{c}} \to \infty$,
$\mathcal{R}_{\mathrm{d}, \mathrm{c}} - K \log_2(p_{\mathrm{c}} / K) \to
\mathbb{E}\{\log_2 \det(\mathbf{H}_{\mathrm{d}}^{\mathsf{H}} \mathbf{H}_{\mathrm{d}})\}$. -/
theorem downlinkECR_sub_log_tendsto {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ k, (R k).PosDef) :
    Tendsto
      (fun p_c : ℝ ↦ downlinkECR M K R p_c - (K : ℝ) * Real.logb 2 (p_c / (K : ℝ)))
      atTop
      (nhds (∫ cols, Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re
        ∂complexGaussianMatrixMeasure M K R)) := by
  let μ : Measure (Fin K → Fin M → ℂ) := complexGaussianMatrixMeasure M K R
  let F : ℝ → (Fin K → Fin M → ℂ) → ℝ :=
    fun p_c cols ↦ downlinkSumCRFromCols cols p_c - (K : ℝ) * Real.logb 2 (p_c / (K : ℝ))
  let F_lim : (Fin K → Fin M → ℂ) → ℝ :=
    fun cols ↦ Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let bound : (Fin K → Fin M → ℂ) → ℝ := fun cols ↦
    ((1 + (K : ℝ)) / Real.log 2) * |Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re| +
      ((K : ℝ) * Real.log (1 + (K : ℝ)) / Real.log 2) +
      ((K : ℝ) ^ 2 / Real.log 2) * frobNormSq cols
  have hbound_int : Integrable bound μ := by
    have h1 := (integrable_abs_log_det_gram_complexGaussianMatrixMeasure hKM hR).const_mul
      ((1 + (K : ℝ)) / Real.log 2)
    have h2 : Integrable (fun _ : Fin K → Fin M → ℂ ↦
        (K : ℝ) * Real.log (1 + (K : ℝ)) / Real.log 2) μ := integrable_const _
    have h3 := (integrable_frobNormSq_complexGaussianMatrixMeasure hR).const_mul
      ((K : ℝ) ^ 2 / Real.log 2)
    exact (h1.add h2).add h3
  have hF_meas : ∀ᶠ p_c : ℝ in atTop, AEStronglyMeasurable (F p_c) μ := by
    filter_upwards with p_c
    exact ((continuous_downlinkSumCRFromCols p_c).sub continuous_const).aestronglyMeasurable
  have hae_posDef := ae_posDef_gram_complexGaussianMatrixMeasure hKM hR
  have h_bound : ∀ᶠ p_c : ℝ in atTop, ∀ᵐ cols ∂μ, ‖F p_c cols‖ ≤ bound cols := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p_c hpc
    have hpc_pos : 0 < p_c := zero_lt_one.trans_le hpc
    filter_upwards [hae_posDef] with cols hW
    let W : Matrix (Fin K) (Fin K) ℂ := (colsToMatrix cols)ᴴ * colsToMatrix cols
    have hlow := downlinkSumCRFromCols_ge_equal_power hK hW hpc_pos
    have hhigh := downlinkSumCRFromCols_le_hadamard hK hW hpc_pos
    have hinv_nonneg : 0 ≤ W⁻¹.trace.re :=
      (Complex.le_def.mp hW.inv.posSemidef.trace_nonneg).1
    have hdiv_le : 1 + W⁻¹.trace.re / p_c ≤ 1 + W⁻¹.trace.re := by
      linarith [div_le_self hinv_nonneg hpc]
    have h1_inv_pos : 0 < 1 + W⁻¹.trace.re / p_c := by
      have : 0 ≤ W⁻¹.trace.re / p_c := div_nonneg hinv_nonneg hpc_pos.le
      linarith
    have hlog_inv_nonneg : 0 ≤ Real.logb 2 (1 + W⁻¹.trace.re / p_c) :=
      Real.logb_nonneg one_lt_two (by linarith [div_nonneg hinv_nonneg hpc_pos.le])
    have hlog_inv_le : Real.logb 2 (1 + W⁻¹.trace.re / p_c) ≤
        (Real.log (1 + (K : ℝ)) + (K : ℝ) * frobNormSq cols + |Real.log W.det.re|) /
          Real.log 2 := by
      calc Real.logb 2 (1 + W⁻¹.trace.re / p_c)
          ≤ Real.logb 2 (1 + W⁻¹.trace.re) :=
            Real.logb_le_logb_of_le one_lt_two h1_inv_pos hdiv_le
        _ ≤ (Real.log (1 + (K : ℝ)) + (K : ℝ) * W.trace.re + |Real.log W.det.re|) / Real.log 2 :=
            logb_one_add_inv_trace_le hK hW
        _ = (Real.log (1 + (K : ℝ)) + (K : ℝ) * frobNormSq cols + |Real.log W.det.re|) /
              Real.log 2 := by
            rw [← frobNormSq_eq_trace_gram]
    have hF_abs : |F p_c cols| ≤ |Real.logb 2 W.det.re| +
        (K : ℝ) * Real.logb 2 (1 + W⁻¹.trace.re / p_c) := by
      rw [abs_le]
      have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      constructor
      · linarith [neg_abs_le (Real.logb 2 W.det.re), mul_nonneg hK_nonneg hlog_inv_nonneg]
      · linarith [le_abs_self (Real.logb 2 W.det.re)]
    have habs_logb : |Real.logb 2 W.det.re| = (1 / Real.log 2) * |Real.log W.det.re| := by
      rw [Real.logb, abs_div, abs_of_pos hlog2_pos]
      ring
    rw [Real.norm_eq_abs]
    calc |F p_c cols|
        ≤ (1 / Real.log 2) * |Real.log W.det.re| +
            (K : ℝ) * ((Real.log (1 + (K : ℝ)) + (K : ℝ) * frobNormSq cols +
              |Real.log W.det.re|) / Real.log 2) := by
          rw [← habs_logb]
          exact hF_abs.trans (add_le_add_right
            (mul_le_mul_of_nonneg_left hlog_inv_le (Nat.cast_nonneg K)) _)
      _ = bound cols := by
          dsimp only [bound, W]
          ring
  have h_lim : ∀ᵐ cols ∂μ, Tendsto (fun p_c : ℝ ↦ F p_c cols) atTop (nhds (F_lim cols)) := by
    filter_upwards [hae_posDef] with cols hW
    let W : Matrix (Fin K) (Fin K) ℂ := (colsToMatrix cols)ᴴ * colsToMatrix cols
    have hconst : Tendsto (fun _ : ℝ ↦ F_lim cols) atTop (nhds (F_lim cols)) := tendsto_const_nhds
    have harg : Tendsto (fun p_c : ℝ ↦ 1 + W⁻¹.trace.re / p_c) atTop (nhds 1) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul W⁻¹.trace.re)
    have hupper : Tendsto
        (fun p_c : ℝ ↦ F_lim cols + (K : ℝ) * Real.logb 2 (1 + W⁻¹.trace.re / p_c))
        atTop (nhds (F_lim cols)) := by
      have hlogb : Tendsto (fun p_c : ℝ ↦ Real.logb 2 (1 + W⁻¹.trace.re / p_c)) atTop (nhds 0) := by
        simpa [Real.logb_one] using harg.logb one_ne_zero
      simpa using tendsto_const_nhds.add (hlogb.const_mul (K : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconst hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p_c hpc
      linarith [downlinkSumCRFromCols_ge_equal_power hK hW hpc]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p_c hpc
      linarith [downlinkSumCRFromCols_le_hadamard hK hW hpc]
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int h_lim
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with p_c hpc
  dsimp only [μ, F, F_lim]
  rw [downlinkECR_def,
    integral_sub (integrable_downlinkSumCRFromCols hR hpc) (integrable_const _),
    integral_const, probReal_univ, one_smul]

/-- High-SNR slope $K$ of the downlink ergodic communication rate:
$\lim_{p_{\mathrm{c}} \to \infty} \mathcal{R}_{\mathrm{d}, \mathrm{c}} /
\log_2 p_{\mathrm{c}} = K$. -/
theorem downlinkECR_highSNR_slope {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ k, (R k).PosDef) :
    Tendsto
      (fun p_c : ℝ ↦ downlinkECR M K R p_c / Real.logb 2 p_c)
      atTop (nhds (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let E_d : ℝ :=
    ∫ cols, Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re
      ∂complexGaussianMatrixMeasure M K R
  have hsub : Tendsto
      (fun p_c : ℝ ↦ downlinkECR M K R p_c - (K : ℝ) * Real.logb 2 p_c)
      atTop (nhds (E_d - (K : ℝ) * Real.logb 2 (K : ℝ))) := by
    have h1 := (downlinkECR_sub_log_tendsto hK hKM hR).sub_const ((K : ℝ) * Real.logb 2 (K : ℝ))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p_c hpc
    rw [Real.logb_div hpc.ne' hK_pos.ne']
    ring
  exact tendsto_div_logb_of_sub_tendsto hsub

/-- Closed-form high-SNR constant for i.i.d. Rayleigh downlink channels $\mathbf{R}_k =
\mathbf{I}_M$:
$\mathcal{E}_{\mathrm{d}} = \frac{1}{\ln 2} \sum_{t=0}^{K-1}
\left(\sum_{a=1}^{M-t-1} \frac{1}{a} - \gamma\right)$. -/
theorem downlinkECR_asymptotic_const_iid {M K : ℕ} (hKM : K ≤ M) :
    ∫ cols, Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re
        ∂complexGaussianMatrixMeasure M K (fun _ ↦ 1) =
      (1 / Real.log 2) * ∑ t ∈ Finset.range K,
        ((∑ a ∈ Finset.Icc 1 (M - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) :=
  integral_log2_det_gram_stdComplexGaussianMatrixMeasure hKM

/-- Combined high-SNR downlink ECR limit for i.i.d. Rayleigh channels $\mathbf{R}_k =
\mathbf{I}_M$. -/
theorem downlinkECR_sub_log_tendsto_iid {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) :
    Tendsto
      (fun p_c : ℝ ↦ downlinkECR M K (fun _ ↦ 1) p_c - (K : ℝ) * Real.logb 2 (p_c / (K : ℝ)))
      atTop
      (nhds ((1 / Real.log 2) * ∑ t ∈ Finset.range K,
        ((∑ a ∈ Finset.Icc 1 (M - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant))) := by
  rw [← downlinkECR_asymptotic_const_iid hKM]
  exact downlinkECR_sub_log_tendsto hK hKM (fun _ ↦ Matrix.PosDef.one)

/-! ### 3. Downlink sensing mutual information and maximal sensing rate (Lemma 1 & Theorem 3) -/

/-- Downlink aggregate interference-plus-noise covariance and noise-power bounds under the
communication power budget $\mathbb{E}\{\mathbf{x}_{\mathrm{d}, l}^{\mathsf{H}}
\mathbf{x}_{\mathrm{d}, l}\} \le p_{\mathrm{c}}$: the interference-plus-noise covariance equals
$\sigma^2 \mathbf{I}_L$ with $\sigma^2 = 1 + \mathrm{Re}\,\mathrm{tr}(\mathbf{R}_{\mathrm{T}}
\mathbf{\Sigma}_{\mathrm{d}}) \ge 1$ and $\mathrm{Re}\,\mathrm{tr}(\mathbf{\Sigma}_{\mathrm{d}})
\le p_{\mathrm{c}}$. -/
theorem downlinkSensing_noise_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M L : ℕ} (hL : 1 ≤ L) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {Sigma_d : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma_d.PosSemidef) {p_c : ℝ}
    {g : Ω → Fin M → ℂ} {n_vec : Ω → Fin L → ℂ} {X_d : Ω → Matrix (Fin M) (Fin L) ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0 R_T) P)
    (hn : HasLaw n_vec (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hX_memLp : ∀ i l, MemLp (fun ω ↦ X_d ω i l) 2 P)
    (hX_cov : ∀ i j l l',
      ∫ ω, X_d ω i l * star (X_d ω j l') ∂P = if l = l' then Sigma_d i j else 0)
    (hX_pow : SatisfiesDownlinkCommPower P (fun ω l m ↦ X_d ω m l) p_c)
    (hXg : IndepFun X_d g P)
    (hXgn : IndepFun (fun ω ↦ (X_d ω, g ω)) n_vec P) :
    let σ_sq : ℝ := 1 + (R_T * Sigma_d).trace.re
    1 ≤ σ_sq ∧ Sigma_d.trace.re ≤ p_c ∧
      ∀ l l' : Fin L,
        ∫ ω, ((X_d ω)ᴴ *ᵥ g ω + n_vec ω) l *
          star (((X_d ω)ᴴ *ᵥ g ω + n_vec ω) l') ∂P =
          if l = l' then (σ_sq : ℂ) else 0 := by
  have htr_nonneg : 0 ≤ (R_T * Sigma_d).trace.re := by
    let A : Matrix (Fin M) (Fin M) ℂ := posDefSqrt hRT
    have htr_eq : (R_T * Sigma_d).trace = (Aᴴ * Sigma_d * A).trace := by
      calc (R_T * Sigma_d).trace
          = (A * Aᴴ * Sigma_d).trace := by rw [posDefSqrt_mul_conjTranspose hRT]
        _ = (A * (Aᴴ * Sigma_d)).trace := by rw [Matrix.mul_assoc]
        _ = (Aᴴ * Sigma_d * A).trace := Matrix.trace_mul_comm A (Aᴴ * Sigma_d)
    rw [htr_eq]
    exact (Complex.le_def.mp (hSigma.conjTranspose_mul_mul_same A).trace_nonneg).1
  have htr_Sigma : Sigma_d.trace.re ≤ p_c := by
    let l₀ : Fin L := ⟨0, hL⟩
    have hpow := hX_pow l₀
    have hint_m : ∀ m : Fin M, Integrable (fun ω ↦ X_d ω m l₀ * star (X_d ω m l₀)) P :=
      fun m ↦ (hX_memLp m l₀).integrable_mul (hX_memLp m l₀).star
    have hint_re : ∀ m ∈ (Finset.univ : Finset (Fin M)),
        Integrable (fun ω ↦ (X_d ω m l₀ * star (X_d ω m l₀)).re) P :=
      fun m _ ↦ Complex.reCLM.integrable_comp (hint_m m)
    have hsum_eq : (fun ω ↦ (star (fun m ↦ X_d ω m l₀) ⬝ᵥ (fun m ↦ X_d ω m l₀)).re) =
        fun ω ↦ ∑ m : Fin M, (X_d ω m l₀ * star (X_d ω m l₀)).re := by
      ext ω
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Pi.star_apply, mul_comm]
    rw [hsum_eq, integral_finsetSum Finset.univ hint_re] at hpow
    have hdiag_eq : (∑ m : Fin M, ∫ ω, (X_d ω m l₀ * star (X_d ω m l₀)).re ∂P) =
        Sigma_d.trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change (∫ ω, Complex.reCLM (X_d ω m l₀ * star (X_d ω m l₀)) ∂P) = (Sigma_d m m).re
      rw [Complex.reCLM.integral_comp_comm (hint_m m), hX_cov m m l₀ l₀]
      simp
    exact hdiag_eq ▸ hpow
  exact ⟨by linarith, htr_Sigma,
    downlink_interferencePlusNoise_cov hRT Sigma_d hg hn hX_memLp hX_cov hXg hXgn⟩

/-- Closed-form downlink radar sensing mutual information:
$\mathcal{I}_{\mathrm{d}, L} = I(\mathbf{Y}_{\mathrm{d}}; \mathbf{G} \mid \mathbf{S}) =
N \log_2 \det(\mathbf{I}_L + \sigma^{-2} \mathbf{S}^{\mathsf{H}} \mathbf{R}_{\mathrm{T}}
\mathbf{S})$ bits. -/
theorem downlinkSensingMI_eq {M N L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin M) (Fin L) ℂ)
    {G : Ω → Fin N → Fin M → ℂ}
    (hG : HasLaw G (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) P)
    {Z : Ω → Fin N → Fin L → ℂ}
    (hZ : HasLaw Z (complexGaussianMatrixMeasure L N (fun _ ↦ (σ_sq : ℂ) • 1)) P)
    (hind : IndepFun G Z P) :
    (InformationTheory.mutualInfoRV
      (fun ω ↦ (colsToMatrix (G ω))ᴴ * S + (colsToMatrix (Z ω))ᴴ) G P).toReal / Real.log 2 =
      sensingMIFormula N L R_T σ_sq S :=
  toReal_mutualInfoRV_sensingEchoMatrix hRT hσ S hG hZ hind

/-- Left-unitary eigenvector matrix $\mathbf{U}_{\mathrm{T}} = \mathbf{U}^{\mathsf{H}}$ for
$\mathbf{R}_{\mathrm{T}} \succ \mathbf{0}$, matching the decomposition $\mathbf{R}_{\mathrm{T}}
= \mathbf{U}_{\mathrm{T}}^{\mathsf{H}} \mathrm{diag}\{\lambda_1, \dots, \lambda_M\}
\mathbf{U}_{\mathrm{T}}$. -/
@[expose] def eigenvectorUnitaryLeft {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    Matrix (Fin M) (Fin M) ℂ :=
  (hR.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ

/-- Definitional unfolding of `eigenvectorUnitaryLeft`. -/
theorem eigenvectorUnitaryLeft_def {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    eigenvectorUnitaryLeft hR =
      (hR.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ := rfl

/-- Left unitarity $\mathbf{U}_{\mathrm{T}} \mathbf{U}_{\mathrm{T}}^{\mathsf{H}} =
\mathbf{I}_M$ of `eigenvectorUnitaryLeft`. -/
theorem eigenvectorUnitaryLeft_mul_conjTranspose {M : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    eigenvectorUnitaryLeft hR * (eigenvectorUnitaryLeft hR)ᴴ = 1 := by
  rw [eigenvectorUnitaryLeft_def, Matrix.conjTranspose_conjTranspose,
    ← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mul_self_of_mem hR.isHermitian.eigenvectorUnitary.2

/-- Right unitarity $\mathbf{U}_{\mathrm{T}}^{\mathsf{H}} \mathbf{U}_{\mathrm{T}} =
\mathbf{I}_M$ of `eigenvectorUnitaryLeft`. -/
theorem conjTranspose_mul_eigenvectorUnitaryLeft {M : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    (eigenvectorUnitaryLeft hR)ᴴ * eigenvectorUnitaryLeft hR = 1 := by
  rw [eigenvectorUnitaryLeft_def, Matrix.conjTranspose_conjTranspose,
    ← Matrix.star_eq_conjTranspose]
  exact Unitary.mul_star_self_of_mem hR.isHermitian.eigenvectorUnitary.2

/-- Eigendecomposition $\mathbf{R} = \mathbf{U}_{\mathrm{T}}^{\mathsf{H}}
\mathrm{diag}\{\lambda_1, \dots, \lambda_M\} \mathbf{U}_{\mathrm{T}}$ using
`eigenvectorUnitaryLeft`. -/
theorem posDef_eq_eigenvectorUnitaryLeft_conj {M : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    R = (eigenvectorUnitaryLeft hR)ᴴ *
      Matrix.diagonal (fun m ↦ (hR.isHermitian.eigenvalues m : ℂ)) *
      eigenvectorUnitaryLeft hR := by
  rw [eigenvectorUnitaryLeft_def, Matrix.conjTranspose_conjTranspose,
    ← Matrix.star_eq_conjTranspose]
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hR.isHermitian.spectral_theorem

/-- Water-filling characterization of the maximal downlink sensing rate:
$\mathcal{R}_{\mathrm{d}, \mathrm{s}} = \frac{N}{L} \sum_{m=1}^M
\log_2(1 + \sigma^{-2} \lambda_m s_m^\star)$. -/
theorem downlinkMaxSR_eq_waterFilling {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {σ_sq p_s : ℝ} (hσ : 0 < σ_sq)
    (hps : 0 ≤ p_s) :
    maxSensingRate M N L R_T σ_sq p_s = ((N : ℝ) / (L : ℝ)) *
      ∑ m : Fin M, Real.logb 2 (1 + σ_sq⁻¹ * hRT.isHermitian.eigenvalues m *
        waterFillingAlloc (fun m ↦ σ_sq⁻¹ * hRT.isHermitian.eigenvalues m) p_s m) :=
  maxSensingRate_eq_waterFilling hM hML hRT hσ hps

/-- Existence of a power-feasible radar waveform $\mathbf{S} \in \mathbb{C}^{M \times L}$
with $\mathbf{S} \mathbf{S}^{\mathsf{H}} = \mathbf{U}_{\mathrm{T}}^{\mathsf{H}}
\mathbf{\Delta}^\star \mathbf{U}_{\mathrm{T}}$ achieving the maximal downlink sensing rate
$\mathcal{R}_{\mathrm{d}, \mathrm{s}}$. -/
theorem exists_downlinkWaveform_achieving_maxSR {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {σ_sq p_s : ℝ} (hσ : 0 < σ_sq)
    (hps : 0 ≤ p_s) :
    ∃ S : Matrix (Fin M) (Fin L) ℂ,
      SatisfiesRadarPower S p_s ∧
      S * Sᴴ = (eigenvectorUnitaryLeft hRT)ᴴ *
        Matrix.diagonal (fun m ↦
          (waterFillingAlloc (fun m ↦ σ_sq⁻¹ * hRT.isHermitian.eigenvalues m) p_s m : ℂ)) *
        eigenvectorUnitaryLeft hRT ∧
      (1 / (L : ℝ)) * sensingMIFormula N L R_T σ_sq S = maxSensingRate M N L R_T σ_sq p_s := by
  obtain ⟨S, htr, hSS, hmi⟩ := exists_waveform_eq_waterFilling hM hML hRT (inv_pos.mpr hσ) hps
  refine ⟨S, le_of_eq htr, ?_, ?_⟩
  · rw [hSS, eigenvectorUnitaryLeft_def, Matrix.conjTranspose_conjTranspose]
  · rw [sensingMIFormula_def, hmi, downlinkMaxSR_eq_waterFilling hM hML hRT hσ hps]
    ring

/-- High-SNR asymptotic expansion of the maximal downlink sensing rate:
as $p_{\mathrm{s}} \to \infty$,
$\mathcal{R}_{\mathrm{d}, \mathrm{s}} - \frac{NM}{L} \left(\log_2 p_{\mathrm{s}} +
\frac{1}{M} \sum_{m=1}^M \log_2 \frac{\lambda_m}{M \sigma^2}\right) \to 0$. -/
theorem downlinkMaxSR_sub_highSNR_tendsto {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    Tendsto
      (fun p_s : ℝ ↦
        maxSensingRate M N L R_T σ_sq p_s -
          ((N : ℝ) * (M : ℝ) / (L : ℝ)) *
            (Real.logb 2 p_s +
              (1 / (M : ℝ)) * ∑ m : Fin M,
                Real.logb 2 (hRT.isHermitian.eigenvalues m / ((M : ℝ) * σ_sq))))
      atTop (nhds 0) := by
  let g : Fin M → ℝ := fun m ↦ σ_sq⁻¹ * hRT.isHermitian.eigenvalues m
  have hg : ∀ m, 0 < g m := fun m ↦ mul_pos (inv_pos.mpr hσ) (hRT.eigenvalues_pos m)
  have hg_div : ∀ m : Fin M, g m / (M : ℝ) = hRT.isHermitian.eigenvalues m / ((M : ℝ) * σ_sq) := by
    intro m
    dsimp only [g]
    ring
  have hwf := (tendsto_waterFilling_sub_highSNR hM hg).const_mul ((N : ℝ) / (L : ℝ))
  rw [mul_zero] at hwf
  refine hwf.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with p_s hps
  rw [downlinkMaxSR_eq_waterFilling hM hML hRT hσ hps]
  simp_rw [hg_div]
  ring

/-- High-SNR slope $NM / L$ of the maximal downlink sensing rate:
$\lim_{p_{\mathrm{s}} \to \infty} \mathcal{R}_{\mathrm{d}, \mathrm{s}} /
\log_2 p_{\mathrm{s}} = NM / L$. -/
theorem downlinkMaxSR_highSNR_slope {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    Tendsto
      (fun p_s : ℝ ↦ maxSensingRate M N L R_T σ_sq p_s / Real.logb 2 p_s)
      atTop (nhds ((N : ℝ) * (M : ℝ) / (L : ℝ))) := by
  let s : ℝ := (N : ℝ) * (M : ℝ) / (L : ℝ)
  let c : ℝ := s * ((1 / (M : ℝ)) * ∑ m : Fin M,
    Real.logb 2 (hRT.isHermitian.eigenvalues m / ((M : ℝ) * σ_sq)))
  have hsub : Tendsto (fun p_s : ℝ ↦ maxSensingRate M N L R_T σ_sq p_s - s * Real.logb 2 p_s)
      atTop (nhds c) := by
    have h1 := (downlinkMaxSR_sub_highSNR_tendsto (N := N) hM hML hRT hσ).add_const c
    rw [zero_add] at h1
    refine h1.congr fun p_s ↦ ?_
    dsimp only [s, c]
    ring
  exact tendsto_div_logb_of_sub_tendsto hsub

/-! ### 4. Section III-C downlink FDSAC performance -/

/-- High-SNR asymptotic expansion of the downlink FDSAC ergodic communication rate for bandwidth
split $\alpha \in (0, 1)$:
$\mathcal{R}_{\mathrm{d}, \mathrm{c}}^{\alpha} - \alpha K \log_2(p_{\mathrm{c}} / (\alpha K))
\to \alpha\, \mathbb{E}\{\log_2 \det(\mathbf{H}_{\mathrm{d}}^{\mathsf{H}}
\mathbf{H}_{\mathrm{d}})\}$. -/
theorem downlinkFDSACECR_sub_log_tendsto {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ k, (R k).PosDef)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun p_c : ℝ ↦
        downlinkFDSACECR M K R p_c α - α * (K : ℝ) * Real.logb 2 (p_c / (α * (K : ℝ))))
      atTop
      (nhds (α * ∫ cols, Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re
        ∂complexGaussianMatrixMeasure M K R)) := by
  have hdiv : Tendsto (fun p_c : ℝ ↦ p_c / α) atTop atTop :=
    Tendsto.atTop_div_const hα.1 tendsto_id
  have hcomp := ((downlinkECR_sub_log_tendsto hK hKM hR).comp hdiv).const_mul α
  refine hcomp.congr fun p_c ↦ ?_
  dsimp only [Function.comp_apply]
  rw [downlinkFDSACECR_def, div_div]
  ring

/-- High-SNR slope $\alpha K$ of the downlink FDSAC ergodic communication rate for
$\alpha \ge 0$. -/
theorem downlinkFDSACECR_highSNR_slope {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ k, (R k).PosDef)
    {α : ℝ} (hα : 0 ≤ α) :
    Tendsto
      (fun p_c : ℝ ↦ downlinkFDSACECR M K R p_c α / Real.logb 2 p_c)
      atTop (nhds (α * (K : ℝ))) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [downlinkFDSACECR_zero]
  · have hdiv : Tendsto (fun p_c : ℝ ↦ p_c / α) atTop atTop :=
      Tendsto.atTop_div_const hα_pos tendsto_id
    have h1 := ((downlinkECR_highSNR_slope hK hKM hR).comp hdiv).const_mul α
    have hprod := h1.mul (tendsto_logb_div_const_div_logb hα_pos)
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop α] with p_c hpc
    have hlog : Real.logb 2 (p_c / α) ≠ 0 :=
      (Real.logb_pos one_lt_two ((one_lt_div hα_pos).mpr hpc)).ne'
    rw [downlinkFDSACECR_def]
    dsimp only [Function.comp_apply]
    field_simp [hlog]

/-- Strict high-SNR communication slope advantage of D-ISAC over D-FDSAC for $K \ge 1$ and
$\alpha < 1$: $\alpha K < K$. -/
theorem downlinkFDSACECR_slope_lt {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : α < 1) :
    α * (K : ℝ) < (K : ℝ) :=
  mul_lt_of_lt_one_left (Nat.cast_pos.mpr hK) hα

/-- High-SNR slope $(1 - \alpha) NM / L$ of the downlink FDSAC maximal sensing rate for
$\alpha \le 1$. -/
theorem downlinkFDSACMaxSR_highSNR_slope {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {α : ℝ} (hα : α ≤ 1) :
    Tendsto
      (fun p_s : ℝ ↦ downlinkFDSACMaxSR M N L R_T p_s α / Real.logb 2 p_s)
      atTop (nhds ((1 - α) * ((N : ℝ) * (M : ℝ) / (L : ℝ)))) := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · simp [downlinkFDSACMaxSR_one]
  · have h0 := downlinkMaxSR_highSNR_slope (N := N) hM hML hRT (sub_pos.mpr hα_lt)
    refine (h0.const_mul (1 - α)).congr fun p_s ↦ ?_
    rw [downlinkFDSACMaxSR_def]
    ring

/-- Strict high-SNR sensing slope advantage of D-ISAC over D-FDSAC for $M, N, L \ge 1$ and
$\alpha \in (0, 1)$: $(1 - \alpha) NM / L < NM / L$. -/
theorem downlinkFDSACMaxSR_slope_lt {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (1 - α) * ((N : ℝ) * (M : ℝ) / (L : ℝ)) < (N : ℝ) * (M : ℝ) / (L : ℝ) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  exact mul_lt_of_lt_one_left (by positivity) (by linarith [hα.1])

/-- Downlink FDSAC communication outage probability
$P_{\mathrm{d}}^{\alpha} = \Pr(\mathcal{R}_{\mathrm{d}}^{\alpha} < \mathcal{R})$. -/
@[expose] def downlinkFDSACOutageProb (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p_c targetRate α : ℝ) : ℝ :=
  (complexGaussianMatrixMeasure M K R).real
    {cols | α * downlinkSumCRFromCols cols (p_c / α) < targetRate}

/-- Definitional unfolding of `downlinkFDSACOutageProb`. -/
theorem downlinkFDSACOutageProb_def (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p_c targetRate α : ℝ) :
    downlinkFDSACOutageProb M K R p_c targetRate α =
      (complexGaussianMatrixMeasure M K R).real
        {cols | α * downlinkSumCRFromCols cols (p_c / α) < targetRate} := rfl

/-- `downlinkFDSACOutageProb` is nonnegative. -/
theorem downlinkFDSACOutageProb_nonneg (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p_c targetRate α : ℝ) : 0 ≤ downlinkFDSACOutageProb M K R p_c targetRate α :=
  measureReal_nonneg

/-- `downlinkFDSACOutageProb` is at most $1$. -/
theorem downlinkFDSACOutageProb_le_one (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p_c targetRate α : ℝ) : downlinkFDSACOutageProb M K R p_c targetRate α ≤ 1 := by
  rw [downlinkFDSACOutageProb_def, measureReal_def,
    ← probReal_univ (μ := complexGaussianMatrixMeasure M K R), measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ Set.univ) (measure_mono (Set.subset_univ _))

/-- For $\alpha > 0$, `downlinkFDSACOutageProb` reduces to `downlinkOutageProb` at rescaled SNR
$p_{\mathrm{c}} / \alpha$ and rescaled target rate $\mathcal{R} / \alpha$. -/
theorem downlinkFDSACOutageProb_eq_downlinkOutageProb (M K : ℕ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p_c targetRate : ℝ) {α : ℝ} (hα : 0 < α) :
    downlinkFDSACOutageProb M K R p_c targetRate α =
      downlinkOutageProb M K R (p_c / α) (targetRate / α) := by
  rw [downlinkFDSACOutageProb_def, downlinkOutageProb_def]
  congr 1
  ext cols
  simp only [Set.mem_ofPred_eq, lt_div_iff₀ hα, mul_comm]

/-- High-SNR asymptotic decay of the downlink FDSAC outage probability for $\alpha \in (0, 1]$:
$P_{\mathrm{d}}^{\alpha} = \mathcal{O}(p_{\mathrm{c}}^{-MK})$. -/
theorem downlinkFDSACOutageProb_isBigO {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) (targetRate : ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    Asymptotics.IsBigO atTop
      (fun p_c : ℝ ↦ downlinkFDSACOutageProb M K (fun _ ↦ R) p_c targetRate α)
      (fun p_c : ℝ ↦ p_c ^ (-((M * K : ℕ) : ℝ))) := by
  obtain ⟨C, hev⟩ :=
    Asymptotics.isBigO_iff.mp (downlinkOutageProb_isBigO hM hK hR (targetRate / α))
  have hdiv : Tendsto (fun p_c : ℝ ↦ p_c / α) atTop atTop :=
    Tendsto.atTop_div_const hα.1 tendsto_id
  let d : ℝ := ((M * K : ℕ) : ℝ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * α ^ d, ?_⟩
  filter_upwards [hev.filter_mono hdiv, eventually_gt_atTop (0 : ℝ)] with p_c hC hpc
  rw [Set.mem_preimage, Set.mem_ofPred_eq] at hC
  rw [downlinkFDSACOutageProb_eq_downlinkOutageProb M K (fun _ ↦ R) p_c targetRate hα.1]
  have hdiv_pos : 0 < p_c / α := div_pos hpc hα.1
  rw [Real.norm_of_nonneg (downlinkOutageProb_nonneg M K (fun _ ↦ R) (p_c / α) (targetRate / α)),
    Real.norm_of_nonneg (Real.rpow_nonneg hdiv_pos.le _)] at hC
  rw [Real.norm_of_nonneg (downlinkOutageProb_nonneg M K (fun _ ↦ R) (p_c / α) (targetRate / α)),
    Real.norm_of_nonneg (Real.rpow_nonneg hpc.le _)]
  have hrpow : (p_c / α) ^ (-d) = α ^ d * p_c ^ (-d) := by
    rw [Real.div_rpow hpc.le hα.1.le, div_eq_mul_inv, ← Real.rpow_neg hα.1.le, neg_neg, mul_comm]
  calc downlinkOutageProb M K (fun _ ↦ R) (p_c / α) (targetRate / α)
      ≤ C * (p_c / α) ^ (-d) := hC
    _ = (C * α ^ d) * p_c ^ (-d) := by rw [hrpow]; ring

/-- Downlink FDSAC achieves the same communication diversity order $KM$ as D-ISAC for
$\alpha \in (0, 1]$ and any positive target rate $\mathcal{R} > 0$. -/
theorem downlinkFDSACDiversityOrder {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) {targetRate : ℝ} (htarget : 0 < targetRate)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    Tendsto
      (fun p_c : ℝ ↦
        -Real.log (downlinkFDSACOutageProb M K (fun _ ↦ R) p_c targetRate α) / Real.log p_c)
      atTop (nhds ((M * K : ℕ) : ℝ)) := by
  have hdiv : Tendsto (fun p_c : ℝ ↦ p_c / α) atTop atTop :=
    Tendsto.atTop_div_const hα.1 tendsto_id
  have h1 := (downlinkDiversityOrder hM hK hR (div_pos htarget hα.1)).comp hdiv
  have hlog_ratio : Tendsto (fun p_c : ℝ ↦ Real.log (p_c / α) / Real.log p_c) atTop (nhds 1) := by
    have hlim : Tendsto (fun p_c : ℝ ↦ 1 - Real.log α * (Real.log p_c)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log α))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p_c hpc
    have hpc_pos : 0 < p_c := zero_lt_one.trans hpc
    have hlog : Real.log p_c ≠ 0 := (Real.log_pos hpc).ne'
    rw [Real.log_div hpc_pos.ne' hα.1.ne', sub_div, div_self hlog, div_eq_mul_inv]
  have hprod := h1.mul hlog_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p_c hpc
  have hlog : Real.log (p_c / α) ≠ 0 := by
    refine (Real.log_pos ?_).ne'
    rw [one_lt_div hα.1]
    exact hα.2.trans_lt hpc
  rw [downlinkFDSACOutageProb_eq_downlinkOutageProb M K (fun _ ↦ R) p_c targetRate hα.1]
  dsimp only [Function.comp_apply]
  field_simp [hlog]

end Papers.arxiv_2202_06207
