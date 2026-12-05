module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, Yandi Cao, Weidong
   Li, David Gesbert, "A Partial Reciprocity-based Channel Prediction Framework for FDD Massive
   MIMO with High Mobility", arXiv:2202.05564 (v1), https://arxiv.org/abs/2202.05564, DOI:
   https://doi.org/10.1109/TWC.2022.3178499. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05564.SystemModel
public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Angle-Delay Domain DFT Projection and Partial Reciprocity

Formalizes the wideband angle-delay channel decomposition, the unitary 3D DFT projection matrix
`Q`, Parseval energy conservation, threshold-support selection, exponential amplitude fitting,
uplink-to-downlink angle-delay basis transformation, dual-polarized extension, on-grid DFT atom
matching, and Case-1 errata for the spurious delay prefix, the arccos Doppler sign ambiguity,
and the 1D/2D DFT indexing and angle-inversion defects from Section 3.1, Section 4.1, and
Appendix A of `arXiv:2202.05564v1`.

## Main declarations

- `Papers.arxiv_2202_05564.delayVec`, `Papers.arxiv_2202_05564.ulAngleDelayAtom`,
  `Papers.arxiv_2202_05564.dlAngleDelayAtom`, `Papers.arxiv_2202_05564.ulChannelMatrix`,
  `Papers.arxiv_2202_05564.ulChannelVec`, `Papers.arxiv_2202_05564.dlChannelVec`,
  `ulChannelVec_eq_sum`, `dlChannelVec_eq_sum`.
- `Papers.arxiv_2202_05564.delayVecWithSpuriousFactor`, `spuriousFactor_ne_delayVec_nrN65`.
- `Papers.arxiv_2202_05564.angleDelayMatrix`, `Papers.arxiv_2202_05564.angleDelayCol`,
  `Papers.arxiv_2202_05564.angleDelayProj`, `angleDelayMatrix_mem_unitaryGroup`,
  `channel_eq_sum_angleDelayProj`, `sum_normSq_angleDelayProj`.
- `Papers.arxiv_2202_05564.IsThresholdSupport`, `exists_minCard_thresholdSupport`,
  `residual_energy_le_of_isThresholdSupport`, `Papers.arxiv_2202_05564.ulExponAmp`,
  `Papers.arxiv_2202_05564.ulDftApproxChannel`.
- `Papers.arxiv_2202_05564.dlBasisFromUlVec`, `dlBasisFromUlVec_ulAtom_eq_dlAtom`,
  `unit_norm_dlBasisFromUlVec`, `Papers.arxiv_2202_05564.dualPolRotMatrix`,
  `dualPolRotMatrix_mem_unitaryGroup`, `dualPol_dlBasisFromUlVec_eq`.
- `onGrid_steerHoriz_eq`, `onGrid_steerVert_eq`, `onGrid_angleDelayMatrix_mulVec_single`,
  `onGrid_dlBasisFromUlVec_eq`.
- `Papers.arxiv_2202_05564.eq40DlPoleFromUl`,
  `Papers.arxiv_2202_05564.signedArgDlPoleFromUl`, `eq40_arccos_recovers_nonneg`,
  `eq40_arccos_loses_sign_nrN65`, `signedArgDlPoleFromUl_recovers`.
- `Papers.arxiv_2202_05564.appendixAFlatKronCol`,
  `appendixA_flatKronCol_ne_angleDelayCol_nrN65`, `appendixA_eq962_no_real_angle_nrN65`.

## Source correspondence

- Section 3.1, `\eqref{ul subcarrier channel model}`–`\eqref{dl vector channel}` (`bare_jrnl.tex`,
  lines 387–403): `delayVec`, `ulAngleDelayAtom`, `dlAngleDelayAtom`, `ulChannelMatrix`,
  `ulChannelVec`, `dlChannelVec`, `ulChannelVec_eq_sum`, `dlChannelVec_eq_sum`.
- `\eqref{delay vector}` (line 399): `delayVecWithSpuriousFactor`,
  `spuriousFactor_ne_delayVec_nrN65`.
- `\eqref{dft matrix}`–`\eqref{ul dft approximate}` (lines 407–442): `angleDelayMatrix`,
  `angleDelayCol`, `angleDelayProj`, `channel_eq_sum_angleDelayProj`,
  `sum_normSq_angleDelayProj`, `IsThresholdSupport`, `exists_minCard_thresholdSupport`,
  `residual_energy_le_of_isThresholdSupport`, `ulExponAmp`, `ulDftApproxChannel`.
- Proposition `\ref{Propo dl anguar-delay}` and Remark `\ref{remark two polarization}`
  (lines 585–613): `dlBasisFromUlVec`, `dlBasisFromUlVec_ulAtom_eq_dlAtom`,
  `unit_norm_dlBasisFromUlVec`, `dualPolRotMatrix`, `dualPolRotMatrix_mem_unitaryGroup`,
  `dualPol_dlBasisFromUlVec_eq`, `onGrid_angleDelayMatrix_mulVec_single`,
  `onGrid_dlBasisFromUlVec_eq`.
- `\eqref{dl doppler frequency}` (Eq. (40), line 617): `eq40DlPoleFromUl`,
  `signedArgDlPoleFromUl`, `eq40_arccos_recovers_nonneg`, `eq40_arccos_loses_sign_nrN65`,
  `signedArgDlPoleFromUl_recovers`.
- Appendix `\ref{Appendix Propo dl angle-delay}` (lines 933–963): `appendixAFlatKronCol`,
  `appendixA_flatKronCol_ne_angleDelayCol_nrN65`, `appendixA_eq962_no_real_angle_nrN65`.

## Formalization Notes

Case-1 errata documented and repaired in this module:
- `\eqref{delay vector}` (`bare_jrnl.tex:399`): includes a spurious prefix
  `exp(-j 2π f^u f_Δ τ)` (unit-inconsistent and absent from `\eqref{ul vector channel}`);
  demonstrated on `nrN65Array` in `spuriousFactor_ne_delayVec_nrN65`.
- `\eqref{dl doppler frequency}` (Eq. (40), `bare_jrnl.tex:617`): uses `arccos (Re (z / |z|))`,
  which drops the sign of negative Doppler shifts; proved for `nrN65Array` at `w^u = -π / 2`
  in `eq40_arccos_loses_sign_nrN65` and repaired for all `w^u ∈ (-π, π]` via `Complex.arg` in
  `signedArgDlPoleFromUl_recovers`.
- Appendix A `\eqref{angle-delay structure prove first}` (`bare_jrnl.tex:933-938`) and
  `\eqref{dl angle index}` (`bare_jrnl.tex:962`): unnormalized 1D DFT vector `w_i` does not
  equal any column of the 3D Kronecker DFT matrix `Q` on `nrN65Array`
  (`appendixA_flatKronCol_ne_angleDelayCol_nrN65`), and the vertical angle inversion exceeds `1`
  on `nrN65Array` (`appendixA_eq962_no_real_angle_nrN65`).
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2202_05564

/-! ### 1. Delay Vectors and Full-Band Vectorized Uplink/Downlink Channels -/

/-- Frequency-domain delay steering vector `n ↦ exp(-j 2π τ n f_Δ)` across `N_f` subcarriers. -/
noncomputable def delayVec (N_f : ℕ) (fΔ τ : ℝ) (n : Fin N_f) : ℂ :=
  Complex.exp (Complex.I * ((-2 * Real.pi * τ * (n : ℝ) * fΔ : ℝ) : ℂ))

/-- Definitional expansion of `delayVec`. -/
theorem delayVec_def (N_f : ℕ) (fΔ τ : ℝ) :
    delayVec N_f fΔ τ = fun (n : Fin N_f) ↦
      Complex.exp (Complex.I * ((-2 * Real.pi * τ * (n : ℝ) * fΔ : ℝ) : ℂ)) := by rfl

/-- Entrywise evaluation of `delayVec`. -/
@[simp, grind =]
theorem delayVec_apply (N_f : ℕ) (fΔ τ : ℝ) (n : Fin N_f) :
    delayVec N_f fΔ τ n =
      Complex.exp (Complex.I * ((-2 * Real.pi * τ * (n : ℝ) * fΔ : ℝ) : ℂ)) := by rfl

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma star_exp_I_mul_ofReal_self (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) * Complex.exp (Complex.I * (r : ℂ)) = 1 := by
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- Every entry of `delayVec` has unit modulus. -/
theorem norm_delayVec (N_f : ℕ) (fΔ τ : ℝ) (n : Fin N_f) : ‖delayVec N_f fΔ τ n‖ = 1 :=
  norm_exp_I_mul_ofReal _

/-- Squared Euclidean norm of `delayVec` equals the subcarrier count `N_f`. -/
theorem sum_normSq_delayVec (N_f : ℕ) (fΔ τ : ℝ) :
    ∑ n : Fin N_f, Complex.normSq (delayVec N_f fΔ τ n) = (N_f : ℝ) := by
  simp only [Complex.normSq_eq_norm_sq, norm_delayVec, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Self inner product `c(τ)ᴴ c(τ)` of `delayVec` equals `(N_f : ℂ)`. -/
theorem star_delayVec_dotProduct_self (N_f : ℕ) (fΔ τ : ℝ) :
    star (delayVec N_f fΔ τ) ⬝ᵥ delayVec N_f fΔ τ = (N_f : ℂ) := by
  simp only [dotProduct, Pi.star_apply, delayVec_apply]
  calc
    ∑ n : Fin N_f,
        star (Complex.exp (Complex.I * ((-2 * Real.pi * τ * (n : ℝ) * fΔ : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((-2 * Real.pi * τ * (n : ℝ) * fΔ : ℝ) : ℂ))
      = ∑ _n : Fin N_f, (1 : ℂ) :=
        Finset.sum_congr rfl fun n _ ↦ star_exp_I_mul_ofReal_self _
    _ = (N_f : ℂ) := by simp

/-- Uplink angle-delay steering atom `c(τ) ⊗ α^u(θ, φ)` indexed by `Fin N_f × (Fin N_h × Fin N_v)`.
-/
noncomputable def ulAngleDelayAtom (N_f N_h N_v : ℕ) (fΔ lh lv fU c τ θ φ : ℝ) :
    Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
  fun nij ↦ delayVec N_f fΔ τ nij.1 * steerVec N_h N_v lh lv fU c θ φ nij.2

/-- Definitional expansion of `ulAngleDelayAtom`. -/
theorem ulAngleDelayAtom_def (N_f N_h N_v : ℕ) (fΔ lh lv fU c τ θ φ : ℝ) :
    ulAngleDelayAtom N_f N_h N_v fΔ lh lv fU c τ θ φ =
      fun nij ↦ delayVec N_f fΔ τ nij.1 * steerVec N_h N_v lh lv fU c θ φ nij.2 := by rfl

/-- Entrywise evaluation of `ulAngleDelayAtom`. -/
@[simp, grind =]
theorem ulAngleDelayAtom_apply (N_f N_h N_v : ℕ) (fΔ lh lv fU c τ θ φ : ℝ)
    (nij : Fin N_f × (Fin N_h × Fin N_v)) :
    ulAngleDelayAtom N_f N_h N_v fΔ lh lv fU c τ θ φ nij =
      delayVec N_f fΔ τ nij.1 * steerVec N_h N_v lh lv fU c θ φ nij.2 := by rfl

/-- Downlink angle-delay steering atom `c(τ) ⊗ α^d(θ, φ)` indexed by
`Fin N_f × (Fin N_h × Fin N_v)`. -/
noncomputable def dlAngleDelayAtom (N_f N_h N_v : ℕ) (fΔ lh lv fD c τ θ φ : ℝ) :
    Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
  fun nij ↦ delayVec N_f fΔ τ nij.1 * steerVec N_h N_v lh lv fD c θ φ nij.2

/-- Definitional expansion of `dlAngleDelayAtom`. -/
theorem dlAngleDelayAtom_def (N_f N_h N_v : ℕ) (fΔ lh lv fD c τ θ φ : ℝ) :
    dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ =
      fun nij ↦ delayVec N_f fΔ τ nij.1 * steerVec N_h N_v lh lv fD c θ φ nij.2 := by rfl

/-- Entrywise evaluation of `dlAngleDelayAtom`. -/
@[simp, grind =]
theorem dlAngleDelayAtom_apply (N_f N_h N_v : ℕ) (fΔ lh lv fD c τ θ φ : ℝ)
    (nij : Fin N_f × (Fin N_h × Fin N_v)) :
    dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ nij =
      delayVec N_f fΔ τ nij.1 * steerVec N_h N_v lh lv fD c θ φ nij.2 := by rfl

/-- Every entry of `ulAngleDelayAtom` has unit modulus. -/
theorem norm_ulAngleDelayAtom (N_f N_h N_v : ℕ) (fΔ lh lv fU c τ θ φ : ℝ)
    (nij : Fin N_f × (Fin N_h × Fin N_v)) :
    ‖ulAngleDelayAtom N_f N_h N_v fΔ lh lv fU c τ θ φ nij‖ = 1 := by
  rw [ulAngleDelayAtom_apply, norm_mul, norm_delayVec, norm_steerVec, one_mul]

/-- Every entry of `dlAngleDelayAtom` has unit modulus. -/
theorem norm_dlAngleDelayAtom (N_f N_h N_v : ℕ) (fΔ lh lv fD c τ θ φ : ℝ)
    (nij : Fin N_f × (Fin N_h × Fin N_v)) :
    ‖dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ nij‖ = 1 := by
  rw [dlAngleDelayAtom_apply, norm_mul, norm_delayVec, norm_steerVec, one_mul]

/-- Squared Euclidean norm of `ulAngleDelayAtom` equals `N_f * N_h * N_v`. -/
theorem sum_normSq_ulAngleDelayAtom (N_f N_h N_v : ℕ) (fΔ lh lv fU c τ θ φ : ℝ) :
    ∑ nij : Fin N_f × (Fin N_h × Fin N_v),
        Complex.normSq (ulAngleDelayAtom N_f N_h N_v fΔ lh lv fU c τ θ φ nij) =
      (N_f * N_h * N_v : ℝ) := by
  simp only [Complex.normSq_eq_norm_sq, norm_ulAngleDelayAtom, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul,
    mul_assoc]

/-- Squared Euclidean norm of `dlAngleDelayAtom` equals `N_f * N_h * N_v`. -/
theorem sum_normSq_dlAngleDelayAtom (N_f N_h N_v : ℕ) (fΔ lh lv fD c τ θ φ : ℝ) :
    ∑ nij : Fin N_f × (Fin N_h × Fin N_v),
        Complex.normSq (dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ nij) =
      (N_f * N_h * N_v : ℝ) := by
  simp only [Complex.normSq_eq_norm_sq, norm_dlAngleDelayAtom, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul,
    mul_assoc]

/-- Self inner product of `ulAngleDelayAtom` equals `(N_f * N_h * N_v : ℂ)`. -/
theorem star_ulAngleDelayAtom_dotProduct_self (N_f N_h N_v : ℕ) (fΔ lh lv fU c τ θ φ : ℝ) :
    star (ulAngleDelayAtom N_f N_h N_v fΔ lh lv fU c τ θ φ) ⬝ᵥ
        ulAngleDelayAtom N_f N_h N_v fΔ lh lv fU c τ θ φ =
      (N_f * N_h * N_v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, norm_ulAngleDelayAtom,
    one_pow, Complex.ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, mul_assoc]

/-- Self inner product of `dlAngleDelayAtom` equals `(N_f * N_h * N_v : ℂ)`. -/
theorem star_dlAngleDelayAtom_dotProduct_self (N_f N_h N_v : ℕ) (fΔ lh lv fD c τ θ φ : ℝ) :
    star (dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ) ⬝ᵥ
        dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ =
      (N_f * N_h * N_v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, norm_dlAngleDelayAtom,
    one_pow, Complex.ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, mul_assoc]

/-- Full-band uplink space-frequency channel matrix `H^u(t)` with columns indexed by OFDM
subcarriers `n : Fin arr.numSubcarriers`. -/
noncomputable def ulChannelMatrix (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ) :
    Matrix (Fin arr.numHoriz × Fin arr.numVert) (Fin arr.numSubcarriers) ℂ :=
  Matrix.of fun ij n ↦
    arr.ulChannel ch t (subcarrierFreq arr.ulCenterFreq arr.subcarrierSpacing n) ij

/-- Definitional expansion of `ulChannelMatrix`. -/
theorem ulChannelMatrix_def (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ) :
    ulChannelMatrix arr ch t =
      Matrix.of fun ij n ↦
        arr.ulChannel ch t (subcarrierFreq arr.ulCenterFreq arr.subcarrierSpacing n) ij := by rfl

/-- Entrywise evaluation of `ulChannelMatrix`. -/
@[simp, grind =]
theorem ulChannelMatrix_apply (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ)
    (ij : Fin arr.numHoriz × Fin arr.numVert) (n : Fin arr.numSubcarriers) :
    ulChannelMatrix arr ch t ij n =
      arr.ulChannel ch t (subcarrierFreq arr.ulCenterFreq arr.subcarrierSpacing n) ij := by rfl

/-- Vectorized full-band uplink channel `h^u(t) = vec(H^u(t))`. -/
noncomputable def ulChannelVec (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ) :
    Fin arr.numSubcarriers × (Fin arr.numHoriz × Fin arr.numVert) → ℂ :=
  fun nij ↦ ulChannelMatrix arr ch t nij.2 nij.1

/-- Definitional expansion of `ulChannelVec`. -/
theorem ulChannelVec_def (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ) :
    ulChannelVec arr ch t =
      fun nij ↦ arr.ulChannel ch t
        (subcarrierFreq arr.ulCenterFreq arr.subcarrierSpacing nij.1) nij.2 := by rfl

/-- Entrywise evaluation of `ulChannelVec`. -/
@[simp, grind =]
theorem ulChannelVec_apply (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ)
    (nij : Fin arr.numSubcarriers × (Fin arr.numHoriz × Fin arr.numVert)) :
    ulChannelVec arr ch t nij =
      arr.ulChannel ch t (subcarrierFreq arr.ulCenterFreq arr.subcarrierSpacing nij.1) nij.2 := by
  rfl

/-- Compatibility between `ulChannelVec` and entry lookup in `ulChannelMatrix`. -/
theorem ulChannelVec_eq_matrix_entry (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P)
    (t : ℝ) (n : Fin arr.numSubcarriers) (ij : Fin arr.numHoriz × Fin arr.numVert) :
    ulChannelVec arr ch t (n, ij) = ulChannelMatrix arr ch t ij n := by rfl

/-- Vectorized full-band downlink channel `h^d(t)` evaluated across all subcarriers. -/
noncomputable def dlChannelVec (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ) :
    Fin arr.numSubcarriers × (Fin arr.numHoriz × Fin arr.numVert) → ℂ :=
  fun nij ↦
    arr.dlChannel ch t (subcarrierFreq arr.ulCenterFreq arr.subcarrierSpacing nij.1) nij.2

/-- Definitional expansion of `dlChannelVec`. -/
theorem dlChannelVec_def (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ) :
    dlChannelVec arr ch t =
      fun nij ↦ arr.dlChannel ch t
        (subcarrierFreq arr.ulCenterFreq arr.subcarrierSpacing nij.1) nij.2 := by rfl

/-- Entrywise evaluation of `dlChannelVec`. -/
@[simp, grind =]
theorem dlChannelVec_apply (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ)
    (nij : Fin arr.numSubcarriers × (Fin arr.numHoriz × Fin arr.numVert)) :
    dlChannelVec arr ch t nij =
      arr.dlChannel ch t (subcarrierFreq arr.ulCenterFreq arr.subcarrierSpacing nij.1) nij.2 := by
  rfl

/-- Exact multipath angle-delay decomposition of the vectorized uplink channel `h^u(t)`. -/
theorem ulChannelVec_eq_sum (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ) :
    ulChannelVec arr ch t =
      ∑ p : Fin P,
        (ch.ulGain p *
          Complex.exp (Complex.I * ((-2 * Real.pi * arr.ulCenterFreq * ch.delay p : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((dopplerShift ch.velocity (ch.speedAngleCos p)
            arr.ulCenterFreq arr.speedOfLight * t : ℝ) : ℂ))) •
          ulAngleDelayAtom arr.numSubcarriers arr.numHoriz arr.numVert arr.subcarrierSpacing
            arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.speedOfLight (ch.delay p)
            (ch.zenith p) (ch.azimuth p) := by
  ext nij
  simp only [ulChannelVec_apply, UpaArray.ulChannel_apply, ulPathChannel_apply,
    subcarrierFreq_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ulAngleDelayAtom_apply,
    delayVec_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hexp :
      Complex.exp (Complex.I * ((-2 * Real.pi * (arr.ulCenterFreq +
          (nij.1 : ℝ) * arr.subcarrierSpacing) * ch.delay p +
        dopplerShift ch.velocity (ch.speedAngleCos p) arr.ulCenterFreq arr.speedOfLight * t :
        ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-2 * Real.pi * arr.ulCenterFreq * ch.delay p : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((dopplerShift ch.velocity (ch.speedAngleCos p)
          arr.ulCenterFreq arr.speedOfLight * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-2 * Real.pi * ch.delay p * (nij.1 : ℝ) *
          arr.subcarrierSpacing : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Exact multipath angle-delay decomposition of the vectorized downlink channel `h^d(t)`. -/
theorem dlChannelVec_eq_sum (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P) (t : ℝ) :
    dlChannelVec arr ch t =
      ∑ p : Fin P,
        (ch.dlGain p *
          Complex.exp (Complex.I * ((-2 * Real.pi * arr.dlCenterFreq * ch.delay p : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((dopplerShift ch.velocity (ch.speedAngleCos p)
            arr.dlCenterFreq arr.speedOfLight * t : ℝ) : ℂ))) •
          dlAngleDelayAtom arr.numSubcarriers arr.numHoriz arr.numVert arr.subcarrierSpacing
            arr.horizSpacing arr.vertSpacing arr.dlCenterFreq arr.speedOfLight (ch.delay p)
            (ch.zenith p) (ch.azimuth p) := by
  ext nij
  simp only [dlChannelVec_apply, UpaArray.dlChannel_apply, dlPathChannel_apply,
    subcarrierFreq_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dlAngleDelayAtom_apply,
    delayVec_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hexp :
      Complex.exp (Complex.I * ((-2 * Real.pi * (arr.ulCenterFreq +
          (nij.1 : ℝ) * arr.subcarrierSpacing) * ch.delay p -
        2 * Real.pi * (arr.dlCenterFreq - arr.ulCenterFreq) * ch.delay p +
        dopplerShift ch.velocity (ch.speedAngleCos p) arr.dlCenterFreq arr.speedOfLight * t :
        ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-2 * Real.pi * arr.dlCenterFreq * ch.delay p : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((dopplerShift ch.velocity (ch.speedAngleCos p)
          arr.dlCenterFreq arr.speedOfLight * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-2 * Real.pi * ch.delay p * (nij.1 : ℝ) *
          arr.subcarrierSpacing : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Literal source delay vector formula carrying the spurious leading factor
`exp(-j 2π f^u f_Δ τ)`. -/
noncomputable def delayVecWithSpuriousFactor (N_f : ℕ) (fU fΔ τ : ℝ) : Fin N_f → ℂ :=
  Complex.exp (Complex.I * ((-2 * Real.pi * fU * fΔ * τ : ℝ) : ℂ)) • delayVec N_f fΔ τ

/-- Definitional expansion of `delayVecWithSpuriousFactor`. -/
theorem delayVecWithSpuriousFactor_def (N_f : ℕ) (fU fΔ τ : ℝ) :
    delayVecWithSpuriousFactor N_f fU fΔ τ =
      Complex.exp (Complex.I * ((-2 * Real.pi * fU * fΔ * τ : ℝ) : ℂ)) •
        delayVec N_f fΔ τ := by rfl

/-- Entrywise evaluation of `delayVecWithSpuriousFactor`. -/
@[simp, grind =]
theorem delayVecWithSpuriousFactor_apply (N_f : ℕ) (fU fΔ τ : ℝ) (n : Fin N_f) :
    delayVecWithSpuriousFactor N_f fU fΔ τ n =
      Complex.exp (Complex.I * ((-2 * Real.pi * fU * fΔ * τ : ℝ) : ℂ)) *
        delayVec N_f fΔ τ n := by rfl

/-- On the 3GPP NR band n65 array with positive delay `τ = 1 / (2 * 1920000000 * 30000)`, the
spurious leading factor evaluates to `-1` at `n = 0`, whereas the true delay vector entry is `1`.
-/
theorem spuriousFactor_ne_delayVec_nrN65 :
    let τ : ℝ := 1 / (2 * 1920000000 * 30000)
    let n0 : Fin nrN65Array.numSubcarriers :=
      ⟨0, (nrN65Array.isPhysical_iff.mp isPhysical_nrN65Array).1⟩
    0 < τ ∧
      delayVecWithSpuriousFactor nrN65Array.numSubcarriers nrN65Array.ulCenterFreq
        nrN65Array.subcarrierSpacing τ n0 = -1 ∧
      delayVec nrN65Array.numSubcarriers nrN65Array.subcarrierSpacing τ n0 = 1 ∧
      delayVecWithSpuriousFactor nrN65Array.numSubcarriers nrN65Array.ulCenterFreq
        nrN65Array.subcarrierSpacing τ ≠
        delayVec nrN65Array.numSubcarriers nrN65Array.subcarrierSpacing τ := by
  dsimp only
  set τ : ℝ := 1 / (2 * 1920000000 * 30000)
  let n0 : Fin nrN65Array.numSubcarriers :=
    ⟨0, (nrN65Array.isPhysical_iff.mp isPhysical_nrN65Array).1⟩
  have hτ : 0 < τ := by positivity
  have htrue : delayVec nrN65Array.numSubcarriers nrN65Array.subcarrierSpacing τ n0 = 1 := by
    simp [delayVec_apply, n0]
  have hsp :
      delayVecWithSpuriousFactor nrN65Array.numSubcarriers nrN65Array.ulCenterFreq
        nrN65Array.subcarrierSpacing τ n0 = -1 := by
    rw [delayVecWithSpuriousFactor_apply, htrue, mul_one, nrN65Array_ulCenterFreq,
      nrN65Array_subcarrierSpacing]
    have harg :
        Complex.I * ((-2 * Real.pi * 1920000000 * 30000 * τ : ℝ) : ℂ) =
          -(Real.pi * Complex.I) := by
      simp only [τ]
      push_cast
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  refine ⟨hτ, hsp, htrue, fun heq ↦ ?_⟩
  have h0 := congrFun heq n0
  rw [hsp, htrue] at h0
  norm_num at h0

/-! ### 2. Unitary 3D Angle-Delay DFT Matrix, Projection, and Threshold Support -/

/-- Unitary 3D angle-delay DFT matrix `Q = F_{N_f} ⊗ (F_{N_h} ⊗ F_{N_v})ᴴ` acting on
`Fin N_f × (Fin N_h × Fin N_v)`. -/
noncomputable def angleDelayMatrix (N_f N_h N_v : ℕ) :
    Matrix (Fin N_f × (Fin N_h × Fin N_v)) (Fin N_f × (Fin N_h × Fin N_v)) ℂ :=
  Matrix.unitaryDFT1D N_f ⊗ₖ (Matrix.unitaryDFT2D N_h N_v)ᴴ

/-- Definitional expansion of `angleDelayMatrix`. -/
theorem angleDelayMatrix_def (N_f N_h N_v : ℕ) :
    angleDelayMatrix N_f N_h N_v =
      Matrix.unitaryDFT1D N_f ⊗ₖ (Matrix.unitaryDFT2D N_h N_v)ᴴ := by rfl

/-- Entrywise evaluation of `angleDelayMatrix`. -/
@[simp, grind =]
theorem angleDelayMatrix_apply (N_f N_h N_v : ℕ)
    (i j : Fin N_f × (Fin N_h × Fin N_v)) :
    angleDelayMatrix N_f N_h N_v i j =
      Matrix.unitaryDFT1D N_f i.1 j.1 * (Matrix.unitaryDFT2D N_h N_v)ᴴ i.2 j.2 := by rfl

/-- Right unitarity of `angleDelayMatrix`: `Q * Qᴴ = 1`. -/
@[simp]
theorem angleDelayMatrix_mul_conjTranspose (N_f N_h N_v : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v] :
    angleDelayMatrix N_f N_h N_v * (angleDelayMatrix N_f N_h N_v)ᴴ = 1 := by
  rw [angleDelayMatrix_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul, Matrix.unitaryDFT1D_mul_conjTranspose,
    Matrix.conjTranspose_mul_unitaryDFT2D, Matrix.one_kronecker_one]

/-- Left unitarity of `angleDelayMatrix`: `Qᴴ * Q = 1`. -/
@[simp]
theorem conjTranspose_mul_angleDelayMatrix (N_f N_h N_v : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v] :
    (angleDelayMatrix N_f N_h N_v)ᴴ * angleDelayMatrix N_f N_h N_v = 1 := by
  rw [angleDelayMatrix_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul_unitaryDFT1D,
    Matrix.unitaryDFT2D_mul_conjTranspose, Matrix.one_kronecker_one]

/-- `angleDelayMatrix` belongs to the unitary group when `N_f`, `N_h`, and `N_v` are nonzero. -/
theorem angleDelayMatrix_mem_unitaryGroup (N_f N_h N_v : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v] :
    angleDelayMatrix N_f N_h N_v ∈
      Matrix.unitaryGroup (Fin N_f × (Fin N_h × Fin N_v)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact angleDelayMatrix_mul_conjTranspose N_f N_h N_v

/-- The `i`-th column `q_i` of the unitary angle-delay DFT matrix `Q`. -/
noncomputable def angleDelayCol (N_f N_h N_v : ℕ) (i : Fin N_f × (Fin N_h × Fin N_v)) :
    Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
  fun r ↦ angleDelayMatrix N_f N_h N_v r i

/-- Definitional expansion of `angleDelayCol`. -/
theorem angleDelayCol_def (N_f N_h N_v : ℕ) (i : Fin N_f × (Fin N_h × Fin N_v)) :
    angleDelayCol N_f N_h N_v i = fun r ↦ angleDelayMatrix N_f N_h N_v r i := by rfl

/-- Entrywise evaluation of `angleDelayCol`. -/
@[simp, grind =]
theorem angleDelayCol_apply (N_f N_h N_v : ℕ) (i r : Fin N_f × (Fin N_h × Fin N_v)) :
    angleDelayCol N_f N_h N_v i r = angleDelayMatrix N_f N_h N_v r i := by rfl

/-- Multiplying `angleDelayMatrix` by the basis vector `Pi.single i 1` extracts column `q_i`. -/
theorem angleDelayMatrix_mulVec_single (N_f N_h N_v : ℕ)
    (i : Fin N_f × (Fin N_h × Fin N_v)) :
    angleDelayMatrix N_f N_h N_v *ᵥ Pi.single i 1 = angleDelayCol N_f N_h N_v i := by
  ext r
  rw [Matrix.mulVec_single]
  simp [angleDelayCol_apply]

/-- Every column `q_i` of `angleDelayMatrix` has unit Euclidean norm. -/
theorem sum_norm_sq_angleDelayCol (N_f N_h N_v : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v] (i : Fin N_f × (Fin N_h × Fin N_v)) :
    ∑ r : Fin N_f × (Fin N_h × Fin N_v), ‖angleDelayCol N_f N_h N_v i r‖ ^ 2 = 1 := by
  have hunit := congrFun (congrFun (conjTranspose_mul_angleDelayMatrix N_f N_h N_v) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hunit
  have hre := congrArg Complex.re hunit
  simp only [Matrix.conjTranspose_apply, Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [angleDelayCol_apply, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_re]

/-- Angle-delay domain DFT projection `ĝ = Qᴴ *ᵥ x`. -/
noncomputable def angleDelayProj (N_f N_h N_v : ℕ)
    (x : Fin N_f × (Fin N_h × Fin N_v) → ℂ) :
    Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
  (angleDelayMatrix N_f N_h N_v)ᴴ *ᵥ x

/-- Definitional expansion of `angleDelayProj`. -/
theorem angleDelayProj_def (N_f N_h N_v : ℕ) :
    angleDelayProj N_f N_h N_v = fun x ↦ (angleDelayMatrix N_f N_h N_v)ᴴ *ᵥ x := by rfl

/-- Evaluation of `angleDelayProj`. -/
@[simp, grind =]
theorem angleDelayProj_apply (N_f N_h N_v : ℕ)
    (x : Fin N_f × (Fin N_h × Fin N_v) → ℂ) :
    angleDelayProj N_f N_h N_v x = (angleDelayMatrix N_f N_h N_v)ᴴ *ᵥ x := by rfl

/-- Entrywise formula `ĝ_i = q_iᴴ x` for `angleDelayProj`. -/
theorem angleDelayProj_eq_dotProduct (N_f N_h N_v : ℕ)
    (x : Fin N_f × (Fin N_h × Fin N_v) → ℂ) (i : Fin N_f × (Fin N_h × Fin N_v)) :
    angleDelayProj N_f N_h N_v x i = star (angleDelayCol N_f N_h N_v i) ⬝ᵥ x := by
  simp [angleDelayProj_apply, Matrix.mulVec, dotProduct, angleDelayCol_apply]

/-- Exact reconstruction of a vector from its angle-delay DFT projections along the columns of
`Q`. -/
theorem channel_eq_sum_angleDelayProj (N_f N_h N_v : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v]
    (x : Fin N_f × (Fin N_h × Fin N_v) → ℂ) :
    x = ∑ i : Fin N_f × (Fin N_h × Fin N_v),
      angleDelayProj N_f N_h N_v x i • angleDelayCol N_f N_h N_v i := by
  have hQ : angleDelayMatrix N_f N_h N_v *ᵥ (angleDelayProj N_f N_h N_v x) = x := by
    rw [angleDelayProj_apply, Matrix.mulVec_mulVec, angleDelayMatrix_mul_conjTranspose,
      Matrix.one_mulVec]
  ext r
  conv_lhs => rw [← hQ]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    angleDelayCol_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma sum_norm_sq_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (x : ι → ℂ) :
    ∑ k : ι, ‖(U *ᵥ x) k‖ ^ 2 = ∑ j : ι, ‖x j‖ ^ 2 := by
  have hdot : dotProduct (star (U *ᵥ x)) (U *ᵥ x) = dotProduct (star x) x := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  have hre : ∀ v : ι → ℂ, (dotProduct (star v) v).re = ∑ i : ι, ‖v i‖ ^ 2 := fun v ↦ by
    rw [dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  simpa only [hre] using congrArg Complex.re hdot

/-- Parseval energy identity for the unitary angle-delay DFT projection `Qᴴ`. -/
theorem sum_normSq_angleDelayProj (N_f N_h N_v : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v]
    (x : Fin N_f × (Fin N_h × Fin N_v) → ℂ) :
    ∑ i : Fin N_f × (Fin N_h × Fin N_v), ‖angleDelayProj N_f N_h N_v x i‖ ^ 2 =
      ∑ i : Fin N_f × (Fin N_h × Fin N_v), ‖x i‖ ^ 2 := by
  rw [angleDelayProj_apply]
  refine sum_norm_sq_unitary_mulVec ?_ x
  rw [Matrix.conjTranspose_conjTranspose]
  exact angleDelayMatrix_mul_conjTranspose N_f N_h N_v

/-- Energy-threshold support predicate across `N_L` channel snapshots: the columns indexed by
`S` capture at least an `η` fraction of the total angle-delay projection energy. -/
def IsThresholdSupport {N_L : ℕ} (N_f N_h N_v : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (η : ℝ) (S : Finset (Fin N_f × (Fin N_h × Fin N_v))) : Prop :=
  η * (∑ l : Fin N_L, ∑ i : Fin N_f × (Fin N_h × Fin N_v),
      ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2) ≤
    ∑ l : Fin N_L, ∑ i ∈ S, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2

/-- Definitional expansion of `IsThresholdSupport`. -/
theorem isThresholdSupport_def {N_L : ℕ} (N_f N_h N_v : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (η : ℝ) (S : Finset (Fin N_f × (Fin N_h × Fin N_v))) :
    IsThresholdSupport N_f N_h N_v samples η S =
      (η * (∑ l : Fin N_L, ∑ i : Fin N_f × (Fin N_h × Fin N_v),
          ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2) ≤
        ∑ l : Fin N_L, ∑ i ∈ S, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2) := by rfl

/-- Characterization of `IsThresholdSupport`. -/
@[simp, grind =]
theorem isThresholdSupport_iff {N_L : ℕ} (N_f N_h N_v : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (η : ℝ) (S : Finset (Fin N_f × (Fin N_h × Fin N_v))) :
    IsThresholdSupport N_f N_h N_v samples η S ↔
      η * (∑ l : Fin N_L, ∑ i : Fin N_f × (Fin N_h × Fin N_v),
          ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2) ≤
        ∑ l : Fin N_L, ∑ i ∈ S, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2 := by rfl

/-- Whenever `η ≤ 1`, there exists a minimum-cardinality index set `S` satisfying
`IsThresholdSupport`. -/
theorem exists_minCard_thresholdSupport {N_L : ℕ} (N_f N_h N_v : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    {η : ℝ} (hη : η ≤ 1) :
    ∃ S : Finset (Fin N_f × (Fin N_h × Fin N_v)),
      IsThresholdSupport N_f N_h N_v samples η S ∧
      ∀ S' : Finset (Fin N_f × (Fin N_h × Fin N_v)),
        IsThresholdSupport N_f N_h N_v samples η S' → S.card ≤ S'.card := by
  classical
  let T := (Finset.univ : Finset (Finset (Fin N_f × (Fin N_h × Fin N_v)))).filter
    (IsThresholdSupport N_f N_h N_v samples η)
  have huniv : Finset.univ ∈ T := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [isThresholdSupport_iff]
    have hE : 0 ≤ ∑ l : Fin N_L, ∑ i : Fin N_f × (Fin N_h × Fin N_v),
        ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  obtain ⟨S, hST, hmin⟩ := Finset.exists_min_image T Finset.card ⟨Finset.univ, huniv⟩
  refine ⟨S, (Finset.mem_filter.mp hST).2, fun S' hS' ↦ ?_⟩
  exact hmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)

/-- Truncating to any threshold support `S` leaves residual energy at most `(1 - η)` times the
total snapshot energy. -/
theorem residual_energy_le_of_isThresholdSupport {N_L : ℕ} (N_f N_h N_v : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v]
    {samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ} {η : ℝ}
    {S : Finset (Fin N_f × (Fin N_h × Fin N_v))}
    (hS : IsThresholdSupport N_f N_h N_v samples η S) :
    ∑ l : Fin N_L, ∑ r : Fin N_f × (Fin N_h × Fin N_v),
        ‖samples l r - (∑ i ∈ S,
          angleDelayProj N_f N_h N_v (samples l) i • angleDelayCol N_f N_h N_v i) r‖ ^ 2 ≤
      (1 - η) * ∑ l : Fin N_L, ∑ r : Fin N_f × (Fin N_h × Fin N_v), ‖samples l r‖ ^ 2 := by
  have hres_eq : ∀ l : Fin N_L,
      ∑ r : Fin N_f × (Fin N_h × Fin N_v),
          ‖samples l r - (∑ i ∈ S,
            angleDelayProj N_f N_h N_v (samples l) i • angleDelayCol N_f N_h N_v i) r‖ ^ 2 =
        ∑ i ∈ Sᶜ, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2 := by
    intro l
    let z : Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
      fun i ↦ if i ∈ S then 0 else angleDelayProj N_f N_h N_v (samples l) i
    have hdiff :
        (fun r ↦ samples l r - (∑ i ∈ S,
          angleDelayProj N_f N_h N_v (samples l) i • angleDelayCol N_f N_h N_v i) r) =
        angleDelayMatrix N_f N_h N_v *ᵥ z := by
      ext r
      have hdecomp := congrFun (channel_eq_sum_angleDelayProj N_f N_h N_v (samples l)) r
      have hL :
          samples l r -
            (∑ i ∈ S,
              angleDelayProj N_f N_h N_v (samples l) i • angleDelayCol N_f N_h N_v i) r =
          ∑ i ∈ Sᶜ,
            angleDelayProj N_f N_h N_v (samples l) i * angleDelayMatrix N_f N_h N_v r i := by
        rw [hdecomp]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, angleDelayCol_apply]
        rw [← Finset.sum_add_sum_compl S
          (fun i ↦ angleDelayProj N_f N_h N_v (samples l) i * angleDelayMatrix N_f N_h N_v r i)]
        ring
      have hR : (angleDelayMatrix N_f N_h N_v *ᵥ z) r =
          ∑ i ∈ Sᶜ,
            angleDelayProj N_f N_h N_v (samples l) i * angleDelayMatrix N_f N_h N_v r i := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl S
          (fun i ↦ angleDelayMatrix N_f N_h N_v r i * z i)]
        have hzero : ∑ i ∈ S, angleDelayMatrix N_f N_h N_v r i * z i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [z, hi]
        have hcomp : ∑ i ∈ Sᶜ, angleDelayMatrix N_f N_h N_v r i * z i =
            ∑ i ∈ Sᶜ,
              angleDelayProj N_f N_h N_v (samples l) i * angleDelayMatrix N_f N_h N_v r i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hni : i ∉ S := Finset.mem_compl.mp hi
            simp [z, hni, mul_comm]
        rw [hzero, zero_add, hcomp]
      exact hL.trans hR.symm
    rw [show (∑ r, ‖samples l r - (∑ i ∈ S,
          angleDelayProj N_f N_h N_v (samples l) i • angleDelayCol N_f N_h N_v i) r‖ ^ 2) =
        ∑ r, ‖(angleDelayMatrix N_f N_h N_v *ᵥ z) r‖ ^ 2 from
      Finset.sum_congr rfl fun r _ ↦ by rw [congrFun hdiff r]]
    rw [sum_norm_sq_unitary_mulVec (conjTranspose_mul_angleDelayMatrix N_f N_h N_v) z]
    rw [← Finset.sum_add_sum_compl S (fun i ↦ ‖z i‖ ^ 2)]
    have hz0 : ∑ i ∈ S, ‖z i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [z, hi]
    have hzC : ∑ i ∈ Sᶜ, ‖z i‖ ^ 2 =
        ∑ i ∈ Sᶜ, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hni : i ∉ S := Finset.mem_compl.mp hi
        simp [z, hni]
    rw [hz0, zero_add, hzC]
  have hsplit : ∀ l : Fin N_L,
      ∑ i ∈ S, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2 +
        ∑ i ∈ Sᶜ, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2 =
      ∑ r, ‖samples l r‖ ^ 2 := by
    intro l
    rw [Finset.sum_add_sum_compl, sum_normSq_angleDelayProj]
  have htotal :
      ∑ l : Fin N_L, ∑ i ∈ S, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2 +
        ∑ l : Fin N_L, ∑ i ∈ Sᶜ, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2 =
      ∑ l : Fin N_L, ∑ r, ‖samples l r‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ hsplit l
  have hParseval :
      ∑ l : Fin N_L, ∑ i, ‖angleDelayProj N_f N_h N_v (samples l) i‖ ^ 2 =
        ∑ l : Fin N_L, ∑ r, ‖samples l r‖ ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ sum_normSq_angleDelayProj N_f N_h N_v (samples l)
  rw [isThresholdSupport_iff, hParseval] at hS
  simp_rw [hres_eq]
  linarith [htotal]

/-- Superposition of `M` complex exponentials modeling the discrete-time angle-delay projection
coefficient `ĝ_i^u(t) = ∑_{m=1}^M a_m^u(i) (z_m^u(i))^t`. -/
def ulExponAmp {M : ℕ} (a z : Fin M → ℂ) (t : ℕ) : ℂ :=
  ∑ m : Fin M, a m * z m ^ t

/-- Definitional expansion of `ulExponAmp`. -/
theorem ulExponAmp_def {M : ℕ} (a z : Fin M → ℂ) :
    ulExponAmp a z = fun t ↦ ∑ m : Fin M, a m * z m ^ t := by rfl

/-- Entrywise evaluation of `ulExponAmp`. -/
@[simp, grind =]
theorem ulExponAmp_apply {M : ℕ} (a z : Fin M → ℂ) (t : ℕ) :
    ulExponAmp a z t = ∑ m : Fin M, a m * z m ^ t := by rfl

/-- Truncated angle-delay exponential approximation of the uplink channel over selected DFT
columns `S`. -/
noncomputable def ulDftApproxChannel (N_f N_h N_v M : ℕ)
    (S : Finset (Fin N_f × (Fin N_h × Fin N_v)))
    (a z : (Fin N_f × (Fin N_h × Fin N_v)) → Fin M → ℂ) (t : ℕ) :
    Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
  ∑ i ∈ S, ulExponAmp (a i) (z i) t • angleDelayCol N_f N_h N_v i

/-- Definitional expansion of `ulDftApproxChannel`. -/
theorem ulDftApproxChannel_def (N_f N_h N_v M : ℕ)
    (S : Finset (Fin N_f × (Fin N_h × Fin N_v)))
    (a z : (Fin N_f × (Fin N_h × Fin N_v)) → Fin M → ℂ) :
    ulDftApproxChannel N_f N_h N_v M S a z =
      fun t ↦ ∑ i ∈ S, ulExponAmp (a i) (z i) t • angleDelayCol N_f N_h N_v i := by rfl

/-- Pointwise evaluation of `ulDftApproxChannel`. -/
@[simp, grind =]
theorem ulDftApproxChannel_apply (N_f N_h N_v M : ℕ)
    (S : Finset (Fin N_f × (Fin N_h × Fin N_v)))
    (a z : (Fin N_f × (Fin N_h × Fin N_v)) → Fin M → ℂ) (t : ℕ) :
    ulDftApproxChannel N_f N_h N_v M S a z t =
      ∑ i ∈ S, ulExponAmp (a i) (z i) t • angleDelayCol N_f N_h N_v i := by rfl

/-- Double-sum expansion of `ulDftApproxChannel`. -/
theorem ulDftApproxChannel_eq_sum_sum (N_f N_h N_v M : ℕ)
    (S : Finset (Fin N_f × (Fin N_h × Fin N_v)))
    (a z : (Fin N_f × (Fin N_h × Fin N_v)) → Fin M → ℂ) (t : ℕ) :
    ulDftApproxChannel N_f N_h N_v M S a z t =
      ∑ i ∈ S, ∑ m : Fin M, (a i m * z i m ^ t) • angleDelayCol N_f N_h N_v i := by
  rw [ulDftApproxChannel_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ulExponAmp_apply, Finset.sum_smul]

/-! ### 3. Uplink-to-Downlink Basis Transformation, Dual-Polarization, and On-Grid Matching -/

/-- Downlink angle-delay basis vector obtained from an uplink vector `u` via the unitary
frequency-shift operator `I_{N_f} ⊗ R(θ, φ)`. -/
noncomputable def dlBasisFromUlVec (N_f N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ)
    (u : Fin N_f × (Fin N_h × Fin N_v) → ℂ) :
    Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
  ((1 : Matrix (Fin N_f) (Fin N_f) ℂ) ⊗ₖ spatialRotMatrix N_h N_v lh lv fU fD c θ φ) *ᵥ u

/-- Definitional expansion of `dlBasisFromUlVec`. -/
theorem dlBasisFromUlVec_def (N_f N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ = fun u ↦
      ((1 : Matrix (Fin N_f) (Fin N_f) ℂ) ⊗ₖ
        spatialRotMatrix N_h N_v lh lv fU fD c θ φ) *ᵥ u := by rfl

/-- Evaluation of `dlBasisFromUlVec`. -/
@[simp, grind =]
theorem dlBasisFromUlVec_apply (N_f N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ)
    (u : Fin N_f × (Fin N_h × Fin N_v) → ℂ) :
    dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ u =
      ((1 : Matrix (Fin N_f) (Fin N_f) ℂ) ⊗ₖ
        spatialRotMatrix N_h N_v lh lv fU fD c θ φ) *ᵥ u := by rfl

/-- The full-band spatial rotation operator `I_{N_f} ⊗ R(θ, φ)` is unitary. -/
theorem one_kronecker_spatialRotMatrix_mem_unitaryGroup (N_f N_h N_v : ℕ)
    (lh lv fU fD c θ φ : ℝ) :
    (1 : Matrix (Fin N_f) (Fin N_f) ℂ) ⊗ₖ spatialRotMatrix N_h N_v lh lv fU fD c θ φ ∈
      Matrix.unitaryGroup (Fin N_f × (Fin N_h × Fin N_v)) ℂ :=
  Matrix.kronecker_mem_unitary (one_mem _)
    (spatialRotMatrix_mem_unitaryGroup N_h N_v lh lv fU fD c θ φ)

/-- The operator `I_{N_f} ⊗ R(θ, φ)` maps the uplink angle-delay steering atom `c(τ) ⊗ α^u(θ, φ)`
exactly to the downlink atom `c(τ) ⊗ α^d(θ, φ)`. -/
theorem dlBasisFromUlVec_ulAtom_eq_dlAtom (N_f N_h N_v : ℕ)
    (fΔ lh lv fU fD c τ θ φ : ℝ) :
    dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
        (ulAngleDelayAtom N_f N_h N_v fΔ lh lv fU c τ θ φ) =
      dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ := by
  rw [dlBasisFromUlVec_apply, ulAngleDelayAtom_def, Matrix.kronecker_mulVec_mul,
    Matrix.one_mulVec, steerVec_dl_eq_spatialRotMatrix_mulVec, dlAngleDelayAtom_def]

/-- `dlBasisFromUlVec` preserves the squared Euclidean norm of every vector `u`. -/
theorem sum_norm_sq_dlBasisFromUlVec (N_f N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ)
    (u : Fin N_f × (Fin N_h × Fin N_v) → ℂ) :
    ∑ nij : Fin N_f × (Fin N_h × Fin N_v),
        ‖dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ u nij‖ ^ 2 =
      ∑ nij : Fin N_f × (Fin N_h × Fin N_v), ‖u nij‖ ^ 2 := by
  rw [dlBasisFromUlVec_apply]
  refine sum_norm_sq_unitary_mulVec ?_ u
  simpa only [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp
      (one_kronecker_spatialRotMatrix_mem_unitaryGroup N_f N_h N_v lh lv fU fD c θ φ))

/-- Every transformed column `(I_{N_f} ⊗ R(θ, φ)) *ᵥ q_i` of `angleDelayMatrix` has unit
Euclidean norm. -/
theorem unit_norm_dlBasisFromUlVec (N_f N_h N_v : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v] (lh lv fU fD c θ φ : ℝ)
    (i : Fin N_f × (Fin N_h × Fin N_v)) :
    ∑ nij : Fin N_f × (Fin N_h × Fin N_v),
        ‖dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
          (angleDelayCol N_f N_h N_v i) nij‖ ^ 2 = 1 := by
  rw [sum_norm_sq_dlBasisFromUlVec, sum_norm_sq_angleDelayCol]

/-- Block-diagonal dual-polarized spatial rotation matrix `diag(R(θ, φ), R(θ, φ))`. -/
noncomputable def dualPolRotMatrix (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    Matrix ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v))
      ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v)) ℂ :=
  Matrix.fromBlocks
    (spatialRotMatrix N_h N_v lh lv fU fD c θ φ) 0
    0 (spatialRotMatrix N_h N_v lh lv fU fD c θ φ)

/-- Definitional expansion of `dualPolRotMatrix`. -/
theorem dualPolRotMatrix_def (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    dualPolRotMatrix N_h N_v lh lv fU fD c θ φ =
      Matrix.fromBlocks
        (spatialRotMatrix N_h N_v lh lv fU fD c θ φ) 0
        0 (spatialRotMatrix N_h N_v lh lv fU fD c θ φ) := by rfl

/-- `dualPolRotMatrix` is a unitary matrix. -/
theorem dualPolRotMatrix_mem_unitaryGroup (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    dualPolRotMatrix N_h N_v lh lv fU fD c θ φ ∈
      Matrix.unitaryGroup ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, dualPolRotMatrix_def,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    spatialRotMatrix_mul_conjTranspose_self, Matrix.fromBlocks_one]

/-- Block-diagonal dual-polarized unitary angle-delay DFT matrix. -/
noncomputable def dualPolAngleDelayMatrix (N_f N_h N_v : ℕ) :
    Matrix (Fin N_f × ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v)))
      (Fin N_f × ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v))) ℂ :=
  Matrix.unitaryDFT1D N_f ⊗ₖ
    Matrix.fromBlocks (Matrix.unitaryDFT2D N_h N_v)ᴴ 0 0 (Matrix.unitaryDFT2D N_h N_v)ᴴ

/-- Definitional expansion of `dualPolAngleDelayMatrix`. -/
theorem dualPolAngleDelayMatrix_def (N_f N_h N_v : ℕ) :
    dualPolAngleDelayMatrix N_f N_h N_v =
      Matrix.unitaryDFT1D N_f ⊗ₖ
        Matrix.fromBlocks (Matrix.unitaryDFT2D N_h N_v)ᴴ 0 0
          (Matrix.unitaryDFT2D N_h N_v)ᴴ := by rfl

/-- `dualPolAngleDelayMatrix` is unitary when `N_f`, `N_h`, and `N_v` are nonzero. -/
theorem dualPolAngleDelayMatrix_mem_unitaryGroup (N_f N_h N_v : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v] :
    dualPolAngleDelayMatrix N_f N_h N_v ∈
      Matrix.unitaryGroup (Fin N_f × ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v))) ℂ := by
  refine Matrix.kronecker_mem_unitary ?_ ?_
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact Matrix.unitaryDFT1D_mul_conjTranspose N_f
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul_unitaryDFT2D,
      Matrix.fromBlocks_one]

/-- Dual-polarized uplink-to-downlink basis transformation `(I_{N_f} ⊗ diag(R, R)) *ᵥ u`. -/
noncomputable def dualPolDlBasisFromUlVec (N_f N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ)
    (u : Fin N_f × ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v)) → ℂ) :
    Fin N_f × ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v)) → ℂ :=
  ((1 : Matrix (Fin N_f) (Fin N_f) ℂ) ⊗ₖ dualPolRotMatrix N_h N_v lh lv fU fD c θ φ) *ᵥ u

/-- Definitional expansion of `dualPolDlBasisFromUlVec`. -/
theorem dualPolDlBasisFromUlVec_def (N_f N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    dualPolDlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ = fun u ↦
      ((1 : Matrix (Fin N_f) (Fin N_f) ℂ) ⊗ₖ
        dualPolRotMatrix N_h N_v lh lv fU fD c θ φ) *ᵥ u := by rfl

/-- Evaluation of `dualPolDlBasisFromUlVec`. -/
@[simp, grind =]
theorem dualPolDlBasisFromUlVec_apply (N_f N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ)
    (u : Fin N_f × ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v)) → ℂ) :
    dualPolDlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ u =
      ((1 : Matrix (Fin N_f) (Fin N_f) ℂ) ⊗ₖ
        dualPolRotMatrix N_h N_v lh lv fU fD c θ φ) *ᵥ u := by rfl

/-- Dual-polarized basis rotation acts independently on each polarization block via
`dlBasisFromUlVec`. -/
theorem dualPol_dlBasisFromUlVec_eq (N_f N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ)
    (u : Fin N_f × ((Fin N_h × Fin N_v) ⊕ (Fin N_h × Fin N_v)) → ℂ)
    (n : Fin N_f) (ij : Fin N_h × Fin N_v) :
    dualPolDlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ u (n, Sum.inl ij) =
        dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
          (fun p ↦ u (p.1, Sum.inl p.2)) (n, ij) ∧
      dualPolDlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ u (n, Sum.inr ij) =
        dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
          (fun p ↦ u (p.1, Sum.inr p.2)) (n, ij) := by
  simp only [dualPolDlBasisFromUlVec_apply, dlBasisFromUlVec_apply, Matrix.mulVec, dotProduct,
    Matrix.kronecker_apply, dualPolRotMatrix_def, Fintype.sum_prod_type, Fintype.sum_sum_type]
  constructor
  · refine Finset.sum_congr rfl fun n' _ ↦ ?_
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
  · refine Finset.sum_congr rfl fun n' _ ↦ ?_
    simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

/-- On-grid matching for the delay DFT column: when `τ * f_Δ = k_f / N_f`, scaling the `k_f`-th
column of `F_{N_f}` by `√N_f` recovers `delayVec`. -/
theorem onGrid_delayVec_eq {N_f : ℕ} [NeZero N_f] {fΔ τ : ℝ} {k_f : Fin N_f}
    (hgrid : τ * fΔ = (k_f : ℝ) / (N_f : ℝ)) :
    Real.sqrt (N_f : ℝ) • (Matrix.unitaryDFT1D N_f *ᵥ Pi.single k_f 1) =
      delayVec N_f fΔ τ := by
  have hNf : (0 : ℝ) < (N_f : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_f)
  have hsqrt : (Real.sqrt (N_f : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNf).ne'
  ext n
  rw [Pi.smul_apply, Complex.real_smul, Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.unitaryDFT1D_apply,
    delayVec_apply, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  congr 1
  have hNf_ne : (N_f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNf.ne'
  have hexp : (-2 * Real.pi * τ * (n : ℝ) * fΔ : ℝ) =
      -(2 * Real.pi * (n : ℝ) * (k_f : ℝ) / (N_f : ℝ)) := by
    calc (-2 * Real.pi * τ * (n : ℝ) * fΔ : ℝ)
        = -2 * Real.pi * (n : ℝ) * (τ * fΔ) := by ring
      _ = -2 * Real.pi * (n : ℝ) * ((k_f : ℝ) / (N_f : ℝ)) := by rw [hgrid]
      _ = -(2 * Real.pi * (n : ℝ) * (k_f : ℝ) / (N_f : ℝ)) := by ring
  rw [hexp]
  push_cast
  field_simp [hNf_ne]

/-- On-grid matching for the horizontal spatial steering vector: when
`(l_h f^u / c) * cos θ * cos φ = k_h / N_h`, scaling column `k_h` of `F_{N_h}ᴴ` by `√N_h`
recovers `steerHoriz`. -/
theorem onGrid_steerHoriz_eq {N_h : ℕ} [NeZero N_h] {lh fU c θ φ : ℝ} {k_h : Fin N_h}
    (hgrid : lh * fU / c * Real.cos θ * Real.cos φ = (k_h : ℝ) / (N_h : ℝ)) :
    Real.sqrt (N_h : ℝ) • ((Matrix.unitaryDFT1D N_h)ᴴ *ᵥ Pi.single k_h 1) =
      steerHoriz N_h lh fU c θ φ := by
  have hNh : (0 : ℝ) < (N_h : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_h)
  have hsqrt : (Real.sqrt (N_h : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNh).ne'
  ext i
  rw [Pi.smul_apply, Complex.real_smul, Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.conjTranspose_apply,
    Matrix.unitaryDFT1D_apply, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj, steerHoriz_apply, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  congr 1
  have hNh_ne : (N_h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNh.ne'
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  have hcos : lh * fU / c * (i : ℝ) * Real.cos θ * Real.cos φ =
      (i : ℝ) * ((k_h : ℝ) / (N_h : ℝ)) := by
    calc lh * fU / c * (i : ℝ) * Real.cos θ * Real.cos φ
        = (i : ℝ) * (lh * fU / c * Real.cos θ * Real.cos φ) := by ring
      _ = (i : ℝ) * ((k_h : ℝ) / (N_h : ℝ)) := by rw [hgrid]
  rw [show 2 * Real.pi * (lh * fU / c) * (i : ℝ) * Real.cos θ * Real.cos φ =
      2 * Real.pi * (lh * fU / c * (i : ℝ) * Real.cos θ * Real.cos φ) by ring, hcos]
  push_cast
  field_simp [hNh_ne]

/-- On-grid matching for the vertical spatial steering vector: when `(l_v f^u / c) * cos θ = k_v /
N_v`, scaling column `k_v` of `F_{N_v}ᴴ` by `√N_v` recovers `steerVert`. -/
theorem onGrid_steerVert_eq {N_v : ℕ} [NeZero N_v] {lv fU c θ : ℝ} {k_v : Fin N_v}
    (hgrid : lv * fU / c * Real.cos θ = (k_v : ℝ) / (N_v : ℝ)) :
    Real.sqrt (N_v : ℝ) • ((Matrix.unitaryDFT1D N_v)ᴴ *ᵥ Pi.single k_v 1) =
      steerVert N_v lv fU c θ := by
  have hNv : (0 : ℝ) < (N_v : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_v)
  have hsqrt : (Real.sqrt (N_v : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNv).ne'
  ext i
  rw [Pi.smul_apply, Complex.real_smul, Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.conjTranspose_apply,
    Matrix.unitaryDFT1D_apply, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj, steerVert_apply, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  congr 1
  have hNv_ne : (N_v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNv.ne'
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  have hcos : lv * fU / c * (i : ℝ) * Real.cos θ = (i : ℝ) * ((k_v : ℝ) / (N_v : ℝ)) := by
    calc lv * fU / c * (i : ℝ) * Real.cos θ
        = (i : ℝ) * (lv * fU / c * Real.cos θ) := by ring
      _ = (i : ℝ) * ((k_v : ℝ) / (N_v : ℝ)) := by rw [hgrid]
  rw [show 2 * Real.pi * (lv * fU / c) * (i : ℝ) * Real.cos θ =
      2 * Real.pi * (lv * fU / c * (i : ℝ) * Real.cos θ) by ring, hcos]
  push_cast
  field_simp [hNv_ne]

/-- On-grid DFT column identity: when delay and horizontal/vertical spatial frequencies coincide
with DFT grid bins `(k_f, k_h, k_v)`, the scaled DFT column `√(N_f N_h N_v) • (Q *ᵥ Pi.single
(k_f, (k_h, k_v)) 1)` equals `ulAngleDelayAtom`. -/
theorem onGrid_angleDelayMatrix_mulVec_single {N_f N_h N_v : ℕ}
    [NeZero N_f] [NeZero N_h] [NeZero N_v]
    {fΔ lh lv fU c τ θ φ : ℝ} {k_f : Fin N_f} {k_h : Fin N_h} {k_v : Fin N_v}
    (hf : τ * fΔ = (k_f : ℝ) / (N_f : ℝ))
    (hh : lh * fU / c * Real.cos θ * Real.cos φ = (k_h : ℝ) / (N_h : ℝ))
    (hv : lv * fU / c * Real.cos θ = (k_v : ℝ) / (N_v : ℝ)) :
    Real.sqrt (N_f * N_h * N_v : ℝ) •
        (angleDelayMatrix N_f N_h N_v *ᵥ Pi.single (k_f, (k_h, k_v)) 1) =
      ulAngleDelayAtom N_f N_h N_v fΔ lh lv fU c τ θ φ := by
  have hsq : Real.sqrt (N_f * N_h * N_v : ℝ) =
      Real.sqrt (N_f : ℝ) * (Real.sqrt (N_h : ℝ) * Real.sqrt (N_v : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), mul_assoc]
  have hdf := congrFun (onGrid_delayVec_eq hf)
  have hdh := congrFun (onGrid_steerHoriz_eq hh)
  have hdv := congrFun (onGrid_steerVert_eq hv)
  ext ⟨n, ⟨ih, iv⟩⟩
  simp only [Pi.smul_apply, Complex.real_smul, ulAngleDelayAtom_apply, steerVec_apply]
  rw [angleDelayMatrix_mulVec_single, angleDelayCol_apply, angleDelayMatrix_apply,
    Matrix.unitaryDFT2D_def, Matrix.conjTranspose_kronecker, Matrix.kronecker_apply, hsq]
  have hf_entry := hdf n
  have hh_entry := hdh ih
  have hv_entry := hdv iv
  simp only [Pi.smul_apply, Complex.real_smul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply] at hf_entry hh_entry hv_entry
  rw [← hf_entry, ← hh_entry, ← hv_entry]
  push_cast
  ring

/-- On-grid uplink-to-downlink basis transformation: `dlBasisFromUlVec` maps the `(k_f, (k_h,
k_v))`-th column of `Q` to the `(N_f N_h N_v)^{-1/2}`-scaled downlink atom `dlAngleDelayAtom`
when the path parameters lie on the DFT grid. -/
theorem onGrid_dlBasisFromUlVec_eq {N_f N_h N_v : ℕ}
    [NeZero N_f] [NeZero N_h] [NeZero N_v]
    {fΔ lh lv fU fD c τ θ φ : ℝ} {k_f : Fin N_f} {k_h : Fin N_h} {k_v : Fin N_v}
    (hf : τ * fΔ = (k_f : ℝ) / (N_f : ℝ))
    (hh : lh * fU / c * Real.cos θ * Real.cos φ = (k_h : ℝ) / (N_h : ℝ))
    (hv : lv * fU / c * Real.cos θ = (k_v : ℝ) / (N_v : ℝ)) :
    Real.sqrt (N_f * N_h * N_v : ℝ) •
        dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
          (angleDelayMatrix N_f N_h N_v *ᵥ Pi.single (k_f, (k_h, k_v)) 1) =
      dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ := by
  have hlin :
      Real.sqrt (N_f * N_h * N_v : ℝ) •
          dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
            (angleDelayMatrix N_f N_h N_v *ᵥ Pi.single (k_f, (k_h, k_v)) 1) =
        dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
          (Real.sqrt (N_f * N_h * N_v : ℝ) •
            (angleDelayMatrix N_f N_h N_v *ᵥ Pi.single (k_f, (k_h, k_v)) 1)) := by
    ext nij
    simp only [dlBasisFromUlVec_apply, Pi.smul_apply, Complex.real_smul, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hlin, onGrid_angleDelayMatrix_mulVec_single hf hh hv, dlBasisFromUlVec_ulAtom_eq_dlAtom]

/-- Normalized on-grid uplink-to-downlink basis vector identity in unscaled form. -/
theorem onGrid_dlBasisFromUlVec_eq_inv_sqrt {N_f N_h N_v : ℕ}
    [NeZero N_f] [NeZero N_h] [NeZero N_v]
    {fΔ lh lv fU fD c τ θ φ : ℝ} {k_f : Fin N_f} {k_h : Fin N_h} {k_v : Fin N_v}
    (hf : τ * fΔ = (k_f : ℝ) / (N_f : ℝ))
    (hh : lh * fU / c * Real.cos θ * Real.cos φ = (k_h : ℝ) / (N_h : ℝ))
    (hv : lv * fU / c * Real.cos θ = (k_v : ℝ) / (N_v : ℝ)) :
    dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
        (angleDelayMatrix N_f N_h N_v *ᵥ Pi.single (k_f, (k_h, k_v)) 1) =
      (Real.sqrt (N_f * N_h * N_v : ℝ))⁻¹ •
        dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ := by
  have hpos : 0 < Real.sqrt (N_f * N_h * N_v : ℝ) := by
    refine Real.sqrt_pos.mpr ?_
    have h1 : (0 : ℝ) < N_f := Nat.cast_pos.mpr (NeZero.pos N_f)
    have h2 : (0 : ℝ) < N_h := Nat.cast_pos.mpr (NeZero.pos N_h)
    have h3 : (0 : ℝ) < N_v := Nat.cast_pos.mpr (NeZero.pos N_v)
    positivity
  calc dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
          (angleDelayMatrix N_f N_h N_v *ᵥ Pi.single (k_f, (k_h, k_v)) 1)
      = (Real.sqrt (N_f * N_h * N_v : ℝ))⁻¹ • (Real.sqrt (N_f * N_h * N_v : ℝ) •
          dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ
            (angleDelayMatrix N_f N_h N_v *ᵥ Pi.single (k_f, (k_h, k_v)) 1)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = (Real.sqrt (N_f * N_h * N_v : ℝ))⁻¹ •
          dlAngleDelayAtom N_f N_h N_v fΔ lh lv fD c τ θ φ := by
          rw [onGrid_dlBasisFromUlVec_eq hf hh hv]

/-! ### 4. Doppler Sign Ambiguity and Appendix A DFT/Angle-Inversion Errata -/

/-- Downlink Doppler pole computed from an uplink pole `z` via the unsigned arccos formula
`exp(j arccos(Re(z / ‖z‖)) f^d / f^u)`. -/
noncomputable def eq40DlPoleFromUl (fU fD : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((Real.arccos (z / (‖z‖ : ℂ)).re * fD / fU : ℝ) : ℂ))

/-- Definitional expansion of `eq40DlPoleFromUl`. -/
theorem eq40DlPoleFromUl_def (fU fD : ℝ) :
    eq40DlPoleFromUl fU fD = fun z ↦
      Complex.exp (Complex.I * ((Real.arccos (z / (‖z‖ : ℂ)).re * fD / fU : ℝ) : ℂ)) := by rfl

/-- Evaluation of `eq40DlPoleFromUl`. -/
@[simp, grind =]
theorem eq40DlPoleFromUl_apply (fU fD : ℝ) (z : ℂ) :
    eq40DlPoleFromUl fU fD z =
      Complex.exp (Complex.I * ((Real.arccos (z / (‖z‖ : ℂ)).re * fD / fU : ℝ) : ℂ)) := by rfl

/-- Downlink Doppler pole computed from an uplink pole `z` via the signed principal argument
`exp(j arg(z) f^d / f^u)`. -/
noncomputable def signedArgDlPoleFromUl (fU fD : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((Complex.arg z * fD / fU : ℝ) : ℂ))

/-- Definitional expansion of `signedArgDlPoleFromUl`. -/
theorem signedArgDlPoleFromUl_def (fU fD : ℝ) :
    signedArgDlPoleFromUl fU fD = fun z ↦
      Complex.exp (Complex.I * ((Complex.arg z * fD / fU : ℝ) : ℂ)) := by rfl

/-- Evaluation of `signedArgDlPoleFromUl`. -/
@[simp, grind =]
theorem signedArgDlPoleFromUl_apply (fU fD : ℝ) (z : ℂ) :
    signedArgDlPoleFromUl fU fD z =
      Complex.exp (Complex.I * ((Complex.arg z * fD / fU : ℝ) : ℂ)) := by rfl

/-- For nonnegative uplink phase shifts `w^u ∈ [0, π]`, `eq40DlPoleFromUl` recovers the exact
downlink Doppler pole `exp(j w^u f^d / f^u)`. -/
theorem eq40_arccos_recovers_nonneg {fU fD wU : ℝ} (hw0 : 0 ≤ wU) (hwpi : wU ≤ Real.pi) :
    eq40DlPoleFromUl fU fD (Complex.exp (Complex.I * (wU : ℂ))) =
      Complex.exp (Complex.I * ((wU * fD / fU : ℝ) : ℂ)) := by
  rw [eq40DlPoleFromUl_apply, norm_exp_I_mul_ofReal, Complex.ofReal_one, div_one,
    show Complex.I * (wU : ℂ) = (wU : ℂ) * Complex.I from mul_comm _ _,
    Complex.exp_ofReal_mul_I_re, Real.arccos_cos hw0 hwpi]

/-- On the 3GPP NR band n65 array, the unsigned arccos formula fails for the negative Doppler
phase `w^u = -π / 2`: it returns the conjugate phase `+211π / 384` instead of `-211π / 384`. -/
theorem eq40_arccos_loses_sign_nrN65 :
    let wU : ℝ := -Real.pi / 2
    eq40DlPoleFromUl nrN65Array.ulCenterFreq nrN65Array.dlCenterFreq
        (Complex.exp (Complex.I * (wU : ℂ))) ≠
      Complex.exp (Complex.I *
        ((wU * nrN65Array.dlCenterFreq / nrN65Array.ulCenterFreq : ℝ) : ℂ)) := by
  dsimp only
  set wU : ℝ := -Real.pi / 2
  rw [eq40DlPoleFromUl_apply, norm_exp_I_mul_ofReal, Complex.ofReal_one, div_one,
    show Complex.I * (wU : ℂ) = (wU : ℂ) * Complex.I from mul_comm _ _,
    Complex.exp_ofReal_mul_I_re]
  have hre : Real.cos wU = 0 := by simp [wU, neg_div]
  rw [hre, Real.arccos_zero, nrN65Array_dlCenterFreq, nrN65Array_ulCenterFreq]
  intro heq
  have him := congrArg Complex.im heq
  rw [show Complex.I * ((Real.pi / 2 * 2110000000 / 1920000000 : ℝ) : ℂ) =
        ((211 * Real.pi / 384 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * ((wU * 2110000000 / 1920000000 : ℝ) : ℂ) =
        ((-(211 * Real.pi / 384) : ℝ) : ℂ) * Complex.I by simp only [wU]; push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  have hpos : 0 < Real.sin (211 * Real.pi / 384) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-- For every uplink phase `w^u ∈ (-π, π]`, the signed-argument formula `signedArgDlPoleFromUl`
recovers the exact downlink Doppler pole `exp(j w^u f^d / f^u)`. -/
theorem signedArgDlPoleFromUl_recovers {fU fD wU : ℝ}
    (hw_gt : -Real.pi < wU) (hw_le : wU ≤ Real.pi) :
    signedArgDlPoleFromUl fU fD (Complex.exp (Complex.I * (wU : ℂ))) =
      Complex.exp (Complex.I * ((wU * fD / fU : ℝ) : ℂ)) := by
  rw [signedArgDlPoleFromUl_apply,
    show Complex.I * (wU : ℂ) = (wU : ℂ) * Complex.I from mul_comm _ _,
    Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨hw_gt, hw_le⟩]

/-- Flat 1D Kronecker DFT column formula. -/
noncomputable def appendixAFlatKronCol (N_f N_h N_v : ℕ) (i : ℕ) :
    Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
  fun nij ↦
    Complex.exp (Complex.I * ((-2 * Real.pi * (nij.1 : ℝ) * (i : ℝ) / (N_f : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((-2 * Real.pi * (i : ℝ) *
        ((finProdFinEquiv nij.2 : ℕ) : ℝ) / ((N_h * N_v : ℕ) : ℝ) : ℝ) : ℂ))

/-- Definitional expansion of `appendixAFlatKronCol`. -/
theorem appendixAFlatKronCol_def (N_f N_h N_v : ℕ) (i : ℕ) :
    appendixAFlatKronCol N_f N_h N_v i = fun nij ↦
      Complex.exp (Complex.I * ((-2 * Real.pi * (nij.1 : ℝ) * (i : ℝ) / (N_f : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-2 * Real.pi * (i : ℝ) *
          ((finProdFinEquiv nij.2 : ℕ) : ℝ) / ((N_h * N_v : ℕ) : ℝ) : ℝ) : ℂ)) := by rfl

/-- Entrywise evaluation of `appendixAFlatKronCol`. -/
@[simp, grind =]
theorem appendixAFlatKronCol_apply (N_f N_h N_v : ℕ) (i : ℕ)
    (nij : Fin N_f × (Fin N_h × Fin N_v)) :
    appendixAFlatKronCol N_f N_h N_v i nij =
      Complex.exp (Complex.I * ((-2 * Real.pi * (nij.1 : ℝ) * (i : ℝ) / (N_f : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-2 * Real.pi * (i : ℝ) *
          ((finProdFinEquiv nij.2 : ℕ) : ℝ) / ((N_h * N_v : ℕ) : ℝ) : ℝ) : ℂ)) := by rfl

/-- On the 3GPP NR band n65 array, the flat 1D DFT vector `appendixAFlatKronCol` at `i = 1` does
not match any column of `angleDelayMatrix` (neither unnormalized nor normalized by
`(N_f N_h N_v)^{-1/2}`). -/
theorem appendixA_flatKronCol_ne_angleDelayCol_nrN65 :
    ∀ k : Fin nrN65Array.numSubcarriers × (Fin nrN65Array.numHoriz × Fin nrN65Array.numVert),
      appendixAFlatKronCol nrN65Array.numSubcarriers nrN65Array.numHoriz
          nrN65Array.numVert 1 ≠
        angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert k ∧
      (Real.sqrt ((nrN65Array.numSubcarriers * nrN65Array.numHoriz *
          nrN65Array.numVert : ℕ) : ℝ))⁻¹ •
        appendixAFlatKronCol nrN65Array.numSubcarriers nrN65Array.numHoriz
          nrN65Array.numVert 1 ≠
        angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert k := by
  intro k
  let n0_f : Fin nrN65Array.numSubcarriers :=
    ⟨0, (nrN65Array.isPhysical_iff.mp isPhysical_nrN65Array).1⟩
  let n0_h : Fin nrN65Array.numHoriz :=
    ⟨0, (nrN65Array.isPhysical_iff.mp isPhysical_nrN65Array).2.1⟩
  let n1_v : Fin nrN65Array.numVert := ⟨1, by rw [nrN65Array_numVert]; decide⟩
  let probe : Fin nrN65Array.numSubcarriers × (Fin nrN65Array.numHoriz × Fin nrN65Array.numVert) :=
    (n0_f, (n0_h, n1_v))
  have him_col :
      (angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert k
        probe).im = 0 := by
    rw [angleDelayCol_apply, angleDelayMatrix_apply, Matrix.unitaryDFT2D_def,
      Matrix.conjTranspose_kronecker, Matrix.kronecker_apply, Matrix.unitaryDFT1D_apply,
      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, Matrix.unitaryDFT1D_apply,
      Matrix.unitaryDFT1D_apply]
    have h0 : (n0_f : ℕ) = 0 := rfl
    have hh0 : (n0_h : ℕ) = 0 := rfl
    have hv1 : (n1_v : ℕ) = 1 := rfl
    simp only [probe, h0, hh0, hv1, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, zero_div,
      neg_zero, Complex.exp_zero, mul_one, Complex.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have hnv : ((nrN65Array.numVert : ℕ) : ℂ) = 2 := by rw [nrN65Array_numVert]; norm_num
    have harg :
        (starRingEnd ℂ) (-(2 * (Real.pi : ℂ) * Complex.I * ((k.2.2 : ℕ) : ℂ) /
            ((nrN65Array.numVert : ℕ) : ℂ))) =
          ((((k.2.2 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      rw [hnv]
      simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I, Real.sin_nat_mul_pi]
    simp [-Complex.ofReal_cos, Complex.mul_im]
  have him_raw :
      (appendixAFlatKronCol nrN65Array.numSubcarriers nrN65Array.numHoriz
        nrN65Array.numVert 1 probe).im < 0 := by
    rw [appendixAFlatKronCol_apply]
    have hidx : (finProdFinEquiv (n0_h, n1_v) : ℕ) = 1 := by
      change (1 : ℕ) + nrN65Array.numVert * 0 = 1
      simp
    have hf0 : (n0_f : ℕ) = 0 := rfl
    simp only [probe, hf0, hidx, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one, nrN65Array_numHoriz,
      nrN65Array_numVert]
    rw [show Complex.I * ((-2 * Real.pi / ((8 * 2 : ℕ) : ℝ) : ℝ) : ℂ) =
        ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsqrt_pos :
      0 < (Real.sqrt ((nrN65Array.numSubcarriers * nrN65Array.numHoriz *
        nrN65Array.numVert : ℕ) : ℝ))⁻¹ := by
    rw [inv_pos, Real.sqrt_pos, Nat.cast_pos]
    simp [nrN65Array_numSubcarriers, nrN65Array_numHoriz, nrN65Array_numVert]
  constructor
  · intro h
    have him := congrArg (fun f ↦ (f probe).im) h
    linarith
  · intro h
    have him := congrArg (fun f ↦ (f probe).im) h
    simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at him
    have hprod :
        (Real.sqrt ((nrN65Array.numSubcarriers * nrN65Array.numHoriz *
          nrN65Array.numVert : ℕ) : ℝ))⁻¹ *
          (appendixAFlatKronCol nrN65Array.numSubcarriers nrN65Array.numHoriz
            nrN65Array.numVert 1 probe).im < 0 :=
      mul_neg_of_pos_of_neg hsqrt_pos him_raw
    linarith

/-- On the 3GPP NR band n65 array, the vertical angle-inversion formula yields a ratio at
least `2.11 / 1.92 > 1` for every `i_v ≥ 1`. -/
theorem appendixA_eq962_ratio_gt_one {i_v : ℕ} (hi : 1 ≤ i_v) :
    (211 : ℝ) / 192 ≤
        nrN65Array.speedOfLight * (i_v : ℝ) /
          (nrN65Array.vertSpacing * nrN65Array.ulCenterFreq * (nrN65Array.numVert : ℝ)) ∧
      1 <
        nrN65Array.speedOfLight * (i_v : ℝ) /
          (nrN65Array.vertSpacing * nrN65Array.ulCenterFreq * (nrN65Array.numVert : ℝ)) := by
  rw [nrN65Array_speedOfLight, nrN65Array_vertSpacing, nrN65Array_ulCenterFreq, nrN65Array_numVert]
  have hiv : (1 : ℝ) ≤ (i_v : ℝ) := by exact_mod_cast hi
  have hval :
      (300000000 : ℝ) * (i_v : ℝ) /
          ((300000000 / (2 * 2110000000)) * 1920000000 * (2 : ℕ)) =
        (211 : ℝ) / 192 * (i_v : ℝ) := by
    push_cast
    ring
  rw [hval]
  constructor <;> nlinarith

/-- On the 3GPP NR band n65 array, no real zenith angle `θ` satisfies the vertical cosine
inversion equation for any `i_v ≥ 1` (in particular for `i_v ∈ {1, ..., N_v}`). -/
theorem appendixA_eq962_no_real_angle_nrN65 {i_v : ℕ} (hi : 1 ≤ i_v) :
    ¬ ∃ θ : ℝ,
      Real.cos θ =
        nrN65Array.speedOfLight * (i_v : ℝ) /
          (nrN65Array.vertSpacing * nrN65Array.ulCenterFreq * (nrN65Array.numVert : ℝ)) := by
  rintro ⟨θ, hθ⟩
  have hgt := (appendixA_eq962_ratio_gt_one hi).2
  have hle := Real.cos_le_one θ
  linarith

end Papers.arxiv_2202_05564
