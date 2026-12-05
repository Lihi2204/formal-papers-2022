module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v1),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2201_01422.SensingWaterFilling

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# High-SNR Sensing Rate, Optimal Radar Interference, and FDSAC Comparison

Formalization in Lean 4 under standard Lean axioms of the high-SNR radar sensing rate asymptotics,
post-combining radar interference and effective noise variance under optimal sensing waveforms,
isotropic square-array scaling, and frequency-division sensing and communication (FDSAC) baseline
rate and strict suboptimality for Ouyang, Liu, and Yang, "On the Performance of Uplink ISAC
Systems" (`arXiv:2201.01422v1`).

## Main declarations
- **High-SNR sensing rate asymptotics**: `maxSensingRate_eq_of_highSNR`,
  `tendsto_maxSensingRate_sub_asymp`, `highSNRSlope_sensingRate`.
- **Optimal-waveform radar interference & effective variance**: `sensingRateDet_nonneg`,
  `waterFillingAlloc_zero_pos_of_antitone`, `sigmaSq_canonicalOptimalWaveform`,
  `sigmaSq_canonicalOptimalWaveform_mono_ps`, `one_lt_sigmaSq_canonicalOptimal_zero`,
  `optimal_radar_interference_canonical`, `optimal_radar_interference_canonical_eq_zero_of_ge`,
  `sum_optimal_radar_interference`, `counterexample_corollary_2_right_unitary`.
- **Orthogonal waveform comparison**: `orthRadarWaveform`, `orthRadarWaveform_def`,
  `orthRadarWaveform_mul_conjTranspose`, `trace_orthRadarWaveform_mul_conjTranspose`,
  `sensingRateDet_of_mul_conjTranspose_eq_smul_one`, `sensingRateDet_le_maxSensingRate_of_orth`,
  `sensingRateDet_lt_maxSensingRate_of_orth`, `tendsto_maxSensingRate_sub_orth`,
  `tendsto_orthSensingRate_sub_asymp`, `highSNRSlope_orthSensingRate`.
- **Isotropic square-array scaling**: `sensingRate_identity_square`,
  `isotropicSquareSensingRate`, `isotropicSquareSensingRate_def`,
  `deriv_isotropicSquareSensingRate_pos`, `deriv_isotropicSquareSensingRate_nonneg`,
  `strictMonoOn_isotropicSquareSensingRate`, `tendsto_isotropicSquareSensingRate_atTop`.
- **FDSAC sensing rate & comparison with ISAC**: `fdsacMaxSensingRate`, `fdsacMaxSensingRate_def`,
  `fdsacMaxSensingRate_of_one_le`, `fdsacMaxSensingRate_eq_mul_maxSensingRate`,
  `fdsacMaxSensingRate_eq_waterFilling`, `fdsacMaxSensingRate_zero`,
  `fdsacMaxSensingRate_strictAntiOn_bwFrac`, `fdsacMaxSensingRate_lt_maxSensingRate`.

## Source correspondence
- Section IV (eq. (13), Remark 6): exact high-SNR formula `maxSensingRate_eq_of_highSNR`,
  asymptotic expansion `tendsto_maxSensingRate_sub_asymp`, and high-SNR slope
  `highSNRSlope_sensingRate`.
- Section IV & Appendix D (Corollary 2, eq. (14), Remark 7): effective variance
  `sigmaSq_canonicalOptimalWaveform`, canonical per-slot radar interference
  `optimal_radar_interference_canonical`, vanishing interference in extra slots
  `optimal_radar_interference_canonical_eq_zero_of_ge`, and slot-summed invariance
  `sum_optimal_radar_interference`.
- Section IV (Corollary 3, Remarks 8–9): isotropic square-array sensing rate
  `sensingRate_identity_square`, derivative positivity `deriv_isotropicSquareSensingRate_pos` and
  `deriv_isotropicSquareSensingRate_nonneg`, monotonicity `strictMonoOn_isotropicSquareSensingRate`,
  and large-array limit `tendsto_isotropicSquareSensingRate_atTop`.
- Section VI (Figure 3, orthogonal radar waveform): `orthRadarWaveform`, strict suboptimality
  `sensingRateDet_lt_maxSensingRate_of_orth` for unequal eigenvalues, high-SNR convergence to
  optimal `tendsto_maxSensingRate_sub_orth`, and identical asymptote/slope
  `tendsto_orthSensingRate_sub_asymp`, `highSNRSlope_orthSensingRate`.
- Section IV (FDSAC baseline): FDSAC maximal sensing rate `fdsacMaxSensingRate`, water-filling
  closed form `fdsacMaxSensingRate_eq_waterFilling`, bandwidth-fraction strict antitonicity
  `fdsacMaxSensingRate_strictAntiOn_bwFrac`, and strict dominance of ISAC over FDSAC
  `fdsacMaxSensingRate_lt_maxSensingRate`.

## Formalization notes
- `counterexample_corollary_2_right_unitary`: right-unitary invariance of `S * Sᴴ` allows an
  optimal waveform `S_alt` achieving `maxSensingRate` whose per-slot expected radar interference
  differs from `s_i^⋆ λ_i` at individual slots `1 ≤ i ≤ M`, whereas the canonical aligned waveform
  `canonicalOptimalWaveform` satisfies the per-slot formula and any optimal waveform preserves the
  sum across all `L` time slots (`sum_optimal_radar_interference`).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  Topology

namespace Papers.arxiv_2201_01422

/-! ### 1. High-SNR Sensing Rate Asymptotics -/

section HighSNRSensing

/-- **Exact high-SNR sensing rate formula**: once all eigenmodes are active
(`∀ m, 1 / λ_m ≤ (p_s + ∑_j 1 / λ_j) / M`), `maxSensingRate R_T ps N L` equals
`(N / L) ∑_m log₂(λ_m / M) + (N * M / L) log₂(p_s + ∑_m 1 / λ_m)`. -/
theorem maxSensingRate_eq_of_highSNR {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ}
    (hlarge : ∀ m : Fin M,
      1 / sortedEigenvalues hRT.isHermitian m ≤
        (ps + ∑ j : Fin M, 1 / sortedEigenvalues hRT.isHermitian j) / (M : ℝ)) :
    maxSensingRate R_T ps N L =
      ((N : ℝ) / (L : ℝ)) *
        ∑ m : Fin M, Real.logb 2 (sortedEigenvalues hRT.isHermitian m / (M : ℝ)) +
        ((N * M : ℝ) / (L : ℝ)) *
          Real.logb 2 (ps + ∑ m : Fin M, 1 / sortedEigenvalues hRT.isHermitian m) := by
  let eigs := sortedEigenvalues hRT.isHermitian
  have heigs := sortedEigenvalues_pos hRT
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let C : ℝ := ∑ j : Fin M, 1 / eigs j
  let μ : ℝ := (ps + C) / (M : ℝ)
  have hμ_pos : 0 < μ := lt_of_lt_of_le (one_div_pos.mpr (heigs ⟨0, hM⟩)) (hlarge ⟨0, hM⟩)
  have hps_nn : 0 ≤ ps := by
    have hsum_le : C ≤ ∑ _ : Fin M, μ := Finset.sum_le_sum fun m _ ↦ hlarge m
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ] at hsum_le
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hsum_le; linarith
  have hC_pos : 0 < C := Finset.sum_pos (fun m _ ↦ one_div_pos.mpr (heigs m))
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let ν : ℝ := μ⁻¹
  have hwf_m : ∀ m : Fin M, waterFillingPower eigs ν m = μ - 1 / eigs m := fun m ↦ by
    rw [waterFillingPower_apply, one_div, inv_inv]
    exact max_eq_right (sub_nonneg.mpr (hlarge m))
  have hwf_sum : ∑ m : Fin M, waterFillingPower eigs ν m = ps := by
    simp_rw [hwf_m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change (M : ℝ) * ((ps + C) / (M : ℝ)) - C = ps
    rw [mul_div_cancel₀ _ hM_pos.ne', add_sub_cancel_right]
  have halloc : waterFillingAlloc eigs ps = waterFillingPower eigs ν :=
    waterFillingAlloc_eq_waterFillingPower hM heigs (inv_pos.mpr hμ_pos) hwf_sum
  rw [maxSensingRate_eq_waterFilling hM hML hN hRT hps_nn, optimalSensingRateFormula_def]
  have hterm : ∀ m : Fin M,
      Real.logb 2 (1 + eigs m * waterFillingAlloc eigs ps m) =
        Real.logb 2 (eigs m / (M : ℝ)) + Real.logb 2 (ps + C) := fun m ↦ by
    rw [halloc, hwf_m]
    have hprod : 1 + eigs m * (μ - 1 / eigs m) = (eigs m / (M : ℝ)) * (ps + C) := by
      have heigs_ne : eigs m ≠ 0 := (heigs m).ne'
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      dsimp only [μ]; field_simp [heigs_ne, hM_ne]; ring
    rw [hprod, Real.logb_mul (div_pos (heigs m) hM_pos).ne'
      (add_pos_of_nonneg_of_pos hps_nn hC_pos).ne']
  change ((N : ℝ) / (L : ℝ)) *
      ∑ m : Fin M, Real.logb 2 (1 + eigs m * waterFillingAlloc eigs ps m) =
    ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ)) +
      ((N * M : ℝ) / (L : ℝ)) * Real.logb 2 (ps + C)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add]
  congr 1; ring

/-- **High-SNR asymptotic sensing rate**: as `p_s → ∞`,
`maxSensingRate R_T ps N L - (N * M / L) * (log₂ p_s + (1 / M) ∑_m log₂(λ_m / M)) → 0`. -/
theorem tendsto_maxSensingRate_sub_asymp {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) :
    Tendsto (fun ps : ℝ ↦
        maxSensingRate R_T ps N L -
          ((N * M : ℝ) / (L : ℝ)) *
            (Real.logb 2 ps +
              (1 / (M : ℝ)) *
                ∑ m : Fin M, Real.logb 2 (sortedEigenvalues hRT.isHermitian m / (M : ℝ))))
      atTop (𝓝 0) := by
  let eigs := sortedEigenvalues hRT.isHermitian
  have heigs := sortedEigenvalues_pos hRT
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let C : ℝ := ∑ j : Fin M, 1 / eigs j
  have hC_pos : 0 < C := Finset.sum_pos (fun m _ ↦ one_div_pos.mpr (heigs m))
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let M_max : ℝ := Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun m ↦ 1 / eigs m)
  have hev : ∀ᶠ ps : ℝ in atTop,
      maxSensingRate R_T ps N L -
        ((N * M : ℝ) / (L : ℝ)) *
          (Real.logb 2 ps + (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ))) =
        ((N * M : ℝ) / (L : ℝ)) * Real.logb 2 (1 + C / ps) := by
    filter_upwards [eventually_ge_atTop (max 1 ((M : ℝ) * M_max))] with ps hps
    have hps_pos : 0 < ps := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hps)
    have hlarge : ∀ m : Fin M, 1 / eigs m ≤ (ps + C) / (M : ℝ) := fun m ↦ by
      have hm_le : 1 / eigs m ≤ M_max := Finset.le_sup' (fun j ↦ 1 / eigs j) (Finset.mem_univ m)
      have hM_le : (M : ℝ) * M_max ≤ ps := (le_max_right _ _).trans hps
      exact (le_div_iff₀ hM_pos).mpr (by nlinarith)
    rw [maxSensingRate_eq_of_highSNR hM hML hN hRT hlarge]
    have hlog_diff : Real.logb 2 (ps + C) - Real.logb 2 ps = Real.logb 2 (1 + C / ps) := by
      rw [← Real.logb_div (by positivity) hps_pos.ne', add_div, div_self hps_pos.ne']
    have hcancel : ((N * M : ℝ) / (L : ℝ)) *
        ((1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ))) =
        ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ)) := by
      have hMne := hM_pos.ne'; field_simp [hMne]
    calc ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ)) +
            ((N * M : ℝ) / (L : ℝ)) * Real.logb 2 (ps + C) -
            ((N * M : ℝ) / (L : ℝ)) *
              (Real.logb 2 ps + (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ)))
        = ((N * M : ℝ) / (L : ℝ)) * (Real.logb 2 (ps + C) - Real.logb 2 ps) := by
            rw [mul_add, hcancel]; ring
      _ = ((N * M : ℝ) / (L : ℝ)) * Real.logb 2 (1 + C / ps) := by rw [hlog_diff]
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun ps : ℝ ↦ 1 + C / ps) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
  have h2 : Tendsto (fun ps : ℝ ↦ Real.logb 2 (1 + C / ps)) atTop (𝓝 0) := by
    simpa [Real.logb_one] using h1.logb one_ne_zero
  simpa using tendsto_const_nhds.mul h2

/-- **High-SNR sensing rate slope**: `maxSensingRate R_T ps N L / log₂ p_s → N * M / L` as
`p_s → ∞`. -/
theorem highSNRSlope_sensingRate {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) :
    Tendsto (fun ps : ℝ ↦ maxSensingRate R_T ps N L / Real.logb 2 ps)
      atTop (𝓝 ((N * M : ℝ) / (L : ℝ))) := by
  let eigs := sortedEigenvalues hRT.isHermitian
  let constTerm : ℝ := ((N * M : ℝ) / (L : ℝ)) *
    ((1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ)))
  have hlog_atTop : Tendsto (fun ps : ℝ ↦ Real.logb 2 ps) atTop atTop :=
    (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num))).comp tendsto_id
  have hq₁ := (tendsto_maxSensingRate_sub_asymp hM hML hN hRT).div_atTop hlog_atTop
  have hq₂ : Tendsto (fun ps : ℝ ↦ constTerm / Real.logb 2 ps) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hev : ∀ᶠ ps : ℝ in atTop,
      maxSensingRate R_T ps N L / Real.logb 2 ps =
        ((maxSensingRate R_T ps N L -
          ((N * M : ℝ) / (L : ℝ)) *
            (Real.logb 2 ps + (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ)))) /
          Real.logb 2 ps) +
        (constTerm / Real.logb 2 ps) + ((N * M : ℝ) / (L : ℝ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ps hps
    have hlog_pos : 0 < Real.logb 2 ps := Real.logb_pos (by norm_num) hps
    dsimp only [constTerm]; field_simp [hlog_pos.ne']; ring
  rw [tendsto_congr' hev]
  simpa using (hq₁.add hq₂).add tendsto_const_nhds

end HighSNRSensing

/-! ### 2. Optimal-Waveform Interference, Isotropic Square Arrays, and FDSAC Baseline -/

section InterferenceAndFDSAC

private lemma eq_ofReal_re_of_posSemidef_diag {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (i : ι) : A i i = ((A i i).re : ℂ) := by
  have h := congrArg Complex.im (hA.isHermitian.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at h
  exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)

private lemma dotProduct_conjTranspose_mul_self {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (i : Fin L) :
    star (fun m ↦ S m i) ⬝ᵥ (R_T *ᵥ (fun m ↦ S m i)) = (Sᴴ * R_T * S) i i := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc]

private lemma norm_quad_canonicalOptimalWaveform {M L : ℕ} (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps : ℝ) (i : Fin L) :
    ‖star (fun m ↦ canonicalOptimalWaveform hML hRT ps m i) ⬝ᵥ
      (R_T *ᵥ (fun m ↦ canonicalOptimalWaveform hML hRT ps m i))‖ =
      if h : i.val < M then
        waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps ⟨i.val, h⟩ *
          sortedEigenvalues hRT.isHermitian ⟨i.val, h⟩
      else 0 := by
  let U : Matrix (Fin M) (Fin M) ℂ := sortedEigenvectorUnitary hRT.isHermitian
  let eigs := sortedEigenvalues hRT.isHermitian
  let sStar := waterFillingAlloc eigs ps
  let Λ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (eigs m : ℂ))
  let E₀ : Matrix (Fin M) (Fin L) ℂ := Matrix.of fun m (l : Fin L) ↦
    if l.val < M then if m.val = l.val then (Real.sqrt (sStar m) : ℂ) else 0 else 0
  have hUU : Uᴴ * U = 1 := sortedEigenvectorUnitary_conjTranspose_mul_self hRT.isHermitian
  have hquad_eq : star (fun m ↦ canonicalOptimalWaveform hML hRT ps m i) ⬝ᵥ
      (R_T *ᵥ (fun m ↦ canonicalOptimalWaveform hML hRT ps m i)) =
      (E₀ᴴ * Λ * E₀) i i := by
    let S₀ := canonicalOptimalWaveform hML hRT ps
    have hS₀_eq : S₀ = U * E₀ := canonicalOptimalWaveform_def hML hRT ps
    have hmul_eq : R_T * (U * E₀) = (U * Λ * Uᴴ) * (U * E₀) :=
      congrArg (· * (U * E₀)) (spectral_theorem_sorted hRT.isHermitian)
    have hprod : (E₀ᴴ * Uᴴ) * ((U * Λ * Uᴴ) * (U * E₀)) = E₀ᴴ * Λ * E₀ := by
      calc (E₀ᴴ * Uᴴ) * ((U * Λ * Uᴴ) * (U * E₀))
          = E₀ᴴ * (Uᴴ * U) * Λ * (Uᴴ * U) * E₀ := by simp only [Matrix.mul_assoc]
        _ = E₀ᴴ * Λ * E₀ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [dotProduct_conjTranspose_mul_self R_T S₀ i, hS₀_eq, Matrix.conjTranspose_mul,
      Matrix.mul_assoc (E₀ᴴ * Uᴴ), hmul_eq, hprod]
  rw [hquad_eq]
  have hEL (m : Fin M) : (E₀ᴴ * Λ) i m =
      if i.val < M then
        if m.val = i.val then (Real.sqrt (sStar m) * eigs m : ℂ) else 0
      else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single m (fun r _ hr ↦ by simp [Λ, hr])
      (fun h ↦ (h (Finset.mem_univ m)).elim)]
    simp only [E₀, Λ, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply_eq]
    split_ifs with hi heq
    · simp [Complex.conj_ofReal]
    · simp [zero_mul]
    · simp [zero_mul]
  split_ifs with hi
  · let m₀ : Fin M := ⟨i.val, hi⟩
    have hentry : (E₀ᴴ * Λ * E₀) i i = ((sStar m₀ * eigs m₀ : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single m₀
        (fun m _ hm ↦ by
          have hne : m.val ≠ i.val := fun h ↦ hm (Fin.ext h)
          simp [hEL m, hi, hne])
        (fun h ↦ (h (Finset.mem_univ m₀)).elim)]
      simp only [hEL m₀, hi, ↓reduceIte, m₀, E₀, Matrix.of_apply, ← Complex.ofReal_mul]
      congr 1
      calc Real.sqrt (sStar m₀) * eigs m₀ * Real.sqrt (sStar m₀)
          = (Real.sqrt (sStar m₀) * Real.sqrt (sStar m₀)) * eigs m₀ := by ring
        _ = sStar m₀ * eigs m₀ := by rw [Real.mul_self_sqrt (waterFillingAlloc_nonneg eigs ps m₀)]
    rw [hentry, Complex.norm_of_nonneg (mul_nonneg (waterFillingAlloc_nonneg eigs ps m₀)
      (sortedEigenvalues_pos hRT m₀).le)]
  · have hentry : (E₀ᴴ * Λ * E₀) i i = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun m _ ↦ by simp [hEL m, hi]
    rw [hentry, norm_zero]

/-- Effective interference-plus-noise variance `σ_i^2` at time slot `i` under the canonical
water-filling optimal radar waveform `S₀`: `1 + s_i^⋆ λ_i` for `i < M` and `1` for `i ≥ M` in the
descending spectral order `λ_0 ≥ ... ≥ λ_{M-1} > 0`. -/
theorem sigmaSq_canonicalOptimalWaveform {M L : ℕ} (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps : ℝ) (i : Fin L) :
    sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i =
      1 + if h : i.val < M then
        waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps ⟨i.val, h⟩ *
          sortedEigenvalues hRT.isHermitian ⟨i.val, h⟩
      else 0 := by
  rw [sigmaSq_def, norm_quad_canonicalOptimalWaveform]

/-- Nonnegativity of `sensingRateDet R_T S N L'` whenever `R_T` is positive semidefinite. -/
theorem sensingRateDet_nonneg {M L : ℕ} {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef)
    (S : Matrix (Fin M) (Fin L) ℂ) (N L' : ℕ) :
    0 ≤ sensingRateDet R_T S N L' := by
  let P : Matrix (Fin L) (Fin L) ℂ := Sᴴ * R_T * S
  have hP : P.PosSemidef := hRT.conjTranspose_mul_mul_same S
  have h1P : (1 + P).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.PosDef.one (n := Fin L)).isHermitian.add hP.isHermitian) fun x hx ↦ by
      rw [Matrix.add_mulVec, dotProduct_add]
      exact add_pos_of_pos_of_nonneg ((Matrix.PosDef.one (n := Fin L)).dotProduct_mulVec_pos hx)
        (hP.dotProduct_mulVec_nonneg x)
  let H := h1P.isHermitian
  have heig : ∀ i : Fin L, 1 ≤ H.eigenvalues i := fun i ↦ by
    let v : Fin L → ℂ := ⇑(H.eigenvectorBasis i)
    have hmul : (1 + P) *ᵥ v = H.eigenvalues i • v := H.mulVec_eigenvectorBasis i
    have hv_norm : star v ⬝ᵥ v = 1 := by
      rw [← dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, H.eigenvectorBasis.orthonormal.1 i]; norm_num
    have hquad : star v ⬝ᵥ ((1 + P) *ᵥ v) = (H.eigenvalues i : ℂ) := by
      calc star v ⬝ᵥ ((1 + P) *ᵥ v) = star v ⬝ᵥ (H.eigenvalues i • v) := by rw [hmul]
        _ = (H.eigenvalues i : ℂ) * (star v ⬝ᵥ v) := by
              simp only [dotProduct, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (H.eigenvalues i : ℂ) := by rw [hv_norm, mul_one]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, hv_norm] at hquad
    have hre := congrArg Complex.re hquad
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith [(Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg v)).1]
  have hdet : 1 ≤ ((1 + P).det).re := by
    have hd : (1 + P).det = ((∏ i : Fin L, H.eigenvalues i : ℝ) : ℂ) := by
      simpa [H, Complex.ofReal_prod] using H.det_eq_prod_eigenvalues
    rw [hd, Complex.ofReal_re]
    suffices ∀ s : Finset (Fin L), 1 ≤ ∏ i ∈ s, H.eigenvalues i from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]; exact one_le_mul_of_one_le_of_one_le (heig a) ih
  rw [sensingRateDet_def]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg L'))
    (Real.logb_nonneg one_lt_two hdet)

/-- Under an antitone positive eigenvalue profile `eigs 0 ≥ eigs 1 ≥ ... > 0` and positive power
budget `0 < ps`, the dominant eigenmode `m = 0` always receives strictly positive water-filling
power `0 < waterFillingAlloc eigs ps ⟨0, hM⟩`. -/
theorem waterFillingAlloc_zero_pos_of_antitone {M : ℕ} (hM : 0 < M) {eigs : Fin M → ℝ}
    (heigs : ∀ m, 0 < eigs m) (hanti : Antitone eigs) {ps : ℝ} (hps : 0 < ps) :
    0 < waterFillingAlloc eigs ps ⟨0, hM⟩ := by
  have hsum : ∑ m : Fin M, waterFillingAlloc eigs ps m = ps :=
    sum_waterFillingAlloc hM heigs hps.le
  have hex : ∃ m : Fin M, 0 < waterFillingAlloc eigs ps m := by
    by_contra hall; push Not at hall
    have h0 : ∑ m : Fin M, waterFillingAlloc eigs ps m = 0 :=
      Finset.sum_eq_zero fun m _ ↦ le_antisymm (hall m) (waterFillingAlloc_nonneg eigs ps m)
    linarith
  obtain ⟨m, hm⟩ := hex
  let ν := (existsUnique_waterFillingLevel hM heigs hps).choose
  have hwf : ∀ j : Fin M, waterFillingAlloc eigs ps j = max 0 (1 / ν - 1 / eigs j) := fun j ↦ by
    dsimp only [ν]; rw [waterFillingAlloc_def, dite_eq_left ⟨hM, heigs, hps⟩,
      waterFillingPower_apply]
  have hm_le : waterFillingAlloc eigs ps m ≤ waterFillingAlloc eigs ps ⟨0, hM⟩ := by
    rw [hwf m, hwf ⟨0, hM⟩]
    have hge : eigs m ≤ eigs ⟨0, hM⟩ := hanti (Fin.mk_le_of_le_val (Nat.zero_le m.val))
    have hrec : 1 / eigs ⟨0, hM⟩ ≤ 1 / eigs m := one_div_le_one_div_of_le (heigs m) hge
    exact max_le_max_left 0 (sub_le_sub_left hrec (1 / ν))
  exact lt_of_lt_of_le hm hm_le

/-- Monotonicity of the per-slot interference-plus-noise variance `σ_i^2` under the canonical
optimal radar waveform with respect to the radar transmit power budget `ps`. -/
theorem sigmaSq_canonicalOptimalWaveform_mono_ps {M L : ℕ} (hM : 0 < M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps₁ ps₂ : ℝ} (hle : ps₁ ≤ ps₂)
    (i : Fin L) :
    sigmaSq R_T (canonicalOptimalWaveform hML hRT ps₁) i ≤
      sigmaSq R_T (canonicalOptimalWaveform hML hRT ps₂) i := by
  rw [sigmaSq_canonicalOptimalWaveform, sigmaSq_canonicalOptimalWaveform]
  split_ifs with h
  · have hmono := waterFillingAlloc_mono hM (sortedEigenvalues_pos hRT) hle ⟨i.val, h⟩
    have heig := (sortedEigenvalues_pos hRT ⟨i.val, h⟩).le
    linarith [mul_le_mul_of_nonneg_right hmono heig]
  · exact le_rfl

/-- At the first time slot `0` (paired with the dominant eigenvalue `λ_1`), any positive sensing
power budget `0 < ps` yields strictly greater interference-plus-noise variance `1 < σ_0^2` than
radar-free slots. -/
theorem one_lt_sigmaSq_canonicalOptimal_zero {M L : ℕ} (hM : 0 < M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ} (hps : 0 < ps) :
    1 < sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) ⟨0, lt_of_lt_of_le hM hML⟩ := by
  rw [sigmaSq_canonicalOptimalWaveform, dite_eq_left hM]
  have halloc := waterFillingAlloc_zero_pos_of_antitone hM (sortedEigenvalues_pos hRT)
    (sortedEigenvalues_antitone hRT.isHermitian) hps
  have heig := sortedEigenvalues_pos hRT ⟨0, hM⟩
  linarith [mul_pos halloc heig]

/-- **Expected post-combining radar interference under the canonical optimal waveform**: for
`S₀ = U_T [Δ^{1/2}, 0]`, `𝔼[‖r_{k,i}‖^2] = s_i^⋆ λ_i` for `i < M` and `0` for `i ≥ M` in the
descending spectral order `λ_0 ≥ ... ≥ λ_{M-1} > 0`. -/
theorem optimal_radar_interference_canonical {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (hML : M ≤ L) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps pc : ℝ)
    (k : Fin K) (i : Fin L) :
    ∫ ω : ISACSampleSpace N M L K,
      ‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1)
        (canonicalOptimalWaveform hML hRT ps) k i‖ ^ 2
      ∂isacMeasure N M L K pc =
      if h : i.val < M then
        waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps ⟨i.val, h⟩ *
          sortedEigenvalues hRT.isHermitian ⟨i.val, h⟩
      else 0 := by
  rw [integral_norm_sq_radarInterference hK hN hRT.posSemidef _ pc k i,
    norm_quad_canonicalOptimalWaveform]

/-- **Vanishing radar interference in extra time slots**: for `M ≤ i.val`, the canonical optimal
waveform produces zero radar interference and `σ_i^2 = 1`. -/
theorem optimal_radar_interference_canonical_eq_zero_of_ge {N M L K : ℕ} (hK : 0 < K)
    (hN : 2 * K ≤ N) (hML : M ≤ L) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    (ps pc : ℝ) (k : Fin K) (i : Fin L) (hi : M ≤ i.val) :
    (∫ ω : ISACSampleSpace N M L K,
      ‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1)
        (canonicalOptimalWaveform hML hRT ps) k i‖ ^ 2
      ∂isacMeasure N M L K pc = 0) ∧
      sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i = 1 := by
  refine ⟨?_, ?_⟩
  · rw [optimal_radar_interference_canonical hK hN hML hRT ps pc k i,
      dite_eq_right (not_lt.mpr hi)]
  · rw [sigmaSq_canonicalOptimalWaveform, dite_eq_right (not_lt.mpr hi), add_zero]

/-- **Total expected radar interference across all `L` time slots**: for *any* optimal waveform `S`
satisfying `S Sᴴ = U_T Δ^⋆ U_Tᴴ`, the sum of expected squared radar interferences over `i : Fin L`
equals `∑_m s_m^⋆ λ_m`. -/
theorem sum_optimal_radar_interference {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps pc : ℝ) (k : Fin K)
    {S : Matrix (Fin M) (Fin L) ℂ}
    (hS : S * Sᴴ = (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal
        (fun m ↦ (waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps m : ℂ)) *
      (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ)ᴴ) :
    ∑ i : Fin L, ∫ ω : ISACSampleSpace N M L K,
      ‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1) S k i‖ ^ 2
      ∂isacMeasure N M L K pc =
      ∑ m : Fin M,
        waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps m *
          sortedEigenvalues hRT.isHermitian m := by
  simp_rw [integral_norm_sq_radarInterference hK hN hRT.posSemidef S pc k]
  let U : Matrix (Fin M) (Fin M) ℂ := sortedEigenvectorUnitary hRT.isHermitian
  let eigs := sortedEigenvalues hRT.isHermitian
  let sStar := waterFillingAlloc eigs ps
  let Λ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (eigs m : ℂ))
  let Δ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (sStar m : ℂ))
  have hUU : Uᴴ * U = 1 := sortedEigenvectorUnitary_conjTranspose_mul_self hRT.isHermitian
  have hpsd_conj : (Sᴴ * R_T * S).PosSemidef := hRT.posSemidef.conjTranspose_mul_mul_same S
  have hterm (i : Fin L) :
      ‖star (fun m ↦ S m i) ⬝ᵥ (R_T *ᵥ (fun m ↦ S m i))‖ = ((Sᴴ * R_T * S) i i).re := by
    rw [dotProduct_conjTranspose_mul_self R_T S i,
      eq_ofReal_re_of_posSemidef_diag hpsd_conj i]
    exact Complex.norm_of_nonneg (Complex.nonneg_iff.mp (hpsd_conj.diag_nonneg (i := i))).1
  simp_rw [hterm]
  have hsum_tr : ∑ i : Fin L, ((Sᴴ * R_T * S) i i).re = ((Sᴴ * R_T * S).trace).re := by
    simp [Matrix.trace, Complex.re_sum]
  have htr_eq : (Sᴴ * R_T * S).trace = (Δ * Λ).trace := by
    calc (Sᴴ * R_T * S).trace = ((Sᴴ * R_T) * S).trace := rfl
      _ = (S * (Sᴴ * R_T)).trace := Matrix.trace_mul_comm _ S
      _ = ((S * Sᴴ) * R_T).trace := by rw [Matrix.mul_assoc]
      _ = ((U * Δ * Uᴴ) * (U * Λ * Uᴴ)).trace := by
            have h1 : (S * Sᴴ) * R_T = (U * Δ * Uᴴ) * (U * Λ * Uᴴ) := by
              rw [hS]; exact congrArg ((U * Δ * Uᴴ) * ·) (spectral_theorem_sorted hRT.isHermitian)
            rw [h1]
      _ = ((U * Δ * (Uᴴ * U) * Λ) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * Δ * Λ)).trace := by rw [hUU, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = ((Uᴴ * U) * (Δ * Λ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Δ * Λ).trace := by rw [hUU, Matrix.one_mul]
  rw [hsum_tr, htr_eq]
  simp only [Δ, Λ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

/-- **Right-unitary invariance counterexample for per-slot optimal radar interference**: for
`N = 2`, `M = 1`, `L = 2`, `K = 1`, `R_T = I_1`, `p_s = 1`, `p_c = 1`, the column-permuted
waveform `S_alt = [0, 1]` satisfies the power constraint and achieves `maxSensingRate 1 1 2 2`,
yet its expected radar interference at slot `i = 0` (`1 ≤ 1 = M`) is `0 ≠ 1 = s_1^⋆ λ_1`. -/
theorem counterexample_corollary_2_right_unitary :
    let R_T : Matrix (Fin 1) (Fin 1) ℂ := 1
    let S_alt : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ l ↦ if l.val = 1 then 1 else 0
    (S_alt * S_altᴴ).trace.re ≤ 1 ∧
      sensingRateDet R_T S_alt 2 2 = maxSensingRate R_T 1 2 2 ∧
      (∫ ω : ISACSampleSpace 2 1 2 1,
        ‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1) S_alt 0 ⟨0, by omega⟩‖ ^ 2
        ∂isacMeasure 2 1 2 1 1) = 0 ∧
      (0 : ℝ) ≠ 1 := by
  dsimp only
  let R_T : Matrix (Fin 1) (Fin 1) ℂ := 1
  let S_alt : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ l ↦ if l.val = 1 then 1 else 0
  have hRT : R_T.PosDef := Matrix.PosDef.one
  have hSS_one : S_alt * S_altᴴ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [S_alt, Matrix.mul_apply, Fin.sum_univ_two]
  have hfeas : (S_alt * S_altᴴ).trace.re ≤ 1 := by simp [hSS_one]
  let eigs := sortedEigenvalues hRT.isHermitian
  have halloc0 : waterFillingAlloc eigs 1 0 = 1 := by
    simpa [Finset.univ_unique] using
      sum_waterFillingAlloc (by omega) (sortedEigenvalues_pos hRT) zero_le_one
  have hΔ : Matrix.diagonal (fun m : Fin 1 ↦ (waterFillingAlloc eigs 1 m : ℂ)) = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact congrArg Complex.ofReal halloc0
  have hopt : sensingRateDet R_T S_alt 2 2 = maxSensingRate R_T 1 2 2 :=
    (achieves_maxSensingRate_iff (by omega) (by omega) (by omega) hRT zero_le_one hfeas).mpr
      (by rw [hSS_one, hΔ, Matrix.mul_one,
        sortedEigenvectorUnitary_mul_conjTranspose hRT.isHermitian])
  have hint : (∫ ω : ISACSampleSpace 2 1 2 1,
      ‖radarInterference (channelMat ω.1) R_T (Matrix.of ω.2.1) S_alt 0 ⟨0, by omega⟩‖ ^ 2
      ∂isacMeasure 2 1 2 1 1) = 0 := by
    rw [integral_norm_sq_radarInterference (by omega) (by omega) hRT.posSemidef S_alt 1 0
      ⟨0, by omega⟩]
    have hcol : (fun m : Fin 1 ↦ S_alt m ⟨0, by omega⟩) = 0 := by
      ext m; fin_cases m; simp [S_alt]
    rw [hcol, Matrix.mulVec_zero, dotProduct_zero, norm_zero]
  exact ⟨hfeas, hopt, hint, zero_ne_one⟩

private lemma sortedEigenvalues_one_eq {N : ℕ} (h1 : (1 : Matrix (Fin N) (Fin N) ℂ).IsHermitian)
    (m : Fin N) : sortedEigenvalues h1 m = 1 := by
  let k : Fin (Fintype.card (Fin N)) := (finCongr (Fintype.card_fin N)).symm m
  let j : Fin N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) k
  have hej := h1.mulVec_eigenvectorBasis j; rw [Matrix.one_mulVec] at hej
  have hnej : (⇑(h1.eigenvectorBasis j) : Fin N → ℂ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (h1.eigenvectorBasis.orthonormal.ne_zero j)
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hnej
  have hr_eq := congrFun hej r
  simp only [Pi.smul_apply, Complex.real_smul] at hr_eq
  have hcoe : ((h1.eigenvalues j : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hr (by rw [one_mul, ← hr_eq])
  have heig_j : h1.eigenvalues j = 1 := Complex.ofReal_injective hcoe
  rw [sortedEigenvalues_def]
  change h1.eigenvalues₀ k = 1
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq h1 k]
  exact heig_j

/-- Orthogonal radar waveform `S_orth = [√(p_s / M) I_M, 0]` satisfying
`S_orth S_orthᴴ = (p_s / M) I_M`. -/
def orthRadarWaveform {M L : ℕ} (_hML : M ≤ L) (ps : ℝ) : Matrix (Fin M) (Fin L) ℂ :=
  Matrix.of fun m (l : Fin L) ↦
    if l.val < M then if m.val = l.val then (Real.sqrt (ps / (M : ℝ)) : ℂ) else 0 else 0

/-- Definitional unfolding of `orthRadarWaveform`. -/
theorem orthRadarWaveform_def {M L : ℕ} (_hML : M ≤ L) (ps : ℝ) :
    orthRadarWaveform _hML ps = Matrix.of fun m (l : Fin L) ↦
      if l.val < M then if m.val = l.val then (Real.sqrt (ps / (M : ℝ)) : ℂ) else 0 else 0 := by
  rfl

/-- Sample covariance `S_orth S_orthᴴ = (p_s / M) I_M` of the orthogonal radar waveform when
`M ≤ L` and `0 ≤ ps`. -/
theorem orthRadarWaveform_mul_conjTranspose {M L : ℕ} (hML : M ≤ L) {ps : ℝ} (hps : 0 ≤ ps) :
    orthRadarWaveform hML ps * (orthRadarWaveform hML ps)ᴴ =
      ((ps / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  ext m₁ m₂
  simp only [orthRadarWaveform_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply]
  by_cases hm : m₁ = m₂
  · subst hm
    let l₀ : Fin L := ⟨m₁.val, lt_of_lt_of_le m₁.isLt hML⟩
    rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ ?_) (fun h ↦ (h (Finset.mem_univ l₀)).elim)]
    · simp only [l₀, m₁.isLt, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, smul_eq_mul, mul_one]
      exact congrArg Complex.ofReal (Real.mul_self_sqrt (div_nonneg hps (Nat.cast_nonneg M)))
    · by_cases hlt : l.val < M
      · by_cases heq : m₁.val = l.val
        · exact absurd (Fin.ext heq.symm) hl
        · simp [hlt, heq]
      · simp [hlt]
  · rw [ite_eq_right hm, smul_zero]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlt : l.val < M
    · by_cases h1 : m₁.val = l.val <;> by_cases h2 : m₂.val = l.val
      · exact absurd (Fin.ext (h1.trans h2.symm)) hm
      · simp [hlt, h1, h2]
      · simp [hlt, h1, h2]
      · simp [hlt, h1, h2, star_zero]
    · simp [hlt, star_zero]

/-- Transmit power `Re(tr(S_orth S_orthᴴ)) = ps` of the orthogonal radar waveform for `0 < M ≤ L`
and `0 ≤ ps`. -/
theorem trace_orthRadarWaveform_mul_conjTranspose {M L : ℕ} (hM : 0 < M) (hML : M ≤ L) {ps : ℝ}
    (hps : 0 ≤ ps) :
    ((orthRadarWaveform hML ps * (orthRadarWaveform hML ps)ᴴ).trace).re = ps := by
  rw [orthRadarWaveform_mul_conjTranspose hML hps, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.natCast_re, Fintype.card_fin]
  exact div_mul_cancel₀ ps (Nat.cast_ne_zero.mpr hM.ne')

/-- Sensing rate achieved by any waveform `S` satisfying the orthogonal design constraint
`S Sᴴ = (p_s / M) I_M`. -/
theorem sensingRateDet_of_mul_conjTranspose_eq_smul_one {M L N : ℕ} {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) {ps : ℝ} (hps : 0 ≤ ps) {S : Matrix (Fin M) (Fin L) ℂ}
    (hSS : S * Sᴴ = ((ps / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) :
    sensingRateDet R_T S N L =
      ((N : ℝ) / (L : ℝ)) *
        ∑ m : Fin M, Real.logb 2 (1 + (ps / (M : ℝ)) * sortedEigenvalues hRT.isHermitian m) := by
  let U : Matrix (Fin M) (Fin M) ℂ := sortedEigenvectorUnitary hRT.isHermitian
  let eigs := sortedEigenvalues hRT.isHermitian
  let Λ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (eigs m : ℂ))
  have hU_mul : U * Uᴴ = 1 := sortedEigenvectorUnitary_mul_conjTranspose hRT.isHermitian
  have hdet : (1 + Sᴴ * R_T * S).det =
      ((∏ m : Fin M, (1 + (ps / (M : ℝ)) * eigs m) : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc Sᴴ, Matrix.det_one_add_mul_comm Sᴴ (R_T * S),
      Matrix.mul_assoc R_T S Sᴴ, hSS, Matrix.mul_smul, Matrix.mul_one,
      spectral_theorem_sorted hRT.isHermitian]
    have hsmul_conj :
        ((ps / (M : ℝ) : ℝ) : ℂ) • (U * Λ * Uᴴ) = U * (((ps / (M : ℝ) : ℝ) : ℂ) • Λ) * Uᴴ := by
      rw [← smul_mul_assoc, ← mul_smul_comm]
    have hadd_u : U * Uᴴ + U * (((ps / (M : ℝ) : ℝ) : ℂ) • Λ) * Uᴴ =
        U * (1 + ((ps / (M : ℝ) : ℝ) : ℂ) • Λ) * Uᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [hsmul_conj, ← hU_mul, hadd_u, Matrix.det_mul, Matrix.det_mul, mul_comm (U.det),
      mul_assoc (1 + ((ps / (M : ℝ) : ℝ) : ℂ) • Λ).det, ← Matrix.det_mul, hU_mul,
      Matrix.det_one, mul_one]
    have hdiag : (1 : Matrix (Fin M) (Fin M) ℂ) + ((ps / (M : ℝ) : ℝ) : ℂ) • Λ =
        Matrix.diagonal (fun m ↦ ((1 + (ps / (M : ℝ)) * eigs m : ℝ) : ℂ)) := by
      ext m₁ m₂
      by_cases hm : m₁ = m₂
      · subst hm; simp [Λ]
      · simp [Λ, hm]
    rw [hdiag, Matrix.det_diagonal, Complex.ofReal_prod]
  rw [sensingRateDet_def, hdet, Complex.ofReal_re,
    Real.logb_prod _ _ (fun m _ ↦ by
      have := sortedEigenvalues_pos hRT m; have := div_nonneg hps (Nat.cast_nonneg M); positivity)]

/-- Any orthogonal radar waveform `S Sᴴ = (p_s / M) I_M` is bounded above in sensing rate by the
optimal water-filling sensing rate `maxSensingRate R_T ps N L`. -/
theorem sensingRateDet_le_maxSensingRate_of_orth {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L)
    (hN : 0 < N) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ} (hps : 0 ≤ ps)
    {S : Matrix (Fin M) (Fin L) ℂ}
    (hSS : S * Sᴴ = ((ps / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) :
    sensingRateDet R_T S N L ≤ maxSensingRate R_T ps N L := by
  have htr : (S * Sᴴ).trace.re ≤ ps := by
    rw [hSS, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re, Fintype.card_fin,
      div_mul_cancel₀ ps (Nat.cast_ne_zero.mpr hM.ne')]
  rw [maxSensingRate_eq_waterFilling hM hML hN hRT hps]
  exact (sensingRateDet_le_optimal hM hML hN hRT hps htr).1

/-- **Strict superiority of water-filling optimal waveform over orthogonal waveform**: whenever
`0 < M ≤ L`, `0 < N`, `R_T > 0`, `0 < p_s`, and `R_T` has two distinct eigenvalues
(`∃ m₁ m₂, sortedEigenvalues hRT.isHermitian m₁ ≠ sortedEigenvalues hRT.isHermitian m₂`), any
orthogonal waveform `S Sᴴ = (p_s / M) I_M` yields strictly lower sensing rate than
`maxSensingRate R_T ps N L`. -/
theorem sensingRateDet_lt_maxSensingRate_of_orth {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L)
    (hN : 0 < N) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ} (hps : 0 < ps)
    {S : Matrix (Fin M) (Fin L) ℂ}
    (hSS : S * Sᴴ = ((ps / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
    (hne_eigs : ∃ m₁ m₂ : Fin M,
      sortedEigenvalues hRT.isHermitian m₁ ≠ sortedEigenvalues hRT.isHermitian m₂) :
    sensingRateDet R_T S N L < maxSensingRate R_T ps N L := by
  refine lt_of_le_of_ne (sensingRateDet_le_maxSensingRate_of_orth hM hML hN hRT hps.le hSS) ?_
  intro heq
  have htr : (S * Sᴴ).trace.re ≤ ps := by
    rw [hSS, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re, Fintype.card_fin,
      div_mul_cancel₀ ps (Nat.cast_ne_zero.mpr hM.ne')]
  have hopt_SS := (achieves_maxSensingRate_iff hM hML hN hRT hps.le htr).mp heq
  let U : Matrix (Fin M) (Fin M) ℂ := sortedEigenvectorUnitary hRT.isHermitian
  let eigs := sortedEigenvalues hRT.isHermitian
  let sStar := waterFillingAlloc eigs ps
  let Δ : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun m ↦ (sStar m : ℂ))
  have hUU : Uᴴ * U = 1 := sortedEigenvectorUnitary_conjTranspose_mul_self hRT.isHermitian
  have hdiag_eq : ((ps / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) = Δ := by
    calc ((ps / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
        = Uᴴ * (((ps / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * U := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hUU]
      _ = Uᴴ * (U * Δ * Uᴴ) * U := by rw [← hSS, hopt_SS]
      _ = (Uᴴ * U) * Δ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Δ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hs_const : ∀ m : Fin M, sStar m = ps / (M : ℝ) := fun m ↦ by
    have hm := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ (A m m).re) hdiag_eq.symm
    simpa [Δ] using hm
  let ν := (existsUnique_waterFillingLevel hM (sortedEigenvalues_pos hRT) hps).choose
  have hs_pow : ∀ m : Fin M, sStar m = max 0 (1 / ν - 1 / eigs m) := fun m ↦ by
    dsimp only [sStar, ν]
    rw [waterFillingAlloc_def, dite_eq_left ⟨hM, sortedEigenvalues_pos hRT, hps⟩,
      waterFillingPower_apply]
  have hs_pos : ∀ m : Fin M, 0 < ps / (M : ℝ) := fun _ ↦ div_pos hps (Nat.cast_pos.mpr hM)
  obtain ⟨m₁, m₂, hm₁₂⟩ := hne_eigs
  have hinv_eq : ∀ m : Fin M, 1 / ν - 1 / eigs m = ps / (M : ℝ) := fun m ↦ by
    have hm_pos : 0 < max 0 (1 / ν - 1 / eigs m) := by rw [← hs_pow m, hs_const m]; exact hs_pos m
    have hgt : 0 < 1 / ν - 1 / eigs m := by
      rcases le_or_gt (1 / ν - 1 / eigs m) 0 with hle | hgt
      · rw [max_eq_left hle] at hm_pos; linarith
      · exact hgt
    have hmax := hs_pow m
    rw [hs_const m, max_eq_right hgt.le] at hmax
    exact hmax.symm
  have heq_rec : (eigs m₁)⁻¹ = (eigs m₂)⁻¹ := by
    have h1 := hinv_eq m₁; have h2 := hinv_eq m₂
    simp only [one_div] at h1 h2; linarith
  exact hm₁₂ (inv_injective heq_rec)

/-- **High-SNR equivalence of orthogonal and optimal waveforms**: as `p_s → ∞`,
`maxSensingRate R_T ps N L - sensingRateDet R_T (orthRadarWaveform hML ps) N L → 0`. -/
theorem tendsto_maxSensingRate_sub_orth {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) :
    Tendsto (fun ps : ℝ ↦
        maxSensingRate R_T ps N L - sensingRateDet R_T (orthRadarWaveform hML ps) N L)
      atTop (𝓝 0) := by
  let eigs := sortedEigenvalues hRT.isHermitian
  have heigs := sortedEigenvalues_pos hRT
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hev_orth : ∀ᶠ ps : ℝ in atTop,
      sensingRateDet R_T (orthRadarWaveform hML ps) N L -
        ((N * M : ℝ) / (L : ℝ)) *
          (Real.logb 2 ps + (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ))) =
        ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (1 + (M : ℝ) / (ps * eigs m)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ps hps
    rw [sensingRateDet_of_mul_conjTranspose_eq_smul_one hRT hps.le
      (orthRadarWaveform_mul_conjTranspose hML hps.le)]
    have hterm : ∀ m : Fin M,
        Real.logb 2 (1 + (ps / (M : ℝ)) * eigs m) -
          (Real.logb 2 ps + Real.logb 2 (eigs m / (M : ℝ))) =
          Real.logb 2 (1 + (M : ℝ) / (ps * eigs m)) := fun m ↦ by
      have hm_pos : 0 < eigs m := heigs m
      have hm_ne : eigs m ≠ 0 := hm_pos.ne'
      have hprod : 1 + (ps / (M : ℝ)) * eigs m =
          (ps * (eigs m / (M : ℝ))) * (1 + (M : ℝ) / (ps * eigs m)) := by
        field_simp [hM_pos.ne', hps.ne', hm_ne]; ring
      rw [hprod, Real.logb_mul (mul_pos hps (div_pos hm_pos hM_pos)).ne' (by positivity),
        Real.logb_mul hps.ne' (div_pos hm_pos hM_pos).ne']
      ring
    have hcancel : ((N * M : ℝ) / (L : ℝ)) *
        ((1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ))) =
        ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ)) := by
      field_simp [hM_pos.ne']
    have hsum_log : ((N * M : ℝ) / (L : ℝ)) * Real.logb 2 ps =
        ((N : ℝ) / (L : ℝ)) * ∑ _m : Fin M, Real.logb 2 ps := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (1 + (ps / (M : ℝ)) * eigs m) -
          ((N * M : ℝ) / (L : ℝ)) *
            (Real.logb 2 ps + (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ)))
        = ((N : ℝ) / (L : ℝ)) *
            ∑ m : Fin M, (Real.logb 2 (1 + (ps / (M : ℝ)) * eigs m) -
              (Real.logb 2 ps + Real.logb 2 (eigs m / (M : ℝ)))) := by
          rw [mul_add, hcancel, hsum_log, ← mul_add, ← Finset.sum_add_distrib, ← mul_sub,
            ← Finset.sum_sub_distrib]
      _ = ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (1 + (M : ℝ) / (ps * eigs m)) := by
          simp_rw [hterm]
  have hsum_zero : Tendsto (fun ps : ℝ ↦
      ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (1 + (M : ℝ) / (ps * eigs m)))
      atTop (𝓝 0) := by
    have hterm_tend : ∀ m : Fin M,
        Tendsto (fun ps : ℝ ↦ Real.logb 2 (1 + (M : ℝ) / (ps * eigs m))) atTop (𝓝 0) := fun m ↦ by
      have h1 : Tendsto (fun ps : ℝ ↦ 1 + (M : ℝ) / (ps * eigs m)) atTop (𝓝 1) := by
        simpa [div_mul_eq_div_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const (heigs m)))
      simpa [Real.logb_one] using h1.logb one_ne_zero
    have hsum : Tendsto (fun ps : ℝ ↦
        ∑ m : Fin M, Real.logb 2 (1 + (M : ℝ) / (ps * eigs m))) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun m _ ↦ hterm_tend m
    simpa using hsum.const_mul ((N : ℝ) / (L : ℝ))
  have horth_asymp : Tendsto (fun ps : ℝ ↦
      sensingRateDet R_T (orthRadarWaveform hML ps) N L -
        ((N * M : ℝ) / (L : ℝ)) *
          (Real.logb 2 ps + (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (eigs m / (M : ℝ))))
      atTop (𝓝 0) :=
    (tendsto_congr' hev_orth).mpr hsum_zero
  have hsub := (tendsto_maxSensingRate_sub_asymp hM hML hN hRT).sub horth_asymp
  rw [sub_zero] at hsub
  exact hsub.congr fun ps ↦ by dsimp only [eigs]; ring

/-- **High-SNR asymptotic expansion of the orthogonal radar waveform**: `sensingRateDet` for
`orthRadarWaveform` satisfies the exact same high-SNR expansion eq. (13) as the optimal waveform. -/
theorem tendsto_orthSensingRate_sub_asymp {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) :
    Tendsto (fun ps : ℝ ↦
        sensingRateDet R_T (orthRadarWaveform hML ps) N L -
          ((N * M : ℝ) / (L : ℝ)) *
            (Real.logb 2 ps +
              (1 / (M : ℝ)) *
                ∑ m : Fin M, Real.logb 2 (sortedEigenvalues hRT.isHermitian m / (M : ℝ))))
      atTop (𝓝 0) := by
  have hsub := (tendsto_maxSensingRate_sub_asymp hM hML hN hRT).sub
    (tendsto_maxSensingRate_sub_orth hM hML hN hRT)
  rw [sub_zero] at hsub
  exact hsub.congr fun ps ↦ by ring

/-- **High-SNR slope of the orthogonal radar waveform**: `N * M / L`. -/
theorem highSNRSlope_orthSensingRate {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) :
    Tendsto (fun ps : ℝ ↦ sensingRateDet R_T (orthRadarWaveform hML ps) N L / Real.logb 2 ps)
      atTop (𝓝 ((N * M : ℝ) / (L : ℝ))) := by
  have hlog_atTop : Tendsto (fun ps : ℝ ↦ Real.logb 2 ps) atTop atTop :=
    (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num))).comp tendsto_id
  have hdiff := (tendsto_maxSensingRate_sub_orth hM hML hN hRT).div_atTop hlog_atTop
  have hsub := (highSNRSlope_sensingRate hM hML hN hRT).sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ps hps
  have hlog_ne : Real.logb 2 ps ≠ 0 := (Real.logb_pos (by norm_num) hps).ne'
  field_simp [hlog_ne]; ring

/-- **Isotropic square-array sensing rate**: when `R_T = I_N` and `M = L = N > 0`,
`maxSensingRate 1 ps N N = N * log₂(1 + p_s / N)`. -/
theorem sensingRate_identity_square {N : ℕ} (hN : 0 < N) {ps : ℝ} (hps : 0 ≤ ps) :
    maxSensingRate (1 : Matrix (Fin N) (Fin N) ℂ) ps N N =
      (N : ℝ) * Real.logb 2 (1 + ps / (N : ℝ)) := by
  have hRT : (1 : Matrix (Fin N) (Fin N) ℂ).PosDef := Matrix.PosDef.one
  let eigs := sortedEigenvalues hRT.isHermitian
  have heigs1 : ∀ m : Fin N, eigs m = 1 := sortedEigenvalues_one_eq hRT.isHermitian
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have halloc : ∀ m : Fin N, waterFillingAlloc eigs ps m = ps / (N : ℝ) := by
    rcases eq_or_lt_of_le hps with rfl | hps_pos
    · intro m; simp [waterFillingAlloc_of_nonpos eigs le_rfl]
    · let ν : ℝ := (ps / (N : ℝ) + 1)⁻¹
      have hν_pos : 0 < ν := inv_pos.mpr (by positivity)
      have hpow : ∀ m : Fin N, waterFillingPower eigs ν m = ps / (N : ℝ) := fun m ↦ by
        rw [waterFillingPower_apply, heigs1 m, one_div, inv_inv, div_one, add_sub_cancel_right]
        exact max_eq_right (div_nonneg hps_pos.le hN_pos.le)
      have hsum : ∑ m : Fin N, waterFillingPower eigs ν m = ps := by
        simp_rw [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hN_pos.ne'
      intro m
      rw [waterFillingAlloc_eq_waterFillingPower hN (sortedEigenvalues_pos hRT) hν_pos hsum, hpow m]
  rw [maxSensingRate_eq_waterFilling hN le_rfl hN hRT hps, optimalSensingRateFormula_def]
  have hsum_eq : ∑ m : Fin N, Real.logb 2 (1 + eigs m * waterFillingAlloc eigs ps m) =
      (N : ℝ) * Real.logb 2 (1 + ps / (N : ℝ)) := by
    simp only [heigs1, halloc, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum_eq, div_self hN_pos.ne', one_mul]

/-- Isotropic square-array sensing rate function `R(x) = x * log₂(1 + p_s / x)`. -/
def isotropicSquareSensingRate (ps x : ℝ) : ℝ :=
  x * Real.logb 2 (1 + ps / x)

/-- Definitional unfolding of `isotropicSquareSensingRate`. -/
theorem isotropicSquareSensingRate_def (ps x : ℝ) :
    isotropicSquareSensingRate ps x = x * Real.logb 2 (1 + ps / x) := by rfl

private lemma hasDerivAt_isotropicSquareSensingRate {ps x : ℝ} (hps : 0 < ps) (hx : 0 < x) :
    HasDerivAt (isotropicSquareSensingRate ps)
      ((Real.log (1 + ps / x) - ps / (x + ps)) / Real.log 2) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have h1_pos : 0 < 1 + ps / x := by positivity
  have hxp_ne : x + ps ≠ 0 := (by positivity : 0 < x + ps).ne'
  have hdiv : HasDerivAt (fun y : ℝ ↦ 1 + ps / y) (-ps / x ^ 2) x := by
    simpa [one_mul, zero_mul, zero_sub] using
      ((hasDerivAt_const x ps).div (hasDerivAt_id x) hx_ne).const_add (1 : ℝ)
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log (1 + ps / y))
      (1 * Real.log (1 + ps / x) + x * ((-ps / x ^ 2) / (1 + ps / x))) x :=
    (hasDerivAt_id x).mul (hdiv.log h1_pos.ne')
  have hsimp : 1 * Real.log (1 + ps / x) + x * ((-ps / x ^ 2) / (1 + ps / x)) =
      Real.log (1 + ps / x) - ps / (x + ps) := by
    have h1eq : 1 + ps / x = (x + ps) / x := by field_simp [hx_ne]
    rw [h1eq]; field_simp [hx_ne, hxp_ne]; ring
  rw [hsimp] at hmul
  have heq : isotropicSquareSensingRate ps =
      fun y : ℝ ↦ (y * Real.log (1 + ps / y)) / Real.log 2 := by
    funext y; simp [isotropicSquareSensingRate_def, Real.logb, mul_div_assoc]
  rw [heq]; exact hmul.div_const (Real.log 2)

/-- **Strict positivity of the array-size derivative**: for `p_s > 0` and `x > 0`,
`dR(x)/dx > 0`. -/
theorem deriv_isotropicSquareSensingRate_pos {ps x : ℝ} (hps : 0 < ps) (hx : 0 < x) :
    0 < deriv (isotropicSquareSensingRate ps) x := by
  rw [(hasDerivAt_isotropicSquareSensingRate hps hx).deriv]
  refine div_pos ?_ (Real.log_pos (by norm_num))
  let t : ℝ := x / (x + ps)
  have ht_pos : 0 < t := div_pos hx (by positivity)
  have ht_ne : t ≠ 1 := ne_of_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hlt := Real.log_lt_sub_one_of_pos ht_pos ht_ne
  have hlog_inv : Real.log t = -Real.log (1 + ps / x) := by
    have hinv : t⁻¹ = 1 + ps / x := by dsimp only [t]; rw [inv_div, add_div, div_self hx.ne']
    rw [← hinv, Real.log_inv, neg_neg]
  have hsub : t - 1 = -(ps / (x + ps)) := by
    dsimp only [t]; field_simp [(by positivity : 0 < x + ps).ne']; ring
  linarith

/-- **Nonnegativity of the array-size derivative for `x ≥ 1`**: `0 ≤ dR(x)/dx` whenever `p_s > 0`
and `1 ≤ x`. -/
theorem deriv_isotropicSquareSensingRate_nonneg {ps x : ℝ} (hps : 0 < ps) (hx : 1 ≤ x) :
    0 ≤ deriv (isotropicSquareSensingRate ps) x :=
  (deriv_isotropicSquareSensingRate_pos hps (lt_of_lt_of_le zero_lt_one hx)).le

/-- **Strict monotonicity in antenna and slot count**: `x ↦ x * log₂(1 + p_s / x)` is strictly
increasing on `(0, ∞)` whenever `p_s > 0`. -/
theorem strictMonoOn_isotropicSquareSensingRate {ps : ℝ} (hps : 0 < ps) :
    StrictMonoOn (isotropicSquareSensingRate ps) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := ha
  have hcont : ContinuousOn (isotropicSquareSensingRate ps) (Set.Icc a b) := by
    refine ContinuousOn.mul continuousOn_id ((ContinuousOn.log ?_ ?_).div_const (Real.log 2))
    · exact continuousOn_const.add (continuousOn_const.div continuousOn_id
        fun y hy ↦ (lt_of_lt_of_le ha_pos hy.1).ne')
    · intro y hy; have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hy.1; positivity
  have hdiff : DifferentiableOn ℝ (isotropicSquareSensingRate ps) (Set.Ioo a b) := fun y hy ↦
    (hasDerivAt_isotropicSquareSensingRate hps
      (ha_pos.trans hy.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (isotropicSquareSensingRate ps) hab hcont hdiff
  have hc_pos : 0 < deriv (isotropicSquareSensingRate ps) c :=
    deriv_isotropicSquareSensingRate_pos hps (ha_pos.trans hc.1)
  rw [hderiv] at hc_pos
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hc_pos)

/-- **Large-array asymptotic sensing rate limit**: as `N → ∞`,
`N * log₂(1 + p_s / N) → p_s * log₂ e`. -/
theorem tendsto_isotropicSquareSensingRate_atTop (ps : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.logb 2 (1 + ps / (N : ℝ)))
      atTop (𝓝 (ps * Real.logb 2 (Real.exp 1))) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + ps * t)) ps 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ps).const_add (1 : ℝ)).log (by norm_num)
  have hinv_nhds : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hcomp : Tendsto
      (fun N : ℕ ↦ (((N : ℝ))⁻¹)⁻¹ • (Real.log (1 + ps * (0 + ((N : ℝ))⁻¹)) -
        Real.log (1 + ps * 0)) / Real.log 2)
      atTop (𝓝 (ps / Real.log 2)) :=
    (hderiv.tendsto_slope_zero.comp hinv_nhds).div_const (Real.log 2)
  have hev : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.logb 2 (1 + ps / (N : ℝ)) =
        (((N : ℝ))⁻¹)⁻¹ • (Real.log (1 + ps * (0 + ((N : ℝ))⁻¹)) -
          Real.log (1 + ps * 0)) / Real.log 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [smul_eq_mul, inv_inv, zero_add, mul_zero, add_zero, Real.log_one, sub_zero, Real.logb,
      div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [tendsto_congr' hev]
  simpa [Real.logb, Real.log_exp, div_eq_mul_inv] using hcomp

/-- Maximal sensing rate `R_{s,f}^α` of the frequency-division sensing and communication (FDSAC)
baseline when `1 - α` fraction of the bandwidth is allocated to radar sensing. -/
def fdsacMaxSensingRate {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (ps bwFrac : ℝ)
    (N L : ℕ) : ℝ :=
  if 1 ≤ bwFrac then 0
  else ((N : ℝ) * (1 - bwFrac) / (L : ℝ)) *
    sSup {r : ℝ | ∃ S : Matrix (Fin M) (Fin L) ℂ, (S * Sᴴ).trace.re ≤ ps ∧
      r = Real.logb 2 ((1 + ((1 - bwFrac)⁻¹ : ℂ) • (Sᴴ * R_T * S)).det).re}

/-- Definitional unfolding of `fdsacMaxSensingRate`. -/
theorem fdsacMaxSensingRate_def {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (ps bwFrac : ℝ)
    (N L : ℕ) :
    fdsacMaxSensingRate R_T ps bwFrac N L =
      if 1 ≤ bwFrac then 0
      else ((N : ℝ) * (1 - bwFrac) / (L : ℝ)) *
        sSup {r : ℝ | ∃ S : Matrix (Fin M) (Fin L) ℂ, (S * Sᴴ).trace.re ≤ ps ∧
          r = Real.logb 2 ((1 + ((1 - bwFrac)⁻¹ : ℂ) • (Sᴴ * R_T * S)).det).re} := by rfl

/-- When `1 ≤ α`, FDSAC allocates zero bandwidth to sensing, so `R_{s,f}^α = 0`. -/
theorem fdsacMaxSensingRate_of_one_le {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (ps : ℝ)
    {bwFrac : ℝ} (hbw : 1 ≤ bwFrac) (N L : ℕ) :
    fdsacMaxSensingRate R_T ps bwFrac N L = 0 := by
  rw [fdsacMaxSensingRate_def, ite_eq_left hbw]

private lemma sortedEigenvalues_smul_pos {M : ℕ} {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hRT' : ((c : ℂ) • R_T).IsHermitian) (m : Fin M) :
    sortedEigenvalues hRT' m = c * sortedEigenvalues hRT m := by
  let U : Matrix (Fin M) (Fin M) ℂ := sortedEigenvectorUnitary hRT
  let eigs := sortedEigenvalues hRT
  have hUU : Uᴴ * U = 1 := sortedEigenvectorUnitary_conjTranspose_mul_self hRT
  have hspec : R_T = U * Matrix.diagonal (fun i ↦ (eigs i : ℂ)) * Uᴴ :=
    spectral_theorem_sorted hRT
  have hchar : ((c : ℂ) • R_T).charpoly =
      ∏ i : Fin M, (Polynomial.X - Polynomial.C ((c * eigs i : ℝ) : ℂ)) := by
    have hconj : (c : ℂ) • R_T =
        U * Matrix.diagonal (fun i ↦ ((c * eigs i : ℝ) : ℂ)) * Uᴴ := by
      rw [hspec, ← smul_mul_assoc, ← mul_smul_comm]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
    rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots : ((c : ℂ) • R_T).charpoly.roots =
      Multiset.map (fun i : Fin M ↦ ((c * eigs i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp_rw [Polynomial.roots_X_sub_C]; exact Multiset.bind_singleton _ _
  have hre_roots : ((c : ℂ) • R_T).charpoly.roots.map RCLike.re =
      Multiset.ofList
        (List.ofFn (fun k : Fin (Fintype.card (Fin M)) ↦
          c * hRT.eigenvalues₀ k)) := by
    rw [hroots, Multiset.map_map]
    simp only [Function.comp_def, RCLike.re_to_complex, Complex.ofReal_re]
    rw [Fin.univ_val_map]
    refine congrArg Multiset.ofList (List.ofFn_congr (Fintype.card_fin M).symm _ |>.trans ?_)
    refine congrArg List.ofFn (funext fun k ↦ ?_)
    simp only [eigs, sortedEigenvalues_def]
    congr 2
  have hsort_lhs := hRT'.sort_roots_charpoly_eq_eigenvalues₀
  rw [hre_roots, Multiset.coe_sort] at hsort_lhs
  have hpair :
      (List.ofFn (fun k : Fin (Fintype.card (Fin M)) ↦ c * hRT.eigenvalues₀ k)).Pairwise
        (fun a b ↦ decide (a ≥ b) = true) :=
    List.pairwise_ofFn.mpr fun i j hij ↦
      decide_eq_true (mul_le_mul_of_nonneg_left (hRT.eigenvalues₀_antitone hij.le) hc.le)
  rw [List.mergeSort_of_pairwise hpair] at hsort_lhs
  have heig₀ : hRT'.eigenvalues₀ = fun k ↦ c * hRT.eigenvalues₀ k := List.ofFn_inj.mp hsort_lhs.symm
  simp only [sortedEigenvalues_def, heig₀]

/-- **FDSAC relation to scaled single-band sensing rate**: for `0 ≤ α < 1`, `0 < M ≤ L`,
`0 < N`, `R_T > 0`, and `0 ≤ p_s`, `fdsacMaxSensingRate R_T ps bwFrac N L` equals
`(1 - α) * maxSensingRate ((1 - α)⁻¹ • R_T) ps N L`. -/
theorem fdsacMaxSensingRate_eq_mul_maxSensingRate {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L)
    (hN : 0 < N) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps bwFrac : ℝ}
    (hps : 0 ≤ ps) (hbw : bwFrac < 1) :
    fdsacMaxSensingRate R_T ps bwFrac N L =
      (1 - bwFrac) * maxSensingRate (((1 - bwFrac)⁻¹ : ℂ) • R_T) ps N L := by
  have hinv_pos : 0 < (1 - bwFrac)⁻¹ := inv_pos.mpr (sub_pos.mpr hbw)
  have hcast : ((1 - bwFrac)⁻¹ : ℂ) • R_T = ((1 - bwFrac)⁻¹ : ℝ) • R_T := by
    ext i j; simp [Complex.real_smul]
  have hRT' : (((1 - bwFrac)⁻¹ : ℂ) • R_T).PosDef := by rw [hcast]; exact hRT.smul hinv_pos
  have hc_pos : 0 < (N : ℝ) / (L : ℝ) :=
    div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr (lt_of_lt_of_le hM hML))
  let A : Set ℝ := {r : ℝ | ∃ S : Matrix (Fin M) (Fin L) ℂ, (S * Sᴴ).trace.re ≤ ps ∧
    r = Real.logb 2 ((1 + ((1 - bwFrac)⁻¹ : ℂ) • (Sᴴ * R_T * S)).det).re}
  let B : Set ℝ := {r : ℝ | ∃ S : Matrix (Fin M) (Fin L) ℂ, (S * Sᴴ).trace.re ≤ ps ∧
    r = sensingRateDet (((1 - bwFrac)⁻¹ : ℂ) • R_T) S N L}
  let S₀ := canonicalOptimalWaveform hML hRT' ps
  have hS₀_feas : (S₀ * S₀ᴴ).trace.re ≤ ps :=
    (trace_canonicalOptimalWaveform_mul_conjTranspose hM hML hRT' hps).le
  have hsmul_mat (S : Matrix (Fin M) (Fin L) ℂ) :
      ((1 - bwFrac)⁻¹ : ℂ) • (Sᴴ * R_T * S) = Sᴴ * (((1 - bwFrac)⁻¹ : ℂ) • R_T) * S := by
    ext l₁ l₂; simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm, mul_comm]
  have hB_bdd : BddAbove B :=
    ⟨optimalSensingRateFormula (sortedEigenvalues hRT'.isHermitian) ps N L,
      fun r ⟨S, hS, hr⟩ ↦ hr ▸ (sensingRateDet_le_optimal hM hML hN hRT' hps hS).1⟩
  have hA_bdd : BddAbove A := by
    obtain ⟨U, hU⟩ := hB_bdd
    refine ⟨U / ((N : ℝ) / (L : ℝ)), fun r ⟨S, hS, hr⟩ ↦ (le_div_iff₀ hc_pos).mpr ?_⟩
    rw [mul_comm, hr]; exact hU ⟨S, hS, by rw [sensingRateDet_def, hsmul_mat]⟩
  have hsup : ((N : ℝ) / (L : ℝ)) * sSup A = sSup B := by
    refine le_antisymm ?_ ?_
    · have hle : sSup A ≤ sSup B / ((N : ℝ) / (L : ℝ)) := by
        refine csSup_le ⟨_, ⟨S₀, hS₀_feas, rfl⟩⟩ fun r ⟨S, hS, hr⟩ ↦ (le_div_iff₀ hc_pos).mpr ?_
        rw [mul_comm, hr]; exact le_csSup hB_bdd ⟨S, hS, by rw [sensingRateDet_def, hsmul_mat]⟩
      linarith [(le_div_iff₀ hc_pos).mp hle]
    · refine csSup_le ⟨_, ⟨S₀, hS₀_feas, rfl⟩⟩ fun r ⟨S, hS, hr⟩ ↦ ?_
      rw [hr, sensingRateDet_def, ← hsmul_mat]
      exact mul_le_mul_of_nonneg_left (le_csSup hA_bdd ⟨S, hS, rfl⟩) hc_pos.le
  rw [fdsacMaxSensingRate_def, ite_eq_right (not_le.mpr hbw), maxSensingRate_def]
  change (((N : ℝ) * (1 - bwFrac) / (L : ℝ)) * sSup A) = (1 - bwFrac) * sSup B
  rw [← hsup]; ring

/-- **FDSAC water-filling maximal sensing rate**: for `0 ≤ α < 1`, `0 < M ≤ L`, `0 < N`,
`R_T > 0`, and `0 ≤ p_s`, `fdsacMaxSensingRate R_T ps bwFrac N L` equals
`(N * (1 - α) / L) ∑_m log₂(1 + (λ_m / (1 - α)) * s̃_m^⋆)` with descending spectral order
`sortedEigenvalues`. -/
theorem fdsacMaxSensingRate_eq_waterFilling {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps bwFrac : ℝ}
    (hps : 0 ≤ ps) (hbw : bwFrac < 1) :
    fdsacMaxSensingRate R_T ps bwFrac N L =
      ((N : ℝ) * (1 - bwFrac) / (L : ℝ)) *
        ∑ m : Fin M,
          Real.logb 2
            (1 + (sortedEigenvalues hRT.isHermitian m / (1 - bwFrac)) *
              waterFillingAlloc
                (fun j ↦ sortedEigenvalues hRT.isHermitian j / (1 - bwFrac)) ps m) := by
  have hinv_pos : 0 < (1 - bwFrac)⁻¹ := inv_pos.mpr (sub_pos.mpr hbw)
  have hcast : ((1 - bwFrac)⁻¹ : ℂ) • R_T = ((1 - bwFrac)⁻¹ : ℝ) • R_T := by
    ext i j; simp [Complex.real_smul]
  have hRT' : (((1 - bwFrac)⁻¹ : ℂ) • R_T).PosDef := by rw [hcast]; exact hRT.smul hinv_pos
  have heig : sortedEigenvalues hRT'.isHermitian =
      fun j : Fin M ↦ sortedEigenvalues hRT.isHermitian j / (1 - bwFrac) := by
    funext j
    have hcast_coe : ((1 - bwFrac)⁻¹ : ℂ) • R_T = (((1 - bwFrac)⁻¹ : ℝ) : ℂ) • R_T := by
      ext i k; simp
    have hRT'_coe : ((((1 - bwFrac)⁻¹ : ℝ) : ℂ) • R_T).PosDef := by
      rw [← hcast_coe]; exact hRT'
    have h := sortedEigenvalues_smul_pos hRT.isHermitian hinv_pos hRT'_coe.isHermitian j
    have heq_eig : ∀ (M₁ M₂ : Matrix (Fin M) (Fin M) ℂ) (h₁ : M₁.IsHermitian)
        (h₂ : M₂.IsHermitian), M₁ = M₂ →
          sortedEigenvalues h₁ j = sortedEigenvalues h₂ j := by
      rintro _ _ h₁ h₂ rfl; rfl
    rw [heq_eig _ _ hRT'.isHermitian hRT'_coe.isHermitian hcast_coe, h, div_eq_inv_mul]
  rw [fdsacMaxSensingRate_eq_mul_maxSensingRate hM hML hN hRT hps hbw,
    maxSensingRate_eq_waterFilling hM hML hN hRT' hps, optimalSensingRateFormula_def, heig]
  ring

/-- At zero communication bandwidth fraction `bwFrac = 0`, the FDSAC maximal sensing rate coincides
with the full-bandwidth ISAC maximal sensing rate `maxSensingRate R_T ps N L`. -/
theorem fdsacMaxSensingRate_zero {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ} (hps : 0 ≤ ps) :
    fdsacMaxSensingRate R_T ps 0 N L = maxSensingRate R_T ps N L := by
  rw [fdsacMaxSensingRate_eq_mul_maxSensingRate hM hML hN hRT hps zero_lt_one]
  simp

/-- **Strict antitonicity of FDSAC sensing rate in communication bandwidth fraction**: for
`0 < M ≤ L`, `0 < N`, `R_T > 0`, and `0 < ps`, `bwFrac ↦ fdsacMaxSensingRate R_T ps bwFrac N L`
is strictly decreasing on `[0, 1]`. -/
theorem fdsacMaxSensingRate_strictAntiOn_bwFrac {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L)
    (hN : 0 < N) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps : ℝ}
    (hps : 0 < ps) :
    StrictAntiOn (fun bwFrac ↦ fdsacMaxSensingRate R_T ps bwFrac N L) (Set.Icc 0 1) := by
  intro α₁ _ α₂ hα₂ hα
  dsimp only
  have hα₁_lt : α₁ < 1 := lt_of_lt_of_le hα hα₂.2
  let β₁ : ℝ := 1 - α₁
  have hβ₁_pos : 0 < β₁ := sub_pos.mpr hα₁_lt
  rcases eq_or_lt_of_le hα₂.2 with rfl | hα₂_lt
  · rw [fdsacMaxSensingRate_of_one_le R_T ps le_rfl N L,
      fdsacMaxSensingRate_eq_mul_maxSensingRate hM hML hN hRT hps.le hα₁_lt]
    have hinv_pos : 0 < (1 - α₁)⁻¹ := inv_pos.mpr hβ₁_pos
    have hcast : ((1 - α₁)⁻¹ : ℂ) • R_T = ((1 - α₁)⁻¹ : ℝ) • R_T := by
      ext i j; simp [Complex.real_smul]
    have hRT₁ : (((1 - α₁)⁻¹ : ℂ) • R_T).PosDef := by rw [hcast]; exact hRT.smul hinv_pos
    have hpos_rate : 0 < maxSensingRate (((1 - α₁)⁻¹ : ℂ) • R_T) ps N L := by
      rw [← maxSensingRate_zero hM hML hN hRT₁]
      exact maxSensingRate_strictMono_ps hM hML hN hRT₁ le_rfl hps
    exact mul_pos hβ₁_pos hpos_rate
  · let β₂ : ℝ := 1 - α₂
    have hβ₂_pos : 0 < β₂ := sub_pos.mpr hα₂_lt
    have hβ_lt : β₂ < β₁ := sub_lt_sub_left hα 1
    let eigs := sortedEigenvalues hRT.isHermitian
    have heigs := sortedEigenvalues_pos hRT
    let eigs₁ : Fin M → ℝ := fun j ↦ eigs j / β₁
    let eigs₂ : Fin M → ℝ := fun j ↦ eigs j / β₂
    have heigs₁ : ∀ m, 0 < eigs₁ m := fun m ↦ div_pos (heigs m) hβ₁_pos
    have heigs₂ : ∀ m, 0 < eigs₂ m := fun m ↦ div_pos (heigs m) hβ₂_pos
    let s₁ := waterFillingAlloc eigs₁ ps
    let s₂ := waterFillingAlloc eigs₂ ps
    have hs₂_nn : ∀ m, 0 ≤ s₂ m := waterFillingAlloc_nonneg eigs₂ ps
    have hs₂_sum : ∑ m : Fin M, s₂ m = ps := sum_waterFillingAlloc hM heigs₂ hps.le
    have hex : ∃ m₀ : Fin M, 0 < s₂ m₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ m : Fin M, s₂ m = 0 :=
        Finset.sum_eq_zero fun m _ ↦ le_antisymm (hall m) (hs₂_nn m)
      linarith
    obtain ⟨m₀, hm₀⟩ := hex
    have hstep1 : ∑ m : Fin M, β₂ * Real.logb 2 (1 + eigs₂ m * s₂ m) <
        ∑ m : Fin M, β₁ * Real.logb 2 (1 + eigs₁ m * s₂ m) := by
      refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
      · rcases eq_or_lt_of_le (hs₂_nn m) with hm0 | hm_pos
        · simp [← hm0]
        · have hmono := strictMonoOn_isotropicSquareSensingRate (mul_pos (heigs m) hm_pos)
            hβ₂_pos hβ₁_pos hβ_lt
          simp only [isotropicSquareSensingRate_def, eigs₁, eigs₂, div_mul_eq_mul_div] at hmono ⊢
          exact hmono.le
      · have hmono := strictMonoOn_isotropicSquareSensingRate (mul_pos (heigs m₀) hm₀)
          hβ₂_pos hβ₁_pos hβ_lt
        simp only [isotropicSquareSensingRate_def, eigs₁, eigs₂, div_mul_eq_mul_div] at hmono ⊢
        exact hmono
    have hwf := (waterFilling_sum_log_le hM heigs₁ hps.le hs₂_nn hs₂_sum.le).1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hstep2 : ∑ m : Fin M, β₁ * Real.logb 2 (1 + eigs₁ m * s₂ m) ≤
        ∑ m : Fin M, β₁ * Real.logb 2 (1 + eigs₁ m * s₁ m) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hβ₁_pos.le
      simpa only [Real.logb, Finset.sum_div] using div_le_div_of_nonneg_right hwf hlog2.le
    have hcoeff_pos : 0 < (N : ℝ) / (L : ℝ) :=
      div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr (lt_of_lt_of_le hM hML))
    rw [fdsacMaxSensingRate_eq_waterFilling hM hML hN hRT hps.le hα₂_lt,
      fdsacMaxSensingRate_eq_waterFilling hM hML hN hRT hps.le hα₁_lt]
    change ((N : ℝ) * β₂ / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (1 + eigs₂ m * s₂ m) <
      ((N : ℝ) * β₁ / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (1 + eigs₁ m * s₁ m)
    have hlhs : ((N : ℝ) * β₂ / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (1 + eigs₂ m * s₂ m) =
        ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, β₂ * Real.logb 2 (1 + eigs₂ m * s₂ m) := by
      rw [← Finset.mul_sum]; ring
    have hrhs : ((N : ℝ) * β₁ / (L : ℝ)) * ∑ m : Fin M, Real.logb 2 (1 + eigs₁ m * s₁ m) =
        ((N : ℝ) / (L : ℝ)) * ∑ m : Fin M, β₁ * Real.logb 2 (1 + eigs₁ m * s₁ m) := by
      rw [← Finset.mul_sum]; ring
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_left (hstep1.trans_le hstep2) hcoeff_pos

/-- **Strict superiority of ISAC over FDSAC sensing rate**: for `0 < M ≤ L`, `0 < N`, `R_T > 0`,
`0 < ps`, and any positive communication bandwidth fraction `0 < bwFrac ≤ 1`,
`fdsacMaxSensingRate R_T ps bwFrac N L < maxSensingRate R_T ps N L`. -/
theorem fdsacMaxSensingRate_lt_maxSensingRate {M L N : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps bwFrac : ℝ} (hps : 0 < ps)
    (hbw_pos : 0 < bwFrac) (hbw_le : bwFrac ≤ 1) :
    fdsacMaxSensingRate R_T ps bwFrac N L < maxSensingRate R_T ps N L := by
  rw [← fdsacMaxSensingRate_zero hM hML hN hRT hps.le]
  exact fdsacMaxSensingRate_strictAntiOn_bwFrac hM hML hN hRT hps
    ⟨le_rfl, zero_le_one⟩ ⟨hbw_pos.le, hbw_le⟩ hbw_pos

end InterferenceAndFDSAC

end Papers.arxiv_2201_01422
