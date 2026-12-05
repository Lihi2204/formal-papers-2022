module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Zaid Abdullah,
   Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, "Coverage Probability of STAR-RIS
   assisted Massive MIMO systems with Correlation and Phase Errors", arXiv:2205.15710 (v1),
   https://arxiv.org/abs/2205.15710v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15710.GradientAscent
public import Papers.arxiv_2205_15710.UatFBounds

/-!
# End-to-End STAR-RIS System Performance, Protocol Ordering, and Alternating PGA

This module brings together the end-to-end performance guarantees for Anastasios
Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis,
*"Coverage Probability of STAR-RIS assisted Massive MIMO systems with Correlation and Phase
Errors"* (`arXiv:2205.15710v1`):

1. **End-to-end system assembly**:
   `Papers.arxiv_2205_15710.starRIS_end_to_end_system_performance`, combining the
   LoS BS--RIS channel `G`, unit-diagonal UPA correlation `R`, symmetric phase-error law `ν`,
   second-order cascaded channel mean and covariance, closed-form SNR positivity, and Alzer /
   Proposition 2 coverage probability bounds for every feasible `StarRISConfig`.
2. **Global optimality and protocol dominance (`Conventional RIS ≤ MS ≤ ES`)**:
   `Papers.arxiv_2205_15710.starRIS_global_optimum_and_protocol_ordering`.
3. **Alternating Projected Gradient Ascent (PGA) step guarantee**:
   `Papers.arxiv_2205_15710.starRIS_alternating_pga_step_guarantee`.

## Main declarations

* `Papers.arxiv_2205_15710.starRIS_end_to_end_system_performance`
* `Papers.arxiv_2205_15710.starRIS_global_optimum_and_protocol_ordering`
* `Papers.arxiv_2205_15710.starRIS_alternating_pga_step_guarantee`

## Source correspondence

* Section III.A--C & IV (end-to-end SNR, coverage, protocol hierarchy, alternating PGA):
  `starRIS_end_to_end_system_performance`, `starRIS_global_optimum_and_protocol_ordering`,
  `starRIS_alternating_pga_step_guarantee`.
* See `Papers/arxiv_2205_15710/UatFBounds.lean` for RIS--UE channel factorization, exact Gaussian
  regimes, unconditional UatF SNR upper bound, and mutual-information lower bound.

## Formalization Notes

* For compiling counterexamples on genuine paper carriers for every mathematical discrepancy in
  `arXiv:2205.15710v1`, see `Papers/arxiv_2205_15710/ErrataWitnesses.lean` and
  `Papers/arxiv_2205_15710/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ComplexOrder Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2205_15710

/-! ### End-to-End STAR-RIS System Performance, Protocol Ordering, and Alternating PGA -/

/-- **End-to-end STAR-RIS system performance theorem**: combines the LoS BS--RIS channel `G`,
unit-diagonal UPA correlation `R`, symmetric phase-error law `ν`, second-order cascaded channel
mean/covariance, closed-form SNR positivity, and Alzer/Proposition 2 coverage probability bounds
for every feasible STAR-RIS configuration `cfg : StarRISConfig N`. -/
theorem starRIS_end_to_end_system_performance {M N N_H L : ℕ} (hL : 1 ≤ L)
    {β_g β_t β_r : ℝ} (hβ_t : 0 ≤ β_t) (hβ_r : 0 ≤ β_r)
    (lam d_BS d_RIS d_H d_V : ℝ) (θ₁ ψ₁ : Fin N → ℝ) (θ₂ ψ₂ : Fin M → ℝ)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν)
    {σ₀ T : ℝ} (hσ : 0 ≤ σ₀) (hT : 0 ≤ T)
    (cfg : StarRISConfig N) :
    let G := losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂
    let R := normUpaCorrelationMatrix N N_H d_H d_V lam
    let m := phaseErrorCF ν
    let β_reg : UserRegion → ℝ := fun k ↦ match k with | .transmit => β_t | .reflect => β_r
    R.PosSemidef ∧
      (∀ k : UserRegion,
        let R_bar := cascadedCovariance (β_reg k) G (cfg.pbm k) R m
        (∀ i : Fin M,
          (∫ ω : (Fin N → ℝ) × (Fin N → ℂ),
            cascadedChannelVec (β_reg k) G (cfg.pbm k) R ω.1 ω.2 i
            ∂cascadedJointMeasure N ν) = 0) ∧
        (∀ i j : Fin M,
          (∫ ω : (Fin N → ℝ) × (Fin N → ℂ),
            cascadedChannelVec (β_reg k) G (cfg.pbm k) R ω.1 ω.2 i *
              star (cascadedChannelVec (β_reg k) G (cfg.pbm k) R ω.1 ω.2 j)
            ∂cascadedJointMeasure N ν) = R_bar i j) ∧
        R_bar.PosSemidef ∧
        0 ≤ closedFormSNR R_bar σ₀ ∧
        (0 < R_bar.trace.re →
          0 < closedFormSNR R_bar σ₀ ∧
          0 ≤ starRISCoverage L (β_reg k) G (cfg.pbm k) R m σ₀ T ∧
          starRISCoverage L (β_reg k) G (cfg.pbm k) R m σ₀ T ≤ 1 ∧
          (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real
            (Set.Ioi (T / closedFormSNR R_bar σ₀)) ≤
            starRISCoverage L (β_reg k) G (cfg.pbm k) R m σ₀ T)) := by
  dsimp only
  have hprob : IsProbabilityMeasure ν := hν.1
  let G := losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂
  let R := normUpaCorrelationMatrix N N_H d_H d_V lam
  let m := phaseErrorCF ν
  let β_reg : UserRegion → ℝ := fun k ↦ match k with | .transmit => β_t | .reflect => β_r
  have hR : R.PosSemidef := posSemidef_normUpaCorrelationMatrix N N_H d_H d_V lam
  have hdiag : ∀ n : Fin N, R n n = 1 := normUpaCorrelationMatrix_diag N N_H d_H d_V lam
  have hβ_reg (k : UserRegion) : 0 ≤ β_reg k := by
    cases k <;> simpa [β_reg]
  refine ⟨hR, fun k ↦ ?_⟩
  let R_bar := cascadedCovariance (β_reg k) G (cfg.pbm k) R m
  have hR_bar : R_bar.PosSemidef :=
    posSemidef_cascadedCovariance (hβ_reg k) G (cfg.pbm k) hR hν.sq_phaseErrorCF_le_one
  have htr_nonneg : 0 ≤ R_bar.trace.re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp hR_bar.diag_nonneg).1
  refine ⟨fun i ↦ integral_cascadedChannelVec_apply (β_reg k) G (cfg.pbm k) R hprob i,
    fun i j ↦ covariance_cascadedChannelVec (hβ_reg k) G (cfg.pbm k) hR hdiag hν i j,
    hR_bar,
    closedFormSNR_nonneg hR_bar.isHermitian htr_nonneg hσ,
    fun htr ↦ ?_⟩
  have hγ : 0 < closedFormSNR R_bar σ₀ := closedFormSNR_pos hR_bar.isHermitian htr hσ
  refine ⟨hγ,
    coverageApprox_nonneg L hγ hT,
    coverageApprox_le_one L hγ hT,
    gamma_tail_le_coverageApprox hL hγ hT⟩

/-- **Global optimality and protocol dominance (`Conventional RIS ≤ MS ≤ ES`)**: under `(P1)`
(Section III.C, Eq. (10)), global maximizers exist for both ES and MS, and the optimal total
coverage probability satisfies `sup_{Conventional RIS} ≤ max_{MS} ≤ max_{ES}`. -/
theorem starRIS_global_optimum_and_protocol_ordering {M N L : ℕ} (hL : 1 ≤ L)
    {β_t β_r : ℝ} (hβ_t : 0 ≤ β_t) (hβ_r : 0 ≤ β_r) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {m : ℝ} (hm : m ^ 2 ≤ 1) {σ₀ : ℝ} (hσ : 0 < σ₀) {T : ℝ} (hT : 0 < T) :
    ∃ (cfg_ms_opt cfg_es_opt : StarRISConfig N),
      cfg_ms_opt.IsModeSwitching ∧
      (∀ (S : Finset (Fin N)) (cfg_conv : StarRISConfig N), cfg_conv.IsConventionalRIS S →
        regularizedTotalCoverage L β_t β_r G cfg_conv R m σ₀ T ≤
          regularizedTotalCoverage L β_t β_r G cfg_ms_opt R m σ₀ T) ∧
      (∀ cfg_ms : StarRISConfig N, cfg_ms.IsModeSwitching →
        regularizedTotalCoverage L β_t β_r G cfg_ms R m σ₀ T ≤
          regularizedTotalCoverage L β_t β_r G cfg_ms_opt R m σ₀ T) ∧
      (∀ cfg_es : StarRISConfig N,
        regularizedTotalCoverage L β_t β_r G cfg_es R m σ₀ T ≤
          regularizedTotalCoverage L β_t β_r G cfg_es_opt R m σ₀ T) ∧
      (∀ cfg_ms : StarRISConfig N, cfg_ms.IsModeSwitching →
        regularizedTotalCoverage L β_t β_r G cfg_ms R m σ₀ T ≤
          regularizedTotalCoverage L β_t β_r G cfg_es_opt R m σ₀ T) ∧
      regularizedTotalCoverage L β_t β_r G cfg_ms_opt R m σ₀ T ≤
        regularizedTotalCoverage L β_t β_r G cfg_es_opt R m σ₀ T := by
  obtain ⟨cfg_ms_opt, hms_opt, hmax_ms⟩ :=
    exists_global_maximizer_total_ms hL hβ_t hβ_r G hR hm hσ hT
  obtain ⟨cfg_es_opt, hmax_es⟩ :=
    exists_global_maximizer_total_es hL hβ_t hβ_r G hR hm hσ hT
  exact ⟨cfg_ms_opt, cfg_es_opt, hms_opt,
    fun _ cfg_conv hconv ↦ hmax_ms cfg_conv hconv.isModeSwitching,
    hmax_ms,
    hmax_es,
    fun cfg_ms hms ↦ le_trans (hmax_ms cfg_ms hms) (hmax_es cfg_ms_opt),
    hmax_es cfg_ms_opt⟩

/-- **Alternating PGA step guarantee**: updating the phase shifts `cfg.phase k` of region `k` via
`pgaPhaseStep` while keeping the opposite region `k.other` and all amplitudes `cfg.amp` fixed
preserves `StarRISConfig` feasibility (as well as `IsModeSwitching` and `IsConventionalRIS`) and
strictly increases both `starRISCoverage` for region `k` and `regularizedTotalCoverage` whenever
`realPhaseGradCoverage ≠ 0`. -/
theorem starRIS_alternating_pga_step_guarantee {M N L : ℕ} (hL : 1 ≤ L) (k : UserRegion)
    (β_t β_r : ℝ) (G : Matrix (Fin M) (Fin N) ℂ) (cfg : StarRISConfig N)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ T : ℝ)
    (hI : snrInterfTerm (match k with | .transmit => β_t | .reflect => β_r)
      G (pbmDiag (cfg.amp k) (cfg.phase k)) R m σ₀ ≠ 0)
    (hγ : (0 : ℝ) < closedFormSNR (cascadedCovariance
      (match k with | .transmit => β_t | .reflect => β_r) G (cfg.pbm k) R m) σ₀)
    (hd : realPhaseGradCoverage L (match k with | .transmit => β_t | .reflect => β_r)
      G (cfg.amp k) (cfg.phase k) R m σ₀ T ≠ 0) :
    let β_k := match k with | .transmit => β_t | .reflect => β_r
    let d := realPhaseGradCoverage L β_k G (cfg.amp k) (cfg.phase k) R m σ₀ T
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ ∈ Set.Ioo 0 μ₀,
      let cfg_next : StarRISConfig N := {
        amp := cfg.amp
        phase := fun j n ↦ if j = k then pgaPhaseStep (cfg.phase k) d μ n else cfg.phase j n
        amp_nonneg := cfg.amp_nonneg
        amp_le_one := cfg.amp_le_one
        energy_conservation := cfg.energy_conservation
        phase_mem_Ico := fun j n ↦ by
          by_cases hj : j = k
          · subst hj; simp only [↓reduceIte]; exact wrapPhase_mem_Ico _
          · simp [hj, cfg.phase_mem_Ico j n]
      }
      (cfg.IsModeSwitching → cfg_next.IsModeSwitching) ∧
      (∀ S, cfg.IsConventionalRIS S → cfg_next.IsConventionalRIS S) ∧
      starRISCoverage L β_k G (cfg.pbm k) R m σ₀ T <
        starRISCoverage L β_k G (cfg_next.pbm k) R m σ₀ T ∧
      regularizedTotalCoverage L β_t β_r G cfg R m σ₀ T <
        regularizedTotalCoverage L β_t β_r G cfg_next R m σ₀ T := by
  cases k with
  | transmit =>
    dsimp only
    let d := realPhaseGradCoverage L β_t G (cfg.amp .transmit) (cfg.phase .transmit) R m σ₀ T
    have hγ' : 0 < closedFormSNR (cascadedCovariance β_t G
        (pbmMatrix (cfg.amp .transmit) (cfg.phase .transmit)) R m) σ₀ := by
      dsimp only at hγ
      rw [StarRISConfig.pbm_def] at hγ
      exact hγ
    obtain ⟨μ₀, hμ₀, hstep⟩ :=
      exists_pgaPhaseStep_strict_increase hL β_t G (cfg.amp .transmit) (cfg.phase .transmit)
        hR m σ₀ T hI hγ' hd
    refine ⟨μ₀, hμ₀, fun μ hμ ↦ ?_⟩
    let cfg_next : StarRISConfig N := {
      amp := cfg.amp
      phase := fun j n ↦
        if j = .transmit then pgaPhaseStep (cfg.phase .transmit) d μ n else cfg.phase j n
      amp_nonneg := cfg.amp_nonneg
      amp_le_one := cfg.amp_le_one
      energy_conservation := cfg.energy_conservation
      phase_mem_Ico := fun j n ↦ by
        by_cases hj : j = .transmit
        · subst hj; simp only [↓reduceIte]; exact wrapPhase_mem_Ico _
        · simp [hj, cfg.phase_mem_Ico j n]
    }
    change (cfg.IsModeSwitching → cfg_next.IsModeSwitching) ∧
      (∀ S, cfg.IsConventionalRIS S → cfg_next.IsConventionalRIS S) ∧
      starRISCoverage L β_t G (cfg.pbm .transmit) R m σ₀ T <
        starRISCoverage L β_t G (cfg_next.pbm .transmit) R m σ₀ T ∧
      regularizedTotalCoverage L β_t β_r G cfg R m σ₀ T <
        regularizedTotalCoverage L β_t β_r G cfg_next R m σ₀ T
    have hpbm_t :
        cfg_next.pbm .transmit =
          pbmMatrix (cfg.amp .transmit) (pgaPhaseStep (cfg.phase .transmit) d μ) := by
      dsimp only [cfg_next]
      rw [StarRISConfig.pbm_def]
      simp only [↓reduceIte]
    have hpbm_r : cfg_next.pbm .reflect = cfg.pbm .reflect := by
      dsimp only [cfg_next]
      rw [StarRISConfig.pbm_def, StarRISConfig.pbm_def]
      simp only [reduceCtorEq, ↓reduceIte]
    have hcov_inc :
        starRISCoverage L β_t G (cfg.pbm .transmit) R m σ₀ T <
          starRISCoverage L β_t G (cfg_next.pbm .transmit) R m σ₀ T := by
      have h := (hstep μ hμ).2
      rw [← hpbm_t, ← StarRISConfig.pbm_def] at h
      exact h
    have hsnr_next :
        0 < closedFormSNR (cascadedCovariance β_t G (cfg_next.pbm .transmit) R m) σ₀ := by
      rw [hpbm_t]
      exact (hstep μ hμ).1
    have hreg_inc :
        regularizedStarRISCoverage L β_t G (cfg.pbm .transmit) R m σ₀ T <
          regularizedStarRISCoverage L β_t G (cfg_next.pbm .transmit) R m σ₀ T := by
      rw [regularizedStarRISCoverage_eq_of_snr_pos L β_t G (cfg.pbm .transmit) R m σ₀ T hγ,
        regularizedStarRISCoverage_eq_of_snr_pos L β_t G (cfg_next.pbm .transmit) R m σ₀ T
          hsnr_next]
      exact hcov_inc
    refine ⟨fun hms ↦ hms, fun S hconv ↦ hconv, hcov_inc, ?_⟩
    rw [regularizedTotalCoverage_def, regularizedTotalCoverage_def, hpbm_r]
    exact add_lt_add_left hreg_inc _
  | reflect =>
    dsimp only
    let d := realPhaseGradCoverage L β_r G (cfg.amp .reflect) (cfg.phase .reflect) R m σ₀ T
    have hγ' : 0 < closedFormSNR (cascadedCovariance β_r G
        (pbmMatrix (cfg.amp .reflect) (cfg.phase .reflect)) R m) σ₀ := by
      dsimp only at hγ
      rw [StarRISConfig.pbm_def] at hγ
      exact hγ
    obtain ⟨μ₀, hμ₀, hstep⟩ :=
      exists_pgaPhaseStep_strict_increase hL β_r G (cfg.amp .reflect) (cfg.phase .reflect)
        hR m σ₀ T hI hγ' hd
    refine ⟨μ₀, hμ₀, fun μ hμ ↦ ?_⟩
    let cfg_next : StarRISConfig N := {
      amp := cfg.amp
      phase := fun j n ↦
        if j = .reflect then pgaPhaseStep (cfg.phase .reflect) d μ n else cfg.phase j n
      amp_nonneg := cfg.amp_nonneg
      amp_le_one := cfg.amp_le_one
      energy_conservation := cfg.energy_conservation
      phase_mem_Ico := fun j n ↦ by
        by_cases hj : j = .reflect
        · subst hj; simp only [↓reduceIte]; exact wrapPhase_mem_Ico _
        · simp [hj, cfg.phase_mem_Ico j n]
    }
    change (cfg.IsModeSwitching → cfg_next.IsModeSwitching) ∧
      (∀ S, cfg.IsConventionalRIS S → cfg_next.IsConventionalRIS S) ∧
      starRISCoverage L β_r G (cfg.pbm .reflect) R m σ₀ T <
        starRISCoverage L β_r G (cfg_next.pbm .reflect) R m σ₀ T ∧
      regularizedTotalCoverage L β_t β_r G cfg R m σ₀ T <
        regularizedTotalCoverage L β_t β_r G cfg_next R m σ₀ T
    have hpbm_r :
        cfg_next.pbm .reflect =
          pbmMatrix (cfg.amp .reflect) (pgaPhaseStep (cfg.phase .reflect) d μ) := by
      dsimp only [cfg_next]
      rw [StarRISConfig.pbm_def]
      simp only [↓reduceIte]
    have hpbm_t : cfg_next.pbm .transmit = cfg.pbm .transmit := by
      dsimp only [cfg_next]
      rw [StarRISConfig.pbm_def, StarRISConfig.pbm_def]
      simp only [reduceCtorEq, ↓reduceIte]
    have hcov_inc :
        starRISCoverage L β_r G (cfg.pbm .reflect) R m σ₀ T <
          starRISCoverage L β_r G (cfg_next.pbm .reflect) R m σ₀ T := by
      have h := (hstep μ hμ).2
      rw [← hpbm_r, ← StarRISConfig.pbm_def] at h
      exact h
    have hsnr_next :
        0 < closedFormSNR (cascadedCovariance β_r G (cfg_next.pbm .reflect) R m) σ₀ := by
      rw [hpbm_r]
      exact (hstep μ hμ).1
    have hreg_inc :
        regularizedStarRISCoverage L β_r G (cfg.pbm .reflect) R m σ₀ T <
          regularizedStarRISCoverage L β_r G (cfg_next.pbm .reflect) R m σ₀ T := by
      rw [regularizedStarRISCoverage_eq_of_snr_pos L β_r G (cfg.pbm .reflect) R m σ₀ T hγ,
        regularizedStarRISCoverage_eq_of_snr_pos L β_r G (cfg_next.pbm .reflect) R m σ₀ T
          hsnr_next]
      exact hcov_inc
    refine ⟨fun hms ↦ hms, fun S hconv ↦ hconv, hcov_inc, ?_⟩
    rw [regularizedTotalCoverage_def, regularizedTotalCoverage_def, hpbm_t]
    exact add_lt_add_right hreg_inc _

end Papers.arxiv_2205_15710
