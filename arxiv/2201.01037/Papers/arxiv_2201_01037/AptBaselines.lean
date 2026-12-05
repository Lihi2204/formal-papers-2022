module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenwu Zhang, Hancheng Lu, Zhuojia Gu,
   "Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and
   Backhaul", arXiv:2201.01037 (v1), https://arxiv.org/abs/2201.01037. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01037.JcspaOptimization
public import Papers.arxiv_2201_01037.NoiseLimited

/-!
# JCSPA Local-Trap Counterexample and Baseline Dominance Theorems

This module formalizes the Section IV-D Theorem 1 local-trap counterexample for Algorithm 2
(`JCSPA`) initialized at `C^(0) = 0`, together with the four Section V-D baseline algorithms
(`No-Cache DSA`, `Optimal-Cache FSA`, `Full-Cache DSA`, `Uniform-Cache DSA`) and their global
dominance theorems relative to `optimalJointApt` from Chenwu Zhang, Hancheng Lu, and Zhuojia Gu,
*Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and Backhaul*
(`arXiv:2201.01037v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».spatialPppExpCoverage`,
  `Papers.«arxiv-2201.01037».spatialPppExpCoverage_properties`,
  `Papers.«arxiv-2201.01037».spatialPppExpCoverage_eq_noiseLimitedCoverageProb`,
  `Papers.«arxiv-2201.01037».spatialPppExpCoverage_eq_markedPpp_voidProb`,
  `Papers.«arxiv-2201.01037».jcspa_zero_init_strict_suboptimal`: zero-blockage planar-PPP coverage
  curve, exact identification with `noiseLimitedCoverageProb` and `1 - voidProb`, and explicit
  counterexample showing `jcspaRun` from `C_0 = 0` halts at `t = 1` strictly below `(1, 1, 1)`.
* `Papers.«arxiv-2201.01037».noCacheDsaApt`, `Papers.«arxiv-2201.01037».optimalCacheFsaApt`,
  `Papers.«arxiv-2201.01037».fullCacheDsaApt`, `Papers.«arxiv-2201.01037».uniformCacheDsaApt`:
  the four Section V-D baseline APT metrics and their dominance inequalities
  (`noCacheDsaApt_le_optimalJointApt`, `optimalCacheFsaApt_le_optimalJointApt`,
  `fullCacheDsaApt_le_optimalJointApt`, `uniformCacheDsaApt_le_optimalJointApt`).

## Source correspondence

* Section IV-D (`Alter_APT1211revise.tex:1048-1064`, Theorem 1 `\label{BCDconvergence}`):
  analysis of local coordinate-wise optimality (`jcspa_zero_init_strict_suboptimal`); block
  coordinate ascent guarantees finite-step convergence to a coordinate-wise optimum, not
  necessarily the global optimum of Problem `P` (`jcspaRun` initialized at `C^(0) = 0` on
  `spatialPppExpCoverage` terminates at `t = 1`, `C = 0` strictly below `(1, 1, 1)`).
* Section V-D (`Alter_APT1211revise.tex:1171-1182`): four baseline comparison schemes and dominance
  (`noCacheDsaApt_le_optimalJointApt`, `optimalCacheFsaApt_le_optimalJointApt`,
  `fullCacheDsaApt_le_optimalJointApt`, `uniformCacheDsaApt_le_optimalJointApt`).
-/

public section

namespace Papers.arxiv_2201_01037

open Real Set

/-! ### Section IV-D: Alternating-Optimization Local-Trap Counterexample -/

/-- Genuine noise-limited planar-PPP coverage curve `1 - exp(-P_tr)` for `0 < P_tr` (and `0` for
`P_tr ≤ 0`), corresponding to zero-blockage free-space path loss `α_L = 2`. -/
noncomputable def spatialPppExpCoverage (P_tr : ℝ) : ℝ :=
  if P_tr ≤ 0 then 0 else 1 - Real.exp (-P_tr)

theorem spatialPppExpCoverage_def (P_tr : ℝ) :
    spatialPppExpCoverage P_tr = if P_tr ≤ 0 then 0 else 1 - Real.exp (-P_tr) := by rfl

/-- Zero-power value, `[0, 1)` range, and strict monotonicity of `spatialPppExpCoverage` on
`[0, ∞)`. -/
theorem spatialPppExpCoverage_properties :
    spatialPppExpCoverage 0 = 0 ∧ (∀ P_tr, spatialPppExpCoverage P_tr ∈ Ico (0 : ℝ) 1) ∧
      StrictMonoOn spatialPppExpCoverage (Ici 0) := by
  refine ⟨by simp [spatialPppExpCoverage], fun P_tr ↦ ?_, fun x hx y _ hxy ↦ ?_⟩
  · simp only [spatialPppExpCoverage]; split_ifs with h
    · exact ⟨le_rfl, zero_lt_one⟩
    · push Not at h
      exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
        by linarith [Real.exp_pos (-P_tr)]⟩
  · simp only [spatialPppExpCoverage]
    have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
    split_ifs with hx0 hy0
    · linarith
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    · linarith
    · linarith [Real.exp_lt_exp.mpr (by linarith : -y < -x)]

/-- Exact identification of `spatialPppExpCoverage` with the Proposition 2 unblocked free-space
noise-limited planar-PPP coverage probability `noiseLimitedCoverageProb` (`β = 0`, `α_L = 2`) for
`A_L = (σ_sq * γ) / (π * lam_s * B_s * G_s)`. -/
theorem spatialPppExpCoverage_eq_noiseLimitedCoverageProb
    {lam_s A_NL α_NL B_s G_s σ_sq γ : ℝ}
    (hlam : 0 < lam_s) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hB : 0 < B_s) (hG : 0 < G_s) (hσ : 0 < σ_sq) (hγ : 0 < γ) (P_tr : ℝ) :
    spatialPppExpCoverage P_tr =
      noiseLimitedCoverageProb lam_s 0 ((σ_sq * γ) / (π * lam_s * B_s * G_s)) 2
        A_NL α_NL P_tr B_s G_s σ_sq γ := by
  rw [spatialPppExpCoverage_def]
  split_ifs with hP
  · rw [noiseLimitedCoverageProb_zero_power _ _ _ _ _ _ _ _ _ _ hP]
  · push Not at hP
    have hAL : 0 < (σ_sq * γ) / (π * lam_s * B_s * G_s) := by positivity
    rw [noiseLimitedCoverageProb_zero_blockage_alpha_two hlam.le hAL hANL hαNL hP.le hB hG hσ hγ]
    congr 2
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hlam.ne', hB.ne', hG.ne', hσ.ne', hγ.ne']

/-- Exact marked-PPP void-probability realization of `spatialPppExpCoverage P_tr` under any
unblocked (`β = 0`, `α_L = 2`) canonical marked-PPP law `hM` with
`A_L = (σ_sq * γ) / (π * lam_s * B_s * G_s)`. -/
theorem spatialPppExpCoverage_eq_markedPpp_voidProb {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {M : Ω → MeasureTheory.Measure MarkedBsPoint}
    {lam_s θ A_NL α_NL B_s G_s σ_sq γ : ℝ} (P_tr : ℝ)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (tierMarkedIntensity lam_s 0 θ))
    (hlam : 0 < lam_s) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hB : 0 < B_s) (hG : 0 < G_s) (hσ : 0 < σ_sq) (hγ : 0 < γ) :
    spatialPppExpCoverage P_tr =
      1 - (P.voidProb M {p : MarkedBsPoint |
        noiseLimitedAtomSnr P_tr B_s G_s ((σ_sq * γ) / (π * lam_s * B_s * G_s)) 2
          A_NL α_NL σ_sq p > γ}).toReal := by
  have hAL : 0 < (σ_sq * γ) / (π * lam_s * B_s * G_s) := by positivity
  rw [spatialPppExpCoverage_eq_noiseLimitedCoverageProb hlam hANL hαNL hB hG hσ hγ P_tr]
  exact (markedPpp_noiseLimitedCoverage_eq P_tr hM hlam.le le_rfl hθ0 hθ2π hAL two_pos hANL
    hαNL hB hG hσ hγ).symm

/-- Alternating-optimization local-trap counterexample (`0 < P_cov_m < P_cov_bh < 1`): under
`spatialPppExpCoverage` with `F = 2`, `C_max = 1`, `γ_p = 1`, `W = 1`, `γ_0 = 1`, `lam_m = 1`,
`lam_s = 10`, `P_cov_bh = 9/10`, `P_cov_m = 1/10`, `ρ_s = 1`, `P_s_max = 3`, `P_s_fc = 1`,
`ω_ca = 1`, `s = 1`, `jcspaRun` from `C_0 = 0` halts at `t = 1`, `C = 0`, below `(1, 1, 1)`. -/
theorem jcspa_zero_init_strict_suboptimal {iterMax : ℕ} {ε : ℝ}
    (hiter : 1 ≤ iterMax) (hε : 0 ≤ ε) :
    let out := jcspaRun 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1
      (exactGcdpaSolver 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1 1)
      iterMax ε 0
    out.t = 1 ∧ out.cache = 0 ∧ |out.apt2 - out.apt1| = 0 ∧
      FeasibleJointDecision 1 1 1 1 3 1 (1, 1, 1) ∧
      reducedHetNetApt 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1
          out.eta out.cache <
        reducedHetNetApt 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1 1 1 := by
  intro out
  have hlog2 : Real.logb 2 (1 + (1 : ℝ)) = 1 := by norm_num [Real.logb_self_eq_one]
  have hbud0 : fullBudgetTransmitPower 3 1 1 1 1 0 = 2 := by norm_num [fullBudgetTransmitPower_def]
  have hbud1 : fullBudgetTransmitPower 3 1 1 1 1 1 = 1 := by norm_num [fullBudgetTransmitPower_def]
  have hcov2_pos : 0 < spatialPppExpCoverage 2 := by
    dsimp only [spatialPppExpCoverage]; split_ifs with h
    · norm_num at h
    · linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  have hcov1_lt_cov2 : spatialPppExpCoverage 1 < spatialPppExpCoverage 2 :=
    spatialPppExpCoverage_properties.2.2 (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  let u0 := 10 * spatialPppExpCoverage 2
  let u1 := 10 * spatialPppExpCoverage 1
  have hu0_pos : 0 < u0 := by positivity
  let η1 := (9 / 10 : ℝ) / (9 / 10 + u0)
  have heta1 : solveSpectrumEta 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1 0 =
      η1 := by
    simp only [solveSpectrumEta_def, solveSpectrumEtaWithHitRatio_def, optimalSpectrumEta_def,
      aptCoeffA1_apply, aptCoeffA2_apply, aptCoeffA3_apply, cacheHitRatio_zero, hlog2, hbud0]
    split_ifs with h
    · norm_num at h
    · dsimp only [η1, u0]; ring
  have hf0 : reducedHetNetApt 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1
      η1 0 = (u0 + 1 / 10) * (9 / 10) / (9 / 10 + u0) := by
    rw [reducedHetNetApt_eq_min_branches]
    simp only [reducedBackhaulBranch_def, reducedAccessBranch_def, aptBackhaulBranch_def,
      aptBackhaulBranchWithHitRatio_def, aptAccessBranch_def, aptCoeffA1_apply, aptCoeffA2_apply,
      aptCoeffA3_apply, cacheHitRatio_zero, hlog2, hbud0]
    have hb1 : 1 * 1 * 1 * (1 - 0) * (1 - η1) * (9 / 10) +
        10 * 1 * 1 * 0 * η1 * spatialPppExpCoverage 2 + 1 * 1 * 1 * η1 * (1 / 10) =
        (u0 + 1 / 10) * (9 / 10) / (9 / 10 + u0) := by
      dsimp only [η1]; field_simp [(by linarith : (9 / 10 : ℝ) + u0 ≠ 0)]; ring
    have hb2 : 10 * 1 * 1 * η1 * spatialPppExpCoverage 2 + 1 * 1 * 1 * η1 * (1 / 10) =
        (u0 + 1 / 10) * (9 / 10) / (9 / 10 + u0) := by
      dsimp only [η1, u0]
      field_simp [(by linarith : (9 / 10 : ℝ) + 10 * spatialPppExpCoverage 2 ≠ 0)]
    rw [hb1, hb2, min_self]
  have hf1_lt_f0 :
      reducedHetNetApt 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1 η1 1 <
        reducedHetNetApt 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage
          3 1 1 1 1 η1 0 := by
    rw [hf0, reducedHetNetApt_eq_min_branches]; refine (min_le_right _ _).trans_lt ?_
    simp only [reducedAccessBranch_def, aptAccessBranch_def, aptCoeffA2_apply, aptCoeffA3_apply,
      hlog2, hbud1]
    have hacc : 10 * 1 * 1 * η1 * spatialPppExpCoverage 1 + 1 * 1 * 1 * η1 * (1 / 10) =
        (u1 + 1 / 10) * (9 / 10) / (9 / 10 + u0) := by
      dsimp only [η1, u1]; ring
    rw [hacc]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have h0_mem : 0 ∈ feasibleCacheFinset 3 1 1 1 1 1 :=
    zero_mem_feasibleCacheFinset 1 zero_lt_one (by norm_num)
  have hc1_eq :
      exactCacheStep 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage
        3 1 1 1 1 1 η1 0 = 0 := by
    set cStar :=
      exactCacheStep 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1 1 η1 0
    have hex := exactFinsetMaxStep_spec ⟨0, h0_mem⟩
      (reducedHetNetApt 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1 η1) 0
    have hc_le1 : cStar ≤ 1 := by
      dsimp only [cStar]
      rw [exactCacheStep_def] at *
      exact (mem_feasibleCacheFinset.mp hex.1).1
    by_contra hne0
    have hc_eq1 : cStar = 1 := by omega
    have hlt :
        reducedHetNetApt 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1 η1 0 <
          reducedHetNetApt 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1 η1
            cStar := by
      dsimp only [cStar]
      rw [exactCacheStep_def]
      exact hex.2.2 h0_mem (by simpa [cStar, exactCacheStep_def] using hne0)
    rw [hc_eq1] at hlt; linarith
  set solver :=
    exactGcdpaSolver 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage 3 1 1 1 1 1
  have hfix : solver.step (solveSpectrumEta 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage
      3 1 1 1 1 0) 0 = 0 := by
    rw [exactGcdpaSolver_step, heta1]
    exact hc1_eq
  obtain ⟨ht, hcache, heta, _, _, hdiff⟩ := jcspaRun_eq_one_of_fixed solver hiter hε hfix
  refine ⟨ht, hcache, hdiff, ?_, ?_⟩
  · simp only [feasibleJointDecision_iff, bsTotalPower_apply, mem_Icc]; norm_num
  · rw [heta, hcache, heta1, hf0]
    have hf0_lt1 : (u0 + 1 / 10) * (9 / 10) / (9 / 10 + u0) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    have hph1 : cacheHitRatio 2 1 1 = 2 / 3 := by
      rw [cacheHitRatio_eq_sum_div 1 (by decide : 1 ≤ 2)]
      have hs1 : Finset.Icc 1 1 = {1} := by decide
      have hs2 : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hs1, hs2]; norm_num
    have hexp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two h2
    have hcov1_ge : (1 : ℝ) / 2 ≤ spatialPppExpCoverage 1 := by
      dsimp only [spatialPppExpCoverage]; split_ifs with h
      · norm_num at h
      · linarith
    have hf11_ge :
        1 < reducedHetNetApt 2 1 10 1 1 1 (9 / 10) (1 / 10) spatialPppExpCoverage
          3 1 1 1 1 1 1 := by
      rw [reducedHetNetApt_eq_min_branches]
      simp only [reducedBackhaulBranch_def, reducedAccessBranch_def, aptBackhaulBranch_def,
        aptBackhaulBranchWithHitRatio_def, aptAccessBranch_def, aptCoeffA1_apply, aptCoeffA2_apply,
        aptCoeffA3_apply, hph1, hlog2, hbud1]
      exact lt_min (by linarith) (by linarith)
    linarith

/-! ### Section V-D: Baseline Schemes and Global Dominance Theorems -/

/-- No-cache and DSA baseline throughput (`C = 0`, optimal DSA `η ∈ [0, 1]`). -/
noncomputable def noCacheDsaApt (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) : ℝ :=
  optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s 0

theorem noCacheDsaApt_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) :
    noCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s =
      optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s 0 := by rfl

/-- Optimal cache capacity under Fixed Spectrum Allocation (`η = 1 / 2`) over
`feasibleCacheFinset`. -/
noncomputable def optimalFsaCache (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : ℕ :=
  exactFinsetMaxStep (feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max)
    (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s (1 / 2)) 0

theorem optimalFsaCache_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    optimalFsaCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max =
      exactFinsetMaxStep (feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max)
        (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s (1 / 2)) 0 := by rfl

/-- Optimal-cache and FSA baseline throughput (`η = 1 / 2`, optimal feasible `C`). -/
noncomputable def optimalCacheFsaApt (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : ℝ :=
  reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
    (1 / 2) (optimalFsaCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max)

theorem optimalCacheFsaApt_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    optimalCacheFsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max =
      reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
        (1 / 2) (optimalFsaCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s C_max) := by rfl

/-- Full-cache and DSA baseline throughput (`C = C_max`, optimal DSA `η ∈ [0, 1]`). -/
noncomputable def fullCacheDsaApt (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : ℝ :=
  optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C_max

theorem fullCacheDsaApt_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    fullCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max =
      optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max := by rfl

/-- Optimal cache capacity under uniform random caching `uniformCacheHitRatio F` and DSA. -/
noncomputable def optimalUniformProfileCache (F : ℕ) (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : ℕ :=
  optimalProfileCacheWithHitRatio (uniformCacheHitRatio F) lam_s lam_m W γ_0 P_cov_bh P_cov_m
    P_cov_s P_s_max P_s_fc ω_ca s ρ_s C_max

theorem optimalUniformProfileCache_def (F : ℕ) (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    optimalUniformProfileCache F lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max =
      optimalProfileCacheWithHitRatio (uniformCacheHitRatio F) lam_s lam_m W γ_0 P_cov_bh P_cov_m
        P_cov_s P_s_max P_s_fc ω_ca s ρ_s C_max := by rfl

/-- Uniform-cache and DSA baseline throughput using `uniformCacheHitRatio F`. -/
noncomputable def uniformCacheDsaApt (F : ℕ) (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : ℝ :=
  optimalSpectrumAptWithHitRatio (uniformCacheHitRatio F) lam_s lam_m W γ_0 P_cov_bh P_cov_m
    P_cov_s P_s_max P_s_fc ω_ca s ρ_s
    (optimalUniformProfileCache F lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max)

theorem uniformCacheDsaApt_def (F : ℕ) (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    uniformCacheDsaApt F lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max =
      optimalSpectrumAptWithHitRatio (uniformCacheHitRatio F) lam_s lam_m W γ_0 P_cov_bh P_cov_m
        P_cov_s P_s_max P_s_fc ω_ca s ρ_s
        (optimalUniformProfileCache F lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s C_max) := by rfl

/-- Any power-feasible cache capacity `C` has DSA throughput bounded above by `optimalJointApt`. -/
theorem optimalSpectrumApt_le_optimalJointApt
    {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ} {P_cov_s : ℝ → ℝ}
    {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C_max C : ℕ}
    (hC : C ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max) :
    optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C ≤
      optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max := by
  have hfun : optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s =
    optimalSpectrumAptWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m
      P_cov_s P_s_max P_s_fc ω_ca s ρ_s :=
    funext fun k ↦ optimalSpectrumApt_def F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s k
  rw [optimalJointApt_def, optimalProfileCache_def, optimalProfileCacheWithHitRatio_def, ← hfun]
  exact (exactFinsetMaxStep_spec ⟨C, hC⟩ _ 0).2.1 C hC

/-- Joint optimization dominates the No-Cache and DSA baseline (`C = 0`). -/
theorem noCacheDsaApt_le_optimalJointApt {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C_max : ℕ}
    (hρ : 0 < ρ_s) (hfc : P_s_fc ≤ P_s_max) :
    noCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s ≤
      optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max := by
  rw [noCacheDsaApt_def]
  exact optimalSpectrumApt_le_optimalJointApt
    (zero_mem_feasibleCacheFinset C_max (ω_ca := ω_ca) (s := s) hρ hfc)

/-- Joint optimization dominates the Optimal-Cache and FSA baseline (`η = 1 / 2`). -/
theorem optimalCacheFsaApt_le_optimalJointApt {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C_max : ℕ}
    (hF : 0 < F) (hρ : 0 < ρ_s) (hfc : P_s_fc ≤ P_s_max)
    (hlam_s : 0 ≤ lam_s) (hlam_m : 0 < lam_m) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hbh : 0 < P_cov_bh) (hm : 0 ≤ P_cov_m) (hPs : ∀ P_tr ≥ 0, 0 ≤ P_cov_s P_tr) :
    optimalCacheFsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤
      optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max := by
  have h0 := zero_mem_feasibleCacheFinset C_max (ω_ca := ω_ca) (s := s) hρ hfc
  let cFsa := optimalFsaCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C_max
  have hcFsa_mem : cFsa ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max := by
    dsimp only [cFsa]; rw [optimalFsaCache_def]; exact (exactFinsetMaxStep_spec ⟨0, h0⟩ _ 0).1
  have hph : cacheHitRatio F γ_p cFsa ∈ Icc (0 : ℝ) 1 :=
    ⟨cacheHitRatio_nonneg F γ_p cFsa, cacheHitRatio_le_one hF γ_p cFsa⟩
  have hspec := solveSpectrumEtaWithHitRatio_spec hph hlam_s hlam_m hW hγ0 hbh hm
    (hPs _ (mem_feasibleCacheFinset.mp hcFsa_mem).2)
  have hle1 : optimalCacheFsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max ≤
    optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s cFsa := by
    rw [optimalCacheFsaApt_def, reducedHetNetApt_def, hetNetApt_def, sbsTierApt_def,
      ← hetNetAptWithHitRatio_def, ← reducedHetNetAptWithHitRatio_def, optimalSpectrumApt_def]
    exact hspec.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  exact hle1.trans (optimalSpectrumApt_le_optimalJointApt hcFsa_mem)

/-- Joint optimization dominates the Full-Cache and DSA baseline (`C = C_max`) whenever caching
`C_max` files satisfies the SBS total power budget. -/
theorem fullCacheDsaApt_le_optimalJointApt {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C_max : ℕ}
    (hρ : 0 < ρ_s) (hbud : P_s_fc + ω_ca * s * (C_max : ℝ) ≤ P_s_max) :
    fullCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤
      optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max := by
  have hcMax_mem : C_max ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max := by
    rw [mem_feasibleCacheFinset, fullBudgetTransmitPower_def]
    exact ⟨le_rfl, div_nonneg (by linarith) hρ.le⟩
  rw [fullCacheDsaApt_def]
  exact optimalSpectrumApt_le_optimalJointApt hcMax_mem

/-- Joint Zipf popularity-first optimization dominates the Uniform-Cache and DSA baseline whenever
`0 ≤ γ_p` and `C_max ≤ F`. -/
theorem uniformCacheDsaApt_le_optimalJointApt {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C_max : ℕ}
    (hρ : 0 < ρ_s) (hfc : P_s_fc ≤ P_s_max) (hγ_p : 0 ≤ γ_p) (hCF : C_max ≤ F)
    (hlam_s : 0 ≤ lam_s) (hW : 0 ≤ W) (hγ0 : 0 ≤ γ_0) (hPs : ∀ P_tr ≥ 0, 0 ≤ P_cov_s P_tr) :
    uniformCacheDsaApt F lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤
      optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max := by
  have h0 := zero_mem_feasibleCacheFinset C_max (ω_ca := ω_ca) (s := s) hρ hfc
  let cUnif := optimalUniformProfileCache F lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C_max
  have hcUnif_mem : cUnif ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max := by
    dsimp only [cUnif]
    rw [optimalUniformProfileCache_def, optimalProfileCacheWithHitRatio_def]
    exact (exactFinsetMaxStep_spec ⟨0, h0⟩ _ 0).1
  rcases mem_feasibleCacheFinset.mp hcUnif_mem with ⟨hcUnif_le, hPtr_nonneg⟩
  have hlog : 0 ≤ Real.logb 2 (1 + γ_0) := Real.logb_nonneg one_lt_two (by linarith)
  have hu : 0 ≤ aptCoeffA2 lam_s W γ_0 *
      P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s cUnif) := by
    rw [aptCoeffA2_apply]; exact mul_nonneg (by positivity) (hPs _ hPtr_nonneg)
  have hp_le : uniformCacheHitRatio F cUnif ≤ cacheHitRatio F γ_p cUnif :=
    uniformCacheHitRatio_le_cacheHitRatio hγ_p (hcUnif_le.trans hCF)
  have hle1 : uniformCacheDsaApt F lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max ≤
    optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s cUnif := by
    rw [uniformCacheDsaApt_def, optimalSpectrumAptWithHitRatio_def, optimalSpectrumApt_def,
      optimalSpectrumAptWithHitRatio_def]
    exact optimalSpectrumValue_mono_hitRatio hu hp_le
  exact hle1.trans (optimalSpectrumApt_le_optimalJointApt hcUnif_mem)

end Papers.arxiv_2201_01037
