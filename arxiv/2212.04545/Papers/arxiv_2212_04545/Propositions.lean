module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F Rousse, M Carlsson, M Ogren, B Kalischer
   Wellander, "The role of super-spreaders in modeling of SARS-CoV-2", arXiv:2212.04545 (v1),
   https://arxiv.org/abs/2212.04545, DOI: https://doi.org/10.1016/j.idm.2022.10.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04545.Distributions
public import Papers.arxiv_2212_04545.LimitLemmas
public import Papers.arxiv_2212_04545.CenteredMoment

import Mathlib.MeasureTheory.Function.Floor

/-!
# Propositions `p1` and `p2`: Convergence of Contact Intensity and Contact Pool

This module establishes the two core contact-process convergence propositions of `Appendix A.4`
in Rousse, Carlsson, Ögren, and Kalischer Wellander (`arXiv:2212.04545v1`):
- `proposition_p1` (`Proposition p1`, line 804): if `i(t) → i*` in probability, then
  `p(t) → α i*` in probability (`α = γ R₀`).
- `proposition_p2` (`Proposition p2`, line 837): if `i(t) → i*` in probability, then
  `n(t) = N(t) / N → min(α i*, 1)` in probability.

All declarations are confined to `namespace Papers.arxiv_2212_04545`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2212_04545

@[expose] public section

/-- `Proposition p1` (`Appendix A.4`, line 804): if the offspring distribution `ν` has finite
variance and `i(t)` converges in probability to `i*`, then `p(t) = (γ / N) ∑_k X_k 1_{z_{k,t} = I}`
converges in probability to `α i*` (`α = γ R₀`). -/
theorem proposition_p1 {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    {γ σ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (T t : ℕ) {iStar : ℝ}
    (hi : TendstoInProbConst
      (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)
      (fun N ω ↦ iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t) iStar) :
    TendstoInProbConst
      (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)
      (fun N ω ↦ pIntensity (N + 1) γ ε ω.1 (extendSteps ω.2) t)
      ((γ * offspringMean ν) * iStar) := by
  set R₀ := offspringMean ν
  -- First show `pDiff → 0` in probability via Markov's inequality on `pDiff^2`
  have hdiff_prob : TendstoInProbConst
      (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)
      (fun N ω ↦ pIntensityCenteredDiff (N + 1) γ ε R₀ ω t) 0 := by
    intro δ hδ
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hsq_lim := pIntensityCenteredDiff_sq_integral_tendsto_zero (ε := ε) hν hγ0 hγ1 hσ0 hσ1 T t
    have hmarkov_lim : Tendsto
        (fun N : ℕ ↦ ENNReal.ofReal
          ((∫ ω : ABMSampleSpace (N + 1) T,
            (pIntensityCenteredDiff (N + 1) γ ε R₀ ω t) ^ 2
            ∂(abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)) / δ ^ 2))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦
          (∫ ω : ABMSampleSpace (N + 1) T,
            (pIntensityCenteredDiff (N + 1) γ ε R₀ ω t) ^ 2
            ∂(abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)) / δ ^ 2) atTop (𝓝 0) := by
        simpa using hsq_lim.div_const (δ ^ 2)
      simpa using ENNReal.tendsto_ofReal h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmarkov_lim
      (fun _ ↦ bot_le) (fun N ↦ ?_)
    -- Markov inequality: `μ {δ ≤ |D|} ≤ μ {δ^2 ≤ D^2} ≤ ENNReal.ofReal (𝔼[D^2] / δ^2)`
    set μN := abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1
    set D : ABMSampleSpace (N + 1) T → ℝ :=
      fun ω ↦ pIntensityCenteredDiff (N + 1) γ ε R₀ ω t
    have hsub : {ω | δ ≤ |D ω - 0|} ⊆ {ω | δ ^ 2 ≤ (D ω) ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
      have hsq : δ ^ 2 ≤ |D ω| ^ 2 := pow_le_pow_left₀ hδ.le hω 2
      rwa [sq_abs] at hsq
    have hint_D2 : Integrable (fun ω ↦ (D ω) ^ 2) μN :=
      pIntensityCenteredDiff_sq_integrable (ε := ε) hν hγ0 hγ1 hσ0 hσ1 N T t
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μN)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_D2 (δ ^ 2)
    have hmk_div : μN {ω | δ ^ 2 ≤ (D ω) ^ 2} ≤
        ENNReal.ofReal ((∫ ω, (D ω) ^ 2 ∂μN) / δ ^ 2) := by
      have hdiv_real : μN.real {ω | δ ^ 2 ≤ (D ω) ^ 2} ≤ (∫ ω, (D ω) ^ 2 ∂μN) / δ ^ 2 :=
        (le_div_iff₀' hδ2).mpr hmk
      have hfin : μN {ω | δ ^ 2 ≤ (D ω) ^ 2} ≠ ⊤ := measure_ne_top μN _
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hdiv_real
    exact (measure_mono hsub).trans hmk_div
  have hscaled := tendstoInProbConst_const_mul
    (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1) (γ * R₀) hi
  have hsum := tendstoInProbConst_add
    (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1) hdiff_prob hscaled
  refine fun δ hδ ↦ (hsum δ hδ).congr fun N ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  have heq : pIntensityCenteredDiff (N + 1) γ ε R₀ ω t +
      (γ * R₀) * iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - (0 + (γ * R₀) * iStar) =
      pIntensity (N + 1) γ ε ω.1 (extendSteps ω.2) t - (γ * R₀) * iStar := by
    rw [pIntensityCenteredDiff_def]; ring
  rw [heq]

/-! ### Proposition `p2`: Convergence in Probability of Normalized Contact Pool `n(t)` -/

/-- Exact identity `nContactsFrac N γ ε x steps t = truncFloorFrac N (pIntensity N γ ε x steps t)`
for `N ≥ 1` and `γ ≥ 0` (`Appendix A.4`, line 763). -/
theorem nContactsFrac_eq_truncFloorFrac {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 ≤ γ)
    (ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    nContactsFrac N γ ε x steps t =
      truncFloorFrac N (pIntensity N γ ε x steps t) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hprod_eq :
      (N : ℝ) * pIntensity N γ ε x steps t =
        γ * ∑ k : Fin N, if abmState N γ ε x steps t k = .I then (x k : ℝ) else 0 := by
    rw [pIntensity_def, pIntensityStep_def]
    field_simp [hNpos.ne']
  rw [nContactsFrac_def, nContactsStep_def, truncFloorFrac_def, hprod_eq]
  set S : ℝ := γ * ∑ k : Fin N, if abmState N γ ε x steps t k = .I then (x k : ℝ) else 0
  have hnn : 0 ≤ S :=
    mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have htoNat : ((Int.toNat ⌊S⌋ : ℕ) : ℝ) = ((⌊S⌋ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)]
  by_cases hle : ⌊S⌋ ≤ (N : ℤ)
  · have hminN : min (Int.toNat ⌊S⌋) N = Int.toNat ⌊S⌋ := min_eq_left (by omega)
    have hfl_le : ((⌊S⌋ : ℤ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast hle
    rw [hminN, htoNat, min_eq_left hfl_le]
  · push Not at hle
    have hminN : min (Int.toNat ⌊S⌋) N = N := min_eq_right (by omega)
    have hfl_gt : 1 ≤ ((⌊S⌋ : ℤ) : ℝ) / (N : ℝ) := by
      rw [one_le_div hNpos]
      exact_mod_cast hle.le
    rw [hminN, div_self hNpos.ne', min_eq_right hfl_gt]

/-- `Proposition p2` (`Appendix A.4`, line 837): if the offspring distribution `ν` has finite
variance and `i(t)` converges in probability to `i*`, then `n(t) = N(t) / N` converges in
probability to `min(α i*, 1)`. -/
theorem proposition_p2 {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    {γ σ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (T t : ℕ) {iStar : ℝ}
    (hi : TendstoInProbConst
      (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)
      (fun N ω ↦ iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t) iStar) :
    TendstoInProbConst
      (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)
      (fun N ω ↦ nContactsFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t)
      (min ((γ * offspringMean ν) * iStar) 1) := by
  have hp1 := proposition_p1 hν hγ0 hγ1 hσ0 hσ1 T t hi
  have hl3 := lemma_l3
    (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)
    (fun _ ↦ measurable_of_abmSampleSpace _)
    hp1
    (fSeq := fun N x ↦ truncFloorFrac (N + 1) (max x 0))
    (fun N ↦ by
      simp_rw [truncFloorFrac_def]
      have hm1 : Measurable (fun x : ℝ ↦ ((N + 1 : ℕ) : ℝ) * max x 0) :=
        measurable_const.mul (measurable_id.max measurable_const)
      have hm2 : Measurable (fun x : ℝ ↦
          ((⌊((N + 1 : ℕ) : ℝ) * max x 0⌋ : ℤ) : ℝ) / ((N + 1 : ℕ) : ℝ)) :=
        ((Measurable.of_discrete (α := ℤ)).comp (Int.measurable_floor.comp hm1)).div_const _
      exact hm2.min measurable_const)
    (M := 1)
    (fun N x ↦ by
      have hb := truncFloorFrac_nonneg_le_one (Nat.succ_pos N) (le_max_right x 0)
      rw [abs_le]
      exact ⟨by linarith [hb.1], hb.2⟩)
    (f := fun x : ℝ ↦ truncLimit (max x 0))
    (by
      rw [Metric.tendstoUniformly_iff]
      intro δ hδ
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp truncFloorFrac_tendstoUniformly δ hδ)
      refine eventually_atTop.mpr ⟨N₀, fun N hN x ↦ ?_⟩
      simpa using hN₀ (N + 1) (by omega) (max x 0))
    (((continuous_id.max (continuous_const (y := (0 : ℝ)))).min
      (continuous_const (y := (1 : ℝ)))).continuousAt)
  have hi_nonneg : 0 ≤ iStar := by
    by_contra hneg
    push Not at hneg
    have hpos : 0 < -iStar := neg_pos.mpr hneg
    have h1_all : ∀ N : ℕ,
        abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1
          {ω | -iStar ≤ |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iStar|} = 1 := by
      intro N
      have huniv : {ω : ABMSampleSpace (N + 1) T |
          -iStar ≤ |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iStar|} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hi0 : 0 ≤ iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t := by
          rw [iFrac_def]; positivity
        have habs : |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iStar| =
            iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iStar := abs_of_nonneg (by linarith)
        linarith
      rw [huniv, measure_univ]
    have hlim0 := hi (-iStar) hpos
    simp_rw [h1_all] at hlim0
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hlim0)
  have hR0 : 0 ≤ offspringMean ν :=
    tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hmax_star : truncLimit (max ((γ * offspringMean ν) * iStar) 0) =
      min ((γ * offspringMean ν) * iStar) 1 := by
    rw [truncLimit_def, max_eq_left (by positivity)]
  rw [← hmax_star]
  refine fun δ hδ ↦ (hl3 δ hδ).congr fun N ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  have hp0 : 0 ≤ pIntensity (N + 1) γ ε ω.1 (extendSteps ω.2) t := by
    rw [pIntensity_def, pIntensityStep_def]
    refine mul_nonneg (div_nonneg hγ0 (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  rw [max_eq_left hp0, ← nContactsFrac_eq_truncFloorFrac (Nat.succ_pos N) hγ0]

end

end Papers.arxiv_2212_04545
