/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.ConditionalVarLimit

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# SPSA1-A Scaled Noise Conditional Covariance Decomposition (Appendix D, L675–709)

Square-integrability, outer-product conditional-expectation splitting
`P[V_k i * V_k j | ℱ_k] = k^{-2γ} (P[D_k i * D_k j | ℱ_k] - m̂_k i * m̂_k j)`, and vanishing
of the `(ĝ ξ̂ᵀ + ξ̂ ĝᵀ + ξ̂ ξ̂ᵀ)` remainder term in Appendix D (, L675–709) of
Shiru Li, Yong Xia, and Zi Xu, *Simultaneous perturbation stochastic approximation: towards
one-measurement per iteration* (`arXiv:2203.03075v1`).

## Main declarations

* `Papers.arxiv_2203_03075.spsa1ADir_L2_integrabilities`: uniform `L²` integrability of the
  SPSA1-A direction `spsa1ADir`, gradient estimator `ĝ_k`, and measurements.
* `Papers.arxiv_2203_03075.condExp_spsaScaledNoise_mul_eq_sub`: covariance subtraction formula
  for `P[spsaScaledNoise ... i * spsaScaledNoise ... j | ℱ_k]`.
* `Papers.arxiv_2203_03075.condExp_spsa1ADir_split_and_rem_zero`: splitting `k^{-2γ} D_k D_kᵀ`
  into `S_ij + R_ij` and almost-sure vanishing of `P[R_ij | ℱ_k]`.

## Source correspondence

*  (`SPSA1-A-arxiv.tex`, L345–352) and Appendix D (, L675–709).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2203_03075

private lemma integrable_gHat_norm_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : ℕ → ℝ} {xHat ξ gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (k : ℕ) (hc_pos : 0 < c k) (hg_m : Measurable (gHat k))
    (hξ_sign : ∀ᵐ ω ∂P, (ξ k ω).ofLp ∈ signVectors n)
    (hg_eq : ∀ ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hεp_sq : Integrable (fun ω ↦ εPlus k ω ^ 2) P)
    (hεm_sq : Integrable (fun ω ↦ εMinus k ω ^ 2) P)
    (hfp_sq : Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω) ^ 2) P)
    (hfm_sq : Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω) ^ 2) P) :
    Integrable (fun ω ↦ ‖gHat k ω‖ ^ 2) P := by
  have hdom := (((hfp_sq.add hfm_sq).add hεp_sq).add hεm_sq).const_mul
    (4 * (n : ℝ) * (c k)⁻¹ ^ 2)
  refine hdom.mono ((hg_m.norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [hξ_sign] with ω hω
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  rw [hg_eq ω, spsaGradEst_eq_smul _ _ (c k) (mem_signVectors_iff.mp hω), norm_smul,
    Real.norm_eq_abs, norm_toLp_signVectors hω, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    sq_abs]
  have hdiv : ((f (xHat k ω + c k • ξ k ω) + εPlus k ω) -
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω)) / (2 * c k) =
      ((c k)⁻¹ / 2) * (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω) +
        (εPlus k ω - εMinus k ω)) := by
    have hck : c k ≠ 0 := hc_pos.ne'; field_simp [hck]; ring
  rw [hdiv, mul_pow]
  set a1 := f (xHat k ω + c k • ξ k ω); set a2 := f (xHat k ω - c k • ξ k ω)
  set a3 := εPlus k ω; set a4 := εMinus k ω
  have h4 : (a1 - a2 + (a3 - a4)) ^ 2 ≤ 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
    nlinarith [sq_nonneg (a1 + a2), sq_nonneg (a3 + a4), sq_nonneg (a1 - a2 - (a3 - a4))]
  have hnn : 0 ≤ (n : ℝ) * (c k)⁻¹ ^ 2 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by positivity
  calc (((c k)⁻¹ / 2) ^ 2 * (a1 - a2 + (a3 - a4)) ^ 2) * (n : ℝ)
      ≤ (((c k)⁻¹ / 2) ^ 2 * (4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2))) * (n : ℝ) := by gcongr
    _ = (n : ℝ) * (c k)⁻¹ ^ 2 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by ring
    _ ≤ 4 * (n : ℝ) * (c k)⁻¹ ^ 2 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by linarith

/-- Bundle of `L¹` and `L²` integrability facts for `spsa1ADir`, `gHat`, and measurements. -/
theorem spsa1ADir_L2_integrabilities {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f) {c : ℕ → ℝ}
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hε_plus_meas : ∀ k, Measurable (εPlus k))
    (hε_minus_meas : ∀ k, Measurable (εMinus k))
    (hc_pos : ∀ k, 0 < c k)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    {α₀ α₁ : ℝ}
    (hbdd : ∀ k,
      Integrable (fun ω ↦ εPlus k ω ^ 2) P ∧ Integrable (fun ω ↦ εMinus k ω ^ 2) P ∧
      Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω) ^ 2) P ∧
      Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω) ^ 2) P ∧
      (∫ ω, εPlus k ω ^ 2 ∂P ≤ α₀) ∧ (∫ ω, εMinus k ω ^ 2 ∂P ≤ α₀) ∧
      (∫ ω, f (xHat k ω + c k • ξ k ω) ^ 2 ∂P ≤ α₁) ∧
      (∫ ω, f (xHat k ω - c k • ξ k ω) ^ 2 ∂P ≤ α₁)) (k : ℕ) :
    MemLp (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) 2 P ∧
    Integrable (gHat k) P ∧
    Integrable (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) P ∧
    Integrable (fun ω ↦ εPlus k ω - εMinus k ω) P ∧
    Integrable (fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2) P ∧
    Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) P ∧
    Integrable (fun ω ↦ (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) ^ 2) P ∧
    Integrable (fun ω ↦ ‖gHat k ω‖ ^ 2) P := by
  obtain ⟨hεp_sq, hεm_sq, hfp_sq, hfm_sq, _⟩ := hbdd k
  have hεp_m : Measurable (εPlus k) := hε_plus_meas k
  have hεm_m : Measurable (εMinus k) := hε_minus_meas k
  have hfp_m : Measurable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) :=
    hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.add ((hξ_meas k).const_smul (c k)))
  have hfm_m : Measurable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) :=
    hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.sub ((hξ_meas k).const_smul (c k)))
  have hεp_L2 : MemLp (εPlus k) 2 P :=
    (memLp_two_iff_integrable_sq hεp_m.aestronglyMeasurable).mpr hεp_sq
  have hεm_L2 : MemLp (εMinus k) 2 P :=
    (memLp_two_iff_integrable_sq hεm_m.aestronglyMeasurable).mpr hεm_sq
  have hfp_L2 : MemLp (fun ω ↦ f (xHat k ω + c k • ξ k ω)) 2 P :=
    (memLp_two_iff_integrable_sq hfp_m.aestronglyMeasurable).mpr hfp_sq
  have hfm_L2 : MemLp (fun ω ↦ f (xHat k ω - c k • ξ k ω)) 2 P :=
    (memLp_two_iff_integrable_sq hfm_m.aestronglyMeasurable).mpr hfm_sq
  have hg_m := ((hg_meas k).mono (ℱ.le (k + 1))).measurable
  have hξ_sign := ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k)
  have hg_i := integrable_spsaGradEst k hg_m hξ_sign (hfp_L2.integrable one_le_two)
    (hfm_L2.integrable one_le_two) (hεp_L2.integrable one_le_two)
    (hεm_L2.integrable one_le_two) (hg_eq k)
  have hD_i := integrable_spsa1ADir k ((hg_meas k).mono (ℱ.le (k + 1))) hg_i
    ((hξHat_meas k).mono (ℱ.le (k + 1))) (hξHat_supp k)
  have hD_sm : StronglyMeasurable (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) := by
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    have hw : Measurable (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹) :=
      ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hg_m
    simp only [spsa1ADir_def]
    exact hw.stronglyMeasurable.smul
      (((hg_meas k).mono (ℱ.le (k + 1))).add ((hξHat_meas k).mono (ℱ.le (k + 1))))
  have hg_sq := integrable_gHat_norm_sq k (hc_pos k) hg_m hξ_sign (hg_eq k)
    hεp_sq hεm_sq hfp_sq hfm_sq
  have hD_sq : Integrable (fun ω ↦ ‖spsa1ADir (gHat k ω) (ξHat k ω)‖ ^ 2) P := by
    refine ((hg_sq.const_mul 2).add (integrable_const (2 * (n : ℝ)))).mono
      ((hD_sm.norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards [hξHat_supp k] with ω hω
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    have h1 : 1 ≤ 1 + spsa1ARhoK (gHat k ω) := le_add_of_nonneg_right (spsa1ARhoK_nonneg _)
    have hle : ‖spsa1ADir (gHat k ω) (ξHat k ω)‖ ≤ ‖gHat k ω‖ + Real.sqrt n := by
      rw [spsa1ADir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans
        ((norm_add_le _ _).trans_eq (by
          rw [show ξHat k ω = WithLp.toLp 2 (ξHat k ω).ofLp from rfl,
            norm_toLp_signVectors (mem_halfSpaceSigns_iff.mp hω).1]))
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsq2 : (‖gHat k ω‖ + Real.sqrt n) ^ 2 ≤ 2 * ‖gHat k ω‖ ^ 2 + 2 * (n : ℝ) := by
      nlinarith [sq_nonneg (‖gHat k ω‖ - Real.sqrt n), Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hsq1.trans hsq2
  exact ⟨(memLp_two_iff_integrable_sq_norm hD_sm.aestronglyMeasurable).mpr hD_sq, hg_i, hD_i,
    (hεp_L2.integrable one_le_two).sub (hεm_L2.integrable one_le_two),
    (memLp_two_iff_integrable_sq (hεp_m.sub hεm_m).aestronglyMeasurable).mp (hεp_L2.sub hεm_L2),
    (hfp_L2.integrable one_le_two).sub (hfm_L2.integrable one_le_two),
    (memLp_two_iff_integrable_sq (hfp_m.sub hfm_m).aestronglyMeasurable).mp (hfp_L2.sub hfm_L2),
    hg_sq⟩

/-- Conditional second-moment subtraction identity for `spsaScaledNoise`:
`P[V_k i * V_k j | ℱ_k] = k^{-2γ} * (P[D_k i * D_k j | ℱ_k] - m̂_k i * m̂_k j)` a.s. -/
theorem condExp_spsaScaledNoise_mul_eq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {γ : ℝ} (hγ : 0 < γ) {c : ℕ → ℝ}
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hε_cond : ∀ k, P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ k, ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0)
    {k : ℕ} (hD_L2 : MemLp (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) 2 P)
    (hg_int : Integrable (gHat k) P)
    (hD_int : Integrable (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) P)
    (hfp_int : Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P)
    (hfm_int : Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P)
    (hεp_int : Integrable (εPlus k) P) (hεm_int : Integrable (εMinus k) P)
    (i j : Fin n) :
    P[fun ω' ↦ spsaScaledNoise P γ xHat gHat ξHat k ω' i *
        spsaScaledNoise P γ xHat gHat ξHat k ω' j | ℱ k] =ᵐ[P]
      fun ω ↦ (k : ℝ) ^ (-2 * γ) *
        (P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') i *
            spsa1ADir (gHat k ω') (ξHat k ω') j | ℱ k] ω -
          spsaDetGradAvg f (c k) (xHat k ω) i * spsaDetGradAvg f (c k) (xHat k ω) j) := by
  let D : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)
  let M : Ω → EuclideanSpace ℝ (Fin n) := P[D | MeasurableSpace.comap (xHat k) inferInstance]
  have hM_L2 : MemLp M 2 P := hD_L2.condExp one_le_two
  have hDi_L2 : MemLp (fun ω ↦ D ω i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.comp_memLp' hD_L2
  have hDj_L2 : MemLp (fun ω ↦ D ω j) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap.comp_memLp' hD_L2
  have hMi_L2 : MemLp (fun ω ↦ M ω i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.comp_memLp' hM_L2
  have hMj_L2 : MemLp (fun ω ↦ M ω j) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap.comp_memLp' hM_L2
  have hDD_int : Integrable (fun ω ↦ D ω i * D ω j) P := hDi_L2.integrable_mul hDj_L2
  have hDM_int : Integrable (fun ω ↦ D ω i * M ω j) P := hDi_L2.integrable_mul hMj_L2
  have hMD_int : Integrable (fun ω ↦ M ω i * D ω j) P := hMi_L2.integrable_mul hDj_L2
  have hMM_int : Integrable (fun ω ↦ M ω i * M ω j) P := hMi_L2.integrable_mul hMj_L2
  have hmx_le : MeasurableSpace.comap (xHat k) inferInstance ≤ ℱ k :=
    (hx_meas k).measurable.comap_le
  have hM_sm : StronglyMeasurable[ℱ k] M := stronglyMeasurable_condExp.mono hmx_le
  have hMi_sm : StronglyMeasurable[ℱ k] (fun ω ↦ M ω i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hM_sm
  have hMj_sm : StronglyMeasurable[ℱ k] (fun ω ↦ M ω j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_stronglyMeasurable hM_sm
  have hpair := condExp_dir_given_xHat_eq_detGradAvg hf_meas k (hx_meas k)
    ((hg_meas k).mono (ℱ.le (k + 1))).measurable hg_int (hξ_meas k)
    (hξ_indep k) (hξ_law k) hfp_int hfm_int hεp_int hεm_int (hε_cond k) (hg_eq k)
    ((hξHat_meas k).mono (ℱ.le (k + 1))) (hξHat_supp k) (hξHat_cond k)
  have hDi_ce : P[fun ω ↦ D ω i | ℱ k] =ᵐ[P] fun ω ↦ M ω i := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.comp_condExp_comm
      hD_int (m := ℱ k)
    filter_upwards [hc, hpair.1, hpair.2] with ω h1 h2 h3
    have h1' : P[fun ω' ↦ D ω' i | ℱ k] ω = (P[D | ℱ k] ω) i := h1.symm
    rw [h1', h2]; dsimp only [M]; rw [h3]
  have hDj_ce : P[fun ω ↦ D ω j | ℱ k] =ᵐ[P] fun ω ↦ M ω j := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap.comp_condExp_comm
      hD_int (m := ℱ k)
    filter_upwards [hc, hpair.1, hpair.2] with ω h1 h2 h3
    have h1' : P[fun ω' ↦ D ω' j | ℱ k] ω = (P[D | ℱ k] ω) j := h1.symm
    rw [h1', h2]; dsimp only [M]; rw [h3]
  have hDM_ce := condExp_smul_of_aestronglyMeasurable_right (m := ℱ k) (μ := P)
    (hDi_L2.integrable one_le_two) hDM_int hMj_sm.aestronglyMeasurable
  have hMD_ce := condExp_smul_of_aestronglyMeasurable_left (m := ℱ k) (μ := P)
    hMi_sm.aestronglyMeasurable hMD_int (hDj_L2.integrable one_le_two)
  have hMM_ce : P[fun ω ↦ M ω i * M ω j | ℱ k] =ᵐ[P] fun ω ↦ M ω i * M ω j :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k) (hMi_sm.mul hMj_sm) hMM_int)
  have hkp2g : (k : ℝ) ^ (-γ) * (k : ℝ) ^ (-γ) = (k : ℝ) ^ (-2 * γ) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hγ.ne']
    · have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      rw [← Real.rpow_add hkp]; congr 1; ring
  have hV_eq : (fun ω' ↦ spsaScaledNoise P γ xHat gHat ξHat k ω' i *
        spsaScaledNoise P γ xHat gHat ξHat k ω' j) =
      fun ω' ↦ (k : ℝ) ^ (-2 * γ) *
        (D ω' i * D ω' j - D ω' i * M ω' j - M ω' i * D ω' j + M ω' i * M ω' j) := by
    funext ω'
    simp only [spsaScaledNoise_def, spsaNoise_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      D, M]
    calc ((k : ℝ) ^ (-γ) * (spsa1ADir (gHat k ω') (ξHat k ω') i -
          P[fun ω'' ↦ spsa1ADir (gHat k ω'') (ξHat k ω'') |
            MeasurableSpace.comap (xHat k) inferInstance] ω' i)) *
          ((k : ℝ) ^ (-γ) * (spsa1ADir (gHat k ω') (ξHat k ω') j -
          P[fun ω'' ↦ spsa1ADir (gHat k ω'') (ξHat k ω'') |
            MeasurableSpace.comap (xHat k) inferInstance] ω' j))
        = ((k : ℝ) ^ (-γ) * (k : ℝ) ^ (-γ)) *
            ((spsa1ADir (gHat k ω') (ξHat k ω') i -
              P[fun ω'' ↦ spsa1ADir (gHat k ω'') (ξHat k ω'') |
                MeasurableSpace.comap (xHat k) inferInstance] ω' i) *
              (spsa1ADir (gHat k ω') (ξHat k ω') j -
              P[fun ω'' ↦ spsa1ADir (gHat k ω'') (ξHat k ω'') |
                MeasurableSpace.comap (xHat k) inferInstance] ω' j)) := by ring
      _ = (k : ℝ) ^ (-2 * γ) * _ := by rw [hkp2g]; ring
  have hsub1 := condExp_sub hDD_int hDM_int (ℱ k)
  have hsub2 := condExp_sub (hDD_int.sub hDM_int) hMD_int (ℱ k)
  have hadd3 := condExp_add ((hDD_int.sub hDM_int).sub hMD_int) hMM_int (ℱ k)
  have hsmul := condExp_smul (μ := P) ((k : ℝ) ^ (-2 * γ))
    (fun ω' ↦ D ω' i * D ω' j - D ω' i * M ω' j - M ω' i * D ω' j + M ω' i * M ω' j) (ℱ k)
  rw [hV_eq]
  filter_upwards [hsmul, hadd3, hsub2, hsub1, hDM_ce, hMD_ce, hMM_ce, hDi_ce, hDj_ce,
    hpair.2] with ω hs ha hs2 hs1 hdm hmd hmm hdi hdj hp2
  change P[(k : ℝ) ^ (-2 * γ) •
    (fun ω' ↦ D ω' i * D ω' j - D ω' i * M ω' j - M ω' i * D ω' j + M ω' i * M ω' j) |
    ℱ k] ω = _
  rw [hs]; dsimp only [Pi.smul_apply, smul_eq_mul]
  change (k : ℝ) ^ (-2 * γ) * P[
    ((fun ω' ↦ D ω' i * D ω' j) - (fun ω' ↦ D ω' i * M ω' j) -
      (fun ω' ↦ M ω' i * D ω' j)) + (fun ω' ↦ M ω' i * M ω' j) | ℱ k] ω = _
  rw [ha]; dsimp only [Pi.add_apply]
  change (k : ℝ) ^ (-2 * γ) * (P[(fun ω' ↦ D ω' i * D ω' j) - (fun ω' ↦ D ω' i * M ω' j) -
    (fun ω' ↦ M ω' i * D ω' j) | ℱ k] ω + P[fun ω' ↦ M ω' i * M ω' j | ℱ k] ω) = _
  rw [hs2]; dsimp only [Pi.sub_apply]
  change (k : ℝ) ^ (-2 * γ) * (P[(fun ω' ↦ D ω' i * D ω' j) -
    (fun ω' ↦ D ω' i * M ω' j) | ℱ k] ω - P[fun ω' ↦ M ω' i * D ω' j | ℱ k] ω +
    P[fun ω' ↦ M ω' i * M ω' j | ℱ k] ω) = _
  rw [hs1]; dsimp only [Pi.sub_apply]
  change (k : ℝ) ^ (-2 * γ) * (P[fun ω' ↦ D ω' i * D ω' j | ℱ k] ω -
    P[(fun ω' ↦ D ω' i) • (fun ω' ↦ M ω' j) | ℱ k] ω -
    P[(fun ω' ↦ M ω' i) • (fun ω' ↦ D ω' j) | ℱ k] ω +
    P[fun ω' ↦ M ω' i * M ω' j | ℱ k] ω) = _
  rw [hdm, hmd, hmm]; dsimp only [Pi.smul_apply, smul_eq_mul]
  change (k : ℝ) ^ (-2 * γ) * (P[fun ω' ↦ D ω' i * D ω' j | ℱ k] ω -
    P[fun ω' ↦ D ω' i | ℱ k] ω * M ω j - M ω i * P[fun ω' ↦ D ω' j | ℱ k] ω +
    M ω i * M ω j) = _
  rw [hdi, hdj]
  have hMi : M ω i = spsaDetGradAvg f (c k) (xHat k ω) i := by dsimp only [M]; rw [hp2]
  have hMj : M ω j = spsaDetGradAvg f (c k) (xHat k ω) j := by dsimp only [M]; rw [hp2]
  rw [hMi, hMj]; ring

/-- Splitting `k^{-2γ} D_k i * D_k j = S_ij + R_ij` and almost-sure vanishing of
`P[R_ij | ℱ_k]` as `k → ∞` (Appendix D, L682–700). -/
theorem condExp_spsa1ADir_split_and_rem_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₀ γ σSq : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_eq : ∀ k ≥ 1, c k = c₀ / (k : ℝ) ^ γ)
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hD_L2 : ∀ k, MemLp (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) 2 P)
    (hΔε_sq_int : ∀ k, Integrable (fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2) P)
    (hΔf_abs_int : ∀ k,
      Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) P)
    (hg_sq_int : ∀ k, Integrable (fun ω ↦ ‖gHat k ω‖ ^ 2) P)
    (hσ_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) atTop (𝓝 σSq))
    (hΔf_abs_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ |f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')| | ℱ k] ω)
      atTop (𝓝 0))
    (i j : Fin n) :
    let S_ij : ℕ → Ω → ℝ := fun k ω ↦ (k : ℝ) ^ (-2 * γ) *
      (1 + spsa1ARhoK (gHat k ω))⁻¹ ^ 2 * (gHat k ω i * gHat k ω j)
    let R_ij : ℕ → Ω → ℝ := fun k ω ↦ (k : ℝ) ^ (-2 * γ) *
      (1 + spsa1ARhoK (gHat k ω))⁻¹ ^ 2 *
        (gHat k ω i * ξHat k ω j + ξHat k ω i * gHat k ω j + ξHat k ω i * ξHat k ω j)
    (∀ k, Integrable (S_ij k) P) ∧ (∀ k, Integrable (R_ij k) P) ∧
      (∀ k, P[fun ω' ↦ (k : ℝ) ^ (-2 * γ) *
          (spsa1ADir (gHat k ω') (ξHat k ω') i * spsa1ADir (gHat k ω') (ξHat k ω') j) | ℱ k] =ᵐ[P]
        fun ω ↦ P[S_ij k | ℱ k] ω + P[R_ij k | ℱ k] ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ P[R_ij k | ℱ k] ω) atTop (𝓝 0)) := by
  intro S_ij R_ij
  have hS_int : ∀ k, Integrable (S_ij k) P := fun k ↦ by
    have hg_m := ((hg_meas k).mono (ℱ.le (k + 1))).measurable
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    have hw_m : Measurable (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹) :=
      ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hg_m
    have hgi_m := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hg_m
    have hgj_m := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hg_m
    refine ((hg_sq_int k).const_mul |(k : ℝ) ^ (-2 * γ)|).mono
      ((((measurable_const.mul (hw_m.pow_const 2)).mul (hgi_m.mul hgj_m))).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    dsimp only [S_ij]
    have hw_le1 : |(1 + spsa1ARhoK (gHat k ω))⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (spsa1ARhoK_nonneg _))
    have hgi_le : |gHat k ω i| ≤ ‖gHat k ω‖ := PiLp.norm_apply_le (gHat k ω) i
    have hgj_le : |gHat k ω j| ≤ ‖gHat k ω‖ := PiLp.norm_apply_le (gHat k ω) j
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    calc |(k : ℝ) ^ (-2 * γ)| * |(1 + spsa1ARhoK (gHat k ω))⁻¹| ^ 2 * |gHat k ω i * gHat k ω j|
        ≤ |(k : ℝ) ^ (-2 * γ)| * 1 ^ 2 * (‖gHat k ω‖ * ‖gHat k ω‖) := by
          gcongr; rw [abs_mul]; exact mul_le_mul hgi_le hgj_le (abs_nonneg _) (norm_nonneg _)
      _ = |(k : ℝ) ^ (-2 * γ)| * ‖gHat k ω‖ ^ 2 := by ring
  have hR_int : ∀ k, Integrable (R_ij k) P := fun k ↦ by
    have hDi := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.comp_memLp' (hD_L2 k)
    have hDj := (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap.comp_memLp' (hD_L2 k)
    refine ((hDi.integrable_mul hDj).const_mul ((k : ℝ) ^ (-2 * γ)) |>.sub (hS_int k)).congr
      (ae_of_all P fun ω ↦ ?_)
    change (k : ℝ) ^ (-2 * γ) *
        (spsa1ADir (gHat k ω) (ξHat k ω) i * spsa1ADir (gHat k ω) (ξHat k ω) j) -
      S_ij k ω = R_ij k ω
    dsimp only [S_ij, R_ij, spsa1ADir_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hR_bound : ∀ k ≥ 1, ∀ᵐ ω ∂P, |R_ij k ω| ≤
      (k : ℝ) ^ (-γ) * c₀⁻¹ *
        (|f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)| +
          |εPlus k ω - εMinus k ω|) + (k : ℝ) ^ (-2 * γ) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hck_pos : 0 < c k := hc_pos k
    have hck_eq : c k = c₀ / (k : ℝ) ^ γ := hc_eq k hk
    filter_upwards [ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k), hξHat_supp k]
      with ω hξ_m hξHat_m
    have hξHat_i : |ξHat k ω i| = 1 := by
      rcases mem_signVectors_iff.mp (mem_halfSpaceSigns_iff.mp hξHat_m).1 i with h | h <;> simp [h]
    have hξHat_j : |ξHat k ω j| = 1 := by
      rcases mem_signVectors_iff.mp (mem_halfSpaceSigns_iff.mp hξHat_m).1 j with h | h <;> simp [h]
    have hξ_i : |ξ k ω i| = 1 := by rcases mem_signVectors_iff.mp hξ_m i with h | h <;> simp [h]
    have hξ_j : |ξ k ω j| = 1 := by rcases mem_signVectors_iff.mp hξ_m j with h | h <;> simp [h]
    have hg_abs : ∀ l : Fin n, |ξ k ω l| = 1 → (k : ℝ) ^ (-γ) * |gHat k ω l| =
        (2 * c₀)⁻¹ * |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω) +
          (εPlus k ω - εMinus k ω)| := fun l hl ↦ by
      rw [hg_eq k ω, spsaGradEst_eq_smul _ _ (c k) (mem_signVectors_iff.mp hξ_m), PiLp.smul_apply,
        smul_eq_mul, abs_mul, hl, mul_one, abs_div,
        abs_of_pos (by positivity : 0 < 2 * c k),
        show (f (xHat k ω + c k • ξ k ω) + εPlus k ω) -
            (f (xHat k ω - c k • ξ k ω) + εMinus k ω) =
            (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) +
              (εPlus k ω - εMinus k ω) by ring]
      have hkg : (k : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hk_pos γ).ne'
      have hrp : (k : ℝ) ^ (-γ) = ((k : ℝ) ^ γ)⁻¹ := Real.rpow_neg hk_pos.le γ
      have hfac : (k : ℝ) ^ (-γ) / (2 * c k) = (2 * c₀)⁻¹ := by
        rw [hck_eq, hrp]; field_simp [hc₀.ne', hkg]
      have hdiv_eq : (k : ℝ) ^ (-γ) * (|f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω) +
              (εPlus k ω - εMinus k ω)| / (2 * c k)) =
          ((k : ℝ) ^ (-γ) / (2 * c k)) *
            |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω) +
              (εPlus k ω - εMinus k ω)| := by ring
      rw [hdiv_eq, hfac]
    have hw_le1 : |(1 + spsa1ARhoK (gHat k ω))⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (spsa1ARhoK_nonneg _))
    have hkp2g : (k : ℝ) ^ (-2 * γ) = (k : ℝ) ^ (-γ) * (k : ℝ) ^ (-γ) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hk_nn2 : 0 ≤ (k : ℝ) ^ (-2 * γ) := Real.rpow_nonneg hk_pos.le _
    dsimp only [R_ij]
    rw [abs_mul, abs_mul, abs_of_nonneg hk_nn2, abs_pow]
    have hstep : (k : ℝ) ^ (-2 * γ) * |(1 + spsa1ARhoK (gHat k ω))⁻¹| ^ 2 *
        |gHat k ω i * ξHat k ω j + ξHat k ω i * gHat k ω j + ξHat k ω i * ξHat k ω j| ≤
        (k : ℝ) ^ (-2 * γ) * (|gHat k ω i| + |gHat k ω j| + 1) := by
      have h1 : |gHat k ω i * ξHat k ω j + ξHat k ω i * gHat k ω j + ξHat k ω i * ξHat k ω j| ≤
          |gHat k ω i| + |gHat k ω j| + 1 := by
        have ha := abs_add_le (gHat k ω i * ξHat k ω j + ξHat k ω i * gHat k ω j)
          (ξHat k ω i * ξHat k ω j)
        have hb := abs_add_le (gHat k ω i * ξHat k ω j) (ξHat k ω i * gHat k ω j)
        rw [abs_mul, hξHat_j, mul_one] at hb
        rw [abs_mul, hξHat_i, one_mul] at hb
        rw [abs_mul, hξHat_i, hξHat_j, mul_one] at ha
        linarith
      calc (k : ℝ) ^ (-2 * γ) * |(1 + spsa1ARhoK (gHat k ω))⁻¹| ^ 2 *
            |gHat k ω i * ξHat k ω j + ξHat k ω i * gHat k ω j + ξHat k ω i * ξHat k ω j|
          ≤ (k : ℝ) ^ (-2 * γ) * 1 ^ 2 * (|gHat k ω i| + |gHat k ω j| + 1) := by gcongr
        _ = (k : ℝ) ^ (-2 * γ) * (|gHat k ω i| + |gHat k ω j| + 1) := by ring
    refine hstep.trans ?_
    have hgi_eq : (k : ℝ) ^ (-2 * γ) * |gHat k ω i| = (k : ℝ) ^ (-γ) *
        ((2 * c₀)⁻¹ * |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω) +
          (εPlus k ω - εMinus k ω)|) := by rw [hkp2g, mul_assoc, hg_abs i hξ_i]
    have hgj_eq : (k : ℝ) ^ (-2 * γ) * |gHat k ω j| = (k : ℝ) ^ (-γ) *
        ((2 * c₀)⁻¹ * |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω) +
          (εPlus k ω - εMinus k ω)|) := by rw [hkp2g, mul_assoc, hg_abs j hξ_j]
    rw [mul_add, mul_add, hgi_eq, hgj_eq, mul_one]
    have htri := abs_add_le (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω))
      (εPlus k ω - εMinus k ω)
    have htwo : 2 * (2 * c₀)⁻¹ = c₀⁻¹ := by field_simp [hc₀.ne']
    calc (k : ℝ) ^ (-γ) * ((2 * c₀)⁻¹ *
            |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω) +
              (εPlus k ω - εMinus k ω)|) +
          (k : ℝ) ^ (-γ) * ((2 * c₀)⁻¹ *
            |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω) +
              (εPlus k ω - εMinus k ω)|) + (k : ℝ) ^ (-2 * γ)
        = (k : ℝ) ^ (-γ) * c₀⁻¹ *
            |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω) +
              (εPlus k ω - εMinus k ω)| + (k : ℝ) ^ (-2 * γ) := by rw [← htwo]; ring
      _ ≤ (k : ℝ) ^ (-γ) * c₀⁻¹ *
            (|f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)| +
              |εPlus k ω - εMinus k ω|) + (k : ℝ) ^ (-2 * γ) := by gcongr
  have hD_split : ∀ k, P[fun ω' ↦ (k : ℝ) ^ (-2 * γ) *
        (spsa1ADir (gHat k ω') (ξHat k ω') i * spsa1ADir (gHat k ω') (ξHat k ω') j) | ℱ k] =ᵐ[P]
      fun ω ↦ P[S_ij k | ℱ k] ω + P[R_ij k | ℱ k] ω := fun k ↦ by
    have heq_f : (fun ω' ↦ (k : ℝ) ^ (-2 * γ) *
        (spsa1ADir (gHat k ω') (ξHat k ω') i * spsa1ADir (gHat k ω') (ξHat k ω') j)) =
        S_ij k + R_ij k := by
      funext ω'; dsimp only [Pi.add_apply, S_ij, R_ij, spsa1ADir_def, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul]; ring
    rw [heq_f]
    exact condExp_add (hS_int k) (hR_int k) (ℱ k)
  have hR_ce_zero : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[R_ij k | ℱ k] ω) atTop (𝓝 0) := by
    have hk_neg_g : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-γ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
    have hk_neg_2g : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-2 * γ)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * γ)).comp
        tendsto_natCast_atTop_atTop).congr fun k ↦ by
          dsimp only [Function.comp_apply]; rw [show -(2 * γ) = -2 * γ by ring]
    have hce_le : ∀ k ≥ 1, ∀ᵐ ω ∂P, |P[R_ij k | ℱ k] ω| ≤
        (k : ℝ) ^ (-γ) * c₀⁻¹ *
          (P[fun ω' ↦ |f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')| | ℱ k] ω +
            1 + P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) +
          (k : ℝ) ^ (-2 * γ) := fun k hk ↦ by
      let g₁ : Ω → ℝ := fun ω ↦ |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)|
      let g₂ : Ω → ℝ := fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2
      let g_sum : Ω → ℝ := fun ω ↦ g₁ ω + (1 + g₂ ω)
      let c_k : ℝ := (k : ℝ) ^ (-γ) * c₀⁻¹
      have hg₁_int : Integrable g₁ P := (hΔf_abs_int k).abs
      have hg₂_int : Integrable g₂ P := hΔε_sq_int k
      have hg_sum_int : Integrable g_sum P := hg₁_int.add ((integrable_const (1 : ℝ)).add hg₂_int)
      have hdom_int : Integrable (fun ω ↦ c_k * g_sum ω + (k : ℝ) ^ (-2 * γ)) P :=
        (hg_sum_int.const_mul c_k).add (integrable_const _)
      have h1 : P[fun ω ↦ |R_ij k ω| | ℱ k] ≤ᵐ[P]
          P[fun ω ↦ c_k * g_sum ω + (k : ℝ) ^ (-2 * γ) | ℱ k] := by
        refine condExp_mono (hR_int k).abs hdom_int ?_
        filter_upwards [hR_bound k hk] with ω hω
        have hsq1 : |εPlus k ω - εMinus k ω| ≤ 1 + (εPlus k ω - εMinus k ω) ^ 2 := by
          nlinarith [sq_nonneg (|εPlus k ω - εMinus k ω| - 1), sq_abs (εPlus k ω - εMinus k ω)]
        have hnn : 0 ≤ c_k :=
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (inv_nonneg.mpr hc₀.le)
        exact hω.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq1) hnn) le_rfl)
      have hadd0 := condExp_add (hg_sum_int.const_mul c_k)
        (integrable_const ((k : ℝ) ^ (-2 * γ))) (ℱ k)
      have hsm := condExp_smul c_k g_sum (ℱ k) (μ := P)
      have hadd1 := condExp_add hg₁_int ((integrable_const (1 : ℝ)).add hg₂_int) (ℱ k)
      have hadd2 := condExp_add (integrable_const (1 : ℝ)) hg₂_int (ℱ k)
      have hc1 : P[fun _ : Ω ↦ (1 : ℝ) | ℱ k] =ᵐ[P] fun _ ↦ 1 :=
        EventuallyEq.of_eq (condExp_const (ℱ.le k) 1)
      have hc2 : P[fun _ : Ω ↦ (k : ℝ) ^ (-2 * γ) | ℱ k] =ᵐ[P] fun _ ↦ (k : ℝ) ^ (-2 * γ) :=
        EventuallyEq.of_eq (condExp_const (ℱ.le k) _)
      filter_upwards [norm_condExp_le (R_ij k) (m := ℱ k) (μ := P), h1, hadd0, hsm, hadd1, hadd2,
        hc1, hc2] with ω hnorm hmono ha0 hs ha1 ha2 hc1_ω hc2_ω
      rw [Real.norm_eq_abs] at hnorm
      have ha0' : P[fun ω' ↦ c_k * g_sum ω' + (k : ℝ) ^ (-2 * γ) | ℱ k] ω =
          P[fun ω' ↦ c_k * g_sum ω' | ℱ k] ω + P[fun _ ↦ (k : ℝ) ^ (-2 * γ) | ℱ k] ω := ha0
      have hs' : P[fun ω' ↦ c_k * g_sum ω' | ℱ k] ω = c_k * P[g_sum | ℱ k] ω := hs
      have ha1' : P[g_sum | ℱ k] ω = P[g₁ | ℱ k] ω + P[fun ω' ↦ 1 + g₂ ω' | ℱ k] ω := ha1
      have ha2' : P[fun ω' ↦ 1 + g₂ ω' | ℱ k] ω =
          P[fun _ ↦ (1 : ℝ) | ℱ k] ω + P[g₂ | ℱ k] ω := ha2
      refine hnorm.trans (hmono.trans_eq ?_)
      rw [ha0', hs', hc2_ω, ha1', ha2', hc1_ω]; dsimp only [c_k, g₁, g₂]; ring
    have hce_all : ∀ᵐ ω ∂P, ∀ k ≥ 1, |P[R_ij k | ℱ k] ω| ≤
        (k : ℝ) ^ (-γ) * c₀⁻¹ *
          (P[fun ω' ↦ |f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')| | ℱ k] ω +
            1 + P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) +
          (k : ℝ) ^ (-2 * γ) := by
      rw [ae_all_iff]; intro k
      by_cases hk : 1 ≤ k
      · exact (hce_le k hk).mono fun _ hω _ ↦ hω
      · exact ae_of_all P fun _ hk' ↦ absurd hk' hk
    filter_upwards [hce_all, hΔf_abs_lim, hσ_lim] with ω hω hΔf hσ
    have hmaj : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-γ) * c₀⁻¹ *
        (P[fun ω' ↦ |f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')| | ℱ k] ω +
          1 + P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) +
        (k : ℝ) ^ (-2 * γ)) atTop (𝓝 0) := by
      have h1 :=
        ((hk_neg_g.mul_const c₀⁻¹).mul
          ((hΔf.add (tendsto_const_nhds (x := (1 : ℝ)))).add hσ)).add hk_neg_2g
      simpa only [zero_mul, zero_add] using h1
    exact squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      simpa only [Real.norm_eq_abs] using hω k hk) hmaj
  exact ⟨hS_int, hR_int, hD_split, hR_ce_zero⟩

end Papers.arxiv_2203_03075
