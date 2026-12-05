module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02078.FixedLevelCounterexamples
public import Papers.arxiv_2207_02078.LinearConvergence

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Stochastic Linear RSG Convergence and Lovász Counterexample

Repaired multi-stage stochastic linear-rate RSG convergence (both objective value and iterate
distance) and a stochastic Lovász-extension counterexample for McMeel and Parpas
(`arXiv:2207.02078v1`, Section 5) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_02078.linear_convergence_stoch_repaired`
- `Papers.arxiv_2207_02078.linear_convergence_stoch_repaired_iterate`
- `Papers.arxiv_2207_02078.not_cor_newLinear_stoch_lovaszExtension`

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- Section 5 (`\label{cor::NewLinear}`, lines 471–473): `linear_convergence_stoch_repaired`,
  `linear_convergence_stoch_repaired_iterate`, `not_cor_newLinear_stoch_lovaszExtension`.

## Formalization Notes

- Section 5 (`\label{cor::NewLinear}`, lines 471–473): under `V > 0`,
  `t = α ^ 2 * (G ^ 2 + V ^ 2) / κ ^ 2` leaves expected optimality gap and iterate distance above
  `3 * ε` (`not_cor_newLinear_stoch_lovaszExtension`). Under Assumption 1, scaling
  `t ≥ α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (κ ^ 2 * ε)` yields `≤ ε` expected optimality gap
  (`linear_convergence_stoch_repaired`), and running with tolerance `ε * κ` and
  `t ≥ α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (κ ^ 2 * (ε * κ))` yields `≤ ε` expected iterate distance
  (`linear_convergence_stoch_repaired_iterate`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2207_02078

/-! ### Repaired stochastic linear RSG convergence and Lovász counterexample -/

section LinearConvergenceStoch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma stoch_linear_stage_aux {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] (ℱ : ℕ → Filtration ℕ mΩ)
    {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom)
    {F : H → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hbdd : BddBelow (F '' K_dom)) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G V ε κ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hGV : 0 < G ^ 2 + V ^ 2)
    (hε : 0 < ε) (hκ : 0 < κ)
    (hleb : ∀ w ∈ K_dom, Metric.infDist w (optSet F K_dom) ≤ (F w - optVal F K_dom) / κ)
    (hbound : ∀ x ∈ K_dom, F x - optVal F K_dom ≤ ε₀)
    {gEst : ℕ → ℕ → H → ΩProb → H} {x₀ : ΩProb → H} {t : ℕ}
    (hx₀_mem : ∀ ω, x₀ ω ∈ K_dom) (hx₀_meas : StronglyMeasurable[ℱ 0 0] x₀)
    (hℱ_link : ∀ k < rsgStages ε₀ α ε, ℱ k t ≤ ℱ (k + 1) 0)
    (ht : α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (κ ^ 2 * ε) ≤ (t : ℝ))
    (hOracle : ∀ k < rsgStages ε₀ α ε, ∀ s < t,
      StronglyMeasurable[ℱ k (s + 1)] (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) ∧
      MemLp (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k)
        (gEst k) (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) 2 P ∧
      (∀ᵐ ω ∂P, P[fun ω' ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
        subdiffOn F K_dom (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω)) ∧
      P[fun ω' ↦ ‖gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[P]
        fun _ ↦ G ^ 2 + V ^ 2) :
    ∀ k ≤ rsgStages ε₀ α ε,
      StronglyMeasurable[ℱ k 0] (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) ∧
      ∫ ω, (F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k ω) -
        optVal F K_dom) ∂P ≤ rsgStageBound ε₀ α k := by
  have ht_pos : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht)
  have hclosed := hcomp.isClosed
  have hconv_sub := hF_conv.subset (subset_univ K_dom) hconvΩ
  have hint_K : ∀ {z : ΩProb → H}, (∀ ω, z ω ∈ K_dom) → StronglyMeasurable z →
      Integrable (fun ω ↦ F (z ω) - optVal F K_dom) P := fun hz_mem hz_meas ↦
    Integrable.of_bound
      ((hF_cont.comp_stronglyMeasurable hz_meas).sub stronglyMeasurable_const).aestronglyMeasurable
      ε₀ (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (optVal_le_of_mem hbdd (hz_mem ω)))]
        exact hbound _ (hz_mem ω))
  intro k hk
  induction k with
  | zero =>
    refine ⟨hx₀_meas, ?_⟩
    simpa [integral_const] using integral_mono
      (hint_K hx₀_mem (hx₀_meas.mono ((ℱ 0).le 0))) (integrable_const ε₀)
      fun ω ↦ hbound _ (hx₀_mem ω)
  | succ k ih =>
    have hk_lt : k < rsgStages ε₀ α ε := hk
    obtain ⟨hxk_meas, ih_int⟩ := ih hk_lt.le
    let xk := rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k
    have hxk_mem : ∀ ω, xk ω ∈ K_dom := rsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G V gEst hx₀_mem t k
    let η := rsgStepSize ε₀ α G V k
    have hη : 0 < η := rsgStepSize_pos hε₀ (by linarith) hGV k
    let gTrunc : ℕ → H → ΩProb → H := fun s x ω ↦ if s < t then gEst k s x ω else 0
    have htraj_eq : ∀ s ≤ t, sgTrajectory K_dom hne hcomp hconvΩ η gTrunc xk s =
        sgTrajectory K_dom hne hcomp hconvΩ η (gEst k) xk s := fun s hs ↦ by
      induction s with
      | zero => rfl
      | succ s ihs =>
        ext ω
        simp only [sgTrajectory_succ, congrFun (ihs (Nat.le_of_succ_le hs)) ω, gTrunc,
          Nat.lt_of_succ_le hs, ↓reduceIte]
    have havg_eq : sgAvg K_dom hne hcomp hconvΩ η gTrunc xk t =
        sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t := by
      ext ω; simp only [sgAvg_pos K_dom hne hcomp hconvΩ η _ xk ht_pos ω]
      exact congrArg _ (Finset.sum_congr rfl fun s hs ↦
        congrFun (htraj_eq s (Finset.mem_range.mp hs).le) ω)
    have hgT_meas : ∀ s, StronglyMeasurable[ℱ k (s + 1)]
        (fun ω ↦ gTrunc s (sgTrajectory K_dom hne hcomp hconvΩ η gTrunc xk s ω) ω) := fun s ↦ by
      by_cases hs : s < t
      · simpa only [gTrunc, hs, ↓reduceIte, htraj_eq s hs.le] using (hOracle k hk_lt s hs).1
      · rw [show (fun ω ↦ gTrunc s (sgTrajectory K_dom hne hcomp hconvΩ η gTrunc xk s ω) ω) =
            fun _ ↦ (0 : H) from funext fun ω ↦ by simp [gTrunc, hs]]
        exact stronglyMeasurable_const
    have havg_meas : StronglyMeasurable[ℱ (k + 1) 0]
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t (k + 1)) := by
      have hm := stronglyMeasurable_sgAvg (ℱ := ℱ k) hne hcomp hconvΩ η hxk_meas hgT_meas t
      rw [show rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t (k + 1) =
          sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t from
        funext fun ω ↦ rsgFixedLoop_succ K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k ω,
        ← havg_eq]
      exact hm.mono (hℱ_link k hk_lt)
    refine ⟨havg_meas, ?_⟩
    let p : ΩProb → H := fun ω ↦
      closestOpt F K_dom hopt hclosed hF_cont.continuousOn hconv_sub hbdd (xk ω)
    have hp_mem : ∀ ω, p ω ∈ K_dom := fun ω ↦
      (closestOpt_mem F K_dom hopt hclosed hF_cont.continuousOn hconv_sub hbdd (xk ω)).1
    have hp_val : ∀ ω, F (p ω) = optVal F K_dom := fun ω ↦
      (closestOpt_mem F K_dom hopt hclosed hF_cont.continuousOn hconv_sub hbdd (xk ω)).2
    have hp_meas : StronglyMeasurable[ℱ k 0] p :=
      (GameTheory.continuous_hilbertProjection _ _ _ _).comp_stronglyMeasurable hxk_meas
    have hxk_L2 : MemLp (fun ω ↦ xk ω - p ω) 2 P :=
      MemLp.of_bound ((hxk_meas.sub hp_meas).mono ((ℱ k).le 0)).aestronglyMeasurable (ε₀ / κ)
        (Eventually.of_forall fun ω ↦ by
          rw [norm_sub_closestOpt_eq_infDist F K_dom hopt hclosed hF_cont.continuousOn hconv_sub
            hbdd (xk ω)]
          exact (hleb (xk ω) (hxk_mem ω)).trans (div_le_div_of_nonneg_right (hbound _ (hxk_mem ω))
            hκ.le))
    have hFtraj_int : ∀ s < t, Integrable (fun ω ↦ F (sgTrajectory K_dom hne hcomp hconvΩ η
        (gEst k) xk s ω) - F (p ω)) P := fun s hs ↦ by
      have hsm : StronglyMeasurable (sgTrajectory K_dom hne hcomp hconvΩ η (gEst k) xk s) := by
        rw [← htraj_eq s hs.le]
        exact (stronglyMeasurable_sgTrajectory hne hcomp hconvΩ η hxk_meas hgT_meas s).mono
          ((ℱ k).le s)
      simpa only [hp_val] using
        hint_K (fun ω ↦ sgTrajectory_mem hne hcomp hconvΩ η (gEst k) hxk_mem s ω) hsm
    have hFavg_int : Integrable (fun ω ↦ F (sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t ω) -
        F (p ω)) P := by
      simpa only [hp_val, rsgFixedLoop_succ] using
        hint_K (rsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G V gEst hx₀_mem t (k + 1))
          (havg_meas.mono ((ℱ (k + 1)).le 0))
    have hsg := stoch_const_step_sg_integral_le hne hcomp hconvΩ hconv_sub hη ht_pos hxk_mem
      hp_mem hxk_meas hp_meas hxk_L2 (fun s hs ↦ (hOracle k hk_lt s hs).1)
      (fun s hs ↦ (hOracle k hk_lt s hs).2.1) (fun s hs ↦ (hOracle k hk_lt s hs).2.2.1)
      (fun s hs ↦ (hOracle k hk_lt s hs).2.2.2) hFtraj_int hFavg_int
    have hsq_pt : ∀ ω, ‖xk ω - p ω‖ ^ 2 ≤ (ε₀ / κ ^ 2) * (F (xk ω) - optVal F K_dom) :=
      fun ω ↦ by
        rw [norm_sub_closestOpt_eq_infDist F K_dom hopt hclosed hF_cont.continuousOn hconv_sub hbdd
          (xk ω)]
        have hnn := sub_nonneg.mpr (optVal_le_of_mem hbdd (hxk_mem ω))
        have h1 : Metric.infDist (xk ω) (optSet F K_dom) ^ 2 ≤
            (F (xk ω) - optVal F K_dom) ^ 2 / κ ^ 2 := by
          simpa [div_pow] using pow_le_pow_left₀ Metric.infDist_nonneg (hleb (xk ω) (hxk_mem ω)) 2
        have h2 : (F (xk ω) - optVal F K_dom) ^ 2 ≤ ε₀ * (F (xk ω) - optVal F K_dom) := by
          nlinarith [hbound (xk ω) (hxk_mem ω), sq (F (xk ω) - optVal F K_dom)]
        calc Metric.infDist (xk ω) (optSet F K_dom) ^ 2
            ≤ (F (xk ω) - optVal F K_dom) ^ 2 / κ ^ 2 := h1
          _ ≤ (ε₀ * (F (xk ω) - optVal F K_dom)) / κ ^ 2 :=
              div_le_div_of_nonneg_right h2 (sq_nonneg κ)
          _ = (ε₀ / κ ^ 2) * (F (xk ω) - optVal F K_dom) := by ring
    have hsq_int : ∫ ω, ‖xk ω - p ω‖ ^ 2 ∂P ≤ (ε₀ / κ ^ 2) * rsgStageBound ε₀ α k := by
      have hm := integral_mono (hxk_L2.integrable_norm_pow (by norm_num))
        ((hint_K hxk_mem (hxk_meas.mono ((ℱ k).le 0))).const_mul (ε₀ / κ ^ 2)) hsq_pt
      rw [integral_const_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left ih_int (by positivity))
    have h1 : (G ^ 2 + V ^ 2) * η / 2 = rsgStageBound ε₀ α (k + 1) / 2 := by
      dsimp only [η]; rw [rsgStepSize_def]; field_simp [hGV.ne']
    have hε_lt := lt_rsgStageBound_of_lt_rsgStages hε₀ hα hε hk_lt
    have h2 : (∫ ω, ‖xk ω - p ω‖ ^ 2 ∂P) / (2 * η * (t : ℝ)) ≤
        rsgStageBound ε₀ α (k + 1) / 2 := by
      have hα_pos : 0 < α := by linarith
      have hεk_pos := rsgStageBound_pos hε₀ hα_pos k
      have hrat_eq : ((ε₀ / κ ^ 2) * rsgStageBound ε₀ α k) /
          (2 * η * (α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (κ ^ 2 * ε))) = ε / (2 * α) := by
        dsimp only [η]; rw [rsgStepSize_def, rsgStageBound_succ]
        field_simp [hGV.ne', hκ.ne', hε.ne', hε₀.ne', hα_pos.ne', hεk_pos.ne']
      have hε_div : ε / (2 * α) ≤ rsgStageBound ε₀ α (k + 1) / 2 := by
        rw [show ε / (2 * α) = (ε / α) / 2 by ring]
        exact div_le_div_of_nonneg_right
          (by rw [rsgStageBound_succ]; exact div_le_div_of_nonneg_right hε_lt.le hα_pos.le)
          (by norm_num)
      calc (∫ ω, ‖xk ω - p ω‖ ^ 2 ∂P) / (2 * η * (t : ℝ))
          ≤ ((ε₀ / κ ^ 2) * rsgStageBound ε₀ α k) / (2 * η * (t : ℝ)) :=
            div_le_div_of_nonneg_right hsq_int (by positivity)
        _ ≤ ((ε₀ / κ ^ 2) * rsgStageBound ε₀ α k) /
              (2 * η * (α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (κ ^ 2 * ε))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left ht (by positivity))
        _ = ε / (2 * α) := hrat_eq
        _ ≤ rsgStageBound ε₀ α (k + 1) / 2 := hε_div
    have hsum_eq : ∫ ω, (F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t
        (k + 1) ω) - optVal F K_dom) ∂P =
        ∫ ω, (F (sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t ω) - F (p ω)) ∂P := by
      congr 1; ext ω; simp [rsgFixedLoop_succ, η, xk, hp_val]
    linarith

/-- **Repaired multi-stage stochastic linear RSG convergence**: under a global linear error bound
with constant `κ > 0` and uniform gap bound `∀ x ∈ K_dom, F x - optVal F K_dom ≤ ε₀`, scaling
`t ≥ α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (κ ^ 2 * ε)` achieves `E[F x_K - optVal F K_dom] ≤ ε` at
`K = rsgStages ε₀ α ε`. -/
theorem linear_convergence_stoch_repaired {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] (ℱ : ℕ → Filtration ℕ mΩ)
    {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom)
    {F : H → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hbdd : BddBelow (F '' K_dom)) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G V ε κ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hGV : 0 < G ^ 2 + V ^ 2)
    (hε : 0 < ε) (hκ : 0 < κ)
    (hleb : ∀ w ∈ K_dom, Metric.infDist w (optSet F K_dom) ≤ (F w - optVal F K_dom) / κ)
    (hbound : ∀ x ∈ K_dom, F x - optVal F K_dom ≤ ε₀)
    {gEst : ℕ → ℕ → H → ΩProb → H} {x₀ : ΩProb → H} {t : ℕ}
    (hx₀_mem : ∀ ω, x₀ ω ∈ K_dom) (hx₀_meas : StronglyMeasurable[ℱ 0 0] x₀)
    (hℱ_link : ∀ k < rsgStages ε₀ α ε, ℱ k t ≤ ℱ (k + 1) 0)
    (ht : α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (κ ^ 2 * ε) ≤ (t : ℝ))
    (hg_meas : ∀ k < rsgStages ε₀ α ε, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
      (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω))
    (hg_L2 : ∀ k < rsgStages ε₀ α ε, ∀ s < t, MemLp
      (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) 2 P)
    (hg_sub : ∀ k < rsgStages ε₀ α ε, ∀ s < t, ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
        subdiffOn F K_dom (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω))
    (hg_mom : ∀ k < rsgStages ε₀ α ε, ∀ s < t,
      P[fun ω' ↦ ‖gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[P]
        fun _ ↦ G ^ 2 + V ^ 2) :
    ∫ ω, (F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t
      (rsgStages ε₀ α ε) ω) - optVal F K_dom) ∂P ≤ ε :=
  (stoch_linear_stage_aux ℱ hne hcomp hconvΩ hF_cont hF_conv hbdd hopt hα hε₀ hGV hε hκ hleb
    hbound hx₀_mem hx₀_meas hℱ_link ht
    (fun k hk s hs ↦ ⟨hg_meas k hk s hs, hg_L2 k hk s hs, hg_sub k hk s hs, hg_mom k hk s hs⟩)
    (rsgStages ε₀ α ε) le_rfl).2.trans (rsgStageBound_rsgStages_le hε₀ hα hε)

/-- **Repaired multi-stage stochastic iterate linear RSG convergence**: running
`linear_convergence_stoch_repaired` with tolerance `ε * κ` yields
`E[F x_K - optVal F K_dom] ≤ ε * κ` and `E[Metric.infDist x_K (optSet F K_dom)] ≤ ε`. -/
theorem linear_convergence_stoch_repaired_iterate {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] (ℱ : ℕ → Filtration ℕ mΩ)
    {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom)
    {F : H → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hbdd : BddBelow (F '' K_dom)) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G V ε κ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hGV : 0 < G ^ 2 + V ^ 2)
    (hε : 0 < ε) (hκ : 0 < κ)
    (hleb : ∀ w ∈ K_dom, Metric.infDist w (optSet F K_dom) ≤ (F w - optVal F K_dom) / κ)
    (hbound : ∀ x ∈ K_dom, F x - optVal F K_dom ≤ ε₀)
    {gEst : ℕ → ℕ → H → ΩProb → H} {x₀ : ΩProb → H} {t : ℕ}
    (hx₀_mem : ∀ ω, x₀ ω ∈ K_dom) (hx₀_meas : StronglyMeasurable[ℱ 0 0] x₀)
    (hℱ_link : ∀ k < rsgStages ε₀ α (ε * κ), ℱ k t ≤ ℱ (k + 1) 0)
    (ht : α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (κ ^ 2 * (ε * κ)) ≤ (t : ℝ))
    (hg_meas : ∀ k < rsgStages ε₀ α (ε * κ), ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
      (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω))
    (hg_L2 : ∀ k < rsgStages ε₀ α (ε * κ), ∀ s < t, MemLp
      (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) 2 P)
    (hg_sub : ∀ k < rsgStages ε₀ α (ε * κ), ∀ s < t, ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
        subdiffOn F K_dom (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω))
    (hg_mom : ∀ k < rsgStages ε₀ α (ε * κ), ∀ s < t,
      P[fun ω' ↦ ‖gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[P]
        fun _ ↦ G ^ 2 + V ^ 2) :
    let xK := rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t
      (rsgStages ε₀ α (ε * κ))
    (∫ ω, (F (xK ω) - optVal F K_dom) ∂P ≤ ε * κ) ∧
      (∫ ω, Metric.infDist (xK ω) (optSet F K_dom) ∂P ≤ ε) := by
  intro xK
  obtain ⟨hxK_meas, hxK_bound⟩ := stoch_linear_stage_aux ℱ hne hcomp hconvΩ hF_cont hF_conv hbdd
    hopt hα hε₀ hGV (mul_pos hε hκ) hκ hleb hbound hx₀_mem hx₀_meas hℱ_link ht
    (fun k hk s hs ↦ ⟨hg_meas k hk s hs, hg_L2 k hk s hs, hg_sub k hk s hs, hg_mom k hk s hs⟩)
    (rsgStages ε₀ α (ε * κ)) le_rfl
  have hval := hxK_bound.trans (rsgStageBound_rsgStages_le hε₀ hα (mul_pos hε hκ))
  refine ⟨hval, ?_⟩
  have hxK_mem :=
    rsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G V gEst hx₀_mem t (rsgStages ε₀ α (ε * κ))
  have hclosed := hcomp.isClosed
  have hconv_sub := hF_conv.subset (subset_univ K_dom) hconvΩ
  let pK : ΩProb → H := fun ω ↦
    closestOpt F K_dom hopt hclosed hF_cont.continuousOn hconv_sub hbdd (xK ω)
  have hxK_m := hxK_meas.mono ((ℱ (rsgStages ε₀ α (ε * κ))).le 0)
  have hpK_m : StronglyMeasurable pK :=
    (GameTheory.continuous_hilbertProjection _ _ _ _).comp_stronglyMeasurable hxK_m
  have hdist_eq : ∀ ω, Metric.infDist (xK ω) (optSet F K_dom) = ‖xK ω - pK ω‖ := fun ω ↦
    (norm_sub_closestOpt_eq_infDist F K_dom hopt hclosed hF_cont.continuousOn hconv_sub hbdd
      (xK ω)).symm
  have hdist_int : Integrable (fun ω ↦ Metric.infDist (xK ω) (optSet F K_dom)) P := by
    simp_rw [hdist_eq]
    refine Integrable.of_bound (hxK_m.sub hpK_m).norm.aestronglyMeasurable (ε₀ / κ)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← hdist_eq ω]
    exact (hleb (xK ω) (hxK_mem ω)).trans (div_le_div_of_nonneg_right (hbound _ (hxK_mem ω)) hκ.le)
  have hgap_int : Integrable (fun ω ↦ (F (xK ω) - optVal F K_dom) / κ) P := by
    have hsm : StronglyMeasurable (fun ω ↦ (F (xK ω) - optVal F K_dom) / κ) := by
      simp_rw [div_eq_inv_mul]
      exact ((hF_cont.comp_stronglyMeasurable hxK_m).sub stronglyMeasurable_const).const_mul κ⁻¹
    refine Integrable.of_bound hsm.aestronglyMeasurable (ε₀ / κ) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (sub_nonneg.mpr (optVal_le_of_mem hbdd (hxK_mem ω))) hκ.le)]
    exact div_le_div_of_nonneg_right (hbound _ (hxK_mem ω)) hκ.le
  have hint_le := integral_mono hdist_int hgap_int fun ω ↦ hleb (xK ω) (hxK_mem ω)
  rw [integral_div] at hint_le
  exact hint_le.trans
    ((div_le_div_of_nonneg_right hval hκ.le).trans_eq (mul_div_cancel_right₀ ε hκ.ne'))

private lemma rhoEps_id_Icc_eq_one {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hρ : 0 < rhoEps (id : ℝ → ℝ) (Set.Icc (0 : ℝ) ε₀) ε) :
    rhoEps (id : ℝ → ℝ) (Set.Icc (0 : ℝ) ε₀) ε = 1 := by
  let K : Set ℝ := Set.Icc 0 ε₀
  have hopt_val : optVal (id : ℝ → ℝ) K = 0 := le_antisymm
    (csInf_le ⟨0, forall_mem_image.mpr fun _ hx ↦ hx.1⟩ ⟨0, ⟨le_rfl, hε₀.le⟩, rfl⟩)
    (le_csInf ⟨0, ⟨0, ⟨le_rfl, hε₀.le⟩, rfl⟩⟩ (forall_mem_image.mpr fun _ hx ↦ hx.1))
  have hε_le : ε ≤ ε₀ := by
    by_contra hlt; push Not at hlt
    have hemp : levelSet (id : ℝ → ℝ) K ε = ∅ := by
      ext x; simp only [mem_levelSet_iff, hopt_val, sub_zero, id_eq, mem_empty_iff_false,
        iff_false, K]; rintro ⟨⟨_, hx2⟩, rfl⟩; linarith
    rw [rhoEps_def, hemp, image_empty, Real.sInf_empty] at hρ; exact lt_irrefl 0 hρ
  have hlvl_eq : levelSet (id : ℝ → ℝ) K ε = {ε} := by
    ext x; simp only [mem_levelSet_iff, hopt_val, sub_zero, id_eq, mem_singleton_iff, K]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by subst h; exact ⟨⟨hε.le, hε_le⟩, rfl⟩⟩
  have hsub : subdiff (id : ℝ → ℝ) ε = {1} := by
    ext g; simp only [mem_subdiff_iff, id_eq, mem_singleton_iff, RCLike.inner_apply, conj_trivial]
    exact ⟨fun hg ↦ by linarith [hg (ε - 1), hg (ε + 1)], fun hg y ↦ by subst hg; linarith⟩
  have hcone_nn : ∀ v ∈ Optimization.normalCone K ε, 0 ≤ v := fun v hv ↦ by
    have h0 := hv.2 0 ⟨le_rfl, hε₀.le⟩; simp only [RCLike.inner_apply, conj_trivial] at h0
    nlinarith
  have hres : firstOrderResidual (id : ℝ → ℝ) K ε = 1 := by
    rw [firstOrderResidual_def, hsub]
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _⟩
        ⟨1, rfl, 0, Optimization.zero_mem_normalCone ⟨hε.le, hε_le⟩, by norm_num⟩)
      (le_csInf ⟨‖(1 : ℝ) + 0‖, 1, rfl, 0,
        Optimization.zero_mem_normalCone ⟨hε.le, hε_le⟩, rfl⟩ ?_)
    rintro _ ⟨g, hg, v, hv, rfl⟩
    rw [mem_singleton_iff.mp hg, Real.norm_eq_abs]; linarith [hcone_nn v hv, le_abs_self (1 + v)]
  rw [rhoEps_def, hlvl_eq, image_singleton, hres, csInf_singleton]

private lemma lovaszExtension_fin_one (f : Finset (Fin 1) → ℝ) (h0 : f ∅ = 0)
    (hf1 : f {0} = 1) (x : Fin 1 → ℝ) : lovaszExtension f x = x 0 := by
  let σ : Fin 1 ≃ Fin 1 := Equiv.refl (Fin 1)
  have hanti : Antitone (x ∘ σ) := fun i j _ ↦ by
    have hij : i = j := Subsingleton.elim i j; subst hij; exact le_rfl
  rw [lovaszExtension_eq_sum_greedyVec f hanti, Fin.sum_univ_one]
  have hgv := sum_greedyVec_univ_of_map_empty h0 σ
  rw [Fin.sum_univ_one, show (Finset.univ : Finset (Fin 1)) = {0} from rfl, hf1] at hgv
  rw [hgv, mul_one]

private noncomputable def unit1Iso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 (fun _ ↦ r)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; rw [Subsingleton.elim i 0]
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' r := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp

private lemma unit1Iso_mem_iff {ε₀ : ℝ} (hε₀ : 0 < ε₀) (r : ℝ) :
    unit1Iso (ε₀⁻¹ * r) ∈ unitCube 1 ↔ r ∈ Set.Icc (0 : ℝ) ε₀ := by
  simp only [mem_unitCube_iff, mem_Icc]
  have hev : unit1Iso (ε₀⁻¹ * r) 0 = ε₀⁻¹ * r := rfl
  refine ⟨fun h ↦ ?_, fun hr i ↦ ?_⟩
  · have h0 := h 0; rw [hev] at h0
    exact ⟨(mul_nonneg_iff_of_pos_left (inv_pos.mpr hε₀)).mp h0.1,
      by rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hε₀)]; simpa [hε₀.ne'] using h0.2⟩
  · rw [Subsingleton.elim i 0, hev]
    exact ⟨mul_nonneg (inv_pos.mpr hε₀).le hr.1,
      (mul_le_mul_of_nonneg_left hr.2 (inv_pos.mpr hε₀).le).trans_eq (inv_mul_cancel₀ hε₀.ne')⟩

private lemma hilbertProjection_unitCube1_scale {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {hne : (Set.Icc (0 : ℝ) ε₀).Nonempty} {hcomp : IsComplete (Set.Icc (0 : ℝ) ε₀)}
    {hconv : Convex ℝ (Set.Icc (0 : ℝ) ε₀)} (z : ℝ) :
    GameTheory.hilbertProjection (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
        (convex_unitCube 1) (unit1Iso (ε₀⁻¹ * z)) =
      unit1Iso (ε₀⁻¹ * GameTheory.hilbertProjection (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv z) := by
  symm
  refine (GameTheory.eq_hilbertProjection_iff (unitCube_nonempty 1) (isComplete_unitCube 1)
    (convex_unitCube 1)).mpr ⟨(unit1Iso_mem_iff hε₀ _).mpr
      (GameTheory.hilbertProjection_mem (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv z), fun y hy ↦ ?_⟩
  have hr : ε₀ * y 0 ∈ Set.Icc (0 : ℝ) ε₀ := ⟨mul_nonneg hε₀.le (hy 0).1, by nlinarith [(hy 0).2]⟩
  have hy_eq : y = unit1Iso (ε₀⁻¹ * (ε₀ * y 0)) := by
    ext i; rw [Subsingleton.elim i 0]; change y 0 = ε₀⁻¹ * (ε₀ * y 0); field_simp [hε₀.ne']
  rw [hy_eq, ← map_sub, ← map_sub, unit1Iso.inner_map_map]
  have hinner := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z hr
  simp only [RCLike.inner_apply, conj_trivial] at hinner ⊢; nlinarith [sq_nonneg ε₀⁻¹]

private lemma sgTrajectory_unitCube1_scale {ΩProb : Type*} {ε₀ α G V : ℝ} (hε₀ : 0 < ε₀)
    {hne : (Set.Icc (0 : ℝ) ε₀).Nonempty} {hcomp : IsComplete (Set.Icc (0 : ℝ) ε₀)}
    {hconv : Convex ℝ (Set.Icc (0 : ℝ) ε₀)}
    (gEst0 : ℕ → ℕ → ℝ → ΩProb → ℝ) (k : ℕ) (xStart : ΩProb → ℝ) (s : ℕ) (ω : ΩProb) :
    sgTrajectory (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1) (convex_unitCube 1)
        (rsgStepSize 1 α G V k) (fun s y ω' ↦ unit1Iso (gEst0 k s (ε₀ * y 0) ω'))
        (fun ω' ↦ unit1Iso (ε₀⁻¹ * xStart ω')) s ω =
      unit1Iso (ε₀⁻¹ * sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv
        (rsgStepSize ε₀ α G V k) (gEst0 k) xStart s ω) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [sgTrajectory_succ, sgStep_def, ih]
    set tr : ℝ := sgTrajectory (Set.Icc 0 ε₀) hne hcomp hconv
      (rsgStepSize ε₀ α G V k) (gEst0 k) xStart s ω
    have hstep : rsgStepSize (1 : ℝ) α G V k = ε₀⁻¹ * rsgStepSize ε₀ α G V k := by
      simp only [rsgStepSize_def, rsgStageBound_def]; field_simp [hε₀.ne']
    have hev : (unit1Iso (ε₀⁻¹ * tr)) 0 = ε₀⁻¹ * tr := rfl
    have harg : ε₀ * (ε₀⁻¹ * tr) = tr := by field_simp [hε₀.ne']
    have hsmul : (ε₀⁻¹ * rsgStepSize ε₀ α G V k) • unit1Iso (gEst0 k s tr ω) =
        unit1Iso (ε₀⁻¹ * (rsgStepSize ε₀ α G V k * gEst0 k s tr ω)) := by
      rw [← map_smul, smul_eq_mul]; congr 1; ring
    rw [hev, harg, hstep, hsmul, ← map_sub,
      show ∀ a b : ℝ, ε₀⁻¹ * a - ε₀⁻¹ * (rsgStepSize ε₀ α G V k * b) =
        ε₀⁻¹ * (a - rsgStepSize ε₀ α G V k • b) from fun a b ↦ by simp only [smul_eq_mul]; ring]
    exact hilbertProjection_unitCube1_scale hε₀ _

private lemma rsgFixedLoop_unitCube1_scale {ΩProb : Type*} {ε₀ α G V : ℝ} (hε₀ : 0 < ε₀)
    {hne : (Set.Icc (0 : ℝ) ε₀).Nonempty} {hcomp : IsComplete (Set.Icc (0 : ℝ) ε₀)}
    {hconv : Convex ℝ (Set.Icc (0 : ℝ) ε₀)}
    (gEst0 : ℕ → ℕ → ℝ → ΩProb → ℝ) (x₀0 : ΩProb → ℝ) (t k : ℕ) :
    rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1) (convex_unitCube 1)
        α 1 G V (fun k' s' y' ω' ↦ unit1Iso (gEst0 k' s' (ε₀ * y' 0) ω'))
        (fun ω' ↦ unit1Iso (ε₀⁻¹ * x₀0 ω')) t k =
      fun ω ↦ unit1Iso (ε₀⁻¹ * rsgFixedLoop (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv
        α ε₀ G V gEst0 x₀0 t k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext ω
    rw [rsgFixedLoop_succ, rsgFixedLoop_succ, sgAvg_def, sgAvg_def]
    split_ifs with ht0
    · exact congrFun ih ω
    · have htr : ∀ s, sgTrajectory (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
          (convex_unitCube 1) (rsgStepSize 1 α G V k)
          (fun s' y' ω' ↦ unit1Iso (gEst0 k s' (ε₀ * y' 0) ω'))
          (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
            (convex_unitCube 1) α 1 G V
            (fun k' s' y' ω' ↦ unit1Iso (gEst0 k' s' (ε₀ * y' 0) ω'))
            (fun ω' ↦ unit1Iso (ε₀⁻¹ * x₀0 ω')) t k) s ω =
          unit1Iso (ε₀⁻¹ * sgTrajectory (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv
            (rsgStepSize ε₀ α G V k) (gEst0 k)
            (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀) hne hcomp hconv α ε₀ G V gEst0 x₀0 t k) s ω) :=
        fun s ↦ by rw [ih]; exact sgTrajectory_unitCube1_scale hε₀ gEst0 k _ s ω
      simp_rw [htr, ← map_sum, ← map_smul, smul_eq_mul]
      congr 1; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Stochastic counterexample for the Lovász extension under unscaled `t`**: rescaling the
0-indexed coin counterexample onto `unitCube 1 ⊆ EuclideanSpace ℝ (Fin 1)` with
`f S = if 0 ∈ S then 1 else 0` (`f ∅ = 0`, `TauCeti.IsSubmodular f`, exact `κ = 1`, `ε₀ = 1`)
satisfies every assumption with `t = α ^ 2 * (G ^ 2 + V ^ 2) / κ ^ 2`, yet both
`E[lovaszExtension f x_K - lovaszMinVal f] > 3 * ε` and
`E[Metric.infDist x_K (lovaszOptSet f)] > 3 * ε`. -/
theorem not_cor_newLinear_stoch_lovaszExtension :
    ∃ (ΩProb : Type) (mΩ : MeasurableSpace ΩProb) (P : Measure ΩProb) (_ : IsProbabilityMeasure P)
      (ℱ : ℕ → Filtration ℕ mΩ) (α ε₀ G V ε κ : ℝ)
      (gEst : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) → ΩProb → EuclideanSpace ℝ (Fin 1))
      (x₀ : ΩProb → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      let f : Finset (Fin 1) → ℝ := fun S ↦ if (0 : Fin 1) ∈ S then 1 else 0
      f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧
      1 < α ∧ ε₀ = 1 ∧ 0 < ε₀ ∧ 0 < G ∧ 0 < V ∧ 0 < ε ∧ κ = 1 ∧ 0 < κ ∧
      (∀ w ∈ unitCube 1, Metric.infDist w (lovaszOptSet f) ≤
        (lovaszExtension f w - lovaszMinVal f) / κ) ∧
      (∀ x ∈ unitCube 1, lovaszExtension f x - lovaszMinVal f ≤ ε₀) ∧
      (∀ ω, x₀ ω ∈ unitCube 1) ∧ (∀ k, StronglyMeasurable[ℱ k 0] x₀) ∧
      (∀ k, ℱ k t ≤ ℱ (k + 1) 0) ∧ (t : ℝ) = α ^ 2 * (G ^ 2 + V ^ 2) / κ ^ 2 ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
        (fun ω ↦ gEst k s (sgTrajectory (unitCube 1) (unitCube_nonempty 1)
          (isComplete_unitCube 1) (convex_unitCube 1) (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
            (convex_unitCube 1) α ε₀ G V gEst x₀ t k) s ω) ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, MemLp
        (fun ω ↦ gEst k s (sgTrajectory (unitCube 1) (unitCube_nonempty 1)
          (isComplete_unitCube 1) (convex_unitCube 1) (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
            (convex_unitCube 1) α ε₀ G V gEst x₀ t k) s ω) ω) 2 P) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, ∀ᵐ ω ∂P,
        P[fun ω' ↦ gEst k s (sgTrajectory (unitCube 1) (unitCube_nonempty 1)
          (isComplete_unitCube 1) (convex_unitCube 1) (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
            (convex_unitCube 1) α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
          subdiffOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ lovaszExtension f y) (unitCube 1)
            (sgTrajectory (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
              (convex_unitCube 1) (rsgStepSize ε₀ α G V k) (gEst k)
              (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
                (convex_unitCube 1) α ε₀ G V gEst x₀ t k) s ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t,
        P[fun ω' ↦ ‖gEst k s (sgTrajectory (unitCube 1) (unitCube_nonempty 1)
          (isComplete_unitCube 1) (convex_unitCube 1) (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
            (convex_unitCube 1) α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[P]
          fun _ ↦ G ^ 2 + V ^ 2) ∧
      3 * ε < ∫ ω, (lovaszExtension f ((rsgFixedLoop (unitCube 1) (unitCube_nonempty 1)
        (isComplete_unitCube 1) (convex_unitCube 1) α ε₀ G V gEst x₀ t
        (rsgStages ε₀ α ε) ω : EuclideanSpace ℝ (Fin 1))) - lovaszMinVal f) ∂P ∧
      3 * ε < ∫ ω, Metric.infDist (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1)
        (isComplete_unitCube 1) (convex_unitCube 1) α ε₀ G V gEst x₀ t
        (rsgStages ε₀ α (ε * κ)) ω) (lovaszOptSet f) ∂P := by
  obtain ⟨ΩProb, mΩ, P, hP, ℱ, _, hneK, hcompK, hconvK, α, ε₀_old, G, V, ε_old, ρ,
    gEst0, x₀0, t, rfl, _, _, _, hα, hε₀, hG, hV, hε_old, hρ_eq, hρ_pos, _, hx₀K,
    hx₀_meas0, hℱ_link, ht_eq, hg_meas0, hg_L20, hg_sub0, hg_mom0, hgt⟩ :=
    not_theorem_subgradientfixed_zero_idx_id
  have hρ_one : ρ = 1 := hρ_eq.trans (rhoEps_id_Icc_eq_one hε₀ hε_old (hρ_eq ▸ hρ_pos))
  let f : Finset (Fin 1) → ℝ := fun S ↦ if (0 : Fin 1) ∈ S then 1 else 0
  have hf0 : f ∅ = 0 := by simp [f]
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]; intro S T
    by_cases hS : (0 : Fin 1) ∈ S <;> by_cases hT : (0 : Fin 1) ∈ T <;> simp [f, hS, hT]
  have hlov_eval : ∀ x : Fin 1 → ℝ, lovaszExtension f x = x 0 :=
    lovaszExtension_fin_one f hf0 (by simp [f])
  have hmin_val : lovaszMinVal f = 0 := by
    rw [lovaszMinVal_def]
    exact le_antisymm ((Finset.inf'_le f (Finset.mem_univ ∅)).trans_eq hf0)
      (Finset.le_inf' Finset.univ_nonempty f fun S _ ↦ by
        by_cases hS : (0 : Fin 1) ∈ S <;> simp [f, hS])
  have hopt_set : lovaszOptSet f = {0} := by
    ext x; simp only [mem_lovaszOptSet_iff, mem_unitCube_iff, hlov_eval, mem_singleton_iff]
    refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun y hy ↦ by simp [(hy 0).1]⟩⟩
    have hx0 : x 0 = 0 :=
      le_antisymm (by simpa using hmin 0 fun _ ↦ ⟨le_rfl, zero_le_one⟩) (hx 0).1
    ext i; rw [Subsingleton.elim i 0]; exact hx0
  have hopt_val0 : optVal (id : ℝ → ℝ) (Set.Icc (0 : ℝ) ε₀_old) = 0 := le_antisymm
    (csInf_le ⟨0, forall_mem_image.mpr fun _ hx ↦ hx.1⟩ ⟨0, ⟨le_rfl, hε₀.le⟩, rfl⟩)
    (le_csInf ⟨0, ⟨0, ⟨le_rfl, hε₀.le⟩, rfl⟩⟩ (forall_mem_image.mpr fun _ hx ↦ hx.1))
  let ε_new : ℝ := ε_old / ε₀_old
  have hε_new : 0 < ε_new := div_pos hε_old hε₀
  have hstages_eq : rsgStages (1 : ℝ) α ε_new = rsgStages ε₀_old α ε_old := by
    rw [rsgStages_def, rsgStages_def]; congr 2; dsimp only [ε_new]; field_simp [hε_old.ne', hε₀.ne']
  let gEst : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) → ΩProb → EuclideanSpace ℝ (Fin 1) :=
    fun k s y ω ↦ unit1Iso (gEst0 k s (ε₀_old * y 0) ω)
  let x₀ : ΩProb → EuclideanSpace ℝ (Fin 1) := fun ω ↦ unit1Iso (ε₀_old⁻¹ * x₀0 ω)
  have hloop_comm : ∀ k, rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
      (convex_unitCube 1) α 1 G V gEst x₀ t k =
      fun ω ↦ unit1Iso (ε₀_old⁻¹ * rsgFixedLoop (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK hconvK
        α ε₀_old G V gEst0 x₀0 t k ω) :=
    fun k ↦ rsgFixedLoop_unitCube1_scale hε₀ gEst0 x₀0 t k
  have htraj_pt : ∀ k s ω, sgTrajectory (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
      (convex_unitCube 1) (rsgStepSize 1 α G V k) (gEst k)
      (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
        (convex_unitCube 1) α 1 G V gEst x₀ t k) s ω =
      unit1Iso (ε₀_old⁻¹ * sgTrajectory (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK hconvK
        (rsgStepSize ε₀_old α G V k) (gEst0 k)
        (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK hconvK α ε₀_old G V gEst0 x₀0 t k)
        s ω) := fun k s ω ↦ by
    rw [hloop_comm k]; exact sgTrajectory_unitCube1_scale hε₀ gEst0 k _ s ω
  have hg_eq : ∀ k s ω, gEst k s (sgTrajectory (unitCube 1) (unitCube_nonempty 1)
      (isComplete_unitCube 1) (convex_unitCube 1) (rsgStepSize 1 α G V k) (gEst k)
      (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
        (convex_unitCube 1) α 1 G V gEst x₀ t k) s ω) ω =
      unit1Iso (gEst0 k s (sgTrajectory (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK hconvK
        (rsgStepSize ε₀_old α G V k) (gEst0 k)
        (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK hconvK α ε₀_old G V gEst0 x₀0 t k)
        s ω) ω) := fun k s ω ↦ by
    dsimp only [gEst]; rw [htraj_pt k s ω]
    have hev : ∀ r : ℝ, (unit1Iso r) 0 = r := fun _ ↦ rfl
    rw [hev]; congr 2; field_simp [hε₀.ne']
  have hvIso_subdiff : ∀ x g : ℝ,
      unit1Iso g ∈ subdiffOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ lovaszExtension f y)
        (unitCube 1) (unit1Iso (ε₀_old⁻¹ * x)) ↔ g ∈ subdiffOn id (Set.Icc (0 : ℝ) ε₀_old) x := by
    intro x g; simp only [mem_subdiffOn_iff, unit1Iso_mem_iff hε₀]
    have hev : ∀ r : ℝ, (unit1Iso r) 0 = r := fun _ ↦ rfl
    refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have h1 := h (unit1Iso (ε₀_old⁻¹ * y)) ((unit1Iso_mem_iff hε₀ y).mpr hy)
      rw [hlov_eval, hlov_eval, ← map_sub, unit1Iso.inner_map_map, hev, hev] at h1
      simp only [RCLike.inner_apply, conj_trivial, id_eq] at h1 ⊢
      have hmul : ε₀_old⁻¹ * (x + (y - x) * g) =
          ε₀_old⁻¹ * x + (ε₀_old⁻¹ * y - ε₀_old⁻¹ * x) * g := by ring
      rw [← hmul] at h1
      exact le_of_mul_le_mul_left h1 (inv_pos.mpr hε₀)
    · have h1 := h (ε₀_old * y 0) ⟨mul_nonneg hε₀.le (hy 0).1, by nlinarith [(hy 0).2]⟩
      have hy_eq : y = unit1Iso (ε₀_old⁻¹ * (ε₀_old * y 0)) := by
        ext i; rw [Subsingleton.elim i 0]; change y 0 = ε₀_old⁻¹ * (ε₀_old * y 0)
        field_simp [hε₀.ne']
      rw [hlov_eval, hlov_eval, hy_eq, ← map_sub, unit1Iso.inner_map_map, hev, hev]
      simp only [RCLike.inner_apply, conj_trivial, id_eq] at h1 ⊢
      have hmul : ε₀_old⁻¹ * (x + (ε₀_old * y 0 - x) * g) =
          ε₀_old⁻¹ * x + (ε₀_old⁻¹ * (ε₀_old * y 0) - ε₀_old⁻¹ * x) * g := by ring
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hε₀).le
  refine ⟨ΩProb, mΩ, P, hP, ℱ, α, 1, G, V, ε_new, 1, gEst, x₀, t, hf0, hf_sub, hα, rfl,
    one_pos, hG, hV, hε_new, rfl, one_pos, ?_, ?_, fun ω ↦ (unit1Iso_mem_iff hε₀ _).mpr (hx₀K ω),
    fun k ↦ unit1Iso.continuous.comp_stronglyMeasurable
      ((continuous_const.mul continuous_id).comp_stronglyMeasurable (hx₀_meas0 k)),
    hℱ_link, by simpa [hρ_one] using ht_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hopt_set, Metric.infDist_singleton, dist_zero_right, hlov_eval, hmin_val, sub_zero, div_one]
    have hnorm : ‖w‖ = |w 0| := by
      refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
    rw [hnorm, abs_of_nonneg (hw 0).1]
  · intro x hx; rw [hlov_eval, hmin_val, sub_zero]; exact (hx 0).2
  · intro k hk s hs; simp_rw [hg_eq]
    exact unit1Iso.continuous.comp_stronglyMeasurable (hg_meas0 k (hstages_eq ▸ hk) s hs)
  · intro k hk s hs; simp_rw [hg_eq]
    exact unit1Iso.toContinuousLinearMap.comp_memLp' (hg_L20 k (hstages_eq ▸ hk) s hs)
  · intro k hk s hs
    have hk' := hstages_eq ▸ hk
    simp_rw [hg_eq]
    have hce : P[fun ω' ↦ unit1Iso (gEst0 k s (sgTrajectory (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK
        hconvK (rsgStepSize ε₀_old α G V k) (gEst0 k)
        (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK hconvK α ε₀_old G V gEst0 x₀0 t k)
        s ω') ω') | ℱ k s] =ᵐ[P]
        fun ω ↦ unit1Iso (P[fun ω' ↦ gEst0 k s (sgTrajectory (Set.Icc (0 : ℝ) ε₀_old) hneK
          hcompK hconvK (rsgStepSize ε₀_old α G V k) (gEst0 k)
          (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK hconvK α ε₀_old G V gEst0 x₀0 t k)
          s ω') ω' | ℱ k s] ω) :=
      (unit1Iso.toContinuousLinearMap.comp_condExp_comm (m := ℱ k s)
        ((hg_L20 k hk' s hs).integrable one_le_two)).symm
    filter_upwards [hce, hg_sub0 k hk' s hs] with ω hceω hsubω
    rw [hceω, htraj_pt k s ω, hvIso_subdiff]; exact hsubω
  · intro k hk s hs
    have hk' := hstages_eq ▸ hk
    have hnorm_eq : (fun ω' ↦ ‖gEst k s (sgTrajectory (unitCube 1) (unitCube_nonempty 1)
        (isComplete_unitCube 1) (convex_unitCube 1) (rsgStepSize 1 α G V k) (gEst k)
        (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1) (isComplete_unitCube 1)
          (convex_unitCube 1) α 1 G V gEst x₀ t k) s ω') ω'‖ ^ 2) =
        fun ω' ↦ ‖gEst0 k s (sgTrajectory (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK hconvK
          (rsgStepSize ε₀_old α G V k) (gEst0 k)
          (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK hconvK α ε₀_old G V gEst0 x₀0 t k)
          s ω') ω'‖ ^ 2 := by
      ext ω'; rw [hg_eq, unit1Iso.norm_map]
    rw [hnorm_eq]; exact hg_mom0 k hk' s hs
  · have hfun : (fun ω ↦ lovaszExtension f ((rsgFixedLoop (unitCube 1) (unitCube_nonempty 1)
        (isComplete_unitCube 1) (convex_unitCube 1) α 1 G V gEst x₀ t
        (rsgStages 1 α ε_new) ω : EuclideanSpace ℝ (Fin 1))) - lovaszMinVal f) =
        fun ω ↦ ε₀_old⁻¹ * ((id : ℝ → ℝ) (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK
          hconvK α ε₀_old G V gEst0 x₀0 t (rsgStages ε₀_old α ε_old) ω) -
            optVal (id : ℝ → ℝ) (Set.Icc (0 : ℝ) ε₀_old)) := by
      ext ω; rw [hstages_eq, hloop_comm, hlov_eval, hmin_val, hopt_val0]
      change ε₀_old⁻¹ * _ - 0 = _; simp [sub_zero]
    rw [hfun, integral_const_mul]
    simpa [ε_new, div_eq_inv_mul, mul_left_comm] using mul_lt_mul_of_pos_left hgt (inv_pos.mpr hε₀)
  · have hfun : (fun ω ↦ Metric.infDist (rsgFixedLoop (unitCube 1) (unitCube_nonempty 1)
        (isComplete_unitCube 1) (convex_unitCube 1) α 1 G V gEst x₀ t
        (rsgStages 1 α (ε_new * 1)) ω) (lovaszOptSet f)) =
        fun ω ↦ ε₀_old⁻¹ * ((id : ℝ → ℝ) (rsgFixedLoop (Set.Icc (0 : ℝ) ε₀_old) hneK hcompK
          hconvK α ε₀_old G V gEst0 x₀0 t (rsgStages ε₀_old α ε_old) ω) -
            optVal (id : ℝ → ℝ) (Set.Icc (0 : ℝ) ε₀_old)) := by
      ext ω
      rw [mul_one, hstages_eq, hopt_set, Metric.infDist_singleton, dist_zero_right, hloop_comm,
        unit1Iso.norm_map, Real.norm_eq_abs, hopt_val0, sub_zero, id_eq,
        abs_of_nonneg (mul_nonneg (inv_pos.mpr hε₀).le
          (rsgFixedLoop_mem hneK hcompK hconvK α ε₀_old G V gEst0 hx₀K t
            (rsgStages ε₀_old α ε_old) ω).1)]
    rw [hfun, integral_const_mul]
    simpa [ε_new, div_eq_inv_mul, mul_left_comm] using mul_lt_mul_of_pos_left hgt (inv_pos.mpr hε₀)

end LinearConvergenceStoch

end Papers.arxiv_2207_02078
