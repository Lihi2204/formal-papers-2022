module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v1), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.PotentialBuckets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Step Lyapunov Potential Descent (`arXiv:2212.02376v1`)

Pointwise `potentialBase` one-step upper bound and single-step expected Lyapunov potential descent
(Step 6, Lemma 9) for `arXiv:2212.02376v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.potentialBase_sub_pointwise`: pointwise one-step upper bound on the
  difference of `potentialBase` along the DIAMOND iterates.
* `Papers.arxiv_2212_02376.lemma_descent_potential_function`: Step 6 potential descent
  (Lemma 9).

## Source correspondence

Anchored to compiled `arXiv:2212.02376v1`:

* `Sec5_ConvergenceAnalysis.tex:286-306` (`\label{lemma:descent_potential_function}`, Step 6):
  `potentialBase_sub_pointwise`, `lemma_descent_potential_function`.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

section Step6PotentialDescent

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Pointwise one-step upper bound on the difference of `potentialBase` before expectation. -/
theorem potentialBase_sub_pointwise
    {P : DecentralizedBilevelProblem ι E F} (net : ConsensusNetwork ι)
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ) (ω_shift : ℝ) (init : DiamondInit ι E F)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (hlam : net.lam < 1) (hω : 2 ≤ ω_shift)
    (hα_max : alphaSeq ω_shift 0 ≤ pm.alphaMax (Fintype.card ι) K net.lam)
    {T t : ℕ} (ω : AlgSample T ι Ξ Ζ K) :
    let m := Fintype.card ι
    let sched := pm.theoremSchedule m K ω_shift
    let α := alphaSeq ω_shift t
    let α' := alphaSeq ω_shift ((t + 1 : ℕ) : ℤ)
    let β := sched.β t
    let st := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    let X_t := ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2
    let U_t := ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2
    let Y_t := ‖st.y - P.yStarStack st.x‖ ^ 2
    let G_t := ∑ i : ι, ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2
    potentialBase P net pm K ω_shift (t + 1) stNext - potentialBase P net pm K ω_shift t st ≤
      -(α / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean st.x)‖ ^ 2 +
      (2 * α / (m : ℝ)) * ‖errF P π_f π_g fStoch gStoch pm.L_g K st‖ ^ 2 -
      (α / 2 - pm.L_l * α ^ 2 / 2) * ‖Matrix.consensusMean st.u‖ ^ 2 +
      (2 * pm.L_l ^ 2 * α / (m : ℝ)) * X_t +
      (2 * pm.L_f ^ 2 * α / (m : ℝ)) * Y_t +
      (2 * α / (m : ℝ)) *
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2 +
      (-(pm.cBarY m * β * pm.L_mu_g / 2) * Y_t +
        (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) *
          (8 * X_t + 4 * α ^ 2 * U_t + 4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) -
        (pm.cBarY m * β / (pm.μ_g + pm.L_g)) * G_t +
        (pm.cBarY m * β / pm.L_mu_g) * ‖errG P st‖ ^ 2) +
      ((cBarX net.lam α' * net.lam - cBarX net.lam α) * X_t +
        (cBarX net.lam α' * (1 - net.lam)⁻¹ * α ^ 2) * U_t) +
      (-(1 - net.lam) * pm.cBarU m K * U_t +
        (pm.cBarU m K / (1 - net.lam)) * ‖stNext.p - st.p‖ ^ 2) := by
  dsimp only
  set m := Fintype.card ι
  set sched := pm.theoremSchedule m K ω_shift
  set α := alphaSeq ω_shift t
  set α' := alphaSeq ω_shift ((t + 1 : ℕ) : ℤ)
  set β := sched.β t
  set st := diamondIter net fStoch gStoch pm.L_g K sched init ω t
  set stNext := diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
  have hm_pos : 0 < m := Fintype.card_pos
  have h1lam : 0 < 1 - net.lam := sub_pos.mpr hlam
  have hα_pos : 0 < α := alphaSeq_pos hω (by omega)
  have hα'_pos : 0 < α' := alphaSeq_pos hω (by omega)
  have hα_le : α ≤ pm.alphaMax m K net.lam :=
    (alphaSeq_antitone hω (by omega) (by omega)).trans hα_max
  have hcB := pm.cBeta_pos hlo hμL hLf hm_pos
  have hα_eq : sched.α t = α := BilevelParams.theoremSchedule_α pm m K ω_shift t
  have hβ_eq : β = pm.cBeta m * α := BilevelParams.theoremSchedule_β pm m K ω_shift t
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hβ_le : β ≤ (pm.μ_g + pm.L_g)⁻¹ := by
    have hb14 := hα_le.trans (alphaMax_le_b14 pm m K net.lam)
    have hsum_pos : 0 < pm.μ_g + pm.L_g := add_pos hlo.μ_g_pos (hlo.μ_g_pos.trans hμL)
    rw [hβ_eq]
    rw [one_div] at hb14
    calc pm.cBeta m * α ≤ pm.cBeta m * (pm.cBeta m * (pm.μ_g + pm.L_g))⁻¹ := by gcongr
      _ = (pm.μ_g + pm.L_g)⁻¹ := by field_simp [hcB.ne', hsum_pos.ne']
  have hup_pt := lemma_upper_level_pointwise net π_f π_g fStoch gStoch K sched init ω t hup hlo
    (by rw [hα_eq]; exact hα_pos.le)
  dsimp only at hup_pt
  simp only [← PiLp.norm_sq_eq_of_L2, sum_norm_sub_mean_eq, sum_norm_yStar_sub_y_eq] at hup_pt
  have hy_pt :=
    lemma_err_y_sum_specialized net fStoch gStoch K sched init ω hlo hμL.le t hβ_pos hβ_le
  dsimp only at hy_pt
  have hx_diff := lemma_iterates_xdiff_pointwise net fStoch gStoch pm.L_g K sched init ω t
  dsimp only at hx_diff
  rw [hα_eq] at hx_diff hup_pt
  have hcY := pm.cBarY_pos hlo hLf hm_pos
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hLy0 : 0 ≤ 2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) := by positivity
  have hy_comb := mul_le_mul_of_nonneg_left hy_pt hcY.le
  have hy_sub := mul_le_mul_of_nonneg_left hx_diff hLy0
  have hy_full : pm.cBarY m * ‖stNext.y - P.yStarStack stNext.x‖ ^ 2 -
      pm.cBarY m * ‖st.y - P.yStarStack st.x‖ ^ 2 ≤
      -(pm.cBarY m * β * pm.L_mu_g / 2) * ‖st.y - P.yStarStack st.x‖ ^ 2 +
        2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) *
          (8 * ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
            4 * α ^ 2 * ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 +
            4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) -
        pm.cBarY m * β / (pm.μ_g + pm.L_g) *
          ∑ i : ι, ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 +
        pm.cBarY m * β / pm.L_mu_g * ‖errG P st‖ ^ 2 := by
    have halg : pm.cBarY m * (-(β * pm.L_mu_g / 2) * ‖st.y - P.yStarStack st.x‖ ^ 2 +
          2 * pm.L_y ^ 2 / (β * pm.L_mu_g) * ‖stNext.x - st.x‖ ^ 2 -
          β / (pm.μ_g + pm.L_g) * ∑ i : ι, ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 +
          β / pm.L_mu_g * ‖errG P st‖ ^ 2) =
        -(pm.cBarY m * β * pm.L_mu_g / 2) * ‖st.y - P.yStarStack st.x‖ ^ 2 +
          2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * ‖stNext.x - st.x‖ ^ 2 -
          pm.cBarY m * β / (pm.μ_g + pm.L_g) *
            ∑ i : ι, ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 +
          pm.cBarY m * β / pm.L_mu_g * ‖errG P st‖ ^ 2 := by ring
    linarith
  have hx_con := lemma_iterates_x_contract net fStoch gStoch pm.L_g K sched init ω t hlam
  dsimp only at hx_con
  rw [hα_eq] at hx_con
  have hcX_nn : 0 ≤ cBarX net.lam α' := by rw [cBarX_apply]; positivity
  have hx_mul := mul_le_mul_of_nonneg_left hx_con hcX_nn
  have hx_full : cBarX net.lam α' *
        ‖stNext.x - Matrix.consensusBroadcast (Matrix.consensusMean stNext.x)‖ ^ 2 -
      cBarX net.lam α *
        ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 ≤
      (cBarX net.lam α' * net.lam - cBarX net.lam α) *
        ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
      cBarX net.lam α' * (1 - net.lam)⁻¹ * α ^ 2 *
        ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 := by
    linarith
  have hu_con := lemma_iterates_u_contract net fStoch gStoch pm.L_g K sched init ω t hlam
  dsimp only at hu_con
  have hcU := pm.cBarU_pos hup hlo hμL hLf m K
  have hu_mul := mul_le_mul_of_nonneg_left hu_con hcU.le
  have hu_full : pm.cBarU m K *
        ‖stNext.u - Matrix.consensusBroadcast (Matrix.consensusMean stNext.u)‖ ^ 2 -
      pm.cBarU m K *
        ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 ≤
      -(1 - net.lam) * pm.cBarU m K *
        ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 +
      pm.cBarU m K / (1 - net.lam) * ‖stNext.p - st.p‖ ^ 2 := by
    rw [div_eq_mul_inv]
    linarith
  simp only [potentialBase_apply]
  linarith

/-- One-step Lyapunov potential descent bound (Step 6, Lemma 9). -/
theorem lemma_descent_potential_function
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (ω_shift : ℝ) (init : DiamondInit ι E F)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hlam : net.lam < 1) (hω : 2 ≤ ω_shift)
    (hα_max : alphaSeq ω_shift 0 ≤ pm.alphaMax (Fintype.card ι) K net.lam)
    {T t : ℕ} (ht : t < T) :
    let m := Fintype.card ι
    let sched := pm.theoremSchedule m K ω_shift
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, (potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1) (stNext ω) -
        potentialW P net π_f π_g fStoch gStoch pm K ω_shift t (st ω))
        ∂algMeasure T π_f π_g K) ≤
      ∫ ω, (-(sched.α t / 2) *
          ‖gradient P.globalUpperObj (Matrix.consensusMean (st ω).x)‖ ^ 2 -
        (2 * pm.L_f ^ 2 / (m : ℝ)) * sched.α t * ‖P.yStarStack (st ω).x - (st ω).y‖ ^ 2 -
        (1 / (1 - net.lam)) *
          ‖(st ω).x - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).x)‖ ^ 2 +
        (2 * sched.α t / (m : ℝ)) * ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((st ω).x i) ((st ω).y i)‖ ^ 2 +
        2 * (m : ℝ) * sched.η (t + 1) ^ 2 / (pm.cBarEta m K * sched.α t) * pm.σ_f ^ 2 +
        2 * (m : ℝ) * sched.γ (t + 1) ^ 2 / (pm.cBarGamma m * sched.α t) * pm.σ_g ^ 2 +
        3 * pm.cBarU m K * (m : ℝ) * sched.η (t + 1) ^ 2 / sched.α t * pm.σ_f ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  set m := Fintype.card ι
  set sched := pm.theoremSchedule m K ω_shift
  set α := alphaSeq ω_shift t
  set α' := alphaSeq ω_shift ((t + 1 : ℕ) : ℤ)
  set α_prev := alphaSeq ω_shift ((t : ℤ) - 1)
  set β := sched.β t
  set η := sched.η (t + 1)
  set γ := sched.γ (t + 1)
  let μ := algMeasure T π_f π_g K
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have ht_le : t ≤ T := Nat.le_of_lt ht
  have ht1_le : t + 1 ≤ T := ht
  have hm_pos : 0 < m := Fintype.card_pos
  have h1lam : 0 < 1 - net.lam := sub_pos.mpr hlam
  have hα_pos : 0 < α := alphaSeq_pos hω (by omega)
  have hα_prev_pos : 0 < α_prev := alphaSeq_pos hω (by omega)
  have hα_eq : sched.α t = α := BilevelParams.theoremSchedule_α pm m K ω_shift t
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  have hcG := pm.cBarGamma_pos hlo hμL m
  have hcU := pm.cBarU_pos hup hlo hμL hLf m K
  have hW_int : Integrable (fun ω ↦
      potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1)
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) -
      potentialW P net π_f π_g fStoch gStoch pm K ω_shift t
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)) μ :=
    (integrable_potentialW net sched init ω_shift hup hlo hμL horacle hsf hsg ht1_le).sub
      (integrable_potentialW net sched init ω_shift hup hlo hμL horacle hsf hsg ht_le)
  have h_grad := integrable_norm_grad_globalUpperObj_sq net sched init hup hlo hμL horacle hsf hsg
    ht_le
  have h_y := integrable_norm_y_sub_yStar_sq net sched init hlo hμL horacle hsf hsg ht_le
  have h_x := integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le
  have h_u := integrable_norm_u_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le
  have h_ubar := integrable_norm_consensusMean_u_sq net sched init hlo hμL horacle hsf hsg ht_le
  have h_ef := integrable_norm_errF_sq net sched init hup hlo hμL horacle hsf hsg ht_le
  have h_eg := integrable_norm_errG_sq net sched init hlo hμL horacle hsf hsg ht_le
  have h_gy := integrable_sum_partialGradY_sq net sched init hlo hμL horacle hsf hsg ht_le
  have h_bias := integrable_sum_biasVec_sq net sched init hup hlo hμL horacle hsf hsg ht_le
  have h_ef1 := integrable_norm_errF_sq net sched init hup hlo hμL horacle hsf hsg ht1_le
  have h_eg1 := integrable_norm_errG_sq net sched init hlo hμL horacle hsf hsg ht1_le
  have h_pdiff := integrable_norm_p_sub_sq net sched init hlo hμL horacle hsf hsg ht
  have h_pb0 := (integrable_potentialBase net sched init ω_shift hup hlo hμL horacle hsf hsg
    ht1_le).sub (integrable_potentialBase net sched init ω_shift hup hlo hμL horacle hsf hsg ht_le)
  -- Split potentialW difference into potentialBase part + next-step error terms
  have hW_split : ∫ ω, (potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1)
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) -
      potentialW P net π_f π_g fStoch gStoch pm K ω_shift t
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)) ∂μ =
      (∫ ω, (potentialBase P net pm K ω_shift (t + 1)
          (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) -
        potentialBase P net pm K ω_shift t
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t) -
        (‖errF P π_f π_g fStoch gStoch pm.L_g K
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 /
          (pm.cBarEta m K * α_prev) +
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 /
          (pm.cBarGamma m * α_prev))) ∂μ) +
      (∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2 ∂μ) /
        (pm.cBarEta m K * α) +
      (∫ ω, ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2 ∂μ) /
        (pm.cBarGamma m * α) := by
    have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
        potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1)
          (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) -
        potentialW P net π_f π_g fStoch gStoch pm K ω_shift t
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t)) =
        fun ω ↦
          (potentialBase P net pm K ω_shift (t + 1)
            (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) -
          potentialBase P net pm K ω_shift t
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t) -
          (‖errF P π_f π_g fStoch gStoch pm.L_g K
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 /
            (pm.cBarEta m K * α_prev) +
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 /
            (pm.cBarGamma m * α_prev))) +
          ‖errF P π_f π_g fStoch gStoch pm.L_g K
            (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2 /
            (pm.cBarEta m K * α) +
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2 /
            (pm.cBarGamma m * α) := by
      funext ω
      simp only [potentialW_apply]
      have hidx : alphaSeq ω_shift (((t + 1 : ℕ) : ℤ) - 1) = α := by
        dsimp [α]; ring_nf
      rw [hidx]
      ring
    have hi1 : Integrable (fun ω ↦
        potentialBase P net pm K ω_shift (t + 1)
          (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) -
        potentialBase P net pm K ω_shift t
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t) -
        (‖errF P π_f π_g fStoch gStoch pm.L_g K
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 /
          (pm.cBarEta m K * α_prev) +
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 /
          (pm.cBarGamma m * α_prev))) μ :=
      h_pb0.sub ((h_ef.div_const _).add (h_eg.div_const _))
    have hadd1 := integral_add (hi1.add (h_ef1.div_const (pm.cBarEta m K * α)))
      (h_eg1.div_const (pm.cBarGamma m * α))
    have hadd2 := integral_add hi1 (h_ef1.div_const (pm.cBarEta m K * α))
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [heq, hadd1, hadd2, integral_div, integral_div]
  -- Bound the pointwise potentialBase part
  let baseRHS (ω : AlgSample T ι Ξ Ζ K) : ℝ :=
    let st := diamondIter net fStoch gStoch pm.L_g K sched init ω t;
    let stNext := diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1);
    -(α / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean st.x)‖ ^ 2 +
      (2 * α / (m : ℝ)) * ‖errF P π_f π_g fStoch gStoch pm.L_g K st‖ ^ 2 -
      (α / 2 - pm.L_l * α ^ 2 / 2) * ‖Matrix.consensusMean st.u‖ ^ 2 +
      (2 * pm.L_l ^ 2 * α / (m : ℝ)) *
        ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
      (2 * pm.L_f ^ 2 * α / (m : ℝ)) * ‖st.y - P.yStarStack st.x‖ ^ 2 +
      (2 * α / (m : ℝ)) *
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2 +
      (-(pm.cBarY m * β * pm.L_mu_g / 2) * ‖st.y - P.yStarStack st.x‖ ^ 2 +
        (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) *
          (8 * ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
            4 * α ^ 2 * ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 +
            4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) -
        (pm.cBarY m * β / (pm.μ_g + pm.L_g)) *
          ∑ i : ι, ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 +
        (pm.cBarY m * β / pm.L_mu_g) * ‖errG P st‖ ^ 2) +
      ((cBarX net.lam α' * net.lam - cBarX net.lam α) *
          ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
        (cBarX net.lam α' * (1 - net.lam)⁻¹ * α ^ 2) *
          ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2) +
      (-(1 - net.lam) * pm.cBarU m K *
          ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 +
        (pm.cBarU m K / (1 - net.lam)) * ‖stNext.p - st.p‖ ^ 2) -
      (‖errF P π_f π_g fStoch gStoch pm.L_g K st‖ ^ 2 / (pm.cBarEta m K * α_prev) +
        ‖errG P st‖ ^ 2 / (pm.cBarGamma m * α_prev))
  have hbaseRHS_int : Integrable baseRHS μ := by
    have h1 : Integrable (fun ω ↦ -(α / 2) * ‖gradient P.globalUpperObj
        (Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
        (2 * α / (m : ℝ)) * ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 -
        (α / 2 - pm.L_l * α ^ 2 / 2) * ‖Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2 +
        (2 * pm.L_l ^ 2 * α / (m : ℝ)) *
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
        (2 * pm.L_f ^ 2 * α / (m : ℝ)) *
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).y -
            P.yStarStack (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2 +
        (2 * α / (m : ℝ)) * ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) μ :=
      (((((h_grad.const_mul _).add (h_ef.const_mul _)).sub (h_ubar.const_mul _)).add
        (h_x.const_mul _)).add (h_y.const_mul _)).add (h_bias.const_mul _)
    have h2 : Integrable (fun ω ↦ -(pm.cBarY m * β * pm.L_mu_g / 2) *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).y -
          P.yStarStack (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2 +
        (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) *
          (8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
            4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
            4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2) -
        (pm.cBarY m * β / (pm.μ_g + pm.L_g)) *
          ∑ i : ι, ‖partialGradY (P.g i)
            ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
            ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 +
        (pm.cBarY m * β / pm.L_mu_g) *
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2) μ :=
      ((((h_y.const_mul _).add ((((h_x.const_mul _).add (h_u.const_mul _)).add
        (h_ubar.const_mul _)).const_mul _)).sub (h_gy.const_mul _)).add (h_eg.const_mul _))
    have h3 : Integrable (fun ω ↦ (cBarX net.lam α' * net.lam - cBarX net.lam α) *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
        (cBarX net.lam α' * (1 - net.lam)⁻¹ * α ^ 2) *
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2) μ :=
      (h_x.const_mul _).add (h_u.const_mul _)
    have h4 : Integrable (fun ω ↦ -(1 - net.lam) * pm.cBarU m K *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
        (pm.cBarU m K / (1 - net.lam)) *
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p‖ ^ 2) μ :=
      (h_u.const_mul _).add (h_pdiff.const_mul _)
    exact (((h1.add h2).add h3).add h4).sub ((h_ef.div_const _).add (h_eg.div_const _))
  have hbase_le : (∫ ω, (potentialBase P net pm K ω_shift (t + 1)
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) -
      potentialBase P net pm K ω_shift t
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t) -
      (‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 /
        (pm.cBarEta m K * α_prev) +
      ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 /
        (pm.cBarGamma m * α_prev))) ∂μ) ≤ ∫ ω, baseRHS ω ∂μ := by
    refine integral_mono (h_pb0.sub ((h_ef.div_const _).add (h_eg.div_const _))) hbaseRHS_int
      fun ω ↦ ?_
    have hp := potentialBase_sub_pointwise net π_f π_g ω_shift init (fStoch := fStoch)
      (gStoch := gStoch) hup hlo hμL hLf hlam hω hα_max (t := t) ω
    dsimp only [baseRHS, m, sched, α, α', β] at hp ⊢
    linarith
  -- Expectation bounds for p_diff, errF, errG
  have hp_diff_int := lemma_iterates_p_diff net sched init hlo hμL horacle hsf hsg hup ht
  have hef_int := lemma_error_f_sum net sched init hlo hμL horacle hsf hsg hup ht
  have heg_int := lemma_error_g_sum net sched init hlo hμL horacle hsf hsg ht
  dsimp only at hp_diff_int hef_int heg_int
  rw [hα_eq] at hp_diff_int
  have hsum_ef : ∀ ω : AlgSample T ι Ξ Ζ K,
      ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 =
      ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 := fun ω ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
  have hsum_eg : ∀ ω : AlgSample T ι Ξ Ζ K,
      ∑ i : ι, ‖(errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)).ofLp i‖ ^ 2 =
      ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 := fun ω ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [hsum_ef, hsum_eg] at hp_diff_int
  have hx_diff_pt : ∀ ω : AlgSample T ι Ξ Ζ K,
      ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x -
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2 ≤
      8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
      4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
      4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2 := fun ω ↦ by
    have h := lemma_iterates_xdiff_pointwise net fStoch gStoch pm.L_g K sched init ω t
    rw [hα_eq] at h
    exact h
  -- Bound the x_{t+1}-x_t term inside errF and errG expectations
  have hef_rhs_int : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 - η) ^ 2 * ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      2 * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2 +
      4 * (1 - η) ^ 2 * pm.L_K_sq K *
        (8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
          4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
          4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2) +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) μ :=
    ((((h_ef.const_mul _).add (integrable_const _)).add
      ((((h_x.const_mul _).add (h_u.const_mul _)).add (h_ubar.const_mul _)).const_mul _)).add
      (h_eg.const_mul _)).add (h_gy.const_mul _)
  have heg_rhs_int : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 *
        (8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
          4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
          4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2) +
      2 * (m : ℝ) * γ ^ 2 * pm.σ_g ^ 2 +
      8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) μ :=
    (((h_eg.const_mul _).add
      ((((h_x.const_mul _).add (h_u.const_mul _)).add (h_ubar.const_mul _)).const_mul _)).add
      (integrable_const _)).add (h_gy.const_mul _)
  have hp_rhs_int : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      3 * η ^ 2 * ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      24 * pm.L_K_sq K * (m : ℝ) * α ^ 2 * ‖Matrix.consensusMean
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2 +
      12 * pm.L_K_sq K * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 +
      48 * pm.L_K_sq K * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
        Matrix.consensusBroadcast (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
      24 * pm.L_K_sq K * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
        Matrix.consensusBroadcast (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
      12 * pm.L_K_sq K * β ^ 2 *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      3 * η ^ 2 * pm.σ_f ^ 2 * (m : ℝ)) μ :=
    ((((((h_ef.const_mul _).add (h_ubar.const_mul _)).add (h_gy.const_mul _)).add
      (h_x.const_mul _)).add (h_u.const_mul _)).add (h_eg.const_mul _)).add (integrable_const _)
  have hef_x_int : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 - η) ^ 2 * ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      2 * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2 +
      4 * (1 - η) ^ 2 * pm.L_K_sq K *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2 +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) μ := by
    have hxdiff := integrable_norm_x_sub_sq net sched init hlo hμL horacle hsf hsg ht
    exact ((((h_ef.const_mul _).add (integrable_const _)).add (hxdiff.const_mul _)).add
      (h_eg.const_mul _)).add (h_gy.const_mul _)
  have heg_x_int : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2 +
      2 * (m : ℝ) * γ ^ 2 * pm.σ_g ^ 2 +
      8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) μ := by
    have hxdiff := integrable_norm_x_sub_sq net sched init hlo hμL horacle hsf hsg ht
    exact (((h_eg.const_mul _).add (hxdiff.const_mul _)).add (integrable_const _)).add
      (h_gy.const_mul _)
  have hLK0 : 0 ≤ pm.L_K_sq K := (pm.L_K_sq_pos hup hlo hμL hLf K).le
  have hef_bound : ∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2 ∂μ ≤
      ∫ ω, ((1 - η) ^ 2 * ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        2 * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2 +
        4 * (1 - η) ^ 2 * pm.L_K_sq K *
          (8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
            4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
            4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2) +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 *
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) ∂μ := by
    refine hef_int.trans (integral_mono hef_x_int hef_rhs_int fun ω ↦ ?_)
    have hxm := mul_le_mul_of_nonneg_left (hx_diff_pt ω)
      (by positivity : 0 ≤ 4 * (1 - η) ^ 2 * pm.L_K_sq K)
    linarith
  have heg_bound : ∫ ω, ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2
        ∂μ ≤
      ∫ ω, ((1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) *
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        4 * (1 - γ) ^ 2 * pm.L_g ^ 2 *
          (8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
            4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
            4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2) +
        2 * (m : ℝ) * γ ^ 2 * pm.σ_g ^ 2 +
        8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) ∂μ := by
    refine heg_int.trans (integral_mono heg_x_int heg_rhs_int fun ω ↦ ?_)
    have hxm := mul_le_mul_of_nonneg_left (hx_diff_pt ω)
      (by positivity : 0 ≤ 4 * (1 - γ) ^ 2 * pm.L_g ^ 2)
    linarith
  -- Substitute p_diff, errF, errG expectations and apply pointwise bucket inequality
  have hcomb_RHS : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      -(α / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 -
      (2 * pm.L_f ^ 2 / (m : ℝ)) * α * ‖P.yStarStack
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y‖ ^ 2 -
      (1 / (1 - net.lam)) * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
        Matrix.consensusBroadcast (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
      (2 * α / (m : ℝ)) * ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 +
      2 * (m : ℝ) * η ^ 2 / (pm.cBarEta m K * α) * pm.σ_f ^ 2 +
      2 * (m : ℝ) * γ ^ 2 / (pm.cBarGamma m * α) * pm.σ_g ^ 2 +
      3 * pm.cBarU m K * (m : ℝ) * η ^ 2 / α * pm.σ_f ^ 2) μ :=
    ((((((h_grad.const_mul _).sub
      ((integrable_norm_y_sub_yStar_sq net sched init hlo hμL horacle hsf hsg ht_le).congr
        (Eventually.of_forall fun ω ↦ by simp [norm_sub_rev]) |>.const_mul _)).sub
      (h_x.const_mul _)).add (h_bias.const_mul _)).add (integrable_const _)).add
      (integrable_const _)).add (integrable_const _)
  have hp_scaled : (pm.cBarU m K / (1 - net.lam)) * ∫ ω,
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p‖ ^ 2 ∂μ ≤
      (pm.cBarU m K / (1 - net.lam)) * ∫ ω, (3 * η ^ 2 * ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        24 * pm.L_K_sq K * (m : ℝ) * α ^ 2 * ‖Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2 +
        12 * pm.L_K_sq K * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 +
        48 * pm.L_K_sq K * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
        24 * pm.L_K_sq K * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
        12 * pm.L_K_sq K * β ^ 2 *
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        3 * η ^ 2 * pm.σ_f ^ 2 * (m : ℝ)) ∂μ :=
    mul_le_mul_of_nonneg_left hp_diff_int (div_nonneg hcU.le h1lam.le)
  have hef_scaled : (∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2 ∂μ) /
        (pm.cBarEta m K * α) ≤
      (∫ ω, ((1 - η) ^ 2 * ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        2 * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2 +
        4 * (1 - η) ^ 2 * pm.L_K_sq K *
          (8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
            4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
            4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2) +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 *
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) ∂μ) /
        (pm.cBarEta m K * α) :=
    div_le_div_of_nonneg_right hef_bound (by positivity)
  have heg_scaled : (∫ ω, ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2
        ∂μ) / (pm.cBarGamma m * α) ≤
      (∫ ω, ((1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) *
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        4 * (1 - γ) ^ 2 * pm.L_g ^ 2 *
          (8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
            4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
              Matrix.consensusBroadcast (Matrix.consensusMean
                (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
            4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2) +
        2 * (m : ℝ) * γ ^ 2 * pm.σ_g ^ 2 +
        8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) ∂μ) /
        (pm.cBarGamma m * α) :=
    div_le_div_of_nonneg_right heg_bound (by positivity)
  -- Express baseRHS minus p_diff term plus new p_diff bound
  have hbase_diff_eq : ∫ ω, baseRHS ω ∂μ =
      (∫ ω, (baseRHS ω - (pm.cBarU m K / (1 - net.lam)) *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p‖ ^ 2) ∂μ) +
      (pm.cBarU m K / (1 - net.lam)) * ∫ ω,
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p‖ ^ 2 ∂μ := by
    have hsplit : baseRHS = fun ω ↦
        (baseRHS ω - (pm.cBarU m K / (1 - net.lam)) *
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p‖ ^ 2) +
        (pm.cBarU m K / (1 - net.lam)) *
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p‖ ^ 2 := by
      funext ω; ring
    have hi_sub := hbaseRHS_int.sub (h_pdiff.const_mul (pm.cBarU m K / (1 - net.lam)))
    have hadd := integral_add hi_sub (h_pdiff.const_mul (pm.cBarU m K / (1 - net.lam)))
    dsimp only [Pi.sub_apply] at hadd
    conv_lhs => rw [hsplit]
    rw [hadd, integral_const_mul]
  let bigRHS (ω : AlgSample T ι Ξ Ζ K) : ℝ :=
    (baseRHS ω - (pm.cBarU m K / (1 - net.lam)) *
      ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p‖ ^ 2) +
    (pm.cBarU m K / (1 - net.lam)) * (3 * η ^ 2 * ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      24 * pm.L_K_sq K * (m : ℝ) * α ^ 2 * ‖Matrix.consensusMean
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2 +
      12 * pm.L_K_sq K * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 +
      48 * pm.L_K_sq K * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
        Matrix.consensusBroadcast (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
      24 * pm.L_K_sq K * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
        Matrix.consensusBroadcast (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
      12 * pm.L_K_sq K * β ^ 2 *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      3 * η ^ 2 * pm.σ_f ^ 2 * (m : ℝ)) +
    ((1 - η) ^ 2 * ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      2 * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2 +
      4 * (1 - η) ^ 2 * pm.L_K_sq K *
        (8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
          4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
          4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2) +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) /
      (pm.cBarEta m K * α) +
    ((1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 *
        (8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
          4 * α ^ 2 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
          4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2) +
      2 * (m : ℝ) * γ ^ 2 * pm.σ_g ^ 2 +
      8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ∑ i : ι, ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2) /
      (pm.cBarGamma m * α)
  have hbigRHS_int : Integrable bigRHS μ :=
    (((hbaseRHS_int.sub (h_pdiff.const_mul _)).add (hp_rhs_int.const_mul _)).add
      (hef_rhs_int.div_const _)).add (heg_rhs_int.div_const _)
  have hW_le_big : ∫ ω, (potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1)
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) -
      potentialW P net π_f π_g fStoch gStoch pm K ω_shift t
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)) ∂μ ≤ ∫ ω, bigRHS ω ∂μ := by
    have hi1 := hbaseRHS_int.sub (h_pdiff.const_mul (pm.cBarU m K / (1 - net.lam)))
    have hi2 := hp_rhs_int.const_mul (pm.cBarU m K / (1 - net.lam))
    have hi3 := hef_rhs_int.div_const (pm.cBarEta m K * α)
    have hi4 := heg_rhs_int.div_const (pm.cBarGamma m * α)
    have hadd1 := integral_add ((hi1.add hi2).add hi3) hi4
    have hadd2 := integral_add (hi1.add hi2) hi3
    have hadd3 := integral_add hi1 hi2
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hadd2 hadd3
    rw [hadd2, hadd3, integral_const_mul, integral_div, integral_div] at hadd1
    dsimp only [bigRHS]
    linarith
  have hbig_le_RHS : ∫ ω, bigRHS ω ∂μ ≤ ∫ ω, (-(α / 2) *
      ‖gradient P.globalUpperObj (Matrix.consensusMean
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 -
      (2 * pm.L_f ^ 2 / (m : ℝ)) * α * ‖P.yStarStack
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y‖ ^ 2 -
      (1 / (1 - net.lam)) * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
        Matrix.consensusBroadcast (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
      (2 * α / (m : ℝ)) * ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 +
      2 * (m : ℝ) * η ^ 2 / (pm.cBarEta m K * α) * pm.σ_f ^ 2 +
      2 * (m : ℝ) * γ ^ 2 / (pm.cBarGamma m * α) * pm.σ_g ^ 2 +
      3 * pm.cBarU m K * (m : ℝ) * η ^ 2 / α * pm.σ_f ^ 2) ∂μ := by
    refine integral_mono hbigRHS_int hcomb_RHS fun ω ↦ ?_
    have hpt := descent_buckets_pointwise net π_f π_g ω_shift (fStoch := fStoch) (gStoch := gStoch)
      hup hlo hμL hLf hlam hω hα_max t (diamondIter net fStoch gStoch pm.L_g K sched init ω t)
    dsimp only [bigRHS, baseRHS] at hpt ⊢
    linarith
  simp_rw [hα_eq]
  exact hW_le_big.trans hbig_le_RHS

end Step6PotentialDescent

end Papers.arxiv_2212_02376
