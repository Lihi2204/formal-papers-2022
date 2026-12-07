module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v4), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.PotentialDescent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoped Finite-Horizon Convergence Bounds (`arXiv:2212.02376v4`)

Step-7 telescoped finite-horizon averaged convergence-metric and stationarity-metric bounds
over `t = 0, ..., T - 1` for `arXiv:2212.02376v4`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.step7_convMetric_bound`: Step 7 telescoped average bound on the
  convergence metric `(1 / T) ∑_{t < T} 𝔼[𝔐_t]`.
* `Papers.arxiv_2212_02376.step7_stationaryPointMetric_bound`: Step 7 telescoped average
  bound on the stationarity metric `(1 / T) ∑_{t < T} 𝔼[stationaryPointMetric_t]`.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec5_ConvergenceAnalysis.tex:308-321` (Step 7): `step7_convMetric_bound`,
  `step7_stationaryPointMetric_bound`.

## Formalization Notes

* `Sec5_ConvergenceAnalysis.tex:312-315` (Step 7):
  (a) the printed denominator `min {4 L_f² / m, 2 / (1 - λ)}` omits `1` from the upper-level
      gradient norm coefficient `α_t / α_T ≥ 1`, repaired in `step7_convMetric_bound` as
      `min 1 (min (4 * pm.L_f ^ 2 / m) (2 / (1 - net.lam)))`;
  (b) the initial momentum variance terms `2 σ_f² / (\bar{c}_η α_{-1} α_T T)` and
      `2 σ_g² / (\bar{c}_γ α_{-1} α_T T)` omit the agent-count factor `m` from
      `𝔼[‖e_0^f‖²] ≤ m σ_f²` and `𝔼[‖e_0^g‖²] ≤ m σ_g²`, repaired in `step7_convMetric_bound`.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

section Step7Telescope

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Step-7 telescoped finite-horizon bound on the averaged convergence metric
`(1 / T) ∑_{t < T} 𝔼[𝔐_t]` (`Sec5_ConvergenceAnalysis.tex:312-315`, with `1` restored in
`min {1, 4 L_f² / m, 2 / (1 - λ)}` and `m` restored in the `t = 0` variance terms). -/
theorem step7_convMetric_bound
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (ω_shift : ℝ) (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x)
    (hlam : net.lam < 1) (hω : 2 ≤ ω_shift)
    (hα_max : alphaSeq ω_shift 0 ≤ pm.alphaMax (Fintype.card ι) K net.lam)
    {T : ℕ} (hT : 1 ≤ T) :
    let m := Fintype.card ι
    let sched := pm.theoremSchedule m K ω_shift
    let iter := diamondIter net fStoch gStoch pm.L_g K sched init
    let α_T := alphaSeq ω_shift T
    let μ := algMeasure T π_f π_g K
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y) ∂μ ≤
      (2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) / (α_T * T) +
       (4 / ((m : ℝ) * α_T * T)) *
         ∑ t ∈ Finset.range T, alphaSeq ω_shift t *
           ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
             ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ +
       (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
         4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
         6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
         (Real.log ((T : ℝ) + 1) / (α_T * T)) +
       2 * (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1) * α_T * T) +
       2 * (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1) * α_T * T)) /
      min 1 (min (4 * pm.L_f ^ 2 / (m : ℝ)) (2 / (1 - net.lam))) := by
  dsimp only
  set m := Fintype.card ι
  set sched := pm.theoremSchedule m K ω_shift
  set iter := diamondIter net fStoch gStoch pm.L_g K sched init
  set α_T := alphaSeq ω_shift T
  let μ := algMeasure T π_f π_g K
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hm_pos : 0 < m := Fintype.card_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT
  have h1lam : 0 < 1 - net.lam := sub_pos.mpr hlam
  have hαT_pos : 0 < α_T := alphaSeq_pos hω (by omega)
  have hαT_le1 : α_T ≤ 1 := alphaSeq_le_one hω (by omega)
  have hαprev_pos : 0 < alphaSeq ω_shift (-1) := alphaSeq_pos hω (by omega)
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  have hcG := pm.cBarGamma_pos hlo hμL m
  have hcU := pm.cBarU_pos hup hlo hμL hLf m K
  set cMin : ℝ := min 1 (min (4 * pm.L_f ^ 2 / (m : ℝ)) (2 / (1 - net.lam)))
  have hcMin_pos : 0 < cMin := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hW_int : ∀ t : ℕ, t ≤ T → Integrable (fun ω ↦
      potentialW P net π_f π_g fStoch gStoch pm K ω_shift t (iter ω t)) μ := fun t ht ↦
    integrable_potentialW net sched init ω_shift hup hlo hμL horacle hsf hsg ht
  have hstep : ∀ t ∈ Finset.range T,
      cMin * ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y) ∂μ ≤
      (2 / α_T) * ((∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift t (iter ω t) ∂μ) -
        (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1) (iter ω (t + 1)) ∂μ)) +
      (4 / ((m : ℝ) * α_T)) * (alphaSeq ω_shift t *
        ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ) +
      (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
        4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
        6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
        (alphaSeq ω_shift t ^ 3 / α_T) := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have ht_le : t ≤ T := Nat.le_of_lt ht
    have ht1_le : t + 1 ≤ T := ht
    have hdesc := lemma_descent_potential_function net ω_shift init hup hlo hμL hLf horacle hsf
      hsg hlam hω hα_max ht
    dsimp only at hdesc
    have hαt_pos : 0 < alphaSeq ω_shift t := alphaSeq_pos hω (by omega)
    have hαt_ge_T : α_T ≤ alphaSeq ω_shift t := alphaSeq_antitone hω (by omega) (by omega)
    have h_grad := integrable_norm_grad_globalUpperObj_sq net sched init hup hlo hμL horacle hsf
      hsg ht_le
    have h_y : Integrable (fun ω ↦ ‖P.yStarStack (iter ω t).x - (iter ω t).y‖ ^ 2) μ :=
      (integrable_norm_y_sub_yStar_sq net sched init hlo hμL horacle hsf hsg ht_le).congr
        (Eventually.of_forall fun ω ↦ by simp [iter, norm_sub_rev])
    have h_x := integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le
    have h_bias := integrable_sum_biasVec_sq net sched init hup hlo hμL horacle hsf hsg ht_le
    have h_cm := integrable_convMetric net sched init hup hlo hμL horacle hsf hsg ht_le
    have hmul := mul_le_mul_of_nonneg_left hdesc (by positivity : 0 ≤ 2 / α_T)
    -- Split LHS of hdesc
    have hW_sub : ∫ ω, (potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1)
          (iter ω (t + 1)) -
        potentialW P net π_f π_g fStoch gStoch pm K ω_shift t (iter ω t)) ∂μ =
        (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1) (iter ω (t + 1)) ∂μ) -
        (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift t (iter ω t) ∂μ) :=
      integral_sub (hW_int (t + 1) ht1_le) (hW_int t ht_le)
    -- Split RHS of hdesc
    have hRHS_eq : ∫ ω, (-(sched.α t / 2) *
          ‖gradient P.globalUpperObj (Matrix.consensusMean (iter ω t).x)‖ ^ 2 -
        (2 * pm.L_f ^ 2 / (m : ℝ)) * sched.α t * ‖P.yStarStack (iter ω t).x - (iter ω t).y‖ ^ 2 -
        (1 / (1 - net.lam)) *
          ‖(iter ω t).x - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω t).x)‖ ^ 2 +
        (2 * sched.α t / (m : ℝ)) * ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2 +
        2 * (m : ℝ) * sched.η (t + 1) ^ 2 / (pm.cBarEta m K * sched.α t) * pm.σ_f ^ 2 +
        2 * (m : ℝ) * sched.γ (t + 1) ^ 2 / (pm.cBarGamma m * sched.α t) * pm.σ_g ^ 2 +
        3 * pm.cBarU m K * (m : ℝ) * sched.η (t + 1) ^ 2 / sched.α t * pm.σ_f ^ 2) ∂μ =
        -((sched.α t / 2) * ∫ ω, ‖gradient P.globalUpperObj (Matrix.consensusMean (iter ω t).x)‖ ^ 2
            ∂μ +
          (2 * pm.L_f ^ 2 / (m : ℝ)) * sched.α t *
            ∫ ω, ‖P.yStarStack (iter ω t).x - (iter ω t).y‖ ^ 2 ∂μ +
          (1 / (1 - net.lam)) *
            ∫ ω, ‖(iter ω t).x - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω t).x)‖ ^ 2
            ∂μ) +
        (2 * sched.α t / (m : ℝ)) * ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ +
        (2 * (m : ℝ) * sched.η (t + 1) ^ 2 / (pm.cBarEta m K * sched.α t) * pm.σ_f ^ 2 +
          2 * (m : ℝ) * sched.γ (t + 1) ^ 2 / (pm.cBarGamma m * sched.α t) * pm.σ_g ^ 2 +
          3 * pm.cBarU m K * (m : ℝ) * sched.η (t + 1) ^ 2 / sched.α t * pm.σ_f ^ 2) := by
      have hi1 := h_grad.const_mul (-(sched.α t / 2))
      have hi2 := h_y.const_mul ((2 * pm.L_f ^ 2 / (m : ℝ)) * sched.α t)
      have hi3 := h_x.const_mul (1 / (1 - net.lam))
      have hi4 := h_bias.const_mul (2 * sched.α t / (m : ℝ))
      set c_noise : ℝ :=
        2 * (m : ℝ) * sched.η (t + 1) ^ 2 / (pm.cBarEta m K * sched.α t) * pm.σ_f ^ 2 +
        2 * (m : ℝ) * sched.γ (t + 1) ^ 2 / (pm.cBarGamma m * sched.α t) * pm.σ_g ^ 2 +
        3 * pm.cBarU m K * (m : ℝ) * sched.η (t + 1) ^ 2 / sched.α t * pm.σ_f ^ 2
      have heq_f : (fun ω : AlgSample T ι Ξ Ζ K ↦
          -(sched.α t / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean (iter ω t).x)‖ ^ 2 -
          (2 * pm.L_f ^ 2 / (m : ℝ)) * sched.α t * ‖P.yStarStack (iter ω t).x - (iter ω t).y‖ ^ 2 -
          (1 / (1 - net.lam)) *
            ‖(iter ω t).x - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω t).x)‖ ^ 2 +
          (2 * sched.α t / (m : ℝ)) * ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
            ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2 +
          2 * (m : ℝ) * sched.η (t + 1) ^ 2 / (pm.cBarEta m K * sched.α t) * pm.σ_f ^ 2 +
          2 * (m : ℝ) * sched.γ (t + 1) ^ 2 / (pm.cBarGamma m * sched.α t) * pm.σ_g ^ 2 +
          3 * pm.cBarU m K * (m : ℝ) * sched.η (t + 1) ^ 2 / sched.α t * pm.σ_f ^ 2) =
          fun ω ↦ ((-(sched.α t / 2) *
              ‖gradient P.globalUpperObj (Matrix.consensusMean (iter ω t).x)‖ ^ 2 -
            (2 * pm.L_f ^ 2 / (m : ℝ)) * sched.α t *
              ‖P.yStarStack (iter ω t).x - (iter ω t).y‖ ^ 2 -
            (1 / (1 - net.lam)) *
              ‖(iter ω t).x - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω t).x)‖ ^ 2) +
            (2 * sched.α t / (m : ℝ)) * ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
              ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) + c_noise := by
        funext ω; dsimp [c_noise]; ring
      have hadd1 := integral_add ((hi1.sub hi2).sub hi3 |>.add hi4) (integrable_const c_noise)
      have hadd2 := integral_add ((hi1.sub hi2).sub hi3) hi4
      have hsub1 := integral_sub (hi1.sub hi2) hi3
      have hsub2 := integral_sub hi1 hi2
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hadd2 hsub1 hsub2
      rw [heq_f, hadd1, hadd2, hsub1, hsub2, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    -- Lower-bound the 3 metric integrals by `cMin * ∫ convMetric`
    have hcm_eq : ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y) ∂μ =
        (∫ ω, ‖gradient P.globalUpperObj (Matrix.consensusMean (iter ω t).x)‖ ^ 2 ∂μ) +
        (∫ ω, ‖(iter ω t).x -
          Matrix.consensusBroadcast (Matrix.consensusMean (iter ω t).x)‖ ^ 2 ∂μ) +
        (∫ ω, ‖P.yStarStack (iter ω t).x - (iter ω t).y‖ ^ 2 ∂μ) := by
      have hadd1 := integral_add (h_grad.add h_x) h_y
      have hadd2 := integral_add h_grad h_x
      dsimp only [Pi.add_apply] at hadd1 hadd2
      simp only [DecentralizedBilevelProblem.convMetric_apply]
      dsimp only [iter]
      rw [hadd1, hadd2]
    have hc1 : cMin ≤ alphaSeq ω_shift t / α_T :=
      (min_le_left _ _).trans ((one_le_div hαT_pos).mpr hαt_ge_T)
    have hc2 : cMin ≤ (4 * pm.L_f ^ 2 / (m : ℝ)) * (alphaSeq ω_shift t / α_T) := by
      have hmin : cMin ≤ 4 * pm.L_f ^ 2 / (m : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
      calc cMin ≤ 4 * pm.L_f ^ 2 / (m : ℝ) := hmin
        _ = (4 * pm.L_f ^ 2 / (m : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (4 * pm.L_f ^ 2 / (m : ℝ)) * (alphaSeq ω_shift t / α_T) :=
            mul_le_mul_of_nonneg_left ((one_le_div hαT_pos).mpr hαt_ge_T) (by positivity)
    have hc3 : cMin ≤ 2 / ((1 - net.lam) * α_T) := by
      have hmin : cMin ≤ 2 / (1 - net.lam) := (min_le_right _ _).trans (min_le_right _ _)
      calc cMin ≤ 2 / (1 - net.lam) := hmin
        _ ≤ 2 / ((1 - net.lam) * α_T) := by
            rw [div_mul_eq_div_div]
            exact le_div_self (by positivity) hαT_pos hαT_le1
    have hi_g0 : 0 ≤ ∫ ω, ‖gradient P.globalUpperObj (Matrix.consensusMean (iter ω t).x)‖ ^ 2
        ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hi_x0 : 0 ≤ ∫ ω, ‖(iter ω t).x -
        Matrix.consensusBroadcast (Matrix.consensusMean (iter ω t).x)‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hi_y0 : 0 ≤ ∫ ω, ‖P.yStarStack (iter ω t).x - (iter ω t).y‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hcm_bound : cMin * ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y) ∂μ ≤
        (2 / α_T) * ((sched.α t / 2) *
            ∫ ω, ‖gradient P.globalUpperObj (Matrix.consensusMean (iter ω t).x)‖ ^ 2 ∂μ +
          (2 * pm.L_f ^ 2 / (m : ℝ)) * sched.α t *
            ∫ ω, ‖P.yStarStack (iter ω t).x - (iter ω t).y‖ ^ 2 ∂μ +
          (1 / (1 - net.lam)) *
            ∫ ω, ‖(iter ω t).x -
              Matrix.consensusBroadcast (Matrix.consensusMean (iter ω t).x)‖ ^ 2 ∂μ) := by
      have hid1 : (2 / α_T) * (sched.α t / 2) = alphaSeq ω_shift t / α_T := by
        rw [BilevelParams.theoremSchedule_α pm m K ω_shift t]; ring
      have hid2 : (2 / α_T) * ((2 * pm.L_f ^ 2 / (m : ℝ)) * sched.α t) =
          (4 * pm.L_f ^ 2 / (m : ℝ)) * (alphaSeq ω_shift t / α_T) := by
        rw [BilevelParams.theoremSchedule_α pm m K ω_shift t]; ring
      have hid3 : (2 / α_T) * (1 / (1 - net.lam)) = 2 / ((1 - net.lam) * α_T) := by
        rw [div_mul_div_comm, mul_one, mul_comm]
      rw [hcm_eq, mul_add, mul_add, mul_add, mul_add]
      rw [← mul_assoc (2 / α_T) (sched.α t / 2)]
      rw [← mul_assoc (2 / α_T) ((2 * pm.L_f ^ 2 / (m : ℝ)) * sched.α t)]
      rw [← mul_assoc (2 / α_T) (1 / (1 - net.lam))]
      rw [hid1, hid2, hid3]
      have b1 := mul_le_mul_of_nonneg_right hc1 hi_g0
      have b2 := mul_le_mul_of_nonneg_right hc2 hi_y0
      have b3 := mul_le_mul_of_nonneg_right hc3 hi_x0
      linarith
    have hbias_eq : (2 / α_T) * ((2 * sched.α t / (m : ℝ)) *
        ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ) =
        (4 / ((m : ℝ) * α_T)) * (alphaSeq ω_shift t *
          ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
            ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ) := by
      rw [BilevelParams.theoremSchedule_α pm m K ω_shift t]; ring
    have hnoise_eq : (2 / α_T) * (2 * (m : ℝ) * sched.η (t + 1) ^ 2 /
          (pm.cBarEta m K * sched.α t) * pm.σ_f ^ 2 +
        2 * (m : ℝ) * sched.γ (t + 1) ^ 2 / (pm.cBarGamma m * sched.α t) * pm.σ_g ^ 2 +
        3 * pm.cBarU m K * (m : ℝ) * sched.η (t + 1) ^ 2 / sched.α t * pm.σ_f ^ 2) =
        (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
          4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
          6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
          (alphaSeq ω_shift t ^ 3 / α_T) := by
      rw [BilevelParams.theoremSchedule_α pm m K ω_shift t,
        BilevelParams.theoremSchedule_η_succ pm m K ω_shift t,
        BilevelParams.theoremSchedule_γ_succ pm m K ω_shift t]
      field_simp [hαT_pos.ne', hαt_pos.ne', hcE.ne', hcG.ne']
      ring
    rw [hW_sub, hRHS_eq] at hmul
    linarith
  -- Sum over `t ∈ Finset.range T`
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htele : ∑ t ∈ Finset.range T,
      ((∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift t (iter ω t) ∂μ) -
        (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1) (iter ω (t + 1)) ∂μ)) =
      (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift 0 (iter ω 0) ∂μ) -
      (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift T (iter ω T) ∂μ) := by
    rw [← neg_sub (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift T (iter ω T) ∂μ)]
    have hsub := Finset.sum_range_sub (fun k ↦
      ∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift k (iter ω k) ∂μ) T
    have hneg : ∑ t ∈ Finset.range T,
        ((∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift t (iter ω t) ∂μ) -
          (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1)
            (iter ω (t + 1)) ∂μ)) =
        -(∑ t ∈ Finset.range T,
          ((∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift (t + 1)
              (iter ω (t + 1)) ∂μ) -
            (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift t (iter ω t) ∂μ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hneg, hsub]
  -- Lower bound `∫ W_T ≥ l_star`
  have hWT_ge : l_star ≤
      ∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift T (iter ω T) ∂μ := by
    have hpt : ∀ ω : AlgSample T ι Ξ Ζ K,
        l_star ≤ potentialW P net π_f π_g fStoch gStoch pm K ω_shift T (iter ω T) := fun ω ↦ by
      simp only [potentialW_apply, potentialBase_apply]
      have h0 := hlow (Matrix.consensusMean (iter ω T).x)
      have hcY := (pm.cBarY_pos hlo hLf hm_pos).le
      have hcX : 0 ≤ cBarX net.lam (alphaSeq ω_shift T) := by rw [cBarX_apply]; positivity
      have h1 : 0 ≤ pm.cBarY m * ‖(iter ω T).y - P.yStarStack (iter ω T).x‖ ^ 2 :=
        mul_nonneg hcY (sq_nonneg _)
      have h2 : 0 ≤ cBarX net.lam (alphaSeq ω_shift T) *
          ‖(iter ω T).x - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω T).x)‖ ^ 2 :=
        mul_nonneg hcX (sq_nonneg _)
      have h3 : 0 ≤ pm.cBarU m K *
          ‖(iter ω T).u - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω T).u)‖ ^ 2 :=
        mul_nonneg hcU.le (sq_nonneg _)
      have hα_T_prev : 0 < alphaSeq ω_shift ((T : ℤ) - 1) := alphaSeq_pos hω (by omega)
      have h4 : 0 ≤ ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω T)‖ ^ 2 /
          (pm.cBarEta m K * alphaSeq ω_shift ((T : ℤ) - 1)) := by positivity
      have h5 : 0 ≤ ‖errG P (iter ω T)‖ ^ 2 /
          (pm.cBarGamma m * alphaSeq ω_shift ((T : ℤ) - 1)) := by positivity
      linarith
    calc l_star = ∫ _ω, l_star ∂μ := by simp [integral_const]
      _ ≤ _ := integral_mono (integrable_const l_star) (hW_int T le_rfl) hpt
  -- Upper bound `∫ W_0`
  have hW0_le : ∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift 0 (iter ω 0) ∂μ ≤
      (∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) +
        (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1)) +
        (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1)) := by
    have hpb0 := integrable_potentialBase net sched init ω_shift hup hlo hμL horacle hsf hsg
      (Nat.zero_le T)
    have hef0 := integrable_norm_errF_sq net sched init hup hlo hμL horacle hsf hsg (Nat.zero_le T)
    have heg0 := integrable_norm_errG_sq net sched init hlo hμL horacle hsf hsg (Nat.zero_le T)
    have hsplit0 : ∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift 0 (iter ω 0) ∂μ =
        (∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) +
        (∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2 ∂μ) /
          (pm.cBarEta m K * alphaSeq ω_shift (-1)) +
        (∫ ω, ‖errG P (iter ω 0)‖ ^ 2 ∂μ) /
          (pm.cBarGamma m * alphaSeq ω_shift (-1)) := by
      have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
          potentialW P net π_f π_g fStoch gStoch pm K ω_shift 0 (iter ω 0)) =
          fun ω ↦ potentialBase P net pm K ω_shift 0 (iter ω 0) +
            ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2 /
              (pm.cBarEta m K * alphaSeq ω_shift (-1)) +
            ‖errG P (iter ω 0)‖ ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1)) := by
        funext ω; simp [potentialW_apply, m]
      have hadd1 := integral_add
        (hpb0.add (hef0.div_const (pm.cBarEta m K * alphaSeq ω_shift (-1))))
        (heg0.div_const (pm.cBarGamma m * alphaSeq ω_shift (-1)))
      have hadd2 := integral_add hpb0 (hef0.div_const (pm.cBarEta m K * alphaSeq ω_shift (-1)))
      dsimp only [Pi.add_apply] at hadd1 hadd2
      dsimp only [iter] at heq ⊢
      rw [heq, hadd1, hadd2, integral_div, integral_div]
    have hbF0 := integral_norm_errF_zero_sq_le net sched init horacle hsg
      (BilevelParams.theoremSchedule_η_zero pm m K ω_shift) T
    have hbG0 := integral_norm_errG_zero_sq_le net sched init horacle hsg
      (BilevelParams.theoremSchedule_γ_zero pm m K ω_shift) T
    have h1 := div_le_div_of_nonneg_right hbF0
      (by positivity : 0 ≤ pm.cBarEta m K * alphaSeq ω_shift (-1))
    have h2 := div_le_div_of_nonneg_right hbG0
      (by positivity : 0 ≤ pm.cBarGamma m * alphaSeq ω_shift (-1))
    linarith
  -- Bound the cubic sum via `sum_alphaSeq_cube_le`
  have hsum_cub : ∑ t ∈ Finset.range T, alphaSeq ω_shift t ^ 3 / α_T ≤
      Real.log ((T : ℝ) + 1) / α_T := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (sum_alphaSeq_cube_le hω T) hαT_pos.le
  have hnoise_nonneg : 0 ≤ 4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
      4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
      6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 := by
    have hcEta := (pm.cEta_pos hup hlo hμL hLf hm_pos K).le
    have hcGam := (pm.cGamma_pos hup hlo hμL hLf hm_pos K).le
    positivity
  have hnoise_sum := mul_le_mul_of_nonneg_left hsum_cub hnoise_nonneg
  have htot_sum : cMin * ∑ t ∈ Finset.range T,
        ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y) ∂μ ≤
      2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) / α_T +
      (4 / ((m : ℝ) * α_T)) *
        ∑ t ∈ Finset.range T, alphaSeq ω_shift t *
          ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
            ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ +
      (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
        4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
        6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
        (Real.log ((T : ℝ) + 1) / α_T) +
      2 * (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1) * α_T) +
      2 * (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1) * α_T) := by
    rw [htele] at hsum
    have h2W : (2 / α_T) * ((∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift 0
          (iter ω 0) ∂μ) -
        (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift T (iter ω T) ∂μ)) ≤
        2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) / α_T +
        2 * (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1) * α_T) +
        2 * (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1) * α_T) := by
      have hid : (2 / α_T) * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) +
          (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1)) +
          (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1)) - l_star) =
          2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) / α_T +
          2 * (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1) * α_T) +
          2 * (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1) * α_T) := by
        field_simp [hαT_pos.ne', hcE.ne', hcG.ne', hαprev_pos.ne']; ring
      calc (2 / α_T) * ((∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift 0
              (iter ω 0) ∂μ) -
            (∫ ω, potentialW P net π_f π_g fStoch gStoch pm K ω_shift T (iter ω T) ∂μ))
          ≤ (2 / α_T) * (((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) +
              (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1)) +
              (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1))) - l_star) := by
            gcongr
        _ = _ := hid
    linarith
  have hdivT := mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hT_pos.le)
  have hdiv_cMin := div_le_div_of_nonneg_right hdivT hcMin_pos.le
  have hlhs_eq : (T : ℝ)⁻¹ * (cMin * ∑ t ∈ Finset.range T,
      ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y) ∂μ) / cMin =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y) ∂μ := by
    field_simp [hcMin_pos.ne']
  have hrhs_eq : (T : ℝ)⁻¹ * (2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) -
        l_star) / α_T +
      (4 / ((m : ℝ) * α_T)) *
        ∑ t ∈ Finset.range T, alphaSeq ω_shift t *
          ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
            ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ +
      (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
        4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
        6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
        (Real.log ((T : ℝ) + 1) / α_T) +
      2 * (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1) * α_T) +
      2 * (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1) * α_T)) / cMin =
      (2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) / (α_T * T) +
       (4 / ((m : ℝ) * α_T * T)) *
         ∑ t ∈ Finset.range T, alphaSeq ω_shift t *
           ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
             ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ +
       (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
         4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
         6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
         (Real.log ((T : ℝ) + 1) / (α_T * T)) +
       2 * (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1) * α_T * T) +
       2 * (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1) * α_T * T)) / cMin := by
    field_simp [hT_pos.ne', hαT_pos.ne', hcMin_pos.ne', hmR.ne', hcE.ne', hcG.ne', hαprev_pos.ne']
  rw [← hlhs_eq]
  exact hdiv_cMin.trans_eq hrhs_eq

/-- Step-7 telescoped finite-horizon bound on the averaged stationarity metric
`(1 / T) ∑_{t < T} 𝔼[stationaryPointMetric_t]` (`Sec5_ConvergenceAnalysis.tex:312-315` paired
with Definition 1). -/
theorem step7_stationaryPointMetric_bound
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (ω_shift : ℝ) (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x)
    (hlam : net.lam < 1) (hω : 2 ≤ ω_shift)
    (hα_max : alphaSeq ω_shift 0 ≤ pm.alphaMax (Fintype.card ι) K net.lam)
    {T : ℕ} (hT : 1 ≤ T) :
    let m := Fintype.card ι
    let sched := pm.theoremSchedule m K ω_shift
    let iter := diamondIter net fStoch gStoch pm.L_g K sched init
    let α_T := alphaSeq ω_shift T
    let μ := algMeasure T π_f π_g K
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, P.stationaryPointMetric ((iter ω t).x) ((iter ω t).y) ∂μ ≤
      (2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) / (α_T * T) +
       (4 / ((m : ℝ) * α_T * T)) *
         ∑ t ∈ Finset.range T, alphaSeq ω_shift t *
           ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
             ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ +
       (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
         4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
         6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
         (Real.log ((T : ℝ) + 1) / (α_T * T)) +
       2 * (m : ℝ) * pm.σ_f ^ 2 / (pm.cBarEta m K * alphaSeq ω_shift (-1) * α_T * T) +
       2 * (m : ℝ) * pm.σ_g ^ 2 / (pm.cBarGamma m * alphaSeq ω_shift (-1) * α_T * T)) /
      min 1 (min (4 * pm.L_f ^ 2 / (m : ℝ)) (2 / (1 - net.lam))) := by
  dsimp only
  set m := Fintype.card ι
  set sched := pm.theoremSchedule m K ω_shift
  set iter := diamondIter net fStoch gStoch pm.L_g K sched init
  let μ := algMeasure T π_f π_g K
  have hT0 : (0 : ℝ) ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
  have hsum_le : ∑ t ∈ Finset.range T,
        ∫ ω, P.stationaryPointMetric ((iter ω t).x) ((iter ω t).y) ∂μ ≤
      ∑ t ∈ Finset.range T, ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y) ∂μ := by
    refine Finset.sum_le_sum fun t ht_mem ↦ ?_
    have ht_le : t ≤ T := Nat.le_of_lt (Finset.mem_range.mp ht_mem)
    exact integral_mono
      (integrable_stationaryPointMetric net sched init hup hlo hμL horacle hsf hsg ht_le)
      (integrable_convMetric net sched init hup hlo hμL horacle hsf hsg ht_le)
      (fun ω ↦ P.stationaryPointMetric_le_convMetric ((iter ω t).x) ((iter ω t).y))
  exact (mul_le_mul_of_nonneg_left hsum_le hT0).trans
    (step7_convMetric_bound net ω_shift init l_star hup hlo hμL hLf horacle hsf hsg hlow hlam hω
      hα_max hT)

end Step7Telescope

end Papers.arxiv_2212_02376
