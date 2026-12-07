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

public import Papers.arxiv_2212_02376.RateSchedule

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic `Õ(T^{-2/3})` Convergence Rate of DIAMOND (Theorem 1, `arXiv:2212.02376v4`)

Main convergence rate bounds (`Õ(T^{-2/3})` up to polylogarithmic factors `(log T + 1)^4`) for
`DIAMOND` under the horizon-dependent schedule of `RateSchedule.lean`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_02376.theorem1CMin`, `Papers.arxiv_2212_02376.initPotentialGap`,
  `Papers.arxiv_2212_02376.theorem1TotalCoeff`, `Papers.arxiv_2212_02376.theorem1Sched`,
  `Papers.arxiv_2212_02376.theorem1Iter`: Theorem 1 schedule, trajectory, denominator,
  initial potential gap, and unified `Õ(T^{-2/3})` prefactor.
* `Papers.arxiv_2212_02376.theorem1_convMetric`: Theorem 1 convergence-metric bound in terms of
  `𝔼[𝔅_0] - l*`, `σ_f²`, and `σ_g²`.
* `Papers.arxiv_2212_02376.theorem1_convMetric_explicit`: initialization-expanded Theorem 1
  bound separating `ω^{1/3}` consensus weighting and `σ_f²` variance.
* `Papers.arxiv_2212_02376.theorem1_tilde_O`,
  `Papers.arxiv_2212_02376.theorem1_stationaryPointMetric`: headline `Õ(T^{-2/3})` bounds on
  `(1 / T) ∑_{t < T} 𝔼[𝔐_t]` and `(1 / T) ∑_{t < T} 𝔼[stationaryPointMetric_t]`.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec5_ConvergenceAnalysis.tex:139-163,308-321` (Theorem 1):
  `theorem1CMin`, `theorem1Sched`, `theorem1Iter`, `initPotentialGap`, `theorem1TotalCoeff`,
  `theorem1_convMetric`, `theorem1_convMetric_explicit`, `theorem1_tilde_O`,
  `theorem1_stationaryPointMetric`.

## Formalization Notes

* `Sec5_ConvergenceAnalysis.tex:159-161`: taking `K = Θ(log T)` causes
  `L_K² = Θ((log T)³)` and `ω^{1/3} = Ω(α_max⁻¹) = Ω((log T)³)`, so the `σ_f²`, `σ_g²`, and
  initial consensus terms scale with `(log T + 1)^4` and `(log T + 1)^3` rather than literal
  `log T`, while preserving the `Õ(T^{-2/3})` asymptotic convergence rate.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set
open scoped InnerProductSpace Matrix Papers.arxiv_2212_02376

namespace Papers.arxiv_2212_02376

section Theorem1

/-- Denominator constant `c_min = min {1, 4 L_f² / m, 2 / (1 - λ)}` from Step 7 of Theorem 1. -/
noncomputable def theorem1CMin (pm : BilevelParams) (m : ℕ) (lam : ℝ) : ℝ :=
  min 1 (min (4 * pm.L_f ^ 2 / (m : ℝ)) (2 / (1 - lam)))

theorem theorem1CMin_def (pm : BilevelParams) (m : ℕ) (lam : ℝ) :
    theorem1CMin pm m lam = min 1 (min (4 * pm.L_f ^ 2 / (m : ℝ)) (2 / (1 - lam))) :=
  by rfl

theorem theorem1CMin_pos (pm : BilevelParams) (hLf : 0 < pm.L_f)
    {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : lam < 1) :
    0 < theorem1CMin pm m lam := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam
  rw [theorem1CMin_def pm m lam]
  exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))

/-- Theorem 1 horizon-dependent schedule `pm.theoremSchedule m K ω` with `K = theoremK pm T` and
`ω = omegaShift (pm.alphaMax m 1 lam) K`. -/
noncomputable def theorem1Sched (pm : BilevelParams) (m T : ℕ) (lam : ℝ) : DiamondSchedule :=
  pm.theoremSchedule m (theoremK pm T) (omegaShift (pm.alphaMax m 1 lam) (theoremK pm T))

theorem theorem1Sched_def (pm : BilevelParams) (m T : ℕ) (lam : ℝ) :
    theorem1Sched pm m T lam =
      pm.theoremSchedule m (theoremK pm T)
        (omegaShift (pm.alphaMax m 1 lam) (theoremK pm T)) :=
  by rfl

section GapDefs

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `K`-independent initial gap `l(x̄_0) - l* + \bar{c}_y ‖y_0 - y*(x_0)‖²` plus the surrogate
hypergradient and bias initialization terms. -/
noncomputable def initPotentialGap (P : DecentralizedBilevelProblem ι E F)
    (pm : BilevelParams) (init : DiamondInit ι E F) (l_star : ℝ) : ℝ :=
  let m := Fintype.card ι
  P.globalUpperObj (Matrix.consensusMean init.x0) - l_star +
    pm.cBarY m * ‖init.y0 - P.yStarStack init.x0‖ ^ 2 +
    3 * pm.cBarU m 1 *
      (∑ i : ι, ‖surrogateHypergrad (P.f i) (P.g i) (init.x0 i) (init.y0 i)‖ ^ 2 +
        (m : ℝ) * (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2)

theorem initPotentialGap_def (P : DecentralizedBilevelProblem ι E F)
    (pm : BilevelParams) (init : DiamondInit ι E F) (l_star : ℝ) :
    initPotentialGap P pm init l_star =
      let m := Fintype.card ι
      P.globalUpperObj (Matrix.consensusMean init.x0) - l_star +
        pm.cBarY m * ‖init.y0 - P.yStarStack init.x0‖ ^ 2 +
        3 * pm.cBarU m 1 *
          (∑ i : ι, ‖surrogateHypergrad (P.f i) (P.g i) (init.x0 i) (init.y0 i)‖ ^ 2 +
            (m : ℝ) * (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2) := by
  rfl

theorem initPotentialGap_nonneg [Nonempty ι] (P : DecentralizedBilevelProblem ι E F)
    {pm : BilevelParams} (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (init : DiamondInit ι E F)
    {l_star : ℝ} (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) :
    0 ≤ initPotentialGap P pm init l_star := by
  have hcY := (pm.cBarY_pos hlo hLf (Fintype.card_pos (α := ι))).le
  have hcU := (pm.cBarU_pos hup hlo hμL hLf (Fintype.card ι) 1).le
  have h0 : 0 ≤ P.globalUpperObj (Matrix.consensusMean init.x0) - l_star :=
    sub_nonneg.mpr (hlow _)
  rw [initPotentialGap_def]
  dsimp only
  positivity

end GapDefs

section IterDef

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Theorem 1 iterate trajectory `diamondIter` under the horizon-dependent `(K, ω)` schedule
`theorem1Sched pm (card ι) T net.lam`. -/
noncomputable def theorem1Iter
    (net : ConsensusNetwork ι) (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (pm : BilevelParams) (init : DiamondInit ι E F) (T : ℕ) :
    AlgSample T ι Ξ Ζ (theoremK pm T) → ℕ → DiamondState ι E F :=
  diamondIter net fStoch gStoch pm.L_g (theoremK pm T)
    (theorem1Sched pm (Fintype.card ι) T net.lam) init

theorem theorem1Iter_def
    (net : ConsensusNetwork ι) (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (pm : BilevelParams) (init : DiamondInit ι E F) (T : ℕ) :
    theorem1Iter net fStoch gStoch pm init T =
      diamondIter net fStoch gStoch pm.L_g (theoremK pm T)
        (theorem1Sched pm (Fintype.card ι) T net.lam) init :=
  by rfl

end IterDef

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Unified `Õ(T^{-2/3})` constant multiplying `(log T + 1)^4 / T^{2/3}` in Theorem 1. -/
noncomputable def theorem1TotalCoeff (P : DecentralizedBilevelProblem ι E F)
    (net : ConsensusNetwork ι) (pm : BilevelParams) (init : DiamondInit ι E F)
    (l_star : ℝ) : ℝ :=
  let m := Fintype.card ι
  let α_max1 := pm.alphaMax m 1 net.lam
  let M_ω := max 2 (1 / α_max1)
  let C_α := 729 * M_ω * pm.kLogFactor ^ 3 + 1
  (2 * C_α * initPotentialGap P pm init l_star +
    4 * C_α +
    2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
      ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
    (6 * pm.cBarU m 1 * (m : ℝ) * C_α +
      5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α +
      (2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) * pm.σ_f ^ 2 +
    (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
      (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) * pm.σ_g ^ 2) /
    theorem1CMin pm m net.lam

theorem theorem1TotalCoeff_def (P : DecentralizedBilevelProblem ι E F)
    (net : ConsensusNetwork ι) (pm : BilevelParams) (init : DiamondInit ι E F)
    (l_star : ℝ) :
    theorem1TotalCoeff P net pm init l_star =
      let m := Fintype.card ι
      let α_max1 := pm.alphaMax m 1 net.lam
      let M_ω := max 2 (1 / α_max1)
      let C_α := 729 * M_ω * pm.kLogFactor ^ 3 + 1
      (2 * C_α * initPotentialGap P pm init l_star +
        4 * C_α +
        2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
        (6 * pm.cBarU m 1 * (m : ℝ) * C_α +
          5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α +
          (2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) * pm.σ_f ^ 2 +
        (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) * pm.σ_g ^ 2) /
        theorem1CMin pm m net.lam := by
  rfl

variable [Nonempty ι]

theorem theorem1TotalCoeff_nonneg {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι) {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (hlam : net.lam < 1)
    (init : DiamondInit ι E F) {l_star : ℝ} (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) :
    0 ≤ theorem1TotalCoeff P net pm init l_star := by
  have hm := Fintype.card_pos (α := ι)
  have h1lam : 0 < 1 - net.lam := sub_pos.mpr hlam
  have hα1 := pm.alphaMax_pos hup hlo hμL hLf hm 1 hlam
  have hcK := (pm.kLogFactor_pos hlo.μ_g_pos hlo.L_g_nonneg).le
  have hcU := (pm.cBarU_pos hup hlo hμL hLf (Fintype.card ι) 1).le
  have hcE1 := (pm.cBarEta_pos hup hlo hμL hLf (Fintype.card ι) 1).le
  have hcG := (pm.cBarGamma_pos hlo hμL (Fintype.card ι)).le
  have hcMin := (theorem1CMin_pos pm hLf hm hlam).le
  have hgap := initPotentialGap_nonneg P hup hlo hμL hLf init hlow
  rw [theorem1TotalCoeff_def]
  dsimp only
  positivity

/-- **Theorem 1** (`Sec5_ConvergenceAnalysis.tex:139-163,308-321`): finite-horizon convergence
rate of `DIAMOND` in terms of `𝔼[𝔅_0] - l*`, `σ_f²`, and `σ_g²` with `K = theoremK pm T` and
`ω = omegaShift (pm.alphaMax m 1 net.lam) K`. -/
theorem theorem1_convMetric
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    {T : ℕ} (hT : 1 ≤ T)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1) :
    let m := Fintype.card ι
    let K := theoremK pm T
    let ω_shift := omegaShift (pm.alphaMax m 1 net.lam) K
    let sched := pm.theoremSchedule m K ω_shift
    let iter := diamondIter net fStoch gStoch pm.L_g K sched init
    let μ := algMeasure T π_f π_g K
    let α_max1 := pm.alphaMax m 1 net.lam
    let M_ω := max 2 (1 / α_max1)
    let C_α := 729 * M_ω * pm.kLogFactor ^ 3 + 1
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y) ∂μ ≤
      (2 * C_α * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) +
        4 * C_α / (T : ℝ) +
        (5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α +
          (2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 +
        (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 3 * pm.σ_g ^ 2) /
        (theorem1CMin pm m net.lam * (T : ℝ) ^ (2 / 3 : ℝ)) := by
  dsimp only
  set m := Fintype.card ι
  set K := theoremK pm T
  set α_max1 := pm.alphaMax m 1 net.lam
  set ω_shift := omegaShift α_max1 K
  set sched := pm.theoremSchedule m K ω_shift
  set iter := diamondIter net fStoch gStoch pm.L_g K sched init
  let μ := algMeasure T π_f π_g K
  set M_ω := max 2 (1 / α_max1)
  set C_α := 729 * M_ω * pm.kLogFactor ^ 3 + 1
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hm_pos : 0 < m := Fintype.card_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have h1lam : 0 < 1 - net.lam := sub_pos.mpr hlam
  have hα1 : 0 < α_max1 := pm.alphaMax_pos hup hlo hμL hLf hm_pos 1 hlam
  have hLK1 : 0 < pm.L_K_sq 1 := pm.L_K_sq_pos hup hlo hμL hLf 1
  have hω : 2 ≤ ω_shift := omegaShift_ge_two α_max1 K
  have hα_max : alphaSeq ω_shift 0 ≤ pm.alphaMax m K net.lam :=
    alphaSeq_omegaShift_zero_le_alphaMax hup hlo hμL hLf hm_pos K hlam
  have hstep7 := step7_convMetric_bound net ω_shift init l_star hup hlo hμL hLf horacle hsf hsg
    hlow hlam hω hα_max hT
  dsimp only at hstep7
  have hcMin : 0 < theorem1CMin pm m net.lam := theorem1CMin_pos pm hLf hm_pos hlam
  have hM0 : 0 ≤ M_ω := by positivity
  have hcK_pos : 0 < pm.kLogFactor := pm.kLogFactor_pos hlo.μ_g_pos hlo.L_g_nonneg
  have hCα_pos : 0 < C_α := by positivity
  have hlog0 : 0 ≤ Real.log (T : ℝ) + 1 := by linarith [Real.log_nonneg hT1]
  have hinv_T := one_div_alphaSeq_T_mul_T_le pm hα1 hlo.μ_g_pos hlo.L_g_nonneg hlo.C_gxy_pos
    hup.C_fy_nonneg hT
  dsimp only at hinv_T
  have hinv_prev := one_div_alphaSeq_neg_one_alphaSeq_T_mul_T_le pm hα1 hlo.μ_g_pos
    hlo.L_g_nonneg hlo.C_gxy_pos hup.C_fy_nonneg hT
  dsimp only at hinv_prev
  have hK_le : (K : ℝ) ≤ pm.kLogFactor * (Real.log (T : ℝ) + 1) :=
    theoremK_le pm hlo.μ_g_pos hlo.L_g_nonneg hlo.C_gxy_pos hup.C_fy_nonneg hT
  -- 1. Potential gap term
  have hpot_nonneg : 0 ≤ (∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star := by
    have hpb0 := integrable_potentialBase net sched init ω_shift hup hlo hμL horacle hsf hsg
      (Nat.zero_le T)
    have hpt : ∀ ω : AlgSample T ι Ξ Ζ K,
        l_star ≤ potentialBase P net pm K ω_shift 0 (iter ω 0) := fun ω ↦ by
      rw [potentialBase_apply, Nat.cast_zero]
      have h0 := hlow (Matrix.consensusMean (iter ω 0).x)
      have hcY := (pm.cBarY_pos hlo hLf hm_pos).le
      have hcX : 0 ≤ cBarX net.lam (alphaSeq ω_shift 0) := by
        have hα0 := (alphaSeq_pos hω (by omega : (-1 : ℤ) ≤ 0)).le
        rw [cBarX_apply]
        positivity
      have hcU := (pm.cBarU_pos hup hlo hμL hLf m K).le
      dsimp only [m] at hcY hcU
      linarith [mul_nonneg hcY (sq_nonneg ‖(iter ω 0).y - P.yStarStack (iter ω 0).x‖),
        mul_nonneg hcX (sq_nonneg
          ‖(iter ω 0).x - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω 0).x)‖),
        mul_nonneg hcU (sq_nonneg
          ‖(iter ω 0).u - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω 0).u)‖)]
    have hint : l_star ≤ ∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ := by
      calc l_star = ∫ _ω, l_star ∂μ := by simp [integral_const]
        _ ≤ _ := integral_mono (integrable_const l_star) hpb0 hpt
    linarith
  have hterm1 :
      2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) /
        (alphaSeq ω_shift T * (T : ℝ)) ≤
      2 * C_α * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) /
        (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [div_eq_mul_one_div, mul_comm (2 * C_α) _, mul_div_assoc]
    calc 2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) *
          (1 / (alphaSeq ω_shift T * (T : ℝ)))
        ≤ 2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) *
            (C_α / (T : ℝ) ^ (2 / 3 : ℝ)) := by
          gcongr
      _ = ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) *
            (2 * C_α / (T : ℝ) ^ (2 / 3 : ℝ)) := by ring
  -- 2. Bias term
  have hterm2 :
      (4 / ((m : ℝ) * alphaSeq ω_shift T * (T : ℝ))) *
          ∑ t ∈ Finset.range T, alphaSeq ω_shift t *
            ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
              ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ ≤
        (4 * C_α / (T : ℝ)) / (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hpt_bias : ∀ (t : ℕ) (ω : AlgSample T ι Ξ Ζ K),
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2 ≤ (m : ℝ) / (T : ℝ) ^ 2 := fun t ω ↦ by
      have hbi : ∀ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2 ≤ (1 / (T : ℝ)) ^ 2 := fun i ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_biasVec_le_inv_T hT hup hlo hμL.le horacle (theoremK_ge_log pm T) i _ _) 2
      calc ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
            ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2
          ≤ ∑ _i : ι, (1 / (T : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hbi i
        _ = (m : ℝ) / (T : ℝ) ^ 2 := by simp [m, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
    have hsum_bias : ∑ t ∈ Finset.range T, alphaSeq ω_shift t *
          ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
            ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ ≤
        (m : ℝ) / (T : ℝ) := by
      have hterm : ∀ t ∈ Finset.range T, alphaSeq ω_shift t *
            ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
              ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ ≤
          (m : ℝ) / (T : ℝ) ^ 2 := fun t ht_mem ↦ by
        have ht_le : t ≤ T := Nat.le_of_lt (Finset.mem_range.mp ht_mem)
        have hαt_nn : 0 ≤ alphaSeq ω_shift t := (alphaSeq_pos hω (by omega)).le
        have hαt_le1 : alphaSeq ω_shift t ≤ 1 := alphaSeq_le_one hω (by omega)
        have hint_le : ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
              ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ ≤ (m : ℝ) / (T : ℝ) ^ 2 := by
          have hb_int := integrable_finsetSum Finset.univ fun i _ ↦
            integrable_norm_biasVec_sq net sched init hup hlo hμL horacle hsf hsg ht_le i
          calc ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
                ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ
              ≤ ∫ _ω, ((m : ℝ) / (T : ℝ) ^ 2) ∂μ :=
                integral_mono hb_int (integrable_const _) (hpt_bias t)
            _ = (m : ℝ) / (T : ℝ) ^ 2 := by simp [integral_const]
        have hint_nn : 0 ≤ ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
            ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ :=
          integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        calc alphaSeq ω_shift t * ∫ ω, _ ∂μ ≤ 1 * ((m : ℝ) / (T : ℝ) ^ 2) :=
              mul_le_mul hαt_le1 hint_le hint_nn zero_le_one
          _ = (m : ℝ) / (T : ℝ) ^ 2 := one_mul _
      calc ∑ t ∈ Finset.range T, _ ≤ ∑ _t ∈ Finset.range T, ((m : ℝ) / (T : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = (T : ℝ) * ((m : ℝ) / (T : ℝ) ^ 2) := by simp [nsmul_eq_mul]
        _ = (m : ℝ) / (T : ℝ) := by field_simp [hT0.ne']
    have hαT := alphaSeq_pos hω (by omega : (-1 : ℤ) ≤ T)
    calc (4 / ((m : ℝ) * alphaSeq ω_shift T * (T : ℝ))) * ∑ t ∈ Finset.range T, _
        ≤ (4 / ((m : ℝ) * alphaSeq ω_shift T * (T : ℝ))) * ((m : ℝ) / (T : ℝ)) := by
          gcongr
      _ = (4 / (T : ℝ)) * (1 / (alphaSeq ω_shift T * (T : ℝ))) := by
          field_simp [hmR.ne', hαT.ne', hT0.ne']
      _ ≤ (4 / (T : ℝ)) * (C_α / (T : ℝ) ^ (2 / 3 : ℝ)) := by gcongr
      _ = (4 * C_α / (T : ℝ)) / (T : ℝ) ^ (2 / 3 : ℝ) := by ring
  -- 3. Logarithmic σ_f² and σ_g² terms
  have hcEta_pos : 0 < pm.cEta m 1 := pm.cEta_pos hup hlo hμL hLf hm_pos 1
  have hcEtaK_pos : 0 < pm.cEta m K := pm.cEta_pos hup hlo hμL hLf hm_pos K
  have hcE1_pos : 0 < pm.cBarEta m 1 := pm.cBarEta_pos hup hlo hμL hLf m 1
  have hcEK_pos : 0 < pm.cBarEta m K := pm.cBarEta_pos hup hlo hμL hLf m K
  have hcG_pos : 0 < pm.cBarGamma m := pm.cBarGamma_pos hlo hμL m
  have hcGam1_pos : 0 < pm.cGamma m 1 := pm.cGamma_pos hup hlo hμL hLf hm_pos 1
  have hlog_nat : Real.log ((T : ℝ) + 1) ≤ Real.log (T : ℝ) + 1 := log_add_one_nat_le hT
  have hlog_nat_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_nonneg (by linarith)
  have hαT := alphaSeq_pos hω (by omega : (-1 : ℤ) ≤ T)
  have hαp : 0 < alphaSeq ω_shift (-1) := alphaSeq_pos hω (by omega)
  have hlog_ratio : Real.log ((T : ℝ) + 1) / (alphaSeq ω_shift T * (T : ℝ)) ≤
      C_α * (Real.log (T : ℝ) + 1) / (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [div_eq_mul_one_div]
    calc Real.log ((T : ℝ) + 1) * (1 / (alphaSeq ω_shift T * (T : ℝ)))
        ≤ (Real.log (T : ℝ) + 1) * (C_α / (T : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul hlog_nat hinv_T (by positivity) hlog0
      _ = C_α * (Real.log (T : ℝ) + 1) / (T : ℝ) ^ (2 / 3 : ℝ) := by ring
  have hlog_pow13 : Real.log (T : ℝ) + 1 ≤ (Real.log (T : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith [Real.log_nonneg hT1]) (by norm_num)
  have hsigf_log :
      (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
          6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
          (Real.log ((T : ℝ) + 1) / (alphaSeq ω_shift T * (T : ℝ))) ≤
        (5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 / (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hcoeff : 4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
          6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 ≤
        5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * (K : ℝ) ^ 3 * pm.σ_f ^ 2 := by
      have h6 := pm.six_cBarU_cEta_sq_le hlo.μ_g_pos hμL hLK1 m K
      have hsq := pm.cEta_sq_div_cBarEta_le hlo.μ_g_pos hμL hLf hLK1 hm_pos K
      have hid1 : 4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
            6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 =
          (4 * (pm.cEta m K ^ 2 / pm.cBarEta m K) + 6 * pm.cBarU m K * pm.cEta m K ^ 2) *
            (m : ℝ) * pm.σ_f ^ 2 := by ring
      rw [hid1]
      calc (4 * (pm.cEta m K ^ 2 / pm.cBarEta m K) + 6 * pm.cBarU m K * pm.cEta m K ^ 2) *
            (m : ℝ) * pm.σ_f ^ 2
          ≤ (4 * (pm.cEta m K ^ 2 / pm.cBarEta m K) + (pm.cEta m K ^ 2 / pm.cBarEta m K)) *
              (m : ℝ) * pm.σ_f ^ 2 := by gcongr
        _ = 5 * (pm.cEta m K ^ 2 / pm.cBarEta m K) * (m : ℝ) * pm.σ_f ^ 2 := by ring
        _ ≤ 5 * ((pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (K : ℝ) ^ 3) * (m : ℝ) * pm.σ_f ^ 2 := by
            gcongr
        _ = 5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * (K : ℝ) ^ 3 * pm.σ_f ^ 2 := by ring
    have hcoeff_le : 5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * (K : ℝ) ^ 3 * pm.σ_f ^ 2 ≤
        5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) *
          (pm.kLogFactor * (Real.log (T : ℝ) + 1)) ^ 3 * pm.σ_f ^ 2 := by
      gcongr
    calc (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
            6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
          (Real.log ((T : ℝ) + 1) / (alphaSeq ω_shift T * (T : ℝ)))
        ≤ (5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) *
            (pm.kLogFactor * (Real.log (T : ℝ) + 1)) ^ 3 * pm.σ_f ^ 2) *
            (C_α * (Real.log (T : ℝ) + 1) / (T : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul (hcoeff.trans hcoeff_le) hlog_ratio (by positivity) (by positivity)
      _ = _ := by ring
  have hsigg_log :
      (4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m) *
          (Real.log ((T : ℝ) + 1) / (alphaSeq ω_shift T * (T : ℝ))) ≤
        (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α) *
          (Real.log (T : ℝ) + 1) ^ 3 * pm.σ_g ^ 2 / (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [pm.cGamma_eq_one hlo.μ_g_pos hμL hLK1 m K]
    calc (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m) *
          (Real.log ((T : ℝ) + 1) / (alphaSeq ω_shift T * (T : ℝ)))
        ≤ (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m) *
            (C_α * (Real.log (T : ℝ) + 1) / (T : ℝ) ^ (2 / 3 : ℝ)) := by
          gcongr
      _ ≤ (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m) *
            (C_α * (Real.log (T : ℝ) + 1) ^ 3 / (T : ℝ) ^ (2 / 3 : ℝ)) := by
          gcongr
      _ = _ := by ring
  -- 4. Initial t = 0 variance terms
  have hlog34 : (Real.log (T : ℝ) + 1) ^ 3 ≤ (Real.log (T : ℝ) + 1) ^ 4 := by
    have h1 : 1 ≤ Real.log (T : ℝ) + 1 := by linarith [Real.log_nonneg hT1]
    calc (Real.log (T : ℝ) + 1) ^ 3 = (Real.log (T : ℝ) + 1) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (Real.log (T : ℝ) + 1) ^ 3 * (Real.log (T : ℝ) + 1) := by gcongr
      _ = (Real.log (T : ℝ) + 1) ^ 4 := by ring
  have hsigf_init :
      2 * (m : ℝ) * pm.σ_f ^ 2 /
          (pm.cBarEta m K * alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)) ≤
        ((2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 / (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hinvE : 1 / pm.cBarEta m K ≤ 1 / pm.cBarEta m 1 :=
      one_div_le_one_div_of_le hcE1_pos (pm.cBarEta_one_le hlo.μ_g_pos hμL m K)
    have hrew : 2 * (m : ℝ) * pm.σ_f ^ 2 /
          (pm.cBarEta m K * alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)) =
        2 * (m : ℝ) * pm.σ_f ^ 2 * (1 / pm.cBarEta m K) *
          (1 / (alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ))) := by
      field_simp [hcEK_pos.ne', hαp.ne', hαT.ne', hT0.ne']
    rw [hrew]
    calc 2 * (m : ℝ) * pm.σ_f ^ 2 * (1 / pm.cBarEta m K) *
          (1 / (alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)))
        ≤ 2 * (m : ℝ) * pm.σ_f ^ 2 * (1 / pm.cBarEta m 1) *
            (M_ω * pm.kLogFactor ^ 3 * C_α * (Real.log (T : ℝ) + 1) ^ 3 /
              (T : ℝ) ^ (2 / 3 : ℝ)) := by
          gcongr
      _ ≤ 2 * (m : ℝ) * pm.σ_f ^ 2 * (1 / pm.cBarEta m 1) *
            (M_ω * pm.kLogFactor ^ 3 * C_α * (Real.log (T : ℝ) + 1) ^ 4 /
              (T : ℝ) ^ (2 / 3 : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hsigg_init :
      2 * (m : ℝ) * pm.σ_g ^ 2 /
          (pm.cBarGamma m * alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)) ≤
        ((2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 3 * pm.σ_g ^ 2 / (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hrew : 2 * (m : ℝ) * pm.σ_g ^ 2 /
          (pm.cBarGamma m * alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)) =
        (2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m) *
          (1 / (alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ))) := by
      field_simp [hcG_pos.ne', hαp.ne', hαT.ne', hT0.ne']
    rw [hrew]
    calc (2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m) *
          (1 / (alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)))
        ≤ (2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m) *
            (M_ω * pm.kLogFactor ^ 3 * C_α * (Real.log (T : ℝ) + 1) ^ 3 /
              (T : ℝ) ^ (2 / 3 : ℝ)) := by
          gcongr
      _ = _ := by ring
  -- Combine numerator bounds and divide by `theorem1CMin pm m net.lam`
  have hnum :
      2 * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) /
          (alphaSeq ω_shift T * (T : ℝ)) +
        (4 / ((m : ℝ) * alphaSeq ω_shift T * (T : ℝ))) *
          ∑ t ∈ Finset.range T, alphaSeq ω_shift t *
            ∫ ω, (∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
              ((iter ω t).x i) ((iter ω t).y i)‖ ^ 2) ∂μ +
        (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
          4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
          6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
          (Real.log ((T : ℝ) + 1) / (alphaSeq ω_shift T * (T : ℝ))) +
        2 * (m : ℝ) * pm.σ_f ^ 2 /
          (pm.cBarEta m K * alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)) +
        2 * (m : ℝ) * pm.σ_g ^ 2 /
          (pm.cBarGamma m * alphaSeq ω_shift (-1) * alphaSeq ω_shift T * (T : ℝ)) ≤
      (2 * C_α * ((∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ) - l_star) +
        4 * C_α / (T : ℝ) +
        (5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α +
          (2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 +
        (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 3 * pm.σ_g ^ 2) / (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hsplit_log :
        (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
            4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m +
            6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
          (Real.log ((T : ℝ) + 1) / (alphaSeq ω_shift T * (T : ℝ))) =
          (4 * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2 / pm.cBarEta m K +
              6 * pm.cBarU m K * pm.cEta m K ^ 2 * (m : ℝ) * pm.σ_f ^ 2) *
            (Real.log ((T : ℝ) + 1) / (alphaSeq ω_shift T * (T : ℝ))) +
          (4 * pm.cGamma m K ^ 2 * (m : ℝ) * pm.σ_g ^ 2 / pm.cBarGamma m) *
            (Real.log ((T : ℝ) + 1) / (alphaSeq ω_shift T * (T : ℝ))) := by ring
    rw [hsplit_log]
    have hsum1 := add_le_add (add_le_add (add_le_add hterm1 hterm2)
      (add_le_add hsigf_log hsigg_log)) hsigf_init
    exact (add_le_add hsum1 hsigg_init).trans_eq (by ring)
  have hdiv_cMin := div_le_div_of_nonneg_right hnum hcMin.le
  rw [div_div, mul_comm ((T : ℝ) ^ (2 / 3 : ℝ)) (theorem1CMin pm m net.lam)] at hdiv_cMin
  rw [theorem1CMin_def] at hdiv_cMin
  dsimp only [m, K, α_max1, ω_shift, sched, iter, M_ω, C_α] at hdiv_cMin ⊢
  rw [theorem1CMin_def]
  exact hstep7.trans hdiv_cMin

/-- Explicit initialization-expanded form of Theorem 1 eliminating `ω` from `𝔅_0`. -/
theorem theorem1_convMetric_explicit
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    {T : ℕ} (hT : 1 ≤ T)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1) :
    let m := Fintype.card ι
    let M_ω := max 2 (1 / pm.alphaMax m 1 net.lam)
    let C_α := 729 * M_ω * pm.kLogFactor ^ 3 + 1
    let iter := theorem1Iter net fStoch gStoch pm init T
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, P.convMetric ((iter ω t).x) ((iter ω t).y)
          ∂algMeasure T π_f π_g (theoremK pm T) ≤
      (2 * C_α * initPotentialGap P pm init l_star +
        4 * C_α / (T : ℝ) +
        2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
          (Real.log (T : ℝ) + 1) ^ 3 *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
        (6 * pm.cBarU m 1 * (m : ℝ) * C_α +
          5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α +
          (2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 +
        (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 3 * pm.σ_g ^ 2) /
        (theorem1CMin pm m net.lam * (T : ℝ) ^ (2 / 3 : ℝ)) := by
  dsimp only
  rw [theorem1Iter_def, theorem1Sched_def]
  set m := Fintype.card ι
  set α_max1 := pm.alphaMax m 1 net.lam
  set ω_shift := omegaShift α_max1 (theoremK pm T)
  set M_ω := max 2 (1 / α_max1)
  set C_α := 729 * M_ω * pm.kLogFactor ^ 3 + 1
  have hm_pos : 0 < m := Fintype.card_pos
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1lam : 0 < 1 - net.lam := sub_pos.mpr hlam
  have hα1 := pm.alphaMax_pos hup hlo hμL hLf hm_pos 1 hlam
  have hcK := (pm.kLogFactor_pos hlo.μ_g_pos hlo.L_g_nonneg).le
  have hcMin := theorem1CMin_pos pm hLf hm_pos hlam
  have hω := omegaShift_ge_two α_max1 (theoremK pm T)
  have hlog_ge1 : 1 ≤ Real.log (T : ℝ) + 1 := by linarith [Real.log_nonneg hT1]
  have hlog4 : 1 ≤ (Real.log (T : ℝ) + 1) ^ 4 := one_le_pow₀ hlog_ge1
  have hB0 := integral_potentialBase_zero_le net ω_shift init hup hlo hμL hLf horacle hsf hsg
    hlam hω T
  dsimp only at hB0
  have hω13 : ω_shift ^ (1 / 3 : ℝ) ≤
      M_ω * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3 := by
    have hK_le := theoremK_le pm hlo.μ_g_pos hlo.L_g_nonneg hlo.C_gxy_pos hup.C_fy_nonneg hT
    have hlog0 : 0 ≤ Real.log (T : ℝ) + 1 := by linarith
    calc ω_shift ^ (1 / 3 : ℝ) ≤ M_ω * (theoremK pm T : ℝ) ^ 3 :=
          omegaShift_rpow_one_third_le hα1 (theoremK_ge_one pm T)
      _ ≤ M_ω * (pm.kLogFactor * (Real.log (T : ℝ) + 1)) ^ 3 := by gcongr
      _ = M_ω * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3 := by ring
  have hB0_exp :
      (∫ ω, potentialBase P net pm (theoremK pm T) ω_shift 0
          (diamondIter net fStoch gStoch pm.L_g (theoremK pm T)
            (pm.theoremSchedule m (theoremK pm T) ω_shift) init ω 0)
          ∂algMeasure T π_f π_g (theoremK pm T)) - l_star ≤
        initPotentialGap P pm init l_star +
          (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3 *
            ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
          3 * pm.cBarU m 1 * (m : ℝ) * pm.σ_f ^ 2 := by
    have hcons_le : (6 / (1 - net.lam) * ω_shift ^ (1 / 3 : ℝ)) *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 ≤
        (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3 *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 := by
      calc (6 / (1 - net.lam) * ω_shift ^ (1 / 3 : ℝ)) *
            ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2
          = (6 / (1 - net.lam)) * (ω_shift ^ (1 / 3 : ℝ) *
              ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2) := by ring
        _ ≤ (6 / (1 - net.lam)) * ((M_ω * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3) *
              ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2) := by
            gcongr
        _ = (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 * (Real.log (T : ℝ) + 1) ^ 3 *
              ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 := by ring
    rw [initPotentialGap_def]
    dsimp only [m]
    linarith [hB0, hcons_le]
  have hthm := theorem1_convMetric net init l_star hup hlo hμL hLf horacle hsf hT hsg hlow hlam
  dsimp only at hthm
  have h2Cα : 0 ≤ 2 * C_α := by positivity
  have h3cU : 3 * pm.cBarU m 1 * (m : ℝ) * pm.σ_f ^ 2 ≤
      3 * pm.cBarU m 1 * (m : ℝ) * (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 := by
    have hcU := (pm.cBarU_pos hup hlo hμL hLf m 1).le
    calc 3 * pm.cBarU m 1 * (m : ℝ) * pm.σ_f ^ 2
        = 3 * pm.cBarU m 1 * (m : ℝ) * 1 * pm.σ_f ^ 2 := by ring
      _ ≤ 3 * pm.cBarU m 1 * (m : ℝ) * (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 := by gcongr
  have hnum_le :
      2 * C_α * ((∫ ω, potentialBase P net pm (theoremK pm T) ω_shift 0
          (diamondIter net fStoch gStoch pm.L_g (theoremK pm T)
            (pm.theoremSchedule m (theoremK pm T) ω_shift) init ω 0)
          ∂algMeasure T π_f π_g (theoremK pm T)) - l_star) +
        4 * C_α / (T : ℝ) +
        (5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α +
          (2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 +
        (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 3 * pm.σ_g ^ 2 ≤
      2 * C_α * initPotentialGap P pm init l_star +
        4 * C_α / (T : ℝ) +
        2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
          (Real.log (T : ℝ) + 1) ^ 3 *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
        (6 * pm.cBarU m 1 * (m : ℝ) * C_α +
          5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α +
          (2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 +
        (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 3 * pm.σ_g ^ 2 := by
    have hsig_extra : 2 * C_α * (3 * pm.cBarU m 1 * (m : ℝ) * pm.σ_f ^ 2) ≤
        (6 * pm.cBarU m 1 * (m : ℝ) * C_α) * (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 := by
      calc 2 * C_α * (3 * pm.cBarU m 1 * (m : ℝ) * pm.σ_f ^ 2)
          ≤ 2 * C_α * (3 * pm.cBarU m 1 * (m : ℝ) * (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2) :=
            mul_le_mul_of_nonneg_left h3cU h2Cα
        _ = (6 * pm.cBarU m 1 * (m : ℝ) * C_α) * (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 := by
            ring
    linarith [mul_le_mul_of_nonneg_left hB0_exp h2Cα]
  have hden_nn : 0 ≤ theorem1CMin pm m net.lam * (T : ℝ) ^ (2 / 3 : ℝ) := by positivity
  exact hthm.trans (div_le_div_of_nonneg_right hnum_le hden_nn)

/-- Headline `Õ(T^{-2/3})` rate bound on `convMetric` (`Sec5_ConvergenceAnalysis.tex:161,318`). -/
theorem theorem1_tilde_O
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    {T : ℕ} (hT : 1 ≤ T)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, P.convMetric ((theorem1Iter net fStoch gStoch pm init T ω t).x)
            ((theorem1Iter net fStoch gStoch pm init T ω t).y)
          ∂algMeasure T π_f π_g (theoremK pm T) ≤
      theorem1TotalCoeff P net pm init l_star *
        (Real.log (T : ℝ) + 1) ^ 4 / (T : ℝ) ^ (2 / 3 : ℝ) := by
  set m := Fintype.card ι
  set M_ω := max 2 (1 / pm.alphaMax m 1 net.lam)
  set C_α := 729 * M_ω * pm.kLogFactor ^ 3 + 1
  have hm_pos : 0 < m := Fintype.card_pos
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1lam : 0 < 1 - net.lam := sub_pos.mpr hlam
  have hα1 := pm.alphaMax_pos hup hlo hμL hLf hm_pos 1 hlam
  have hcK := (pm.kLogFactor_pos hlo.μ_g_pos hlo.L_g_nonneg).le
  have hM0 : 0 ≤ M_ω := by positivity
  have hCα_pos : 0 < C_α := by positivity
  have hcU := (pm.cBarU_pos hup hlo hμL hLf m 1).le
  have hcE1 := (pm.cBarEta_pos hup hlo hμL hLf m 1).le
  have hcG := (pm.cBarGamma_pos hlo hμL m).le
  have hcMin := theorem1CMin_pos pm hLf hm_pos hlam
  have hgap := initPotentialGap_nonneg P hup hlo hμL hLf init hlow
  have hlog1 : 1 ≤ Real.log (T : ℝ) + 1 := by linarith [Real.log_nonneg hT1]
  have hlog3 : (Real.log (T : ℝ) + 1) ^ 3 ≤ (Real.log (T : ℝ) + 1) ^ 4 := by
    calc (Real.log (T : ℝ) + 1) ^ 3 = (Real.log (T : ℝ) + 1) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (Real.log (T : ℝ) + 1) ^ 3 * (Real.log (T : ℝ) + 1) := by gcongr
      _ = (Real.log (T : ℝ) + 1) ^ 4 := by ring
  have hlog4 : 1 ≤ (Real.log (T : ℝ) + 1) ^ 4 := one_le_pow₀ hlog1
  have hinvT : (1 : ℝ) / (T : ℝ) ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ hT1
  have hthm := theorem1_convMetric_explicit net init l_star hup hlo hμL hLf horacle hsf hT hsg
    hlow hlam
  dsimp only at hthm
  have hnum_le :
      2 * C_α * initPotentialGap P pm init l_star +
        4 * C_α / (T : ℝ) +
        2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
          (Real.log (T : ℝ) + 1) ^ 3 *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
        (6 * pm.cBarU m 1 * (m : ℝ) * C_α +
          5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α +
          (2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 4 * pm.σ_f ^ 2 +
        (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 3 * pm.σ_g ^ 2 ≤
      (2 * C_α * initPotentialGap P pm init l_star +
        4 * C_α +
        2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
        (6 * pm.cBarU m 1 * (m : ℝ) * C_α +
          5 * (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (m : ℝ) * pm.kLogFactor ^ 3 * C_α +
          (2 * (m : ℝ) / pm.cBarEta m 1) * M_ω * pm.kLogFactor ^ 3 * C_α) * pm.σ_f ^ 2 +
        (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) * pm.σ_g ^ 2) *
        (Real.log (T : ℝ) + 1) ^ 4 := by
    have ht1 : 2 * C_α * initPotentialGap P pm init l_star ≤
        2 * C_α * initPotentialGap P pm init l_star * (Real.log (T : ℝ) + 1) ^ 4 :=
      le_mul_of_one_le_right (by positivity) hlog4
    have ht2 : 4 * C_α / (T : ℝ) ≤ (4 * C_α) * (Real.log (T : ℝ) + 1) ^ 4 := by
      calc 4 * C_α / (T : ℝ) = (4 * C_α) * (1 / (T : ℝ)) := by ring
        _ ≤ (4 * C_α) * 1 := by gcongr
        _ ≤ (4 * C_α) * (Real.log (T : ℝ) + 1) ^ 4 := by gcongr
    have ht3 : 2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
          (Real.log (T : ℝ) + 1) ^ 3 *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 ≤
        (2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2) *
          (Real.log (T : ℝ) + 1) ^ 4 := by
      have hnn : 0 ≤ 2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 := by
        positivity
      calc _ = (2 * C_α * (6 / (1 - net.lam)) * M_ω * pm.kLogFactor ^ 3 *
              ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2) *
              (Real.log (T : ℝ) + 1) ^ 3 := by ring
        _ ≤ _ := by gcongr
    have ht5 : (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) *
          (Real.log (T : ℝ) + 1) ^ 3 * pm.σ_g ^ 2 ≤
        ((4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) * pm.σ_g ^ 2) *
          (Real.log (T : ℝ) + 1) ^ 4 := by
      have hnn : 0 ≤ (4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
          (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) * pm.σ_g ^ 2 := by
        positivity
      calc _ = ((4 * pm.cGamma m 1 ^ 2 * (m : ℝ) / pm.cBarGamma m * C_α +
              (2 * (m : ℝ) / pm.cBarGamma m) * M_ω * pm.kLogFactor ^ 3 * C_α) * pm.σ_g ^ 2) *
              (Real.log (T : ℝ) + 1) ^ 3 := by ring
        _ ≤ _ := by gcongr
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ theorem1CMin pm m net.lam *
    (T : ℝ) ^ (2 / 3 : ℝ))
  refine hthm.trans (hdiv.trans_eq ?_)
  rw [theorem1TotalCoeff_def]
  dsimp only [m, M_ω, C_α]
  ring

/-- Stationarity-metric version of Theorem 1 (`stationaryPointMetric ≤ convMetric`). -/
theorem theorem1_stationaryPointMetric
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    {T : ℕ} (hT : 1 ≤ T)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, P.stationaryPointMetric ((theorem1Iter net fStoch gStoch pm init T ω t).x)
            ((theorem1Iter net fStoch gStoch pm init T ω t).y)
          ∂algMeasure T π_f π_g (theoremK pm T) ≤
      theorem1TotalCoeff P net pm init l_star *
        (Real.log (T : ℝ) + 1) ^ 4 / (T : ℝ) ^ (2 / 3 : ℝ) := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht_mem ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg T))).trans
    (theorem1_tilde_O net init l_star hup hlo hμL hLf horacle hsf hT hsg hlow hlam)
  have ht_le : t ≤ T := Nat.le_of_lt (Finset.mem_range.mp ht_mem)
  rw [theorem1Iter_def]
  exact integral_mono
    (integrable_stationaryPointMetric net _ init hup hlo hμL horacle hsf hsg ht_le)
    (integrable_convMetric net _ init hup hlo hμL horacle hsf hsg ht_le)
    (fun ω ↦ P.stationaryPointMetric_le_convMetric _ _)

end Theorem1

end Papers.arxiv_2212_02376
