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

public import Papers.arxiv_2212_02376.ComplexityBounds
public import Papers.arxiv_2212_02376.QuadraticInstances

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Rate and Complexity Specialization on the 3-Agent Witness (`arXiv:2212.02376v4`)

Specialization of Theorem 1 and Corollary 1 to the concrete 3-agent heterogeneous stochastic
witness `(witnessProblem, witnessNet, witnessPiF, witnessPiG, witnessFStoch, witnessGStoch)`
over the 3-node path graph, together with an explicit non-degenerate initialization `witnessInit`
and joint non-vacuity theorem proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.witnessInit`: concrete non-degenerate initialization with strictly
  positive consensus disagreement and lower-level error.
* `Papers.arxiv_2212_02376.witnessParams_theoremK_eq`,
  `Papers.arxiv_2212_02376.witnessParams_theorem1Sched_eq`,
  `Papers.arxiv_2212_02376.witnessParams_avg_stationaryPointMetric_eq`,
  `Papers.arxiv_2212_02376.witnessParams_diamondReaches_eq`,
  `Papers.arxiv_2212_02376.witnessTotalCoeff`,
  `Papers.arxiv_2212_02376.witnessTotalCoeff_nonneg`,
  `Papers.arxiv_2212_02376.witness_theorem1_rate`: explicit `Õ(T^{-2/3})` rate
  `(log T + 1)^6 / T^{2/3}` accounting for `σ_f = 5 + K = Θ(log T)`.
* `Papers.arxiv_2212_02376.witnessReaches`,
  `Papers.arxiv_2212_02376.witness_reaches_of_rate`,
  `Papers.arxiv_2212_02376.witness_reaches_polylogHorizon6`,
  `Papers.arxiv_2212_02376.witness_comm_complexity`,
  `Papers.arxiv_2212_02376.witness_sample_complexity`,
  `Papers.arxiv_2212_02376.witness_complexity_of_le_one`: concrete `Õ(ε^{-3/2})` communication
  (`(log(1/ε) + 1)^9`) and sample (`(log(1/ε) + 1)^{10}`) complexities.
* `Papers.arxiv_2212_02376.witness_joint_satisfiability`: joint non-vacuity and
  non-degeneracy certificate bundling all assumptions, heterogeneity, stochasticity, and rate
  bounds.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec5_ConvergenceAnalysis.tex:58-172` (Assumptions 1–4,
  Corollary 1): `witness_theorem1_rate`, `witness_comm_complexity`, `witness_sample_complexity`,
  `witness_complexity_of_le_one`, `witness_joint_satisfiability`.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set
open scoped InnerProductSpace Matrix Papers.arxiv_2212_02376

namespace Papers.arxiv_2212_02376

section WitnessInitialization

/-- Concrete non-degenerate initialization `(x_{-1}, y_{-1}, x_0, y_0)` on `Fin 3` with zero
mean `x̄_0 = 0`, positive consensus disagreement `‖x_0 - 1 ⊗ x̄_0‖² = 2`, and positive lower-level
error `‖y_0 - y*(x_0)‖² > 0`. -/
noncomputable def witnessInit : DiamondInit (Fin 3) ℝ ℝ where
  xPrev := WithLp.toLp 2 ![0, 0, 0]
  yPrev := WithLp.toLp 2 ![0, 0, 0]
  x0 := WithLp.toLp 2 ![1, 0, -1]
  y0 := WithLp.toLp 2 ![0, 0, 0]

theorem witnessInit_x0 (i : Fin 3) : witnessInit.x0 i = (![1, 0, -1] : Fin 3 → ℝ) i := by rfl

theorem witnessInit_y0 (i : Fin 3) : witnessInit.y0 i = 0 := by
  fin_cases i <;> rfl

/-- The empirical mean of `witnessInit.x0` is `0`. -/
theorem witnessInit_consensusMean : Matrix.consensusMean witnessInit.x0 = 0 := by
  rw [Matrix.consensusMean_apply, Fin.sum_univ_three]
  norm_num [witnessInit_x0]

/-- Squared initial consensus disagreement `‖x_0 - 1 ⊗ x̄_0‖² = 2 > 0`. -/
theorem witnessInit_disagreement_sq :
    ‖witnessInit.x0 - Matrix.consensusBroadcast (Matrix.consensusMean witnessInit.x0)‖ ^ 2 =
      2 := by
  rw [witnessInit_consensusMean, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  norm_num [witnessInit_x0]

theorem witnessInit_disagreement_pos :
    0 < ‖witnessInit.x0 - Matrix.consensusBroadcast (Matrix.consensusMean witnessInit.x0)‖ ^ 2 := by
  rw [witnessInit_disagreement_sq]
  norm_num

/-- At agent `0` and `x = 1`, the witness lower-level minimizer is `y_0*(1) = 1 / 4`. -/
theorem witnessProblem_yStar_zero_one : witnessProblem.yStar 0 1 = 1 / 4 := by
  refine yStar_eq_of_isMinOn (witness_lowerLevel 1) (i := 0) (x := 1) (y := 1 / 4) ?_
  intro y _
  simp only [witnessProblem_g]
  norm_num
  nlinarith [sq_nonneg (y - 1 / 4)]

/-- Strictly positive initial lower-level optimality gap `‖y_0 - y*(x_0)‖² > 0`. -/
theorem witnessInit_lowerLevelError_pos :
    0 < ‖witnessInit.y0 - witnessProblem.yStarStack witnessInit.x0‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  have h0 : witnessInit.y0 0 - witnessProblem.yStarStack witnessInit.x0 0 = -(1 / 4 : ℝ) := by
    rw [witnessInit_y0 0, DecentralizedBilevelProblem.yStarStack_apply,
      show witnessInit.x0 0 = (1 : ℝ) by rfl, witnessProblem_yStar_zero_one]
    ring
  rw [h0]
  norm_num
  positivity

end WitnessInitialization

section WitnessTotalCoeff

private lemma witnessParams_L_f_eq (K : ℕ) :
    (witnessParams K).L_f = (witnessParams 1).L_f := by
  simp only [BilevelParams.L_f_def, witnessParams_def]

private lemma witnessParams_L_y_eq (K : ℕ) :
    (witnessParams K).L_y = (witnessParams 1).L_y := by
  simp only [BilevelParams.L_y_def, witnessParams_def]

private lemma witnessParams_L_l_eq (K : ℕ) :
    (witnessParams K).L_l = (witnessParams 1).L_l := by
  simp only [BilevelParams.L_l_def, witnessParams_def]

private lemma witnessParams_L_K_sq_eq (K k : ℕ) :
    (witnessParams K).L_K_sq k = (witnessParams 1).L_K_sq k := by
  simp only [BilevelParams.L_K_sq_def, witnessParams_def]

private lemma witnessParams_L_mu_g_eq (K : ℕ) :
    (witnessParams K).L_mu_g = (witnessParams 1).L_mu_g := by
  simp only [BilevelParams.L_mu_g_def, witnessParams_def]

private lemma witnessParams_cBarY_eq (K m : ℕ) :
    (witnessParams K).cBarY m = (witnessParams 1).cBarY m := by
  simp only [BilevelParams.cBarY_def, witnessParams_L_f_eq, witnessParams_L_y_eq]

private lemma witnessParams_cBeta_eq (K m : ℕ) :
    (witnessParams K).cBeta m = (witnessParams 1).cBeta m := by
  simp only [BilevelParams.cBeta_def, witnessParams_L_f_eq, witnessParams_L_mu_g_eq,
    witnessParams_cBarY_eq]

private lemma witnessParams_cBarEta_eq (K m k : ℕ) :
    (witnessParams K).cBarEta m k = (witnessParams 1).cBarEta m k := by
  simp only [BilevelParams.cBarEta_def, witnessParams_L_K_sq_eq, witnessParams_cBeta_eq,
    witnessParams_cBarY_eq]
  simp only [witnessParams_def]

private lemma witnessParams_cBarGamma_eq (K m : ℕ) :
    (witnessParams K).cBarGamma m = (witnessParams 1).cBarGamma m := by
  simp only [BilevelParams.cBarGamma_def, witnessParams_cBeta_eq, witnessParams_cBarY_eq]
  simp only [witnessParams_def]

private lemma witnessParams_cBarU_eq (K m k : ℕ) :
    (witnessParams K).cBarU m k = (witnessParams 1).cBarU m k := by
  simp only [BilevelParams.cBarU_def, witnessParams_L_K_sq_eq, witnessParams_cBarEta_eq]

private lemma witnessParams_cEta_eq (K m k : ℕ) :
    (witnessParams K).cEta m k = (witnessParams 1).cEta m k := by
  simp only [BilevelParams.cEta_def, witnessParams_L_f_eq, witnessParams_cBarEta_eq,
    witnessParams_cBarU_eq]

private lemma witnessParams_cGamma_eq (K m k : ℕ) :
    (witnessParams K).cGamma m k = (witnessParams 1).cGamma m k := by
  simp only [BilevelParams.cGamma_def, witnessParams_L_f_eq, witnessParams_cBeta_eq,
    witnessParams_cBarGamma_eq, witnessParams_cBarY_eq, witnessParams_L_mu_g_eq,
    witnessParams_L_K_sq_eq, witnessParams_cBarEta_eq, witnessParams_cBarU_eq]
  simp only [witnessParams_def]

private lemma witnessParams_alphaMax_eq (K m k : ℕ) (lam : ℝ) :
    (witnessParams K).alphaMax m k lam = (witnessParams 1).alphaMax m k lam := by
  simp only [BilevelParams.alphaMax_def, witnessParams_L_l_eq, witnessParams_cBarU_eq,
    witnessParams_L_mu_g_eq, witnessParams_cBeta_eq, witnessParams_L_y_eq,
    witnessParams_cBarY_eq, witnessParams_cBarEta_eq, witnessParams_L_K_sq_eq,
    witnessParams_cBarGamma_eq, witnessParams_L_f_eq, witnessParams_cEta_eq,
    witnessParams_cGamma_eq]
  simp only [witnessParams_def]

private lemma witnessParams_kLogFactor_eq (K : ℕ) :
    (witnessParams K).kLogFactor = (witnessParams 1).kLogFactor := by
  simp only [BilevelParams.kLogFactor_def, witnessParams_def]

private lemma witnessParams_initPotentialGap_eq (K : ℕ) (init : DiamondInit (Fin 3) ℝ ℝ)
    (l_star : ℝ) :
    initPotentialGap witnessProblem (witnessParams K) init l_star =
      initPotentialGap witnessProblem (witnessParams 1) init l_star := by
  simp only [initPotentialGap_def, witnessParams_cBarY_eq, witnessParams_cBarU_eq]
  simp only [witnessParams_def]

private lemma witnessParams_theorem1CMin_eq (K m : ℕ) (lam : ℝ) :
    theorem1CMin (witnessParams K) m lam = theorem1CMin (witnessParams 1) m lam := by
  simp only [theorem1CMin_def, witnessParams_L_f_eq]

/-- `witnessParams K` induces the same truncation depth `theoremK` as `witnessParams 1`. -/
theorem witnessParams_theoremK_eq (K T : ℕ) :
    theoremK (witnessParams K) T = theoremK (witnessParams 1) T := by
  simp only [theoremK_def, witnessParams_def]

/-- `witnessParams K` induces the same `theorem1Sched` step-size/momentum schedule as
`witnessParams 1`. -/
theorem witnessParams_theorem1Sched_eq (K m T : ℕ) (lam : ℝ) :
    theorem1Sched (witnessParams K) m T lam = theorem1Sched (witnessParams 1) m T lam := by
  rw [theorem1Sched_def, theorem1Sched_def]
  have hK : theoremK (witnessParams K) T = theoremK (witnessParams 1) T :=
    witnessParams_theoremK_eq K T
  have hω : omegaShift ((witnessParams K).alphaMax m 1 lam) (theoremK (witnessParams 1) T) =
      omegaShift ((witnessParams 1).alphaMax m 1 lam) (theoremK (witnessParams 1) T) := by
    rw [witnessParams_alphaMax_eq]
  rw [hK, hω]
  set K₁ := theoremK (witnessParams 1) T
  set ω₁ := omegaShift ((witnessParams 1).alphaMax m 1 lam) K₁
  have hα : ∀ t, ((witnessParams K).theoremSchedule m K₁ ω₁).α t =
      ((witnessParams 1).theoremSchedule m K₁ ω₁).α t := fun t ↦ by
    simp only [BilevelParams.theoremSchedule_α]
  have hβ : ∀ t, ((witnessParams K).theoremSchedule m K₁ ω₁).β t =
      ((witnessParams 1).theoremSchedule m K₁ ω₁).β t := fun t ↦ by
    simp only [BilevelParams.theoremSchedule_β, witnessParams_cBeta_eq]
  have hη : ∀ t, ((witnessParams K).theoremSchedule m K₁ ω₁).η t =
      ((witnessParams 1).theoremSchedule m K₁ ω₁).η t := fun t ↦ by
    cases t with
    | zero => simp only [BilevelParams.theoremSchedule_η_zero]
    | succ t => simp only [BilevelParams.theoremSchedule_η_succ, witnessParams_cEta_eq]
  have hγ : ∀ t, ((witnessParams K).theoremSchedule m K₁ ω₁).γ t =
      ((witnessParams 1).theoremSchedule m K₁ ω₁).γ t := fun t ↦ by
    cases t with
    | zero => simp only [BilevelParams.theoremSchedule_γ_zero]
    | succ t => simp only [BilevelParams.theoremSchedule_γ_succ, witnessParams_cGamma_eq]
  rcases hsK : (witnessParams K).theoremSchedule m K₁ ω₁ with ⟨αK, βK, ηK, γK⟩
  rcases hs1 : (witnessParams 1).theoremSchedule m K₁ ω₁ with ⟨α₁, β₁, η₁, γ₁⟩
  congr 1
  · funext t; simpa only [hsK, hs1] using hα t
  · funext t; simpa only [hsK, hs1] using hβ t
  · funext t; simpa only [hsK, hs1] using hη t
  · funext t; simpa only [hsK, hs1] using hγ t

/-- Effective `Õ(T^{-2/3})` constant multiplying `(log T + 1)^6 / T^{2/3}` for the 3-agent
witness, absorbing `σ_f = 5 + K = Θ(log T)`. -/
noncomputable def witnessTotalCoeff (init : DiamondInit (Fin 3) ℝ ℝ) : ℝ :=
  ((5 + (witnessParams 1).kLogFactor) / 6) ^ 2 *
    theorem1TotalCoeff witnessProblem witnessNet (witnessParams 1) init (-2)

theorem witnessTotalCoeff_def (init : DiamondInit (Fin 3) ℝ ℝ) :
    witnessTotalCoeff init =
      ((5 + (witnessParams 1).kLogFactor) / 6) ^ 2 *
        theorem1TotalCoeff witnessProblem witnessNet (witnessParams 1) init (-2) := by rfl

theorem witnessTotalCoeff_nonneg (init : DiamondInit (Fin 3) ℝ ℝ) :
    0 ≤ witnessTotalCoeff init := by
  have hcoeff := theorem1TotalCoeff_nonneg witnessNet (witness_upperLevel 1)
    (witness_lowerLevel 1) (witness_μ_g_lt_L_g 1) (witness_L_f_pos 1)
    witnessNet_lam_lt_one init witness_globalUpperObj_ge
  rw [witnessTotalCoeff_def]
  positivity

/-- Bounds `theorem1TotalCoeff` at `witnessParams K₀` (`K₀ = theoremK (witnessParams 1) T`)
by `witnessTotalCoeff init * (log T + 1)^2`. -/
theorem theorem1TotalCoeff_witnessParams_le (init : DiamondInit (Fin 3) ℝ ℝ)
    {T : ℕ} (hT : 1 ≤ T) :
    let K₀ := theoremK (witnessParams 1) T
    theorem1TotalCoeff witnessProblem witnessNet (witnessParams K₀) init (-2) ≤
      witnessTotalCoeff init * (Real.log (T : ℝ) + 1) ^ 2 := by
  dsimp only
  set pm1 := witnessParams 1
  set K₀ := theoremK pm1 T
  set pmK := witnessParams K₀
  set m := Fintype.card (Fin 3)
  set M_ω := max 2 (1 / pm1.alphaMax m 1 witnessNet.lam)
  set C_α := 729 * M_ω * pm1.kLogFactor ^ 3 + 1
  set M_σ : ℝ := (5 + pm1.kLogFactor) / 6
  set S : ℝ := M_σ ^ 2 * (Real.log (T : ℝ) + 1) ^ 2
  have hlo1 := witness_lowerLevel 1
  have hup1 := witness_upperLevel 1
  have hLf1 := witness_L_f_pos 1
  have hμL1 := witness_μ_g_lt_L_g 1
  have hm_pos : 0 < m := Fintype.card_pos
  have h1lam : 0 < 1 - witnessNet.lam := sub_pos.mpr witnessNet_lam_lt_one
  have hα1 := pm1.alphaMax_pos hup1 hlo1 hμL1 hLf1 hm_pos 1 witnessNet_lam_lt_one
  have hcK1 := pm1.kLogFactor_ge_one hlo1.μ_g_pos hlo1.L_g_nonneg
  have hcU := (pm1.cBarU_pos hup1 hlo1 hμL1 hLf1 m 1).le
  have hcE1 := (pm1.cBarEta_pos hup1 hlo1 hμL1 hLf1 m 1).le
  have hcG := (pm1.cBarGamma_pos hlo1 hμL1 m).le
  have hcMin := theorem1CMin_pos pm1 hLf1 hm_pos witnessNet_lam_lt_one
  have hgap := initPotentialGap_nonneg witnessProblem hup1 hlo1 hμL1 hLf1 init
    witness_globalUpperObj_ge
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog1 : 1 ≤ Real.log (T : ℝ) + 1 := by linarith [Real.log_nonneg hT1]
  have hMσ1 : 1 ≤ M_σ := by
    dsimp only [M_σ]
    linarith
  have hS1 : 1 ≤ S := by
    dsimp only [S]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hMσ1) (one_le_pow₀ hlog1)
  have hK_le : (K₀ : ℝ) ≤ pm1.kLogFactor * (Real.log (T : ℝ) + 1) :=
    theoremK_le pm1 hlo1.μ_g_pos hlo1.L_g_nonneg hlo1.C_gxy_pos hup1.C_fy_nonneg hT
  have hσ_le : pmK.σ_f ≤ M_σ * (Real.log (T : ℝ) + 1) * pm1.σ_f := by
    have h1 : pmK.σ_f = 5 + (K₀ : ℝ) := by simp only [pmK, witnessParams_def]
    have h2 : pm1.σ_f = 6 := by norm_num [pm1, witnessParams_def]
    rw [h1, h2]
    calc (5 : ℝ) + (K₀ : ℝ)
        ≤ 5 * (Real.log (T : ℝ) + 1) + pm1.kLogFactor * (Real.log (T : ℝ) + 1) := by linarith
      _ = M_σ * (Real.log (T : ℝ) + 1) * 6 := by dsimp only [M_σ]; ring
  have hσ_sq : pmK.σ_f ^ 2 ≤ S * pm1.σ_f ^ 2 := by
    have hnn : 0 ≤ pmK.σ_f := by simp only [pmK, witnessParams_def]; positivity
    calc pmK.σ_f ^ 2
        ≤ (M_σ * (Real.log (T : ℝ) + 1) * pm1.σ_f) ^ 2 := pow_le_pow_left₀ hnn hσ_le 2
      _ = S * pm1.σ_f ^ 2 := by dsimp only [S]; ring
  set N_base : ℝ :=
    2 * C_α * initPotentialGap witnessProblem pm1 init (-2) +
      4 * C_α +
      2 * C_α * (6 / (1 - witnessNet.lam)) * M_ω * pm1.kLogFactor ^ 3 *
        ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
      (4 * pm1.cGamma m 1 ^ 2 * (m : ℝ) / pm1.cBarGamma m * C_α +
        (2 * (m : ℝ) / pm1.cBarGamma m) * M_ω * pm1.kLogFactor ^ 3 * C_α) * pm1.σ_g ^ 2
  set C_f : ℝ :=
    6 * pm1.cBarU m 1 * (m : ℝ) * C_α +
      5 * (pm1.cEta m 1 ^ 2 / pm1.cBarEta m 1) * (m : ℝ) * pm1.kLogFactor ^ 3 * C_α +
      (2 * (m : ℝ) / pm1.cBarEta m 1) * M_ω * pm1.kLogFactor ^ 3 * C_α
  have hCα0 : 0 ≤ C_α := by positivity
  have hN_nn : 0 ≤ N_base := by positivity
  have hCf_nn : 0 ≤ C_f := by positivity
  have hcoeffK_eq :
      theorem1TotalCoeff witnessProblem witnessNet pmK init (-2) =
        (N_base + C_f * pmK.σ_f ^ 2) / theorem1CMin pm1 m witnessNet.lam := by
    rw [theorem1TotalCoeff_def]
    dsimp only [N_base, C_f]
    have hm_eq : Fintype.card (Fin 3) = m := rfl
    have h1 := witnessParams_alphaMax_eq K₀ m 1 witnessNet.lam
    have h2 := witnessParams_kLogFactor_eq K₀
    have h3 := witnessParams_initPotentialGap_eq K₀ init (-2)
    have h4 := witnessParams_cBarU_eq K₀ m 1
    have h5 := witnessParams_cEta_eq K₀ m 1
    have h6 := witnessParams_cBarEta_eq K₀ m 1
    have h7 := witnessParams_cGamma_eq K₀ m 1
    have h8 := witnessParams_cBarGamma_eq K₀ m
    have h9 : pmK.σ_g = pm1.σ_g := by simp only [pmK, pm1, witnessParams_def]
    have h10 := witnessParams_theorem1CMin_eq K₀ m witnessNet.lam
    rw [hm_eq]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    dsimp only [M_ω, C_α]
    ring
  have hcoeff1_eq :
      theorem1TotalCoeff witnessProblem witnessNet pm1 init (-2) =
        (N_base + C_f * pm1.σ_f ^ 2) / theorem1CMin pm1 m witnessNet.lam := by
    rw [theorem1TotalCoeff_def]
    dsimp only [N_base, C_f, m, M_ω, C_α]
    ring
  rw [hcoeffK_eq, witnessTotalCoeff_def, hcoeff1_eq]
  have hnum : N_base + C_f * pmK.σ_f ^ 2 ≤ S * (N_base + C_f * pm1.σ_f ^ 2) := by
    calc N_base + C_f * pmK.σ_f ^ 2
        ≤ S * N_base + C_f * (S * pm1.σ_f ^ 2) :=
          add_le_add (le_mul_of_one_le_left hN_nn hS1) (mul_le_mul_of_nonneg_left hσ_sq hCf_nn)
      _ = S * (N_base + C_f * pm1.σ_f ^ 2) := by ring
  calc (N_base + C_f * pmK.σ_f ^ 2) / theorem1CMin pm1 m witnessNet.lam
      ≤ S * (N_base + C_f * pm1.σ_f ^ 2) / theorem1CMin pm1 m witnessNet.lam :=
        div_le_div_of_nonneg_right hnum hcMin.le
    _ = M_σ ^ 2 * ((N_base + C_f * pm1.σ_f ^ 2) / theorem1CMin pm1 m witnessNet.lam) *
          (Real.log (T : ℝ) + 1) ^ 2 := by
        dsimp only [S]
        ring

end WitnessTotalCoeff

section WitnessConvergenceAndComplexity

/-- Averaged `stationaryPointMetric` along `theorem1Iter` coincides for `witnessParams K` and
`witnessParams 1`. -/
theorem witnessParams_avg_stationaryPointMetric_eq (K T : ℕ) (init : DiamondInit (Fin 3) ℝ ℝ) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, witnessProblem.stationaryPointMetric
            ((theorem1Iter witnessNet witnessFStoch witnessGStoch (witnessParams K)
              init T ω t).x)
            ((theorem1Iter witnessNet witnessFStoch witnessGStoch (witnessParams K)
              init T ω t).y)
          ∂algMeasure T witnessPiF witnessPiG (theoremK (witnessParams K) T) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, witnessProblem.stationaryPointMetric
            ((theorem1Iter witnessNet witnessFStoch witnessGStoch (witnessParams 1)
              init T ω t).x)
            ((theorem1Iter witnessNet witnessFStoch witnessGStoch (witnessParams 1)
              init T ω t).y)
          ∂algMeasure T witnessPiF witnessPiG (theoremK (witnessParams 1) T) := by
  have hLg : (witnessParams K).L_g = (witnessParams 1).L_g := by
    simp only [witnessParams_def]
  have hsched := witnessParams_theorem1Sched_eq K (Fintype.card (Fin 3)) T witnessNet.lam
  have hK := witnessParams_theoremK_eq K T
  simp only [theorem1Iter_def]
  rw [hLg, hsched]
  have hcongr : ∀ K₁ K₂ : ℕ, K₁ = K₂ →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, witnessProblem.stationaryPointMetric
              ((diamondIter witnessNet witnessFStoch witnessGStoch (witnessParams 1).L_g K₁
                (theorem1Sched (witnessParams 1) (Fintype.card (Fin 3)) T witnessNet.lam)
                init ω t).x)
              ((diamondIter witnessNet witnessFStoch witnessGStoch (witnessParams 1).L_g K₁
                (theorem1Sched (witnessParams 1) (Fintype.card (Fin 3)) T witnessNet.lam)
                init ω t).y)
            ∂algMeasure T witnessPiF witnessPiG K₁ =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, witnessProblem.stationaryPointMetric
              ((diamondIter witnessNet witnessFStoch witnessGStoch (witnessParams 1).L_g K₂
                (theorem1Sched (witnessParams 1) (Fintype.card (Fin 3)) T witnessNet.lam)
                init ω t).x)
              ((diamondIter witnessNet witnessFStoch witnessGStoch (witnessParams 1).L_g K₂
                (theorem1Sched (witnessParams 1) (Fintype.card (Fin 3)) T witnessNet.lam)
                init ω t).y)
            ∂algMeasure T witnessPiF witnessPiG K₂ := by
    rintro K₁ _ rfl; rfl
  exact hcongr _ _ hK

/-- Horizon-`T` reachability coincides for `witnessParams K` and `witnessParams 1`. -/
theorem witnessParams_diamondReaches_eq (K T : ℕ) (init : DiamondInit (Fin 3) ℝ ℝ) (ε : ℝ) :
    diamondReaches witnessProblem witnessNet witnessPiF witnessPiG witnessFStoch witnessGStoch
        (witnessParams K) init T ε ↔
      diamondReaches witnessProblem witnessNet witnessPiF witnessPiG witnessFStoch witnessGStoch
        (witnessParams 1) init T ε := by
  have hLg : (witnessParams K).L_g = (witnessParams 1).L_g := by
    simp only [witnessParams_def]
  have hsched := witnessParams_theorem1Sched_eq K (Fintype.card (Fin 3)) T witnessNet.lam
  have hK := witnessParams_theoremK_eq K T
  simp only [diamondReaches_def, theorem1Iter_def]
  rw [hLg, hsched]
  have hcongr : ∀ K₁ K₂ : ℕ, K₁ = K₂ →
      ((∃ t < T, witnessProblem.IsEpsStationaryPoint
        (algMeasure T witnessPiF witnessPiG K₁)
        (fun ω ↦ (diamondIter witnessNet witnessFStoch witnessGStoch (witnessParams 1).L_g K₁
          (theorem1Sched (witnessParams 1) (Fintype.card (Fin 3)) T witnessNet.lam)
          init ω t).x)
        (fun ω ↦ (diamondIter witnessNet witnessFStoch witnessGStoch (witnessParams 1).L_g K₁
          (theorem1Sched (witnessParams 1) (Fintype.card (Fin 3)) T witnessNet.lam)
          init ω t).y) ε) ↔
      (∃ t < T, witnessProblem.IsEpsStationaryPoint
        (algMeasure T witnessPiF witnessPiG K₂)
        (fun ω ↦ (diamondIter witnessNet witnessFStoch witnessGStoch (witnessParams 1).L_g K₂
          (theorem1Sched (witnessParams 1) (Fintype.card (Fin 3)) T witnessNet.lam)
          init ω t).x)
        (fun ω ↦ (diamondIter witnessNet witnessFStoch witnessGStoch (witnessParams 1).L_g K₂
          (theorem1Sched (witnessParams 1) (Fintype.card (Fin 3)) T witnessNet.lam)
          init ω t).y) ε)) := by
    rintro K₁ _ rfl; rfl
  exact hcongr _ _ hK

/-- **Theorem 1 specialization on the 3-agent witness**: unconditional `Õ(T^{-2/3})` rate
`(log T + 1)^6 / T^{2/3}` for every `T ≥ 1`. -/
theorem witness_theorem1_rate (init : DiamondInit (Fin 3) ℝ ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, witnessProblem.stationaryPointMetric
            ((theorem1Iter witnessNet witnessFStoch witnessGStoch (witnessParams 1)
              init T ω t).x)
            ((theorem1Iter witnessNet witnessFStoch witnessGStoch (witnessParams 1)
              init T ω t).y)
          ∂algMeasure T witnessPiF witnessPiG (theoremK (witnessParams 1) T) ≤
      witnessTotalCoeff init * (Real.log (T : ℝ) + 1) ^ 6 / (T : ℝ) ^ (2 / 3 : ℝ) := by
  set K₀ := theoremK (witnessParams 1) T
  have hsg : StochasticGradAssumption witnessProblem witnessPiF witnessPiG
      witnessFStoch witnessGStoch (witnessParams K₀) (theoremK (witnessParams K₀) T) := by
    rw [witnessParams_theoremK_eq]
    exact witness_stochGrad K₀
  have hbase := theorem1_stationaryPointMetric witnessNet (P := witnessProblem)
    (π_f := witnessPiF) (π_g := witnessPiG) (fStoch := witnessFStoch) (gStoch := witnessGStoch)
    (pm := witnessParams K₀) init (-2) (witness_upperLevel K₀) (witness_lowerLevel K₀)
    (witness_μ_g_lt_L_g K₀) (witness_L_f_pos K₀) witness_oracle (witness_stochObj K₀) hT
    hsg witness_globalUpperObj_ge witnessNet_lam_lt_one
  rw [witnessParams_avg_stationaryPointMetric_eq K₀ T init] at hbase
  have hcoeff := theorem1TotalCoeff_witnessParams_le init hT
  dsimp only at hcoeff
  have hT_nn : 0 ≤ (T : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hlog4 : 0 ≤ (Real.log (T : ℝ) + 1) ^ 4 := by
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have : 0 ≤ Real.log (T : ℝ) + 1 := by linarith [Real.log_nonneg hT1]
    positivity
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, _
      ≤ theorem1TotalCoeff witnessProblem witnessNet (witnessParams K₀) init (-2) *
          (Real.log (T : ℝ) + 1) ^ 4 / (T : ℝ) ^ (2 / 3 : ℝ) := hbase
    _ ≤ (witnessTotalCoeff init * (Real.log (T : ℝ) + 1) ^ 2) *
          (Real.log (T : ℝ) + 1) ^ 4 / (T : ℝ) ^ (2 / 3 : ℝ) := by gcongr
    _ = witnessTotalCoeff init * (Real.log (T : ℝ) + 1) ^ 6 / (T : ℝ) ^ (2 / 3 : ℝ) := by
        ring

/-- Reachability predicate `witnessReaches init T ε` for the 3-agent witness trajectory. -/
def witnessReaches (init : DiamondInit (Fin 3) ℝ ℝ) (T : ℕ) (ε : ℝ) : Prop :=
  diamondReaches witnessProblem witnessNet witnessPiF witnessPiG witnessFStoch witnessGStoch
    (witnessParams 1) init T ε

theorem witnessReaches_def (init : DiamondInit (Fin 3) ℝ ℝ) (T : ℕ) (ε : ℝ) :
    witnessReaches init T ε =
      diamondReaches witnessProblem witnessNet witnessPiF witnessPiG witnessFStoch witnessGStoch
        (witnessParams 1) init T ε := by rfl

/-- Horizon-`T` reachability on the 3-agent witness whenever its Theorem 1 rate bound is `≤ ε`. -/
theorem witness_reaches_of_rate (init : DiamondInit (Fin 3) ℝ ℝ) {T : ℕ} (hT : 1 ≤ T)
    {ε : ℝ}
    (hrate : witnessTotalCoeff init * (Real.log (T : ℝ) + 1) ^ 6 /
      (T : ℝ) ^ (2 / 3 : ℝ) ≤ ε) :
    witnessReaches init T ε := by
  set K₀ := theoremK (witnessParams 1) T
  have havg := (witness_theorem1_rate init hT).trans hrate
  rw [← witnessParams_avg_stationaryPointMetric_eq K₀ T init] at havg
  have hsg : StochasticGradAssumption witnessProblem witnessPiF witnessPiG
      witnessFStoch witnessGStoch (witnessParams K₀) (theoremK (witnessParams K₀) T) := by
    rw [witnessParams_theoremK_eq]
    exact witness_stochGrad K₀
  rw [witnessReaches_def, ← witnessParams_diamondReaches_eq K₀ T init ε]
  exact diamondReaches_of_avg_le (P := witnessProblem) witnessNet (π_f := witnessPiF)
    (π_g := witnessPiG) (fStoch := witnessFStoch) (gStoch := witnessGStoch)
    (pm := witnessParams K₀) init (witness_upperLevel K₀) (witness_lowerLevel K₀)
    (witness_μ_g_lt_L_g K₀) witness_oracle (witness_stochObj K₀) hT hsg havg

/-- Explicit horizon `polylogHorizon6 (witnessTotalCoeff init) ε` reaches `ε`-stationarity on the
3-agent witness for every `ε > 0`. -/
theorem witness_reaches_polylogHorizon6 (init : DiamondInit (Fin 3) ℝ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    1 ≤ polylogHorizon6 (witnessTotalCoeff init) ε ∧
      witnessReaches init (polylogHorizon6 (witnessTotalCoeff init) ε) ε := by
  have hT₀ := polylogHorizon6_ge_one (witnessTotalCoeff init) ε
  refine ⟨hT₀, witness_reaches_of_rate init hT₀ ?_⟩
  exact polylogHorizon6_spec (witnessTotalCoeff_nonneg init) hε

/-- **Corollary 1 specialization (Communication Complexity)** on the 3-agent witness:
`O(ε^{-3/2} (log(max 1 (1/ε)) + 1)^9)` communication rounds. -/
theorem witness_comm_complexity (init : DiamondInit (Fin 3) ℝ ℝ) :
    ∃ C_comm > 0, ∀ {ε : ℝ}, 0 < ε →
      (∃ T : ℕ, 1 ≤ T ∧ witnessReaches init T ε) ∧
        (commComplexity diamondCommRounds (witnessReaches init) ε : ℝ) ≤
          C_comm * max 1 (1 / ε) ^ (3 / 2 : ℝ) * (Real.log (max 1 (1 / ε)) + 1) ^ 9 := by
  set C := witnessTotalCoeff init
  set A : ℝ := (3 / 2 : ℝ) * Real.log (max 1 C) + 3 / 2
  have hA : 0 < A := by
    dsimp only [A]
    have hlog := Real.log_nonneg (le_max_left (1 : ℝ) C)
    linarith
  refine ⟨(2 : ℝ) ^ 58 * max 1 C ^ (3 / 2 : ℝ) * A ^ 9, by positivity, fun {ε} hε ↦ ?_⟩
  set T₀ := polylogHorizon6 C ε
  obtain ⟨hT₀, hreach⟩ := witness_reaches_polylogHorizon6 init hε
  have hmem : diamondCommRounds T₀ ∈
      { r : ℕ | ∃ T : ℕ, 1 ≤ T ∧ witnessReaches init T ε ∧ diamondCommRounds T = r } :=
    ⟨T₀, hT₀, hreach, rfl⟩
  have hsInf : commComplexity diamondCommRounds (witnessReaches init) ε ≤ T₀ := by
    rw [commComplexity_def]
    simpa [diamondCommRounds_apply] using Nat.sInf_le hmem
  have hT₀_le : (T₀ : ℝ) ≤ (2 : ℝ) ^ 58 * max 1 (C / ε) ^ (3 / 2 : ℝ) *
      (Real.log (max 1 (C / ε) ^ (3 / 2 : ℝ)) + 1) ^ 9 :=
    polylogHorizon6_le C ε
  have hcomm : (commComplexity diamondCommRounds (witnessReaches init) ε : ℝ) ≤
      (2 : ℝ) ^ 58 * max 1 (C / ε) ^ (3 / 2 : ℝ) *
        (Real.log (max 1 (C / ε) ^ (3 / 2 : ℝ)) + 1) ^ 9 :=
    (by exact_mod_cast hsInf : (commComplexity _ _ ε : ℝ) ≤ T₀).trans hT₀_le
  obtain ⟨hu_le, hlog_le⟩ := max_div_rpow_and_log_le hε
  have h1u : 0 ≤ Real.log (max 1 (C / ε) ^ (3 / 2 : ℝ)) + 1 := by
    linarith [Real.log_nonneg (Real.one_le_rpow (le_max_left (1 : ℝ) (C / ε))
      (by norm_num : (0 : ℝ) ≤ 3 / 2))]
  have h1e : 0 ≤ Real.log (max 1 (1 / ε)) + 1 := by
    linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / ε))]
  refine ⟨⟨T₀, hT₀, hreach⟩, ?_⟩
  calc (commComplexity diamondCommRounds (witnessReaches init) ε : ℝ)
      ≤ (2 : ℝ) ^ 58 * max 1 (C / ε) ^ (3 / 2 : ℝ) *
          (Real.log (max 1 (C / ε) ^ (3 / 2 : ℝ)) + 1) ^ 9 := hcomm
    _ ≤ (2 : ℝ) ^ 58 * (max 1 C ^ (3 / 2 : ℝ) * max 1 (1 / ε) ^ (3 / 2 : ℝ)) *
          (A * (Real.log (max 1 (1 / ε)) + 1)) ^ 9 := by gcongr
    _ = ((2 : ℝ) ^ 58 * max 1 C ^ (3 / 2 : ℝ) * A ^ 9) *
          max 1 (1 / ε) ^ (3 / 2 : ℝ) * (Real.log (max 1 (1 / ε)) + 1) ^ 9 := by ring

/-- **Corollary 1 specialization (Sample Complexity)** on the 3-agent witness:
`O(ε^{-3/2} (log(max 1 (1/ε)) + 1)^{10})` stochastic oracle calls per node. -/
theorem witness_sample_complexity (init : DiamondInit (Fin 3) ℝ ℝ) :
    ∃ C_samp > 0, ∀ {ε : ℝ}, 0 < ε →
      (∃ T : ℕ, 1 ≤ T ∧ witnessReaches init T ε) ∧
        (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK (witnessParams 1) T) T)
            (witnessReaches init) ε : ℝ) ≤
          C_samp * max 1 (1 / ε) ^ (3 / 2 : ℝ) * (Real.log (max 1 (1 / ε)) + 1) ^ 10 := by
  set pm1 := witnessParams 1
  set C := witnessTotalCoeff init
  set A : ℝ := (3 / 2 : ℝ) * Real.log (max 1 C) + 3 / 2
  have hlo1 := witness_lowerLevel 1
  have hup1 := witness_upperLevel 1
  have hcK := (pm1.kLogFactor_pos hlo1.μ_g_pos hlo1.L_g_nonneg).le
  have hA : 0 < A := by
    dsimp only [A]
    have hlog := Real.log_nonneg (le_max_left (1 : ℝ) C)
    linarith
  refine ⟨(2 : ℝ) ^ 58 * (59 * pm1.kLogFactor + 3) * max 1 C ^ (3 / 2 : ℝ) * A ^ 10,
    by positivity, fun {ε} hε ↦ ?_⟩
  set T₀ := polylogHorizon6 C ε
  set u := max 1 (C / ε) ^ (3 / 2 : ℝ)
  obtain ⟨hT₀, hreach⟩ := witness_reaches_polylogHorizon6 init hε
  have hmem : diamondSamplesPerNode (theoremK pm1 T₀) T₀ ∈
      { c : ℕ | ∃ T : ℕ, 1 ≤ T ∧ witnessReaches init T ε ∧
        diamondSamplesPerNode (theoremK pm1 T) T = c } :=
    ⟨T₀, hT₀, hreach, rfl⟩
  have hsInf : sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm1 T) T)
      (witnessReaches init) ε ≤ (theoremK pm1 T₀ + 3) * T₀ := by
    rw [sampleComplexity_def]
    simpa [diamondSamplesPerNode_apply] using Nat.sInf_le hmem
  have hu1 : 1 ≤ u := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hlog_u : 1 ≤ Real.log u + 1 := by linarith [Real.log_nonneg hu1]
  have hlog_T : Real.log (T₀ : ℝ) + 1 ≤ 59 * (Real.log u + 1) := by
    have h := log_polylogHorizon_add_one_le (m3 := 19) (j := 3) (by decide) C ε
    norm_num at h
    dsimp only [T₀, u]
    rw [polylogHorizon6_def]
    exact h
  have hK_le : (theoremK pm1 T₀ : ℝ) + 3 ≤ (59 * pm1.kLogFactor + 3) * (Real.log u + 1) := by
    have hk := theoremK_le pm1 hlo1.μ_g_pos hlo1.L_g_nonneg hlo1.C_gxy_pos hup1.C_fy_nonneg hT₀
    calc (theoremK pm1 T₀ : ℝ) + 3
        ≤ pm1.kLogFactor * (Real.log (T₀ : ℝ) + 1) + 3 := by linarith
      _ ≤ pm1.kLogFactor * (59 * (Real.log u + 1)) + 3 * (Real.log u + 1) := by gcongr; linarith
      _ = (59 * pm1.kLogFactor + 3) * (Real.log u + 1) := by ring
  have hT₀_le : (T₀ : ℝ) ≤ (2 : ℝ) ^ 58 * u * (Real.log u + 1) ^ 9 := polylogHorizon6_le C ε
  have hsInfR : (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm1 T) T)
      (witnessReaches init) ε : ℝ) ≤ ((theoremK pm1 T₀ : ℝ) + 3) * (T₀ : ℝ) := by
    exact_mod_cast hsInf
  have hsamp : (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm1 T) T)
      (witnessReaches init) ε : ℝ) ≤
      (2 : ℝ) ^ 58 * (59 * pm1.kLogFactor + 3) * u * (Real.log u + 1) ^ 10 := by
    calc (sampleComplexity _ _ ε : ℝ)
        ≤ ((theoremK pm1 T₀ : ℝ) + 3) * (T₀ : ℝ) := hsInfR
      _ ≤ ((59 * pm1.kLogFactor + 3) * (Real.log u + 1)) *
            ((2 : ℝ) ^ 58 * u * (Real.log u + 1) ^ 9) :=
          mul_le_mul hK_le hT₀_le (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ 58 * (59 * pm1.kLogFactor + 3) * u * (Real.log u + 1) ^ 10 := by ring
  obtain ⟨hu_le, hlog_le⟩ := max_div_rpow_and_log_le hε
  have h1u : 0 ≤ Real.log u + 1 := by linarith
  have h1e : 0 ≤ Real.log (max 1 (1 / ε)) + 1 := by
    linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / ε))]
  refine ⟨⟨T₀, hT₀, hreach⟩, ?_⟩
  calc (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm1 T) T)
          (witnessReaches init) ε : ℝ)
      ≤ (2 : ℝ) ^ 58 * (59 * pm1.kLogFactor + 3) * u * (Real.log u + 1) ^ 10 := hsamp
    _ ≤ (2 : ℝ) ^ 58 * (59 * pm1.kLogFactor + 3) *
          (max 1 C ^ (3 / 2 : ℝ) * max 1 (1 / ε) ^ (3 / 2 : ℝ)) *
          (A * (Real.log (max 1 (1 / ε)) + 1)) ^ 10 := by gcongr
    _ = ((2 : ℝ) ^ 58 * (59 * pm1.kLogFactor + 3) * max 1 C ^ (3 / 2 : ℝ) * A ^ 10) *
          max 1 (1 / ε) ^ (3 / 2 : ℝ) * (Real.log (max 1 (1 / ε)) + 1) ^ 10 := by ring

/-- Specialized `Õ(ε^{-3/2})` witness complexity bounds for `0 < ε ≤ 1`. -/
theorem witness_complexity_of_le_one (init : DiamondInit (Fin 3) ℝ ℝ) :
    ∃ C_comm > 0, ∃ C_samp > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (∃ T : ℕ, 1 ≤ T ∧ witnessReaches init T ε) ∧
        (commComplexity diamondCommRounds (witnessReaches init) ε : ℝ) ≤
          C_comm * ε ^ (-(3 / 2 : ℝ)) * (Real.log (1 / ε) + 1) ^ 9 ∧
        (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK (witnessParams 1) T) T)
            (witnessReaches init) ε : ℝ) ≤
          C_samp * ε ^ (-(3 / 2 : ℝ)) * (Real.log (1 / ε) + 1) ^ 10 := by
  obtain ⟨C_comm, hCc, hcomm⟩ := witness_comm_complexity init
  obtain ⟨C_samp, hCs, hsamp⟩ := witness_sample_complexity init
  refine ⟨C_comm, hCc, C_samp, hCs, fun {ε} hε hε1 ↦ ?_⟩
  have h1e : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
  have hmax : max 1 (1 / ε) = 1 / ε := max_eq_right h1e
  have hrpow : (1 / ε) ^ (3 / 2 : ℝ) = ε ^ (-(3 / 2 : ℝ)) := by
    rw [one_div, Real.rpow_neg hε.le, Real.inv_rpow hε.le]
  obtain ⟨hex, hcommε⟩ := hcomm hε
  obtain ⟨_, hsampε⟩ := hsamp hε
  refine ⟨hex, ?_, ?_⟩
  · simpa only [hmax, hrpow] using hcommε
  · simpa only [hmax, hrpow] using hsampε

/-- Joint non-vacuity and non-degeneracy certificate confirming that every assumption of
`arXiv:2212.02376v4`, nontrivial network contraction, heterogeneity, stochasticity, initial
consensus/lower-level gaps, and `Õ(T^{-2/3})` / `Õ(ε^{-3/2})` guarantees hold simultaneously on
the 3-agent witness. -/
theorem witness_joint_satisfiability :
    0 < witnessNet.lam ∧ witnessNet.lam < 1 ∧
      (∀ K : ℕ, UpperLevelAssumption witnessProblem.f (witnessParams K) ∧
        LowerLevelAssumption witnessProblem.g (witnessParams K) ∧
        (witnessParams K).μ_g < (witnessParams K).L_g ∧
        0 < (witnessParams K).L_f ∧
        StochasticObjAssumption witnessFStoch witnessGStoch (witnessParams K)) ∧
      StochasticBilevelOracle witnessProblem witnessPiF witnessPiG witnessFStoch witnessGStoch ∧
      (∀ K : ℕ, [NeZero K] → StochasticGradAssumption witnessProblem witnessPiF witnessPiG
        witnessFStoch witnessGStoch (witnessParams K) K) ∧
      (∀ x : ℝ, (-2 : ℝ) ≤ witnessProblem.globalUpperObj x) ∧
      witnessProblem.f 0 0 (Real.pi / 2) ≠ witnessProblem.f 1 0 (Real.pi / 2) ∧
      witnessFStoch 0 0 (Real.pi / 2) 0 ≠ witnessFStoch 0 1 (Real.pi / 2) 0 ∧
      witnessGStoch 0 0 0 (Real.pi / 2) ≠ witnessGStoch 0 1 0 (Real.pi / 2) ∧
      0 < ‖witnessInit.x0 - Matrix.consensusBroadcast (Matrix.consensusMean witnessInit.x0)‖ ^ 2 ∧
      0 < ‖witnessInit.y0 - witnessProblem.yStarStack witnessInit.x0‖ ^ 2 ∧
      (∀ T : ℕ, 1 ≤ T →
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            ∫ ω, witnessProblem.stationaryPointMetric
                ((theorem1Iter witnessNet witnessFStoch witnessGStoch (witnessParams 1)
                  witnessInit T ω t).x)
                ((theorem1Iter witnessNet witnessFStoch witnessGStoch (witnessParams 1)
                  witnessInit T ω t).y)
              ∂algMeasure T witnessPiF witnessPiG (theoremK (witnessParams 1) T) ≤
          witnessTotalCoeff witnessInit * (Real.log (T : ℝ) + 1) ^ 6 /
            (T : ℝ) ^ (2 / 3 : ℝ)) ∧
      (∃ C_comm > 0, ∃ C_samp > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        (∃ T : ℕ, 1 ≤ T ∧ witnessReaches witnessInit T ε) ∧
          (commComplexity diamondCommRounds (witnessReaches witnessInit) ε : ℝ) ≤
            C_comm * ε ^ (-(3 / 2 : ℝ)) * (Real.log (1 / ε) + 1) ^ 9 ∧
          (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK (witnessParams 1) T) T)
              (witnessReaches witnessInit) ε : ℝ) ≤
            C_samp * ε ^ (-(3 / 2 : ℝ)) * (Real.log (1 / ε) + 1) ^ 10) := by
  refine ⟨witnessNet_lam_pos, witnessNet_lam_lt_one,
    fun K ↦ ⟨witness_upperLevel K, witness_lowerLevel K, witness_μ_g_lt_L_g K,
      witness_L_f_pos K, witness_stochObj K⟩,
    witness_oracle, fun K _ ↦ witness_stochGrad K, witness_globalUpperObj_ge,
    witness_heterogeneous, witness_stochastic_f, witness_stochastic_g,
    witnessInit_disagreement_pos, witnessInit_lowerLevelError_pos,
    fun T hT ↦ witness_theorem1_rate witnessInit hT, witness_complexity_of_le_one witnessInit⟩

end WitnessConvergenceAndComplexity

end Papers.arxiv_2212_02376
