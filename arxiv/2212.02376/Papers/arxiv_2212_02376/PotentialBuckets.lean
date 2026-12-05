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

public import Papers.arxiv_2212_02376.MomentumTracking
public import Papers.arxiv_2212_02376.StepSizeSchedule

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyapunov Potential Bucket Inequalities (`arXiv:2212.02376v1`)

Pointwise norm-square identities, integrability of per-agent lower-level gradient and bias sums,
and the pointwise bucket-cancellation bound for the Step-6 Lyapunov potential descent of
`arXiv:2212.02376v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.sum_norm_sub_mean_eq`: rewrites agent-wise consensus deviations as
  the stacked `PiLp` norm squared.
* `Papers.arxiv_2212_02376.sum_norm_yStar_sub_y_eq`: rewrites agent-wise lower-level tracking
  errors as the stacked `PiLp` norm squared.
* `Papers.arxiv_2212_02376.integrable_sum_partialGradY_sq`: integrability of the agent-wise
  lower-level gradient norm-squared sum at step `t`.
* `Papers.arxiv_2212_02376.integrable_sum_biasVec_sq`: integrability of the agent-wise
  hypergradient bias norm-squared sum at step `t`.
* `Papers.arxiv_2212_02376.descent_buckets_pointwise`: algebraic cancellation of the seven
  Lyapunov descent buckets (`Y_t`, `Ū_t`, `G_t`, `U_t`, `X_t`, `EF_t`, `EG_t`) under the
  `alphaMax` step-size ceiling.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v1`:

* `Sec5_ConvergenceAnalysis.tex:286-306` (`\label{lemma:descent_potential_function}`, Step 6):
  `sum_norm_sub_mean_eq`, `sum_norm_yStar_sub_y_eq`, `integrable_sum_partialGradY_sq`,
  `integrable_sum_biasVec_sq`, `descent_buckets_pointwise`.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

section PotentialBuckets

/-- Stacked `PiLp` norm-squared identity for consensus deviations. -/
theorem sum_norm_sub_mean_eq {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : StackVec ι V) :
    ∑ i : ι, ‖Matrix.consensusMean x - x i‖ ^ 2 =
      ‖x - Matrix.consensusBroadcast (Matrix.consensusMean x)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, Matrix.consensusBroadcast_apply, norm_sub_rev]

/-- Stacked `PiLp` norm-squared identity for lower-level tracking errors. -/
theorem sum_norm_yStar_sub_y_eq {ι E F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {P : DecentralizedBilevelProblem ι E F} (x : StackVec ι E) (y : StackVec ι F) :
    ∑ i : ι, ‖P.yStar i (x i) - y i‖ ^ 2 = ‖y - P.yStarStack x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, DecentralizedBilevelProblem.yStarStack_apply, norm_sub_rev]

private lemma buckets_Ubar_G_U_le {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f g : ι → E → F → ℝ} {pm : BilevelParams} {K m : ℕ} [NeZero K]
    (hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (hm_pos : 0 < m)
    {lam α α' β η γ : ℝ} (h1lam : 0 < 1 - lam) (hα_pos : 0 < α) (hα'_pos : 0 < α')
    (hα_le : α ≤ pm.alphaMax m K lam) (hβ_eq : β = pm.cBeta m * α)
    (h1η_le1 : (1 - η) ^ 2 ≤ 1) (h1γ_le1 : (1 - γ) ^ 2 ≤ 1) (hdiv_succ : α / α' ≤ 4 / 3) :
    (-(α / 2 - pm.L_l * α ^ 2 / 2) +
      (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) * (4 * α ^ 2 * (m : ℝ)) +
      (pm.cBarU m K / (1 - lam)) * (24 * pm.L_K_sq K * (m : ℝ) * α ^ 2) +
      4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarEta m K * α) +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarGamma m * α) ≤ 0) ∧
    (-(pm.cBarY m * β / (pm.μ_g + pm.L_g)) +
      (pm.cBarU m K / (1 - lam)) * (12 * pm.L_K_sq K * β ^ 2) +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) +
      8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 / (pm.cBarGamma m * α) ≤ 0) ∧
    (-(1 - lam) * pm.cBarU m K +
      (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) * (4 * α ^ 2) +
      cBarX lam α' * (1 - lam)⁻¹ * α ^ 2 +
      (pm.cBarU m K / (1 - lam)) * (24 * pm.L_K_sq K * α ^ 2) +
      4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2) / (pm.cBarEta m K * α) +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2) / (pm.cBarGamma m * α) ≤ 0) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hμ := hlo.μ_g_pos
  have hL : 0 < pm.L_g := hμ.trans hμL
  have hLy := pm.L_y_pos hlo
  have hLl := pm.L_l_pos hlo hLf
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hLK := pm.L_K_sq_pos hup hlo hμL hLf K
  have hcY := pm.cBarY_pos hlo hLf hm_pos
  have hcB := pm.cBeta_pos hlo hμL hLf hm_pos
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  have hcG := pm.cBarGamma_pos hlo hμL m
  have hcU := pm.cBarU_pos hup hlo hμL hLf m K
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  -- Ū_t (`‖consensusMean st.u‖ ^ 2`) bucket
  have hUbar_le : -(α / 2 - pm.L_l * α ^ 2 / 2) +
      (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) * (4 * α ^ 2 * (m : ℝ)) +
      (pm.cBarU m K / (1 - lam)) * (24 * pm.L_K_sq K * (m : ℝ) * α ^ 2) +
      4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarEta m K * α) +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarGamma m * α) ≤ 0 := by
    have ht0 : pm.L_l * α ^ 2 / 2 ≤ α / 10 := by
      have hb6 := hα_le.trans (alphaMax_le_b6 pm m K lam)
      have h1 : (5 * pm.L_l) * α ≤ 1 := (le_div_iff₀' (by positivity : 0 < 5 * pm.L_l)).mp hb6
      have hmul : pm.L_l * α ≤ 1 / 5 := by
        linarith only [h1, show (5 * pm.L_l) * α = 5 * (pm.L_l * α) by ring]
      calc pm.L_l * α ^ 2 / 2 = (pm.L_l * α) * α / 2 := by ring
        _ ≤ (1 / 5) * α / 2 := by gcongr
        _ = α / 10 := by ring
    have ht1 : 2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * (4 * α ^ 2 * (m : ℝ)) ≤ α / 10 := by
      have hid : 2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * (4 * α ^ 2 * (m : ℝ)) =
          (8 * pm.cBarY m * pm.L_y ^ 2 * (m : ℝ) / (pm.cBeta m * pm.L_mu_g)) * α := by
        rw [hβ_eq]; field_simp [hcB.ne', hLmu.ne', hα_pos.ne']; ring
      rw [hid]
      calc _ ≤ (1 / 10 : ℝ) * α :=
            mul_le_mul_of_nonneg_right (eight_cBarY_L_y_sq_m_div_le_tenth hlo hμL hLf hm_pos)
              hα_pos.le
        _ = α / 10 := by ring
    have ht2 : pm.cBarU m K / (1 - lam) * (24 * pm.L_K_sq K * (m : ℝ) * α ^ 2) ≤ α / 10 := by
      have hb9 := hα_le.trans (alphaMax_le_b9 pm m K lam)
      have h1 : 240 * pm.cBarU m K * pm.L_K_sq K * (m : ℝ) * α ≤ 1 - lam :=
        (le_div_iff₀' (by positivity)).mp hb9
      have h2 : pm.cBarU m K / (1 - lam) * (24 * pm.L_K_sq K * (m : ℝ) * α ^ 2) =
          ((240 * pm.cBarU m K * pm.L_K_sq K * (m : ℝ) * α) / (1 - lam)) * (α / 10) := by
        field_simp [h1lam.ne']; ring
      rw [h2]
      calc _ ≤ ((1 - lam) / (1 - lam)) * (α / 10) := by gcongr
        _ = α / 10 := by rw [div_self h1lam.ne', one_mul]
    have ht3 : 4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarEta m K * α) ≤
        α / 10 := by
      calc 4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarEta m K * α)
          ≤ 4 * 1 * pm.L_K_sq K * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarEta m K * α) := by gcongr
        _ ≤ 16 * pm.L_K_sq K * (m : ℝ) * α ^ 2 / (160 * pm.L_K_sq K * (m : ℝ) * α) := by
            rw [mul_one, show 4 * pm.L_K_sq K * (4 * α ^ 2 * (m : ℝ)) =
              16 * pm.L_K_sq K * (m : ℝ) * α ^ 2 by ring]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right (cBarEta_ge_160 pm m K) hα_pos.le)
        _ = α / 10 := by field_simp [hLK.ne', hmR.ne', hα_pos.ne']; ring
    have ht4 : 4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarGamma m * α) ≤
        α / 10 := by
      calc 4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarGamma m * α)
          ≤ 4 * 1 * pm.L_g ^ 2 * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarGamma m * α) := by gcongr
        _ ≤ 16 * pm.L_g ^ 2 * (m : ℝ) * α ^ 2 / (160 * pm.L_g ^ 2 * (m : ℝ) * α) := by
            rw [mul_one, show 4 * pm.L_g ^ 2 * (4 * α ^ 2 * (m : ℝ)) =
              16 * pm.L_g ^ 2 * (m : ℝ) * α ^ 2 by ring]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right (cBarGamma_ge_160 pm m) hα_pos.le)
        _ = α / 10 := by field_simp [hL.ne', hmR.ne', hα_pos.ne']; ring
    have hhalf : 5 * (α / 10) = α / 2 := by ring
    linarith only [ht0, ht1, ht2, ht3, ht4, hhalf]
  -- G_t (`∑ ‖∇_y g_i‖²`) bucket
  have hG_le : -(pm.cBarY m * β / (pm.μ_g + pm.L_g)) +
      (pm.cBarU m K / (1 - lam)) * (12 * pm.L_K_sq K * β ^ 2) +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) +
      8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 / (pm.cBarGamma m * α) ≤ 0 := by
    have hsum_pos : 0 < pm.μ_g + pm.L_g := add_pos hμ hL
    have ht1 : pm.cBarU m K / (1 - lam) * (12 * pm.L_K_sq K * β ^ 2) ≤
        pm.cBarY m * β / (3 * (pm.μ_g + pm.L_g)) := by
      have hb10 := hα_le.trans (alphaMax_le_b10 pm m K lam)
      have h1 : 36 * (pm.μ_g + pm.L_g) * pm.cBarU m K * pm.L_K_sq K * pm.cBeta m * α ≤
          pm.cBarY m * (1 - lam) := (le_div_iff₀' (by positivity)).mp hb10
      have h2 : pm.cBarU m K / (1 - lam) * (12 * pm.L_K_sq K * β ^ 2) =
          (36 * (pm.μ_g + pm.L_g) * pm.cBarU m K * pm.L_K_sq K * pm.cBeta m * α /
            (1 - lam)) * (β / (3 * (pm.μ_g + pm.L_g))) := by
        rw [hβ_eq]; field_simp [h1lam.ne', hsum_pos.ne']; ring
      rw [h2]
      calc _ ≤ (pm.cBarY m * (1 - lam) / (1 - lam)) * (β / (3 * (pm.μ_g + pm.L_g))) := by gcongr
        _ = pm.cBarY m * β / (3 * (pm.μ_g + pm.L_g)) := by
            rw [mul_div_cancel_right₀ _ h1lam.ne']; ring
    have ht2 : 8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) ≤
        pm.cBarY m * β / (3 * (pm.μ_g + pm.L_g)) := by
      calc 8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α)
          ≤ 8 * 1 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) := by gcongr
        _ ≤ 8 * pm.L_K_sq K * β ^ 2 /
              ((24 * (pm.μ_g + pm.L_g) * pm.L_K_sq K * pm.cBeta m / pm.cBarY m) * α) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right (cBarEta_ge_24 pm m K) hα_pos.le)
        _ = pm.cBarY m * β / (3 * (pm.μ_g + pm.L_g)) := by
            rw [hβ_eq]; field_simp [hLK.ne', hcB.ne', hcY.ne', hsum_pos.ne', hα_pos.ne']; ring
    have ht3 : 8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 / (pm.cBarGamma m * α) ≤
        pm.cBarY m * β / (3 * (pm.μ_g + pm.L_g)) := by
      calc 8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 / (pm.cBarGamma m * α)
          ≤ 8 * 1 * pm.L_g ^ 2 * β ^ 2 / (pm.cBarGamma m * α) := by gcongr
        _ ≤ 8 * pm.L_g ^ 2 * β ^ 2 /
              ((24 * (pm.μ_g + pm.L_g) * pm.L_g ^ 2 * pm.cBeta m / pm.cBarY m) * α) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right (cBarGamma_ge_24 pm m) hα_pos.le)
        _ = pm.cBarY m * β / (3 * (pm.μ_g + pm.L_g)) := by
            rw [hβ_eq]; field_simp [hL.ne', hcB.ne', hcY.ne', hsum_pos.ne', hα_pos.ne']; ring
    have hthird : 3 * (pm.cBarY m * β / (3 * (pm.μ_g + pm.L_g))) =
        pm.cBarY m * β / (pm.μ_g + pm.L_g) := by
      field_simp [hsum_pos.ne']
    linarith only [ht1, ht2, ht3, hthird]
  -- U_t bucket
  have hU_le : -(1 - lam) * pm.cBarU m K +
      (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) * (4 * α ^ 2) +
      cBarX lam α' * (1 - lam)⁻¹ * α ^ 2 +
      (pm.cBarU m K / (1 - lam)) * (24 * pm.L_K_sq K * α ^ 2) +
      4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2) / (pm.cBarEta m K * α) +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2) / (pm.cBarGamma m * α) ≤ 0 := by
    have ht1 : 2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * (4 * α ^ 2) ≤
        (1 - lam) * pm.cBarU m K / 5 := by
      have hb3 := hα_le.trans (alphaMax_le_b3 pm m K lam)
      have h1 : 40 * pm.L_y ^ 2 * pm.cBarY m * α ≤
          pm.cBarU m K * (1 - lam) * pm.L_mu_g * pm.cBeta m :=
        (le_div_iff₀' (by positivity)).mp hb3
      have h2 : 2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * (4 * α ^ 2) =
          (40 * pm.L_y ^ 2 * pm.cBarY m * α) / (5 * pm.cBeta m * pm.L_mu_g) := by
        rw [hβ_eq]; field_simp [hcB.ne', hLmu.ne', hα_pos.ne']; ring
      rw [h2]
      calc _ ≤ (pm.cBarU m K * (1 - lam) * pm.L_mu_g * pm.cBeta m) /
              (5 * pm.cBeta m * pm.L_mu_g) := by gcongr
        _ = (1 - lam) * pm.cBarU m K / 5 := by field_simp [hcB.ne', hLmu.ne']
    have ht2 : cBarX lam α' * (1 - lam)⁻¹ * α ^ 2 ≤ (1 - lam) * pm.cBarU m K / 5 := by
      have hb2 := hα_le.trans (alphaMax_le_b2 pm m K lam)
      have h1 : 40 * α ≤ pm.cBarU m K * (1 - lam) ^ 3 := by linarith only [hb2]
      calc cBarX lam α' * (1 - lam)⁻¹ * α ^ 2
          = (6 / (1 - lam) ^ 2) * α * (α / α') := by
            rw [cBarX_apply]; field_simp [h1lam.ne', hα'_pos.ne']
        _ ≤ (6 / (1 - lam) ^ 2) * α * (4 / 3) := by gcongr
        _ = (40 * α) / (5 * (1 - lam) ^ 2) := by field_simp [h1lam.ne']; ring
        _ ≤ (pm.cBarU m K * (1 - lam) ^ 3) / (5 * (1 - lam) ^ 2) := by gcongr
        _ = (1 - lam) * pm.cBarU m K / 5 := by field_simp [h1lam.ne']
    have ht3 : pm.cBarU m K / (1 - lam) * (24 * pm.L_K_sq K * α ^ 2) ≤
        (1 - lam) * pm.cBarU m K / 5 := by
      have hb8 := hα_le.trans (alphaMax_le_b8 pm m K lam)
      have hsq := pow_le_pow_left₀ hα_pos.le hb8 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hmul : 120 * pm.L_K_sq K * α ^ 2 ≤ (1 - lam) ^ 2 :=
        (le_div_iff₀' (by positivity)).mp hsq
      have h2 : pm.cBarU m K / (1 - lam) * (24 * pm.L_K_sq K * α ^ 2) =
          (120 * pm.L_K_sq K * α ^ 2) * pm.cBarU m K / (5 * (1 - lam)) := by
        field_simp [h1lam.ne']; ring
      rw [h2]
      calc _ ≤ (1 - lam) ^ 2 * pm.cBarU m K / (5 * (1 - lam)) := by gcongr
        _ = (1 - lam) * pm.cBarU m K / 5 := by field_simp [h1lam.ne']
    have ht4 : 4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2) / (pm.cBarEta m K * α) ≤
        (1 - lam) * pm.cBarU m K / 5 := by
      have hb4 := hα_le.trans (alphaMax_le_b4 pm m K lam)
      have h1 : 80 * pm.L_K_sq K * α ≤ pm.cBarU m K * (1 - lam) * pm.cBarEta m K :=
        (le_div_iff₀' (by positivity)).mp hb4
      calc 4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2) / (pm.cBarEta m K * α)
          ≤ 4 * 1 * pm.L_K_sq K * (4 * α ^ 2) / (pm.cBarEta m K * α) := by gcongr
        _ = (80 * pm.L_K_sq K * α) / (5 * pm.cBarEta m K) := by
            field_simp [hcE.ne', hα_pos.ne']; ring
        _ ≤ (pm.cBarU m K * (1 - lam) * pm.cBarEta m K) / (5 * pm.cBarEta m K) := by gcongr
        _ = (1 - lam) * pm.cBarU m K / 5 := by field_simp [hcE.ne']
    have ht5 : 4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2) / (pm.cBarGamma m * α) ≤
        (1 - lam) * pm.cBarU m K / 5 := by
      have hb5 := hα_le.trans (alphaMax_le_b5 pm m K lam)
      have h1 : 80 * pm.L_g ^ 2 * α ≤ pm.cBarU m K * (1 - lam) * pm.cBarGamma m :=
        (le_div_iff₀' (by positivity)).mp hb5
      calc 4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2) / (pm.cBarGamma m * α)
          ≤ 4 * 1 * pm.L_g ^ 2 * (4 * α ^ 2) / (pm.cBarGamma m * α) := by gcongr
        _ = (80 * pm.L_g ^ 2 * α) / (5 * pm.cBarGamma m) := by
            field_simp [hcG.ne', hα_pos.ne']; ring
        _ ≤ (pm.cBarU m K * (1 - lam) * pm.cBarGamma m) / (5 * pm.cBarGamma m) := by gcongr
        _ = (1 - lam) * pm.cBarU m K / 5 := by field_simp [hcG.ne']
    have hfifth : 5 * ((1 - lam) * pm.cBarU m K / 5) = (1 - lam) * pm.cBarU m K := by ring
    linarith only [ht1, ht2, ht3, ht4, ht5, hfifth]
  exact ⟨hUbar_le, hG_le, hU_le⟩

private lemma buckets_X_EF_EG_le {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f g : ι → E → F → ℝ} {pm : BilevelParams} {K m : ℕ} [NeZero K]
    (hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (hm_pos : 0 < m)
    {lam α α' α_prev β η γ : ℝ} (hlam1 : lam ≤ 1) (h1lam : 0 < 1 - lam)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hα'_pos : 0 < α') (hα_prev_pos : 0 < α_prev)
    (hα_le : α ≤ pm.alphaMax m K lam) (hα_b11 : α ≤ (1 - lam) / 2)
    (hβ_eq : β = pm.cBeta m * α) (hη_eq : η = pm.cEta m K * α ^ 2)
    (hγ_eq : γ = pm.cGamma m K * α ^ 2) (hη_le1 : η ≤ 1) (h1η_sq : (1 - η) ^ 2 ≤ 1 - η)
    (h1η_le1 : (1 - η) ^ 2 ≤ 1) (h1γ_sq : (1 - γ) ^ 2 ≤ 1 - γ) (h1γ_le1 : (1 - γ) ^ 2 ≤ 1)
    (hinv_1lam_2α : 1 / (1 - lam) ≤ 1 / (2 * α))
    (hinv_succ_nn : 0 ≤ 1 / α' - 1 / α) (hinv_succ : 1 / α' - 1 / α ≤ α ^ 2 / 3)
    (hinv_prev : 1 / α - 1 / α_prev ≤ α ^ 2) :
    (2 * pm.L_l ^ 2 * α / (m : ℝ) +
      2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * 8 +
      (cBarX lam α' * lam - cBarX lam α) +
      pm.cBarU m K / (1 - lam) * (48 * pm.L_K_sq K) +
      4 * (1 - η) ^ 2 * pm.L_K_sq K * 8 / (pm.cBarEta m K * α) +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * 8 / (pm.cBarGamma m * α) ≤ -(1 / (1 - lam))) ∧
    (2 * α / (m : ℝ) + pm.cBarU m K / (1 - lam) * (3 * η ^ 2) +
      (1 - η) ^ 2 / (pm.cBarEta m K * α) - 1 / (pm.cBarEta m K * α_prev) ≤ 0) ∧
    (pm.cBarY m * β / pm.L_mu_g +
      pm.cBarU m K / (1 - lam) * (12 * pm.L_K_sq K * β ^ 2) +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) +
      (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) / (pm.cBarGamma m * α) -
      1 / (pm.cBarGamma m * α_prev) ≤ 0) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hL : 0 < pm.L_g := hlo.μ_g_pos.trans hμL
  have hLl := pm.L_l_pos hlo hLf
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hLK := pm.L_K_sq_pos hup hlo hμL hLf K
  have hcB := pm.cBeta_pos hlo hμL hLf hm_pos
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  have hcG := pm.cBarGamma_pos hlo hμL m
  have hcU := pm.cBarU_pos hup hlo hμL hLf m K
  have hcEta := pm.cEta_pos hup hlo hμL hLf hm_pos K
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hα_b7 : α ^ 2 ≤ α * (1 / (3 * pm.L_f)) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hα_le.trans (alphaMax_le_b7 pm m K lam)) hα_pos.le
  -- X_t bucket
  have hX_le : 2 * pm.L_l ^ 2 * α / (m : ℝ) +
      2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * 8 +
      (cBarX lam α' * lam - cBarX lam α) +
      pm.cBarU m K / (1 - lam) * (48 * pm.L_K_sq K) +
      4 * (1 - η) ^ 2 * pm.L_K_sq K * 8 / (pm.cBarEta m K * α) +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * 8 / (pm.cBarGamma m * α) ≤ -(1 / (1 - lam)) := by
    have ht1 : 2 * pm.L_l ^ 2 * α / (m : ℝ) ≤ 1 / α := by
      have hb1 := hα_le.trans (alphaMax_le_b1 pm m K lam)
      have hsq := pow_le_pow_left₀ hα_pos.le hb1 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have h1 : 2 * pm.L_l ^ 2 * α ^ 2 ≤ (m : ℝ) :=
        (le_div_iff₀' (by positivity : 0 < 2 * pm.L_l ^ 2)).mp hsq
      calc 2 * pm.L_l ^ 2 * α / (m : ℝ)
          = (2 * pm.L_l ^ 2 * α ^ 2) / ((m : ℝ) * α) := by field_simp [hmR.ne', hα_pos.ne']
        _ ≤ (m : ℝ) / ((m : ℝ) * α) := by gcongr
        _ = 1 / α := by field_simp [hmR.ne']
    have ht2 : 2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * 8 ≤ 1 / α := by
      have hid : 2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * 8 =
          (16 * pm.cBarY m * pm.L_y ^ 2 / (pm.cBeta m * pm.L_mu_g)) / α := by
        rw [hβ_eq]; field_simp [hcB.ne', hLmu.ne', hα_pos.ne']; ring
      rw [hid]
      exact div_le_div_of_nonneg_right (sixteen_cBarY_L_y_sq_div_le_one hlo hμL hLf hm_pos)
        hα_pos.le
    have ht3 : cBarX lam α' * lam - cBarX lam α ≤ -(6 / α) + 1 / α := by
      have hid : cBarX lam α' * lam - cBarX lam α =
          -(6 / α) + 6 * lam / (1 - lam) * (1 / α' - 1 / α) := by
        rw [cBarX_apply, cBarX_apply]
        field_simp [h1lam.ne', hα'_pos.ne', hα_pos.ne']
        ring
      have h3 : 6 * lam / (1 - lam) * (1 / α' - 1 / α) ≤ 1 / α := by
        calc 6 * lam / (1 - lam) * (1 / α' - 1 / α)
            ≤ 6 * 1 / (1 - lam) * (α ^ 2 / 3) :=
              mul_le_mul (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlam1 (by norm_num)) h1lam.le)
                hinv_succ hinv_succ_nn (by positivity)
          _ = 2 * α * (α / (1 - lam)) := by ring
          _ ≤ 2 * 1 * (1 / 2) := by
              have hdiv : α / (1 - lam) ≤ 1 / 2 :=
                (div_le_iff₀ h1lam).mpr (by linarith only [hα_b11])
              exact mul_le_mul (by linarith only [hα_le1]) hdiv
                (div_nonneg hα_pos.le h1lam.le) (by norm_num)
          _ = 1 := by ring
          _ ≤ 1 / α := (one_le_div hα_pos).mpr hα_le1
      linarith only [hid, h3]
    have ht4 : pm.cBarU m K / (1 - lam) * (48 * pm.L_K_sq K) ≤ 1 / (1 - lam) := by
      have h48 := cBarU_mul_48_le_one pm m K hLK
      calc pm.cBarU m K / (1 - lam) * (48 * pm.L_K_sq K)
          = (48 * pm.cBarU m K * pm.L_K_sq K) / (1 - lam) := by ring
        _ ≤ 1 / (1 - lam) := by gcongr
    have ht5 : 4 * (1 - η) ^ 2 * pm.L_K_sq K * 8 / (pm.cBarEta m K * α) ≤ 1 / α := by
      calc 4 * (1 - η) ^ 2 * pm.L_K_sq K * 8 / (pm.cBarEta m K * α)
          ≤ 4 * 1 * pm.L_K_sq K * 8 / (pm.cBarEta m K * α) := by gcongr
        _ ≤ pm.cBarEta m K / (pm.cBarEta m K * α) := by
            rw [mul_one, show 4 * pm.L_K_sq K * 8 = 32 * pm.L_K_sq K by ring]
            exact div_le_div_of_nonneg_right (cBarEta_ge_32 pm m K) (by positivity)
        _ = 1 / α := by field_simp [hcE.ne']
    have ht6 : 4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * 8 / (pm.cBarGamma m * α) ≤ 1 / α := by
      calc 4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * 8 / (pm.cBarGamma m * α)
          ≤ 4 * 1 * pm.L_g ^ 2 * 8 / (pm.cBarGamma m * α) := by gcongr
        _ ≤ pm.cBarGamma m / (pm.cBarGamma m * α) := by
            rw [mul_one, show 4 * pm.L_g ^ 2 * 8 = 32 * pm.L_g ^ 2 by ring]
            exact div_le_div_of_nonneg_right (cBarGamma_ge_32 pm m) (by positivity)
        _ = 1 / α := by field_simp [hcG.ne']
    have hfin : -(1 / α) + 1 / (1 - lam) ≤ -(1 / (1 - lam)) := by
      have h2 : 2 * (1 / (2 * α)) = 1 / α := by field_simp [hα_pos.ne']
      linarith only [hinv_1lam_2α, h2]
    have h6 : 6 / α = 6 * (1 / α) := by ring
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6, hfin, h6]
  -- EF_t bucket
  have hEF_le : 2 * α / (m : ℝ) + pm.cBarU m K / (1 - lam) * (3 * η ^ 2) +
      (1 - η) ^ 2 / (pm.cBarEta m K * α) - 1 / (pm.cBarEta m K * α_prev) ≤ 0 := by
    have hη_prev : (1 - η) ^ 2 / (pm.cBarEta m K * α) - 1 / (pm.cBarEta m K * α_prev) ≤
        α ^ 2 / pm.cBarEta m K - pm.cEta m K * α / pm.cBarEta m K := by
      have h1 : (1 - η) ^ 2 / (pm.cBarEta m K * α) - 1 / (pm.cBarEta m K * α_prev) ≤
          (1 - η) / (pm.cBarEta m K * α) - 1 / (pm.cBarEta m K * α_prev) := by gcongr
      have h2 : (1 - η) / (pm.cBarEta m K * α) - 1 / (pm.cBarEta m K * α_prev) =
          (1 / α - 1 / α_prev) / pm.cBarEta m K - pm.cEta m K * α / pm.cBarEta m K := by
        rw [hη_eq]; field_simp [hcE.ne', hα_pos.ne', hα_prev_pos.ne']; ring
      have h3 : (1 / α - 1 / α_prev) / pm.cBarEta m K ≤ α ^ 2 / pm.cBarEta m K :=
        div_le_div_of_nonneg_right hinv_prev hcE.le
      linarith only [h1, h2, h3]
    have hα_b7_E : α ^ 2 / pm.cBarEta m K ≤ α / (3 * pm.L_f * pm.cBarEta m K) := by
      calc α ^ 2 / pm.cBarEta m K
          ≤ (α * (1 / (3 * pm.L_f))) / pm.cBarEta m K := div_le_div_of_nonneg_right hα_b7 hcE.le
        _ = α / (3 * pm.L_f * pm.cBarEta m K) := by ring
    have hη_1lam : pm.cBarU m K / (1 - lam) * (3 * η ^ 2) ≤
        3 * pm.cBarU m K * pm.cEta m K * α := by
      have hprod : η * (α / (1 - lam)) ≤ 1 := by
        have hdiv : α / (1 - lam) ≤ 1 / 2 := (div_le_iff₀ h1lam).mpr (by linarith only [hα_b11])
        have hm1 : η * (α / (1 - lam)) ≤ 1 * (1 / 2) :=
          mul_le_mul hη_le1 hdiv (div_nonneg hα_pos.le h1lam.le) zero_le_one
        linarith only [hm1]
      calc pm.cBarU m K / (1 - lam) * (3 * η ^ 2)
          = (3 * pm.cBarU m K * pm.cEta m K * α) * (η * (α / (1 - lam))) := by
            rw [hη_eq]; field_simp [h1lam.ne']
        _ ≤ (3 * pm.cBarU m K * pm.cEta m K * α) * 1 := by gcongr
        _ = 3 * pm.cBarU m K * pm.cEta m K * α := mul_one _
    have hlin : 2 * α / (m : ℝ) + α / (3 * pm.L_f * pm.cBarEta m K) +
        3 * pm.cBarU m K * pm.cEta m K * α - pm.cEta m K * α / pm.cBarEta m K = 0 := by
      have hid' : pm.cEta m K / pm.cBarEta m K - 3 * pm.cBarU m K * pm.cEta m K =
          2 / (m : ℝ) + 1 / (3 * pm.L_f * pm.cBarEta m K) :=
        cEta_identity hup hlo hμL hLf hm_pos K
      calc 2 * α / (m : ℝ) + α / (3 * pm.L_f * pm.cBarEta m K) +
            3 * pm.cBarU m K * pm.cEta m K * α - pm.cEta m K * α / pm.cBarEta m K
          = α * (2 / (m : ℝ) + 1 / (3 * pm.L_f * pm.cBarEta m K)) -
            α * (pm.cEta m K / pm.cBarEta m K - 3 * pm.cBarU m K * pm.cEta m K) := by ring
        _ = 0 := by rw [← hid', sub_self]
    linarith only [hη_prev, hα_b7_E, hη_1lam, hlin]
  -- EG_t bucket
  have hEG_le : pm.cBarY m * β / pm.L_mu_g +
      pm.cBarU m K / (1 - lam) * (12 * pm.L_K_sq K * β ^ 2) +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) +
      (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) / (pm.cBarGamma m * α) -
      1 / (pm.cBarGamma m * α_prev) ≤ 0 := by
    have h1γ_prod : (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) ≤
        (1 - γ) + 8 * pm.L_g ^ 2 * β ^ 2 := by
      have hadd : (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) =
          (1 - γ) ^ 2 + (1 - γ) ^ 2 * (8 * pm.L_g ^ 2 * β ^ 2) := by ring
      have hmul := mul_le_mul_of_nonneg_right h1γ_le1 (by positivity : 0 ≤ 8 * pm.L_g ^ 2 * β ^ 2)
      linarith only [hadd, hmul, h1γ_sq]
    have hγ_prev : (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) / (pm.cBarGamma m * α) -
        1 / (pm.cBarGamma m * α_prev) ≤
        α ^ 2 / pm.cBarGamma m - pm.cGamma m K * α / pm.cBarGamma m +
          8 * pm.L_g ^ 2 * pm.cBeta m ^ 2 * α / pm.cBarGamma m := by
      have h1 : (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) / (pm.cBarGamma m * α) -
          1 / (pm.cBarGamma m * α_prev) ≤
          ((1 - γ) + 8 * pm.L_g ^ 2 * β ^ 2) / (pm.cBarGamma m * α) -
            1 / (pm.cBarGamma m * α_prev) := by gcongr
      have h2 : ((1 - γ) + 8 * pm.L_g ^ 2 * β ^ 2) / (pm.cBarGamma m * α) -
          1 / (pm.cBarGamma m * α_prev) =
          (1 / α - 1 / α_prev) / pm.cBarGamma m - pm.cGamma m K * α / pm.cBarGamma m +
            8 * pm.L_g ^ 2 * pm.cBeta m ^ 2 * α / pm.cBarGamma m := by
        rw [hγ_eq, hβ_eq]; field_simp [hcG.ne', hα_pos.ne', hα_prev_pos.ne']; ring
      have h3 : (1 / α - 1 / α_prev) / pm.cBarGamma m ≤ α ^ 2 / pm.cBarGamma m :=
        div_le_div_of_nonneg_right hinv_prev hcG.le
      linarith only [h1, h2, h3]
    have hα_b7_G : α ^ 2 / pm.cBarGamma m ≤ α / (3 * pm.L_f * pm.cBarGamma m) := by
      calc α ^ 2 / pm.cBarGamma m
          ≤ (α * (1 / (3 * pm.L_f))) / pm.cBarGamma m := div_le_div_of_nonneg_right hα_b7 hcG.le
        _ = α / (3 * pm.L_f * pm.cBarGamma m) := by ring
    have ht_1lam : pm.cBarU m K / (1 - lam) * (12 * pm.L_K_sq K * β ^ 2) ≤
        12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2 * α := by
      have hdiv : α / (1 - lam) ≤ 1 := by
        have h : α / (1 - lam) ≤ 1 / 2 := (div_le_iff₀ h1lam).mpr (by linarith only [hα_b11])
        linarith only [h]
      calc pm.cBarU m K / (1 - lam) * (12 * pm.L_K_sq K * β ^ 2)
          = (12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2 * α) * (α / (1 - lam)) := by
            rw [hβ_eq]; field_simp [h1lam.ne']
        _ ≤ (12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2 * α) * 1 := by gcongr
        _ = 12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2 * α := mul_one _
    have ht_η : 8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) ≤
        8 * pm.L_K_sq K * pm.cBeta m ^ 2 * α / pm.cBarEta m K := by
      calc 8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α)
          ≤ 8 * 1 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) := by gcongr
        _ = 8 * pm.L_K_sq K * pm.cBeta m ^ 2 * α / pm.cBarEta m K := by
            rw [mul_one, hβ_eq]; field_simp [hcE.ne', hα_pos.ne']
    have hcGam_mul := mul_le_mul_of_nonneg_left
      (cGamma_ge_bound hup hlo hμL hLf hm_pos K) hα_pos.le
    have hlin1 : α * ((1 / (3 * pm.L_f) + 8 * pm.L_g ^ 2 * pm.cBeta m ^ 2) / pm.cBarGamma m +
        pm.cBeta m * pm.cBarY m / pm.L_mu_g + 8 * pm.L_K_sq K * pm.cBeta m ^ 2 / pm.cBarEta m K +
        12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2) =
        α / (3 * pm.L_f * pm.cBarGamma m) + 8 * pm.L_g ^ 2 * pm.cBeta m ^ 2 * α / pm.cBarGamma m +
        pm.cBarY m * (pm.cBeta m * α) / pm.L_mu_g +
        8 * pm.L_K_sq K * pm.cBeta m ^ 2 * α / pm.cBarEta m K +
        12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2 * α := by ring
    have hlin2 : α * (pm.cGamma m K / pm.cBarGamma m) =
        pm.cGamma m K * α / pm.cBarGamma m := by ring
    have hβterm : pm.cBarY m * β / pm.L_mu_g = pm.cBarY m * (pm.cBeta m * α) / pm.L_mu_g := by
      rw [hβ_eq]
    linarith only [hβterm, hγ_prev, hα_b7_G, ht_1lam, ht_η, hcGam_mul, hlin1, hlin2]
  exact ⟨hX_le, hEF_le, hEG_le⟩

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Integrability of the sum of squared lower-level partial gradients at step `t`. -/
theorem integrable_sum_partialGradY_sq
    {P : DecentralizedBilevelProblem ι E F} (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K] (sched : DiamondSchedule) (init : DiamondInit ι E F)
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ ∑ i : ι, ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_finsetSum Finset.univ fun i _ ↦
    integrable_norm_partialGradY_sq net sched init hlo hμL horacle hsf hsg ht i

/-- Integrability of the sum of squared hypergradient bias vectors at step `t`. -/
theorem integrable_sum_biasVec_sq
    {P : DecentralizedBilevelProblem ι E F} (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K] (sched : DiamondSchedule) (init : DiamondInit ι E F)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_finsetSum Finset.univ fun i _ ↦
    integrable_norm_biasVec_sq net sched init hup hlo hμL horacle hsf hsg ht i

/-- Pointwise bucket cancellation inequality for one-step Lyapunov potential descent. -/
theorem descent_buckets_pointwise
    [Nonempty ι] {P : DecentralizedBilevelProblem ι E F} (net : ConsensusNetwork ι)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ) (ω_shift : ℝ)
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (hlam : net.lam < 1) (hω : 2 ≤ ω_shift)
    (hα_max : alphaSeq ω_shift 0 ≤ pm.alphaMax (Fintype.card ι) K net.lam)
    (t : ℕ) (st : DiamondState ι E F) :
    let m := Fintype.card ι
    let sched := pm.theoremSchedule m K ω_shift
    let α := alphaSeq ω_shift t
    let α' := alphaSeq ω_shift ((t + 1 : ℕ) : ℤ)
    let α_prev := alphaSeq ω_shift ((t : ℤ) - 1)
    let β := sched.β t
    let η := sched.η (t + 1)
    let γ := sched.γ (t + 1)
    let X_t := ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2
    let U_t := ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2
    let Y_t := ‖st.y - P.yStarStack st.x‖ ^ 2
    let G_t := ∑ i : ι, ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2
    let EF_t := ‖errF P π_f π_g fStoch gStoch pm.L_g K st‖ ^ 2
    let EG_t := ‖errG P st‖ ^ 2
    (-(α / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean st.x)‖ ^ 2 +
      (2 * α / (m : ℝ)) * EF_t -
      (α / 2 - pm.L_l * α ^ 2 / 2) * ‖Matrix.consensusMean st.u‖ ^ 2 +
      (2 * pm.L_l ^ 2 * α / (m : ℝ)) * X_t +
      (2 * pm.L_f ^ 2 * α / (m : ℝ)) * Y_t +
      (2 * α / (m : ℝ)) *
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2 +
      (-(pm.cBarY m * β * pm.L_mu_g / 2) * Y_t +
        (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) *
          (8 * X_t + 4 * α ^ 2 * U_t + 4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) -
        (pm.cBarY m * β / (pm.μ_g + pm.L_g)) * G_t +
        (pm.cBarY m * β / pm.L_mu_g) * EG_t) +
      ((cBarX net.lam α' * net.lam - cBarX net.lam α) * X_t +
        (cBarX net.lam α' * (1 - net.lam)⁻¹ * α ^ 2) * U_t) +
      (-(1 - net.lam) * pm.cBarU m K * U_t +
        (pm.cBarU m K / (1 - net.lam)) *
          (3 * η ^ 2 * EF_t + 24 * pm.L_K_sq K * (m : ℝ) * α ^ 2 * ‖Matrix.consensusMean st.u‖ ^ 2 +
            12 * pm.L_K_sq K * β ^ 2 * G_t + 48 * pm.L_K_sq K * X_t +
            24 * pm.L_K_sq K * α ^ 2 * U_t + 12 * pm.L_K_sq K * β ^ 2 * EG_t +
            3 * η ^ 2 * pm.σ_f ^ 2 * (m : ℝ))) +
      ((1 - η) ^ 2 * EF_t + 2 * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2 +
        4 * (1 - η) ^ 2 * pm.L_K_sq K *
          (8 * X_t + 4 * α ^ 2 * U_t + 4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * EG_t +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * G_t) / (pm.cBarEta m K * α) -
      EF_t / (pm.cBarEta m K * α_prev) +
      ((1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) * EG_t +
        4 * (1 - γ) ^ 2 * pm.L_g ^ 2 *
          (8 * X_t + 4 * α ^ 2 * U_t + 4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) +
        2 * (m : ℝ) * γ ^ 2 * pm.σ_g ^ 2 +
        8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * G_t) / (pm.cBarGamma m * α) -
      EG_t / (pm.cBarGamma m * α_prev)) ≤
      -(α / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean st.x)‖ ^ 2 -
        (2 * pm.L_f ^ 2 / (m : ℝ)) * α * ‖P.yStarStack st.x - st.y‖ ^ 2 -
        (1 / (1 - net.lam)) * X_t +
        (2 * α / (m : ℝ)) *
          ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2 +
        2 * (m : ℝ) * η ^ 2 / (pm.cBarEta m K * α) * pm.σ_f ^ 2 +
        2 * (m : ℝ) * γ ^ 2 / (pm.cBarGamma m * α) * pm.σ_g ^ 2 +
        3 * pm.cBarU m K * (m : ℝ) * η ^ 2 / α * pm.σ_f ^ 2 := by
  dsimp only
  set m := Fintype.card ι
  set sched := pm.theoremSchedule m K ω_shift
  set α := alphaSeq ω_shift t
  set α' := alphaSeq ω_shift ((t + 1 : ℕ) : ℤ)
  set α_prev := alphaSeq ω_shift ((t : ℤ) - 1)
  set β := sched.β t
  set η := sched.η (t + 1)
  set γ := sched.γ (t + 1)
  set X_t := ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2
  set U_t := ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2
  set Y_t := ‖st.y - P.yStarStack st.x‖ ^ 2
  set G_t := ∑ i : ι, ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2
  set EF_t := ‖errF P π_f π_g fStoch gStoch pm.L_g K st‖ ^ 2
  set EG_t := ‖errG P st‖ ^ 2
  have hm_pos : 0 < m := Fintype.card_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have h1lam : 0 < 1 - net.lam := sub_pos.mpr hlam
  have hα_pos : 0 < α := alphaSeq_pos hω (by omega)
  have hα_le1 : α ≤ 1 := alphaSeq_le_one hω (by omega)
  have hα'_pos : 0 < α' := alphaSeq_pos hω (by omega)
  have hα_prev_pos : 0 < α_prev := alphaSeq_pos hω (by omega)
  have hα_le : α ≤ pm.alphaMax m K net.lam :=
    (alphaSeq_antitone hω (by omega) (by omega)).trans hα_max
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hcEta := pm.cEta_pos hup hlo hμL hLf hm_pos K
  have hcGam := pm.cGamma_pos hup hlo hμL hLf hm_pos K
  have hcU := pm.cBarU_pos hup hlo hμL hLf m K
  have hβ_eq : β = pm.cBeta m * α := BilevelParams.theoremSchedule_β pm m K ω_shift t
  have hη_eq : η = pm.cEta m K * α ^ 2 :=
    BilevelParams.theoremSchedule_η_succ pm m K ω_shift t
  have hγ_eq : γ = pm.cGamma m K * α ^ 2 :=
    BilevelParams.theoremSchedule_γ_succ pm m K ω_shift t
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hη_le1 : η ≤ 1 := by
    have hb12 := hα_le.trans (alphaMax_le_b12 pm m K net.lam)
    have hsq := pow_le_pow_left₀ hα_pos.le hb12 2
    rw [div_pow, one_pow, Real.sq_sqrt hcEta.le] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hcEta.le
    rw [mul_div_cancel₀ _ hcEta.ne'] at hmul
    rw [hη_eq]; exact hmul
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have hγ_le1 : γ ≤ 1 := by
    have hb13 := hα_le.trans (alphaMax_le_b13 pm m K net.lam)
    have hsq := pow_le_pow_left₀ hα_pos.le hb13 2
    rw [div_pow, one_pow, Real.sq_sqrt hcGam.le] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hcGam.le
    rw [mul_div_cancel₀ _ hcGam.ne'] at hmul
    rw [hγ_eq]; exact hmul
  have h1η_sq : (1 - η) ^ 2 ≤ 1 - η := by
    rw [sq]; exact mul_le_of_le_one_right (sub_nonneg.mpr hη_le1) (sub_le_self 1 hη_pos.le)
  have h1η_le1 : (1 - η) ^ 2 ≤ 1 := by linarith only [h1η_sq, hη_pos]
  have h1γ_sq : (1 - γ) ^ 2 ≤ 1 - γ := by
    rw [sq]; exact mul_le_of_le_one_right (sub_nonneg.mpr hγ_le1) (sub_le_self 1 hγ_pos.le)
  have h1γ_le1 : (1 - γ) ^ 2 ≤ 1 := by linarith only [h1γ_sq, hγ_pos]
  have hα_b11 : α ≤ (1 - net.lam) / 2 := hα_le.trans (alphaMax_le_b11 pm m K net.lam)
  have hinv_1lam_2α : 1 / (1 - net.lam) ≤ 1 / (2 * α) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hα_b11])
  have hinv_1lam_α : 1 / (1 - net.lam) ≤ 1 / α :=
    hinv_1lam_2α.trans (div_le_div_of_nonneg_left zero_le_one hα_pos (by linarith only [hα_pos]))
  have hY_eq : (2 * pm.L_f ^ 2 * α / (m : ℝ)) - (pm.cBarY m * β * pm.L_mu_g / 2) =
      -(2 * pm.L_f ^ 2 / (m : ℝ)) * α := by
    rw [hβ_eq, show pm.cBarY m * (pm.cBeta m * α) * pm.L_mu_g / 2 =
      (pm.cBarY m * pm.cBeta m) * α * pm.L_mu_g / 2 by ring, cBarY_mul_cBeta hlo hμL hLf hm_pos]
    field_simp [hmR.ne', hLmu.ne']; ring
  obtain ⟨hUbar_le, hG_le, hU_le⟩ := buckets_Ubar_G_U_le hup hlo hμL hLf hm_pos h1lam hα_pos
    hα'_pos hα_le hβ_eq h1η_le1 h1γ_le1 (alphaSeq_div_succ_le hω t)
  have hinv_succ_nn : 0 ≤ 1 / α' - 1 / α := sub_nonneg.mpr
    (one_div_le_one_div_of_le hα'_pos (alphaSeq_antitone hω (by omega) (by omega)))
  obtain ⟨hX_le, hEF_le, hEG_le⟩ := buckets_X_EF_EG_le hup hlo hμL hLf hm_pos net.lam_le_one
    h1lam hα_pos hα_le1 hα'_pos hα_prev_pos hα_le hα_b11 hβ_eq hη_eq hγ_eq hη_le1 h1η_sq h1η_le1
    h1γ_sq h1γ_le1 hinv_1lam_2α hinv_succ_nn (alphaSeq_inv_sub_succ_le hω t)
    (alphaSeq_inv_sub_prev_le hω t)
  have hσf_le : pm.cBarU m K / (1 - net.lam) * (3 * η ^ 2 * pm.σ_f ^ 2 * (m : ℝ)) ≤
      3 * pm.cBarU m K * (m : ℝ) * η ^ 2 / α * pm.σ_f ^ 2 := by
    have h1 : pm.cBarU m K / (1 - net.lam) * (3 * η ^ 2 * pm.σ_f ^ 2 * (m : ℝ)) =
        (3 * pm.cBarU m K * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2) * (1 / (1 - net.lam)) := by ring
    have h2 : 3 * pm.cBarU m K * (m : ℝ) * η ^ 2 / α * pm.σ_f ^ 2 =
        (3 * pm.cBarU m K * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2) * (1 / α) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hinv_1lam_α (by positivity)
  have hY_eq' : Y_t = ‖P.yStarStack st.x - st.y‖ ^ 2 := by dsimp [Y_t]; rw [norm_sub_rev]
  have bUbar := mul_nonpos_of_nonpos_of_nonneg hUbar_le (sq_nonneg ‖Matrix.consensusMean st.u‖)
  have bG := mul_nonpos_of_nonpos_of_nonneg hG_le
    (show 0 ≤ G_t from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have bU := mul_nonpos_of_nonpos_of_nonneg hU_le (show 0 ≤ U_t from sq_nonneg _)
  have bX := (mul_le_mul_of_nonneg_right hX_le (show 0 ≤ X_t from sq_nonneg _)).trans_eq
    (neg_mul _ _)
  have bEF := mul_nonpos_of_nonpos_of_nonneg hEF_le (show 0 ≤ EF_t from sq_nonneg _)
  have bEG := mul_nonpos_of_nonpos_of_nonneg hEG_le (show 0 ≤ EG_t from sq_nonneg _)
  have bY : (2 * pm.L_f ^ 2 * α / (m : ℝ)) * Y_t - (pm.cBarY m * β * pm.L_mu_g / 2) * Y_t =
      -(2 * pm.L_f ^ 2 / (m : ℝ) * α * ‖P.yStarStack st.x - st.y‖ ^ 2) := by
    rw [← hY_eq', ← sub_mul, hY_eq]; ring
  have hσf_eq : 2 * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2 / (pm.cBarEta m K * α) =
      2 * (m : ℝ) * η ^ 2 / (pm.cBarEta m K * α) * pm.σ_f ^ 2 := by ring
  have hσg_eq : 2 * (m : ℝ) * γ ^ 2 * pm.σ_g ^ 2 / (pm.cBarGamma m * α) =
      2 * (m : ℝ) * γ ^ 2 / (pm.cBarGamma m * α) * pm.σ_g ^ 2 := by ring
  have hcomb : (-(α / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean st.x)‖ ^ 2 +
      (2 * α / (m : ℝ)) * EF_t -
      (α / 2 - pm.L_l * α ^ 2 / 2) * ‖Matrix.consensusMean st.u‖ ^ 2 +
      (2 * pm.L_l ^ 2 * α / (m : ℝ)) * X_t +
      (2 * pm.L_f ^ 2 * α / (m : ℝ)) * Y_t +
      (2 * α / (m : ℝ)) *
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2 +
      (-(pm.cBarY m * β * pm.L_mu_g / 2) * Y_t +
        (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) *
          (8 * X_t + 4 * α ^ 2 * U_t + 4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) -
        (pm.cBarY m * β / (pm.μ_g + pm.L_g)) * G_t +
        (pm.cBarY m * β / pm.L_mu_g) * EG_t) +
      ((cBarX net.lam α' * net.lam - cBarX net.lam α) * X_t +
        (cBarX net.lam α' * (1 - net.lam)⁻¹ * α ^ 2) * U_t) +
      (-(1 - net.lam) * pm.cBarU m K * U_t +
        (pm.cBarU m K / (1 - net.lam)) *
          (3 * η ^ 2 * EF_t + 24 * pm.L_K_sq K * (m : ℝ) * α ^ 2 * ‖Matrix.consensusMean st.u‖ ^ 2 +
            12 * pm.L_K_sq K * β ^ 2 * G_t + 48 * pm.L_K_sq K * X_t +
            24 * pm.L_K_sq K * α ^ 2 * U_t + 12 * pm.L_K_sq K * β ^ 2 * EG_t +
            3 * η ^ 2 * pm.σ_f ^ 2 * (m : ℝ))) +
      ((1 - η) ^ 2 * EF_t + 2 * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2 +
        4 * (1 - η) ^ 2 * pm.L_K_sq K *
          (8 * X_t + 4 * α ^ 2 * U_t + 4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * EG_t +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * G_t) / (pm.cBarEta m K * α) -
      EF_t / (pm.cBarEta m K * α_prev) +
      ((1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) * EG_t +
        4 * (1 - γ) ^ 2 * pm.L_g ^ 2 *
          (8 * X_t + 4 * α ^ 2 * U_t + 4 * α ^ 2 * (m : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) +
        2 * (m : ℝ) * γ ^ 2 * pm.σ_g ^ 2 +
        8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * G_t) / (pm.cBarGamma m * α) -
      EG_t / (pm.cBarGamma m * α_prev)) =
      -(α / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean st.x)‖ ^ 2 +
      ((2 * pm.L_f ^ 2 * α / (m : ℝ)) * Y_t - (pm.cBarY m * β * pm.L_mu_g / 2) * Y_t) +
      (2 * α / (m : ℝ)) *
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2 +
      (-(α / 2 - pm.L_l * α ^ 2 / 2) +
        (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) * (4 * α ^ 2 * (m : ℝ)) +
        (pm.cBarU m K / (1 - net.lam)) * (24 * pm.L_K_sq K * (m : ℝ) * α ^ 2) +
        4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarEta m K * α) +
        4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2 * (m : ℝ)) / (pm.cBarGamma m * α)) *
        ‖Matrix.consensusMean st.u‖ ^ 2 +
      (-(pm.cBarY m * β / (pm.μ_g + pm.L_g)) +
        (pm.cBarU m K / (1 - net.lam)) * (12 * pm.L_K_sq K * β ^ 2) +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) +
        8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 / (pm.cBarGamma m * α)) * G_t +
      (-(1 - net.lam) * pm.cBarU m K +
        (2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g)) * (4 * α ^ 2) +
        cBarX net.lam α' * (1 - net.lam)⁻¹ * α ^ 2 +
        (pm.cBarU m K / (1 - net.lam)) * (24 * pm.L_K_sq K * α ^ 2) +
        4 * (1 - η) ^ 2 * pm.L_K_sq K * (4 * α ^ 2) / (pm.cBarEta m K * α) +
        4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * (4 * α ^ 2) / (pm.cBarGamma m * α)) * U_t +
      (2 * pm.L_l ^ 2 * α / (m : ℝ) +
        2 * pm.cBarY m * pm.L_y ^ 2 / (β * pm.L_mu_g) * 8 +
        (cBarX net.lam α' * net.lam - cBarX net.lam α) +
        pm.cBarU m K / (1 - net.lam) * (48 * pm.L_K_sq K) +
        4 * (1 - η) ^ 2 * pm.L_K_sq K * 8 / (pm.cBarEta m K * α) +
        4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * 8 / (pm.cBarGamma m * α)) * X_t +
      (2 * α / (m : ℝ) + pm.cBarU m K / (1 - net.lam) * (3 * η ^ 2) +
        (1 - η) ^ 2 / (pm.cBarEta m K * α) - 1 / (pm.cBarEta m K * α_prev)) * EF_t +
      (pm.cBarY m * β / pm.L_mu_g + pm.cBarU m K / (1 - net.lam) * (12 * pm.L_K_sq K * β ^ 2) +
        8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 / (pm.cBarEta m K * α) +
        (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) / (pm.cBarGamma m * α) -
        1 / (pm.cBarGamma m * α_prev)) * EG_t +
      pm.cBarU m K / (1 - net.lam) * (3 * η ^ 2 * pm.σ_f ^ 2 * (m : ℝ)) +
      2 * (m : ℝ) * η ^ 2 * pm.σ_f ^ 2 / (pm.cBarEta m K * α) +
      2 * (m : ℝ) * γ ^ 2 * pm.σ_g ^ 2 / (pm.cBarGamma m * α) := by
    ring
  rw [hcomb, bY]
  linarith only [bUbar, bG, bU, bX, bEF, bEG, hσf_le, hσf_eq, hσg_eq]

end PotentialBuckets

end Papers.arxiv_2212_02376
