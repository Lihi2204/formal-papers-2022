module

public import Papers.arxiv_2205_15033.Defs
public import Papers.arxiv_2205_15033.HeavyBall
public import Papers.arxiv_2205_15033.RelativeGrowth

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Restarted Heavy-Ball Method and Linear Convergence under Relative Lower Growth

Formalization of Appendix G of Baptiste Goujaud, Adrien Taylor, and Aymeric Dieuleveut,
*Optimal first-order methods for convex functions with a quadratic upper bound*
(`arXiv:2205.15033`, math.OC, 2022).

## Main declarations

* `Papers.arxiv_2205_15033.restartPeriod`, `Papers.arxiv_2205_15033.one_le_restartPeriod`,
  `Papers.arxiv_2205_15033.div_floor_mul_exp_le_one_sub_inv_pow`,
  `Papers.arxiv_2205_15033.one_sub_inv_pow_le_exp_mul_pow`: restart epoch length
  `⌊κ e⌋₊ - 1` and the sharp analytic contraction estimates behind the restarted scheme.
* `Papers.arxiv_2205_15033.IsHeavyBallRestartTraj`,
  `Papers.arxiv_2205_15033.isHeavyBallRGTraj_of_isHeavyBallRestartTraj_epoch`: Algorithm 8
  (restarted heavy-ball method) and extraction of each inner Algorithm 4 epoch.
* `Papers.arxiv_2205_15033.heavyBallRestart_dist_sq_le`: linear distance-squared contraction
  `d(x_n, 𝒳_⋆) ^ 2 ≤ (1 - 1 / (κ e)) ^ n * d(x_0, 𝒳_⋆) ^ 2` at restart multiples.
* `Papers.arxiv_2205_15033.heavyBallRestart_val_le`: linear function-value guarantee
  `f(x_n) - f_⋆ ≤ h (e * (1 - 1 / (κ e)) ^ n * d(x_0, 𝒳_⋆) ^ 2)` for every iteration `n`.
* `Papers.arxiv_2205_15033.logistic1D`, `Papers.arxiv_2205_15033.logisticObj2D`,
  `Papers.arxiv_2205_15033.logisticSq2D`,
  `Papers.arxiv_2205_15033.strictConvexOn_logisticObj2D`,
  `Papers.arxiv_2205_15033.exists_hasLipschitzGrad_logisticObj2D`,
  `Papers.arxiv_2205_15033.not_strongConvexOn_logisticObj2D`,
  `Papers.arxiv_2205_15033.convexOn_logisticSq2D`,
  `Papers.arxiv_2205_15033.minimizerSet_logisticSq2D`,
  `Papers.arxiv_2205_15033.exists_isQuadUpperBounded_logisticSq2D`,
  `Papers.arxiv_2205_15033.exists_isRelLowerBounded_logisticSq2D`,
  `Papers.arxiv_2205_15033.not_hasLipschitzGrad_logisticSq2D`,
  `Papers.arxiv_2205_15033.not_strongConvexOn_logisticSq2D`,
  `Papers.arxiv_2205_15033.logisticSq2D_restart_active_witness`: 2D squared logistic regression
  example and active instantiation of Algorithm 8's linear convergence guarantees.

## Source correspondence

From `appendix.tex` (`arXiv:2205.15033`):

* Appendix `\label{apx:restart}` (`appendix.tex:535-646`), Algorithm `\label{alg:hb_restart}`,
  Theorem `\label{thm:hb_restart}`, Corollary `\label{cor:hb_restart}`, and Example G.5.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2205_15033

/-! ### Restart period and sharp analytic contraction inequalities -/

section RestartAnalytic

/-- Restart period `⌊κ e⌋₊ - 1` of Algorithm 8 (`alg:hb_restart`). -/
noncomputable def restartPeriod (κ : ℝ) : ℕ :=
  ⌊κ * Real.exp 1⌋₊ - 1

/-- Definitional unfolding of `restartPeriod`. -/
theorem restartPeriod_def (κ : ℝ) : restartPeriod κ = ⌊κ * Real.exp 1⌋₊ - 1 := by
  rfl

private lemma two_lt_mul_exp_one {κ : ℝ} (hκ : 1 ≤ κ) : 2 < κ * Real.exp 1 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith

private lemma two_le_floor_mul_exp_one {κ : ℝ} (hκ : 1 ≤ κ) : 2 ≤ ⌊κ * Real.exp 1⌋₊ := by
  have h2 : (2 : ℝ) < κ * Real.exp 1 := two_lt_mul_exp_one hκ
  exact Nat.le_floor (by norm_cast; exact h2.le)

/-- For every `κ ≥ 1`, the restart period `⌊κ e⌋₊ - 1` is at least `1`. -/
theorem one_le_restartPeriod {κ : ℝ} (hκ : 1 ≤ κ) : 1 ≤ restartPeriod κ := by
  rw [restartPeriod_def]
  have h2 := two_le_floor_mul_exp_one hκ
  omega

/-- Sharp single-epoch contraction estimate: for every `κ ≥ 1`,
`κ / ⌊κ e⌋₊ ≤ (1 - 1 / (κ e)) ^ (⌊κ e⌋₊ - 1)`. -/
theorem div_floor_mul_exp_le_one_sub_inv_pow {κ : ℝ} (hκ : 1 ≤ κ) :
    κ / (⌊κ * Real.exp 1⌋₊ : ℝ) ≤ (1 - 1 / (κ * Real.exp 1)) ^ restartPeriod κ := by
  set x : ℝ := κ * Real.exp 1
  set m : ℕ := ⌊x⌋₊
  have hx_gt2 : 2 < x := two_lt_mul_exp_one hκ
  have hm_ge2 : 2 ≤ m := two_le_floor_mul_exp_one hκ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hT_cast : ((restartPeriod κ : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [restartPeriod_def]
    simpa [m, x] using Nat.cast_sub (R := ℝ) (show 1 ≤ m by omega)
  let φ : ℝ → ℝ := fun t ↦ Real.log t - ((m : ℝ) - 1) * Real.log (1 - 1 / t)
  have hderiv_φ : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt φ ((t - (m : ℝ)) / (t * (t - 1))) t := by
    intro t ht
    have ht_ge2 : 2 ≤ t := le_trans hm_ge2_r ht.1
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    have hsub_pos : 0 < 1 - 1 / t := by
      have : 1 / t < 1 := (div_lt_one ht_pos).mpr (by linarith)
      linarith
    have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 - 1 / s) (1 / t ^ 2) t := by
      have hinv := (hasDerivAt_inv ht_pos.ne').const_sub 1
      simpa [one_div, neg_neg] using hinv
    have hd_log2 :
        HasDerivAt (fun s : ℝ ↦ Real.log (1 - 1 / s)) ((1 / t ^ 2) / (1 - 1 / t)) t :=
      hd_inv.log hsub_pos.ne'
    have hd_all := hd1.sub (hd_log2.const_mul ((m : ℝ) - 1))
    have halg :
        t⁻¹ - ((m : ℝ) - 1) * ((1 / t ^ 2) / (1 - 1 / t)) =
          (t - (m : ℝ)) / (t * (t - 1)) := by
      field_simp [ht_pos.ne', ht1_pos.ne', hsub_pos.ne']
      ring
    rwa [halg] at hd_all
  have hcont_φ : ContinuousOn φ (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := fun t ht ↦
    (hderiv_φ t ht).continuousAt.continuousWithinAt
  have hdiff_φ : DifferentiableOn ℝ φ (interior (Set.Icc (m : ℝ) ((m : ℝ) + 1))) := fun t ht ↦
    (hderiv_φ t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hmono_φ : MonotoneOn φ (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont_φ hdiff_φ fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := interior_subset ht
    rw [(hderiv_φ t ht_mem).deriv]
    have hnum : 0 ≤ t - (m : ℝ) := sub_nonneg.mpr ht_mem.1
    have hden : 0 < t * (t - 1) := by nlinarith [ht_mem.1]
    exact div_nonneg hnum hden.le
  have hφ_le : φ x ≤ φ ((m : ℝ) + 1) :=
    hmono_φ ⟨hm_le_x, hx_lt_m1.le⟩ ⟨by linarith, le_rfl⟩ hx_lt_m1.le
  have hφ_top : φ ((m : ℝ) + 1) ≤ Real.log (m : ℝ) + 1 := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hfrac : 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
      field_simp [hm1_pos.ne']
      ring
    have hlog_frac :
        Real.log (1 - 1 / ((m : ℝ) + 1)) = Real.log (m : ℝ) - Real.log ((m : ℝ) + 1) := by
      rw [hfrac, Real.log_div hm_pos.ne' hm1_pos.ne']
    have hlog_ratio :
        Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) = Real.log (1 + 1 / (m : ℝ)) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      congr 1
      field_simp [hm_pos.ne']
    have hlog_bound : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      have hpos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hmul : (m : ℝ) * Real.log (1 + 1 / (m : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_bound hm_pos.le
      rwa [mul_one_div_cancel hm_pos.ne'] at this
    dsimp only [φ]
    rw [hlog_frac]
    have h1 :
        Real.log ((m : ℝ) + 1) - ((m : ℝ) - 1) * (Real.log (m : ℝ) - Real.log ((m : ℝ) + 1)) =
          Real.log (m : ℝ) + (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := by
      ring
    rw [h1, hlog_ratio]
    linarith
  have hlog_lhs : Real.log (κ / (m : ℝ)) = Real.log x - Real.log (m : ℝ) - 1 := by
    have hκ_pos : 0 < κ := by linarith
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [Real.log_div hκ_pos.ne' hm_pos.ne', show x = κ * Real.exp 1 from rfl,
      Real.log_mul hκ_pos.ne' he_pos.ne', Real.log_exp]
    ring
  have hbase_pos : 0 < 1 - 1 / x := by
    have : 1 / x < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hlog_rhs :
      Real.log ((1 - 1 / x) ^ restartPeriod κ) = ((m : ℝ) - 1) * Real.log (1 - 1 / x) := by
    rw [Real.log_pow, hT_cast]
  have hlog_ineq : Real.log (κ / (m : ℝ)) ≤ Real.log ((1 - 1 / x) ^ restartPeriod κ) := by
    dsimp only [φ] at hφ_le hφ_top
    linarith
  have hlhs_pos : 0 < κ / (m : ℝ) := div_pos (by linarith) hm_pos
  have hrhs_pos : 0 < (1 - 1 / x) ^ restartPeriod κ := pow_pos hbase_pos _
  exact (Real.log_le_log_iff hlhs_pos hrhs_pos).mp hlog_ineq

/-- Remainder-step bound for Corollary G.4: for `κ ≥ 1`, `q : ℕ`, and `r < restartPeriod κ`,
`(1 - 1 / (κ e)) ^ (q * restartPeriod κ) ≤ e * (1 - 1 / (κ e)) ^ (q * restartPeriod κ + r)`. -/
theorem one_sub_inv_pow_le_exp_mul_pow {κ : ℝ} (hκ : 1 ≤ κ) (q : ℕ) {r : ℕ}
    (hr : r < restartPeriod κ) :
    (1 - 1 / (κ * Real.exp 1)) ^ (q * restartPeriod κ) ≤
      Real.exp 1 * (1 - 1 / (κ * Real.exp 1)) ^ (q * restartPeriod κ + r) := by
  set x : ℝ := κ * Real.exp 1
  set m : ℕ := ⌊x⌋₊
  have hx_gt2 : 2 < x := two_lt_mul_exp_one hκ
  have hm_ge2 : 2 ≤ m := two_le_floor_mul_exp_one hκ
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    linarith
  have hbase_pos : 0 < 1 - 1 / x := by
    have : 1 / x < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hbase_ge : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 - 1 / x := by
    have hinv_le : 1 / x ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos hm_le_x
    have halg : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
    linarith
  have hlog_ge : -Real.log (1 - 1 / x) ≤ 1 / ((m : ℝ) - 1) := by
    have hlog_le := Real.log_le_log (div_pos hm1_pos hm_pos) hbase_ge
    have hneg_log : -Real.log (((m : ℝ) - 1) / (m : ℝ)) = Real.log (1 + 1 / ((m : ℝ) - 1)) := by
      rw [← Real.log_inv, inv_div]
      congr 1
      field_simp [hm1_pos.ne']
      ring
    have hle1 : Real.log (1 + 1 / ((m : ℝ) - 1)) ≤ 1 / ((m : ℝ) - 1) := by
      have hpos : (0 : ℝ) < 1 + 1 / ((m : ℝ) - 1) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    linarith
  have hr_le : (r : ℝ) ≤ (m : ℝ) - 1 := by
    rw [restartPeriod_def] at hr
    change r < m - 1 at hr
    have hr_nat : r + 1 ≤ m := by omega
    have hr_cast : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr_nat
    linarith
  have hr_log : (r : ℝ) * (-Real.log (1 - 1 / x)) ≤ 1 := by
    calc (r : ℝ) * (-Real.log (1 - 1 / x))
        ≤ (r : ℝ) * (1 / ((m : ℝ) - 1)) := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg r)
      _ ≤ ((m : ℝ) - 1) * (1 / ((m : ℝ) - 1)) := mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = 1 := mul_one_div_cancel hm1_pos.ne'
  have hone_le : 1 ≤ Real.exp 1 * (1 - 1 / x) ^ r := by
    have hlog_prod :
        0 ≤ Real.log (Real.exp 1 * (1 - 1 / x) ^ r) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (pow_pos hbase_pos r).ne', Real.log_exp, Real.log_pow]
      linarith
    have hpos : 0 < Real.exp 1 * (1 - 1 / x) ^ r := mul_pos (Real.exp_pos 1) (pow_pos hbase_pos r)
    exact (Real.log_nonneg_iff hpos).mp hlog_prod
  rw [pow_add]
  have hpow_nn : 0 ≤ (1 - 1 / x) ^ (q * restartPeriod κ) := pow_nonneg hbase_pos.le _
  nlinarith

end RestartAnalytic

/-! ### Algorithm 8 (`alg:hb_restart`), Theorem G.3, and Corollary G.4 -/

section RestartAlgorithm

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Trajectory predicate for Algorithm 8 (`alg:hb_restart`): heavy-ball method for `h`-`RG⁺`
restarted every `restartPeriod κ = ⌊κ e⌋₊ - 1` iterations. -/
def IsHeavyBallRestartTraj (h : ℝ → ℝ) (κ : ℝ) (f : E → ℝ) (fStar : ℝ) (x g : ℕ → E)
    (n : ℕ) : Prop :=
  (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
    ∀ k, 1 ≤ k → k ≤ n →
      let l := (k - 1) % restartPeriod κ + 1
      if l = 1 then
        x k = x (k - 1) - (1 / 4 * relGrowthStepWeight h (f (x (k - 1)) - fStar)) • g (k - 1)
      else
        x k = x (k - 1) -
            (1 / (2 * (l + 1 : ℝ)) * relGrowthStepWeight h (f (x (k - 1)) - fStar)) • g (k - 1) +
          (((l : ℝ) - 1) / (l + 1 : ℝ)) • (x (k - 1) - x (k - 2))

/-- Definitional unfolding of `IsHeavyBallRestartTraj`. -/
theorem isHeavyBallRestartTraj_def (h : ℝ → ℝ) (κ : ℝ) (f : E → ℝ) (fStar : ℝ) (x g : ℕ → E)
    (n : ℕ) :
    IsHeavyBallRestartTraj h κ f fStar x g n =
      ((∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, 1 ≤ k → k ≤ n →
          let l := (k - 1) % restartPeriod κ + 1
          if l = 1 then
            x k = x (k - 1) - (1 / 4 * relGrowthStepWeight h (f (x (k - 1)) - fStar)) • g (k - 1)
          else
            x k = x (k - 1) -
                (1 / (2 * (l + 1 : ℝ)) * relGrowthStepWeight h (f (x (k - 1)) - fStar)) •
                  g (k - 1) +
              (((l : ℝ) - 1) / (l + 1 : ℝ)) • (x (k - 1) - x (k - 2))) := by
  rfl

/-- Unfolding equivalence for `IsHeavyBallRestartTraj`. -/
@[simp]
theorem isHeavyBallRestartTraj_iff {h : ℝ → ℝ} {κ : ℝ} {f : E → ℝ} {fStar : ℝ}
    {x g : ℕ → E} {n : ℕ} :
    IsHeavyBallRestartTraj h κ f fStar x g n ↔
      (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, 1 ≤ k → k ≤ n →
          let l := (k - 1) % restartPeriod κ + 1
          if l = 1 then
            x k = x (k - 1) - (1 / 4 * relGrowthStepWeight h (f (x (k - 1)) - fStar)) • g (k - 1)
          else
            x k = x (k - 1) -
                (1 / (2 * (l + 1 : ℝ)) * relGrowthStepWeight h (f (x (k - 1)) - fStar)) •
                  g (k - 1) +
              (((l : ℝ) - 1) / (l + 1 : ℝ)) • (x (k - 1) - x (k - 2)) := by
  rfl

/-- Epoch extraction for Algorithm 8: for `κ ≥ 1`, any epoch index `q`, and any prefix length
`r ≤ restartPeriod κ` with `q * restartPeriod κ + r ≤ n`, the shifted iterates
`j ↦ x (q * restartPeriod κ + j)` satisfy `IsHeavyBallRGTraj h f fStar _ _ r`. -/
theorem isHeavyBallRGTraj_of_isHeavyBallRestartTraj_epoch {h : ℝ → ℝ} {κ : ℝ} (hκ : 1 ≤ κ)
    {f : E → ℝ} {fStar : ℝ} {x g : ℕ → E} {q r n : ℕ} (hr : r ≤ restartPeriod κ)
    (hbound : q * restartPeriod κ + r ≤ n) (htraj : IsHeavyBallRestartTraj h κ f fStar x g n) :
    IsHeavyBallRGTraj h f fStar (fun j ↦ x (q * restartPeriod κ + j))
      (fun j ↦ g (q * restartPeriod κ + j)) r := by
  obtain ⟨hg_sub, hstep⟩ := isHeavyBallRestartTraj_iff.mp htraj
  set T : ℕ := restartPeriod κ
  have hT_pos : 1 ≤ T := one_le_restartPeriod hκ
  rw [isHeavyBallRGTraj_iff]
  refine ⟨fun j hj ↦ hg_sub (q * T + j) (by omega), fun hr1 ↦ ?_, fun j hj2 hjr ↦ ?_⟩
  · have h1 := hstep (q * T + 1) (by omega) (by omega)
    simpa [Nat.add_sub_cancel, Nat.mul_mod_left] using h1
  · have hk := hstep (q * T + j) (by omega) (by omega)
    dsimp only at hk
    have hsub1 : q * T + j - 1 = q * T + (j - 1) := by omega
    have hsub2 : q * T + j - 2 = q * T + (j - 2) := by omega
    have hmod : (q * T + j - 1) % T + 1 = j := by
      rw [hsub1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hne1 : (q * T + j - 1) % T + 1 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte] at hk
    rw [hmod, hsub1, hsub2] at hk
    exact hk

end RestartAlgorithm

section RestartTheorems

/-- Theorem G.3 (`thm:hb_restart`): under relative upper growth `h`-`RG⁺` and lower growth
`IsRelLowerBounded h κ f`, at every multiple `n` of `restartPeriod κ = ⌊κ e⌋₊ - 1`, Algorithm 8
achieves the linear squared-distance contraction
`d(x_n, 𝒳_⋆) ^ 2 ≤ (1 - 1 / (κ e)) ^ n * d(x_0, 𝒳_⋆) ^ 2`. -/
theorem heavyBallRestart_dist_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {h : ℝ → ℝ} {κ : ℝ} (h0 : h 0 = 0) (hmono : StrictMonoOn h (Set.Ici 0))
    (hcont : ContinuousOn h (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) h)
    (hdiff : ∀ y ∈ h '' Set.Ici 0, DifferentiableWithinAt ℝ (relGrowthInv h) (Set.Ici 0) y)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hf_rg : IsRelUpperBounded h f) (hf_lb : IsRelLowerBounded h κ f)
    {xStar : H} (hxStar : xStar ∈ minimizerSet f) {x g : ℕ → H} {n : ℕ}
    (hdvd : restartPeriod κ ∣ n) (htraj : IsHeavyBallRestartTraj h κ f (f xStar) x g n) :
    (Metric.infDist (x n) (minimizerSet f)) ^ 2 ≤
      (1 - 1 / (κ * Real.exp 1)) ^ n * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by
  have hκ : 1 ≤ κ := hf_lb.one_le
  have hκ_pos : 0 < κ := by linarith
  set T : ℕ := restartPeriod κ
  have hT_pos : 1 ≤ T := one_le_restartPeriod hκ
  have hT_succ : ((T : ℝ) + 1) = (⌊κ * Real.exp 1⌋₊ : ℝ) := by
    have h2 : 2 ≤ ⌊κ * Real.exp 1⌋₊ := two_le_floor_mul_exp_one hκ
    have hnat : T + 1 = ⌊κ * Real.exp 1⌋₊ := by rw [show T = ⌊κ * Real.exp 1⌋₊ - 1 from rfl]; omega
    exact_mod_cast hnat
  obtain ⟨q, rfl⟩ := hdvd
  have hcomm : T * q = q * T := Nat.mul_comm T q
  rw [hcomm] at htraj ⊢
  have hstep_epoch : ∀ j < q,
      (Metric.infDist (x ((j + 1) * T)) (minimizerSet f)) ^ 2 ≤
        (1 - 1 / (κ * Real.exp 1)) ^ T * (Metric.infDist (x (j * T)) (minimizerSet f)) ^ 2 := by
    intro j hj
    have hepoch := isHeavyBallRGTraj_of_isHeavyBallRestartTraj_epoch hκ (q := j) (r := T) le_rfl
      (by have : (j + 1) * T ≤ q * T := Nat.mul_le_mul_right T hj; linarith) htraj
    have hrg_bound := heavyBallRG_convergence h0 hmono hcont hconc hdiff hf_conv hf_cont hf_rg
      hxStar hepoch
    have hidx_eq : j * T + T = (j + 1) * T := by ring
    change f (x (j * T + T)) - f xStar ≤
        h ((Metric.infDist (x (j * T + 0)) (minimizerSet f)) ^ 2 / ((T : ℝ) + 1)) at hrg_bound
    rw [Nat.add_zero, hidx_eq] at hrg_bound
    have hlb_bound := hf_lb.le_sub (x ((j + 1) * T)) hxStar
    have hcomp :
        h ((Metric.infDist (x ((j + 1) * T)) (minimizerSet f)) ^ 2 / κ) ≤
          h ((Metric.infDist (x (j * T)) (minimizerSet f)) ^ 2 / ((T : ℝ) + 1)) :=
      hlb_bound.trans hrg_bound
    have harg_le :
        (Metric.infDist (x ((j + 1) * T)) (minimizerSet f)) ^ 2 / κ ≤
          (Metric.infDist (x (j * T)) (minimizerSet f)) ^ 2 / ((T : ℝ) + 1) := by
      by_contra hgt
      push Not at hgt
      have hlt := hmono (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) hgt
      linarith
    have hmul :
        (Metric.infDist (x ((j + 1) * T)) (minimizerSet f)) ^ 2 ≤
          (κ / ((T : ℝ) + 1)) * (Metric.infDist (x (j * T)) (minimizerSet f)) ^ 2 := by
      have h1 := (div_le_iff₀ hκ_pos).mp harg_le
      linarith [show (Metric.infDist (x (j * T)) (minimizerSet f)) ^ 2 / ((T : ℝ) + 1) * κ =
        (κ / ((T : ℝ) + 1)) * (Metric.infDist (x (j * T)) (minimizerSet f)) ^ 2 by ring]
    rw [hT_succ] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (div_floor_mul_exp_le_one_sub_inv_pow hκ)
      (sq_nonneg _))
  have hbase_nn : 0 ≤ 1 - 1 / (κ * Real.exp 1) := by
    have : 1 / (κ * Real.exp 1) < 1 :=
      (div_lt_one (by linarith [two_lt_mul_exp_one hκ])).mpr (by linarith [two_lt_mul_exp_one hκ])
    linarith
  have hind : ∀ k ≤ q,
      (Metric.infDist (x (k * T)) (minimizerSet f)) ^ 2 ≤
        (1 - 1 / (κ * Real.exp 1)) ^ (k * T) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      have hj := hstep_epoch j (by omega)
      have hprev := ih (by omega)
      have hmul := mul_le_mul_of_nonneg_left hprev (pow_nonneg hbase_nn T)
      have hpow :
          (1 - 1 / (κ * Real.exp 1)) ^ T * (1 - 1 / (κ * Real.exp 1)) ^ (j * T) =
            (1 - 1 / (κ * Real.exp 1)) ^ ((j + 1) * T) := by
        rw [← pow_add, show T + j * T = (j + 1) * T by ring]
      calc (Metric.infDist (x ((j + 1) * T)) (minimizerSet f)) ^ 2
          ≤ (1 - 1 / (κ * Real.exp 1)) ^ T * (Metric.infDist (x (j * T)) (minimizerSet f)) ^ 2 :=
            hj
        _ ≤ (1 - 1 / (κ * Real.exp 1)) ^ T *
              ((1 - 1 / (κ * Real.exp 1)) ^ (j * T) *
                (Metric.infDist (x 0) (minimizerSet f)) ^ 2) := hmul
        _ = (1 - 1 / (κ * Real.exp 1)) ^ ((j + 1) * T) *
              (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by rw [← mul_assoc, hpow]
  exact hind q le_rfl

/-- Corollary G.4 (`cor:hb_restart`): for EVERY iteration `n : ℕ`, Algorithm 8 achieves the linear
function-value convergence bound
`f(x_n) - f_⋆ ≤ h (e * (1 - 1 / (κ e)) ^ n * d(x_0, 𝒳_⋆) ^ 2)`. -/
theorem heavyBallRestart_val_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {h : ℝ → ℝ} {κ : ℝ} (h0 : h 0 = 0) (hmono : StrictMonoOn h (Set.Ici 0))
    (hcont : ContinuousOn h (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) h)
    (hdiff : ∀ y ∈ h '' Set.Ici 0, DifferentiableWithinAt ℝ (relGrowthInv h) (Set.Ici 0) y)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hf_rg : IsRelUpperBounded h f) (hf_lb : IsRelLowerBounded h κ f)
    {xStar : H} (hxStar : xStar ∈ minimizerSet f) {x g : ℕ → H} {n : ℕ}
    (htraj : IsHeavyBallRestartTraj h κ f (f xStar) x g n) :
    f (x n) - f xStar ≤
      h (Real.exp 1 * (1 - 1 / (κ * Real.exp 1)) ^ n *
        (Metric.infDist (x 0) (minimizerSet f)) ^ 2) := by
  have hκ : 1 ≤ κ := hf_lb.one_le
  set T : ℕ := restartPeriod κ
  have hT_pos : 0 < T := one_le_restartPeriod hκ
  set q : ℕ := n / T
  set r : ℕ := n % T
  have hqr : q * T + r = n := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n T
  have hr_lt : r < T := Nat.mod_lt n hT_pos
  have hprefix : IsHeavyBallRestartTraj h κ f (f xStar) x g (q * T) := by
    obtain ⟨hg_sub, hstep⟩ := isHeavyBallRestartTraj_iff.mp htraj
    exact isHeavyBallRestartTraj_iff.mpr
      ⟨fun k hk ↦ hg_sub k (by omega), fun k hk1 hkq ↦ hstep k hk1 (by omega)⟩
  have hdist_q := heavyBallRestart_dist_sq_le h0 hmono hcont hconc hdiff hf_conv hf_cont hf_rg
    hf_lb hxStar (dvd_mul_left T q) hprefix
  have hepoch := isHeavyBallRGTraj_of_isHeavyBallRestartTraj_epoch hκ (q := q) (r := r) hr_lt.le
    (by change q * T + r ≤ n; omega) htraj
  have hrem := heavyBallRG_convergence h0 hmono hcont hconc hdiff hf_conv hf_cont hf_rg hxStar
    hepoch
  change f (x (q * T + r)) - f xStar ≤
      h ((Metric.infDist (x (q * T + 0)) (minimizerSet f)) ^ 2 / ((r : ℝ) + 1)) at hrem
  rw [Nat.add_zero, hqr] at hrem
  have hdiv_le :
      (Metric.infDist (x (q * T)) (minimizerSet f)) ^ 2 / ((r : ℝ) + 1) ≤
        (Metric.infDist (x (q * T)) (minimizerSet f)) ^ 2 :=
    div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hpow_le := one_sub_inv_pow_le_exp_mul_pow hκ q hr_lt
  rw [hqr] at hpow_le
  have harg_le :
      (Metric.infDist (x (q * T)) (minimizerSet f)) ^ 2 / ((r : ℝ) + 1) ≤
        Real.exp 1 * (1 - 1 / (κ * Real.exp 1)) ^ n *
          (Metric.infDist (x 0) (minimizerSet f)) ^ 2 :=
    calc (Metric.infDist (x (q * T)) (minimizerSet f)) ^ 2 / ((r : ℝ) + 1)
        ≤ (Metric.infDist (x (q * T)) (minimizerSet f)) ^ 2 := hdiv_le
      _ ≤ (1 - 1 / (κ * Real.exp 1)) ^ (q * T) *
            (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := hdist_q
      _ ≤ (Real.exp 1 * (1 - 1 / (κ * Real.exp 1)) ^ n) *
            (Metric.infDist (x 0) (minimizerSet f)) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
  have hbase_nn : 0 ≤ 1 - 1 / (κ * Real.exp 1) := by
    have : 1 / (κ * Real.exp 1) < 1 :=
      (div_lt_one (by linarith [two_lt_mul_exp_one hκ])).mpr (by linarith [two_lt_mul_exp_one hκ])
    linarith
  have hrhs_nn :
      0 ≤ Real.exp 1 * (1 - 1 / (κ * Real.exp 1)) ^ n *
        (Metric.infDist (x 0) (minimizerSet f)) ^ 2 := by
    positivity
  exact hrem.trans (hmono.monotoneOn (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr hrhs_nn)
    harg_le)

end RestartTheorems

/-! ### Example G.5: 2D Logistic Regression Square -/

section LogisticExample

/-- One-dimensional symmetric logistic loss `t ↦ log (1 + e^t) + log (1 + e^{-t})`. -/
noncomputable def logistic1D (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp t) + Real.log (1 + Real.exp (-t))

/-- Definitional unfolding of `logistic1D`. -/
theorem logistic1D_def (t : ℝ) :
    logistic1D t = Real.log (1 + Real.exp t) + Real.log (1 + Real.exp (-t)) := by
  rfl

/-- Two-dimensional separable logistic regression objective
`x ↦ logistic1D (x 0) + logistic1D (x 1)`. -/
noncomputable def logisticObj2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  logistic1D (x 0) + logistic1D (x 1)

/-- Definitional unfolding of `logisticObj2D`. -/
theorem logisticObj2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    logisticObj2D x = logistic1D (x 0) + logistic1D (x 1) := by
  rfl

/-- Squared 2D logistic regression objective `x ↦ (logisticObj2D x) ^ 2` (Example G.5). -/
noncomputable def logisticSq2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (logisticObj2D x) ^ 2

/-- Definitional unfolding of `logisticSq2D`. -/
theorem logisticSq2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    logisticSq2D x = (logisticObj2D x) ^ 2 := by
  rfl

private noncomputable def logistic1DGrad (t : ℝ) : ℝ :=
  (Real.exp t - 1) / (Real.exp t + 1)

private noncomputable def logisticObj2DGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![logistic1DGrad (x 0), logistic1DGrad (x 1)]

private lemma logistic1D_zero : logistic1D 0 = 2 * Real.log 2 := by
  simp only [logistic1D_def, neg_zero, Real.exp_zero, one_add_one_eq_two, two_mul]

private lemma logistic1D_neg (t : ℝ) : logistic1D (-t) = logistic1D t := by
  simp only [logistic1D_def, neg_neg, add_comm]

private lemma hasDerivAt_logistic1D (t : ℝ) :
    HasDerivAt logistic1D (logistic1DGrad t) t := by
  have he_pos : 0 < Real.exp t := Real.exp_pos t
  have h1_pos : 0 < 1 + Real.exp t := by positivity
  have h2_pos : 0 < 1 + Real.exp (-t) := by positivity
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp s))
      (Real.exp t / (1 + Real.exp t)) t :=
    ((Real.hasDerivAt_exp t).const_add 1).log h1_pos.ne'
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (-s)))
      ((-Real.exp (-t)) / (1 + Real.exp (-t))) t := by
    have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    exact (hneg.const_add 1).log h2_pos.ne'
  have hsum : HasDerivAt logistic1D
      (Real.exp t / (1 + Real.exp t) + (-Real.exp (-t)) / (1 + Real.exp (-t))) t :=
    hd1.add hd2
  have halg :
      Real.exp t / (1 + Real.exp t) + (-Real.exp (-t)) / (1 + Real.exp (-t)) =
        logistic1DGrad t := by
    rw [logistic1DGrad, Real.exp_neg]
    have he1 : Real.exp t + 1 ≠ 0 := by positivity
    field_simp [he_pos.ne', h1_pos.ne', he1]
    ring
  rwa [halg] at hsum

private lemma hasDerivAt_logistic1DGrad (t : ℝ) :
    HasDerivAt logistic1DGrad (2 * Real.exp t / (Real.exp t + 1) ^ 2) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).sub_const 1
  have hden : HasDerivAt (fun s : ℝ ↦ Real.exp s + 1) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).add_const 1
  have hden_ne : Real.exp t + 1 ≠ 0 := by positivity
  have hdiv := hnum.div hden hden_ne
  have halg :
      (Real.exp t * (Real.exp t + 1) - (Real.exp t - 1) * Real.exp t) / (Real.exp t + 1) ^ 2 =
        2 * Real.exp t / (Real.exp t + 1) ^ 2 := by
    ring
  rwa [halg] at hdiv

private lemma logistic1D_second_deriv_bounds (t : ℝ) :
    0 < 2 * Real.exp t / (Real.exp t + 1) ^ 2 ∧
      2 * Real.exp t / (Real.exp t + 1) ^ 2 ≤ 1 / 2 := by
  have he : 0 < Real.exp t := Real.exp_pos t
  have hden : 0 < (Real.exp t + 1) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hden two_pos]
  nlinarith [sq_nonneg (Real.exp t - 1)]

private lemma strictConvexOn_logistic1D : StrictConvexOn ℝ Set.univ logistic1D := by
  refine strictConvexOn_of_deriv2_pos convex_univ ?_ fun t _ ↦ ?_
  · exact (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_logistic1D x).continuousAt).continuousOn
  · have hd1 : deriv logistic1D = logistic1DGrad := funext fun s ↦ (hasDerivAt_logistic1D s).deriv
    change 0 < deriv (deriv logistic1D) t
    rw [hd1, (hasDerivAt_logistic1DGrad t).deriv]
    exact (logistic1D_second_deriv_bounds t).1

private lemma logistic1D_ge_zero (t : ℝ) : logistic1D 0 ≤ logistic1D t := by
  rw [logistic1D_zero, logistic1D_def]
  have h1 : 0 < 1 + Real.exp t := by positivity
  have h2 : 0 < 1 + Real.exp (-t) := by positivity
  rw [← Real.log_mul h1.ne' h2.ne']
  have hprod : (1 + Real.exp t) * (1 + Real.exp (-t)) =
      4 + (Real.exp t - 1) ^ 2 * Real.exp (-t) := by
    have hmul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hge4 : (4 : ℝ) ≤ (1 + Real.exp t) * (1 + Real.exp (-t)) := by
    rw [hprod]
    nlinarith [sq_nonneg (Real.exp t - 1), Real.exp_pos (-t)]
  have hlog4 : 2 * Real.log 2 = Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog4]
  exact Real.log_le_log (by norm_num) hge4

private lemma logistic1D_eq_zero_iff (t : ℝ) : logistic1D t = logistic1D 0 ↔ t = 0 := by
  constructor
  · intro h
    rw [logistic1D_zero, logistic1D_def] at h
    have h1 : 0 < 1 + Real.exp t := by positivity
    have h2 : 0 < 1 + Real.exp (-t) := by positivity
    rw [← Real.log_mul h1.ne' h2.ne'] at h
    have hlog4 : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog4] at h
    have hprod_eq : (1 + Real.exp t) * (1 + Real.exp (-t)) = 4 :=
      (Real.log_injOn_pos (mul_pos h1 h2) (by norm_num : (0 : ℝ) < 4)) h
    have hprod : (1 + Real.exp t) * (1 + Real.exp (-t)) =
        4 + (Real.exp t - 1) ^ 2 * Real.exp (-t) := by
      have hmul : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have hsq0 : (Real.exp t - 1) ^ 2 * Real.exp (-t) = 0 := by linarith
    have he1 : Real.exp t - 1 = 0 := by
      rcases mul_eq_zero.mp hsq0 with hsq | hexp
      · exact sq_eq_zero_iff.mp hsq
      · exact absurd hexp (Real.exp_pos (-t)).ne'
    exact Real.exp_injective (by linarith [Real.exp_zero])
  · rintro rfl
    rfl

private lemma logistic1D_sub_le_abs (t : ℝ) : logistic1D t - logistic1D 0 ≤ |t| := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → logistic1D u - logistic1D 0 ≤ u := by
    intro u hu
    rw [logistic1D_def, logistic1D_zero]
    have h1 : 1 + Real.exp u ≤ 2 * Real.exp u := by
      have : 1 ≤ Real.exp u := Real.one_le_exp hu
      linarith
    have h2 : 1 + Real.exp (-u) ≤ 2 := by
      have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hl1 : Real.log (1 + Real.exp u) ≤ Real.log 2 + u := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_mul two_ne_zero (Real.exp_pos u).ne', Real.log_exp] at this
    have hl2 : Real.log (1 + Real.exp (-u)) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) h2
    linarith
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact hnonneg t ht
  · rw [abs_of_nonpos ht, ← logistic1D_neg t]; exact hnonneg (-t) (by linarith)

private lemma logistic1D_sub_le_quarter_sq (t : ℝ) :
    logistic1D t - logistic1D 0 ≤ (1 / 4) * t ^ 2 := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → logistic1D u - logistic1D 0 ≤ (1 / 4) * u ^ 2 := by
    intro u hu
    let ψ : ℝ → ℝ := fun s ↦ (1 / 4) * s ^ 2 - (logistic1D s - logistic1D 0)
    have hψ' : ∀ s : ℝ, HasDerivAt ψ ((1 / 2) * s - logistic1DGrad s) s := fun s ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ 2) ((1 / 2 : ℝ) * s) s := by
        have hsq := (hasDerivAt_pow 2 s).const_mul (1 / 4 : ℝ)
        have halg : (1 / 4 : ℝ) * ((2 : ℕ) * s ^ (2 - 1)) = (1 / 2 : ℝ) * s := by
          simp
          ring
        rwa [halg] at hsq
      exact h1.sub ((hasDerivAt_logistic1D s).sub_const _)
    have hgrad_le : ∀ s ≥ (0 : ℝ), logistic1DGrad s ≤ (1 / 2) * s := by
      intro s hs
      let η : ℝ → ℝ := fun r ↦ (1 / 2) * r - logistic1DGrad r
      have hη' : ∀ r : ℝ, HasDerivAt η (1 / 2 - 2 * Real.exp r / (Real.exp r + 1) ^ 2) r :=
        fun r ↦ by
          have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (1 / 2) r := by
            simpa using (hasDerivAt_id r).const_mul (1 / 2 : ℝ)
          exact h1.sub (hasDerivAt_logistic1DGrad r)
      have hmono : MonotoneOn η (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun r _ ↦ (hη' r).continuousAt.continuousWithinAt)
          (fun r _ ↦ (hη' r).differentiableAt.differentiableWithinAt) fun r _ ↦ ?_
        rw [(hη' r).deriv]
        linarith [(logistic1D_second_deriv_bounds r).2]
      have h0 : η 0 = 0 := by simp [η, logistic1DGrad]
      have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
      dsimp only [η] at this h0
      linarith
    have hmono_ψ : MonotoneOn ψ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ ↦ (hψ' s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hψ' s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [(hψ' s).deriv]
      have hs_nn : 0 ≤ s := interior_subset hs
      linarith [hgrad_le s hs_nn]
    have h0 : ψ 0 = 0 := by simp [ψ]
    have := hmono_ψ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    dsimp only [ψ] at this h0
    linarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · rw [← logistic1D_neg t, show t ^ 2 = (-t) ^ 2 by ring]; exact hnonneg (-t) (by linarith)

private lemma hasFDerivAt_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) =
      innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
    ext z
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt

private lemma hasFDerivAt_logisticObj2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt logisticObj2D (innerSL ℝ (logisticObj2DGrad x)) x := by
  have h0 := (hasDerivAt_logistic1D (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord 0 x)
  have h1 := (hasDerivAt_logistic1D (x 1)).comp_hasFDerivAt x (hasFDerivAt_coord 1 x)
  have hsum : HasFDerivAt logisticObj2D
      (logistic1DGrad (x 0) • innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ)) +
        logistic1DGrad (x 1) • innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))) x :=
    h0.add h1
  have heq :
      innerSL ℝ (logisticObj2DGrad x) =
        logistic1DGrad (x 0) • innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ)) +
          logistic1DGrad (x 1) • innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ)) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [logisticObj2DGrad, EuclideanSpace.single]
  rwa [heq]

/-- The 2D logistic objective `logisticObj2D` is strictly convex on `ℝ²`. -/
theorem strictConvexOn_logisticObj2D : StrictConvexOn ℝ Set.univ logisticObj2D := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [logisticObj2D_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0_le := strictConvexOn_logistic1D.convexOn.2 (mem_univ (x 0)) (mem_univ (y 0))
    ha.le hb.le hab
  have h1_le := strictConvexOn_logistic1D.convexOn.2 (mem_univ (x 1)) (mem_univ (y 1))
    ha.le hb.le hab
  simp only [smul_eq_mul] at h0_le h1_le
  by_cases hc0 : x 0 = y 0
  · have hc1 : x 1 ≠ y 1 := by
      intro hc1
      apply hxy
      ext i
      fin_cases i
      · exact hc0
      · exact hc1
    have h1_lt := strictConvexOn_logistic1D.2 (mem_univ (x 1)) (mem_univ (y 1)) hc1 ha hb hab
    simp only [smul_eq_mul] at h1_lt
    linarith
  · have h0_lt := strictConvexOn_logistic1D.2 (mem_univ (x 0)) (mem_univ (y 0)) hc0 ha hb hab
    simp only [smul_eq_mul] at h0_lt
    linarith

/-- The 2D logistic objective `logisticObj2D` is `1 / 2`-smooth (`TauCeti.HasLipschitzGrad`). -/
theorem exists_hasLipschitzGrad_logisticObj2D :
    ∃ L g, TauCeti.HasLipschitzGrad L logisticObj2D g := by
  refine ⟨1 / 2, logisticObj2DGrad, by norm_num, hasFDerivAt_logisticObj2D, fun x y ↦ ?_⟩
  have hlip1 : ∀ a b : ℝ, |logistic1DGrad a - logistic1DGrad b| ≤ (1 / 2) * |a - b| := by
    intro a b
    have hbound : ∀ t : ℝ, ‖deriv logistic1DGrad t‖ ≤ (1 / 2 : ℝ) := fun t ↦ by
      rw [(hasDerivAt_logistic1DGrad t).deriv, Real.norm_eq_abs,
        abs_of_pos (logistic1D_second_deriv_bounds t).1]
      exact (logistic1D_second_deriv_bounds t).2
    have hdiff : Differentiable ℝ logistic1DGrad := fun t ↦
      (hasDerivAt_logistic1DGrad t).differentiableAt
    have hlip := (lipschitzWith_of_nnNorm_deriv_le hdiff (C := (1 / 2 : NNReal)) (fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      simpa using hbound t)).dist_le_mul a b
    simpa [Real.dist_eq] using hlip
  have hsq : ‖logisticObj2DGrad x - logisticObj2DGrad y‖ ^ 2 ≤ ((1 / 2) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, logisticObj2DGrad, Real.norm_eq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hlip1 (x 0) (y 0)) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hlip1 (x 1) (y 1)) 2
    rw [mul_pow] at h0 h1
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma logistic1D_second_diff_le (t h : ℝ) :
    logistic1D (t + h) + logistic1D (t - h) - 2 * logistic1D t ≤
      h * (logistic1DGrad (t + h) - logistic1DGrad (t - h)) := by
  have hfderiv : ∀ a : ℝ, HasFDerivAt logistic1D (innerSL ℝ (logistic1DGrad a)) a := fun a ↦ by
    have heq : innerSL ℝ (logistic1DGrad a) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (logistic1DGrad a) := by
      ext
      simp [innerSL_apply_apply, RCLike.inner_apply]
    rw [heq]
    exact (hasDerivAt_logistic1D a).hasFDerivAt
  have hconv := strictConvexOn_logistic1D.convexOn
  have h1 := hconv.add_inner_le_of_hasFDerivAt (hfderiv (t - h)) t
  have h2 := hconv.add_inner_le_of_hasFDerivAt (hfderiv (t + h)) t
  have hin1 : ⟪logistic1DGrad (t - h), t - (t - h)⟫ = h * logistic1DGrad (t - h) := by
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hin2 : ⟪logistic1DGrad (t + h), t - (t + h)⟫ = -h * logistic1DGrad (t + h) := by
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hin1] at h1
  rw [hin2] at h2
  linarith

private lemma logistic1DGrad_diff_lt (a b : ℝ) :
    logistic1DGrad b - logistic1DGrad a < 2 * Real.exp (-a) := by
  have hb : logistic1DGrad b < 1 := by
    rw [logistic1DGrad, div_lt_one (by positivity)]
    linarith
  have ha : 1 - logistic1DGrad a = 2 / (Real.exp a + 1) := by
    rw [logistic1DGrad]
    have hpos : Real.exp a + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hlt : 2 / (Real.exp a + 1) < 2 * Real.exp (-a) := by
    rw [Real.exp_neg, show 2 * (Real.exp a)⁻¹ = 2 / Real.exp a by ring]
    exact div_lt_div_of_pos_left two_pos (Real.exp_pos a) (by linarith)
  linarith

/-- The 2D logistic objective `logisticObj2D` is not `μ`-strongly convex for any `μ > 0`. -/
theorem not_strongConvexOn_logisticObj2D :
    ∀ μ > 0, ¬ StrongConvexOn Set.univ μ logisticObj2D := by
  intro μ hμ hsc
  set t : ℝ := Real.log (2 / μ + 1) + 1
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t + 1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t - 1, 0]
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = WithLp.toLp 2 ![t, 0] := by
    ext i
    fin_cases i
    · simp [p, q]; ring
    · simp [p, q]
  have hdist_sq : ‖p - q‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [p, q, Fin.sum_univ_two]
    norm_num
  have hsc_mid := hsc.2 (mem_univ p) (mem_univ q) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hsc_mid
  rw [hmid, hdist_sq] at hsc_mid
  simp only [logisticObj2D_def, p, q, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hsc_mid
  have hlow : μ ≤ logistic1D (t + 1) + logistic1D (t - 1) - 2 * logistic1D t := by linarith
  have hup1 := logistic1D_second_diff_le t 1
  have hup2 := logistic1DGrad_diff_lt (t - 1) (t + 1)
  have hexp_bound : 2 * Real.exp (-(t - 1)) < μ := by
    have ht_eq : t - 1 = Real.log (2 / μ + 1) := by simp [t]
    rw [ht_eq, Real.exp_neg, Real.exp_log (by positivity)]
    have hden : 0 < 2 / μ + 1 := by positivity
    rw [show 2 * (2 / μ + 1)⁻¹ = 2 / (2 / μ + 1) by ring, div_lt_iff₀ hden]
    have : 2 / μ * μ = 2 := div_mul_cancel₀ 2 hμ.ne'
    nlinarith
  linarith

/-- The squared 2D logistic objective `logisticSq2D` is convex on `ℝ²`. -/
theorem convexOn_logisticSq2D : ConvexOn ℝ Set.univ logisticSq2D := by
  have hconv := strictConvexOn_logisticObj2D.convexOn
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [logisticSq2D_def, smul_eq_mul]
  have hx_nn : 0 ≤ logisticObj2D x := by
    rw [logisticObj2D_def]
    linarith [logistic1D_ge_zero (x 0), logistic1D_ge_zero (x 1), logistic1D_zero,
      Real.log_pos one_lt_two]
  have hy_nn : 0 ≤ logisticObj2D y := by
    rw [logisticObj2D_def]
    linarith [logistic1D_ge_zero (y 0), logistic1D_ge_zero (y 1), logistic1D_zero,
      Real.log_pos one_lt_two]
  have hlin : logisticObj2D (a • x + b • y) ≤ a * logisticObj2D x + b * logisticObj2D y := by
    simpa [smul_eq_mul] using hconv.2 (mem_univ x) (mem_univ y) ha hb hab
  have hnn_comb : 0 ≤ logisticObj2D (a • x + b • y) := by
    rw [logisticObj2D_def]
    linarith [logistic1D_ge_zero ((a • x + b • y) 0), logistic1D_ge_zero ((a • x + b • y) 1),
      logistic1D_zero, Real.log_pos one_lt_two]
  have hsq1 :
      (logisticObj2D (a • x + b • y)) ^ 2 ≤ (a * logisticObj2D x + b * logisticObj2D y) ^ 2 :=
    pow_le_pow_left₀ hnn_comb hlin 2
  have hsq2 :
      (a * logisticObj2D x + b * logisticObj2D y) ^ 2 ≤
        a * (logisticObj2D x) ^ 2 + b * (logisticObj2D y) ^ 2 := by
    have hdiff :
        a * (logisticObj2D x) ^ 2 + b * (logisticObj2D y) ^ 2 -
            (a * logisticObj2D x + b * logisticObj2D y) ^ 2 =
          a * b * (logisticObj2D x - logisticObj2D y) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (logisticObj2D x - logisticObj2D y)]
  exact hsq1.trans hsq2

/-- The unique global minimizer of `logisticSq2D` is `0`. -/
theorem minimizerSet_logisticSq2D : minimizerSet logisticSq2D = {0} := by
  have h0_pos : 0 < logisticObj2D 0 := by
    rw [logisticObj2D_def]
    simp only [PiLp.zero_apply, logistic1D_zero]
    linarith [Real.log_pos one_lt_two]
  ext x
  simp only [mem_minimizerSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hle := hx 0
    simp only [logisticSq2D_def] at hle
    have hge0 := logistic1D_ge_zero (x 0)
    have hge1 := logistic1D_ge_zero (x 1)
    have hobj_ge : logisticObj2D 0 ≤ logisticObj2D x := by
      rw [logisticObj2D_def, logisticObj2D_def]
      simp only [PiLp.zero_apply]
      linarith
    have hobj_eq : logisticObj2D x = logisticObj2D 0 := by nlinarith
    have hx0 : logistic1D (x 0) = logistic1D 0 := by
      rw [logisticObj2D_def, logisticObj2D_def] at hobj_eq
      simp only [PiLp.zero_apply] at hobj_eq
      linarith
    have hx1 : logistic1D (x 1) = logistic1D 0 := by
      rw [logisticObj2D_def, logisticObj2D_def] at hobj_eq
      simp only [PiLp.zero_apply] at hobj_eq
      linarith
    ext i
    fin_cases i
    · exact (logistic1D_eq_zero_iff (x 0)).mp hx0
    · exact (logistic1D_eq_zero_iff (x 1)).mp hx1
  · rintro rfl y
    simp only [logisticSq2D_def]
    have hobj_ge : logisticObj2D 0 ≤ logisticObj2D y := by
      rw [logisticObj2D_def, logisticObj2D_def]
      simp only [PiLp.zero_apply]
      linarith [logistic1D_ge_zero (y 0), logistic1D_ge_zero (y 1)]
    exact pow_le_pow_left₀ h0_pos.le hobj_ge 2

/-- Explicit `QG⁺` property of `logisticSq2D`: `logisticSq2D` is `8`-`QG⁺`. -/
theorem isQuadUpperBounded_logisticSq2D : IsQuadUpperBounded 8 logisticSq2D := by
  rw [isQuadUpperBounded_iff_forall_norm_sq]
  refine ⟨by norm_num, ⟨0, by simp [minimizerSet_logisticSq2D]⟩, fun x xStar hxStar ↦ ?_⟩
  rw [minimizerSet_logisticSq2D, Set.mem_singleton_iff] at hxStar
  subst hxStar
  set Δ : ℝ := logisticObj2D x - logisticObj2D 0
  have hΔ_nn : 0 ≤ Δ := by
    dsimp [Δ, logisticObj2D]
    linarith [logistic1D_ge_zero (x 0), logistic1D_ge_zero (x 1)]
  have hΔ_lin : Δ ≤ |x 0| + |x 1| := by
    dsimp [Δ, logisticObj2D]
    linarith [logistic1D_sub_le_abs (x 0), logistic1D_sub_le_abs (x 1)]
  have hΔ_quad : Δ ≤ (1 / 4) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    dsimp [Δ, logisticObj2D]
    linarith [logistic1D_sub_le_quarter_sq (x 0), logistic1D_sub_le_quarter_sq (x 1)]
  have hΔ_sq : Δ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    have h1 : Δ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := pow_le_pow_left₀ hΔ_nn hΔ_lin 2
    have h2 : (|x 0| + |x 1|) ^ 2 ≤ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by
      nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
    have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, sq_abs]
    linarith
  have hc0_lt : logisticObj2D 0 < 4 := by
    rw [logisticObj2D_def]
    simp only [PiLp.zero_apply, logistic1D_zero]
    linarith [Real.log_two_lt_d9]
  have hdiff : logisticSq2D x - logisticSq2D 0 = Δ ^ 2 + 2 * logisticObj2D 0 * Δ := by
    simp only [logisticSq2D_def, Δ]
    ring
  rw [sub_zero, hdiff]
  nlinarith [sq_nonneg ‖x‖]

/-- Existence of an explicit `L > 0` such that `logisticSq2D` is `L`-`QG⁺`. -/
theorem exists_isQuadUpperBounded_logisticSq2D : ∃ L > 0, IsQuadUpperBounded L logisticSq2D :=
  ⟨8, by norm_num, isQuadUpperBounded_logisticSq2D⟩

private lemma logistic1D_sub_lower_on_small {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    (1 / 100) * t ^ 2 ≤ logistic1D t - logistic1D 0 := by
  have he2_lt : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hdd : ∀ s ∈ Set.Icc (0 : ℝ) 2, (1 / 50 : ℝ) ≤ 2 * Real.exp s / (Real.exp s + 1) ^ 2 := by
    intro s hs
    have hes_ge1 : 1 ≤ Real.exp s := Real.one_le_exp hs.1
    have hes_lt9 : Real.exp s < 9 := (Real.exp_le_exp.mpr hs.2).trans_lt he2_lt
    have hden_pos : 0 < (Real.exp s + 1) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 50) hden_pos]
    nlinarith
  have hgrad_ge : ∀ s ∈ Set.Icc (0 : ℝ) 2, (1 / 50) * s ≤ logistic1DGrad s := by
    intro s hs
    let η : ℝ → ℝ := fun r ↦ logistic1DGrad r - (1 / 50) * r
    have hη' : ∀ r : ℝ, HasDerivAt η (2 * Real.exp r / (Real.exp r + 1) ^ 2 - 1 / 50) r :=
      fun r ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ (1 / 50 : ℝ) * x) (1 / 50) r := by
          simpa using (hasDerivAt_id r).const_mul (1 / 50 : ℝ)
        exact (hasDerivAt_logistic1DGrad r).sub hlin
    have hmono : MonotoneOn η (Set.Icc 0 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
        (fun r _ ↦ (hη' r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hη' r).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
      rw [(hη' r).deriv]
      linarith [hdd r (interior_subset hr)]
    have h0 : η 0 = 0 := by simp [η, logistic1DGrad]
    have := hmono ⟨le_rfl, by norm_num⟩ hs hs.1
    dsimp only [η] at this h0
    linarith
  let ψ : ℝ → ℝ := fun s ↦ logistic1D s - logistic1D 0 - (1 / 100) * s ^ 2
  have hψ' : ∀ s : ℝ, HasDerivAt ψ (logistic1DGrad s - (1 / 50) * s) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 100 : ℝ) * r ^ 2) ((1 / 50 : ℝ) * s) s := by
      have hsq := (hasDerivAt_pow 2 s).const_mul (1 / 100 : ℝ)
      have halg : (1 / 100 : ℝ) * ((2 : ℕ) * s ^ (2 - 1)) = (1 / 50 : ℝ) * s := by
        simp; ring
      rwa [halg] at hsq
    exact ((hasDerivAt_logistic1D s).sub_const _).sub h1
  have hmono_ψ : MonotoneOn ψ (Set.Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
      (fun s _ ↦ (hψ' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ' s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hψ' s).deriv]
    linarith [hgrad_ge s (interior_subset hs)]
  have h0 : ψ 0 = 0 := by simp [ψ]
  have := hmono_ψ ⟨le_rfl, by norm_num⟩ ⟨ht0, ht2⟩ ht0
  dsimp only [ψ] at this h0
  linarith

private lemma logistic1D_quad_lower (t : ℝ) :
    (1 / 25) * t ^ 2 ≤
      (logistic1D t - logistic1D 0) ^ 2 +
        2 * logisticObj2D 0 * (logistic1D t - logistic1D 0) := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u →
      (1 / 25) * u ^ 2 ≤
        (logistic1D u - logistic1D 0) ^ 2 +
          2 * logisticObj2D 0 * (logistic1D u - logistic1D 0) := by
    intro u hu
    have h2c0 : 4 < 2 * logisticObj2D 0 := by
      rw [logisticObj2D_def]
      simp only [PiLp.zero_apply, logistic1D_zero]
      linarith [Real.log_two_gt_d9]
    have hδ_nn : 0 ≤ logistic1D u - logistic1D 0 := sub_nonneg.mpr (logistic1D_ge_zero u)
    by_cases hu2 : u ≤ 2
    · have hlow := logistic1D_sub_lower_on_small hu hu2
      nlinarith [sq_nonneg (logistic1D u - logistic1D 0)]
    · push Not at hu2
      have hgt_u : u < logistic1D u := by
        rw [logistic1D_def]
        have h1 : u < Real.log (1 + Real.exp u) := by
          conv_lhs => rw [← Real.log_exp u]
          exact Real.log_lt_log (Real.exp_pos u) (by linarith)
        have h2 : 0 < Real.log (1 + Real.exp (-u)) :=
          Real.log_pos (by linarith [Real.exp_pos (-u)])
        linarith
      have hδ_ge : (3 / 10) * u ≤ logistic1D u - logistic1D 0 := by
        rw [logistic1D_zero]
        linarith [Real.log_two_lt_d9]
      have hsq : ((3 / 10) * u) ^ 2 ≤ (logistic1D u - logistic1D 0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hδ_ge 2
      nlinarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · rw [← logistic1D_neg t, show t ^ 2 = (-t) ^ 2 by ring]; exact hnonneg (-t) (by linarith)

/-- Explicit `QG⁻` lower relative growth of `logisticSq2D`: with `L = 8` and `κ = 100`,
`IsRelLowerBounded (fun z ↦ 8 * z / 2) 100 logisticSq2D`. -/
theorem isRelLowerBounded_logisticSq2D :
    IsRelLowerBounded (fun z ↦ 8 * z / 2) 100 logisticSq2D := by
  rw [isRelLowerBounded_iff]
  refine ⟨by norm_num, ⟨0, by simp [minimizerSet_logisticSq2D]⟩, fun x xStar hxStar ↦ ?_⟩
  rw [minimizerSet_logisticSq2D, Set.mem_singleton_iff] at hxStar
  subst hxStar
  rw [minimizerSet_logisticSq2D, Metric.infDist_singleton, dist_zero_right]
  set δ0 : ℝ := logistic1D (x 0) - logistic1D 0
  set δ1 : ℝ := logistic1D (x 1) - logistic1D 0
  have hδ0_nn : 0 ≤ δ0 := sub_nonneg.mpr (logistic1D_ge_zero (x 0))
  have hδ1_nn : 0 ≤ δ1 := sub_nonneg.mpr (logistic1D_ge_zero (x 1))
  have hdiff :
      logisticSq2D x - logisticSq2D 0 =
        (δ0 + δ1) ^ 2 + 2 * logisticObj2D 0 * (δ0 + δ1) := by
    simp only [logisticSq2D_def, logisticObj2D_def, PiLp.zero_apply, δ0, δ1]
    ring
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sq_abs]
  rw [hdiff, hnorm]
  have hl0 := logistic1D_quad_lower (x 0)
  have hl1 := logistic1D_quad_lower (x 1)
  nlinarith [mul_nonneg hδ0_nn hδ1_nn]

/-- Existence of explicit `L > 0` and `κ ≥ 1` such that `logisticSq2D` satisfies both `L`-`QG⁺`
and `IsRelLowerBounded (fun z ↦ L * z / 2) κ`. -/
theorem exists_isRelLowerBounded_logisticSq2D :
    ∃ L > 0, ∃ κ ≥ 1,
      IsQuadUpperBounded L logisticSq2D ∧
        IsRelLowerBounded (fun z ↦ L * z / 2) κ logisticSq2D :=
  ⟨8, by norm_num, 100, by norm_num, isQuadUpperBounded_logisticSq2D,
    isRelLowerBounded_logisticSq2D⟩

/-- The squared 2D logistic objective `logisticSq2D` is not `L`-smooth for any `L` and gradient
field `g`. -/
theorem not_hasLipschitzGrad_logisticSq2D :
    ∀ L g, ¬ TauCeti.HasLipschitzGrad L logisticSq2D g := by
  intro L g hsmooth
  set a : ℝ := logistic1D 1 - logistic1D 0
  have ha_pos : 0 < a := by
    have hle := logistic1D_ge_zero 1
    have hne : logistic1D 1 ≠ logistic1D 0 := fun h ↦ by
      have := (logistic1D_eq_zero_iff 1).mp h
      norm_num at this
    exact lt_of_le_of_ne hle hne.symm |> sub_pos.mpr
  set t : ℝ := max 0 ((L + 1) / (4 * a))
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
  let yP : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 1]
  let yM : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, -1]
  have hP := hsmooth.apply_le_add_inner_add_div_norm_sq x yP
  have hM := hsmooth.apply_le_add_inner_add_div_norm_sq x yM
  have hneg_diff : yM - x = -(yP - x) := by
    ext i
    fin_cases i <;> simp [x, yP, yM]
  have hnormP : ‖yP - x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, yP, Fin.sum_univ_two]
  have hnormM : ‖yM - x‖ ^ 2 = 1 := by
    rw [hneg_diff, norm_neg, hnormP]
  have hf_eq : logisticSq2D yM = logisticSq2D yP := by
    simp [logisticSq2D_def, logisticObj2D_def, yM, yP, logistic1D_neg]
  rw [hnormM, hneg_diff, inner_neg_right, hf_eq] at hM
  rw [hnormP] at hP
  have h2diff : 2 * (logisticSq2D yP - logisticSq2D x) ≤ L := by linarith
  have hobj_yP : logisticObj2D yP = logisticObj2D x + a := by
    simp only [logisticObj2D_def, x, yP, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hsq_diff :
      logisticSq2D yP - logisticSq2D x = 2 * a * logisticObj2D x + a ^ 2 := by
    rw [logisticSq2D_def, logisticSq2D_def, hobj_yP]
    ring
  have hobj_ge_t : t ≤ logisticObj2D x := by
    have h1 : t < Real.log (1 + Real.exp t) := by
      conv_lhs => rw [← Real.log_exp t]
      exact Real.log_lt_log (Real.exp_pos t) (by linarith)
    have h2 : 0 < Real.log (1 + Real.exp (-t)) := Real.log_pos (by linarith [Real.exp_pos (-t)])
    have h3 : 0 < logistic1D 0 := by rw [logistic1D_zero]; linarith [Real.log_pos one_lt_two]
    rw [logisticObj2D_def]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, logistic1D_def] at h3 ⊢
    linarith
  have ht_ge : (L + 1) / (4 * a) ≤ t := le_max_right _ _
  have h4at : L + 1 ≤ 4 * a * t := by
    have := (div_le_iff₀ (by positivity : 0 < 4 * a)).mp ht_ge
    linarith
  nlinarith [sq_nonneg a]

/-- The squared 2D logistic objective `logisticSq2D` is not `μ`-strongly convex for any `μ > 0`. -/
theorem not_strongConvexOn_logisticSq2D :
    ∀ μ > 0, ¬ StrongConvexOn Set.univ μ logisticSq2D := by
  intro μ hμ hsc
  set t : ℝ := max 2 (36 * Real.exp 1 / μ + 1)
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_big : 36 * Real.exp 1 / μ + 1 ≤ t := le_max_right _ _
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t + 1, t - 1]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t - 1, t + 1]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t]
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = m := by
    ext i
    fin_cases i <;> simp [p, q, m] <;> ring
  have hdist_sq : ‖p - q‖ ^ 2 = 8 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [p, q, Fin.sum_univ_two]
    ring
  have hfp_eq : logisticSq2D q = logisticSq2D p := by
    simp only [logisticSq2D_def, logisticObj2D_def, p, q, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_comm]
  have hsc_mid := hsc.2 (mem_univ p) (mem_univ q) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hsc_mid
  rw [hmid, hdist_sq, hfp_eq] at hsc_mid
  simp only [smul_eq_mul] at hsc_mid
  have hlow : μ ≤ logisticSq2D p - logisticSq2D m := by linarith
  have hdiff_obj :
      logisticObj2D p - logisticObj2D m =
        logistic1D (t + 1) + logistic1D (t - 1) - 2 * logistic1D t := by
    simp only [logisticObj2D_def, p, m, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdiff_nn : 0 ≤ logisticObj2D p - logisticObj2D m := by
    have hconv := strictConvexOn_logistic1D.convexOn.2 (mem_univ (t + 1)) (mem_univ (t - 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have havg : (1 / 2 : ℝ) * (t + 1) + (1 / 2) * (t - 1) = t := by ring
    rw [havg] at hconv
    linarith
  have hdiff_up : logisticObj2D p - logisticObj2D m < 2 * Real.exp 1 / Real.exp t := by
    have h1 := logistic1D_second_diff_le t 1
    have h2 := logistic1DGrad_diff_lt (t - 1) (t + 1)
    have hexp : Real.exp (-(t - 1)) = Real.exp 1 / Real.exp t := by
      rw [show -(t - 1) = 1 - t by ring, Real.exp_sub]
    rw [hexp, ← mul_div_assoc] at h2
    linarith
  have hsum_up : logisticObj2D p + logisticObj2D m ≤ 9 * t := by
    have hlog2 : logistic1D 0 < 2 := by
      rw [logistic1D_zero]
      linarith [Real.log_two_lt_d9]
    have hp1 : logistic1D (t + 1) ≤ (t + 1) + logistic1D 0 := by
      have := logistic1D_sub_le_abs (t + 1)
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    have hp2 : logistic1D (t - 1) ≤ (t - 1) + logistic1D 0 := by
      have := logistic1D_sub_le_abs (t - 1)
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    have hm1 : logistic1D t ≤ t + logistic1D 0 := by
      have := logistic1D_sub_le_abs t
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    rw [logisticObj2D_def, logisticObj2D_def]
    simp only [p, m, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hexp_quad : t ^ 2 / 2 ≤ Real.exp t := by
    have hsum3 := Real.sum_le_exp_of_nonneg (show 0 ≤ t by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum3
    linarith
  have hprod_le :
      logisticSq2D p - logisticSq2D m ≤ 36 * Real.exp 1 / t := by
    have hfac : logisticSq2D p - logisticSq2D m =
        (logisticObj2D p - logisticObj2D m) * (logisticObj2D p + logisticObj2D m) := by
      simp only [logisticSq2D_def]
      ring
    rw [hfac]
    have hsum_nn : 0 ≤ logisticObj2D p + logisticObj2D m := by
      have h0 : 0 < logistic1D 0 := by rw [logistic1D_zero]; linarith [Real.log_pos one_lt_two]
      rw [logisticObj2D_def, logisticObj2D_def]
      linarith [logistic1D_ge_zero (p 0), logistic1D_ge_zero (p 1),
        logistic1D_ge_zero (m 0), logistic1D_ge_zero (m 1)]
    have h1 :
        (logisticObj2D p - logisticObj2D m) * (logisticObj2D p + logisticObj2D m) ≤
          (2 * Real.exp 1 / Real.exp t) * (9 * t) :=
      mul_le_mul hdiff_up.le hsum_up hsum_nn (by positivity)
    have h2 : (2 * Real.exp 1 / Real.exp t) * (9 * t) ≤ 36 * Real.exp 1 / t := by
      have ht_pos : 0 < t := by linarith
      have he_pos : 0 < Real.exp t := Real.exp_pos t
      rw [show (2 * Real.exp 1 / Real.exp t) * (9 * t) = (18 * Real.exp 1 * t) / Real.exp t by
        ring, div_le_div_iff₀ he_pos ht_pos]
      nlinarith [Real.exp_pos 1]
    exact h1.trans h2
  have hlt_mu : 36 * Real.exp 1 / t < μ := by
    rw [div_lt_iff₀ (by linarith : 0 < t)]
    have h1 := (div_le_iff₀ hμ).mp (show 36 * Real.exp 1 / μ ≤ t - 1 by linarith)
    nlinarith
  linarith

private lemma hasFDerivAt_logisticSq2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt logisticSq2D (innerSL ℝ ((2 * logisticObj2D x) • logisticObj2DGrad x)) x := by
  have h1 : HasFDerivAt logisticSq2D
      (((2 : ℕ) * logisticObj2D x ^ (2 - 1)) • innerSL ℝ (logisticObj2DGrad x)) x :=
    (hasDerivAt_pow 2 (logisticObj2D x)).comp_hasFDerivAt x (hasFDerivAt_logisticObj2D x)
  have heq :
      innerSL ℝ ((2 * logisticObj2D x) • logisticObj2DGrad x) =
        ((2 : ℕ) * logisticObj2D x ^ (2 - 1)) • innerSL ℝ (logisticObj2DGrad x) := by
    rw [← map_smul]
    congr 1
    simp
  rwa [heq]

/-- Concrete active instantiation of Theorem G.3 (`heavyBallRestart_dist_sq_le`) and Corollary G.4
(`heavyBallRestart_val_le`) on `logisticSq2D` starting at `x₀ = (1, 0)` with `L = 8` and
`κ = 100`. -/
theorem logisticSq2D_restart_active_witness :
    let h : ℝ → ℝ := fun z ↦ 8 * z / 2
    ∃ x g : ℕ → EuclideanSpace ℝ (Fin 2),
      x 0 = WithLp.toLp 2 ![1, 0] ∧
      Metric.infDist (x 0) (minimizerSet logisticSq2D) = 1 ∧
      (∀ n, IsHeavyBallRestartTraj h 100 logisticSq2D (logisticSq2D 0) x g n) ∧
      (Metric.infDist (x (restartPeriod 100)) (minimizerSet logisticSq2D)) ^ 2 ≤
        (1 - 1 / (100 * Real.exp 1)) ^ restartPeriod 100 ∧
      ∀ n, logisticSq2D (x n) - logisticSq2D 0 ≤
        4 * (Real.exp 1 * (1 - 1 / (100 * Real.exp 1)) ^ n) := by
  intro h
  set T : ℕ := restartPeriod 100
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ (2 * logisticObj2D z) • logisticObj2DGrad z
  let pair : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (x₀, x₀) fun m ih ↦
      let l : ℕ := m % T + 1
      let next : EuclideanSpace ℝ (Fin 2) :=
        if l = 1 then
          ih.1 - (1 / 4 * (2 / 8 : ℝ)) • grad ih.1
        else
          ih.1 - (1 / (2 * ((l : ℝ) + 1)) * (2 / 8 : ℝ)) • grad ih.1 +
            (((l : ℝ) - 1) / ((l : ℝ) + 1)) • (ih.1 - ih.2)
      (next, ih.1)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (pair k).1
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ grad (x k)
  have hpair_snd : ∀ m : ℕ, (pair (m + 1)).2 = x m := fun _ ↦ rfl
  have h0_min : (0 : EuclideanSpace ℝ (Fin 2)) ∈ minimizerSet logisticSq2D := by
    simp [minimizerSet_logisticSq2D]
  have hgrad_sub : ∀ z : EuclideanSpace ℝ (Fin 2),
      grad z ∈ Optimization.hilbertSubdiff logisticSq2D z := fun z ↦
    Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦
      convexOn_logisticSq2D.add_inner_le_of_hasFDerivAt (hasFDerivAt_logisticSq2D z) y
  have htraj_all : ∀ n : ℕ, IsHeavyBallRestartTraj h 100 logisticSq2D (logisticSq2D 0) x g n := by
    intro n
    rw [isHeavyBallRestartTraj_iff]
    refine ⟨fun k _ ↦ hgrad_sub (x k), fun k hk1 _ ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub1]
    have hwt : relGrowthStepWeight h (logisticSq2D (x m) - logisticSq2D 0) = 2 / 8 :=
      relGrowthStepWeight_linear (by norm_num : (0 : ℝ) < 8)
        (sub_nonneg.mpr (le_of_mem_minimizerSet h0_min (x m)))
    rw [hwt]
    dsimp only [x, g, pair]
    split_ifs with hl
    · rfl
    · have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        simp at hl
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
      have hsub2 : m' + 1 + 1 - 2 = m' := by omega
      rw [hsub2, hpair_snd m']
  have h0 : h 0 = 0 := by simp [h]
  have hmono : StrictMonoOn h (Set.Ici 0) := fun _ _ _ _ hlt ↦ by dsimp [h]; nlinarith
  have hcont : ContinuousOn h (Set.Ici 0) := (by fun_prop : Continuous h).continuousOn
  have hconc : ConcaveOn ℝ (Set.Ici 0) h := by
    refine ⟨convex_Ici 0, fun z₁ _ z₂ _ a b _ _ _ ↦ ?_⟩
    simp only [h, smul_eq_mul]
    linarith [show 8 * (a * z₁ + b * z₂) / 2 = a * (8 * z₁ / 2) + b * (8 * z₂ / 2) by ring]
  have heq_inv : EqOn (relGrowthInv h) (fun u ↦ 2 / 8 * u) (Set.Ici 0) := by
    intro u hu
    have hu_nn : 0 ≤ u := hu
    have hval : h (2 / 8 * u) = u := by dsimp [h]; ring
    have hinv := relGrowthInv_apply_h hmono (show 0 ≤ 2 / 8 * u by positivity)
    rwa [hval] at hinv
  have hdiff : ∀ y ∈ h '' Set.Ici 0, DifferentiableWithinAt ℝ (relGrowthInv h) (Set.Ici 0) y := by
    rintro y ⟨z, hz, rfl⟩
    have hy : 0 ≤ h z := by dsimp [h]; have : 0 ≤ z := hz; positivity
    have hd : HasDerivWithinAt (fun u : ℝ ↦ 2 / 8 * u) (2 / 8) (Set.Ici 0) (h z) := by
      simpa using ((hasDerivAt_id (h z)).const_mul (2 / 8 : ℝ)).hasDerivWithinAt
    exact (hd.congr heq_inv (heq_inv hy)).differentiableWithinAt
  have hf_cont : Continuous logisticSq2D :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_logisticSq2D z).continuousAt
  have hf_rg : IsRelUpperBounded h logisticSq2D :=
    (isRelUpperBounded_linear_iff_isQuadUpperBounded (by norm_num) logisticSq2D).mpr
      isQuadUpperBounded_logisticSq2D
  have hdist0 : Metric.infDist (x 0) (minimizerSet logisticSq2D) = 1 := by
    rw [minimizerSet_logisticSq2D, Metric.infDist_singleton, dist_zero_right]
    have hsq : ‖x 0‖ ^ 2 = 1 := by
      change ‖x₀‖ ^ 2 = 1
      rw [EuclideanSpace.norm_sq_eq]
      simp [x₀, Fin.sum_univ_two]
    nlinarith [norm_nonneg (x 0)]
  have hdist_T := heavyBallRestart_dist_sq_le h0 hmono hcont hconc hdiff convexOn_logisticSq2D
    hf_cont hf_rg isRelLowerBounded_logisticSq2D h0_min dvd_rfl (htraj_all T)
  rw [hdist0, one_pow, mul_one] at hdist_T
  refine ⟨x, g, rfl, hdist0, htraj_all, hdist_T, fun n ↦ ?_⟩
  have hval := heavyBallRestart_val_le h0 hmono hcont hconc hdiff convexOn_logisticSq2D hf_cont
    hf_rg isRelLowerBounded_logisticSq2D h0_min (htraj_all n)
  rw [hdist0, one_pow, mul_one] at hval
  dsimp only [h] at hval
  linarith

end LogisticExample

end Papers.arxiv_2205_15033
