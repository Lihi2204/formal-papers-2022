module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Partial Skew Motzkin
   Paths", arXiv:2203.14999 (v2), https://arxiv.org/abs/2203.14999. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14999.Defs
public import Papers.arxiv_2203_14999.BoundedHeight
public import Papers.arxiv_2203_14999.Asymptotics
public import Papers.arxiv_2203_14999.LogTransfer
public import Papers.arxiv_2203_14999.AverageHeightDomain
public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Height Asymptotics for Skew Motzkin Paths

This module completes the analytic formalization of Section 5 of Helmut Prodinger,
*Partial Skew Motzkin Paths* (`arXiv:2203.14999v2`, `main.tex:421-459`), working under standard
Lean axioms (re-exporting the Section 5 constants, bounds, analytic tail functions, and
$\Delta$-domain contraction theorem from `AverageHeightDomain`):

1. **Holomorphicity on the $\Delta$-domain**: `differentiableOn_totalHeightAnalytic`, proved via
   local Weierstrass M-test (`Complex.differentiableOn_tsum_of_summable_norm`).
2. **Power series identification near `0`**: `hasSum_totalHeightAnalytic_near_zero`, connecting
   `totalHeightAnalytic` to `totalHeightSum` via `sGtSeries_simplified` and double-series Fubini.
3. **Logarithmic singularity at `z = rho`**: `totalHeightAnalytic_log_singularity`, combining
   the sectorial Lambert-series limits from `LogTransfer` with the singular prefactor expansion.
4. **Section 5 Main Theorems**:
   - `totalHeightSum_asymptotics`: `totalHeightSum n ~ cLog * (rho ^ n)⁻¹ / n` (`main.tex:453`).
   - `avgHeight_asymptotics`: `avgHeight n ~ cAvgHeight * √(π * n)` (`main.tex:457-458`).
-/

public section

namespace Papers.arxiv_2203_14999

open Filter Topology Asymptotics Combinatorics.Analytic
open scoped Topology Asymptotics

/-! ### Holomorphicity of `totalHeightAnalytic` on the $\Delta$-Domain -/

private theorem differentiableOn_W_analytic_avgR :
    DifferentiableOn ℂ W_analytic (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) :=
  differentiableOn_W_analytic.mono
    (rescaledDeltaDomain_mono (ρ := (rho : ℂ)) (φ₁ := Real.pi / 4) (φ₂ := Real.pi / 4)
      le_rfl avgHeightR_le)

private theorem differentiableOn_Q_analytic_avgR :
    DifferentiableOn ℂ Q_analytic (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) := by
  rw [Q_analytic_def]; fun_prop

private theorem differentiableOn_one_sub_mul_W_avgR :
    DifferentiableOn ℂ (fun z : ℂ => (1 - z) * W_analytic z)
      (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) :=
  ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul differentiableOn_W_analytic_avgR

private theorem differentiableOn_qAnalytic_avgR :
    DifferentiableOn ℂ qAnalytic (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) := by
  have hA : DifferentiableOn ℂ A_analytic
      (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) := by
    rw [A_analytic_def]; fun_prop
  have hom : DifferentiableOn ℂ omAnalytic
      (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) := by
    rw [omAnalytic_def]
    exact ((differentiableOn_const (1 : ℂ)).add differentiableOn_id).mul
      differentiableOn_W_analytic_avgR
  rw [qAnalytic_def]
  exact (hA.sub hom).div (hA.add hom) fun z hz => (avgHeightR_mem_bounds hz).2.2.1

private theorem differentiableOn_bAnalytic_avgR :
    DifferentiableOn ℂ bAnalytic (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) := by
  rw [bAnalytic_def]
  exact (differentiableOn_Q_analytic_avgR.add differentiableOn_one_sub_mul_W_avgR).div
    (differentiableOn_Q_analytic_avgR.sub differentiableOn_one_sub_mul_W_avgR)
    fun z hz => (avgHeightR_mem_bounds hz).2.2.2

private theorem differentiableOn_prefAnalytic_avgR :
    DifferentiableOn ℂ prefAnalytic (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) := by
  rw [prefAnalytic_def]
  exact (((differentiableOn_id.pow 2).const_mul (4 : ℂ)).mul differentiableOn_W_analytic_avgR).div
    ((differentiableOn_Q_analytic_avgR.sub differentiableOn_one_sub_mul_W_avgR).pow 2)
    fun z hz => pow_ne_zero 2 (avgHeightR_mem_bounds hz).2.2.2

private theorem one_sub_b_mul_q_pow_ne_zero {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) (h : ℕ) :
    1 - bAnalytic z * qAnalytic z ^ h ≠ 0 := by
  obtain ⟨hq, hb, _, _⟩ := avgHeightR_mem_bounds hz
  intro h0
  have hnorm : ‖bAnalytic z * qAnalytic z ^ h‖ = 1 := by
    rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul, norm_pow] at hnorm
  have hqpow : ‖qAnalytic z‖ ^ h ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
  have hlt : ‖bAnalytic z‖ * ‖qAnalytic z‖ ^ h < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hqpow).trans_lt hb
  linarith

private theorem differentiableOn_sGtAnalytic_avgR (h : ℕ) :
    DifferentiableOn ℂ (sGtAnalytic h)
      (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) := by
  rw [sGtAnalytic_def]
  exact (differentiableOn_prefAnalytic_avgR.mul (differentiableOn_qAnalytic_avgR.pow h)).div
    ((differentiableOn_const (1 : ℂ)).sub
      (differentiableOn_bAnalytic_avgR.mul (differentiableOn_qAnalytic_avgR.pow h)))
    fun z hz => one_sub_b_mul_q_pow_ne_zero hz h

/-- `totalHeightAnalytic` is holomorphic on `rescaledDeltaDomain (rho : ℂ) (π / 4) avgHeightR`. -/
theorem differentiableOn_totalHeightAnalytic :
    DifferentiableOn ℂ totalHeightAnalytic
      (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) := by
  let ΔR := rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR
  have hΔR_open : IsOpen ΔR :=
    isOpen_rescaledDeltaDomain (by positivity) (by linarith [Real.pi_pos])
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨hq0, hb0, _, _⟩ := avgHeightR_mem_bounds hz₀
  let Mq : ℝ := (‖qAnalytic z₀‖ + 1) / 2
  let Mb : ℝ := (‖bAnalytic z₀‖ + 1) / 2
  let Mp : ℝ := ‖prefAnalytic z₀‖ + 1
  have hMq_lt : Mq < 1 := by dsimp [Mq]; linarith
  have hMq_nn : 0 ≤ Mq := by dsimp [Mq]; linarith [norm_nonneg (qAnalytic z₀)]
  have hMb_lt : Mb < 1 := by dsimp [Mb]; linarith
  have hMb_nn : 0 ≤ Mb := by dsimp [Mb]; linarith [norm_nonneg (bAnalytic z₀)]
  have hMp_pos : 0 < Mp := by dsimp [Mp]; linarith [norm_nonneg (prefAnalytic z₀)]
  have hq_cont : ContinuousAt (fun z : ℂ => ‖qAnalytic z‖) z₀ :=
    (differentiableOn_qAnalytic_avgR.differentiableAt (hΔR_open.mem_nhds hz₀)).continuousAt.norm
  have hb_cont : ContinuousAt (fun z : ℂ => ‖bAnalytic z‖) z₀ :=
    (differentiableOn_bAnalytic_avgR.differentiableAt (hΔR_open.mem_nhds hz₀)).continuousAt.norm
  have hp_cont : ContinuousAt (fun z : ℂ => ‖prefAnalytic z‖) z₀ :=
    (differentiableOn_prefAnalytic_avgR.differentiableAt (hΔR_open.mem_nhds hz₀)).continuousAt.norm
  have hev : ∀ᶠ z in 𝓝 z₀,
      z ∈ ΔR ∧ ‖qAnalytic z‖ < Mq ∧ ‖bAnalytic z‖ < Mb ∧ ‖prefAnalytic z‖ < Mp := by
    refine Filter.Eventually.and (hΔR_open.mem_nhds hz₀) ?_
    refine (hq_cont.tendsto.eventually (gt_mem_nhds (by dsimp [Mq]; linarith))).and ?_
    refine (hb_cont.tendsto.eventually (gt_mem_nhds (by dsimp [Mb]; linarith))).and ?_
    exact hp_cont.tendsto.eventually (gt_mem_nhds (by dsimp [Mp]; linarith))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  have hball_sub : Metric.ball z₀ r ⊆ ΔR := fun z hz => (hr_ball hz).1
  have hgeom : Summable fun h : ℕ => (Mp / (1 - Mb)) * Mq ^ h :=
    (summable_geometric_of_lt_one hMq_nn hMq_lt).mul_left (Mp / (1 - Mb))
  have hdiff_ball : DifferentiableOn ℂ totalHeightAnalytic (Metric.ball z₀ r) := by
    rw [totalHeightAnalytic_def]
    refine Complex.differentiableOn_tsum_of_summable_norm hgeom
      (fun h => (differentiableOn_sGtAnalytic_avgR h).mono hball_sub) Metric.isOpen_ball
      fun h z hz => ?_
    obtain ⟨_, hqz, hbz, hpz⟩ := hr_ball hz
    rw [sGtAnalytic_apply, norm_div, norm_mul, norm_pow]
    have hden_ge : 1 - Mb ≤ ‖1 - bAnalytic z * qAnalytic z ^ h‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (bAnalytic z * qAnalytic z ^ h)
      rw [norm_one, norm_mul, norm_pow] at hrev
      have hqle : ‖qAnalytic z‖ ^ h ≤ 1 := pow_le_one₀ (norm_nonneg _) (hqz.le.trans hMq_lt.le)
      have hprod_le : ‖bAnalytic z‖ * ‖qAnalytic z‖ ^ h ≤ Mb :=
        (mul_le_of_le_one_right (norm_nonneg _) hqle).trans hbz.le
      linarith
    have h1Mb : 0 < 1 - Mb := sub_pos.mpr hMb_lt
    calc ‖prefAnalytic z‖ * ‖qAnalytic z‖ ^ h / ‖1 - bAnalytic z * qAnalytic z ^ h‖
        ≤ Mp * Mq ^ h / (1 - Mb) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hpz.le (pow_le_pow_left₀ (norm_nonneg _) hqz.le h) (by positivity)
              hMp_pos.le)
            h1Mb hden_ge
      _ = (Mp / (1 - Mb)) * Mq ^ h := by ring
  exact hdiff_ball.differentiableAt (Metric.ball_mem_nhds z₀ hr_pos)

/-! ### Power Series Evaluation and Identification near `0` -/

private def IsEvalAt (z : ℂ) (p : PowerSeries ℚ) (v : ℂ) : Prop :=
  Summable (fun n : ℕ => ‖((PowerSeries.coeff n p : ℚ) : ℂ) * z ^ n‖) ∧
    ∑' n : ℕ, ((PowerSeries.coeff n p : ℚ) : ℂ) * z ^ n = v

private theorem isEvalAt_C (z : ℂ) (c : ℚ) : IsEvalAt z (PowerSeries.C c) (c : ℂ) := by
  have hzero : ∀ n : ℕ, n ≠ 0 →
      ((PowerSeries.coeff n (PowerSeries.C c) : ℚ) : ℂ) * z ^ n = 0 := by
    intro n hn
    simp [PowerSeries.coeff_C, hn]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hn; rw [hzero n hn, norm_zero]
  · rw [tsum_eq_single 0 hzero]; simp

private theorem isEvalAt_one (z : ℂ) : IsEvalAt z 1 1 := by
  simpa using isEvalAt_C z 1

private theorem isEvalAt_X (z : ℂ) : IsEvalAt z PowerSeries.X z := by
  have hzero : ∀ n : ℕ, n ≠ 1 → ((PowerSeries.coeff n (PowerSeries.X : PowerSeries ℚ) : ℚ) : ℂ) *
      z ^ n = 0 := by
    intro n hn
    simp [PowerSeries.coeff_X, hn]
  refine ⟨summable_of_ne_finset_zero (s := {1}) fun n hn => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hn; rw [hzero n hn, norm_zero]
  · rw [tsum_eq_single 1 hzero]; simp

private theorem isEvalAt_add {z : ℂ} {p q : PowerSeries ℚ} {u v : ℂ}
    (hp : IsEvalAt z p u) (hq : IsEvalAt z q v) : IsEvalAt z (p + q) (u + v) := by
  refine ⟨(hp.1.add hq.1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_, ?_⟩
  · simp only [map_add, Rat.cast_add, add_mul]; exact norm_add_le _ _
  · have hrew : (fun n : ℕ => ((PowerSeries.coeff n (p + q) : ℚ) : ℂ) * z ^ n) =
        fun n => ((PowerSeries.coeff n p : ℚ) : ℂ) * z ^ n +
          ((PowerSeries.coeff n q : ℚ) : ℂ) * z ^ n := by
      ext n; simp [map_add, Rat.cast_add, add_mul]
    rw [hrew, hp.1.of_norm.tsum_add hq.1.of_norm, hp.2, hq.2]

private theorem isEvalAt_sub {z : ℂ} {p q : PowerSeries ℚ} {u v : ℂ}
    (hp : IsEvalAt z p u) (hq : IsEvalAt z q v) : IsEvalAt z (p - q) (u - v) := by
  refine ⟨(hp.1.add hq.1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_, ?_⟩
  · simp only [map_sub, Rat.cast_sub, sub_mul]; exact norm_sub_le _ _
  · have hrew : (fun n : ℕ => ((PowerSeries.coeff n (p - q) : ℚ) : ℂ) * z ^ n) =
        fun n => ((PowerSeries.coeff n p : ℚ) : ℂ) * z ^ n -
          ((PowerSeries.coeff n q : ℚ) : ℂ) * z ^ n := by
      ext n; simp [map_sub, Rat.cast_sub, sub_mul]
    rw [hrew, hp.1.of_norm.tsum_sub hq.1.of_norm, hp.2, hq.2]

private theorem isEvalAt_mul {z : ℂ} {p q : PowerSeries ℚ} {u v : ℂ}
    (hp : IsEvalAt z p u) (hq : IsEvalAt z q v) : IsEvalAt z (p * q) (u * v) := by
  let a : ℕ → ℂ := fun n => ((PowerSeries.coeff n p : ℚ) : ℂ) * z ^ n
  let b : ℕ → ℂ := fun n => ((PowerSeries.coeff n q : ℚ) : ℂ) * z ^ n
  have hterm : ∀ n : ℕ, ((PowerSeries.coeff n (p * q) : ℚ) : ℂ) * z ^ n =
      ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := fun n => by
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    simp only [a, b, Rat.cast_mul]
    rw [← hsum, pow_add]; ring
  refine ⟨?_, ?_⟩
  · simpa only [hterm] using summable_norm_sum_mul_antidiagonal_of_summable_norm hp.1 hq.1
  · simp_rw [hterm]
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp.1 hq.1, hp.2, hq.2]

private theorem isEvalAt_pow {z : ℂ} {p : PowerSeries ℚ} {u : ℂ}
    (hp : IsEvalAt z p u) : ∀ k : ℕ, IsEvalAt z (p ^ k) (u ^ k)
  | 0 => by simpa using isEvalAt_one z
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact isEvalAt_mul (isEvalAt_pow hp k) hp

private theorem isEvalAt_eq {z : ℂ} {p : PowerSeries ℚ} {u v : ℂ}
    (h1 : IsEvalAt z p u) (h2 : IsEvalAt z p v) : u = v :=
  h1.2.symm.trans h2.2

private theorem summable_norm_q_ps_of_lt {z : ℂ} (hz : ‖z‖ < 1 / 5)
    (hsm : IsEvalAt z sm_ps (smAnalytic z)) :
    Summable fun n : ℕ => ‖((PowerSeries.coeff n q_ps : ℚ) : ℂ) * z ^ n‖ := by
  let T : PowerSeries ℚ := PowerSeries.X ^ 2 * (1 + (1 + PowerSeries.X) * sm_ps) ^ 2
  have hT : IsEvalAt z T (z ^ 2 * (1 + (1 + z) * smAnalytic z) ^ 2) := by
    exact isEvalAt_mul (isEvalAt_pow (isEvalAt_X z) 2)
      (isEvalAt_pow (isEvalAt_add (isEvalAt_one z)
        (isEvalAt_mul (isEvalAt_add (isEvalAt_one z) (isEvalAt_X z)) hsm)) 2)
  have hrew : ∀ n : ℕ, ‖((PowerSeries.coeff n q_ps : ℚ) : ℂ) * z ^ n‖ =
      ((PowerSeries.coeff n q_ps : ℚ) : ℝ) * ‖z‖ ^ n := fun n => by
    rw [norm_mul, norm_pow, Complex.norm_ratCast,
      abs_of_nonneg (by exact_mod_cast coeff_q_ps_nonneg n)]
  simp_rw [hrew]
  refine summable_of_sum_range_le
    (c := ∑' n : ℕ, ‖((PowerSeries.coeff n T : ℚ) : ℂ) * z ^ n‖)
    (fun n => mul_nonneg (by exact_mod_cast coeff_q_ps_nonneg n) (pow_nonneg (norm_nonneg z) n))
    fun N => ?_
  have hcoeff_eq : ∀ n : ℕ,
      2 * ((PowerSeries.coeff n q_ps : ℚ) : ℝ) * ‖z‖ ^ n =
        (if 2 ≤ n then ((PowerSeries.coeff (n - 2) q_ps : ℚ) : ℝ) * ‖z‖ ^ n else 0) +
          ((PowerSeries.coeff n T : ℚ) : ℝ) * ‖z‖ ^ n := fun n => by
    have hc := congrArg (PowerSeries.coeff n) two_sub_X_sq_mul_q_ps
    rw [sub_mul, map_sub,
      show (2 : PowerSeries ℚ) * q_ps = PowerSeries.C 2 * q_ps by
        rw [← map_ofNat PowerSeries.C 2],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at hc
    have hcr : (2 : ℝ) * ((PowerSeries.coeff n q_ps : ℚ) : ℝ) -
        (if 2 ≤ n then ((PowerSeries.coeff (n - 2) q_ps : ℚ) : ℝ) else 0) =
        ((PowerSeries.coeff n T : ℚ) : ℝ) := by
      split_ifs at hc ⊢ <;> exact_mod_cast hc
    split_ifs at hcr ⊢ <;> linear_combination ‖z‖ ^ n * hcr
  have hsum2 : 2 * ∑ n ∈ Finset.range N, ((PowerSeries.coeff n q_ps : ℚ) : ℝ) * ‖z‖ ^ n =
      (∑ n ∈ Finset.range N,
        if 2 ≤ n then ((PowerSeries.coeff (n - 2) q_ps : ℚ) : ℝ) * ‖z‖ ^ n else 0) +
        ∑ n ∈ Finset.range N, ((PowerSeries.coeff n T : ℚ) : ℝ) * ‖z‖ ^ n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mul_assoc]; exact hcoeff_eq n
  have hshift_le :
      (∑ n ∈ Finset.range N,
        if 2 ≤ n then ((PowerSeries.coeff (n - 2) q_ps : ℚ) : ℝ) * ‖z‖ ^ n else 0) ≤
        ‖z‖ ^ 2 * ∑ n ∈ Finset.range N, ((PowerSeries.coeff n q_ps : ℚ) : ℝ) * ‖z‖ ^ n := by
    have hsplit : ∑ n ∈ Finset.range N,
        (if 2 ≤ n then ((PowerSeries.coeff (n - 2) q_ps : ℚ) : ℝ) * ‖z‖ ^ n else 0) ≤
        ∑ n ∈ Finset.range N, ‖z‖ ^ 2 * (((PowerSeries.coeff n q_ps : ℚ) : ℝ) * ‖z‖ ^ n) := by
      cases N with
      | zero => simp
      | succ m =>
        cases m with
        | zero =>
          simp only [Nat.zero_add, Finset.sum_range_one, show ¬(2 ≤ 0) by omega, ↓reduceIte,
            pow_zero, mul_one]
          exact mul_nonneg (sq_nonneg _) (by exact_mod_cast coeff_q_ps_nonneg 0)
        | succ k =>
          have hlhs : ∑ n ∈ Finset.range (2 + k),
              (if 2 ≤ n then ((PowerSeries.coeff (n - 2) q_ps : ℚ) : ℝ) * ‖z‖ ^ n else 0) =
              ∑ j ∈ Finset.range k,
                ‖z‖ ^ 2 * (((PowerSeries.coeff j q_ps : ℚ) : ℝ) * ‖z‖ ^ j) := by
            rw [Finset.sum_range_add (fun n =>
              if 2 ≤ n then ((PowerSeries.coeff (n - 2) q_ps : ℚ) : ℝ) * ‖z‖ ^ n else 0) 2 k]
            have h01 : ∑ i ∈ Finset.range 2,
                (if 2 ≤ i then ((PowerSeries.coeff (i - 2) q_ps : ℚ) : ℝ) * ‖z‖ ^ i else 0) =
                0 := by
              simp [Finset.sum_range_succ]
            rw [h01, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hge : 2 ≤ 2 + j := by omega
            simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
            rw [pow_add]; ring
          rw [show k + 1 + 1 = 2 + k by omega, hlhs]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun i _ _ => mul_nonneg (sq_nonneg _)
              (mul_nonneg (by exact_mod_cast coeff_q_ps_nonneg i) (pow_nonneg (norm_nonneg z) i))
    rw [← Finset.mul_sum] at hsplit
    exact hsplit
  have hT_le : ∑ n ∈ Finset.range N, ((PowerSeries.coeff n T : ℚ) : ℝ) * ‖z‖ ^ n ≤
      ∑' n : ℕ, ‖((PowerSeries.coeff n T : ℚ) : ℂ) * z ^ n‖ := by
    calc ∑ n ∈ Finset.range N, ((PowerSeries.coeff n T : ℚ) : ℝ) * ‖z‖ ^ n
        ≤ ∑ n ∈ Finset.range N, ‖((PowerSeries.coeff n T : ℚ) : ℂ) * z ^ n‖ := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_ratCast]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (norm_nonneg z) n)
      _ ≤ ∑' n : ℕ, ‖((PowerSeries.coeff n T : ℚ) : ℂ) * z ^ n‖ :=
          hT.1.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _
  have h1le : (1 : ℝ) ≤ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hS_nn : 0 ≤ ∑ n ∈ Finset.range N, ((PowerSeries.coeff n q_ps : ℚ) : ℝ) * ‖z‖ ^ n :=
    Finset.sum_nonneg fun n _ =>
      mul_nonneg (by exact_mod_cast coeff_q_ps_nonneg n) (pow_nonneg (norm_nonneg z) n)
  nlinarith

private theorem hasSum_sGtAnalytic_near_zero :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 16 ∧
      ∀ z : ℂ, ‖z‖ < r₀ → ∀ h : ℕ,
        HasSum (fun n : ℕ => (gtHeightSkewMotzkinCount h n : ℂ) * z ^ n) (sGtAnalytic h z) := by
  obtain ⟨r₁, hr₁_pos, hr₁_sm⟩ := Metric.eventually_nhds_iff.mp hasSum_smAnalytic_near_zero
  let r₀ : ℝ := min (min r₁ (1 / 16)) (rho / 2)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr₁_pos (by norm_num)) (half_pos rho_pos)
  refine ⟨r₀, hr₀_pos, (min_le_left _ _).trans (min_le_right _ _), fun z hz h => ?_⟩
  have hz_r₁ : ‖z‖ < r₁ := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hz_16 : ‖z‖ < 1 / 16 := hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hz_5 : ‖z‖ < 1 / 5 := by linarith
  have hz_1 : ‖z‖ < 1 := by linarith
  have hz_ΔR : z ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR := by
    rw [mem_rescaledDeltaDomain_iff]
    refine ball_subset_deltaDomain (by linarith [Real.pi_pos]) avgHeightR_gt_one.le ?_
    rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg rho_pos.le, div_lt_one rho_pos]
    have hle : r₀ ≤ rho / 2 := min_le_right _ _
    linarith [rho_pos]
  have hsm_norm : Summable fun n : ℕ => ‖(skewMotzkinCount n : ℂ) * z ^ n‖ := by
    refine (summable_geometric_of_lt_one (by norm_num)
      (show (4 / 5 : ℝ) < 1 by norm_num)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hle : (skewMotzkinCount n : ℝ) ≤ 4 ^ n := by
      exact_mod_cast skewMotzkinCount_le_four_pow n
    calc (skewMotzkinCount n : ℝ) * ‖z‖ ^ n
        ≤ 4 ^ n * (1 / 5 : ℝ) ^ n :=
          mul_le_mul hle (pow_le_pow_left₀ (norm_nonneg z) hz_5.le n) (by positivity)
            (by positivity)
      _ = (4 / 5 : ℝ) ^ n := by rw [← mul_pow]; ring
  have hsm_eval : IsEvalAt z sm_ps (smAnalytic z) := by
    have hsum := hr₁_sm (by simpa [dist_zero_right] using hz_r₁)
    refine ⟨?_, ?_⟩
    · simpa [coeff_sm_ps] using hsm_norm
    · simpa [coeff_sm_ps] using hsum.tsum_eq
  have hW_eval : IsEvalAt z W_ps (W_analytic z) := by
    have hW_ps_eq : W_ps =
        (1 - PowerSeries.X) ^ 2 - PowerSeries.C 2 * PowerSeries.X ^ 2 * sm_ps := by
      have h2 := two_mul_X_sq_mul_sm_ps
      rw [map_ofNat]
      linear_combination h2
    have hW_an_eq : W_analytic z = (1 - z) ^ 2 - 2 * z ^ 2 * smAnalytic z := by
      by_cases hz0 : z = 0
      · subst hz0; simp
      · have h2z : (2 : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
        have h1 : 2 * z ^ 2 * smAnalytic z = (1 - z) ^ 2 - W_analytic z := by
          rw [smAnalytic_of_ne_zero hz0, mul_div_cancel₀ _ h2z]
        linear_combination h1
    rw [hW_ps_eq, hW_an_eq]
    have h2c : IsEvalAt z (PowerSeries.C (2 : ℚ)) (2 : ℂ) := by simpa using isEvalAt_C z 2
    exact isEvalAt_sub (isEvalAt_pow (isEvalAt_sub (isEvalAt_one z) (isEvalAt_X z)) 2)
      (isEvalAt_mul (isEvalAt_mul h2c (isEvalAt_pow (isEvalAt_X z) 2)) hsm_eval)
  have hb_eval : IsEvalAt z b_ps (bAnalytic z) := by
    rw [b_ps_def, bAnalytic_eq_sq]
    exact isEvalAt_pow (isEvalAt_sub
      (isEvalAt_mul (isEvalAt_sub (isEvalAt_one z) (isEvalAt_X z)) hsm_eval) (isEvalAt_one z)) 2
  have hq_eval : IsEvalAt z q_ps (qAnalytic z) := by
    have hq_norm := summable_norm_q_ps_of_lt hz_5 hsm_eval
    set qv : ℂ := ∑' n : ℕ, ((PowerSeries.coeff n q_ps : ℚ) : ℂ) * z ^ n
    have hq_self : IsEvalAt z q_ps qv := ⟨hq_norm, rfl⟩
    have h2_eval : IsEvalAt z (PowerSeries.C (2 : ℚ) - PowerSeries.X ^ 2) (2 - z ^ 2) :=
      isEvalAt_sub (by simpa using isEvalAt_C z 2) (isEvalAt_pow (isEvalAt_X z) 2)
    have hlhs := isEvalAt_mul h2_eval hq_self
    have hrhs := isEvalAt_mul (isEvalAt_pow (isEvalAt_X z) 2)
      (isEvalAt_pow (isEvalAt_add (isEvalAt_one z)
        (isEvalAt_mul (isEvalAt_add (isEvalAt_one z) (isEvalAt_X z)) hsm_eval)) 2)
    have hps : (PowerSeries.C (2 : ℚ) - PowerSeries.X ^ 2) * q_ps =
        PowerSeries.X ^ 2 * (1 + (1 + PowerSeries.X) * sm_ps) ^ 2 := by
      rw [map_ofNat]; exact two_sub_X_sq_mul_q_ps
    rw [hps] at hlhs
    have heq := isEvalAt_eq hlhs hrhs
    have h2z_ne : (2 : ℂ) - z ^ 2 ≠ 0 := by
      intro h0
      have hsq : ‖z‖ ^ 2 = 2 := by
        have : z ^ 2 = 2 := by linear_combination -h0
        simpa [norm_pow] using congrArg norm this
      nlinarith [norm_nonneg z]
    have hqv : qv = qAnalytic z := by
      rw [qAnalytic_eq_div hz_1, eq_div_iff h2z_ne]
      linear_combination heq
    rw [← hqv]
    exact hq_self
  have hsGt_norm : Summable fun n : ℕ => ‖(gtHeightSkewMotzkinCount h n : ℂ) * z ^ n‖ := by
    refine hsm_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    have hle : gtHeightSkewMotzkinCount h n ≤ skewMotzkinCount n := by
      have := boundedSkewMotzkinCount_add_gtHeight h n; omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (pow_nonneg (norm_nonneg z) n)
  set shv : ℂ := ∑' n : ℕ, (gtHeightSkewMotzkinCount h n : ℂ) * z ^ n
  have hsGt_eval : IsEvalAt z (sGtSeries h) shv := by
    refine ⟨?_, ?_⟩
    · simpa only [coeff_sGtSeries, Rat.cast_natCast] using hsGt_norm
    · simp only [coeff_sGtSeries, Rat.cast_natCast]; rfl
  have hQ_eval : IsEvalAt z Q_ps (Q_analytic z) := by
    rw [Q_ps_def, Q_analytic_apply]
    have h3 : IsEvalAt z (PowerSeries.C (3 : ℚ)) (3 : ℂ) := by simpa using isEvalAt_C z 3
    have h3X : IsEvalAt z (3 * PowerSeries.X) (3 * z) := by
      rw [← map_ofNat PowerSeries.C 3]
      exact isEvalAt_mul h3 (isEvalAt_X z)
    exact isEvalAt_sub (isEvalAt_add (isEvalAt_sub (isEvalAt_pow (isEvalAt_X z) 3)
      (isEvalAt_pow (isEvalAt_X z) 2)) h3X) (isEvalAt_one z)
  have hQW_eval :=
    isEvalAt_sub hQ_eval (isEvalAt_mul (isEvalAt_sub (isEvalAt_one z) (isEvalAt_X z)) hW_eval)
  have h1bq_eval :=
    isEvalAt_sub (isEvalAt_one z) (isEvalAt_mul hb_eval (isEvalAt_pow hq_eval h))
  have hlhs_eval := isEvalAt_mul (isEvalAt_mul (isEvalAt_pow hQW_eval 2) h1bq_eval) hsGt_eval
  have h4_eval : IsEvalAt z (PowerSeries.C (4 : ℚ)) (4 : ℂ) := by simpa using isEvalAt_C z 4
  have hrhs_eval : IsEvalAt z (4 * PowerSeries.X ^ 2 * W_ps * q_ps ^ h)
      (4 * z ^ 2 * W_analytic z * qAnalytic z ^ h) := by
    have h4X : IsEvalAt z (4 * PowerSeries.X ^ 2) (4 * z ^ 2) := by
      rw [← map_ofNat PowerSeries.C 4]
      exact isEvalAt_mul h4_eval (isEvalAt_pow (isEvalAt_X z) 2)
    exact isEvalAt_mul (isEvalAt_mul h4X hW_eval) (isEvalAt_pow hq_eval h)
  rw [sGtSeries_simplified h] at hlhs_eval
  have heq := isEvalAt_eq hlhs_eval hrhs_eval
  have hden1 : (Q_analytic z - (1 - z) * W_analytic z) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Q_sub_one_sub_mul_W_ne_zero z)
  have hden2 : 1 - bAnalytic z * qAnalytic z ^ h ≠ 0 := one_sub_b_mul_q_pow_ne_zero hz_ΔR h
  have hshv : shv = sGtAnalytic h z := by
    rw [sGtAnalytic_apply, prefAnalytic_apply, div_mul_eq_mul_div, div_div,
      eq_div_iff (mul_ne_zero hden1 hden2)]
    linear_combination heq
  rw [← hshv]
  exact hsGt_norm.of_norm.hasSum

/-- Near `0`, the combinatorial power series `∑ (totalHeightSum n : ℂ) * z ^ n` sums to
`totalHeightAnalytic z`. -/
theorem hasSum_totalHeightAnalytic_near_zero :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ => (totalHeightSum n : ℂ) * z ^ n) (totalHeightAnalytic z) := by
  obtain ⟨r₀, hr₀_pos, hr₀_le, hsum_h⟩ := hasSum_sGtAnalytic_near_zero
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀_pos] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz_16 : ‖z‖ < 1 / 16 := hz.trans_le hr₀_le
  let f : ℕ → ℕ → ℂ := fun h n => (gtHeightSkewMotzkinCount h n : ℂ) * z ^ n
  have hrow_sum : ∀ h : ℕ, Summable (f h) := fun h => (hsum_h z hz h).summable
  have hcol_sum : ∀ n : ℕ, Summable (fun h : ℕ => f h n) := fun n =>
    summable_of_ne_finset_zero (s := Finset.range n) fun h hh => by
      have hge : n ≤ h := by simpa [Finset.mem_range] using hh
      simp [f, gtHeightSkewMotzkinCount_eq_zero_of_ge hge]
  have hcol_norm_tsum : ∀ n : ℕ, ∑' h : ℕ, ‖f h n‖ = (totalHeightSum n : ℝ) * ‖z‖ ^ n := fun n => by
    have hzero : ∀ h ∉ Finset.range n, ‖f h n‖ = 0 := fun h hh => by
      have hge : n ≤ h := by simpa [Finset.mem_range] using hh
      simp [f, gtHeightSkewMotzkinCount_eq_zero_of_ge hge]
    rw [tsum_eq_sum hzero]
    simp only [f, norm_mul, norm_pow, Complex.norm_natCast]
    rw [← Finset.sum_mul, totalHeightSum_eq_sum_gtHeight n, Nat.cast_sum]
  have htot_norm : Summable fun n : ℕ => (totalHeightSum n : ℝ) * ‖z‖ ^ n := by
    refine (summable_geometric_of_lt_one (by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hle1 : (totalHeightSum n : ℝ) ≤ (n : ℝ) * (skewMotzkinCount n : ℝ) := by
      exact_mod_cast totalHeightSum_le n
    have hle2 : (skewMotzkinCount n : ℝ) ≤ 4 ^ n := by
      exact_mod_cast skewMotzkinCount_le_four_pow n
    have hle3 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (totalHeightSum n : ℝ) * ‖z‖ ^ n
        ≤ ((n : ℝ) * 4 ^ n) * (1 / 16 : ℝ) ^ n :=
          mul_le_mul (hle1.trans (mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg n)))
            (pow_le_pow_left₀ (norm_nonneg z) hz_16.le n) (by positivity) (by positivity)
      _ ≤ (2 ^ n * 4 ^ n) * (1 / 16 : ℝ) ^ n := by gcongr
      _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
  have hprod_norm : Summable fun p : ℕ × ℕ => ‖f p.2 p.1‖ := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => (hcol_sum n).norm, ?_⟩
    simpa only [hcol_norm_tsum] using htot_norm
  have hprod_norm' : Summable fun p : ℕ × ℕ => ‖Function.uncurry f p‖ := by
    have hcomp : (fun p : ℕ × ℕ => ‖Function.uncurry f p‖) =
        (fun p : ℕ × ℕ => ‖f p.2 p.1‖) ∘ Prod.swap := rfl
    rw [hcomp]
    exact hprod_norm.comp_injective Prod.swap_injective
  have hprod_swap : Summable (Function.uncurry f) := hprod_norm'.of_norm
  have hcomm : ∑' h : ℕ, ∑' n : ℕ, f h n = ∑' n : ℕ, ∑' h : ℕ, f h n :=
    (hprod_swap.tsum_comm' hrow_sum hcol_sum).symm
  have hinner : ∀ n : ℕ, ∑' h : ℕ, f h n = (totalHeightSum n : ℂ) * z ^ n := fun n => by
    have hzero : ∀ h ∉ Finset.range n, f h n = 0 := fun h hh => by
      have hge : n ≤ h := by simpa [Finset.mem_range] using hh
      simp [f, gtHeightSkewMotzkinCount_eq_zero_of_ge hge]
    rw [tsum_eq_sum hzero]
    simp only [f]
    rw [← Finset.sum_mul, totalHeightSum_eq_sum_gtHeight n, Nat.cast_sum]
  have hval : totalHeightAnalytic z = ∑' n : ℕ, (totalHeightSum n : ℂ) * z ^ n := by
    rw [totalHeightAnalytic_apply]
    calc ∑' h : ℕ, sGtAnalytic h z
        = ∑' h : ℕ, ∑' n : ℕ, f h n := tsum_congr fun h => (hsum_h z hz h).tsum_eq.symm
      _ = ∑' n : ℕ, ∑' h : ℕ, f h n := hcomm
      _ = ∑' n : ℕ, (totalHeightSum n : ℂ) * z ^ n := tsum_congr hinner
  rw [hval]
  refine (htot_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_).of_norm.hasSum
  rw [norm_mul, norm_pow, Complex.norm_natCast]

/-! ### Logarithmic Singularity at `z = rho` and Section 5 Main Theorems -/

private theorem isBigO_div_sub_div {α : Type*} {l : Filter α}
    {N D g : α → ℂ} {N₀ D₀ : ℂ} (hD₀ : D₀ ≠ 0)
    (hN : (fun x => N x - N₀) =O[l] g) (hD : (fun x => D x - D₀) =O[l] g)
    (hD_lim : Tendsto D l (𝓝 D₀)) :
    (fun x => N x / D x - N₀ / D₀) =O[l] g := by
  have hND₀ : (fun x => (N x - N₀) * D₀) =O[l] g :=
    (hN.const_mul_left D₀).congr_left fun x => mul_comm _ _
  have hnum : (fun x => (N x - N₀) * D₀ - N₀ * (D x - D₀)) =O[l] g :=
    hND₀.sub (hD.const_mul_left N₀)
  have hinv_lim : Tendsto (fun x => (D x * D₀)⁻¹) l (𝓝 (D₀ * D₀)⁻¹) :=
    (hD_lim.mul_const D₀).inv₀ (mul_ne_zero hD₀ hD₀)
  have hinv_bd : (fun x => (D x * D₀)⁻¹) =O[l] (fun _ => (1 : ℂ)) :=
    hinv_lim.isBigO_one ℂ
  have hprod : (fun x => ((N x - N₀) * D₀ - N₀ * (D x - D₀)) * (D x * D₀)⁻¹) =O[l] g := by
    simpa only [mul_one] using hnum.mul hinv_bd
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hD_lim.eventually_ne hD₀] with x hDx
  field_simp [hDx, hD₀]
  ring

private theorem isBigO_mul_sub_mul {α : Type*} {l : Filter α}
    {A B g : α → ℂ} {A₀ B₀ : ℂ}
    (hA : (fun x => A x - A₀) =O[l] g) (hB : (fun x => B x - B₀) =O[l] g)
    (hA_lim : Tendsto A l (𝓝 A₀)) :
    (fun x => A x * B x - A₀ * B₀) =O[l] g := by
  have h1 : (fun x => A x * (B x - B₀)) =O[l] g := by
    simpa only [one_mul] using (hA_lim.isBigO_one ℂ).mul hB
  have h2 : (fun x => (A x - A₀) * B₀) =O[l] g :=
    (hA.const_mul_left B₀).congr_left fun x => mul_comm _ _
  refine (h1.add h2).congr' (Filter.Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  ring

private theorem norm_log_mul_sqrt_tendsto_zero :
    Tendsto (fun w : ℂ => ‖w‖ ^ (1 / 2 : ℝ) * ‖Complex.log w‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hdom : Tendsto (fun w : ℂ => 4 * ‖w‖ ^ (1 / 4 : ℝ) + Real.pi * ‖w‖ ^ (1 / 2 : ℝ))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hnorm0 : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have h14 : Tendsto (fun w : ℂ => ‖w‖ ^ (1 / 4 : ℝ)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        (ContinuousAt.rpow_const (continuous_norm.continuousAt (x := (0 : ℂ)))
          (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).tendsto.mono_left nhdsWithin_le_nhds
    have h12 : Tendsto (fun w : ℂ => ‖w‖ ^ (1 / 2 : ℝ)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (ContinuousAt.rpow_const (continuous_norm.continuousAt (x := (0 : ℂ)))
          (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (h14.const_mul 4).add (h12.const_mul Real.pi)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with w hw0 hw1
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_le1 : ‖w‖ ≤ 1 :=
    (by simpa [Metric.mem_ball, dist_zero_right] using hw1 : ‖w‖ < 1).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg w) _) (norm_nonneg _))]
  have hlog_norm : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
    have h1 : ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
      Complex.norm_le_abs_re_add_abs_im (Complex.log w)
    rw [Complex.log_re, Complex.log_im] at h1
    have harg := Complex.abs_arg_le_pi w
    linarith
  have habs_log : |Real.log ‖w‖| ≤ 4 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by
    have hlog_np : Real.log ‖w‖ ≤ 0 := Real.log_nonpos hw_pos.le hw_le1
    rw [abs_of_nonpos hlog_np]
    have hpow_pos : 0 < ‖w‖ ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hw_pos _
    have hle := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hw_pos] at hle
    linarith
  have hpow_mul : ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (-(1 / 4 : ℝ)) = ‖w‖ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hw_pos]; norm_num
  calc ‖w‖ ^ (1 / 2 : ℝ) * ‖Complex.log w‖
      ≤ ‖w‖ ^ (1 / 2 : ℝ) * (4 * ‖w‖ ^ (-(1 / 4 : ℝ)) + Real.pi) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (norm_nonneg w) _)
    _ = 4 * (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (-(1 / 4 : ℝ))) + Real.pi * ‖w‖ ^ (1 / 2 : ℝ) := by ring
    _ = 4 * ‖w‖ ^ (1 / 4 : ℝ) + Real.pi * ‖w‖ ^ (1 / 2 : ℝ) := by rw [hpow_mul]

/-- **Logarithmic singularity at `z = rho` (`main.tex:446-449`)**: there exists a constant `L : ℂ`
such that `totalHeightAnalytic z + cLog * log (1 - z / rho) → L` as `z → rho` inside
`rescaledDeltaDomain (rho : ℂ) (π / 4) avgHeightR`. -/
theorem totalHeightAnalytic_log_singularity :
    ∃ L : ℂ, Filter.Tendsto
      (fun z : ℂ => totalHeightAnalytic z + (cLog : ℂ) * Complex.log (1 - z / (rho : ℂ)))
      (𝓝[rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR] (rho : ℂ)) (𝓝 L) := by
  let ΔR := rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR
  let l := 𝓝[ΔR] (rho : ℂ)
  let sFun : ℂ → ℂ := fun z => (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)
  let tFun : ℂ → ℂ := fun z => -Complex.log (qAnalytic z)
  let gSqrt : ℂ → ℂ := fun z => (gPoly z) ^ (1 / 2 : ℂ)
  have hW_eq : ∀ z : ℂ, W_analytic z = sFun z * gSqrt z := fun z => W_analytic_apply z
  have hrho_ne : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rho_pos.ne'
  have h1z_lim : Tendsto (fun z : ℂ => 1 - z / (rho : ℂ)) l (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ => 1 - z / (rho : ℂ)) (rho : ℂ) := by fun_prop
    simpa [div_self hrho_ne] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1z_ne : ∀ z ∈ ΔR, 1 - z / (rho : ℂ) ≠ 0 := fun z hz => by
    rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz
    exact sub_ne_zero.mpr hz.2.1.symm
  have hs_ne : ∀ z ∈ ΔR, sFun z ≠ 0 := fun z hz =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl (h1z_ne z hz))
  have hs_norm : ∀ z ∈ ΔR, ‖sFun z‖ = ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ) := fun z hz => by
    simp only [sFun, Complex.norm_cpow_of_ne_zero (h1z_ne z hz)]; simp
  have hs_zero : Tendsto sFun l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc : ContinuousAt (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ)) (rho : ℂ) :=
      (show ContinuousAt (fun z : ℂ => ‖1 - z / (rho : ℂ)‖) (rho : ℂ) by fun_prop).rpow_const
        (Or.inr (by norm_num))
    have h0 : Tendsto (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ)) l (𝓝 0) := by
      simpa [div_self hrho_ne] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hs_norm z hz).symm
  -- Step 1: `z - rho = O(sFun z)` and differentiability at `rho` implies `f z - f rho = O(sFun z)`.
  have hz_sub_O : (fun z : ℂ => z - (rho : ℂ)) =O[l] sFun := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨rho, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hs_zero.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)]
      with z hz hs1
    have h1 : z - (rho : ℂ) = -((rho : ℂ) * (1 - z / (rho : ℂ))) := by
      field_simp [hrho_ne]; ring
    have hs_le1 : ‖sFun z‖ ≤ 1 :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hs1 : ‖sFun z‖ < 1).le
    have hsq : ‖1 - z / (rho : ℂ)‖ = ‖sFun z‖ ^ 2 := by
      rw [hs_norm z hz, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg rho_pos.le, hsq]
    have hnsq : ‖sFun z‖ ^ 2 ≤ ‖sFun z‖ := by nlinarith [norm_nonneg (sFun z)]
    exact mul_le_mul_of_nonneg_left hnsq rho_pos.le
  have hdiff_O : ∀ {f : ℂ → ℂ}, DifferentiableAt ℂ f (rho : ℂ) →
      (fun z : ℂ => f z - f (rho : ℂ)) =O[l] sFun := fun hf =>
    (hf.isBigO_sub.mono nhdsWithin_le_nhds).trans hz_sub_O
  have hgSqrt_diff : DifferentiableAt ℂ gSqrt (rho : ℂ) := by
    have hg_diff : DifferentiableAt ℂ gPoly (rho : ℂ) := by rw [gPoly_def]; fun_prop
    have hre : 0 < (gPoly (rho : ℂ)).re := by
      refine gPoly_re_pos ?_
      rw [Complex.norm_real, Real.norm_of_nonneg rho_pos.le]; linarith [rho_pos]
    exact hg_diff.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hre))
  have hA_diff : DifferentiableAt ℂ A_analytic (rho : ℂ) := by rw [A_analytic_def]; fun_prop
  have hQ_diff : DifferentiableAt ℂ Q_analytic (rho : ℂ) := by rw [Q_analytic_def]; fun_prop
  have hA_ne : A_analytic (rho : ℂ) ≠ 0 := by
    rw [A_analytic_rho]; exact Complex.ofReal_ne_zero.mpr cL0_pos.ne'
  have hQ_ne : Q_analytic (rho : ℂ) ≠ 0 := by
    rw [Q_analytic_rho]; exact Complex.ofReal_ne_zero.mpr (by nlinarith [rho_pos])
  -- Step 2: `prefAnalytic z / sFun z = cLead * sqrt rho + O(sFun z)`.
  have hW_O : W_analytic =O[l] sFun := by
    have hbd : gSqrt =O[l] (fun _ => (1 : ℂ)) :=
      (continuousAt_gPoly_sqrt_rho.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
    have hmul := (Asymptotics.isBigO_refl sFun l).mul hbd
    simpa only [mul_one, W_analytic_def] using hmul
  have hW_zero : Tendsto W_analytic l (𝓝 0) := hW_O.trans_tendsto hs_zero
  have hdenQ_O : (fun z : ℂ => (Q_analytic z - (1 - z) * W_analytic z) - Q_analytic (rho : ℂ))
      =O[l] sFun := by
    have h1 := hdiff_O hQ_diff
    have h1z_bd : (fun z : ℂ => 1 - z) =O[l] (fun _ => (1 : ℂ)) :=
      ((show ContinuousAt (fun z : ℂ => 1 - z) (rho : ℂ) by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds).isBigO_one ℂ
    have h2 : (fun z : ℂ => (1 - z) * W_analytic z) =O[l] sFun := by
      simpa only [one_mul] using h1z_bd.mul hW_O
    refine (h1.sub h2).congr' (Filter.Eventually.of_forall fun z => ?_) EventuallyEq.rfl
    ring
  have hdenQ_lim : Tendsto (fun z : ℂ => Q_analytic z - (1 - z) * W_analytic z) l
      (𝓝 (Q_analytic (rho : ℂ))) := by
    have h1 : Tendsto Q_analytic l (𝓝 (Q_analytic (rho : ℂ))) :=
      hQ_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℂ => (1 - z) * W_analytic z) l (𝓝 0) := by
      simpa using ((show ContinuousAt (fun z : ℂ => 1 - z) (rho : ℂ) by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds).mul hW_zero
    simpa using h1.sub h2
  have hdenQ2_O : (fun z : ℂ => (Q_analytic z - (1 - z) * W_analytic z) ^ 2 -
      Q_analytic (rho : ℂ) ^ 2) =O[l] sFun := by
    simpa only [sq] using isBigO_mul_sub_mul hdenQ_O hdenQ_O hdenQ_lim
  let prefNum : ℂ → ℂ := fun z => 4 * z ^ 2 * gSqrt z
  have hprefNum_diff : DifferentiableAt ℂ prefNum (rho : ℂ) :=
    (((differentiableAt_id.pow 2).const_mul (4 : ℂ)).mul hgSqrt_diff)
  have hpref_val : prefNum (rho : ℂ) / Q_analytic (rho : ℂ) ^ 2 =
      ((cLead * Real.sqrt rho : ℝ) : ℂ) := by
    simp only [prefNum, gSqrt, gPoly_sqrt_rho, Q_analytic_rho, cLead_def, c1_def]
    rw [Real.sqrt_mul rho_pos.le]
    push_cast
    have hrho_ne' : (rho : ℂ) ≠ 0 := hrho_ne
    field_simp [hrho_ne']
    ring
  have hpref_O : (fun z : ℂ => prefAnalytic z / sFun z - ((cLead * Real.sqrt rho : ℝ) : ℂ))
      =O[l] sFun := by
    rw [← hpref_val]
    have hdiv := isBigO_div_sub_div (pow_ne_zero 2 hQ_ne) (hdiff_O hprefNum_diff) hdenQ2_O
      (hdenQ_lim.pow 2)
    refine hdiv.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hsn := hs_ne z hz
    simp only [prefAnalytic_apply, hW_eq, prefNum]
    field_simp [hsn]
  have hpref_lim : Tendsto (fun z : ℂ => prefAnalytic z / sFun z) l
      (𝓝 ((cLead * Real.sqrt rho : ℝ) : ℂ)) := by
    have h0 := hpref_O.trans_tendsto hs_zero
    simpa using h0.add_const ((cLead * Real.sqrt rho : ℝ) : ℂ)
  -- Step 3: `(1 - qAnalytic z) / sFun z = cExp * sqrt rho + O(sFun z)` and
  -- `tFun z / sFun z = cExp * sqrt rho + O(sFun z)`.
  let fq : ℂ → ℂ := fun z => (1 + z) * gSqrt z / A_analytic z
  have hfq_diff : DifferentiableAt ℂ fq (rho : ℂ) :=
    (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).mul hgSqrt_diff).div hA_diff hA_ne
  have hfq_rho : 2 * fq (rho : ℂ) = ((cExp * Real.sqrt rho : ℝ) : ℂ) := by
    simp only [fq, gSqrt, gPoly_sqrt_rho, A_analytic_rho, cExp_def, cRatio1_def, cOm_def]
    rw [Real.sqrt_mul rho_pos.le]
    push_cast; ring
  have h1q_div_O : (fun z : ℂ => (1 - qAnalytic z) / sFun z - ((cExp * Real.sqrt rho : ℝ) : ℂ))
      =O[l] sFun := by
    have hnum_O : (fun z : ℂ => 2 * fq z - 2 * fq (rho : ℂ)) =O[l] sFun := by
      simpa only [mul_sub] using (hdiff_O hfq_diff).const_mul_left (2 : ℂ)
    have hfq_bd : fq =O[l] (fun _ => (1 : ℂ)) :=
      (hfq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
    have hden_O : (fun z : ℂ => (1 + fq z * sFun z) - 1) =O[l] sFun := by
      have hmul : (fun z : ℂ => fq z * sFun z) =O[l] sFun := by
        simpa only [one_mul] using hfq_bd.mul (Asymptotics.isBigO_refl sFun l)
      simpa only [add_sub_cancel_left] using hmul
    have hden_lim : Tendsto (fun z : ℂ => 1 + fq z * sFun z) l (𝓝 1) := by
      have h0 : Tendsto (fun z : ℂ => fq z * sFun z) l (𝓝 0) := by
        simpa using (hfq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hs_zero
      simpa using tendsto_const_nhds.add h0
    have hdiv := isBigO_div_sub_div (D₀ := (1 : ℂ)) one_ne_zero hnum_O hden_O hden_lim
    rw [div_one, hfq_rho] at hdiv
    refine hdiv.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hA_diff.continuousAt.eventually_ne hA_ne)] with z hz hAz
    have hsn := hs_ne z hz
    have hAom := (avgHeightR_mem_bounds hz).2.2.1
    have h1fq : 1 + fq z * sFun z ≠ 0 := by
      intro h0
      apply hAom
      have h1 : A_analytic z * (1 + fq z * sFun z) = A_analytic z + omAnalytic z := by
        simp only [fq, omAnalytic_apply, hW_eq]
        field_simp [hAz]
      rw [← h1, h0, mul_zero]
    congr 1
    have hom : omAnalytic z = A_analytic z * (fq z * sFun z) := by
      simp only [fq, omAnalytic_apply, hW_eq]
      field_simp [hAz]
    have hq1 : 1 - qAnalytic z = 2 * omAnalytic z / (A_analytic z + omAnalytic z) := by
      rw [qAnalytic_apply]
      field_simp [hAom]
      ring
    rw [hq1, hom]
    have hden' : A_analytic z + A_analytic z * (fq z * sFun z) ≠ 0 := by
      rw [← hom]; exact hAom
    field_simp [hsn, hAz, h1fq, hden']
  have h1q_div_lim : Tendsto (fun z : ℂ => (1 - qAnalytic z) / sFun z) l
      (𝓝 ((cExp * Real.sqrt rho : ℝ) : ℂ)) := by
    have h0 := h1q_div_O.trans_tendsto hs_zero
    simpa using h0.add_const ((cExp * Real.sqrt rho : ℝ) : ℂ)
  have h1q_O : (fun z : ℂ => 1 - qAnalytic z) =O[l] sFun := by
    have hbd := h1q_div_lim.isBigO_one ℂ
    have hmul : (fun z : ℂ => ((1 - qAnalytic z) / sFun z) * sFun z) =O[l] sFun := by
      simpa only [one_mul] using hbd.mul (Asymptotics.isBigO_refl sFun l)
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_mul_cancel₀ _ (hs_ne z hz)
  have h1q_zero : Tendsto (fun z : ℂ => 1 - qAnalytic z) l (𝓝 0) := h1q_O.trans_tendsto hs_zero
  have hq_lim1 : Tendsto qAnalytic l (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℂ))).sub h1q_zero
    simpa only [sub_sub_cancel, sub_zero] using h1
  have hlog_ratio_O : (fun z : ℂ => tFun z / (1 - qAnalytic z) - 1) =O[l] sFun := by
    have hstep : (fun z : ℂ => tFun z / (1 - qAnalytic z) - 1) =O[l]
        (fun z : ℂ => 1 - qAnalytic z) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        h1q_zero.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
        with z hz hsmall
      have h1q_ne : 1 - qAnalytic z ≠ 0 := by
        intro h0
        have hq1 : qAnalytic z = 1 := (sub_eq_zero.mp h0).symm
        have hlt := (avgHeightR_mem_bounds hz).1
        rw [hq1, norm_one] at hlt; linarith
      set w : ℂ := qAnalytic z - 1
      have hw_norm : ‖w‖ < 1 / 2 := by
        have h1 : ‖1 - qAnalytic z‖ < 1 / 2 := by
          simpa [Metric.mem_ball, dist_zero_right] using hsmall
        rwa [show w = -(1 - qAnalytic z) by dsimp [w]; ring, norm_neg]
      have hw_lt1 : ‖w‖ < 1 := by linarith
      have hbd := Complex.norm_log_one_add_sub_self_le hw_lt1
      have hrew : tFun z / (1 - qAnalytic z) - 1 = (Complex.log (1 + w) - w) / w := by
        have h1w : 1 + w = qAnalytic z := by dsimp [w]; ring
        have hmw : -w = 1 - qAnalytic z := by dsimp [w]; ring
        have hw_ne : w ≠ 0 := neg_ne_zero.mp (hmw.symm ▸ h1q_ne)
        dsimp [tFun]; rw [h1w, ← hmw]
        field_simp [hw_ne]
      rw [hrew, norm_div, one_mul, show ‖1 - qAnalytic z‖ = ‖w‖ by
        rw [show w = -(1 - qAnalytic z) by dsimp [w]; ring, norm_neg]]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (by
        intro h0; exact h1q_ne (by dsimp [w] at h0; linear_combination -h0))
      have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      calc ‖Complex.log (1 + w) - w‖ / ‖w‖
          ≤ (‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2) / ‖w‖ := div_le_div_of_nonneg_right hbd hw_pos.le
        _ ≤ (‖w‖ ^ 2 * 2 / 2) / ‖w‖ := by gcongr
        _ = ‖w‖ := by field_simp [hw_pos.ne']
    exact hstep.trans h1q_O
  have hlog_ratio_lim : Tendsto (fun z : ℂ => tFun z / (1 - qAnalytic z)) l (𝓝 1) := by
    have h0 := hlog_ratio_O.trans_tendsto hs_zero
    simpa using h0.add_const (1 : ℂ)
  have ht_div_O : (fun z : ℂ => tFun z / sFun z - ((cExp * Real.sqrt rho : ℝ) : ℂ)) =O[l] sFun := by
    have hprod := isBigO_mul_sub_mul hlog_ratio_O h1q_div_O hlog_ratio_lim
    rw [one_mul] at hprod
    refine hprod.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h1q_ne : 1 - qAnalytic z ≠ 0 := by
      intro h0
      have hlt := (avgHeightR_mem_bounds hz).1
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; linarith
    have hsn := hs_ne z hz
    field_simp [h1q_ne, hsn]
  have ht_div_lim : Tendsto (fun z : ℂ => tFun z / sFun z) l
      (𝓝 ((cExp * Real.sqrt rho : ℝ) : ℂ)) := by
    have h0 := ht_div_O.trans_tendsto hs_zero
    simpa using h0.add_const ((cExp * Real.sqrt rho : ℝ) : ℂ)
  have ht_zero : Tendsto tFun l (𝓝 0) := by
    have hmul : Tendsto (fun z : ℂ => (tFun z / sFun z) * sFun z) l (𝓝 0) := by
      simpa using ht_div_lim.mul hs_zero
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_mul_cancel₀ _ (hs_ne z hz)
  -- Step 4: `prefAnalytic z / tFun z = 2 * cLog + O(sFun z)`.
  have hcExp_rho_pos : 0 < cExp * Real.sqrt rho := mul_pos cExp_pos (Real.sqrt_pos.mpr rho_pos)
  have hcExp_rho_ne : ((cExp * Real.sqrt rho : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hcExp_rho_pos.ne'
  have hratio_val : ((cLead * Real.sqrt rho : ℝ) : ℂ) / ((cExp * Real.sqrt rho : ℝ) : ℂ) =
      ((2 * cLog : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, cLead_def, cLog_def]
    congr 1
    have hsqrt_ne : Real.sqrt rho ≠ 0 := (Real.sqrt_pos.mpr rho_pos).ne'
    have hcExp_ne : cExp ≠ 0 := cExp_pos.ne'
    field_simp [hsqrt_ne, hcExp_ne]
  have hR_O : (fun z : ℂ => prefAnalytic z / tFun z - ((2 * cLog : ℝ) : ℂ)) =O[l] sFun := by
    rw [← hratio_val]
    have hdiv := isBigO_div_sub_div hcExp_rho_ne hpref_O ht_div_O ht_div_lim
    refine hdiv.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, ht_div_lim.eventually_ne hcExp_rho_ne] with z hz htd
    have hsn := hs_ne z hz
    have ht_ne : tFun z ≠ 0 := fun h0 => htd (by rw [h0, zero_div])
    field_simp [hsn, ht_ne]
  have hR_lim : Tendsto (fun z : ℂ => prefAnalytic z / tFun z) l (𝓝 ((2 * cLog : ℝ) : ℂ)) := by
    have h0 := hR_O.trans_tendsto hs_zero
    simpa using h0.add_const ((2 * cLog : ℝ) : ℂ)
  -- Step 5: `tFun z ∈ complexSector (7π / 16)` and
  -- `log (tFun z) = (1 / 2) log (1 - z / rho) + log (tFun z / sFun z)`.
  have harg_td : Tendsto (fun z : ℂ => (tFun z / sFun z).arg) l (𝓝 0) := by
    have hslit : ((cExp * Real.sqrt rho : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hcExp_rho_pos))
    have h := (Complex.continuousAt_arg hslit).tendsto.comp ht_div_lim
    have harg0 : (((cExp * Real.sqrt rho : ℝ) : ℂ)).arg = 0 :=
      Complex.arg_ofReal_of_nonneg hcExp_rho_pos.le
    simpa only [Function.comp_def, harg0] using h
  have hev_arg_td : ∀ᶠ z in l, |(tFun z / sFun z).arg| < Real.pi / 16 := by
    filter_upwards [harg_td.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < Real.pi / 16 by positivity [Real.pi_pos]))]
      with z hz
    simpa [Metric.mem_ball, Real.dist_eq] using hz
  have hlog_sFun : ∀ z ∈ ΔR,
      Complex.log (sFun z) = (1 / 2 : ℂ) * Complex.log (1 - z / (rho : ℂ)) := by
    intro z hz
    have harg_s := (sqrt_one_sub_div_arg_lt hz).2
    have hcpow : sFun z = Complex.exp (Complex.log (1 - z / (rho : ℂ)) * (1 / 2 : ℂ)) :=
      Complex.cpow_def_of_ne_zero (h1z_ne z hz) (1 / 2 : ℂ)
    have him : (Complex.log (1 - z / (rho : ℂ)) * (1 / 2 : ℂ)).im =
        (sFun z).arg := by
      rw [(sqrt_one_sub_div_arg_lt hz).1, Complex.mul_im]
      simp [Complex.log_im]; ring
    rw [hcpow, Complex.log_exp (by rw [him]; linarith [(abs_lt.mp harg_s).1, Real.pi_pos])
      (by rw [him]; linarith [(abs_lt.mp harg_s).2, Real.pi_pos])]
    ring
  have hev_sec_and_log : ∀ᶠ z in l,
      tFun z ∈ complexSector (7 * Real.pi / 16) ∧
      Complex.log (tFun z) = (1 / 2 : ℂ) * Complex.log (1 - z / (rho : ℂ)) +
        Complex.log (tFun z / sFun z) := by
    filter_upwards [self_mem_nhdsWithin, ht_div_lim.eventually_ne hcExp_rho_ne, hev_arg_td]
      with z hz htd harg
    have hsn := hs_ne z hz
    have ht_ne : tFun z ≠ 0 := fun h0 => htd (by rw [h0, zero_div])
    have hs_arg := (sqrt_one_sub_div_arg_lt hz).2
    have hsum_Ioc : (tFun z / sFun z).arg + (sFun z).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      have h1 := abs_lt.mp harg
      have h2 := abs_lt.mp hs_arg
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hlog_mul := (Complex.log_mul_eq_add_log_iff htd hsn).mpr hsum_Ioc
    rw [div_mul_cancel₀ _ hsn] at hlog_mul
    have harg_eq : (tFun z).arg = (tFun z / sFun z).arg + (sFun z).arg := by
      have him := congrArg Complex.im hlog_mul
      simpa [Complex.log_im] using him
    refine ⟨mem_complexSector_iff.mpr ⟨ht_ne, ?_⟩, ?_⟩
    · rw [harg_eq]
      calc |(tFun z / sFun z).arg + (sFun z).arg|
          ≤ |(tFun z / sFun z).arg| + |(sFun z).arg| := abs_add_le _ _
        _ ≤ Real.pi / 16 + 3 * Real.pi / 8 := add_le_add harg.le hs_arg.le
        _ = 7 * Real.pi / 16 := by ring
    · rw [hlog_mul, hlog_sFun z hz]; ring
  have ht_sec : ∀ᶠ z in l, tFun z ∈ complexSector (7 * Real.pi / 16) :=
    hev_sec_and_log.mono fun _ h => h.1
  -- Step 6: `(1 - bAnalytic z) / sFun z → 2 * (1 - rho) * c2`, `sGtAnalytic 0 z → 1 / (1 - rho)`,
  -- and `(1 - bAnalytic z) / tFun z → β` with `0 < β.re`.
  let fb : ℂ → ℂ := fun z => (1 - z) * gSqrt z / (-Q_analytic z)
  have hfb_lim : Tendsto fb l (𝓝 (((1 - rho) * c2 : ℝ) : ℂ)) := by
    have hQ_neg_ne : -Q_analytic (rho : ℂ) ≠ 0 := neg_ne_zero.mpr hQ_ne
    have hcont : ContinuousAt fb (rho : ℂ) :=
      (((continuousAt_const.sub continuousAt_id).mul continuousAt_gPoly_sqrt_rho).div
        hQ_diff.continuousAt.neg hQ_neg_ne)
    have hval : fb (rho : ℂ) = (((1 - rho) * c2 : ℝ) : ℂ) := by
      simp only [fb, gSqrt, gPoly_sqrt_rho, Q_analytic_rho, c2_eq_sqrt_rho_mul_cRad_div]
      push_cast; ring
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h1b_div_lim : Tendsto (fun z : ℂ => (1 - bAnalytic z) / sFun z) l
      (𝓝 ((2 * (1 - rho) * c2 : ℝ) : ℂ)) := by
    have hden_lim : Tendsto (fun z : ℂ => 1 + fb z * sFun z) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (hfb_lim.mul hs_zero)
    have hquot : Tendsto (fun z : ℂ => (2 : ℂ) * fb z / (1 + fb z * sFun z)) l
        (𝓝 ((2 * (1 - rho) * c2 : ℝ) : ℂ)) := by
      have h := (hfb_lim.const_mul (2 : ℂ)).div hden_lim one_ne_zero
      convert h using 2
      push_cast; ring
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hQ_diff.continuousAt.eventually_ne hQ_ne)] with z hz hQz
    have hsn := hs_ne z hz
    have hQden := (avgHeightR_mem_bounds hz).2.2.2
    have h1fb : 1 + fb z * sFun z ≠ 0 := by
      intro h0
      apply hQden
      have h1 : (-Q_analytic z) * (1 + fb z * sFun z) =
          -(Q_analytic z - (1 - z) * W_analytic z) := by
        simp only [fb, hW_eq]
        field_simp [neg_ne_zero.mpr hQz]; ring
      rw [h0, mul_zero] at h1
      exact neg_eq_zero.mp h1.symm
    have h1W : (1 - z) * W_analytic z = -Q_analytic z * (fb z * sFun z) := by
      simp only [fb, hW_eq]
      field_simp [neg_ne_zero.mpr hQz]
    have hb1 : 1 - bAnalytic z =
        -2 * ((1 - z) * W_analytic z) / (Q_analytic z - (1 - z) * W_analytic z) := by
      rw [bAnalytic_apply]
      field_simp [hQden]
      ring
    rw [hb1, h1W]
    have hden' : Q_analytic z - -Q_analytic z * (fb z * sFun z) ≠ 0 := by
      rw [← h1W]; exact hQden
    field_simp [hsn, hQz, h1fb, hden']
    ring
  have h2bc2_pos : 0 < 2 * (1 - rho) * c2 :=
    mul_pos (mul_pos two_pos (sub_pos.mpr rho_lt_one)) c2_pos
  have h2bc2_ne : ((2 * (1 - rho) * c2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h2bc2_pos.ne'
  have hsGt0_lim : Tendsto (fun z : ℂ => sGtAnalytic 0 z) l
      (𝓝 (((1 / (1 - rho) : ℝ) : ℂ))) := by
    have hquot := hpref_lim.div h1b_div_lim h2bc2_ne
    have hval : ((cLead * Real.sqrt rho : ℝ) : ℂ) / ((2 * (1 - rho) * c2 : ℝ) : ℂ) =
        ((1 / (1 - rho) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, cLead_def, c2_def]
      congr 1
      have hc1 : c1 ≠ 0 := c1_pos.ne'
      have hsr : Real.sqrt rho ≠ 0 := (Real.sqrt_pos.mpr rho_pos).ne'
      have h1r : 1 - rho ≠ 0 := (sub_pos.mpr rho_lt_one).ne'
      field_simp [hc1, hsr, h1r]
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hsn := hs_ne z hz
    have h1b : 1 - bAnalytic z ≠ 0 := by
      simpa using one_sub_b_mul_q_pow_ne_zero hz 0
    simp only [Pi.div_apply, sGtAnalytic_apply, pow_zero, mul_one]
    field_simp [hsn, h1b]
  let β_real : ℝ := 2 * (1 - rho) * c2 / (cExp * Real.sqrt rho)
  have hβ_pos : 0 < β_real := div_pos h2bc2_pos hcExp_rho_pos
  have hb_ratio_lim : Tendsto (fun z : ℂ => (1 - bAnalytic z) / tFun z) l (𝓝 (β_real : ℂ)) := by
    have hquot := h1b_div_lim.div ht_div_lim hcExp_rho_ne
    have hval : ((2 * (1 - rho) * c2 : ℝ) : ℂ) / ((cExp * Real.sqrt rho : ℝ) : ℂ) =
        (β_real : ℂ) := by
      rw [← Complex.ofReal_div]
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ht_div_lim.eventually_ne hcExp_rho_ne] with z hz htd
    have hsn := hs_ne z hz
    have ht_ne : tFun z ≠ 0 := fun h0 => htd (by rw [h0, zero_div])
    simp only [Pi.div_apply]
    field_simp [hsn, ht_ne]
  -- Step 7: Apply `tendsto_sector_lambert_add_log` and `tendsto_sector_twisted_lambert_sub`.
  have hθ0_pos : (0 : ℝ) < 7 * Real.pi / 16 := by positivity [Real.pi_pos]
  have hθ0_lt : 7 * Real.pi / 16 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨L₀, hL₀⟩ := tendsto_sector_lambert_add_log hθ0_pos hθ0_lt
  have hT_lam : Tendsto (fun z : ℂ =>
      tFun z * (∑' h : ℕ, Complex.exp (-((h + 1 : ℕ) : ℂ) * tFun z) /
        (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * tFun z))) + Complex.log (tFun z)) l (𝓝 L₀) :=
    hL₀.comp (tendsto_nhdsWithin_iff.mpr ⟨ht_zero, ht_sec⟩)
  have hb_norm : ∀ᶠ z in l, ‖bAnalytic z‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (avgHeightR_mem_bounds hz).2.1.le
  obtain ⟨L₁, hT_twist⟩ := tendsto_sector_twisted_lambert_sub hθ0_pos hθ0_lt
    (β := (β_real : ℂ)) (by simpa using hβ_pos) ht_sec ht_zero hb_norm hb_ratio_lim
  -- Step 8: Show `(prefAnalytic z / tFun z - 2 * cLog) * log (tFun z) → 0`.
  have hs_log_zero : Tendsto (fun z : ℂ => sFun z * Complex.log (tFun z)) l (𝓝 0) := by
    have h1z_punc : Tendsto (fun z : ℂ => 1 - z / (rho : ℂ)) l (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h1z_lim,
        by filter_upwards [self_mem_nhdsWithin] with z hz; exact h1z_ne z hz⟩
    have hlog1_zero : Tendsto (fun z : ℂ => sFun z * Complex.log (1 - z / (rho : ℂ))) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hcomp := norm_log_mul_sqrt_tendsto_zero.comp h1z_punc
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Function.comp_def, norm_mul, hs_norm z hz]
    have hlog_td_lim : Tendsto (fun z : ℂ => Complex.log (tFun z / sFun z)) l
        (𝓝 (Complex.log ((cExp * Real.sqrt rho : ℝ) : ℂ))) :=
      ht_div_lim.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hcExp_rho_pos)))
    have hpart2 : Tendsto (fun z : ℂ => sFun z * Complex.log (tFun z / sFun z)) l (𝓝 0) := by
      simpa using hs_zero.mul hlog_td_lim
    have hsum : Tendsto (fun z : ℂ =>
        (1 / 2 : ℂ) * (sFun z * Complex.log (1 - z / (rho : ℂ))) +
          sFun z * Complex.log (tFun z / sFun z)) l (𝓝 0) := by
      simpa using (hlog1_zero.const_mul (1 / 2 : ℂ)).add hpart2
    refine hsum.congr' ?_
    filter_upwards [hev_sec_and_log] with z hz
    rw [hz.2]; ring
  have herr_zero : Tendsto (fun z : ℂ =>
      (prefAnalytic z / tFun z - ((2 * cLog : ℝ) : ℂ)) * Complex.log (tFun z)) l (𝓝 0) := by
    rw [Asymptotics.isBigO_iff] at hR_O
    obtain ⟨C, hC⟩ := hR_O
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun z : ℂ => C * ‖sFun z * Complex.log (tFun z)‖) l (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hs_log_zero).const_mul C
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hC] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  -- Step 9: Combine all pieces into the exact logarithmic singularity limit.
  have hlog_td_lim : Tendsto (fun z : ℂ => Complex.log (tFun z / sFun z)) l
      (𝓝 (Complex.log ((cExp * Real.sqrt rho : ℝ) : ℂ))) :=
    ht_div_lim.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hcExp_rho_pos)))
  let L : ℂ := ((1 / (1 - rho) : ℝ) : ℂ) + ((2 * cLog : ℝ) : ℂ) * (L₁ + L₀) -
    ((2 * cLog : ℝ) : ℂ) * Complex.log ((cExp * Real.sqrt rho : ℝ) : ℂ)
  refine ⟨L, ?_⟩
  have hcomb : Tendsto (fun z : ℂ =>
      sGtAnalytic 0 z +
        (prefAnalytic z / tFun z) *
          ((tFun z * ∑' h : ℕ,
              (Complex.exp (-((h + 1 : ℕ) : ℂ) * tFun z) /
                  (1 - bAnalytic z * Complex.exp (-((h + 1 : ℕ) : ℂ) * tFun z)) -
               Complex.exp (-((h + 1 : ℕ) : ℂ) * tFun z) /
                  (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * tFun z)))) +
            (tFun z * (∑' h : ℕ, Complex.exp (-((h + 1 : ℕ) : ℂ) * tFun z) /
              (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * tFun z))) + Complex.log (tFun z))) -
        (prefAnalytic z / tFun z - ((2 * cLog : ℝ) : ℂ)) * Complex.log (tFun z) -
        ((2 * cLog : ℝ) : ℂ) * Complex.log (tFun z / sFun z)) l (𝓝 L) := by
    have h1 := hsGt0_lim.add (hR_lim.mul (hT_twist.add hT_lam))
    have h2 := h1.sub herr_zero
    have h3 := h2.sub (hlog_td_lim.const_mul ((2 * cLog : ℝ) : ℂ))
    simpa [L] using h3
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_sec_and_log,
    hq_lim1.eventually_ne one_ne_zero] with z hz hsec_log hq_ne0
  obtain ⟨hq_lt, hb_lt, _, _⟩ := avgHeightR_mem_bounds hz
  have ht_ne : tFun z ≠ 0 := (mem_complexSector_iff.mp hsec_log.1).1
  have hexp_q : ∀ h : ℕ, Complex.exp (-((h + 1 : ℕ) : ℂ) * tFun z) = qAnalytic z ^ (h + 1) := by
    intro h
    have h1 : Complex.exp (-tFun z) = qAnalytic z := by
      dsimp [tFun]; rw [neg_neg, Complex.exp_log hq_ne0]
    rw [← h1, ← Complex.exp_nat_mul]
    congr 1; ring
  have hsum_q : Summable fun h : ℕ =>
      qAnalytic z ^ (h + 1) / (1 - qAnalytic z ^ (h + 1)) := by
    have h1q_pos : 0 < 1 - ‖qAnalytic z‖ := sub_pos.mpr hq_lt
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hq_lt).mul_left
      ((1 - ‖qAnalytic z‖)⁻¹ * ‖qAnalytic z‖)).of_norm_bounded fun h => ?_
    rw [norm_div, norm_pow]
    have hden_ge : 1 - ‖qAnalytic z‖ ≤ ‖1 - qAnalytic z ^ (h + 1)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (qAnalytic z ^ (h + 1))
      rw [norm_one, norm_pow] at hrev
      have hpow_le : ‖qAnalytic z‖ ^ (h + 1) ≤ ‖qAnalytic z‖ := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq_lt.le)
      linarith
    calc ‖qAnalytic z‖ ^ (h + 1) / ‖1 - qAnalytic z ^ (h + 1)‖
        ≤ ‖qAnalytic z‖ ^ (h + 1) / (1 - ‖qAnalytic z‖) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) h1q_pos hden_ge
      _ = (1 - ‖qAnalytic z‖)⁻¹ * ‖qAnalytic z‖ * ‖qAnalytic z‖ ^ h := by
          rw [pow_succ', div_eq_inv_mul]; ring
  have hsum_bq : Summable fun h : ℕ =>
      qAnalytic z ^ (h + 1) / (1 - bAnalytic z * qAnalytic z ^ (h + 1)) := by
    have h1b_pos : 0 < 1 - ‖bAnalytic z‖ := sub_pos.mpr hb_lt
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hq_lt).mul_left
      ((1 - ‖bAnalytic z‖)⁻¹ * ‖qAnalytic z‖)).of_norm_bounded fun h => ?_
    rw [norm_div, norm_pow]
    have hden_ge : 1 - ‖bAnalytic z‖ ≤ ‖1 - bAnalytic z * qAnalytic z ^ (h + 1)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (bAnalytic z * qAnalytic z ^ (h + 1))
      rw [norm_one, norm_mul, norm_pow] at hrev
      have hpow_le : ‖bAnalytic z‖ * ‖qAnalytic z‖ ^ (h + 1) ≤ ‖bAnalytic z‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq_lt.le)
      linarith
    calc ‖qAnalytic z‖ ^ (h + 1) / ‖1 - bAnalytic z * qAnalytic z ^ (h + 1)‖
        ≤ ‖qAnalytic z‖ ^ (h + 1) / (1 - ‖bAnalytic z‖) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) h1b_pos hden_ge
      _ = (1 - ‖bAnalytic z‖)⁻¹ * ‖qAnalytic z‖ * ‖qAnalytic z‖ ^ h := by
          rw [pow_succ', div_eq_inv_mul]; ring
  have hsum_sGt : Summable fun h : ℕ => sGtAnalytic h z := by
    rw [← summable_nat_add_iff 1]
    have hrew : (fun h : ℕ => sGtAnalytic (h + 1) z) = fun h : ℕ =>
        prefAnalytic z * (qAnalytic z ^ (h + 1) / (1 - bAnalytic z * qAnalytic z ^ (h + 1))) := by
      ext h; simp only [sGtAnalytic_apply]; ring
    rw [hrew]; exact hsum_bq.mul_left _
  have htot_split : totalHeightAnalytic z = sGtAnalytic 0 z +
      prefAnalytic z * ∑' h : ℕ,
        qAnalytic z ^ (h + 1) / (1 - bAnalytic z * qAnalytic z ^ (h + 1)) := by
    rw [totalHeightAnalytic_apply, hsum_sGt.tsum_eq_zero_add, ← tsum_mul_left]
    congr 1; refine tsum_congr fun h => ?_
    simp only [sGtAnalytic_apply]; ring
  simp_rw [hexp_q]
  rw [hsum_bq.tsum_sub hsum_q, htot_split, hsec_log.2]
  have hpt : (prefAnalytic z / tFun z) * tFun z = prefAnalytic z := div_mul_cancel₀ _ ht_ne
  push_cast
  linear_combination
    (∑' h : ℕ, qAnalytic z ^ (h + 1) / (1 - bAnalytic z * qAnalytic z ^ (h + 1))) * hpt

/-- **Section 5 Total-Height Asymptotic (`main.tex:453`)**:
`totalHeightSum n ~ cLog * (rho ^ n)⁻¹ / n` as `n → ∞`, where `cLog ≈ 1.8055656308`. -/
theorem totalHeightSum_asymptotics :
    (fun n : ℕ => (totalHeightSum n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ => cLog * (rho ^ n)⁻¹ / (n : ℝ)) := by
  obtain ⟨L, hL⟩ := totalHeightAnalytic_log_singularity
  have ha : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ => (((totalHeightSum n : ℝ) : ℂ)) * z ^ n) (totalHeightAnalytic z) := by
    simpa using hasSum_totalHeightAnalytic_near_zero
  exact isEquivalent_coeff_log_of_deltaDomain_real
    (φ := Real.pi / 4) (R := avgHeightR)
    (by positivity) (by linarith [Real.pi_pos]) avgHeightR_gt_one
    cLog_pos.ne' rho_pos ha differentiableOn_totalHeightAnalytic hL

/-- **Section 5 Main Theorem (`main.tex:457-458`)**: the average height of a skew Motzkin path of
length `n` satisfies `avgHeight n ~ cAvgHeight * √(π * n)` as `n → ∞`, where
`cAvgHeight = 2 / (cExp * √rho) ≈ 0.7045251377`. -/
theorem avgHeight_asymptotics :
    avgHeight ~[Filter.atTop]
      (fun n : ℕ => cAvgHeight * Real.sqrt (Real.pi * (n : ℝ))) := by
  have hdiv := (totalHeightSum_asymptotics.div skewMotzkinCount_asymptotics).congr_left
    (Filter.Eventually.of_forall fun n => (avgHeight_def n).symm)
  refine hdiv.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrho_pow_ne : rho ^ n ≠ 0 := pow_ne_zero n rho_pos.ne'
  have hrho_ne : (rho ^ n)⁻¹ ≠ 0 := inv_ne_zero hrho_pow_ne
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hc2_ne : c2 ≠ 0 := c2_pos.ne'
  have hpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) = ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
    norm_num
  have hsrn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  simp only [Pi.div_apply]
  rw [hpow, Real.sqrt_mul Real.pi_pos.le, ← two_mul_cLog_div_c2]
  field_simp [hn_pos.ne', hrho_pow_ne, hrho_ne, hpi_ne, hc2_ne, hsrn_ne]

end Papers.arxiv_2203_14999
