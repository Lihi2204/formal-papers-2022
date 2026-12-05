module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Dolhare, Vivek Borkar, "A
   Concentration Bound for Distributed Stochastic Approximation", arXiv:2210.04253 (v1),
   https://arxiv.org/abs/2210.04253. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04253.NoiseConcentration

import Mathlib.Analysis.PSeries

/-!
# Main Concentration Bound for Distributed Stochastic Approximation

Completes the local high-probability ODE trapping theorem of Dolhare–Borkar, *A Concentration Bound
for Distributed Stochastic Approximation* (`arXiv:2210.04253v1`, `Allerton-paper.tex`, Section 3
lines 287–295 and Section 4 lines 301–424):

1. **`summable_robbinsMonro_concentration_tail`**: proves unconditionally that for **every**
   positive Robbins–Monro step-size sequence `a` satisfying `a m ≤ c_step * a n` (`n ≤ m`),
   `fun n ↦ C * ((n : ℝ) + 1) * Real.exp (-r / a n)` is summable (`O((n + 1)^{-2})` via
   `a n ≤ c_step * √(tailStepSqSum a 0) / √(n + 1)` and `x ^ 6 / 6! ≤ exp x`) and its tail sum
   `∑' m, g (n₀ + m)` tends to `0` as `n₀ → ∞`.
2. **`main_concentration_bound`**: general block-indexed local basin concentration bound valid for
   every Robbins–Monro step-size sequence with ratio bound `a m ≤ c_step * a n` (`n ≤ m`).
   Combines Lemma 1 (`gossipContractionFactor`), one-block linear growth
   (`frobenius_interpolatedPath_le_on_block`), cross-block consensus contraction
   (`consensus_error_next_block_le`), discrete-Gronwall block tracking (`blockTrackingError_le`),
   local Krasovskii Lyapunov sublevel invariance and finite-time trapping
   (`consensus_in_sublevel_and_trapping_of_forall_tracking_lt`), conditional martingale-array
   concentration (`measureReal_noiseConv_gt_le`), and conditional telescoping survival
   (`prob_forall_block_le_ge`).
3. **`main_concentration_bound_of_blockSpan_le`**: index-summed Theorem 3 recovering the full
   `∑' m, g (n₀ + m)` bound under a polynomial block-span bound `υ_k ≤ C_span * (n_k + 1)` (with
   unconditional series convergence proved internally via
   `summable_robbinsMonro_concentration_tail`).

## Main declarations

* `summable_robbinsMonro_concentration_tail`
* `main_concentration_bound`
* `main_concentration_bound_of_blockSpan_le`

## Source correspondence

* `Allerton-paper.tex` (`arXiv:2210.04253v1`), Section 3 (Theorem 3, lines 287–295) and
  Section 4 (`\eqref{main-result}`–`\eqref{pre-main}`, lines 301–424).

## Formalization Notes

* Incorporates all four statement repairs documented in `README.md#formalization-notes`:
  primitivity of `P`, block-indexed / polynomial-span concentration sum, initial consensus error
  propagation in `matHNorm H`, and `repairedTrappingTime`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_04253

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

section MainConcentrationTheorem

private lemma X_matHNorm_le_of_consensus_and_sublevel
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {X_mat : Matrix ι κ ℝ} {R_sub c_cons : ℝ}
    (hxBar : ‖WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X_mat)‖ ≤ R_sub)
    (hcons :
      matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * X_mat) ≤ c_cons) :
    matHNorm (lyapunovH hStoch hPrim) X_mat ≤ √(Fintype.card ι : ℝ) * R_sub + c_cons := by
  have hdecomp : X_mat = stationaryProj hStoch hPrim * X_mat +
      (1 - stationaryProj hStoch hPrim) * X_mat := by
    rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have hrep := stationaryProj_mul_eq_replicateRow hStoch hPrim X_mat
  have hrep_norm : matHNorm (lyapunovH hStoch hPrim)
      (replicateRow ι (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X_mat))) =
      √(Fintype.card ι : ℝ) * ‖WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X_mat)‖ :=
    matHNorm_replicateRow hStoch hPrim _
  calc
    matHNorm (lyapunovH hStoch hPrim) X_mat
        ≤ matHNorm (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim * X_mat) +
            matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * X_mat) := by
          conv_lhs => rw [hdecomp]
          exact matHNorm_add_le (lyapunovH_posDef hStoch hPrim).posSemidef _ _
    _ = √(Fintype.card ι : ℝ) * ‖WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X_mat)‖ +
          matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * X_mat) := by
          rw [hrep, hrep_norm]
    _ ≤ √(Fintype.card ι : ℝ) * R_sub + c_cons :=
          add_le_add (mul_le_mul_of_nonneg_left hxBar (Real.sqrt_nonneg _)) hcons

/-- **Unconditional Tail Summability for Admissible Robbins–Monro Step Sizes**: for any positive
Robbins–Monro step-size sequence `a` satisfying `a m ≤ c_step * a n` (`n ≤ m`, `1 ≤ c_step`) and
any `r > 0`, `g n := C * ((n : ℝ) + 1) * Real.exp (-r / a n)` satisfies `g n = O((n + 1)^{-2})`,
hence is summable and its tail `∑' m, g (n₀ + m)` tends to `0` as `n₀ → ∞`. -/
theorem summable_robbinsMonro_concentration_tail
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha : IsRobbinsMonroStepSize a)
    {c_step : ℝ} (hc_step : 1 ≤ c_step) (ha_ratio : ∀ n m, n ≤ m → a m ≤ c_step * a n)
    (C : ℝ) {r : ℝ} (hr : 0 < r) :
    let g : ℕ → ℝ := fun n ↦ C * ((n : ℝ) + 1) * Real.exp (-r / a n)
    Summable g ∧ Tendsto (fun n₀ : ℕ ↦ ∑' m : ℕ, g (n₀ + m)) atTop (𝓝 0) := by
  intro g
  have hc_pos : 0 < c_step := lt_of_lt_of_le zero_lt_one hc_step
  let S : ℝ := tailStepSqSum a 0
  have hS_pos : 0 < S := by
    have h0 : a 0 ^ 2 ≤ S := by
      simpa only [zero_add, Finset.range_one, Finset.sum_singleton] using
        sum_range_sq_le_tailStepSqSum ha.summable_sq 0 1
    exact lt_of_lt_of_le (sq_pos_of_pos (ha_pos 0)) h0
  -- Key lower bound on `1 / a n`: `(n + 1) * (a n / c_step)^2 ≤ S`.
  have ha_sq_le : ∀ n : ℕ, ((n : ℝ) + 1) * a n ^ 2 ≤ c_step ^ 2 * S := fun n ↦ by
    have hterm : ∀ j ∈ Finset.range (n + 1), (a n / c_step) ^ 2 ≤ a j ^ 2 := fun j hj ↦ by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdiv : a n / c_step ≤ a j := (div_le_iff₀ hc_pos).mpr (by linarith [ha_ratio j n hjn])
      exact pow_le_pow_left₀ (div_nonneg (ha_pos n).le hc_pos.le) hdiv 2
    have hsum : ((n : ℝ) + 1) * (a n / c_step) ^ 2 ≤ S := by
      calc
        ((n : ℝ) + 1) * (a n / c_step) ^ 2
            = ∑ _j ∈ Finset.range (n + 1), (a n / c_step) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (n + 1), a j ^ 2 := Finset.sum_le_sum hterm
        _ ≤ S := by
              simpa only [zero_add] using sum_range_sq_le_tailStepSqSum ha.summable_sq 0 (n + 1)
    have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg c_step)
    have hlhs : c_step ^ 2 * (((n : ℝ) + 1) * (a n / c_step) ^ 2) =
        ((n : ℝ) + 1) * a n ^ 2 := by
      field_simp [hc_pos.ne']
    rwa [hlhs] at hmul
  let K_const : ℝ := |C| * (720 * (c_step ^ 2 * S) ^ 3 / r ^ 6)
  have hg_bound : ∀ n : ℕ, ‖g n‖ ≤ K_const * (1 / ((n : ℝ) + 1) ^ 2) := fun n ↦ by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have han_pos : 0 < a n := ha_pos n
    have harg_pos : 0 < r / a n := div_pos hr han_pos
    have hexp_ge : (r / a n) ^ 6 / 720 ≤ Real.exp (r / a n) := by
      simpa only [show (Nat.factorial 6 : ℝ) = 720 by norm_num] using
        @Real.pow_div_factorial_le_exp (r / a n) harg_pos.le 6
    have hexp_neg_le : Real.exp (-r / a n) ≤ 720 * a n ^ 6 / r ^ 6 := by
      have hneg_eq : -r / a n = -(r / a n) := neg_div (a n) r
      rw [hneg_eq, Real.exp_neg]
      have hpos_lhs : 0 < (r / a n) ^ 6 / 720 := by positivity
      have hinv := inv_anti₀ hpos_lhs hexp_ge
      refine hinv.trans_eq ?_
      rw [div_pow, inv_div, div_div_eq_mul_div]
    have han6 : ((n : ℝ) + 1) ^ 3 * a n ^ 6 ≤ (c_step ^ 2 * S) ^ 3 := by
      calc
        ((n : ℝ) + 1) ^ 3 * a n ^ 6
            = (((n : ℝ) + 1) * a n ^ 2) ^ 3 := by ring
        _ ≤ (c_step ^ 2 * S) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (ha_sq_le n) 3
    have hprod_le : ((n : ℝ) + 1) * Real.exp (-r / a n) ≤
        (720 * (c_step ^ 2 * S) ^ 3 / r ^ 6) * (1 / ((n : ℝ) + 1) ^ 2) := by
      calc
        ((n : ℝ) + 1) * Real.exp (-r / a n)
            ≤ ((n : ℝ) + 1) * (720 * a n ^ 6 / r ^ 6) :=
              mul_le_mul_of_nonneg_left hexp_neg_le hn1_pos.le
        _ = (720 / (r ^ 6 * ((n : ℝ) + 1) ^ 2)) * (((n : ℝ) + 1) ^ 3 * a n ^ 6) := by
              field_simp [hr.ne', hn1_pos.ne']
        _ ≤ (720 / (r ^ 6 * ((n : ℝ) + 1) ^ 2)) * (c_step ^ 2 * S) ^ 3 :=
              mul_le_mul_of_nonneg_left han6 (by positivity)
        _ = (720 * (c_step ^ 2 * S) ^ 3 / r ^ 6) * (1 / ((n : ℝ) + 1) ^ 2) := by
              field_simp [hr.ne', hn1_pos.ne']
    change ‖C * ((n : ℝ) + 1) * Real.exp (-r / a n)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hn1_pos, abs_of_pos (Real.exp_pos _),
      mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg C)).trans_eq (mul_assoc _ _ _).symm
  have hp2 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
  have hg_sum : Summable g := Summable.of_norm_bounded (hp2.mul_left K_const) hg_bound
  refine ⟨hg_sum, ?_⟩
  exact (tendsto_sum_nat_add g).congr fun n₀ ↦ tsum_congr fun m ↦ by rw [add_comm]

/-- **Main Distributed Stochastic Approximation Concentration Bound (Block-Indexed Form)**:
let `P` be a primitive row-stochastic gossip matrix, `a` a positive Robbins–Monro step-size
sequence satisfying `a m ≤ c_step * a n` (`n ≤ m`, `1 ≤ c_step`), `h` `L`-Lipschitz agent drifts,
`V₀` a local Krasovskii Lyapunov function on a basin `U : Set (EuclideanSpace ℝ κ)`
(`IsAveragedLyapunov`) with bounded sublevel `{x ∈ U | V₀ x ≤ max supV (ε_lvl + 2 * Δ / 3)} ⊆
closedBall 0 R_sub`, and `(X, M)` a filtered distributed SA process (`IsDistributedSANoise`).

Fix `T > 0`, `T_max := T + c_step * a 0`, tube radius `0 < δ`, and initial consensus radius
`0 < c_cons` with `G_exp * (1 + gossipContractionFactor hStoch hPrim) * c_cons ≤ δ / 3`. Then there
exists `N₀ : ℕ` such that for every `n₀ ≥ N₀` and every `ℱ n₀`-event `B_init` on which
`x̄(n₀) ∈ U`, `V₀ (x̄(n₀)) ≤ supV`, and `matHNorm H ((1 - Π) * X n₀ ω) ≤ c_cons`, the conditional
probability of finite-time consensus trapping inside the `δ`-tube around
`{y ∈ U | V₀ y ≤ ε_lvl + 2 * Δ / 3}` for all `t ≥ stepClock a n₀ +
repairedTrappingTime supV ε_lvl Δ T_max` is at least `1 - ∑' k, u k`. -/
theorem main_concentration_bound
    {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {mΩ : MeasurableSpace Ω} {P_prob : Measure Ω} [IsProbabilityMeasure P_prob]
    {ℱ : Filtration ℕ mΩ}
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha : IsRobbinsMonroStepSize a)
    {c_step : ℝ} (hc_step : 1 ≤ c_step) (ha_ratio : ∀ n m, n ≤ m → a m ≤ c_step * a n)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖)
    {U : Set (EuclideanSpace ℝ κ)}
    {V₀ : EuclideanSpace ℝ κ → ℝ} {gradV : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {ε_lvl Δ supV R_sub T δ c_cons : ℝ}
    (hLyap : IsAveragedLyapunov (averagedDrift (stationaryDist hStoch hPrim) h)
      U V₀ gradV ε_lvl Δ T (max supV (ε_lvl + 2 * Δ / 3)) δ)
    (hRsub_nn : 0 ≤ R_sub)
    (hU_bdd : ∀ x ∈ U, V₀ x ≤ max supV (ε_lvl + 2 * Δ / 3) → ‖x‖ ≤ R_sub)
    {X M : ℕ → Ω → Matrix ι κ ℝ} {K_M κ_exp C_exp : ℝ}
    (hNoise : IsDistributedSANoise P_prob ℱ P a h X M K_M κ_exp C_exp)
    (hT : 0 < T) (hc_cons_pos : 0 < c_cons)
    (hc_cons_le : blockGronwallFactor hStoch hPrim L (T + c_step * a 0) *
      (1 + gossipContractionFactor hStoch hPrim) * c_cons ≤ δ / 3) :
    let T_max := T + c_step * a 0
    let G_exp := blockGronwallFactor hStoch hPrim L T_max
    let C_stat := stationaryAmplification hStoch hPrim
    let δ_noise := min (δ / (3 * G_exp)) (c_cons / (3 * C_stat))
    let δ_tilde := rescaledNoiseThreshold κ hStoch hPrim δ_noise
    let D := martingaleArrayExpConst κ_exp C_exp T_max c_step
    ∃ N₀ : ℕ, ∀ n₀ ≥ N₀, ∀ B_init : Set Ω,
      MeasurableSet[ℱ n₀] B_init →
      0 < P_prob.real B_init →
      (∀ ω ∈ B_init,
        WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n₀ ω) ∈ U ∧
        V₀ (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n₀ ω)) ≤ supV ∧
        matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * X n₀ ω) ≤ c_cons) →
      let u : ℕ → ℝ := fun k ↦
        2 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * (blockSpan a T n₀ k : ℝ) *
          (if δ_tilde ≤ C_exp * T_max / κ_exp then
            Real.exp (-D * δ_tilde ^ 2 / a (blockIndex a T n₀ k))
          else
            Real.exp (-D * δ_tilde / a (blockIndex a T n₀ k)))
      Summable u →
      1 - ∑' k, u k ≤
        P_prob.real (B_init ∩ {ω |
          ∀ t ≥ stepClock a n₀ + repairedTrappingTime supV ε_lvl Δ T_max,
            ∃ y ∈ U, V₀ y ≤ ε_lvl + 2 * Δ / 3 ∧
              matHNorm (lyapunovH hStoch hPrim)
                (interpolatedPath a (fun n ↦ X n ω) t - replicateRow ι y) ≤ δ}) /
          P_prob.real B_init := by
  intro T_max G_exp C_stat δ_noise δ_tilde D
  let α := gossipContractionFactor hStoch hPrim
  obtain ⟨hα_pos, hα1⟩ := gossipContractionFactor_mem_Ioo hStoch hPrim
  have hα0 : 0 ≤ α := hα_pos.le
  have hα : matHOpNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim) ≤ α :=
    (matHOpNorm_gossipResidual_le_gossipContractionFactor hStoch hPrim).2.2
  have hδ : 0 < δ := hLyap.radius_pos
  have hLip_avg := lipschitzWith_averagedDrift (isProbDist_stationaryDist hStoch hPrim) hL hLip
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ (ha_pos n).le
  have hc_pos : 0 < c_step := lt_of_lt_of_le zero_lt_one hc_step
  have hca0_pos : 0 < c_step * a 0 := mul_pos hc_pos (ha_pos 0)
  have hTmax_pos : 0 < T_max := by dsimp [T_max]; linarith
  have hTmax_ge : T ≤ T_max := by dsimp [T_max]; linarith
  have hGexp_ge1 : 1 ≤ G_exp := one_le_blockGronwallFactor hStoch hPrim hL hTmax_pos.le
  have hGexp_pos : 0 < G_exp := lt_of_lt_of_le zero_lt_one hGexp_ge1
  have hCstat_ge1 : 1 ≤ C_stat := one_le_stationaryAmplification hStoch hPrim
  have hCstat_pos : 0 < C_stat := lt_of_lt_of_le zero_lt_one hCstat_ge1
  have hδ_noise_pos : 0 < δ_noise := by dsimp [δ_noise]; positivity
  let R_dom : ℝ := √(Fintype.card ι : ℝ) * R_sub + c_cons
  have hRdom_nn : 0 ≤ R_dom := by positivity
  let C_g : ℝ := max (rowSupNorm (distributedDrift h 0)) L + K_M
  let R_blk_H : ℝ := √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) *
    (√(Fintype.card ι : ℝ) * (Real.exp (C_g * T_max) * (1 + R_dom)))
  have hRblk_nn : 0 ≤ R_blk_H := by have := hNoise.KM_nonneg; positivity
  let B_d : ℝ := matHNorm (lyapunovH hStoch hPrim) (distributedDrift h 0) +
    √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) * L * R_blk_H
  have hBd_nn : 0 ≤ B_d := add_nonneg (matHNorm_nonneg _ _) (by positivity)
  let C_T : ℝ := matHNorm (lyapunovH hStoch hPrim) (distributedDrift h 0) +
    √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) * L *
      (√(Fintype.card ι : ℝ) * R_sub)
  have hCT_nn : 0 ≤ C_T := add_nonneg (matHNorm_nonneg _ _) (by positivity)
  have hN_span : ∃ N₁ : ℕ, ∀ n₀ ≥ N₁, ∀ k : ℕ, α ^ blockSpan a T n₀ k ≤ 1 / 3 := by
    have htend : Tendsto (fun m : ℕ ↦ α ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (1 / 3) (by norm_num)
    obtain ⟨N₁, hN₁⟩ := tendsto_blockSpan_atTop ha hT M
    refine ⟨N₁, fun n₀ hn₀ k ↦ ?_⟩
    have hd := hM (blockSpan a T n₀ k) (hN₁ n₀ hn₀ k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hα0 _)] at hd
    exact hd.le
  obtain ⟨N₁, hN₁⟩ := hN_span
  have hN_tail : ∃ N₂ : ℕ, ∀ n ≥ N₂,
      G_exp * blockStepCoeff hStoch hPrim L T_max C_T * √(tailStepSqSum a n) ≤ δ / 3 ∧
      C_stat * B_d * (√(tailStepSqSum a n) / √(1 - α ^ 2)) ≤ c_cons / 3 := by
    have hsqrt_tend := tendsto_sqrt_tailStepSqSum a
    have h1ma2_pos : 0 < √(1 - α ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hkstep_nn : 0 ≤ blockStepCoeff hStoch hPrim L T_max C_T := by
      rw [blockStepCoeff_def]
      have hc_nn : 0 ≤ stationaryAmplification hStoch hPrim := hCstat_pos.le
      positivity
    let coeff1 : ℝ := G_exp * blockStepCoeff hStoch hPrim L T_max C_T + 1
    have hcoeff1_pos : 0 < coeff1 := by dsimp [coeff1]; positivity
    let coeff2 : ℝ := C_stat * B_d / √(1 - α ^ 2) + 1
    have hcoeff2_pos : 0 < coeff2 := by dsimp [coeff2]; positivity
    let eps_rad : ℝ := min ((δ / 3) / coeff1) ((c_cons / 3) / coeff2)
    have heps_pos : 0 < eps_rad := by dsimp [eps_rad]; positivity
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsqrt_tend eps_rad heps_pos
    refine ⟨N₂, fun n hn ↦ ?_⟩
    have hd := hN₂ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hd
    have hle1 : √(tailStepSqSum a n) ≤ (δ / 3) / coeff1 := hd.le.trans (min_le_left _ _)
    have hle2 : √(tailStepSqSum a n) ≤ (c_cons / 3) / coeff2 := hd.le.trans (min_le_right _ _)
    constructor
    · have hm1 := (le_div_iff₀ hcoeff1_pos).mp hle1
      have hsq_nn : 0 ≤ √(tailStepSqSum a n) := Real.sqrt_nonneg _
      dsimp [coeff1] at hm1; nlinarith
    · have hm2 := (le_div_iff₀ hcoeff2_pos).mp hle2
      have hsq_nn : 0 ≤ √(tailStepSqSum a n) := Real.sqrt_nonneg _
      have hrw : C_stat * B_d * (√(tailStepSqSum a n) / √(1 - α ^ 2)) =
          (C_stat * B_d / √(1 - α ^ 2)) * √(tailStepSqSum a n) := by ring
      rw [hrw]; dsimp [coeff2] at hm2; nlinarith
  obtain ⟨N₂, hN₂⟩ := hN_tail
  refine ⟨max N₁ N₂, ?_⟩
  intro n₀ hn₀ B_init hB_meas hB_pos hB_dom u hu_sum
  have hn₀_1 : N₁ ≤ n₀ := (le_max_left _ _).trans hn₀
  have hn₀_2 : N₂ ≤ n₀ := (le_max_right _ _).trans hn₀
  have hclock_upper : ∀ k : ℕ, blockTime a T n₀ (k + 1) - blockTime a T n₀ k ≤ T_max := fun k ↦ by
    have hub := (blockTime_sub_bounds ha_nn ha.not_summable hT n₀ k).2
    have ha_le : a (blockIndex a T n₀ (k + 1) - 1) ≤ c_step * a 0 :=
      ha_ratio 0 _ (Nat.zero_le _)
    dsimp [T_max]; linarith
  let nk (k : ℕ) : ℕ := blockIndex a T n₀ k
  let υk (k : ℕ) : ℕ := blockSpan a T n₀ k
  have hnk_le_succ : ∀ k : ℕ, nk k ≤ nk (k + 1) := fun k ↦
    (nextBlockIndex_spec ha_nn ha.not_summable hT (nk k)).1.le
  have hnk_add : ∀ k : ℕ, nk k + υk k = nk (k + 1) := fun k ↦
    Nat.add_sub_of_le (hnk_le_succ k)
  let hne_k (k : ℕ) : (Finset.Icc 0 (υk k)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  let E (k : ℕ) : Set Ω := {ω | (Finset.Icc 0 (υk k)).sup' (hne_k k)
    (fun m ↦ matHNorm (lyapunovH hStoch hPrim) (noiseConv P a (fun j ↦ M j ω) (nk k) m)) ≤ δ_noise}
  let Bseq : ℕ → Set Ω := Nat.rec B_init (fun k Bk ↦ Bk ∩ E k)
  have hE_meas : ∀ k : ℕ, MeasurableSet[ℱ (nk (k + 1))] (E k) := fun k ↦ by
    have heq : E k = ⋂ m ∈ Finset.Icc 0 (υk k),
        {ω | matHNorm (lyapunovH hStoch hPrim)
          (noiseConv P a (fun j ↦ M j ω) (nk k) m) ≤ δ_noise} := by
      ext ω
      simp only [Set.mem_iInter]
      change (Finset.Icc 0 (υk k)).sup' (hne_k k) _ ≤ δ_noise ↔ _
      exact Finset.sup'_le_iff (hne_k k) _
    rw [heq]
    refine Finset.measurableSet_biInter _ fun m hm ↦ ?_
    have hm_le : m ≤ υk k := (Finset.mem_Icc.mp hm).2
    have hnm : nk k + m ≤ nk (k + 1) := by have := hnk_add k; omega
    exact (measurable_matHNorm_noiseConv hNoise (lyapunovH hStoch hPrim) hnm) measurableSet_Iic
  have hBseq_meas : ∀ k : ℕ, MeasurableSet[ℱ (nk k)] (Bseq k) := by
    intro k
    induction k with
    | zero => exact hB_meas
    | succ k ih => exact (ℱ.mono (hnk_le_succ k) _ ih).inter (hE_meas k)
  have hfail_le : ∀ k : ℕ, P_prob.real (Bseq k ∩ (E k)ᶜ) ≤ P_prob.real (Bseq k) * u k := fun k ↦ by
    have hcompl : (E k)ᶜ = {ω | δ_noise < (Finset.Icc 0 (υk k)).sup' (hne_k k)
        (fun m ↦ matHNorm (lyapunovH hStoch hPrim)
          (noiseConv P a (fun j ↦ M j ω) (nk k) m))} := by
      ext ω
      change ¬ ((Finset.Icc 0 (υk k)).sup' (hne_k k) _ ≤ δ_noise) ↔ _
      exact not_le
    rw [hcompl]
    have hclk : stepClock a (nk k + υk k) - stepClock a (nk k) ≤ T_max := by
      rw [hnk_add k]; exact hclock_upper k
    have hrat : ∀ j ∈ Finset.Ico (nk k) (nk k + υk k), a j ≤ c_step * a (nk k) := fun j hj ↦
      ha_ratio (nk k) j (Finset.mem_Ico.mp hj).1
    exact measureReal_noiseConv_gt_le hStoch hPrim ha_pos hNoise (nk k) (υk k)
      (hBseq_meas k) hTmax_pos hc_pos hδ_noise_pos hclk hrat
  let M_lvl := max supV (ε_lvl + 2 * Δ / 3)
  have hdet_track : ∀ ω ∈ B_init ∩ ⋂ k, E k, ∀ k : ℕ,
      blockTrackingError hStoch hPrim a h (fun n ↦ X n ω) (nk k) (nk (k + 1)) ≤ δ := by
    intro ω ⟨hω_init, hω_allE⟩
    have hωE : ∀ k, ω ∈ E k := Set.mem_iInter.mp hω_allE
    have hjoint : ∀ k : ℕ,
        (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (nk k) ω) ∈ U ∧
          V₀ (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (nk k) ω)) ≤ M_lvl ∧
          matHNorm (lyapunovH hStoch hPrim)
            ((1 - stationaryProj hStoch hPrim) * X (nk k) ω) ≤ c_cons) ∧
        (∀ j < k, blockTrackingError hStoch hPrim a h (fun n ↦ X n ω)
          (nk j) (nk (j + 1)) ≤ δ) := by
      intro k
      induction k with
      | zero =>
        obtain ⟨hxU0, hV0, hc0⟩ := hB_dom ω hω_init
        exact ⟨⟨hxU0, hV0.trans (le_max_left _ _), hc0⟩, fun _ hj ↦ by omega⟩
      | succ k ih =>
        obtain ⟨⟨hxUk, hVk, hck⟩, hprev_track⟩ := ih
        have hxBar_norm : ‖WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (nk k) ω)‖ ≤ R_sub :=
          hU_bdd _ hxUk hVk
        have hXnk_H : matHNorm (lyapunovH hStoch hPrim) (X (nk k) ω) ≤ R_dom :=
          X_matHNorm_le_of_consensus_and_sublevel hStoch hPrim hxBar_norm hck
        have hBd_k : ∀ j ∈ Finset.Ico (nk k) (nk (k + 1)),
            matHNorm (lyapunovH hStoch hPrim) (distributedDrift h (X j ω)) ≤ B_d := by
          open scoped Matrix.Norms.Frobenius in
          intro j hj
          have hj_bounds := Finset.mem_Ico.mp hj
          have hF_init : ‖X (nk k) ω‖ ≤ R_dom :=
            (frobenius_norm_le_matHNorm hStoch hPrim _).trans hXnk_H
          have hle_nk : nk k ≤ nk (k + 1) := hnk_le_succ k
          have hclk : stepClock a (nk (k + 1)) - stepClock a (nk k) ≤ T_max := hclock_upper k
          have hfrob_j : ‖X j ω‖ ≤
              √(Fintype.card ι : ℝ) * (Real.exp (C_g * T_max) * (1 + R_dom)) := by
            have hpt := frobenius_interpolatedPath_le_on_block hStoch ha_pos hL hLip
              (hNoise.sa ω) hle_nk hNoise.KM_nonneg hTmax_pos.le hclk hF_init
              (fun r _ ↦ hNoise.M_growth r ω) (stepClock a j)
              ⟨stepClock_mono ha_nn hj_bounds.1, stepClock_mono ha_nn hj_bounds.2.le⟩
            rwa [interpolatedPath_stepClock ha_pos] at hpt
          have hHj : matHNorm (lyapunovH hStoch hPrim) (X j ω) ≤ R_blk_H :=
            (matHNorm_le_sqrt_condRatio_mul_frobenius hStoch hPrim _).trans
              (mul_le_mul_of_nonneg_left hfrob_j (Real.sqrt_nonneg _))
          have htri : matHNorm (lyapunovH hStoch hPrim) (distributedDrift h (X j ω)) ≤
              matHNorm (lyapunovH hStoch hPrim) (distributedDrift h 0) +
                matHNorm (lyapunovH hStoch hPrim)
                  (distributedDrift h (X j ω) - distributedDrift h 0) := by
            have heq : distributedDrift h (X j ω) =
                distributedDrift h 0 + (distributedDrift h (X j ω) - distributedDrift h 0) := by
              abel
            conv_lhs => rw [heq]
            exact matHNorm_add_le (lyapunovH_posDef hStoch hPrim).posSemidef _ _
          have hlip_d1 := matHNorm_distributedDrift_sub_le hStoch hPrim hL hLip (X j ω) 0
          rw [sub_zero] at hlip_d1
          have hlip_d : matHNorm (lyapunovH hStoch hPrim)
              (distributedDrift h (X j ω) - distributedDrift h 0) ≤
              √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) * L * R_blk_H :=
            hlip_d1.trans (mul_le_mul_of_nonneg_left hHj (by positivity))
          exact htri.trans (add_le_add le_rfl hlip_d)
        -- ODE drift bound `C_T` along `blockODETraj` from basin invariance + `hU_bdd`:
        have hCT_k : ∀ t ∈ Icc (stepClock a (nk k)) (stepClock a (nk (k + 1))),
            matHNorm (lyapunovH hStoch hPrim)
              (distributedDrift h (blockODETraj hStoch hPrim h (X (nk k) ω)
                (stepClock a (nk k)) t)) ≤ C_T := by
          intro t ht
          let φt := autonomousFlow (averagedDrift (stationaryDist hStoch hPrim) h)
            (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (nk k) ω)) (stepClock a (nk k)) t
          obtain ⟨hφ_U, hφ_V⟩ := hLyap.flow_mem_and_le hLip_avg hxUk hVk (stepClock a (nk k)) ht.1
          have hφ_norm : ‖φt‖ ≤ R_sub := hU_bdd φt hφ_U (hφ_V.trans hVk)
          have hrep_H : matHNorm (lyapunovH hStoch hPrim) (replicateRow ι φt) ≤
              √(Fintype.card ι : ℝ) * R_sub := by
            have hr : matHNorm (lyapunovH hStoch hPrim) (replicateRow ι φt) =
                √(Fintype.card ι : ℝ) * ‖φt‖ := matHNorm_replicateRow hStoch hPrim φt
            rw [hr]
            exact mul_le_mul_of_nonneg_left hφ_norm (Real.sqrt_nonneg _)
          have htri : matHNorm (lyapunovH hStoch hPrim)
                (distributedDrift h (replicateRow ι φt)) ≤
              matHNorm (lyapunovH hStoch hPrim) (distributedDrift h 0) +
                matHNorm (lyapunovH hStoch hPrim)
                  (distributedDrift h (replicateRow ι φt) - distributedDrift h 0) := by
            have heq : distributedDrift h (replicateRow ι φt) =
                distributedDrift h 0 +
                  (distributedDrift h (replicateRow ι φt) - distributedDrift h 0) := by abel
            conv_lhs => rw [heq]
            exact matHNorm_add_le (lyapunovH_posDef hStoch hPrim).posSemidef _ _
          have hlip_d1 :=
            matHNorm_distributedDrift_sub_le hStoch hPrim hL hLip (replicateRow ι φt) 0
          rw [sub_zero] at hlip_d1
          have hlip_d := hlip_d1.trans (mul_le_mul_of_nonneg_left hrep_H (by positivity))
          exact htri.trans (add_le_add le_rfl hlip_d)
        have hnkk_ge : N₂ ≤ nk k :=
          hn₀_2.trans ((Nat.le_add_right n₀ k).trans
            (blockIndex_ge_add ha_nn ha.not_summable hT n₀ k))
        obtain ⟨htail1, htail2⟩ := hN₂ (nk k) hnkk_ge
        have hle_nk : nk k ≤ nk (k + 1) := hnk_le_succ k
        have htrack_k : blockTrackingError hStoch hPrim a h
            (fun n ↦ X n ω) (nk k) (nk (k + 1)) ≤ δ := by
          have hb := blockTrackingError_le hStoch hPrim ha_pos ha hL hLip
            (hNoise.sa ω) hle_nk hTmax_pos.le hCT_nn (hclock_upper k) hCT_k
          have hterm1 : G_exp * (1 + α) *
              matHNorm (lyapunovH hStoch hPrim)
                ((1 - stationaryProj hStoch hPrim) * X (nk k) ω) ≤ δ / 3 :=
            (mul_le_mul_of_nonneg_left hck (by positivity)).trans hc_cons_le
          have hnoise_le : (Finset.Icc 0 (nk (k + 1) - nk k)).sup' (hne_k k)
              (fun m ↦ matHNorm (lyapunovH hStoch hPrim)
                (noiseConv P a (fun r ↦ M r ω) (nk k) m)) ≤ δ_noise := hωE k
          have hterm3 : G_exp * (Finset.Icc 0 (nk (k + 1) - nk k)).sup' ⟨0, by simp⟩
              (fun m ↦ matHNorm (lyapunovH hStoch hPrim)
                (noiseConv P a (fun r ↦ M r ω) (nk k) m)) ≤ δ / 3 := by
            have hd1 : δ_noise ≤ δ / (3 * G_exp) := min_le_left _ _
            have h1 := mul_le_mul_of_nonneg_left (hnoise_le.trans hd1) hGexp_pos.le
            have heq : G_exp * (δ / (3 * G_exp)) = δ / 3 := by field_simp [hGexp_pos.ne']
            linarith
          linarith
        have hcons_next : matHNorm (lyapunovH hStoch hPrim)
            ((1 - stationaryProj hStoch hPrim) * X (nk (k + 1)) ω) ≤ c_cons := by
          have hspan_pos : 1 ≤ υk k := blockSpan_pos ha_nn ha.not_summable hT n₀ k
          have hc_le := consensus_error_next_block_le hStoch hPrim hα0 hα1 hα ha_nn
            ha.summable_sq (hNoise.sa ω) hspan_pos hBd_nn
            (fun i hi ↦ hBd_k (nk k + i)
              (Finset.mem_Ico.mpr ⟨by omega, by have := hnk_add k; omega⟩))
          rw [hnk_add k] at hc_le
          have hspan_pow : α ^ υk k *
              matHNorm (lyapunovH hStoch hPrim)
                ((1 - stationaryProj hStoch hPrim) * X (nk k) ω) ≤ c_cons / 3 := by
            have hp := hN₁ n₀ hn₀_1 k
            calc
              α ^ υk k * matHNorm (lyapunovH hStoch hPrim)
                  ((1 - stationaryProj hStoch hPrim) * X (nk k) ω)
                  ≤ (1 / 3) * c_cons := mul_le_mul hp hck (matHNorm_nonneg _ _) (by norm_num)
              _ = c_cons / 3 := by ring
          have hnoise_m : matHNorm (lyapunovH hStoch hPrim)
              (noiseConv P a (fun r ↦ M r ω) (nk k) (υk k)) ≤ δ_noise :=
            (Finset.le_sup' (f := fun m ↦ matHNorm (lyapunovH hStoch hPrim)
              (noiseConv P a (fun r ↦ M r ω) (nk k) m))
              (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)).trans (hωE k)
          have hterm3 : C_stat * matHNorm (lyapunovH hStoch hPrim)
              (noiseConv P a (fun r ↦ M r ω) (nk k) (υk k)) ≤ c_cons / 3 := by
            have hd2 : δ_noise ≤ c_cons / (3 * C_stat) := min_le_right _ _
            have h1 := mul_le_mul_of_nonneg_left (hnoise_m.trans hd2) hCstat_pos.le
            have heq : C_stat * (c_cons / (3 * C_stat)) = c_cons / 3 := by
              field_simp [hCstat_pos.ne']
            linarith
          linarith
        -- Basin and sublevel propagation `xBar_{k+1} ∈ U ∧ V₀ xBar_{k+1} ≤ M_lvl`:
        have hxV_next : WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (nk (k + 1)) ω) ∈ U ∧
            V₀ (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (nk (k + 1)) ω)) ≤ M_lvl := by
          let xBar_k := WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (nk k) ω)
          let xBar_next := WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (nk (k + 1)) ω)
          let φ_end := autonomousFlow (averagedDrift (stationaryDist hStoch hPrim) h) xBar_k
            (stepClock a (nk k)) (stepClock a (nk (k + 1)))
          have hpt := matHNorm_interpolatedPath_sub_blockODETraj_le hStoch hPrim ha_pos
            ha.not_summable hL hLip (fun n ↦ X n ω) (n₀ := nk k) (n₁ := nk (k + 1))
            (t := stepClock a (nk (k + 1))) ⟨stepClock_mono ha_nn hle_nk, le_rfl⟩
          rw [interpolatedPath_stepClock ha_pos] at hpt
          have hode_eq : blockODETraj hStoch hPrim h (X (nk k) ω)
              (stepClock a (nk k)) (stepClock a (nk (k + 1))) = replicateRow ι φ_end := rfl
          have hvec_eq : WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ*
              (X (nk (k + 1)) ω - blockODETraj hStoch hPrim h (X (nk k) ω)
                (stepClock a (nk k)) (stepClock a (nk (k + 1))))) =
              xBar_next - φ_end := by
            rw [hode_eq]
            ext j
            have hprob := isProbDist_stationaryDist hStoch hPrim
            simp only [PiLp.sub_apply, vecMul, dotProduct, Matrix.sub_apply,
              mul_sub, Finset.sum_sub_distrib, replicateRow_apply]
            have hsum1 : ∑ i : ι, stationaryDist hStoch hPrim i * φ_end j = φ_end j := by
              rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]
            rw [hsum1]; rfl
          have hxBar_diff : ‖xBar_next - φ_end‖ ≤ δ := by
            rw [← hvec_eq]
            exact (norm_toLp_stationary_vecMul_le_matHNorm hStoch hPrim _).trans
              (hpt.trans htrack_k)
          have htk_lb : T ≤ stepClock a (nk (k + 1)) - stepClock a (nk k) :=
            (blockTime_sub_bounds ha_nn ha.not_summable hT n₀ k).1
          obtain ⟨hφ_U, hφ_cases⟩ := hLyap.flow_drop_or_sublevel hLip_avg hT hxUk hVk htk_lb
          have hφ_le_M : V₀ φ_end ≤ M_lvl :=
            (hLyap.flow_mem_and_le hLip_avg hxUk hVk (stepClock a (nk k))
              (stepClock_mono ha_nn hle_nk)).2.trans hVk
          obtain ⟨hx_next_U, hosc⟩ := hLyap.tube_mem_and_osc φ_end hφ_U hφ_le_M xBar_next
            hxBar_diff
          have hpert : V₀ xBar_next ≤ V₀ φ_end + Δ / 3 := by
            have h1 := (abs_le.mp hosc).1; linarith
          refine ⟨hx_next_U, ?_⟩
          have hΔ_pos := hLyap.delta_pos
          rcases hφ_cases with hsub | hdrop
          · exact (by linarith : V₀ xBar_next ≤ ε_lvl + 2 * Δ / 3).trans (le_max_right _ _)
          · linarith
        refine ⟨⟨hxV_next.1, hxV_next.2, hcons_next⟩, fun j hj ↦ ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
        · exact htrack_k
        · exact hprev_track j hlt
    exact fun k ↦ (hjoint (k + 1)).2 k (Nat.lt_succ_self k)
  have hevent_sub : B_init ∩ ⋂ k, E k ⊆ B_init ∩ {ω |
      ∀ t ≥ stepClock a n₀ + repairedTrappingTime supV ε_lvl Δ T_max,
        ∃ y ∈ U, V₀ y ≤ ε_lvl + 2 * Δ / 3 ∧
          matHNorm (lyapunovH hStoch hPrim)
            (interpolatedPath a (fun n ↦ X n ω) t - replicateRow ι y) ≤ δ} := by
    intro ω hω
    refine ⟨hω.1, ?_⟩
    exact (consensus_in_sublevel_and_trapping_of_forall_tracking_lt hStoch hPrim ha_pos
      ha.not_summable hL hLip hLyap hT hTmax_ge hclock_upper
      (hB_dom ω hω.1).1 (hB_dom ω hω.1).2.1 (hdet_track ω hω)).2
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by dsimp [u]; split_ifs <;> positivity
  have hsurv := prob_forall_block_le_ge B_init E u hB_pos hu_nn hfail_le hu_sum
  exact hsurv.trans
    (div_le_div_of_nonneg_right (measureReal_mono hevent_sub (measure_ne_top P_prob _)) hB_pos.le)

/-- **Theorem 3 — Index-Summed Distributed Stochastic Approximation Concentration Bound**
(`Allerton-paper.tex`, lines 287–295 and 418–424): when the step-size sequence satisfies a
polynomial block-span bound `∀ k, (blockSpan a T n₀ k : ℝ) ≤ C_span * (blockIndex a T n₀ k + 1)`
(`0 ≤ C_span`, e.g. `C_span = Real.exp T` for `a n = 1 / (n + 1)`), the tail series `g` is
unconditionally summable (`summable_robbinsMonro_concentration_tail`) and the conditional
probability of consensus trapping inside `N^{(δ)}(A^{ε_lvl + 2Δ/3})` after
`stepClock a n₀ + repairedTrappingTime supV ε_lvl Δ T_max` is at least `1 - ∑' m, g (n₀ + m)`. -/
theorem main_concentration_bound_of_blockSpan_le
    {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {mΩ : MeasurableSpace Ω} {P_prob : Measure Ω} [IsProbabilityMeasure P_prob]
    {ℱ : Filtration ℕ mΩ}
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha : IsRobbinsMonroStepSize a)
    {c_step : ℝ} (hc_step : 1 ≤ c_step) (ha_ratio : ∀ n m, n ≤ m → a m ≤ c_step * a n)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖)
    {U : Set (EuclideanSpace ℝ κ)}
    {V₀ : EuclideanSpace ℝ κ → ℝ} {gradV : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {ε_lvl Δ supV R_sub T δ c_cons C_span : ℝ}
    (hLyap : IsAveragedLyapunov (averagedDrift (stationaryDist hStoch hPrim) h)
      U V₀ gradV ε_lvl Δ T (max supV (ε_lvl + 2 * Δ / 3)) δ)
    (hRsub_nn : 0 ≤ R_sub)
    (hU_bdd : ∀ x ∈ U, V₀ x ≤ max supV (ε_lvl + 2 * Δ / 3) → ‖x‖ ≤ R_sub)
    {X M : ℕ → Ω → Matrix ι κ ℝ} {K_M κ_exp C_exp : ℝ}
    (hNoise : IsDistributedSANoise P_prob ℱ P a h X M K_M κ_exp C_exp)
    (hT : 0 < T) (hc_cons_pos : 0 < c_cons) (hCspan_nn : 0 ≤ C_span)
    (hc_cons_le : blockGronwallFactor hStoch hPrim L (T + c_step * a 0) *
      (1 + gossipContractionFactor hStoch hPrim) * c_cons ≤ δ / 3) :
    let T_max := T + c_step * a 0
    let G_exp := blockGronwallFactor hStoch hPrim L T_max
    let C_stat := stationaryAmplification hStoch hPrim
    let δ_noise := min (δ / (3 * G_exp)) (c_cons / (3 * C_stat))
    let δ_tilde := rescaledNoiseThreshold κ hStoch hPrim δ_noise
    let D := martingaleArrayExpConst κ_exp C_exp T_max c_step
    ∃ N₀ : ℕ, ∀ n₀ ≥ N₀,
      (∀ k : ℕ, (blockSpan a T n₀ k : ℝ) ≤ C_span * ((blockIndex a T n₀ k : ℝ) + 1)) →
      ∀ B_init : Set Ω,
      MeasurableSet[ℱ n₀] B_init →
      0 < P_prob.real B_init →
      (∀ ω ∈ B_init,
        WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n₀ ω) ∈ U ∧
        V₀ (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n₀ ω)) ≤ supV ∧
        matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * X n₀ ω) ≤ c_cons) →
      let g : ℕ → ℝ := fun n ↦
        2 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * C_span * ((n : ℝ) + 1) *
          (if δ_tilde ≤ C_exp * T_max / κ_exp then
            Real.exp (-D * δ_tilde ^ 2 / a n)
          else
            Real.exp (-D * δ_tilde / a n))
      1 - ∑' m, g (n₀ + m) ≤
        P_prob.real (B_init ∩ {ω |
          ∀ t ≥ stepClock a n₀ + repairedTrappingTime supV ε_lvl Δ T_max,
            ∃ y ∈ U, V₀ y ≤ ε_lvl + 2 * Δ / 3 ∧
              matHNorm (lyapunovH hStoch hPrim)
                (interpolatedPath a (fun n ↦ X n ω) t - replicateRow ι y) ≤ δ}) /
          P_prob.real B_init := by
  intro T_max G_exp C_stat δ_noise δ_tilde D
  obtain ⟨N₀, hmain⟩ := main_concentration_bound hStoch hPrim ha_pos ha hc_step ha_ratio
    hL hLip hLyap hRsub_nn hU_bdd hNoise hT hc_cons_pos hc_cons_le
  refine ⟨N₀, ?_⟩
  intro n₀ hn₀ hspan B_init hB_meas hB_pos hB_dom g
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ (ha_pos n).le
  have hc_pos : 0 < c_step := lt_of_lt_of_le zero_lt_one hc_step
  have hTmax_pos : 0 < T_max := by dsimp [T_max]; linarith [mul_pos hc_pos (ha_pos 0)]
  have hGexp_pos : 0 < G_exp :=
    lt_of_lt_of_le zero_lt_one (one_le_blockGronwallFactor hStoch hPrim hL hTmax_pos.le)
  have hCstat_pos : 0 < C_stat :=
    lt_of_lt_of_le zero_lt_one (one_le_stationaryAmplification hStoch hPrim)
  have hδ : 0 < δ := hLyap.radius_pos
  have hδ_noise_pos : 0 < δ_noise := by dsimp [δ_noise]; positivity
  have hδ_tilde_pos : 0 < δ_tilde := rescaledNoiseThreshold_pos hStoch hPrim hδ_noise_pos
  have hD_pos : 0 < D :=
    martingaleArrayExpConst_pos hNoise.kappa_pos hNoise.C_pos hTmax_pos hc_pos
  -- Derive `Summable (fun m ↦ g (n₀ + m))` unconditionally:
  let r_rate : ℝ := if δ_tilde ≤ C_exp * T_max / κ_exp then D * δ_tilde ^ 2 else D * δ_tilde
  have hr_pos : 0 < r_rate := by dsimp [r_rate]; split_ifs <;> positivity
  let C_pref : ℝ := 2 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * C_span
  obtain ⟨hg_all_sum, _⟩ := summable_robbinsMonro_concentration_tail ha_pos ha hc_step ha_ratio
    C_pref hr_pos
  have hg_eq : g = fun n : ℕ ↦ C_pref * ((n : ℝ) + 1) * Real.exp (-r_rate / a n) := by
    ext n; dsimp [g, C_pref, r_rate]; split_ifs <;> ring_nf
  have hg_sum : Summable (fun m ↦ g (n₀ + m)) := by
    rw [hg_eq]
    simpa only [Nat.add_comm n₀] using (summable_nat_add_iff n₀).mpr hg_all_sum
  let rate_fn (n : ℕ) : ℝ :=
    if δ_tilde ≤ C_exp * T_max / κ_exp then
      Real.exp (-D * δ_tilde ^ 2 / a n)
    else
      Real.exp (-D * δ_tilde / a n)
  let u (k : ℕ) : ℝ :=
    2 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) *
      (blockSpan a T n₀ k : ℝ) * rate_fn (blockIndex a T n₀ k)
  let φ (k : ℕ) : ℕ := blockIndex a T n₀ k - n₀
  have hnk_ge : ∀ k : ℕ, n₀ ≤ blockIndex a T n₀ k := fun k ↦
    (Nat.le_add_right n₀ k).trans (blockIndex_ge_add ha_nn ha.not_summable hT n₀ k)
  have hφ_eq : ∀ k : ℕ, n₀ + φ k = blockIndex a T n₀ k := fun k ↦
    Nat.add_sub_of_le (hnk_ge k)
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ heq
    have hsm := blockIndex_strictMono ha_nn ha.not_summable hT n₀
    exact hsm.injective (by rw [← hφ_eq k₁, ← hφ_eq k₂, heq])
  have hu_le_gφ : ∀ k : ℕ, u k ≤ g (n₀ + φ k) := fun k ↦ by
    rw [hφ_eq k]
    dsimp [u, g, rate_fn]
    have hrate_nn : 0 ≤ rate_fn (blockIndex a T n₀ k) := by
      dsimp [rate_fn]; split_ifs <;> positivity
    have h1 := mul_le_mul_of_nonneg_left (hspan k)
      (by positivity : 0 ≤ 2 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ))
    have h2 := mul_le_mul_of_nonneg_right h1 hrate_nn
    exact h2.trans_eq (by ring)
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by
    dsimp [u, rate_fn]; split_ifs <;> positivity
  have hg_nn : ∀ m, 0 ≤ g (n₀ + m) := fun m ↦ by
    dsimp [g, rate_fn]; split_ifs <;> positivity
  have hgφ_sum : Summable (fun k ↦ g (n₀ + φ k)) := hg_sum.comp_injective hφ_inj
  have hu_sum : Summable u := Summable.of_nonneg_of_le hu_nn hu_le_gφ hgφ_sum
  have htsum_le : ∑' k, u k ≤ ∑' m, g (n₀ + m) :=
    (Summable.tsum_le_tsum hu_le_gφ hu_sum hgφ_sum).trans
      (tsum_comp_le_tsum_of_inj hg_sum hg_nn hφ_inj)
  have h1 := hmain n₀ hn₀ B_init hB_meas hB_pos hB_dom hu_sum
  linarith

end MainConcentrationTheorem

end Papers.arxiv_2210_04253
end
