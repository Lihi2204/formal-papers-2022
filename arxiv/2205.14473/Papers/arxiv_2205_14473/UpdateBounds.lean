module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Wei Liu, Zhi-Quan
   Luo, "Efficient-Adam: Communication-Efficient Distributed Adam", arXiv:2205.14473 (v1),
   https://arxiv.org/abs/2205.14473. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14473.ErrorFeedbackBounds

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Efficient-Adam: Cumulative Update and Scaled Gradient Bounds (`arXiv:2205.14473v1`, Appendix A)

Pathwise and expectation bounds for the cumulative squared update norm,
cumulative scaled squared gradients, and cumulative update norms in Congliang Chen, Li Shen, Wei
Liu, and Zhi-Quan Luo,
*"Efficient-Adam: Communication-Efficient Distributed Adam"* (`arXiv:2205.14473v1`).

## Main declarations

- **Lemma 4**: `adamScaledGradVec`, `adamScaledGradVec_def`,
  `adamScaledGradVec_apply`, `adamScaledGradVec_norm_sq`, `sum_adamDelta_norm_sq_le`.
- **Lemma 5**: `sum_scaled_grad_le`, `expected_sum_scaled_grad_le`.
- **Lemma 6**: `sum_adamDelta_norm_le`, `expected_sum_adamDelta_norm_le`.

## Source correspondence

- `texfiles/supplementary_proof.tex`: Appendix A Lemmas `\ref{sumdelta}`, `\ref{sumgv}`, and
  `\ref{sumnormdelta}`.

## Formalization Notes

None for Appendix A Lemmas 4--6; see `README.md#formalization-notes` for errata in other
parts of the paper.
-/

@[expose] public section

namespace Papers.arxiv_2205_14473

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace

/-! ### Internal Summation and Integrability Helpers -/

private lemma geom_sum_le_one_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, r ^ m ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom := geom_sum_mul r n
  have hpow : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [le_div_iff₀ h1mr]
  nlinarith

private lemma sum_range_sum_range_succ_eq' (T : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ t ∈ Finset.range T, ∑ k ∈ Finset.range (t + 1), f t k) =
      ∑ k ∈ Finset.range T, ∑ t ∈ Finset.Ico k T, f t k := by
  induction T with
  | zero => simp
  | succ T ih =>
    nth_rw 1 [Finset.sum_range_succ]
    rw [ih, Finset.sum_range_succ (fun k ↦ ∑ t ∈ Finset.Ico k (T + 1), f t k) T]
    have hself : (∑ t ∈ Finset.Ico T (T + 1), f t T) = f T T := by simp
    have hsum :
        (∑ k ∈ Finset.range T, ∑ t ∈ Finset.Ico k (T + 1), f t k) =
          (∑ k ∈ Finset.range T, ∑ t ∈ Finset.Ico k T, f t k) +
            ∑ k ∈ Finset.range T, f T k :=
      (Finset.sum_congr rfl fun k hk ↦
        Finset.sum_Ico_succ_top (Finset.mem_range.mp hk).le (fun t ↦ f t k)).trans
        Finset.sum_add_distrib
    rw [hself, hsum, Finset.sum_range_succ]
    ring

private lemma sum_Ico_sub_pow_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k T : ℕ) :
    ∑ t ∈ Finset.Ico k T, r ^ (t - k) ≤ 1 / (1 - r) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : (∑ m ∈ Finset.range (T - k), r ^ (k + m - k)) =
      ∑ m ∈ Finset.range (T - k), r ^ m :=
    Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_sub_cancel_left]
  rw [h1]
  exact geom_sum_le_one_div hr0 hr1 _

private def constFiltration' {Ω : Type*} (mΩ : MeasurableSpace Ω) : Filtration ℕ mΩ where
  seq _ := mΩ
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private lemma integrable_adamDelta_norm' {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (hg_meas : ∀ t i, Measurable (g t i))
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ)) (t : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖) volume := by
  have hst := measurable_efficientAdamState (constFiltration' inferInstance)
    x₁ α β θ eps T hQs_meas hQw_meas g (fun k i' ↦ (hg_meas k i').stronglyMeasurable) (t + 1)
  have hm : Measurable fun ω ↦ adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i := by
    simp_rw [adamDelta_def]
    exact measurable_vecOfFn fun j ↦
      (measurable_const.mul (hst.2.2.2.1 i j)).div (hst.2.2.2.2 i j).sqrt
  let C2 : ℝ := (d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)
  let C1 : ℝ := Real.sqrt C2
  refine Integrable.of_bound hm.norm.aestronglyMeasurable C1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact Real.le_sqrt_of_sq_le (adamDelta_norm_sq_le x₁ α β θ eps T Q_s Q_w
    (fun k i' ↦ g k i' ω) hT hβ0 hβ1 hθ0 heps hγ t i)

/-! ### Lemma 4: Cumulative Squared Update Norm Bound -/

/-- Scaled stochastic gradient vector `√(1 - θ_t) * g_t^(i) / √v_t^(i)` at iteration `t` and
worker `i`. -/
noncomputable def adamScaledGradVec {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  vecOfFn fun j ↦
    Real.sqrt (1 - adamThetaStep θ T) * g t i j /
      Real.sqrt ((efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j)

/-- Definitional unfolding of `adamScaledGradVec`. -/
theorem adamScaledGradVec_def {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    adamScaledGradVec x₁ α β θ eps T Q_s Q_w g t i =
      vecOfFn fun j ↦
        Real.sqrt (1 - adamThetaStep θ T) * g t i j /
          Real.sqrt ((efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j) :=
  rfl

/-- Coordinate projection of `adamScaledGradVec`. -/
@[simp, grind =]
theorem adamScaledGradVec_apply {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) (j : Fin d) :
    adamScaledGradVec x₁ α β θ eps T Q_s Q_w g t i j =
      Real.sqrt (1 - adamThetaStep θ T) * g t i j /
        Real.sqrt ((efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j) := by
  simp [adamScaledGradVec]

/-- Squared Euclidean norm of `adamScaledGradVec`. -/
theorem adamScaledGradVec_norm_sq {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (T : ℝ)) (heps : 0 ≤ eps) (t : ℕ) (i : Fin N) :
    ‖adamScaledGradVec x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 =
      ∑ j : Fin d, (1 - adamThetaStep θ T) * (g t i j) ^ 2 /
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1mθ_eq : 1 - adamThetaStep θ T = θ / (T : ℝ) := by
    rw [adamThetaStep_def]
    ring
  have h1mθ_nn : 0 ≤ 1 - adamThetaStep θ T := by
    rw [h1mθ_eq]
    exact div_nonneg hθ0 hT_pos.le
  have hθ_nn : 0 ≤ adamThetaStep θ T := by
    rw [adamThetaStep_def, sub_nonneg, div_le_one hT_pos]
    exact hθ1
  rw [norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv_nn : 0 ≤ (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j := by
    rw [efficientAdamRun_v_eq_add_sum]
    exact add_nonneg (mul_nonneg (pow_nonneg hθ_nn _) heps)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hθ_nn _) h1mθ_nn)
        (sq_nonneg _))
  rw [adamScaledGradVec_apply, div_pow, mul_pow, Real.sq_sqrt h1mθ_nn, Real.sq_sqrt hv_nn]

/-- Cumulative squared update norm bound:
`∑_{t=1}^T ‖Δ_t^(i)‖^2 ≤ (α^2 / (θ * (1 - √γ)^2)) * ∑_{t=1}^T ‖√(1 - θ_t) g_t^(i) / √v_t^(i)‖^2`. -/
theorem sum_adamDelta_norm_sq_le {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ)
    (T : ℕ) (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ)) (i : Fin N) :
    ∑ t ∈ Finset.range T, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 ≤
      (α ^ 2 / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) *
        ∑ t ∈ Finset.range T, ∑ j : Fin d,
          (1 - adamThetaStep θ T) * (g t i j) ^ 2 /
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j := by
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g
  let θ₁ := adamThetaStep θ T
  let γ := adamGamma β θ T
  let r := Real.sqrt γ
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ_pos : 0 < θ₁ := by
    dsimp only [θ₁]
    rw [adamThetaStep_def]
    linarith
  have h1mθ_eq : 1 - θ₁ = θ / (T : ℝ) := by
    dsimp only [θ₁]
    rw [adamThetaStep_def]
    ring
  have h1mθ_pos : 0 < 1 - θ₁ := by
    rw [h1mθ_eq]
    exact div_pos hθ0 hT_pos
  have hθ_lt1 : θ₁ < 1 := sub_pos.mp h1mθ_pos
  have hγ_eq : γ = β / θ₁ := adamGamma_def β θ T
  have hγ_nn : 0 ≤ γ := by
    rw [hγ_eq]
    exact div_nonneg hβ0 hθ_pos.le
  have hγ_lt1 : γ < 1 := by
    rw [hγ_eq, div_lt_one hθ_pos]
    exact hγ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg γ
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Real.sqrt_lt' zero_lt_one]
    simpa using hγ_lt1
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hratio : β / Real.sqrt θ₁ ≤ r := by
    have hsq : (β / Real.sqrt θ₁) ^ 2 ≤ r ^ 2 := by
      rw [div_pow, Real.sq_sqrt hθ_pos.le]
      dsimp only [r]
      rw [Real.sq_sqrt hγ_nn, hγ_eq, div_le_div_iff_of_pos_right hθ_pos]
      nlinarith
    exact le_of_sq_le_sq hsq hr0
  have hv_nn : ∀ t j, 0 ≤ (st t).v i j := by
    intro t j
    dsimp only [st]
    rw [efficientAdamRun_v_eq_add_sum]
    exact add_nonneg (mul_nonneg (pow_nonneg hθ_pos.le _) heps)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hθ_pos.le _) h1mθ_pos.le)
        (sq_nonneg _))
  have hsqrt_pow : ∀ n : ℕ, (Real.sqrt θ₁) ^ n = Real.sqrt (θ₁ ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hθ_pos.le _), pow_succ]
  have hcoord : ∀ t : ℕ, ∀ j : Fin d,
      (adamDelta x₁ α β θ eps T Q_s Q_w g t i j) ^ 2 ≤
        (α ^ 2 / (θ * (1 - r))) * ∑ k ∈ Finset.range (t + 1),
          r ^ (t - k) * ((1 - θ₁) * (g k i j) ^ 2 / (st (k + 1)).v i j) := by
    intro t j
    let a : ℕ → ℝ := fun k ↦ |g k i j| / Real.sqrt ((st (k + 1)).v i j)
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hterm_le : ∀ k ∈ Finset.range (t + 1),
        β ^ (t - k) * |g k i j| / Real.sqrt ((st (t + 1)).v i j) ≤ r ^ (t - k) * a k := by
      intro k hk
      have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases eq_or_lt_of_le (hv_nn (k + 1) j) with hv0 | hv_pos
      · have hsum_zero :
            (∑ m ∈ Finset.range (k + 1), θ₁ ^ (k - m) * (1 - θ₁) * (g m i j) ^ 2) = 0 := by
          have hv_eq := efficientAdamRun_v_eq_add_sum x₁ α β θ eps T Q_s Q_w g (k + 1) i j
          change (st (k + 1)).v i j =
            θ₁ ^ (k + 1) * eps +
              ∑ m ∈ Finset.range (k + 1), θ₁ ^ (k + 1 - 1 - m) * (1 - θ₁) * (g m i j) ^ 2
            at hv_eq
          simp only [Nat.add_sub_cancel] at hv_eq
          have h1 : 0 ≤ θ₁ ^ (k + 1) * eps := mul_nonneg (pow_nonneg hθ_pos.le _) heps
          have h2 : 0 ≤ ∑ m ∈ Finset.range (k + 1), θ₁ ^ (k - m) * (1 - θ₁) * (g m i j) ^ 2 :=
            Finset.sum_nonneg fun m _ ↦
              mul_nonneg (mul_nonneg (pow_nonneg hθ_pos.le _) h1mθ_pos.le) (sq_nonneg _)
          linarith
        have hmem_k : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
        have hterm_k : θ₁ ^ (k - k) * (1 - θ₁) * (g k i j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦
            mul_nonneg (mul_nonneg (pow_nonneg hθ_pos.le _) h1mθ_pos.le) (sq_nonneg _))).mp
            hsum_zero k hmem_k
        rw [Nat.sub_self, pow_zero, one_mul, mul_eq_zero] at hterm_k
        rcases hterm_k with h1mθ0 | hg0
        · linarith
        · have hg_eq : g k i j = 0 := sq_eq_zero_iff.mp hg0
          simp only [a, hg_eq, abs_zero, mul_zero, zero_div, le_refl]
      · have hv_mon := theta_pow_mul_v_le_v x₁ α β θ eps T Q_s Q_w g
          (hθ_pos := hθ_pos) (hθ_lt1 := hθ_lt1) (Nat.add_le_add_right hk_le 1) i j
        change θ₁ ^ (t + 1 - (k + 1)) * (st (k + 1)).v i j ≤ (st (t + 1)).v i j at hv_mon
        rw [Nat.add_sub_add_right] at hv_mon
        have hsqrt_le :
            (Real.sqrt θ₁) ^ (t - k) * Real.sqrt ((st (k + 1)).v i j) ≤
              Real.sqrt ((st (t + 1)).v i j) := by
          rw [hsqrt_pow, ← Real.sqrt_mul (pow_nonneg hθ_pos.le _)]
          exact Real.sqrt_le_sqrt hv_mon
        have hdenom_pos : 0 < (Real.sqrt θ₁) ^ (t - k) * Real.sqrt ((st (k + 1)).v i j) :=
          mul_pos (pow_pos (Real.sqrt_pos.mpr hθ_pos) _) (Real.sqrt_pos.mpr hv_pos)
        calc
          β ^ (t - k) * |g k i j| / Real.sqrt ((st (t + 1)).v i j)
              ≤ β ^ (t - k) * |g k i j| /
                  ((Real.sqrt θ₁) ^ (t - k) * Real.sqrt ((st (k + 1)).v i j)) :=
                div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hβ0 _) (abs_nonneg _))
                  hdenom_pos hsqrt_le
          _ = (β / Real.sqrt θ₁) ^ (t - k) * a k := by
                dsimp only [a]
                rw [div_pow]
                ring
          _ ≤ r ^ (t - k) * a k :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (div_nonneg hβ0 (Real.sqrt_nonneg _)) hratio _) (ha_nn k)
    have hm_abs :
        |(st (t + 1)).m i j| / Real.sqrt ((st (t + 1)).v i j) ≤
          ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * a k := by
      have hm1 : |(st (t + 1)).m i j| ≤ ∑ k ∈ Finset.range (t + 1), β ^ (t - k) * |g k i j| := by
        dsimp only [st]
        rw [efficientAdamRun_m_eq_sum]
        calc
          |∑ k ∈ Finset.range (t + 1), β ^ (t + 1 - 1 - k) * (1 - β) * g k i j|
              ≤ ∑ k ∈ Finset.range (t + 1), |β ^ (t + 1 - 1 - k) * (1 - β) * g k i j| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (t + 1), β ^ (t - k) * |g k i j| := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                rw [Nat.add_sub_cancel, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hβ0 _),
                  abs_of_nonneg (sub_nonneg.mpr hβ1.le)]
                have h1mβ_le1 : 1 - β ≤ 1 := by linarith
                calc
                  β ^ (t - k) * (1 - β) * |g k i j|
                      ≤ β ^ (t - k) * 1 * |g k i j| :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left h1mβ_le1 (pow_nonneg hβ0 _)) (abs_nonneg _)
                  _ = β ^ (t - k) * |g k i j| := by ring
      calc
        |(st (t + 1)).m i j| / Real.sqrt ((st (t + 1)).v i j)
            ≤ (∑ k ∈ Finset.range (t + 1), β ^ (t - k) * |g k i j|) /
                Real.sqrt ((st (t + 1)).v i j) :=
              div_le_div_of_nonneg_right hm1 (Real.sqrt_nonneg _)
        _ = ∑ k ∈ Finset.range (t + 1), β ^ (t - k) * |g k i j| /
              Real.sqrt ((st (t + 1)).v i j) := Finset.sum_div _ _ _
        _ ≤ ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * a k := Finset.sum_le_sum hterm_le
    have hmv_sq :
        ((st (t + 1)).m i j) ^ 2 / (st (t + 1)).v i j ≤
          (1 / (1 - r)) * ∑ k ∈ Finset.range (t + 1),
            r ^ (t - k) * ((g k i j) ^ 2 / (st (k + 1)).v i j) := by
      have hsq1 :
          ((st (t + 1)).m i j) ^ 2 / (st (t + 1)).v i j ≤
            (∑ k ∈ Finset.range (t + 1), r ^ (t - k) * a k) ^ 2 := by
        have hrew :
            ((st (t + 1)).m i j) ^ 2 / (st (t + 1)).v i j =
              (|(st (t + 1)).m i j| / Real.sqrt ((st (t + 1)).v i j)) ^ 2 := by
          rw [div_pow, sq_abs, Real.sq_sqrt (hv_nn (t + 1) j)]
        rw [hrew]
        exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hm_abs 2
      let f : ℕ → ℝ := fun k ↦ Real.sqrt (r ^ (t - k))
      let h : ℕ → ℝ := fun k ↦ Real.sqrt (r ^ (t - k)) * a k
      have hprod :
          (∑ k ∈ Finset.range (t + 1), r ^ (t - k) * a k) =
            ∑ k ∈ Finset.range (t + 1), f k * h k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [f, h]
        rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hr0 _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (t + 1)) f h
      have hf_sum : (∑ k ∈ Finset.range (t + 1), (f k) ^ 2) ≤ 1 / (1 - r) := by
        have h1 : (∑ k ∈ Finset.range (t + 1), (f k) ^ 2) =
            ∑ k ∈ Finset.range (t + 1), r ^ (t + 1 - 1 - k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [f]
          rw [Nat.add_sub_cancel, Real.sq_sqrt (pow_nonneg hr0 _)]
        rw [h1]
        have href := Finset.sum_range_reflect (fun k ↦ r ^ k) (t + 1)
        rw [href]
        exact geom_sum_le_one_div hr0 hr1 (t + 1)
      have hh_sum :
          (∑ k ∈ Finset.range (t + 1), (h k) ^ 2) =
            ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * ((g k i j) ^ 2 / (st (k + 1)).v i j) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [h, a]
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 _), div_pow, sq_abs,
          Real.sq_sqrt (hv_nn (k + 1) j)]
      rw [← hprod, hh_sum] at hcs
      have hh_nn :
          0 ≤ ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * ((g k i j) ^ 2 / (st (k + 1)).v i j) :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (pow_nonneg hr0 _) (div_nonneg (sq_nonneg _) (hv_nn (k + 1) j))
      calc
        ((st (t + 1)).m i j) ^ 2 / (st (t + 1)).v i j
            ≤ (∑ k ∈ Finset.range (t + 1), r ^ (t - k) * a k) ^ 2 := hsq1
        _ ≤ (∑ k ∈ Finset.range (t + 1), (f k) ^ 2) *
              ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * ((g k i j) ^ 2 / (st (k + 1)).v i j) := hcs
        _ ≤ (1 / (1 - r)) * ∑ k ∈ Finset.range (t + 1),
              r ^ (t - k) * ((g k i j) ^ 2 / (st (k + 1)).v i j) :=
            mul_le_mul_of_nonneg_right hf_sum hh_nn
    rw [adamDelta_apply, adamAlphaStep_def]
    have hdelta_sq :
        (-(α / Real.sqrt T) * (st (t + 1)).m i j / Real.sqrt ((st (t + 1)).v i j)) ^ 2 =
          (α ^ 2 / (T : ℝ)) * (((st (t + 1)).m i j) ^ 2 / (st (t + 1)).v i j) := by
      rw [div_pow, mul_pow, neg_sq, div_pow, Real.sq_sqrt hT_pos.le,
        Real.sq_sqrt (hv_nn (t + 1) j)]
      ring
    rw [hdelta_sq]
    calc
      (α ^ 2 / (T : ℝ)) * (((st (t + 1)).m i j) ^ 2 / (st (t + 1)).v i j)
          ≤ (α ^ 2 / (T : ℝ)) * ((1 / (1 - r)) * ∑ k ∈ Finset.range (t + 1),
              r ^ (t - k) * ((g k i j) ^ 2 / (st (k + 1)).v i j)) :=
            mul_le_mul_of_nonneg_left hmv_sq (div_nonneg (sq_nonneg α) hT_pos.le)
      _ = (α ^ 2 / (θ * (1 - r))) * ∑ k ∈ Finset.range (t + 1),
            r ^ (t - k) * ((1 - θ₁) * (g k i j) ^ 2 / (st (k + 1)).v i j) := by
            rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h1mθ_ne : 1 - θ₁ ≠ 0 := h1mθ_pos.ne'
            have hT_eq : (T : ℝ) = θ / (1 - θ₁) := by
              rw [h1mθ_eq]
              field_simp [hT_pos.ne', hθ0.ne']
            rw [hT_eq]
            field_simp [hθ0.ne', h1mr_pos.ne', h1mθ_ne]
  have hc_nn : 0 ≤ α ^ 2 / (θ * (1 - r)) :=
    div_nonneg (sq_nonneg α) (mul_pos hθ0 h1mr_pos).le
  calc
    (∑ t ∈ Finset.range T, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2)
        = ∑ t ∈ Finset.range T, ∑ j : Fin d, (adamDelta x₁ α β θ eps T Q_s Q_w g t i j) ^ 2 :=
          Finset.sum_congr rfl fun t _ ↦ norm_sq_eq_sum_sq _
    _ ≤ ∑ t ∈ Finset.range T, ∑ j : Fin d,
          (α ^ 2 / (θ * (1 - r))) * ∑ k ∈ Finset.range (t + 1),
            r ^ (t - k) * ((1 - θ₁) * (g k i j) ^ 2 / (st (k + 1)).v i j) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ hcoord t j
    _ = (α ^ 2 / (θ * (1 - r))) * ∑ j : Fin d, ∑ t ∈ Finset.range T,
          ∑ k ∈ Finset.range (t + 1),
            r ^ (t - k) * ((1 - θ₁) * (g k i j) ^ 2 / (st (k + 1)).v i j) := by
          simp_rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_comm
    _ = (α ^ 2 / (θ * (1 - r))) * ∑ j : Fin d, ∑ k ∈ Finset.range T,
          (∑ t ∈ Finset.Ico k T, r ^ (t - k)) *
            ((1 - θ₁) * (g k i j) ^ 2 / (st (k + 1)).v i j) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_range_sum_range_succ_eq']
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
    _ ≤ (α ^ 2 / (θ * (1 - r))) * ∑ j : Fin d, ∑ k ∈ Finset.range T,
          (1 / (1 - r)) * ((1 - θ₁) * (g k i j) ^ 2 / (st (k + 1)).v i j) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
              (sum_Ico_sub_pow_le' hr0 hr1 k T) ?_) hc_nn
          exact div_nonneg (mul_nonneg h1mθ_pos.le (sq_nonneg _)) (hv_nn (k + 1) j)
    _ = (α ^ 2 / (θ * (1 - r) ^ 2)) * ∑ t ∈ Finset.range T, ∑ j : Fin d,
          (1 - θ₁) * (g t i j) ^ 2 / (st (t + 1)).v i j := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range T)]
          field_simp [hθ0.ne', h1mr_pos.ne']

/-! ### Lemma 5: Logarithmic Bound on Scaled Gradients -/

/-- Pathwise logarithmic bound on cumulative scaled squared gradients:
`∑_{t=1}^T ∑_{j=1}^d (1 - θ_t) * (g_t^(i, j))^2 / v_t^(i, j) ≤`
`d * (log(1 + G^2 / (eps * d)) + θ / (1 - θ))`. -/
theorem sum_scaled_grad_le {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {G : ℝ}
    (hT : 0 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (i : Fin N) (hg : ∀ t < T, ‖g t i‖ ≤ G) :
    ∑ t ∈ Finset.range T, ∑ j : Fin d,
      (1 - adamThetaStep θ T) * (g t i j) ^ 2 /
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j ≤
      (d : ℝ) * (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)) := by
  by_cases hd : d = 0
  · subst hd
    simp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let θ₁ := adamThetaStep θ T
  have h1mθ_eq : 1 - θ₁ = θ / (T : ℝ) := by
    dsimp only [θ₁]
    rw [adamThetaStep_def]
    ring
  have h1mθ_pos : 0 < 1 - θ₁ := by
    rw [h1mθ_eq]
    exact div_pos hθ0 hT_pos
  have hθ_le : θ / (T : ℝ) ≤ θ := div_le_self hθ0.le (Nat.one_le_cast.mpr hT)
  have h1mθ_pos' : 0 < 1 - θ := sub_pos.mpr hθ1
  have hθ1_lb : 1 - θ ≤ θ₁ := by
    dsimp only [θ₁]
    rw [adamThetaStep_def]
    linarith
  have hθ1_pos : 0 < θ₁ := lt_of_lt_of_le h1mθ_pos' hθ1_lb
  have hθ1_lt1 : θ₁ < 1 := sub_pos.mp h1mθ_pos
  let w : ℕ → ℝ := fun k ↦ (1 - θ₁) / θ₁ ^ (k + 1)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ div_pos h1mθ_pos (pow_pos hθ1_pos _)
  let S : Fin d → ℕ → ℝ := fun j t ↦ eps + ∑ k ∈ Finset.range t, w k * (g k i j) ^ 2
  have hS_pos : ∀ j t, 0 < S j t := fun j t ↦
    add_pos_of_pos_of_nonneg heps
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_pos k).le (sq_nonneg _))
  have hS_succ : ∀ j t, S j (t + 1) = S j t + w t * (g t i j) ^ 2 := by
    intro j t
    dsimp only [S]
    rw [Finset.sum_range_succ]
    ring
  have hv_eq_S : ∀ j t,
      (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j =
        θ₁ ^ (t + 1) * S j (t + 1) := by
    intro j t
    rw [efficientAdamRun_v_eq_add_sum]
    change θ₁ ^ (t + 1) * eps +
        ∑ k ∈ Finset.range (t + 1), θ₁ ^ (t + 1 - 1 - k) * (1 - θ₁) * (g k i j) ^ 2 =
      θ₁ ^ (t + 1) * (eps + ∑ k ∈ Finset.range (t + 1), w k * (g k i j) ^ 2)
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : t + 1 - 1 - k + (k + 1) = t + 1 := by omega
    dsimp only [w]
    have hpow : θ₁ ^ (t + 1 - 1 - k) * θ₁ ^ (k + 1) = θ₁ ^ (t + 1) := by
      rw [← pow_add, hexp]
    rw [← hpow]
    field_simp [(pow_pos hθ1_pos (k + 1)).ne']
  have hcoord : ∀ j : Fin d,
      (∑ t ∈ Finset.range T, (1 - θ₁) * (g t i j) ^ 2 /
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j) ≤
        Real.log (1 + (∑ t ∈ Finset.range T, w t * (g t i j) ^ 2) / eps) := by
    intro j
    have hstep : ∀ t : ℕ,
        (1 - θ₁) * (g t i j) ^ 2 /
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j ≤
          Real.log (S j (t + 1)) - Real.log (S j t) := by
      intro t
      have hterm_eq :
          (1 - θ₁) * (g t i j) ^ 2 /
              (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j =
            1 - S j t / S j (t + 1) := by
        rw [hv_eq_S j t, hS_succ j t]
        have h1 : θ₁ ^ (t + 1) ≠ 0 := (pow_pos hθ1_pos _).ne'
        have h2 : S j t + w t * (g t i j) ^ 2 ≠ 0 := by
          rw [← hS_succ j t]
          exact (hS_pos j (t + 1)).ne'
        have hw_eq : (1 - θ₁) * (g t i j) ^ 2 = θ₁ ^ (t + 1) * (w t * (g t i j) ^ 2) := by
          dsimp only [w]
          field_simp [h1]
        rw [hw_eq]
        field_simp [h1, h2]
        ring
      rw [hterm_eq]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hS_pos j t) (hS_pos j (t + 1)))
      rw [Real.log_div (hS_pos j t).ne' (hS_pos j (t + 1)).ne'] at hlog
      linarith
    calc
      (∑ t ∈ Finset.range T, (1 - θ₁) * (g t i j) ^ 2 /
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j)
          ≤ ∑ t ∈ Finset.range T, (Real.log (S j (t + 1)) - Real.log (S j t)) :=
            Finset.sum_le_sum fun t _ ↦ hstep t
      _ = Real.log (S j T) - Real.log (S j 0) :=
            Finset.sum_range_sub (fun t ↦ Real.log (S j t)) T
      _ = Real.log (S j T / eps) := by
            have hS0 : S j 0 = eps := by simp [S]
            rw [hS0, ← Real.log_div (hS_pos j T).ne' heps.ne']
      _ = Real.log (1 + (∑ t ∈ Finset.range T, w t * (g t i j) ^ 2) / eps) := by
            congr 1
            dsimp only [S]
            field_simp [heps.ne']
  let p : Fin d → ℝ := fun j ↦ 1 + (∑ t ∈ Finset.range T, w t * (g t i j) ^ 2) / eps
  have hjensen :
      (∑ j : Fin d, Real.log (p j)) ≤
        (d : ℝ) * Real.log (1 + (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / (eps * (d : ℝ))) := by
    have h0 : ∀ j ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ (d : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr hd_pos.le
    have h1 : (∑ _j ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹) = 1 := by
      simp [mul_inv_cancel₀ hd_pos.ne']
    have hmem : ∀ j ∈ (Finset.univ : Finset (Fin d)), p j ∈ Set.Ioi (0 : ℝ) := by
      intro j _
      have hnn : 0 ≤ (∑ t ∈ Finset.range T, w t * (g t i j) ^ 2) / eps :=
        div_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw_pos t).le (sq_nonneg _)) heps.le
      exact Set.mem_Ioi.mpr (by linarith)
    have hmap := ConcaveOn.le_map_sum
      (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi) h0 h1 hmem
    simp only [smul_eq_mul] at hmap
    have havg_eq :
        (∑ j : Fin d, (d : ℝ)⁻¹ * p j) =
          1 + (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / (eps * (d : ℝ)) := by
      rw [← Finset.mul_sum]
      have hsum_p :
          (∑ j : Fin d, p j) =
            (d : ℝ) + (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / eps := by
        dsimp only [p]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.sum_div]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.mul_sum, norm_sq_eq_sum_sq]
      rw [hsum_p]
      field_simp [hd_pos.ne', heps.ne']
    rw [havg_eq, ← Finset.mul_sum] at hmap
    have hmul := mul_le_mul_of_nonneg_left hmap hd_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
  have hw_sum : (∑ t ∈ Finset.range T, w t) = (θ₁ ^ T)⁻¹ - 1 := by
    have hterm : ∀ t : ℕ, w t = (θ₁ ^ (t + 1))⁻¹ - (θ₁ ^ t)⁻¹ := fun t ↦ by
      dsimp only [w]
      rw [pow_succ']
      field_simp [hθ1_pos.ne', (pow_pos hθ1_pos t).ne']
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun t ↦ (θ₁ ^ t)⁻¹) T, pow_zero, inv_one]
  have hlog_bound :
      Real.log (1 + (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / (eps * (d : ℝ))) ≤
        Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ) := by
    have hgrad_sum :
        (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) ≤ G ^ 2 * ((θ₁ ^ T)⁻¹ - 1) := by
      calc
        (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2)
            ≤ ∑ t ∈ Finset.range T, w t * G ^ 2 := by
              refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (hw_pos t).le
              exact pow_le_pow_left₀ (norm_nonneg _) (hg t (Finset.mem_range.mp ht)) 2
        _ = G ^ 2 * ∑ t ∈ Finset.range T, w t := by
              rw [← Finset.sum_mul, mul_comm]
        _ = G ^ 2 * ((θ₁ ^ T)⁻¹ - 1) := by rw [hw_sum]
    have hθT_pos : 0 < θ₁ ^ T := pow_pos hθ1_pos T
    have hθT_le1 : θ₁ ^ T ≤ 1 := pow_le_one₀ hθ1_pos.le hθ1_lt1.le
    have hinv_ge1 : 1 ≤ (θ₁ ^ T)⁻¹ := one_le_inv₀ hθT_pos |>.mpr hθT_le1
    let A : ℝ := G ^ 2 / (eps * (d : ℝ))
    have hA_nn : 0 ≤ A := div_nonneg (sq_nonneg G) (mul_pos heps hd_pos).le
    have harg_pos : 0 < 1 + (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / (eps * (d : ℝ)) := by
      have hnn : 0 ≤ (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / (eps * (d : ℝ)) :=
        div_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw_pos t).le (sq_nonneg _))
          (mul_pos heps hd_pos).le
      linarith
    have harg_le :
        1 + (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / (eps * (d : ℝ)) ≤
          (1 + A) * (θ₁ ^ T)⁻¹ := by
      have h1 :
          1 + (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / (eps * (d : ℝ)) ≤
            1 + A * ((θ₁ ^ T)⁻¹ - 1) := by
        have hdiv := div_le_div_of_nonneg_right hgrad_sum (mul_pos heps hd_pos).le
        have hrew : G ^ 2 * ((θ₁ ^ T)⁻¹ - 1) / (eps * (d : ℝ)) = A * ((θ₁ ^ T)⁻¹ - 1) := by
          dsimp only [A]
          ring
        rw [hrew] at hdiv
        linarith
      have h2 : 1 + A * ((θ₁ ^ T)⁻¹ - 1) ≤ (1 + A) * (θ₁ ^ T)⁻¹ := by
        nlinarith
      exact le_trans h1 h2
    have hlog1 :
        Real.log (1 + (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / (eps * (d : ℝ))) ≤
          Real.log (1 + A) + (T : ℝ) * Real.log (θ₁⁻¹) := by
      have hle := Real.log_le_log harg_pos harg_le
      rw [Real.log_mul (by linarith) (inv_pos.mpr hθT_pos).ne', ← inv_pow,
        Real.log_pow] at hle
      exact hle
    have hlog_inv : (T : ℝ) * Real.log (θ₁⁻¹) ≤ θ / (1 - θ) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hθ1_pos)
      have h2 : θ₁⁻¹ - 1 = (θ / (T : ℝ)) / θ₁ := by
        have hθ1_def : θ₁ = 1 - θ / (T : ℝ) := adamThetaStep_def θ T
        have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
        have hT_m_ne : (T : ℝ) - θ ≠ 0 := by linarith
        rw [hθ1_def]
        field_simp [hθ1_pos.ne', hT_pos.ne', hT_m_ne]
        ring
      have h3 : (θ / (T : ℝ)) / θ₁ ≤ (θ / (T : ℝ)) / (1 - θ) :=
        div_le_div_of_nonneg_left (div_nonneg hθ0.le hT_pos.le) h1mθ_pos' hθ1_lb
      have h4 : (T : ℝ) * ((θ / (T : ℝ)) / (1 - θ)) = θ / (1 - θ) := by
        field_simp [hT_pos.ne']
      calc
        (T : ℝ) * Real.log (θ₁⁻¹) ≤ (T : ℝ) * ((θ / (T : ℝ)) / θ₁) :=
          mul_le_mul_of_nonneg_left (by linarith) hT_pos.le
        _ ≤ (T : ℝ) * ((θ / (T : ℝ)) / (1 - θ)) :=
          mul_le_mul_of_nonneg_left h3 hT_pos.le
        _ = θ / (1 - θ) := h4
    linarith
  calc
    (∑ t ∈ Finset.range T, ∑ j : Fin d,
        (1 - θ₁) * (g t i j) ^ 2 /
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j)
        = ∑ j : Fin d, ∑ t ∈ Finset.range T, (1 - θ₁) * (g t i j) ^ 2 /
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j := Finset.sum_comm
    _ ≤ ∑ j : Fin d, Real.log (p j) := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ ≤ (d : ℝ) * Real.log (1 + (∑ t ∈ Finset.range T, w t * ‖g t i‖ ^ 2) / (eps * (d : ℝ))) :=
          hjensen
    _ ≤ (d : ℝ) * (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)) :=
          mul_le_mul_of_nonneg_left hlog_bound hd_pos.le

/-- Expectation logarithmic bound on cumulative scaled squared gradients. -/
theorem expected_sum_scaled_grad_le {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {G : ℝ}
    (hT : 0 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t i', Measurable (g t i'))
    (i : Fin N) (hg : ∀ t < T, ∀ ω, ‖g t i ω‖ ≤ G) :
    ∫ ω, ∑ t ∈ Finset.range T, ∑ j : Fin d,
      (1 - adamThetaStep θ T) * (g t i ω j) ^ 2 /
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)).v i j
        ∂volume ≤
      (d : ℝ) * (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ_pos : 0 < adamThetaStep θ T := by
    rw [adamThetaStep_def]
    have hdiv : θ / (T : ℝ) ≤ θ := div_le_self hθ0.le (Nat.one_le_cast.mpr hT)
    linarith
  have h1mθ_eq : 1 - adamThetaStep θ T = θ / (T : ℝ) := by
    rw [adamThetaStep_def]
    ring
  have h1mθ_pos : 0 < 1 - adamThetaStep θ T := by
    rw [h1mθ_eq]
    exact div_pos hθ0 hT_pos
  have hθ_lt1 : adamThetaStep θ T < 1 := sub_pos.mp h1mθ_pos
  let C : ℝ := (d : ℝ) * (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ))
  have hm : Measurable fun ω ↦ ∑ t ∈ Finset.range T, ∑ j : Fin d,
      (1 - adamThetaStep θ T) * (g t i ω j) ^ 2 /
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)).v i j := by
    refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    have hm_g : Measurable fun ω ↦ g t i ω j :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp (hg_meas t i)
    have hm_v : Measurable fun ω ↦
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)).v i j :=
      (measurable_efficientAdamState (constFiltration' inferInstance)
        x₁ α β θ eps T hQs_meas hQw_meas g
        (fun k i' ↦ (hg_meas k i').stronglyMeasurable) (t + 1)).2.2.2.2 i j
    exact (measurable_const.mul (hm_g.pow_const 2)).div hm_v
  have hpt : ∀ ω, ∑ t ∈ Finset.range T, ∑ j : Fin d,
      (1 - adamThetaStep θ T) * (g t i ω j) ^ 2 /
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)).v i j ≤ C :=
    fun ω ↦ sum_scaled_grad_le x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω)
      hT hθ0 hθ1 heps i (fun t ht ↦ hg t ht ω)
  have hint : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ j : Fin d,
      (1 - adamThetaStep θ T) * (g t i ω j) ^ 2 /
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)).v i j)
      volume := by
    refine Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ ∑ t ∈ Finset.range T, ∑ j : Fin d,
        (1 - adamThetaStep θ T) * (g t i ω j) ^ 2 /
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)).v i j := by
      refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      have hv := efficientAdamRun_v_pos x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω)
        (heps := heps) (hθ_pos := hθ_pos) (hθ_lt1 := hθ_lt1) (t + 1) i j
      exact div_nonneg (mul_nonneg h1mθ_pos.le (sq_nonneg _)) hv.le
    rw [Real.norm_of_nonneg hnn]
    exact hpt ω
  have hmono := integral_mono hint (integrable_const C) hpt
  simpa [C] using hmono

/-! ### Lemma 6: Cumulative Unquantized Update Norm Bound -/

/-- Pathwise bound on the cumulative update norm:
`∑_{t=1}^T ‖Δ_t^(i)‖ ≤ √T * √((α^2 * d / (θ * (1 - √γ)^2)) *`
`(log(1 + G^2 / (eps * d)) + θ / (1 - θ)))`. -/
theorem sum_adamDelta_norm_le {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {G : ℝ}
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (i : Fin N) (hg : ∀ t < T, ‖g t i‖ ≤ G) :
    ∑ t ∈ Finset.range T, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ≤
      Real.sqrt T * Real.sqrt
        ((α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) *
          (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ))) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
    (fun _ ↦ (1 : ℝ)) (fun t ↦ ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have h4 := sum_adamDelta_norm_sq_le x₁ α β θ eps T Q_s Q_w g hT hβ0 hβ1 hθ0 heps.le hγ i
  have h5 := sum_scaled_grad_le x₁ α β θ eps T Q_s Q_w g hT hθ0 hθ1 heps i hg
  have hcoeff_nn : 0 ≤ α ^ 2 / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2) :=
    div_nonneg (sq_nonneg α) (mul_nonneg hθ0.le (sq_nonneg _))
  have hmul5 := mul_le_mul_of_nonneg_left h5 hcoeff_nn
  have hsq_sum :
      (∑ t ∈ Finset.range T, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2) ≤
        (α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) *
          (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)) := by
    have heq :
        (α ^ 2 / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) *
            ((d : ℝ) * (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ))) =
          (α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) *
            (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)) := by ring
    linarith
  have hsq_le :
      (∑ t ∈ Finset.range T, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖) ^ 2 ≤
        (T : ℝ) * ((α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) *
          (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ))) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hsq_sum (Nat.cast_nonneg T))
  rw [← Real.sqrt_mul (Nat.cast_nonneg T)]
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Expectation bound on the cumulative update norm. -/
theorem expected_sum_adamDelta_norm_le {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {G : ℝ}
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t i', Measurable (g t i'))
    (i : Fin N) (hg : ∀ t < T, ∀ ω, ‖g t i ω‖ ≤ G) :
    ∫ ω, ∑ t ∈ Finset.range T,
      ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖ ∂volume ≤
      Real.sqrt T * Real.sqrt
        ((α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) *
          (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ))) := by
  let C : ℝ := Real.sqrt T * Real.sqrt
    ((α ^ 2 * (d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2)) *
      (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)))
  have hint : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖) volume :=
    integrable_finsetSum _ fun t _ ↦ integrable_adamDelta_norm' x₁ α β θ eps T
      hQs_meas hQw_meas g hg_meas hT hβ0 hβ1 hθ0 heps.le hγ t i
  have hpt : ∀ ω, ∑ t ∈ Finset.range T,
      ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖ ≤ C :=
    fun ω ↦ sum_adamDelta_norm_le x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω)
      hT hβ0 hβ1 hθ0 hθ1 heps hγ i (fun t ht ↦ hg t ht ω)
  have hmono := integral_mono hint (integrable_const C) hpt
  simpa [C] using hmono

end Papers.arxiv_2205_14473
