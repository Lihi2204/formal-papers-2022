module

public import Papers.arxiv_2206_09390.ErrorExponent

/-!
# Block Parameter Monotonicity and Total State Count Bound

Proves monotonicity of the mini-chain initial states $k \mapsto s_k$ (`blockStart_antitone`) and
right-run lengths $k \mapsto N_k - s_k$ (`blockRightRun_mono`) for `RUNS` blocks (`line 509`),
together with the repaired total state count upper bound
$\sum_{k=1}^K N_k \le 6(K+2)^2 \log_2(2e^2/\varepsilon)$ (`eq:Ssum`, Appendix B).

## Main declarations

* `Papers.arxiv_2206_09390.blockStart_antitone`: $s_{k+1} \le s_k$ for $1 \le k < K$.
* `Papers.arxiv_2206_09390.blockRightRun_mono`: $N_k - s_k \le N_{k+1} - s_{k+1}$ for
  $1 \le k < K$.
* `Papers.arxiv_2206_09390.sum_blockStates_le`: total state count bound (`eq:Ssum`).

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 3 (Lemma 4 (`lem:wait_time`) proof, line 509): `blockStart_antitone`,
  `blockRightRun_mono`.
* Section 2 & Appendix B (`eq:Ssum`, lines 347 & 648–655): `sum_blockStates_le`.
-/

public section

open scoped BigOperators
open Finset Real

namespace Papers.arxiv_2206_09390

/-! ### 1. Monotonicity of Mini-Chain Parameters (`line 509`) -/

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma log_two_lt_one : Real.log 2 < 1 := by
  linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]

private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have h := Real.lt_log_one_add_of_pos zero_lt_one; norm_num at h; exact h

private lemma neg_log_prod_lt_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Real.log (p * (1 - p)) < 0 := by
  apply Real.log_neg (mul_pos hp₀ (sub_pos.mpr hp₁)); nlinarith [sq_nonneg (p - 1 / 2)]

private lemma runsStartRatio_eq_neg_log_div {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    runsStartRatio p q =
      (-Real.log (p * q)) / (-Real.log (p * q) + -Real.log ((1 - p) * (1 - q))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  rw [runsStartRatio_def,
    show Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) =
      (-Real.log (p * q)) / (-(Real.log (p * (1 - p)) + Real.log (q * (1 - q)))) by
      rw [← neg_div_neg_eq]]
  congr 1
  rw [Real.log_mul hp₀.ne' hq₀.ne', Real.log_mul h1p.ne' h1q.ne',
    Real.log_mul hp₀.ne' h1p.ne', Real.log_mul hq₀.ne' h1q.ne']
  ring

private lemma block_param_symm (K : ℕ) (ε : ℝ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ K) :
    blockStates K ε (K + 1 - k) = blockStates K ε k ∧
      1 - runsStartRatio ((k + 1 : ℝ) / (K + 2 : ℝ)) ((k : ℝ) / (K + 2 : ℝ)) =
        runsStartRatio (((K + 1 - k : ℕ) + 1 : ℝ) / (K + 2 : ℝ))
          ((K + 1 - k : ℕ) / (K + 2 : ℝ)) := by
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hsub_cast : ((K + 1 - k : ℕ) : ℝ) = (K : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hp_cast : (((K + 1 - k : ℕ) + 1 : ℝ) / (K + 2 : ℝ)) = 1 - (k : ℝ) / (K + 2 : ℝ) := by
    rw [hsub_cast]; field_simp [hMpos.ne']; ring
  have hq_cast : ((K + 1 - k : ℕ) / (K + 2 : ℝ)) = 1 - ((k + 1 : ℝ) / (K + 2 : ℝ)) := by
    rw [hsub_cast]; field_simp [hMpos.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [blockStates_def, blockStates_def, minStatesForEps_def, minStatesForEps_def, hp_cast]
    have hK2 : (((K + 2 : ℕ) : ℝ)) = (K : ℝ) + 2 := by push_cast; ring
    rw [hK2]; congr 4; field_simp [hMpos.ne']; ring
  · rw [hp_cast, hq_cast]
    refine runsStartRatio_symm (by positivity)
      (by rw [div_lt_one hMpos]; exact_mod_cast (by omega : k + 1 < K + 2))
      (by have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
      (by rw [div_lt_one hMpos]; exact_mod_cast (by omega : k < K + 2))

private lemma runsStartRatio_pos_of_unit {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) : 0 < runsStartRatio p q := by
  rw [runsStartRatio_def]
  exact div_pos_of_neg_of_neg
    (Real.log_neg (mul_pos hp₀ hq₀) (by nlinarith only [hp₀, hq₀, hp₁, hq₁]))
    (add_neg (neg_log_prod_lt_zero hp₀ hp₁) (neg_log_prod_lt_zero hq₀ hq₁))

private lemma block_grid_unit {K : ℕ} (hK : 2 ≤ K) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < K) :
    0 < (k : ℝ) / ((K : ℝ) + 2) ∧ (k : ℝ) / ((K : ℝ) + 2) < 1 ∧
    0 < (k + 1 : ℝ) / ((K : ℝ) + 2) ∧ (k + 1 : ℝ) / ((K : ℝ) + 2) < 1 ∧
    0 < ((k + 1 : ℕ) : ℝ) / ((K : ℝ) + 2) ∧ ((k + 1 : ℕ) : ℝ) / ((K : ℝ) + 2) < 1 ∧
    0 < (((k + 1 : ℕ) + 1 : ℝ)) / ((K : ℝ) + 2) ∧
      (((k + 1 : ℕ) + 1 : ℝ)) / ((K : ℝ) + 2) < 1 := by
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity, ?_, by positivity, ?_, by positivity, ?_, by positivity, ?_⟩
  · rw [div_lt_one hMpos]; exact_mod_cast (by omega : k < K + 2)
  · rw [div_lt_one hMpos]; exact_mod_cast (by omega : k + 1 < K + 2)
  · rw [div_lt_one hMpos]; exact_mod_cast (by omega : k + 1 < K + 2)
  · rw [div_lt_one hMpos]; exact_mod_cast (by omega : (k + 1) + 1 < K + 2)

private lemma runsStartRatio_block_anti {K : ℕ} (hK : 2 ≤ K) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < K) :
    runsStartRatio (((k + 1 : ℕ) + 1 : ℝ) / (K + 2 : ℝ)) (((k + 1 : ℕ) : ℝ) / (K + 2 : ℝ)) ≤
      runsStartRatio ((k + 1 : ℝ) / (K + 2 : ℝ)) ((k : ℝ) / (K + 2 : ℝ)) := by
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  obtain ⟨hq₁₀, hq₁₁, hp₁₀, hp₁₁, hq₂₀, hq₂₁, hp₂₀, hp₂₁⟩ := block_grid_unit hK hk₁ hk₂
  set M : ℝ := (K : ℝ) + 2
  set p₁ : ℝ := (k + 1 : ℝ) / M; set q₁ : ℝ := (k : ℝ) / M
  set p₂ : ℝ := (((k + 1 : ℕ) + 1 : ℝ)) / M; set q₂ : ℝ := ((k + 1 : ℕ) : ℝ) / M
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁₁; have h1q₁ : 0 < 1 - q₁ := sub_pos.mpr hq₁₁
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂₁; have h1q₂ : 0 < 1 - q₂ := sub_pos.mpr hq₂₁
  set D₁ : ℝ := -Real.log (p₁ * q₁); set A₁ : ℝ := -Real.log ((1 - p₁) * (1 - q₁))
  set D₂ : ℝ := -Real.log (p₂ * q₂); set A₂ : ℝ := -Real.log ((1 - p₂) * (1 - q₂))
  have hD₁ : 0 < D₁ := neg_pos.mpr (Real.log_neg (mul_pos hp₁₀ hq₁₀)
    (by nlinarith only [hp₁₀, hq₁₀, hp₁₁, hq₁₁]))
  have hA₁ : 0 < A₁ := neg_pos.mpr (Real.log_neg (mul_pos h1p₁ h1q₁)
    (by nlinarith only [h1p₁, h1q₁, hp₁₀, hq₁₀]))
  have hD₂ : 0 < D₂ := neg_pos.mpr (Real.log_neg (mul_pos hp₂₀ hq₂₀)
    (by nlinarith only [hp₂₀, hq₂₀, hp₂₁, hq₂₁]))
  have hA₂ : 0 < A₂ := neg_pos.mpr (Real.log_neg (mul_pos h1p₂ h1q₂)
    (by nlinarith only [h1p₂, h1q₂, hp₂₀, hq₂₀]))
  have hq_le : q₁ ≤ q₂ := by
    dsimp [q₁, q₂]; rw [div_le_div_iff₀ hMpos hMpos]; push_cast; nlinarith only [hMpos]
  have hp_le : p₁ ≤ p₂ := by
    dsimp [p₁, p₂]; rw [div_le_div_iff₀ hMpos hMpos]; push_cast; nlinarith only [hMpos]
  have hD_le : D₂ ≤ D₁ := neg_le_neg (Real.log_le_log (mul_pos hp₁₀ hq₁₀)
    (mul_le_mul hp_le hq_le hq₁₀.le hp₂₀.le))
  have hA_le : A₁ ≤ A₂ := neg_le_neg (Real.log_le_log (mul_pos h1p₂ h1q₂)
    (mul_le_mul (by linarith only [hp_le]) (by linarith only [hq_le]) h1q₂.le h1p₁.le))
  rw [runsStartRatio_eq_neg_log_div hp₁₀ hp₁₁ hq₁₀ hq₁₁,
    runsStartRatio_eq_neg_log_div hp₂₀ hp₂₁ hq₂₀ hq₂₁]
  change D₂ / (D₂ + A₂) ≤ D₁ / (D₁ + A₁)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hD_le, hA_le, hD₁, hA₁, hD₂, hA₂]

private lemma runsStartRatio_mul_blockStates_anti {K : ℕ} (hK : 2 ≤ K) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < K) :
    runsStartRatio (((k + 1 : ℕ) + 1 : ℝ) / (K + 2 : ℝ)) (((k + 1 : ℕ) : ℝ) / (K + 2 : ℝ)) *
        ((blockStates K ε (k + 1) : ℝ) - 3) ≤
      runsStartRatio ((k + 1 : ℝ) / (K + 2 : ℝ)) ((k : ℝ) / (K + 2 : ℝ)) *
        ((blockStates K ε k : ℝ) - 3) := by
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hq₁₀, hq₁₁, hp₁₀, hp₁₁, hq₂₀, hq₂₁, hp₂₀, hp₂₁⟩ := block_grid_unit hK hk₁ hk₂
  set M : ℝ := (K : ℝ) + 2
  set p₁ : ℝ := (k + 1 : ℝ) / M; set q₁ : ℝ := (k : ℝ) / M
  set p₂ : ℝ := (((k + 1 : ℕ) + 1 : ℝ)) / M; set q₂ : ℝ := ((k + 1 : ℕ) : ℝ) / M
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁₁; have h1q₁ : 0 < 1 - q₁ := sub_pos.mpr hq₁₁
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂₁; have h1q₂ : 0 < 1 - q₂ := sub_pos.mpr hq₂₁
  have hα_anti := runsStartRatio_block_anti hK hk₁ hk₂
  have hα₂_pos : 0 < runsStartRatio p₂ q₂ := runsStartRatio_pos_of_unit hp₂₀ hp₂₁ hq₂₀ hq₂₁
  by_cases hN_le : blockStates K ε (k + 1) ≤ blockStates K ε k
  · have hN₂_ge3 : 3 ≤ blockStates K ε (k + 1) := by
      rw [blockStates_def, minStatesForEps_def]; omega
    have hsub_le : (blockStates K ε (k + 1) : ℝ) - 3 ≤ (blockStates K ε k : ℝ) - 3 := by
      have : (blockStates K ε (k + 1) : ℝ) ≤ (blockStates K ε k : ℝ) := Nat.cast_le.mpr hN_le
      linarith only [this]
    have hsub₂_nonneg : 0 ≤ (blockStates K ε (k + 1) : ℝ) - 3 := by
      have : (3 : ℝ) ≤ (blockStates K ε (k + 1) : ℝ) := by exact_mod_cast hN₂_ge3
      linarith only [this]
    exact mul_le_mul hα_anti hsub_le hsub₂_nonneg (le_trans hα₂_pos.le hα_anti)
  · push Not at hN_le
    set r : ℕ := K + 1 - k
    have hK2_eq : (((K + 2 : ℕ) : ℝ)) = M := by dsimp [M]; push_cast; ring
    have hq₁_sub : p₁ - 1 / ((K + 2 : ℕ) : ℝ) = q₁ := by
      dsimp [p₁, q₁]; rw [hK2_eq]; field_simp [hMpos.ne']; ring
    set C₁ : ℝ := M * 6 * Real.logb 2 (2 / (ε * q₁ * (1 - p₁)))
    set C₂ : ℝ := M * 6 * Real.logb 2 (2 / (ε * q₂ * (1 - p₂)))
    have hN₁_eq : blockStates K ε k = 3 + Nat.ceil C₁ := by
      rw [blockStates_def, minStatesForEps_def]; dsimp [C₁]; rw [← hq₁_sub, hK2_eq]
    have hN₂_eq : blockStates K ε (k + 1) = 3 + Nat.ceil C₂ := by
      rw [blockStates_def, minStatesForEps_def]; dsimp [C₂, p₂, q₂, M]
      congr 4; push_cast; field_simp [hMpos.ne']; ring
    have hC₁_lt_C₂ : C₁ < C₂ := by
      by_contra hle; push Not at hle; have := Nat.ceil_mono hle; omega
    have hprod_lt : q₂ * (1 - p₂) < q₁ * (1 - p₁) := by
      by_contra hle; push Not at hle
      have h1 : 2 / (ε * q₂ * (1 - p₂)) ≤ 2 / (ε * q₁ * (1 - p₁)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hle, hε₀]
      have h2 := mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le one_lt_two (by positivity) h1) (by positivity : (0 : ℝ) ≤ M * 6)
      linarith only [hC₁_lt_C₂, h2]
    have hr_cast : (r : ℝ) = (K : ℝ) + 1 - (k : ℝ) := by
      dsimp [r]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hr_le_k : r ≤ k := by
      have hprod_id : q₁ * (1 - p₁) - q₂ * (1 - p₂) = ((k : ℝ) - (r : ℝ) + 1) / (M * M) := by
        dsimp [q₁, p₁, q₂, p₂, M]; push_cast; rw [hr_cast]; field_simp [hMpos.ne']; ring
      have hnum_pos : 0 < ((k : ℝ) - (r : ℝ) + 1) / (M * M) := by linarith only [hprod_lt, hprod_id]
      have hlt : (r : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        have := (div_pos_iff_of_pos_right (mul_pos hMpos hMpos)).mp hnum_pos
        push_cast; linarith only [this]
      have : r < k + 1 := by exact_mod_cast hlt
      omega
    have hr_ge2 : 2 ≤ r := by dsimp [r]; omega
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      linarith only [this]
    have h1p₁_eq : 1 - p₁ = (r : ℝ) / M := by
      dsimp [p₁, M]; rw [hr_cast]; field_simp [hMpos.ne']; ring
    have h1p₂_eq : 1 - p₂ = ((r : ℝ) - 1) / M := by
      dsimp [p₂, M]; push_cast; rw [hr_cast]; field_simp [hMpos.ne']; ring
    set D₁ : ℝ := -Real.log (p₁ * q₁); set A₁ : ℝ := -Real.log ((1 - p₁) * (1 - q₁))
    set D₂ : ℝ := -Real.log (p₂ * q₂); set A₂ : ℝ := -Real.log ((1 - p₂) * (1 - q₂))
    have hD₁ : 0 < D₁ := neg_pos.mpr (Real.log_neg (mul_pos hp₁₀ hq₁₀)
      (by nlinarith only [hp₁₀, hq₁₀, hp₁₁, hq₁₁]))
    have hA₁ : 0 < A₁ := neg_pos.mpr (Real.log_neg (mul_pos h1p₁ h1q₁)
      (by nlinarith only [h1p₁, h1q₁, hp₁₀, hq₁₀]))
    have hD₂ : 0 < D₂ := neg_pos.mpr (Real.log_neg (mul_pos hp₂₀ hq₂₀)
      (by nlinarith only [hp₂₀, hq₂₀, hp₂₁, hq₂₁]))
    have hA₂ : 0 < A₂ := neg_pos.mpr (Real.log_neg (mul_pos h1p₂ h1q₂)
      (by nlinarith only [h1p₂, h1q₂, hp₂₀, hq₂₀]))
    have hDA_le : D₁ + A₁ ≤ D₂ + A₂ := by
      dsimp [D₁, A₁, D₂, A₂]
      have hprod_le : p₂ * q₂ * ((1 - p₂) * (1 - q₂)) ≤ p₁ * q₁ * ((1 - p₁) * (1 - q₁)) := by
        have hdiff : p₁ * q₁ * ((1 - p₁) * (1 - q₁)) - p₂ * q₂ * ((1 - p₂) * (1 - q₂)) =
            (2 * ((k : ℝ) - (r : ℝ)) + 2) * ((k + 1 : ℝ) * (r : ℝ)) / (M ^ 4) := by
          dsimp [p₁, q₁, p₂, q₂, M]; push_cast; rw [hr_cast]; field_simp [hMpos.ne']; ring
        have hkr : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_le_k
        have hpos_num : 0 ≤ (2 * ((k : ℝ) - (r : ℝ)) + 2) * ((k + 1 : ℝ) * (r : ℝ)) := by
          have h1 : 0 < 2 * ((k : ℝ) - (r : ℝ)) + 2 := by linarith only [hkr]
          have h2 : 0 < (k + 1 : ℝ) * (r : ℝ) := by positivity
          nlinarith only [h1, h2]
        have : 0 ≤ (2 * ((k : ℝ) - (r : ℝ)) + 2) * ((k + 1 : ℝ) * (r : ℝ)) / (M ^ 4) := by
          positivity
        linarith only [hdiff, this]
      have hlog1 := Real.log_mul (mul_pos hp₁₀ hq₁₀).ne' (mul_pos h1p₁ h1q₁).ne'
      have hlog2 := Real.log_mul (mul_pos hp₂₀ hq₂₀).ne' (mul_pos h1p₂ h1q₂).ne'
      have hle := Real.log_le_log (by positivity) hprod_le
      linarith only [hle, hlog1, hlog2]
    have hD_diff : 2 / ((k : ℝ) + 2) ≤ D₁ - D₂ := by
      have heq : D₁ - D₂ = Real.log (((k : ℝ) + 2) / (k : ℝ)) := by
        dsimp [D₁, D₂]
        rw [sub_neg_eq_add, neg_add_eq_sub,
          ← Real.log_div (mul_pos hp₂₀ hq₂₀).ne' (mul_pos hp₁₀ hq₁₀).ne']
        congr 1; dsimp [p₁, q₁, p₂, q₂, M]; push_cast; field_simp [hMpos.ne', hkpos.ne']; ring
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2) / (k : ℝ))
      have h2 : 1 - (((k : ℝ) + 2) / (k : ℝ))⁻¹ = 2 / ((k : ℝ) + 2) := by
        field_simp [hkpos.ne']; ring
      linarith only [heq, h1, h2]
    have hD₂_ub : D₂ ≤ (2 * (r : ℝ) - 1) / ((k : ℝ) + 1) := by
      have heq : D₂ = Real.log (M / ((k : ℝ) + 1)) + Real.log (M / ((k : ℝ) + 2)) := by
        dsimp [D₂, p₂, q₂, M]
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) hMpos.ne', Real.log_div (by positivity) hMpos.ne',
          Real.log_div hMpos.ne' (by positivity), Real.log_div hMpos.ne' (by positivity)]
        push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; ring
      have h1 : Real.log (M / ((k : ℝ) + 1)) ≤ (r : ℝ) / ((k : ℝ) + 1) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M / ((k : ℝ) + 1))
        have hsub : M / ((k : ℝ) + 1) - 1 = (r : ℝ) / ((k : ℝ) + 1) := by
          dsimp [M]; rw [hr_cast]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
        linarith only [h, hsub]
      have h2 : Real.log (M / ((k : ℝ) + 2)) ≤ ((r : ℝ) - 1) / ((k : ℝ) + 1) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M / ((k : ℝ) + 2))
        have hsub : M / ((k : ℝ) + 2) - 1 = ((r : ℝ) - 1) / ((k : ℝ) + 2) := by
          dsimp [M]; rw [hr_cast]; field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]; ring
        have hdiv : ((r : ℝ) - 1) / ((k : ℝ) + 2) ≤ ((r : ℝ) - 1) / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_left hr1pos.le (by positivity) (by linarith only [hkpos])
        linarith only [h, hsub, hdiv]
      linarith only [heq, h1, h2,
        show (r : ℝ) / ((k : ℝ) + 1) + ((r : ℝ) - 1) / ((k : ℝ) + 1) =
          (2 * (r : ℝ) - 1) / ((k : ℝ) + 1) by ring]
    have hD_ratio : 3 / (2 * (2 * (r : ℝ) - 1)) ≤ (D₁ - D₂) / D₂ := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hr_ge2 hr_le_k)
      have h2r1 : 0 < 2 * (r : ℝ) - 1 := by linarith only [hr1pos]
      rw [div_le_div_iff₀ (by linarith only [hr1pos]) hD₂]
      have h1 : 3 * ((k : ℝ) + 2) ≤ 4 * ((k : ℝ) + 1) := by linarith only [hk2]
      have h2 : 3 * D₂ * ((k : ℝ) + 1) ≤ 3 * (2 * (r : ℝ) - 1) := by
        have := mul_le_mul_of_nonneg_right hD₂_ub (show (0 : ℝ) ≤ 3 * ((k : ℝ) + 1) by positivity)
        have heq : (2 * (r : ℝ) - 1) / ((k : ℝ) + 1) * (3 * ((k : ℝ) + 1)) =
            3 * (2 * (r : ℝ) - 1) := by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
        linarith only [this, heq]
      have h3 : 4 ≤ (D₁ - D₂) * (2 * ((k : ℝ) + 2)) := by
        have := mul_le_mul_of_nonneg_right hD_diff (show (0 : ℝ) ≤ 2 * ((k : ℝ) + 2) by positivity)
        have heq : 2 / ((k : ℝ) + 2) * (2 * ((k : ℝ) + 2)) = 4 := by
          field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]; norm_num
        linarith only [this, heq]
      nlinarith only [h1, h2, h3, hD₂, hkpos, h2r1]
    have hC₁_ge : 18 * M ≤ C₁ := by
      have hlog_split : Real.log (2 / (ε * q₁ * (1 - p₁))) =
          Real.log (2 / ε) + Real.log (M / (k : ℝ)) + Real.log (M / (r : ℝ)) := by
        rw [h1p₁_eq]; dsimp [q₁]
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul hε₀.ne' (by positivity),
          Real.log_div (by positivity) hε₀.ne', Real.log_div hMpos.ne' hkpos.ne',
          Real.log_div hMpos.ne' hrpos.ne', Real.log_div hkpos.ne' hMpos.ne',
          Real.log_div hrpos.ne' hMpos.ne']
        ring
      have hlog_e : 2 * Real.log 2 ≤ Real.log (2 / ε) := by
        have h4 : (4 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε₀]; linarith only [hε₁]
        have h := Real.log_le_log (by norm_num) h4
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at h
        push_cast at h; exact h
      have hlog_k : 0 ≤ Real.log (M / (k : ℝ)) := by
        apply Real.log_nonneg; rw [one_le_div hkpos]; dsimp [M]
        exact_mod_cast (by omega : k ≤ K + 2)
      have hlog_r : Real.log 2 ≤ Real.log (M / (r : ℝ)) := by
        apply Real.log_le_log zero_lt_two; rw [le_div_iff₀ hrpos]
        have : 2 * r ≤ K + 2 := by have : r ≤ k := hr_le_k; dsimp [r] at this ⊢; omega
        dsimp [M]; exact_mod_cast this
      have hsum3 : 3 * Real.log 2 ≤ Real.log (2 / (ε * q₁ * (1 - p₁))) := by
        linarith only [hlog_split, hlog_e, hlog_k, hlog_r]
      dsimp [C₁]; rw [Real.logb]
      rw [show M * 6 * (Real.log (2 / (ε * q₁ * (1 - p₁))) / Real.log 2) =
        (6 * M / Real.log 2) * Real.log (2 / (ε * q₁ * (1 - p₁))) by ring]
      have h1 := mul_le_mul_of_nonneg_left hsum3 (by positivity : (0 : ℝ) ≤ 6 * M / Real.log 2)
      have heq : (6 * M / Real.log 2) * (3 * Real.log 2) = 18 * M := by
        field_simp [log_two_pos.ne']; ring
      linarith only [h1, heq]
    have hC_diff : C₂ + 1 - C₁ ≤ (7 * M / Real.log 2) * Real.log ((r : ℝ) / ((r : ℝ) - 1)) := by
      have hC₂_sub_C₁ : C₂ - C₁ =
          (6 * M / Real.log 2) *
            (Real.log ((r : ℝ) / ((r : ℝ) - 1)) - Real.log (((k : ℝ) + 1) / (k : ℝ))) := by
        dsimp [C₁, C₂]; rw [Real.logb, Real.logb, h1p₁_eq, h1p₂_eq]; dsimp [q₁, q₂]; push_cast
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) hMpos.ne', Real.log_div (by positivity) hMpos.ne',
          Real.log_div (by positivity) hMpos.ne', Real.log_div (by positivity) hMpos.ne',
          Real.log_div hrpos.ne' hr1pos.ne', Real.log_div (by positivity) hkpos.ne']
        field_simp [log_two_pos.ne']; ring
      have hlogk_nonneg : 0 ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        apply Real.log_nonneg; rw [one_le_div hkpos]; linarith only [hkpos]
      have h1_le : 1 ≤ (M / Real.log 2) * Real.log ((r : ℝ) / ((r : ℝ) - 1)) := by
        have h1 := Real.one_sub_inv_le_log_of_pos
          (by positivity : (0 : ℝ) < (r : ℝ) / ((r : ℝ) - 1))
        have h2 : 1 - ((r : ℝ) / ((r : ℝ) - 1))⁻¹ = 1 / (r : ℝ) := by
          field_simp [hrpos.ne', hr1pos.ne']; ring
        have hr_le_M : (r : ℝ) ≤ M := by dsimp [M]; exact_mod_cast (by omega : r ≤ K + 2)
        have h3 : 1 / M ≤ Real.log ((r : ℝ) / ((r : ℝ) - 1)) := by
          have := one_div_le_one_div_of_le hrpos hr_le_M; linarith only [h1, h2, this]
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ M / Real.log 2)
        have heq : (M / Real.log 2) * (1 / M) = 1 / Real.log 2 := by
          field_simp [M, hMpos.ne', log_two_pos.ne']
        have h5 : 1 ≤ 1 / Real.log 2 := by
          rw [le_div_iff₀ log_two_pos]; linarith only [log_two_lt_one]
        linarith only [h4, heq, h5]
      have h6 : C₂ - C₁ ≤ (6 * M / Real.log 2) * Real.log ((r : ℝ) / ((r : ℝ) - 1)) := by
        rw [hC₂_sub_C₁]
        exact mul_le_mul_of_nonneg_left (by linarith only [hlogk_nonneg])
          (by positivity : (0 : ℝ) ≤ 6 * M / Real.log 2)
      linarith only [h6, h1_le,
        show (6 * M / Real.log 2) * Real.log ((r : ℝ) / ((r : ℝ) - 1)) +
          (M / Real.log 2) * Real.log ((r : ℝ) / ((r : ℝ) - 1)) =
          (7 * M / Real.log 2) * Real.log ((r : ℝ) / ((r : ℝ) - 1)) by ring]
    have hcompare : C₂ + 1 - C₁ ≤ (27 * M) / (2 * (r : ℝ) - 1) := by
      by_cases hr2 : r = 2
      · rw [hr2] at hC_diff ⊢
        have h2r : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
        have h7 : (7 * M / Real.log 2) * Real.log (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) =
            7 * M := by rw [h2r]; field_simp [log_two_pos.ne']
        have h9 : (27 * M) / (2 * ((2 : ℕ) : ℝ) - 1) = 9 * M := by push_cast; ring
        linarith only [hC_diff, h7, h9, hMpos]
      · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
        have hlog_ub : Real.log ((r : ℝ) / ((r : ℝ) - 1)) ≤ 1 / ((r : ℝ) - 1) := by
          have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (r : ℝ) / ((r : ℝ) - 1))
          have hsub : (r : ℝ) / ((r : ℝ) - 1) - 1 = 1 / ((r : ℝ) - 1) := by
            field_simp [hr1pos.ne']; ring
          linarith only [h, hsub]
        have h2r1_sub : 0 < 2 * ((r : ℝ) - 1) := by linarith only [hr1pos]
        have h2r1 : 0 < 2 * (r : ℝ) - 1 := by linarith only [hr1pos]
        have hM_r : 0 < M * ((r : ℝ) - 1) := mul_pos hMpos hr1pos
        have h1 : (7 * M / Real.log 2) * Real.log ((r : ℝ) / ((r : ℝ) - 1)) ≤
            (21 * M) / (2 * ((r : ℝ) - 1)) := by
          have hmul := mul_le_mul_of_nonneg_left hlog_ub
            (by positivity : (0 : ℝ) ≤ 7 * M / Real.log 2)
          have h23 := two_thirds_lt_log_two
          have hdiv : (7 * M / Real.log 2) * (1 / ((r : ℝ) - 1)) ≤
              (21 * M) / (2 * ((r : ℝ) - 1)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos log_two_pos hr1pos) h2r1_sub]
            nlinarith only [h23, hM_r]
          linarith only [hmul, hdiv]
        have h2 : (21 * M) / (2 * ((r : ℝ) - 1)) ≤ (27 * M) / (2 * (r : ℝ) - 1) := by
          rw [div_le_div_iff₀ h2r1_sub h2r1]; nlinarith only [hr3, hMpos]
        linarith only [hC_diff, h1, h2]
    have hα_ratio : D₁ / D₂ ≤ runsStartRatio p₁ q₁ / runsStartRatio p₂ q₂ := by
      rw [runsStartRatio_eq_neg_log_div hp₁₀ hp₁₁ hq₁₀ hq₁₁,
        runsStartRatio_eq_neg_log_div hp₂₀ hp₂₁ hq₂₀ hq₂₁]
      change D₁ / D₂ ≤ (D₁ / (D₁ + A₁)) / (D₂ / (D₂ + A₂))
      rw [div_div_div_eq, div_le_div_iff₀ hD₂ (mul_pos (add_pos hD₁ hA₁) hD₂)]
      have hD₁D₂ : 0 < D₁ * D₂ := mul_pos hD₁ hD₂
      nlinarith only [hDA_le, hD₁D₂]
    have hC₁_nonneg : 0 ≤ C₁ := le_trans (by positivity) hC₁_ge
    have hC₂_nonneg : 0 ≤ C₂ := le_trans hC₁_nonneg hC₁_lt_C₂.le
    have hC₂_step : runsStartRatio p₂ q₂ * (C₂ + 1) ≤ runsStartRatio p₁ q₁ * C₁ := by
      have h1 : C₂ + 1 - C₁ ≤ ((D₁ - D₂) / D₂) * C₁ := by
        have hmul := (mul_le_mul_of_nonneg_right hD_ratio
          (by positivity : (0 : ℝ) ≤ 18 * M)).trans
          (mul_le_mul_of_nonneg_left hC₁_ge
            (le_trans (div_nonneg (by norm_num) (by linarith only [hr1pos])) hD_ratio))
        have heq : (3 / (2 * (2 * (r : ℝ) - 1))) * (18 * M) = (27 * M) / (2 * (r : ℝ) - 1) := by
          field_simp [show 2 * (r : ℝ) - 1 ≠ 0 by linarith only [hr1pos]]; ring
        linarith only [hcompare, hmul, heq]
      have h2 : C₂ + 1 ≤ (D₁ / D₂) * C₁ := by
        have : ((D₁ - D₂) / D₂) * C₁ + C₁ = (D₁ / D₂) * C₁ := by field_simp [hD₂.ne']; ring
        linarith only [h1, this]
      have h3 := h2.trans (mul_le_mul_of_nonneg_right hα_ratio hC₁_nonneg)
      have h4 := mul_le_mul_of_nonneg_left h3 hα₂_pos.le
      have heq : runsStartRatio p₂ q₂ * ((runsStartRatio p₁ q₁ / runsStartRatio p₂ q₂) * C₁) =
          runsStartRatio p₁ q₁ * C₁ := by field_simp [hα₂_pos.ne']
      linarith only [h4, heq]
    have hN₂_ub : (blockStates K ε (k + 1) : ℝ) - 3 ≤ C₂ + 1 := by
      rw [hN₂_eq, Nat.cast_add, Nat.cast_ofNat]; linarith only [Nat.ceil_lt_add_one hC₂_nonneg]
    have hN₁_lb : C₁ ≤ (blockStates K ε k : ℝ) - 3 := by
      rw [hN₁_eq, Nat.cast_add, Nat.cast_ofNat]; linarith only [Nat.le_ceil C₁]
    calc runsStartRatio p₂ q₂ * ((blockStates K ε (k + 1) : ℝ) - 3)
        ≤ runsStartRatio p₂ q₂ * (C₂ + 1) := mul_le_mul_of_nonneg_left hN₂_ub hα₂_pos.le
      _ ≤ runsStartRatio p₁ q₁ * C₁ := hC₂_step
      _ ≤ runsStartRatio p₁ q₁ * ((blockStates K ε k : ℝ) - 3) :=
          mul_le_mul_of_nonneg_left hN₁_lb (lt_of_lt_of_le hα₂_pos hα_anti).le

/-- **Monotonicity of mini-chain initial states (`line 509`)**:
for $K \ge 2$, $0 < \varepsilon < 1/2$, and $1 \le k < K$, $s_{k+1} \le s_k$. -/
theorem blockStart_antitone {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < K) :
    blockStart K ε (k + 1) ≤ blockStart K ε k := by
  rw [blockStart_def, blockStart_def]
  have hle := runsStartRatio_mul_blockStates_anti hK hε₀ hε₁ hk₁ hk₂
  have hrnd : round (runsStartRatio (((k + 1 : ℕ) + 1 : ℝ) / (K + 2 : ℝ))
      (((k + 1 : ℕ) : ℝ) / (K + 2 : ℝ)) * ((blockStates K ε (k + 1) : ℝ) - 3)) ≤
      round (runsStartRatio ((k + 1 : ℝ) / (K + 2 : ℝ)) ((k : ℝ) / (K + 2 : ℝ)) *
        ((blockStates K ε k : ℝ) - 3)) := by
    rw [round_eq, round_eq]; exact Int.floor_mono (by linarith only [hle])
  omega

/-- **Monotonicity of mini-chain right-run lengths (`line 509`)**:
for $K \ge 2$, $0 < \varepsilon < 1/2$, and $1 \le k < K$,
$N_k - s_k \le N_{k+1} - s_{k+1}$. -/
theorem blockRightRun_mono {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < K) :
    blockStates K ε k - blockStart K ε k ≤
      blockStates K ε (k + 1) - blockStart K ε (k + 1) := by
  have hsym1 := block_param_symm K ε hk₁ hk₂.le
  have hsym2 := block_param_symm K ε (by omega : 1 ≤ k + 1) hk₂
  have hanti := runsStartRatio_mul_blockStates_anti hK hε₀ hε₁ (by omega : 1 ≤ K - k)
    (by omega : K - k < K)
  have hidx1 : (K - k) + 1 = K + 1 - k := by omega
  have hidx2 : K - k = K + 1 - (k + 1) := by omega
  rw [hidx1, hidx2] at hanti
  obtain ⟨hq₁₀, hq₁₁, hp₁₀, hp₁₁, hq₂₀, hq₂₁, hp₂₀, hp₂₁⟩ := block_grid_unit hK hk₁ hk₂
  set x₁ : ℝ := runsStartRatio ((k + 1 : ℝ) / (K + 2 : ℝ)) ((k : ℝ) / (K + 2 : ℝ)) *
    ((blockStates K ε k : ℝ) - 3)
  set x₂ : ℝ := runsStartRatio (((k + 1 : ℕ) + 1 : ℝ) / (K + 2 : ℝ))
    (((k + 1 : ℕ) : ℝ) / (K + 2 : ℝ)) * ((blockStates K ε (k + 1) : ℝ) - 3)
  set y₁ : ℝ := (1 - runsStartRatio ((k + 1 : ℝ) / (K + 2 : ℝ)) ((k : ℝ) / (K + 2 : ℝ))) *
    ((blockStates K ε k : ℝ) - 3)
  set y₂ : ℝ := (1 - runsStartRatio (((k + 1 : ℕ) + 1 : ℝ) / (K + 2 : ℝ))
    (((k + 1 : ℕ) : ℝ) / (K + 2 : ℝ))) * ((blockStates K ε (k + 1) : ℝ) - 3)
  have hy_le : y₁ ≤ y₂ := by
    dsimp [y₁, y₂]; rw [hsym1.2, ← hsym1.1, hsym2.2, ← hsym2.1]; exact hanti
  have hN₁_ge3 : 3 ≤ blockStates K ε k := by rw [blockStates_def, minStatesForEps_def]; omega
  have hN₂_ge3 : 3 ≤ blockStates K ε (k + 1) := by
    rw [blockStates_def, minStatesForEps_def]; omega
  have hx₁_nonneg : 0 ≤ x₁ := mul_nonneg (runsStartRatio_pos_of_unit hp₁₀ hp₁₁ hq₁₀ hq₁₁).le
    (by have : (3 : ℝ) ≤ (blockStates K ε k : ℝ) := by exact_mod_cast hN₁_ge3
        linarith only [this])
  have hx₂_nonneg : 0 ≤ x₂ := mul_nonneg (runsStartRatio_pos_of_unit hp₂₀ hp₂₁ hq₂₀ hq₂₁).le
    (by have : (3 : ℝ) ≤ (blockStates K ε (k + 1) : ℝ) := by exact_mod_cast hN₂_ge3
        linarith only [this])
  have hfl_le : ⌊-y₂ + 1 / 2⌋ ≤ ⌊-y₁ + 1 / 2⌋ := Int.floor_mono (by linarith only [hy_le])
  set m₁ : ℤ := (blockStates K ε k : ℤ) - 3; set m₂ : ℤ := (blockStates K ε (k + 1) : ℤ) - 3
  have heq₁ : ⌊x₁ + 1 / 2⌋ = m₁ + ⌊-y₁ + 1 / 2⌋ := by
    rw [show x₁ + 1 / 2 = (m₁ : ℝ) + (-y₁ + 1 / 2) by dsimp [m₁, x₁, y₁]; push_cast; ring,
      Int.floor_intCast_add]
  have heq₂ : ⌊x₂ + 1 / 2⌋ = m₂ + ⌊-y₂ + 1 / 2⌋ := by
    rw [show x₂ + 1 / 2 = (m₂ : ℝ) + (-y₂ + 1 / 2) by dsimp [m₂, x₂, y₂]; push_cast; ring,
      Int.floor_intCast_add]
  dsimp [m₁, m₂] at heq₁ heq₂
  have hrnd₁_nonneg : 0 ≤ round x₁ := by
    rw [round_eq, Int.le_floor]; push_cast; linarith only [hx₁_nonneg]
  have hrnd₂_nonneg : 0 ≤ round x₂ := by
    rw [round_eq, Int.le_floor]; push_cast; linarith only [hx₂_nonneg]
  rw [blockStart_def, blockStart_def]
  change blockStates K ε k - (2 + Int.toNat (round x₁)) ≤
    blockStates K ε (k + 1) - (2 + Int.toNat (round x₂))
  have hrnd₁_eq : round x₁ = ⌊x₁ + 1 / 2⌋ := round_eq x₁
  have hrnd₂_eq : round x₂ = ⌊x₂ + 1 / 2⌋ := round_eq x₂
  omega

/-! ### 2. Total State Count Upper Bound (`eq:Ssum`, Appendix B, lines 648–655) -/

private lemma factorial_ge_pow_div_exp (K : ℕ) :
    ((K : ℝ) / Real.exp 1) ^ K ≤ (K.factorial : ℝ) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hnpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
    by_cases hn0 : n = 0
    · subst hn0
      simp only [zero_add, Nat.cast_one, one_div, pow_zero, one_mul, Nat.factorial_zero, mul_one]
      exact inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
    · have hnpos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hpow_le : (((n : ℝ) + 1) / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (1 / (n : ℝ))]) n
        rw [← Real.exp_nat_mul, mul_one_div_cancel hnpos'.ne'] at h2
        rwa [show ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) by field_simp [hnpos'.ne']]
      have hstep : (((n : ℝ) + 1) / Real.exp 1) ^ n ≤ Real.exp 1 * (n.factorial : ℝ) := by
        rw [show (((n : ℝ) + 1) / Real.exp 1) ^ n =
          (((n : ℝ) + 1) / (n : ℝ)) ^ n * ((n : ℝ) / Real.exp 1) ^ n by
          rw [← mul_pow]; congr 1; field_simp [hnpos'.ne', hexp1.ne']]
        exact mul_le_mul hpow_le ih (by positivity) hexp1.le
      have hmul := mul_le_mul_of_nonneg_right hstep (div_nonneg hn1pos.le hexp1.le)
      have heq_l : (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ n * (((n + 1 : ℕ) : ℝ) / Real.exp 1) =
          (((n : ℝ) + 1) / Real.exp 1) ^ n * (((n : ℝ) + 1) / Real.exp 1) := by
        push_cast; rfl
      have heq_r : Real.exp 1 * (n.factorial : ℝ) * (((n : ℝ) + 1) / Real.exp 1) =
          ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        push_cast; field_simp [hexp1.ne']
      linarith only [hmul, heq_l, heq_r]

private lemma sum_log_ge_mul_log_sub (K : ℕ) (hK : 1 ≤ K) :
    (K : ℝ) * (Real.log (K : ℝ) - 1) ≤ ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) := by
  have hprod_eq : (∏ k ∈ Finset.Icc 1 K, (k : ℝ)) = (K.factorial : ℝ) := by
    induction K with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.prod_insert (by simp), ih (by omega), Nat.factorial_succ, Nat.cast_mul]
  rw [show ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) = Real.log (K.factorial : ℝ) by
    rw [← hprod_eq, Real.log_prod]
    intro k hk; exact (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)).ne']
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le := Real.log_le_log (by positivity : 0 < ((K : ℝ) / Real.exp 1) ^ K)
    (factorial_ge_pow_div_exp K)
  rwa [Real.log_pow, Real.log_div hKpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_le

/-- **Total state count upper bound (`eq:Ssum`, Appendix B, lines 648–655)**:
for $K \ge 2$ and $0 < \varepsilon < 1/2$,
$$\sum_{k=1}^K N_k \le 6 (K + 2)^2 \log_2\left(\frac{2 e^2}{\varepsilon}\right).$$ -/
theorem sum_blockStates_le {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (∑ k ∈ Finset.Icc 1 K, (blockStates K ε k : ℝ)) ≤
      6 * ((K : ℝ) + 2) ^ 2 * Real.logb 2 (2 * Real.exp 2 / ε) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  set M : ℝ := (K : ℝ) + 2
  have hM_eq : M = (K : ℝ) + 2 := rfl
  have hterm_le : ∀ k ∈ Finset.Icc 1 K,
      (blockStates K ε k : ℝ) ≤
        4 + 6 * M * Real.logb 2 (2 / (ε * ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M))) := by
    intro k hk; obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpos : (0 : ℝ) < ((K + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [blockStates_def, minStatesForEps_def, Nat.cast_add, Nat.cast_ofNat,
      show (((K + 2 : ℕ) : ℝ)) = M by dsimp [M]; push_cast; ring]
    have harg_eq : 2 / (ε * ((k + 1 : ℝ) / M - 1 / M) * (1 - (k + 1 : ℝ) / M)) =
        2 / (ε * ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M)) := by
      have : ((K + 1 - k : ℕ) : ℝ) = (K : ℝ) + 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [this]; dsimp [M]; field_simp [hMpos.ne', hkpos.ne']; ring
    rw [harg_eq]
    have hk_le1 : (k : ℝ) / M ≤ 1 := by
      rw [div_le_one hMpos]; dsimp [M]; exact_mod_cast (by omega : k ≤ K + 2)
    have hr_le1 : ((K + 1 - k : ℕ) : ℝ) / M ≤ 1 := by
      rw [div_le_one hMpos]; dsimp [M]; exact_mod_cast (by omega : K + 1 - k ≤ K + 2)
    have hprod_le1 : ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M) ≤ 1 := by
      nlinarith only [hk_le1, hr_le1, show (0 : ℝ) ≤ (k : ℝ) / M by positivity]
    have harg_ge4 : 4 ≤ 2 / (ε * ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hε₀, hε₁, hprod_le1]
    have hlog_pos := Real.logb_nonneg one_lt_two (by linarith only [harg_ge4])
    have hceil := Nat.ceil_lt_add_one (by positivity :
      0 ≤ M * 6 * Real.logb 2 (2 / (ε * ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M))))
    linarith only [hceil, show M * 6 = 6 * M by ring]
  have hsum1 : (∑ k ∈ Finset.Icc 1 K, (blockStates K ε k : ℝ)) ≤
      4 * (K : ℝ) + 6 * M * ∑ k ∈ Finset.Icc 1 K,
        Real.logb 2 (2 / (ε * ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M))) := by
    calc (∑ k ∈ Finset.Icc 1 K, (blockStates K ε k : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 K,
            (4 + 6 * M * Real.logb 2 (2 / (ε * ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M)))) :=
          Finset.sum_le_sum hterm_le
      _ = 4 * (K : ℝ) + 6 * M * ∑ k ∈ Finset.Icc 1 K,
            Real.logb 2 (2 / (ε * ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [Nat.card_Icc]; ring
  have hlog_sum : (∑ k ∈ Finset.Icc 1 K,
      Real.logb 2 (2 / (ε * ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M)))) =
      (K : ℝ) * Real.logb 2 (2 / ε) + 2 * ∑ k ∈ Finset.Icc 1 K, Real.logb 2 (M / (k : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Icc 1 K,
        Real.logb 2 (2 / (ε * ((k : ℝ) / M) * (((K + 1 - k : ℕ) : ℝ) / M))) =
          Real.logb 2 (2 / ε) + Real.logb 2 (M / (k : ℝ)) +
            Real.logb 2 (M / ((K + 1 - k : ℕ) : ℝ)) := by
      intro k hk; obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrpos : (0 : ℝ) < ((K + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.logb, Real.logb, Real.logb, Real.logb,
        Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul hε₀.ne' (by positivity), Real.log_div (by positivity) hε₀.ne',
        Real.log_div hMpos.ne' hkpos.ne', Real.log_div hMpos.ne' hrpos.ne',
        Real.log_div hkpos.ne' hMpos.ne', Real.log_div hrpos.ne' hMpos.ne']
      field_simp [log_two_pos.ne']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hrev : (∑ k ∈ Finset.Icc 1 K, Real.logb 2 (M / ((K + 1 - k : ℕ) : ℝ))) =
        ∑ k ∈ Finset.Icc 1 K, Real.logb 2 (M / (k : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ K + 1 - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk; obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab; obtain ⟨_, ha₂⟩ := Finset.mem_Icc.mp ha
        obtain ⟨_, hb₂⟩ := Finset.mem_Icc.mp hb; omega
      · intro b hb; obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
        exact ⟨K + 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hrev]; simp [Nat.card_Icc]; ring
  have hsum_mk : ∑ k ∈ Finset.Icc 1 K, Real.logb 2 (M / (k : ℝ)) ≤ ((K : ℝ) + 2) / Real.log 2 := by
    have hsplit : ∑ k ∈ Finset.Icc 1 K, Real.logb 2 (M / (k : ℝ)) =
        ((K : ℝ) * Real.log M - ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ)) / Real.log 2 := by
      have h1 : ∀ k ∈ Finset.Icc 1 K,
          Real.logb 2 (M / (k : ℝ)) = (Real.log M - Real.log (k : ℝ)) / Real.log 2 := by
        intro k hk; obtain ⟨hk₁, _⟩ := Finset.mem_Icc.mp hk
        rw [Real.logb, Real.log_div hMpos.ne' (Nat.cast_pos.mpr (by omega)).ne']
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_sub_distrib]; simp [Nat.card_Icc]
    rw [hsplit, div_le_div_iff₀ log_two_pos log_two_pos]
    have hfact := sum_log_ge_mul_log_sub K (by omega)
    have hlog_MK : Real.log M - Real.log (K : ℝ) ≤ 2 / (K : ℝ) := by
      rw [← Real.log_div hMpos.ne' hKpos.ne']
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M / (K : ℝ))
      have h2 : M / (K : ℝ) - 1 = 2 / (K : ℝ) := by dsimp [M]; field_simp [hKpos.ne']; ring
      linarith only [h1, h2]
    have hmul_MK : (K : ℝ) * (Real.log M - Real.log (K : ℝ)) ≤ 2 := by
      have h := mul_le_mul_of_nonneg_left hlog_MK hKpos.le
      linarith only [h, mul_div_cancel₀ (2 : ℝ) hKpos.ne']
    nlinarith only [hfact, hmul_MK, log_two_pos, log_two_lt_one,
      show (K : ℝ) * (Real.log (K : ℝ) - 1) = (K : ℝ) * Real.log (K : ℝ) - (K : ℝ) by ring,
      show ((K : ℝ) + 2) * Real.log 2 = (K : ℝ) * Real.log 2 + 2 * Real.log 2 by ring,
      show (K : ℝ) * (Real.log M - Real.log (K : ℝ)) =
        (K : ℝ) * Real.log M - (K : ℝ) * Real.log (K : ℝ) by ring]
  have hlog_exp2 : Real.logb 2 (2 * Real.exp 2 / ε) = Real.logb 2 (2 / ε) + 2 / Real.log 2 := by
    rw [Real.logb, Real.logb, Real.log_div (by positivity) hε₀.ne',
      Real.log_mul zero_lt_two.ne' (Real.exp_pos 2).ne', Real.log_exp,
      Real.log_div zero_lt_two.ne' hε₀.ne']
    field_simp [log_two_pos.ne']; ring
  have h4K_le : 4 * (K : ℝ) ≤ 12 * M * Real.logb 2 (2 / ε) := by
    have h4 : (4 : ℝ) < 2 / ε := by rw [lt_div_iff₀ hε₀]; linarith only [hε₁]
    have h2 : 2 < Real.logb 2 (2 / ε) := by
      conv_lhs => rw [show (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) by
        rw [Real.logb_rpow zero_lt_two (by norm_num)]]
      exact Real.logb_lt_logb one_lt_two (by positivity) (by norm_num at h4 ⊢; exact h4)
    have h1 : 4 * (K : ℝ) ≤ 24 * M := by linarith only [hKpos, hM_eq]
    have h2' := mul_le_mul_of_nonneg_left h2.le (by positivity : (0 : ℝ) ≤ 12 * M)
    linarith only [h1, h2']
  calc (∑ k ∈ Finset.Icc 1 K, (blockStates K ε k : ℝ))
      ≤ 4 * (K : ℝ) + 6 * M * ((K : ℝ) * Real.logb 2 (2 / ε) +
          2 * ∑ k ∈ Finset.Icc 1 K, Real.logb 2 (M / (k : ℝ))) := by
        rw [hlog_sum] at hsum1; exact hsum1
    _ ≤ 4 * (K : ℝ) + 6 * M * ((K : ℝ) * Real.logb 2 (2 / ε) + 2 * (M / Real.log 2)) := by gcongr
    _ ≤ 12 * M * Real.logb 2 (2 / ε) + 6 * M * ((K : ℝ) * Real.logb 2 (2 / ε) +
          2 * (M / Real.log 2)) := add_le_add_left h4K_le _
    _ = 6 * ((K : ℝ) + 2) ^ 2 * Real.logb 2 (2 * Real.exp 2 / ε) := by
        rw [hlog_exp2, ← hM_eq]; ring

end Papers.arxiv_2206_09390
