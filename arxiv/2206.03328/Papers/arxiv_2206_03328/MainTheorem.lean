module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v1),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.MarkovConcentration

/-!
# Main Concentration Theorem for Coupled Two-Timescale Markov SA (Lemma 2 & Theorem 1)

Establishes Lipschitz continuity of the parametric fixed-point map `λ ↦ x^*(λ)` (Lemma 2),
deterministic tracking of `z_n` to `x^*(λ_n)` (`\label{det_conc}`), and the main finite-time
concentration bounds for both fast-timescale tracking `‖x_n - x^*(λ_n)‖` and slow-timescale root
convergence `|λ_n - β|` (Theorem 1, `\label{shaan_th}`, parts (a) and (b)).

## Main declarations

* `Papers.«arxiv-2206.03328».CoupledMarkovSA.norm_xStar_sub_le`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.norm_xStar_slowIter_succ_sub_le`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.norm_xStar_sub_le_of_unit_shift`: Lemma 2
  (`main.tex:308-329`), Lipschitz continuity of `x^*(·)`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.norm_detIter_sub_xStar_le`: deterministic tracking
  bound `\label{det_conc}` (`main.tex:331-373`).
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.fastTrackingEvent`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.slowTrackingEvent`: fast- and slow-timescale
  concentration events for Theorem 1(a)–(b).
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.shaan_th_of_threshold_bound`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.shaan_th`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.shaan_th_part_a`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.shaan_th_part_b`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.shaan_th_of_memLp_init`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.shaan_th_of_const_init`: Theorem 1
  (`\label{shaan_th}`, `\label{inequality_a}`, `\label{inequality_b}`, `main.tex:226-249`).

## Source correspondence

* `main.tex` (`arXiv:2206.03328v1`):
  * Section 3, Theorem 1 (`\label{shaan_th}`, lines 226–249).
  * Section 4.1, Lemma 2 and deterministic tracking (`\label{det_conc}`, lines 303–375).
  * Section 4.2, slow-timescale concentration proof (lines 376–428).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Papers.arxiv_2206_03328

namespace CoupledMarkovSA

section MainTheorem

variable {Ω ι S : Type*} [mΩ : MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

/-- **Lemma 2 (`main.tex:308-329`, general parameter form)**: Lipschitz continuity of the
parametric stationary fixed point `λ ↦ x^*(λ)` with constant `L_x = L_λ / (1 - α)`. -/
theorem norm_xStar_sub_le (lam₁ lam₂ : ℝ) :
    ‖sys.xStar lam₁ - sys.xStar lam₂‖ ≤ (sys.L_lam / (1 - sys.α)) * |lam₁ - lam₂| :=
  norm_fixedPoint_sub_le sys.F sys.stationary sys.xStar sys.hα_lt
    sys.stationary_nonneg sys.sum_stationary sys.hF_contr sys.hF_fp sys.hF_lip_lam lam₁ lam₂

/-- **Lemma 2 (`main.tex:308-310`, slow-iterate step form)**:
`‖x^*(λ_{n+1}) - x^*(λ_n)‖ ≤ (L_λ / (1 - α)) |λ_{n+1} - λ_n|`. -/
theorem norm_xStar_slowIter_succ_sub_le (n : ℕ) (ω : Ω) :
    ‖sys.xStar (sys.slowIter (n + 1) ω) - sys.xStar (sys.slowIter n ω)‖ ≤
      (sys.L_lam / (1 - sys.α)) * |sys.slowIter (n + 1) ω - sys.slowIter n ω| :=
  sys.norm_xStar_sub_le _ _

/-- **Lemma 2 (`main.tex:312-329`, affine shift specialization)**: when
`F(x, i, λ₁) - F(x, i, λ₂) = (λ₂ - λ₁) • e_i` (as in SSP Q-learning), the fixed-point Lipschitz
constant refines to `‖∑_i π_w(i) • e_i‖ / (1 - α)` for any reference vector `w`. -/
theorem norm_xStar_sub_le_of_unit_shift (e : S → WeightedSupFun ι v)
    (he : ∀ x i lam₁ lam₂, sys.F x i lam₁ - sys.F x i lam₂ = (lam₂ - lam₁) • e i)
    (w : WeightedSupFun ι v) (lam₁ lam₂ : ℝ) :
    ‖sys.xStar lam₁ - sys.xStar lam₂‖ ≤
      (‖∑ i : S, sys.stationary w i • e i‖ / (1 - sys.α)) * |lam₁ - lam₂| := by
  have h1α : 0 < 1 - sys.α := sub_pos.mpr sys.hα_lt
  have hsplit : sys.xStar lam₁ - sys.xStar lam₂ =
      (∑ i : S, sys.stationary w i •
        (sys.F (sys.xStar lam₁) i lam₂ - sys.F (sys.xStar lam₂) i lam₂)) +
      (lam₂ - lam₁) • ∑ i : S, sys.stationary w i • e i := by
    have h1 := sys.hF_fp w lam₁
    have h2 := sys.hF_fp w lam₂
    change (∑ i : S, sys.stationary w i • sys.F (sys.xStar lam₁) i lam₁) = sys.xStar lam₁ at h1
    change (∑ i : S, sys.stationary w i • sys.F (sys.xStar lam₂) i lam₂) = sys.xStar lam₂ at h2
    nth_rw 1 [← h1, ← h2]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := he (sys.xStar lam₁) i lam₁ lam₂
    rw [smul_comm (lam₂ - lam₁) (sys.stationary w i) (e i), ← hi]
    module
  have hcontr :
      ‖∑ i : S, sys.stationary w i •
          (sys.F (sys.xStar lam₁) i lam₂ - sys.F (sys.xStar lam₂) i lam₂)‖ ≤
        sys.α * ‖sys.xStar lam₁ - sys.xStar lam₂‖ :=
    sys.hF_contr (sys.xStar lam₁) (sys.xStar lam₂) w lam₂
  have hshift :
      ‖(lam₂ - lam₁) • ∑ i : S, sys.stationary w i • e i‖ =
        ‖∑ i : S, sys.stationary w i • e i‖ * |lam₁ - lam₂| := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, mul_comm]
  have hle : ‖sys.xStar lam₁ - sys.xStar lam₂‖ ≤
      sys.α * ‖sys.xStar lam₁ - sys.xStar lam₂‖ +
        ‖∑ i : S, sys.stationary w i • e i‖ * |lam₁ - lam₂| := by
    calc ‖sys.xStar lam₁ - sys.xStar lam₂‖
        = ‖(∑ i : S, sys.stationary w i •
              (sys.F (sys.xStar lam₁) i lam₂ - sys.F (sys.xStar lam₂) i lam₂)) +
            (lam₂ - lam₁) • ∑ i : S, sys.stationary w i • e i‖ := by rw [hsplit]
      _ ≤ ‖∑ i : S, sys.stationary w i •
              (sys.F (sys.xStar lam₁) i lam₂ - sys.F (sys.xStar lam₂) i lam₂)‖ +
            ‖(lam₂ - lam₁) • ∑ i : S, sys.stationary w i • e i‖ := norm_add_le _ _
      _ ≤ sys.α * ‖sys.xStar lam₁ - sys.xStar lam₂‖ +
            ‖∑ i : S, sys.stationary w i • e i‖ * |lam₁ - lam₂| := by
          rw [hshift]
          exact add_le_add hcontr le_rfl
  rw [div_mul_eq_mul_div, le_div_iff₀' h1α]
  linarith

private lemma norm_sub_xStar_slowIter_le {R : ℝ} {k : ℕ} (hk1 : 1 ≤ k) {ω : Ω}
    (hxk : ‖sys.fastIter k ω‖ ≤ R) :
    ‖sys.fastIter k ω - sys.xStar (sys.slowIter k ω)‖ ≤
      R + ‖sys.xStar 0‖ + (sys.L_lam / (1 - sys.α)) * sys.g := by
  have h1α : 0 < 1 - sys.α := sub_pos.mpr sys.hα_lt
  have hlam_abs : |sys.slowIter k ω| ≤ sys.g := sys.abs_slowIter_le_of_pos hk1 ω
  have hxstar_bd : ‖sys.xStar (sys.slowIter k ω)‖ ≤
      ‖sys.xStar 0‖ + (sys.L_lam / (1 - sys.α)) * sys.g := by
    calc ‖sys.xStar (sys.slowIter k ω)‖
        = ‖(sys.xStar (sys.slowIter k ω) - sys.xStar 0) + sys.xStar 0‖ := by congr 1; abel
      _ ≤ ‖sys.xStar (sys.slowIter k ω) - sys.xStar 0‖ + ‖sys.xStar 0‖ := norm_add_le _ _
      _ ≤ (sys.L_lam / (1 - sys.α)) * |sys.slowIter k ω - 0| + ‖sys.xStar 0‖ :=
          add_le_add (sys.norm_xStar_sub_le _ _) le_rfl
      _ ≤ (sys.L_lam / (1 - sys.α)) * sys.g + ‖sys.xStar 0‖ := by
          rw [sub_zero]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hlam_abs (div_nonneg sys.hL_lam h1α.le)) le_rfl
      _ = ‖sys.xStar 0‖ + (sys.L_lam / (1 - sys.α)) * sys.g := add_comm _ _
  calc ‖sys.fastIter k ω - sys.xStar (sys.slowIter k ω)‖
      ≤ ‖sys.fastIter k ω‖ + ‖sys.xStar (sys.slowIter k ω)‖ := norm_sub_le _ _
    _ ≤ R + (‖sys.xStar 0‖ + (sys.L_lam / (1 - sys.α)) * sys.g) := add_le_add hxk hxstar_bd
    _ = R + ‖sys.xStar 0‖ + (sys.L_lam / (1 - sys.α)) * sys.g := by ring

/-- **Deterministic tracking bound (`\label{det_conc}`, `main.tex:331-373`)**: on any sample path
where `‖fastIter k ω‖ ≤ R` for all `k ∈ Finset.Icc n₀ m` (`n₀ ≥ N`, `m ≥ n₀`), the deterministic
comparison sequence `detIter n₀ m ω` tracks `xStar (slowIter m ω)` up to exponentially damped
initial error plus `O(a(n₀) + ε̄(n₀))`. -/
theorem norm_detIter_sub_xStar_le {R : ℝ} (hR : 0 ≤ R)
    {n₀ m : ℕ} (hn₀N : sys.threshold ≤ n₀) (hn₀m : n₀ ≤ m) {ω : Ω}
    (hx_bd : ∀ k ∈ Finset.Icc n₀ m, ‖sys.fastIter k ω‖ ≤ R) :
    let M_diff := R + ‖sys.xStar 0‖ + (sys.L_lam / (1 - sys.α)) * sys.g
    let c₁_shift := (1 - sys.α) ^ 2 * M_diff
    let c₃_fast := (sys.L_lam / (1 - sys.α)) * (|sys.f 0| + sys.L₄ * R)
    ‖sys.detIter n₀ m ω - sys.xStar (sys.slowIter m ω)‖ ≤
      Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ m) *
        ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
      (sys.a n₀ * c₁_shift + sys.supStepRatio n₀ * c₃_fast) / (1 - sys.α) := by
  intro M_diff c₁_shift c₃_fast
  have h1α : 0 < 1 - sys.α := sub_pos.mpr sys.hα_lt
  have hn₀1 : 1 ≤ n₀ := sys.one_le_threshold.trans hn₀N
  set K_f : ℝ := |sys.f 0| + sys.L₄ * R
  have hKf_nn : 0 ≤ K_f := add_nonneg (abs_nonneg _) (mul_nonneg sys.hL₄ hR)
  have hlam_step : ∀ k ∈ Finset.Ico n₀ m,
      |sys.slowIter (k + 1) ω - sys.slowIter k ω| ≤ sys.a' k * K_f := fun k hk ↦ by
    have hk_mem := Finset.mem_Ico.mp hk
    have hk1 : 1 ≤ k := hn₀1.trans hk_mem.1
    have hlam_mem : sys.slowIter k ω ∈ Set.Icc (-sys.g) sys.g := sys.slowIter_mem_Icc hk1 ω
    have hxk : ‖sys.fastIter k ω‖ ≤ R :=
      hx_bd k (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.le⟩)
    have hf_le : |sys.f (sys.fastIter k ω)| ≤ K_f := by
      calc |sys.f (sys.fastIter k ω)|
          ≤ |sys.f (sys.fastIter k ω) - sys.f 0| + |sys.f 0| := by
            simpa [sub_add_cancel] using abs_add_le (sys.f (sys.fastIter k ω) - sys.f 0) (sys.f 0)
        _ ≤ sys.L₄ * ‖sys.fastIter k ω - 0‖ + |sys.f 0| :=
            add_le_add (sys.hf_lip _ _) le_rfl
        _ ≤ sys.L₄ * R + |sys.f 0| := by
            rw [sub_zero]
            exact add_le_add (mul_le_mul_of_nonneg_left hxk sys.hL₄) le_rfl
        _ = K_f := add_comm _ _
    calc |sys.slowIter (k + 1) ω - sys.slowIter k ω|
        = |sys.Γ (sys.slowIter k ω + sys.a' k * sys.f (sys.fastIter k ω)) -
            sys.Γ (sys.slowIter k ω)| := by
          rw [sys.slowIter_succ, sys.hΓ_fix (sys.slowIter k ω) hlam_mem]
      _ ≤ |(sys.slowIter k ω + sys.a' k * sys.f (sys.fastIter k ω)) - sys.slowIter k ω| :=
          sys.hΓ_lip _ _
      _ = sys.a' k * |sys.f (sys.fastIter k ω)| := by
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sys.ha'_nn k)]
      _ ≤ sys.a' k * K_f := mul_le_mul_of_nonneg_left hf_le (sys.ha'_nn k)
  have htrack := norm_saDetIter_sub_fixedPoint_le sys.F sys.stationary sys.xStar sys.a sys.a'
    (fun k ↦ sys.fastIter k ω) (fun k ↦ sys.slowIter k ω)
    sys.hα_nn sys.hα_lt sys.hL_lam hKf_nn (sys.supStepRatio_nonneg n₀)
    sys.stationary_nonneg sys.sum_stationary sys.hF_contr sys.hF_fp sys.hF_lip_lam hn₀m
    (fun k _ ↦ sys.ha_nn k)
    (fun k hk ↦ sys.step_le_one_of_threshold_le (hn₀N.trans (Finset.mem_Ico.mp hk).1))
    (fun k _ ↦ sys.ha'_nn k)
    (fun k hk ↦ sys.slow_step_le_supStepRatio_mul (Finset.mem_Ico.mp hk).1
      (hn₀N.trans (Finset.mem_Ico.mp hk).1))
    hlam_step
  have hclock_nn : 0 ≤ stepClock sys.a m - stepClock sys.a n₀ := by
    rw [stepClock_sub_of_le hn₀m]
    exact Finset.sum_nonneg fun k _ ↦ sys.ha_nn k
  have hu_le : ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ ≤ M_diff :=
    sys.norm_sub_xStar_slowIter_le hn₀1 (hx_bd n₀ (Finset.left_mem_Icc.mpr hn₀m))
  have hshift := exp_neg_stepClock_sub_mul_le_succ
    (sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)) h1α.le hu_le hclock_nn
    (sys.ha_nn m) (sys.step_antitone_of_threshold_le hn₀N hn₀m)
  rw [← sys.fastClockSum_eq_stepClock_sub hn₀m] at hshift
  change ‖sys.detIter n₀ m ω - sys.xStar (sys.slowIter m ω)‖ ≤ _ at htrack
  refine htrack.trans ((add_le_add hshift le_rfl).trans_eq ?_)
  dsimp only [c₁_shift, c₃_fast, K_f]
  field_simp [h1α.ne']
  ring

private lemma tendsto_slow_step : Tendsto sys.a' atTop (𝓝 0) := by
  have hprod : Tendsto (fun n ↦ (sys.a' n / sys.a n) * sys.a n) atTop (𝓝 (0 * 0)) :=
    sys.ha'_ratio.mul sys.ha_tendsto
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop sys.threshold] with n hn
  exact div_mul_cancel₀ (sys.a' n) (sys.step_pos_of_threshold_le hn).ne'

private lemma exists_slow_step_threshold :
    ∃ N' : ℕ, sys.threshold ≤ N' ∧ ∀ k ≥ N', sys.a' k * sys.L₆ ≤ 1 := by
  have hmul : Tendsto (fun k ↦ sys.a' k * sys.L₆) atTop (𝓝 (0 * sys.L₆)) :=
    sys.tendsto_slow_step.mul_const sys.L₆
  rw [zero_mul] at hmul
  have hev : ∀ᶠ k in atTop, sys.a' k * sys.L₆ < 1 :=
    hmul.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max sys.threshold N₀, le_max_left _ _, fun k hk ↦ ?_⟩
  exact (hN₀ k ((le_max_right _ _).trans hk)).le

/-- Sample-path event for Theorem 1(a) (`\label{inequality_a}`, `main.tex:230`):
`‖x_n - x^*(λ_n)‖ ≤ exp(-(1 - α) b_{n₀}(n)) ‖x_{n₀} - x^*(λ_{n₀})‖ +`
`(δ + a(n₀) c₁ + ε̄(n₀) c₃) / (1 - α)`. -/
noncomputable def fastTrackingEvent (c₁ c₃ : ℝ) (n₀ n : ℕ) (δ : ℝ) : Set Ω :=
  {ω | ‖sys.fastIter n ω - sys.xStar (sys.slowIter n ω)‖ ≤
    Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ n) *
      ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
    (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃) / (1 - sys.α)}

lemma fastTrackingEvent_def (c₁ c₃ : ℝ) (n₀ n : ℕ) (δ : ℝ) :
    sys.fastTrackingEvent c₁ c₃ n₀ n δ =
      {ω | ‖sys.fastIter n ω - sys.xStar (sys.slowIter n ω)‖ ≤
        Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ n) *
          ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
        (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃) / (1 - sys.α)} := by
  rfl

@[simp]
lemma mem_fastTrackingEvent_iff {c₁ c₃ : ℝ} {n₀ n : ℕ} {δ : ℝ} {ω : Ω} :
    ω ∈ sys.fastTrackingEvent c₁ c₃ n₀ n δ ↔
      ‖sys.fastIter n ω - sys.xStar (sys.slowIter n ω)‖ ≤
        Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ n) *
          ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
        (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃) / (1 - sys.α) := by
  simp [fastTrackingEvent_def]

/-- Sample-path event for Theorem 1(b) (`\label{inequality_b}`, `main.tex:240-241`):
`|λ_n - β| ≤ |λ_{n_hat} - β| exp(-(1 - α) c₄ b'_{n_hat}(n)) + c₅ (...)`. -/
noncomputable def slowTrackingEvent (c₁ c₃ c₄ c₅ : ℝ) (n_hat n : ℕ) (δ : ℝ) : Set Ω :=
  {ω | |sys.slowIter n ω - sys.β| ≤
    |sys.slowIter n_hat ω - sys.β| *
      Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
    c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) *
      ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖ +
      (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α))}

lemma slowTrackingEvent_def (c₁ c₃ c₄ c₅ : ℝ) (n_hat n : ℕ) (δ : ℝ) :
    sys.slowTrackingEvent c₁ c₃ c₄ c₅ n_hat n δ =
      {ω | |sys.slowIter n ω - sys.β| ≤
        |sys.slowIter n_hat ω - sys.β| *
          Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
        c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) *
          ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖ +
          (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α))} := by
  rfl

@[simp]
lemma mem_slowTrackingEvent_iff {c₁ c₃ c₄ c₅ : ℝ} {n_hat n : ℕ} {δ : ℝ} {ω : Ω} :
    ω ∈ sys.slowTrackingEvent c₁ c₃ c₄ c₅ n_hat n δ ↔
      |sys.slowIter n ω - sys.β| ≤
        |sys.slowIter n_hat ω - sys.β| *
          Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
        c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) *
          ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖ +
          (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α)) := by
  simp [slowTrackingEvent_def]

/-- **Theorem 1 under any deterministic threshold bound `R_N` on `‖x_N‖` (`\label{shaan_th}`)**:
produces a single shared tuple `(c₁, c₂, c₃, c₄, c₅, D, N')` with `c₁, c₂, c₃, c₄, c₅, D > 0` and
`N' ≥ N` satisfying both fast-timescale concentration (`\label{inequality_a}`) and slow-timescale
concentration (`\label{inequality_b}`). -/
theorem shaan_th_of_threshold_bound {R_N : ℝ}
    (hRN_nn : 0 ≤ R_N)
    (hRN : ∀ᵐ ω ∂sys.μ, ‖sys.fastIter sys.threshold ω‖ ≤ R_N) :
    ∃ (c₁ c₂ c₃ c₄ c₅ D : ℝ) (N' : ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < D ∧ sys.threshold ≤ N' ∧
      let C := Real.exp (sys.kappa * (sys.K₀ * (1 + R_N + sys.K / (1 - sys.α)) + c₂))
      (∀ {n₀ m : ℕ}, sys.threshold ≤ n₀ → n₀ ≤ m → ∀ {δ : ℝ}, 0 < δ →
        sys.concTailBound D C n₀ m δ ≤ sys.μ.real (sys.fastTrackingEvent c₁ c₃ n₀ m δ) ∧
          (n₀ < m →
            sys.concTailBound D C n₀ m δ < sys.μ.real (sys.fastTrackingEvent c₁ c₃ n₀ m δ))) ∧
      (∀ {n_hat m : ℕ}, N' ≤ n_hat → n_hat ≤ m → ∀ {δ : ℝ}, 0 < δ →
        sys.concTailBound D C n_hat m δ ≤
            sys.μ.real (sys.slowTrackingEvent c₁ c₃ c₄ c₅ n_hat m δ) ∧
          (n_hat < m →
            sys.concTailBound D C n_hat m δ <
              sys.μ.real (sys.slowTrackingEvent c₁ c₃ c₄ c₅ n_hat m δ))) := by
  have h1α : 0 < 1 - sys.α := sub_pos.mpr sys.hα_lt
  obtain ⟨c₁_conc, c₂, D, hc₁_conc, hc₂, hD, hconc⟩ :=
    sys.chandak_th_simultaneous_of_threshold_bound hRN_nn hRN
  obtain ⟨N', hN'_ge, hN'_step⟩ := sys.exists_slow_step_threshold
  set R : ℝ := R_N + sys.K / (1 - sys.α)
  have hR_nn : 0 ≤ R := add_nonneg hRN_nn (div_nonneg sys.hK h1α.le)
  set M_diff : ℝ := R + ‖sys.xStar 0‖ + (sys.L_lam / (1 - sys.α)) * sys.g
  have hM_diff_nn : 0 ≤ M_diff :=
    add_nonneg (add_nonneg hR_nn (norm_nonneg _))
      (mul_nonneg (div_nonneg sys.hL_lam h1α.le) sys.hg.le)
  set c₁_shift : ℝ := (1 - sys.α) ^ 2 * M_diff
  set c₃_fast : ℝ := (sys.L_lam / (1 - sys.α)) * (|sys.f 0| + sys.L₄ * R)
  have hc₃_fast_nn : 0 ≤ c₃_fast :=
    mul_nonneg (div_nonneg sys.hL_lam h1α.le)
      (add_nonneg (abs_nonneg _) (mul_nonneg sys.hL₄ hR_nn))
  set c₁ : ℝ := c₁_conc + c₁_shift
  set c₄ : ℝ := sys.L₅
  set c₅ : ℝ := sys.L₄ / sys.L₅ + 1
  have hc₁_pos : 0 < c₁ := add_pos_of_pos_of_nonneg hc₁_conc (mul_nonneg (sq_nonneg _) hM_diff_nn)
  have hc₄_pos : 0 < c₄ := sys.hL₅
  have hc₅_pos : 0 < c₅ := add_pos_of_nonneg_of_pos (div_nonneg sys.hL₄ sys.hL₅.le) zero_lt_one
  have h1exp_pos : 0 < 1 - Real.exp (-1 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  set C_slow_eps : ℝ :=
    sys.L₄ / ((1 - Real.exp (-1)) * (1 - sys.α)) * M_diff + 2 * sys.g * sys.L₅
  have hCslow_nn : 0 ≤ C_slow_eps := by
    dsimp only [C_slow_eps]
    have := sys.hL₄; have := sys.hg; have := sys.hL₅
    positivity
  set c₃ : ℝ := c₃_fast + (1 - sys.α) * C_slow_eps / c₅ + 1
  have hc₃_pos : 0 < c₃ :=
    add_pos_of_nonneg_of_pos
      (add_nonneg hc₃_fast_nn (div_nonneg (mul_nonneg h1α.le hCslow_nn) hc₅_pos.le)) zero_lt_one
  have hfast_sim : ∀ {n₀ n : ℕ} (hn₀N : sys.threshold ≤ n₀) {δ : ℝ} {ω : Ω},
      (∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ R) →
      (∀ m ∈ Finset.Icc n₀ n,
        ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ (δ + sys.a n₀ * c₁_conc) / (1 - sys.α)) →
      ∀ m ∈ Finset.Icc n₀ n,
        ‖sys.fastIter m ω - sys.xStar (sys.slowIter m ω)‖ ≤
          Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ m) *
            ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
          (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃_fast) / (1 - sys.α) := by
    intro n₀ n hn₀N δ ω hx_ω hconc_ω m hm
    have hn₀m : n₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hdet := sys.norm_detIter_sub_xStar_le hR_nn hn₀N hn₀m
      (fun k hk ↦ hx_ω k (hn₀N.trans (Finset.mem_Icc.mp hk).1))
    calc ‖sys.fastIter m ω - sys.xStar (sys.slowIter m ω)‖
        = ‖(sys.fastIter m ω - sys.detIter n₀ m ω) +
            (sys.detIter n₀ m ω - sys.xStar (sys.slowIter m ω))‖ := by congr 1; abel
      _ ≤ ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ +
            ‖sys.detIter n₀ m ω - sys.xStar (sys.slowIter m ω)‖ := norm_add_le _ _
      _ ≤ (δ + sys.a n₀ * c₁_conc) / (1 - sys.α) +
            (Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ m) *
              ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
              (sys.a n₀ * c₁_shift + sys.supStepRatio n₀ * c₃_fast) / (1 - sys.α)) :=
          add_le_add (hconc_ω m hm) hdet
      _ = Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ m) *
            ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
            (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃_fast) / (1 - sys.α) := by
          dsimp only [c₁]
          field_simp [h1α.ne']
          ring
  refine ⟨c₁, c₂, c₃, c₄, c₅, D, N', hc₁_pos, hc₂, hc₃_pos, hc₄_pos, hc₅_pos, hD, hN'_ge, ?_⟩
  intro C
  refine ⟨?_, ?_⟩
  · intro n₀ n hn₀N hn₀n δ hδ
    obtain ⟨hle_E, hlt_E⟩ := hconc hn₀N hn₀n hδ
    have hsub :
        {ω | (∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ R) ∧
             (∀ m ∈ Finset.Icc n₀ n,
               ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤
                 (δ + sys.a n₀ * c₁_conc) / (1 - sys.α))} ⊆
        sys.fastTrackingEvent c₁ c₃ n₀ n δ := by
      intro ω ⟨hx_ω, hconc_ω⟩
      rw [mem_fastTrackingEvent_iff]
      have h1 := hfast_sim hn₀N hx_ω hconc_ω n (Finset.right_mem_Icc.mpr hn₀n)
      have hc₃_le : c₃_fast ≤ c₃ := by
        dsimp only [c₃]
        have : 0 ≤ (1 - sys.α) * C_slow_eps / c₅ :=
          div_nonneg (mul_nonneg h1α.le hCslow_nn) hc₅_pos.le
        linarith
      refine h1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ h1α.le))
      have hmul_le := mul_le_mul_of_nonneg_left hc₃_le (sys.supStepRatio_nonneg n₀)
      linarith
    have hmono := measureReal_mono (μ := sys.μ) hsub
    exact ⟨hle_E.trans hmono, fun hlt ↦ (hlt_E hlt).trans_le hmono⟩
  · intro n_hat n hN'n hn δ hδ
    have hn_hat_N : sys.threshold ≤ n_hat := hN'_ge.trans hN'n
    have hn_hat_1 : 1 ≤ n_hat := sys.one_le_threshold.trans hn_hat_N
    obtain ⟨hle_E, hlt_E⟩ := hconc hn_hat_N hn hδ
    have hsub :
        {ω | (∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ R) ∧
             (∀ m ∈ Finset.Icc n_hat n,
               ‖sys.fastIter m ω - sys.detIter n_hat m ω‖ ≤
                 (δ + sys.a n_hat * c₁_conc) / (1 - sys.α))} ⊆
        sys.slowTrackingEvent c₁ c₃ c₄ c₅ n_hat n δ := by
      intro ω ⟨hx_ω, hconc_ω⟩
      rw [mem_slowTrackingEvent_iff]
      set M_init : ℝ := ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖
      set Δ_fast : ℝ := (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃_fast) / (1 - sys.α)
      have hΔ_nn : 0 ≤ Δ_fast := div_nonneg
        (add_nonneg (add_nonneg hδ.le (mul_nonneg (sys.ha_nn n_hat) hc₁_pos.le))
          (mul_nonneg (sys.supStepRatio_nonneg n_hat) hc₃_fast_nn)) h1α.le
      have hfast_Ico : ∀ m ∈ Finset.Ico n_hat n,
          ‖sys.fastIter m ω - sys.xStar (sys.slowIter m ω)‖ ≤
            Real.exp (-(1 - sys.α) * (stepClock sys.a (m + 1) - stepClock sys.a n_hat)) *
              M_init + Δ_fast := fun m hm ↦ by
        have hm_mem := Finset.mem_Ico.mp hm
        have h1 := hfast_sim hn_hat_N hx_ω hconc_ω m (Finset.mem_Icc.mpr ⟨hm_mem.1, hm_mem.2.le⟩)
        rwa [sys.fastClockSum_eq_stepClock_sub hm_mem.1] at h1
      have hslow := abs_saSlowIter_sub_root_le sys.f sys.Γ sys.xStar sys.a sys.a'
        (fun k ↦ sys.fastIter k ω) (fun k ↦ sys.slowIter k ω) sys.β
        sys.hα_nn sys.hα_lt sys.hL₄ sys.hL₅ sys.hL₅₆
        (sys.supStepRatio_nonneg n_hat) (norm_nonneg _) hΔ_nn
        (sys.hΓ_fix sys.β sys.hβ_mem) sys.hΓ_lip sys.hf_lip sys.hf_root
        sys.hf_slope_ge sys.hf_slope_le hn
        (fun m _ ↦ sys.slowIter_succ m ω)
        (fun m _ ↦ sys.ha_nn m)
        (fun m hm ↦ sys.step_le_one_of_threshold_le (hn_hat_N.trans (Finset.mem_Icc.mp hm).1))
        (fun m _ ↦ sys.ha'_nn m)
        (fun m hm ↦ hN'_step m (hN'n.trans (Finset.mem_Icc.mp hm).1))
        (fun m hm ↦ sys.slow_step_le_supStepRatio_mul (Finset.mem_Icc.mp hm).1
          (hn_hat_N.trans (Finset.mem_Icc.mp hm).1))
        hfast_Ico
      rw [← sys.slowClockSum_eq_stepClock_sub hn] at hslow
      have hM_init_le : M_init ≤ M_diff :=
        sys.norm_sub_xStar_slowIter_le hn_hat_1 (hx_ω n_hat hn_hat_N)
      have hlam_init_le : |sys.slowIter n_hat ω - sys.β| ≤ 2 * sys.g := by
        calc |sys.slowIter n_hat ω - sys.β|
            ≤ |sys.slowIter n_hat ω| + |sys.β| := abs_sub _ _
          _ ≤ sys.g + sys.g :=
              add_le_add (sys.abs_slowIter_le_of_pos hn_hat_1 ω) (abs_le.mpr sys.hβ_mem)
          _ = 2 * sys.g := by ring
      have heps_coef_le :
          sys.L₄ / ((1 - Real.exp (-1)) * (1 - sys.α)) * M_init +
              |sys.slowIter n_hat ω - sys.β| * sys.L₅ ≤ C_slow_eps := by
        dsimp only [C_slow_eps]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right hlam_init_le sys.hL₅.le)
        exact mul_le_mul_of_nonneg_left hM_init_le
          (div_nonneg sys.hL₄ (mul_pos h1exp_pos h1α).le)
      have hL45_le : sys.L₄ / sys.L₅ ≤ c₅ := by dsimp only [c₅]; linarith
      have htail_absorb :
          (sys.L₄ / ((1 - Real.exp (-1)) * (1 - sys.α)) * M_init +
              |sys.slowIter n_hat ω - sys.β| * sys.L₅) * sys.supStepRatio n_hat +
            (sys.L₄ / sys.L₅) * Δ_fast ≤
          c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) * M_init +
            (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α)) := by
        have h1 :
            (sys.L₄ / ((1 - Real.exp (-1)) * (1 - sys.α)) * M_init +
                |sys.slowIter n_hat ω - sys.β| * sys.L₅) * sys.supStepRatio n_hat +
              (sys.L₄ / sys.L₅) * Δ_fast ≤
            C_slow_eps * sys.supStepRatio n_hat + c₅ * Δ_fast :=
          add_le_add
            (mul_le_mul_of_nonneg_right heps_coef_le (sys.supStepRatio_nonneg n_hat))
            (mul_le_mul_of_nonneg_right hL45_le hΔ_nn)
        have h2 :
            C_slow_eps * sys.supStepRatio n_hat + c₅ * Δ_fast =
              c₅ * ((δ + sys.a n_hat * c₁ +
                sys.supStepRatio n_hat * (c₃_fast + (1 - sys.α) * C_slow_eps / c₅)) /
                (1 - sys.α)) := by
          dsimp only [Δ_fast]
          field_simp [hc₅_pos.ne', h1α.ne']
          ring
        have h3 : c₃_fast + (1 - sys.α) * C_slow_eps / c₅ ≤ c₃ := by
          dsimp only [c₃]; linarith
        have hexp_nn : 0 ≤ Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) * M_init :=
          mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        refine h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left ?_ hc₅_pos.le))
        have hdiv_le :
            (δ + sys.a n_hat * c₁ +
                sys.supStepRatio n_hat * (c₃_fast + (1 - sys.α) * C_slow_eps / c₅)) /
              (1 - sys.α) ≤
            (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α) := by
          refine div_le_div_of_nonneg_right ?_ h1α.le
          have := mul_le_mul_of_nonneg_left h3 (sys.supStepRatio_nonneg n_hat)
          linarith
        linarith
      calc |sys.slowIter n ω - sys.β|
          ≤ Real.exp (-(1 - sys.α) * sys.L₅ * sys.slowClockSum n_hat n) *
              |sys.slowIter n_hat ω - sys.β| +
              ((sys.L₄ / ((1 - Real.exp (-1)) * (1 - sys.α)) * M_init +
                |sys.slowIter n_hat ω - sys.β| * sys.L₅) * sys.supStepRatio n_hat +
              (sys.L₄ / sys.L₅) * Δ_fast) := by linarith [hslow]
        _ ≤ |sys.slowIter n_hat ω - sys.β| *
              Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
              c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) * M_init +
                (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α)) := by
            have hcomm : Real.exp (-(1 - sys.α) * sys.L₅ * sys.slowClockSum n_hat n) *
                |sys.slowIter n_hat ω - sys.β| =
                |sys.slowIter n_hat ω - sys.β| *
                  Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) := by
              dsimp only [c₄]; ring
            rw [hcomm]
            exact add_le_add le_rfl htail_absorb
    have hmono := measureReal_mono (μ := sys.μ) hsub
    exact ⟨hle_E.trans hmono, fun hlt ↦ (hlt_E hlt).trans_le hmono⟩

/-- **Theorem 1 (`\label{shaan_th}`, `main.tex:226-249`)**: under
`MemLp (fastIter threshold) ∞ μ`, there exist positive constants `c₁, c₂, c₃, c₄, c₅, D > 0`
(depending on `‖x_N‖_{L^∞(μ)} = normXThreshold`) and `N' ≥ N` simultaneously establishing part (a)
(`\label{inequality_a}`, fast-timescale concentration around `x^*(λ_n)`) and part (b)
(`\label{inequality_b}`, slow-timescale concentration around `β`). -/
theorem shaan_th (hxN : MemLp (sys.fastIter sys.threshold) ∞ sys.μ) :
    ∃ (c₁ c₂ c₃ c₄ c₅ D : ℝ) (N' : ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < D ∧ sys.threshold ≤ N' ∧
      let C := Real.exp
        (sys.kappa * (sys.K₀ * (1 + sys.normXThreshold + sys.K / (1 - sys.α)) + c₂))
      (∀ {n₀ n : ℕ}, sys.threshold ≤ n₀ → n₀ ≤ n → ∀ {δ : ℝ}, 0 < δ →
        sys.concTailBound D C n₀ n δ ≤
            sys.μ.real {ω |
              ‖sys.fastIter n ω - sys.xStar (sys.slowIter n ω)‖ ≤
                Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ n) *
                  ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
                (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃) / (1 - sys.α)} ∧
          (n₀ < n →
            sys.concTailBound D C n₀ n δ <
              sys.μ.real {ω |
                ‖sys.fastIter n ω - sys.xStar (sys.slowIter n ω)‖ ≤
                  Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ n) *
                    ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
                  (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃) / (1 - sys.α)})) ∧
      (∀ {n_hat n : ℕ}, N' ≤ n_hat → n_hat ≤ n → ∀ {δ : ℝ}, 0 < δ →
        sys.concTailBound D C n_hat n δ ≤
            sys.μ.real {ω |
              |sys.slowIter n ω - sys.β| ≤
                |sys.slowIter n_hat ω - sys.β| *
                  Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
                c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) *
                  ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖ +
                  (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α))} ∧
          (n_hat < n →
            sys.concTailBound D C n_hat n δ <
              sys.μ.real {ω |
                |sys.slowIter n ω - sys.β| ≤
                  |sys.slowIter n_hat ω - sys.β| *
                    Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
                  c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) *
                    ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖ +
                    (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α))})) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, D, N', hc₁, hc₂, hc₃, hc₄, hc₅, hD, hN', ha, hb⟩ :=
    sys.shaan_th_of_threshold_bound sys.normXThreshold_nonneg
      (sys.ae_norm_fastIter_threshold_le_normXThreshold hxN)
  refine ⟨c₁, c₂, c₃, c₄, c₅, D, N', hc₁, hc₂, hc₃, hc₄, hc₅, hD, hN', ?_, ?_⟩
  · intro n₀ n hn₀N hn₀n δ hδ
    simpa only [← sys.fastTrackingEvent_def] using ha hn₀N hn₀n hδ
  · intro n_hat n hN'n hn δ hδ
    simpa only [← sys.slowTrackingEvent_def] using hb hN'n hn hδ

/-- **Theorem 1(a) (`\label{inequality_a}`, `main.tex:228-236`)**: explicit regime-split
(`0 < δ ≤ C` and `C < δ`) fast-timescale concentration bound around `x^*(λ_n)`, with `≥` for all
`n ≥ n₀ ≥ N` and strict `>` whenever `n > n₀`. -/
theorem shaan_th_part_a (hxN : MemLp (sys.fastIter sys.threshold) ∞ sys.μ) :
    ∃ c₁ c₂ c₃ D : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < D ∧
      ∀ {n₀ n : ℕ}, sys.threshold ≤ n₀ → n₀ ≤ n → ∀ {δ : ℝ}, 0 < δ →
        let C := Real.exp
          (sys.kappa * (sys.K₀ * (1 + sys.normXThreshold + sys.K / (1 - sys.α)) + c₂))
        (δ ≤ C →
          1 - 2 * (Fintype.card ι : ℝ) *
              ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m) ≤
            sys.μ.real {ω |
              ‖sys.fastIter n ω - sys.xStar (sys.slowIter n ω)‖ ≤
                Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ n) *
                  ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
                (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃) / (1 - sys.α)}) ∧
        (δ ≤ C → n₀ < n →
          1 - 2 * (Fintype.card ι : ℝ) *
              ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m) <
            sys.μ.real {ω |
              ‖sys.fastIter n ω - sys.xStar (sys.slowIter n ω)‖ ≤
                Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ n) *
                  ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
                (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃) / (1 - sys.α)}) ∧
        (C < δ →
          1 - 2 * (Fintype.card ι : ℝ) *
              ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / sys.polyScale n₀ m) ≤
            sys.μ.real {ω |
              ‖sys.fastIter n ω - sys.xStar (sys.slowIter n ω)‖ ≤
                Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ n) *
                  ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
                (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃) / (1 - sys.α)}) ∧
        (C < δ → n₀ < n →
          1 - 2 * (Fintype.card ι : ℝ) *
              ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / sys.polyScale n₀ m) <
            sys.μ.real {ω |
              ‖sys.fastIter n ω - sys.xStar (sys.slowIter n ω)‖ ≤
                Real.exp (-(1 - sys.α) * sys.fastClockSum n₀ n) *
                  ‖sys.fastIter n₀ ω - sys.xStar (sys.slowIter n₀ ω)‖ +
                (δ + sys.a n₀ * c₁ + sys.supStepRatio n₀ * c₃) / (1 - sys.α)}) := by
  obtain ⟨c₁, c₂, c₃, _, _, D, _, hc₁, hc₂, hc₃, _, _, hD, _, ha, _⟩ := sys.shaan_th hxN
  refine ⟨c₁, c₂, c₃, D, hc₁, hc₂, hc₃, hD, ?_⟩
  intro n₀ n hn₀N hn₀n δ hδ C
  obtain ⟨hle, hlt⟩ := ha hn₀N hn₀n hδ
  refine ⟨fun hδC ↦ ?_, fun hδC hlt_n ↦ ?_, fun hCδ ↦ ?_, fun hCδ hlt_n ↦ ?_⟩
  · rw [← sys.concTailBound_of_le hδC]; exact hle
  · rw [← sys.concTailBound_of_le hδC]; exact hlt hlt_n
  · rw [← sys.concTailBound_of_gt hCδ]; exact hle
  · rw [← sys.concTailBound_of_gt hCδ]; exact hlt hlt_n

/-- **Theorem 1(b) (`\label{inequality_b}`, `main.tex:238-248`)**: explicit regime-split
(`0 < δ ≤ C` and `C < δ`) slow-timescale concentration bound around `β`, with `≥` for all
`n ≥ n_hat ≥ N'` and strict `>` whenever `n > n_hat`. -/
theorem shaan_th_part_b (hxN : MemLp (sys.fastIter sys.threshold) ∞ sys.μ) :
    ∃ (c₁ c₂ c₃ c₄ c₅ D : ℝ) (N' : ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < D ∧ sys.threshold ≤ N' ∧
      ∀ {n_hat n : ℕ}, N' ≤ n_hat → n_hat ≤ n → ∀ {δ : ℝ}, 0 < δ →
        let C := Real.exp
          (sys.kappa * (sys.K₀ * (1 + sys.normXThreshold + sys.K / (1 - sys.α)) + c₂))
        (δ ≤ C →
          1 - 2 * (Fintype.card ι : ℝ) *
              ∑ m ∈ Finset.Icc (n_hat + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n_hat m) ≤
            sys.μ.real {ω |
              |sys.slowIter n ω - sys.β| ≤
                |sys.slowIter n_hat ω - sys.β| *
                  Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
                c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) *
                  ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖ +
                  (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α))}) ∧
        (δ ≤ C → n_hat < n →
          1 - 2 * (Fintype.card ι : ℝ) *
              ∑ m ∈ Finset.Icc (n_hat + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n_hat m) <
            sys.μ.real {ω |
              |sys.slowIter n ω - sys.β| ≤
                |sys.slowIter n_hat ω - sys.β| *
                  Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
                c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) *
                  ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖ +
                  (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α))}) ∧
        (C < δ →
          1 - 2 * (Fintype.card ι : ℝ) *
              ∑ m ∈ Finset.Icc (n_hat + 1) n, Real.exp (-D * δ / sys.polyScale n_hat m) ≤
            sys.μ.real {ω |
              |sys.slowIter n ω - sys.β| ≤
                |sys.slowIter n_hat ω - sys.β| *
                  Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
                c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) *
                  ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖ +
                  (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α))}) ∧
        (C < δ → n_hat < n →
          1 - 2 * (Fintype.card ι : ℝ) *
              ∑ m ∈ Finset.Icc (n_hat + 1) n, Real.exp (-D * δ / sys.polyScale n_hat m) <
            sys.μ.real {ω |
              |sys.slowIter n ω - sys.β| ≤
                |sys.slowIter n_hat ω - sys.β| *
                  Real.exp (-(1 - sys.α) * c₄ * sys.slowClockSum n_hat n) +
                c₅ * (Real.exp (-(1 - sys.α) * sys.fastClockSum n_hat n) *
                  ‖sys.fastIter n_hat ω - sys.xStar (sys.slowIter n_hat ω)‖ +
                  (δ + sys.a n_hat * c₁ + sys.supStepRatio n_hat * c₃) / (1 - sys.α))}) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, D, N', hc₁, hc₂, hc₃, hc₄, hc₅, hD, hN', _, hb⟩ := sys.shaan_th hxN
  refine ⟨c₁, c₂, c₃, c₄, c₅, D, N', hc₁, hc₂, hc₃, hc₄, hc₅, hD, hN', ?_⟩
  intro n_hat n hN'n hn δ hδ C
  obtain ⟨hle, hlt⟩ := hb hN'n hn hδ
  refine ⟨fun hδC ↦ ?_, fun hδC hlt_n ↦ ?_, fun hCδ ↦ ?_, fun hCδ hlt_n ↦ ?_⟩
  · rw [← sys.concTailBound_of_le hδC]; exact hle
  · rw [← sys.concTailBound_of_le hδC]; exact hlt hlt_n
  · rw [← sys.concTailBound_of_gt hCδ]; exact hle
  · rw [← sys.concTailBound_of_gt hCδ]; exact hlt hlt_n

/-- **Theorem 1 under essentially bounded initial conditions**: specialization of `shaan_th` to
`MemLp x₀ ∞ μ` and `MemLp lam₀ ∞ μ`. -/
theorem shaan_th_of_memLp_init
    (hx₀ : MemLp sys.x₀ ∞ sys.μ) (hlam₀ : MemLp sys.lam₀ ∞ sys.μ) :
    ∃ (c₁ c₂ c₃ c₄ c₅ D : ℝ) (N' : ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < D ∧ sys.threshold ≤ N' ∧
      let C := Real.exp
        (sys.kappa * (sys.K₀ * (1 + sys.normXThreshold + sys.K / (1 - sys.α)) + c₂))
      (∀ {n₀ n : ℕ}, sys.threshold ≤ n₀ → n₀ ≤ n → ∀ {δ : ℝ}, 0 < δ →
        sys.concTailBound D C n₀ n δ ≤ sys.μ.real (sys.fastTrackingEvent c₁ c₃ n₀ n δ) ∧
          (n₀ < n →
            sys.concTailBound D C n₀ n δ < sys.μ.real (sys.fastTrackingEvent c₁ c₃ n₀ n δ))) ∧
      (∀ {n_hat n : ℕ}, N' ≤ n_hat → n_hat ≤ n → ∀ {δ : ℝ}, 0 < δ →
        sys.concTailBound D C n_hat n δ ≤
            sys.μ.real (sys.slowTrackingEvent c₁ c₃ c₄ c₅ n_hat n δ) ∧
          (n_hat < n →
            sys.concTailBound D C n_hat n δ <
              sys.μ.real (sys.slowTrackingEvent c₁ c₃ c₄ c₅ n_hat n δ))) :=
  sys.shaan_th_of_threshold_bound sys.normXThreshold_nonneg
    (sys.ae_norm_fastIter_threshold_le_normXThreshold
      (sys.memLp_top_fastIter hx₀ hlam₀ sys.threshold))

/-- **Theorem 1 for deterministic initial conditions**: requires zero `MemLp` hypotheses whenever
`x₀` and `lam₀` are deterministic constants. -/
theorem shaan_th_of_const_init
    (hinit : ∃ (x_init : WeightedSupFun ι v) (lam_init : ℝ),
      sys.x₀ = (fun _ ↦ x_init) ∧ sys.lam₀ = (fun _ ↦ lam_init)) :
    ∃ (c₁ c₂ c₃ c₄ c₅ D : ℝ) (N' : ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < D ∧ sys.threshold ≤ N' ∧
      let C := Real.exp
        (sys.kappa * (sys.K₀ * (1 + sys.normXThreshold + sys.K / (1 - sys.α)) + c₂))
      (∀ {n₀ n : ℕ}, sys.threshold ≤ n₀ → n₀ ≤ n → ∀ {δ : ℝ}, 0 < δ →
        sys.concTailBound D C n₀ n δ ≤ sys.μ.real (sys.fastTrackingEvent c₁ c₃ n₀ n δ) ∧
          (n₀ < n →
            sys.concTailBound D C n₀ n δ < sys.μ.real (sys.fastTrackingEvent c₁ c₃ n₀ n δ))) ∧
      (∀ {n_hat n : ℕ}, N' ≤ n_hat → n_hat ≤ n → ∀ {δ : ℝ}, 0 < δ →
        sys.concTailBound D C n_hat n δ ≤
            sys.μ.real (sys.slowTrackingEvent c₁ c₃ c₄ c₅ n_hat n δ) ∧
          (n_hat < n →
            sys.concTailBound D C n_hat n δ <
              sys.μ.real (sys.slowTrackingEvent c₁ c₃ c₄ c₅ n_hat n δ))) := by
  obtain ⟨x_init, lam_init, hx₀_eq, hlam₀_eq⟩ := hinit
  exact sys.shaan_th_of_memLp_init (hx₀_eq ▸ memLp_const x_init) (hlam₀_eq ▸ memLp_const lam_init)

end MainTheorem

end CoupledMarkovSA

end Papers.arxiv_2206_03328
