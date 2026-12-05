module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Monte Carlo with Convergence
   Rates", arXiv:2206.10314, https://arxiv.org/abs/2206.10314, DOI:
   https://doi.org/10.1016/j.cma.2022.115582. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10314.Defs

/-!
# MLMC Allocation, Giles Complexity, and Variable Level-0 Complexity (Theorem 1)

Formalization of Section 2.1.3, Remark 1 (`theory_MLMC_adaptive.tex`), and Remark 3
(`adaptiveMLMC.tex`) of Beck, Liu, von Schwerin, and Tempone (`arXiv:2206.10314`):
1. Telescoping, `randomMLMCEstimator` bridges, optimal allocation, Cauchy–Schwarz optimality, and
   the two-term discrete ceiling work bound (Eqs. (5)–(11)).
2. Level selection `mlmcLevelCount`, base-`κ` geometric sums, ceiling dominance under Giles's rate
   balance, and standard Giles complexity (Assumption 2, Eqs. (12)–(13)).
3. Theorem 1 (variable level 0): relative-increase equivalence and three regime lemmas, main
   variable-level-0 and dropped-level complexity theorems, probability-space instantiation, and a
   three-regime concrete non-vacuity witness.
4. Remark 1 (repaired deterministic FEM complexity and `h^{-(d+γ)}` typo counterexample) and
   Remark 3 (slowly vanishing base tolerance `tol₀`).
-/

public section

namespace Papers.arxiv_2206_10314

open Finset MeasureTheory ProbabilityTheory

/-! ### Part 1: MLMC Telescoping and Optimal Sample Allocation Bridge -/

/-- Expectation telescoping across levels `0, ..., L`. -/
theorem mlmc_telescoping_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {qHat : ℕ → Ω → ℝ} {L : ℕ} (hint : ∀ ℓ ≤ L, Integrable (qHat ℓ) μ) :
    ∫ ω, qHat L ω ∂μ =
      (∫ ω, qHat 0 ω ∂μ) + ∑ ℓ ∈ Ico 1 (L + 1), ∫ ω, (qHat ℓ ω - qHat (ℓ - 1) ω) ∂μ := by
  simpa using integral_mlmcLevelDiff_telescoping (L := L + 1) (Nat.succ_pos L)
    (fun ℓ hℓ ↦ hint ℓ (Nat.lt_succ_iff.mp hℓ))

/-- Unbiasedness of the `(L + 1)`-level random MLMC estimator with respect to `qHat L`. -/
theorem mlmc_randomEstimator_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ}
    (hN : ∀ ℓ ≤ L, 0 < N ℓ) (hintQ : ∀ ℓ ≤ L, Integrable (qHat ℓ) μ)
    (hintY : ∀ ℓ ≤ L, ∀ n < N ℓ, Integrable (Y ℓ n) μ)
    (hmean : ∀ ℓ ≤ L, ∀ n < N ℓ, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ) :
    ∫ ω, randomMLMCEstimator (L + 1) N Y ω ∂μ = ∫ ω, qHat L ω ∂μ := by
  simpa using integral_randomMLMCEstimator_eq (L := L + 1) (Nat.succ_pos L)
    (fun ℓ hℓ ↦ hN ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hintQ ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hintY ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hmean ℓ (Nat.lt_succ_iff.mp hℓ))

/-- Variance identity for the `(L + 1)`-level random MLMC estimator under pairwise independent
`L²` level samples. -/
theorem mlmc_randomEstimator_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ}
    (hN : ∀ ℓ ≤ L, 0 < N ℓ) (hmem : ∀ ℓ ≤ L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range (L + 1)).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hvar : ∀ ℓ ≤ L, ∀ n < N ℓ, variance (Y ℓ n) μ = V ℓ) :
    variance (randomMLMCEstimator (L + 1) N Y) μ =
      mlmcTotalVariance (L + 1) (fun ℓ ↦ (N ℓ : ℝ)) V :=
  variance_randomMLMCEstimator_eq_mlmcTotalVariance
    (fun ℓ hℓ ↦ hN ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hmem ℓ (Nat.lt_succ_iff.mp hℓ))
    hindep (fun ℓ hℓ ↦ hvar ℓ (Nat.lt_succ_iff.mp hℓ))

private lemma mlmcOptSampleReal_eq_fn (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) :
    mlmcOptSampleReal L θ Cξ tol V W =
      mlmcOptimalSampleReal (L + 1) (2 * (θ * tol / Cξ) ^ 2) V W :=
  funext fun ℓ ↦ mlmcOptSampleReal_def L θ Cξ tol V W ℓ

private lemma mlmcOptSampleCount_eq_fn (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) :
    mlmcOptSampleCount L θ Cξ tol V W =
      mlmcOptimalSampleCount (L + 1) (2 * (θ * tol / Cξ) ^ 2) V W :=
  funext fun ℓ ↦ by
    rw [mlmcOptSampleCount_apply, mlmcOptimalSampleCount_apply, mlmcOptSampleReal_def]

/-- Strict positivity of the optimal continuous sample allocation `mlmcOptSampleReal`. -/
theorem mlmcOptSampleReal_pos {L : ℕ} {θ Cξ tol : ℝ} (hθ : 0 < θ) (hCξ : 0 < Cξ) (htol : 0 < tol)
    {V W : ℕ → ℝ} (hV : ∀ ℓ ≤ L, 0 < V ℓ) (hW : ∀ ℓ ≤ L, 0 < W ℓ) {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    0 < mlmcOptSampleReal L θ Cξ tol V W ℓ := by
  rw [mlmcOptSampleReal_def]
  exact mlmcOptimalSampleReal_pos (Nat.succ_pos L) (by positivity)
    (fun k hk ↦ hV k (Nat.lt_succ_iff.mp hk)) (fun k hk ↦ hW k (Nat.lt_succ_iff.mp hk))
    (Nat.lt_succ_of_le hℓ)

/-- Strict positivity of the discrete ceiling sample count `mlmcOptSampleCount`. -/
theorem mlmcOptSampleCount_pos {L : ℕ} {θ Cξ tol : ℝ} (hθ : 0 < θ) (hCξ : 0 < Cξ) (htol : 0 < tol)
    {V W : ℕ → ℝ} (hV : ∀ ℓ ≤ L, 0 < V ℓ) (hW : ∀ ℓ ≤ L, 0 < W ℓ) {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    0 < mlmcOptSampleCount L θ Cξ tol V W ℓ :=
  mlmcOptSampleCount_apply .. ▸ Nat.ceil_pos.mpr (mlmcOptSampleReal_pos hθ hCξ htol hV hW hℓ)

/-- Exact attainment of the statistical variance budget by the continuous optimal allocation. -/
theorem mlmcTotalVariance_mlmcOptSampleReal_eq {L : ℕ} {θ Cξ tol : ℝ}
    (hθ : 0 < θ) (hCξ : 0 < Cξ) (htol : 0 < tol)
    {V W : ℕ → ℝ} (hV : ∀ ℓ ≤ L, 0 < V ℓ) (hW : ∀ ℓ ≤ L, 0 < W ℓ) :
    mlmcTotalVariance (L + 1) (mlmcOptSampleReal L θ Cξ tol V W) V = (θ * tol / Cξ) ^ 2 := by
  rw [mlmcOptSampleReal_eq_fn]
  linarith [mlmcTotalVariance_mlmcOptimalSampleReal_eq (L := L + 1) (Nat.succ_pos L)
    (ε := 2 * (θ * tol / Cξ) ^ 2) (by positivity)
    (fun ℓ hℓ ↦ hV ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hW ℓ (Nat.lt_succ_iff.mp hℓ))]

/-- The discrete ceiling sample counts satisfy the MLMC statistical variance constraint. -/
theorem mlmcStatConstraint_mlmcOptSampleCount {L : ℕ} {θ Cξ tol : ℝ}
    (hθ : 0 < θ) (hCξ : 0 < Cξ) (htol : 0 < tol)
    {V W : ℕ → ℝ} (hV : ∀ ℓ ≤ L, 0 < V ℓ) (hW : ∀ ℓ ≤ L, 0 < W ℓ) :
    mlmcStatConstraint L (fun ℓ ↦ (mlmcOptSampleCount L θ Cξ tol V W ℓ : ℝ)) V θ Cξ tol := by
  rw [mlmcStatConstraint_iff, mlmcOptSampleCount_eq_fn]
  linarith [mlmcTotalVariance_mlmcOptimalSampleCount_le (L := L + 1) (Nat.succ_pos L)
    (ε := 2 * (θ * tol / Cξ) ^ 2) (by positivity)
    (fun ℓ hℓ ↦ hV ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hW ℓ (Nat.lt_succ_iff.mp hℓ))]

private lemma two_div_two_mul_sq (θ Cξ tol : ℝ) :
    2 / (2 * (θ * tol / Cξ) ^ 2) = (Cξ / (θ * tol)) ^ 2 := by rw [div_pow, div_pow]; field_simp

/-- Closed-form expression for the continuous optimal MLMC computational work. -/
theorem mlmcContinuousWork_eq {L : ℕ} (θ Cξ tol : ℝ)
    {V W : ℕ → ℝ} (hV : ∀ ℓ ≤ L, 0 ≤ V ℓ) (hW : ∀ ℓ ≤ L, 0 ≤ W ℓ) :
    mlmcContinuousWork L θ Cξ tol V W =
      (Cξ / (θ * tol)) ^ 2 * (∑ ℓ ∈ range (L + 1), Real.sqrt (W ℓ * V ℓ)) ^ 2 := by
  rw [mlmcContinuousWork_apply, mlmcOptSampleReal_eq_fn,
    mlmcTotalCost_mlmcOptimalSampleReal_eq (2 * (θ * tol / Cξ) ^ 2)
      (fun ℓ hℓ ↦ hV ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hW ℓ (Nat.lt_succ_iff.mp hℓ)),
    two_div_two_mul_sq]
  congr 2; exact sum_congr rfl fun ℓ _ ↦ by rw [mul_comm]

/-- Global Cauchy–Schwarz optimality of `mlmcOptSampleReal` subject to `mlmcStatConstraint`. -/
theorem mlmcContinuousWork_le_of_mlmcStatConstraint {L : ℕ} {θ Cξ tol : ℝ}
    (hθ : 0 < θ) (hCξ : 0 < Cξ) (htol : 0 < tol)
    {M V W : ℕ → ℝ} (hV : ∀ ℓ ≤ L, 0 ≤ V ℓ) (hW : ∀ ℓ ≤ L, 0 ≤ W ℓ)
    (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hstat : mlmcStatConstraint L M V θ Cξ tol) :
    mlmcContinuousWork L θ Cξ tol V W ≤ mlmcTotalCost (L + 1) M W := by
  rw [mlmcContinuousWork_apply, mlmcOptSampleReal_eq_fn]; rw [mlmcStatConstraint_iff] at hstat
  exact mlmcTotalCost_mlmcOptimalSampleReal_le (ε := 2 * (θ * tol / Cξ) ^ 2) (by positivity)
    (fun ℓ hℓ ↦ hV ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hW ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hM ℓ (Nat.lt_succ_iff.mp hℓ)) (by linarith)

/-- Two-term upper bound for the discrete ceiling MLMC computational work. -/
theorem mlmcCeilingWork_le_mlmcWorkUpperBound {L : ℕ} (θ Cξ tol : ℝ)
    {V W : ℕ → ℝ} (hV : ∀ ℓ ≤ L, 0 ≤ V ℓ) (hW : ∀ ℓ ≤ L, 0 ≤ W ℓ) :
    mlmcCeilingWork L θ Cξ tol V W ≤ mlmcWorkUpperBound L θ Cξ tol V W := by
  rw [mlmcCeilingWork_apply, mlmcWorkUpperBound_apply, mlmcOptSampleCount_eq_fn]
  have h := mlmcTotalCost_mlmcOptimalSampleCount_le (L := L + 1) (ε := 2 * (θ * tol / Cξ) ^ 2)
    (by positivity) (fun ℓ hℓ ↦ hV ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hW ℓ (Nat.lt_succ_iff.mp hℓ))
  rw [two_div_two_mul_sq, sum_congr rfl fun ℓ _ ↦ by rw [mul_comm (V ℓ)]] at h; exact h

/-! ### Part 2: Level Selection, Base-`κ` Geometric Sums, and Standard Giles Complexity -/

/-- Choosing `mlmcLevelCount κ q_w c_B θ tol` guarantees the MLMC bias constraint. -/
theorem mlmcBiasConstraint_mlmcLevelCount
    {κ q_s q_w γ c_V c_B c_W θ tol : ℝ} {V B W : ℕ → ℝ}
    (hA : MLMCComplexityAssumption κ q_s q_w γ c_V c_B c_W V B W) (hθ1 : θ < 1) (htol : 0 < tol) :
    mlmcBiasConstraint (B (mlmcLevelCount κ q_w c_B θ tol)) θ tol := by
  rw [mlmcBiasConstraint_iff]
  set L : ℕ := mlmcLevelCount κ q_w c_B θ tol
  have hden : 0 < (1 - θ) * tol := mul_pos (sub_pos.mpr hθ1) htol
  have harg : 0 < c_B / ((1 - θ) * tol) := div_pos hA.hcB hden
  have hκ_pos : 0 < κ := zero_lt_one.trans hA.hκ
  have hceil : Real.logb κ (c_B / ((1 - θ) * tol)) / q_w ≤ (L : ℝ) := by
    simpa [L, mlmcLevelCount_apply] using Nat.le_ceil (Real.logb κ (c_B / ((1 - θ) * tol)) / q_w)
  have hpow : c_B / ((1 - θ) * tol) ≤ κ ^ (q_w * (L : ℝ)) :=
    (Real.rpow_logb hκ_pos hA.hκ.ne' harg).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hA.hκ.le ((div_le_iff₀' hA.hqw).mp hceil))
  calc |B L| ≤ c_B * κ ^ (-q_w * (L : ℝ)) := hA.hB L
    _ = c_B / κ ^ (q_w * (L : ℝ)) := by rw [neg_mul, Real.rpow_neg hκ_pos.le, div_eq_mul_inv]
    _ ≤ c_B / (c_B / ((1 - θ) * tol)) := div_le_div_of_nonneg_left hA.hcB.le harg hpow
    _ = (1 - θ) * tol := by field_simp [hA.hcB.ne', hden.ne']

/-- Power upper bound on `κ ^ (mlmcLevelCount κ q_w c_B θ tol)` for `tol ∈ (0, 1)`. -/
theorem rpow_mlmcLevelCount_le {κ q_w c_B θ tol : ℝ}
    (hκ : 1 < κ) (hqw : 0 < q_w) (hcB : 0 < c_B) (hθ1 : θ < 1) (htol0 : 0 < tol) (htol1 : tol < 1) :
    κ ^ (mlmcLevelCount κ q_w c_B θ tol : ℝ) ≤
      max 1 (κ * (c_B / (1 - θ)) ^ (1 / q_w)) * tol ^ (-(1 / q_w)) := by
  rw [mlmcLevelCount_apply]
  set x : ℝ := Real.logb κ (c_B / ((1 - θ) * tol)) / q_w
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have htol_ge : 1 ≤ tol ^ (-(1 / q_w)) := by
    rw [Real.rpow_neg htol0.le, ← Real.inv_rpow htol0.le]
    exact Real.one_le_rpow ((one_le_inv₀ htol0).mpr htol1.le) (by positivity)
  rcases le_or_gt x 0 with hx | hx
  · rw [Nat.ceil_eq_zero.mpr hx, Nat.cast_zero, Real.rpow_zero]
    exact htol_ge.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have h2 : κ ^ (x + 1) = κ * (c_B / (1 - θ)) ^ (1 / q_w) * tol ^ (-(1 / q_w)) := by
      rw [Real.rpow_add hκ_pos, Real.rpow_one,
        show x = Real.logb κ (c_B / ((1 - θ) * tol)) * (1 / q_w) by simp [x, div_eq_mul_inv],
        Real.rpow_mul hκ_pos.le, Real.rpow_logb hκ_pos hκ.ne' (div_pos hcB (mul_pos h1θ htol0)),
        div_mul_eq_div_div, Real.div_rpow (div_nonneg hcB.le h1θ.le) htol0.le,
        Real.rpow_neg htol0.le, div_eq_mul_inv]; ring
    exact (h2 ▸ Real.rpow_le_rpow_of_exponent_le hκ.le (Nat.ceil_lt_add_one hx.le).le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma one_lt_log_inv_of_mem_Ioo {tol : ℝ} (htol : tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    1 < Real.log tol⁻¹ := by
  have h1 : Real.exp 1 < tol⁻¹ := by
    rw [lt_inv_comm₀ (Real.exp_pos 1) htol.1, ← Real.exp_neg]; exact htol.2
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1

private lemma lt_one_of_mem_Ioo {tol : ℝ} (htol : tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    tol < 1 := htol.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Logarithmic upper bound on `mlmcLevelCount + 1` for `tol ∈ (0, e⁻¹)`. -/
theorem mlmcLevelCount_add_one_le {κ q_w c_B θ : ℝ}
    (hκ : 1 < κ) (hqw : 0 < q_w) (hcB : 0 < c_B) (hθ1 : θ < 1) :
    ∃ K_L > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      (mlmcLevelCount κ q_w c_B θ tol : ℝ) + 1 ≤ K_L * Real.log tol⁻¹ := by
  have hden : 0 < q_w * Real.log κ := mul_pos hqw (Real.log_pos hκ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let A : ℝ := Real.log (c_B / (1 - θ)) / (q_w * Real.log κ)
  refine ⟨max 0 A + 2 + 1 / (q_w * Real.log κ), by positivity, fun tol htol ↦ ?_⟩
  have hlog : 1 < Real.log tol⁻¹ := one_lt_log_inv_of_mem_Ioo htol
  rw [mlmcLevelCount_apply]
  set x : ℝ := Real.logb κ (c_B / ((1 - θ) * tol)) / q_w
  rcases le_or_gt x 0 with hx | hx
  · rw [Nat.ceil_eq_zero.mpr hx, Nat.cast_zero, zero_add]
    have : 0 ≤ 1 / (q_w * Real.log κ) := by positivity
    nlinarith [le_max_left 0 A]
  · have hx_eq : x = A + (1 / (q_w * Real.log κ)) * Real.log tol⁻¹ := by
      simp only [x, A, Real.logb, show c_B / ((1 - θ) * tol) = (c_B / (1 - θ)) * tol⁻¹ by
        rw [div_mul_eq_div_div, div_eq_mul_inv],
        Real.log_mul (div_pos hcB h1θ).ne' (inv_pos.mpr htol.1).ne']; ring
    have hceil : (⌈x⌉₊ : ℝ) + 1 ≤ x + 2 := by linarith [Nat.ceil_lt_add_one hx.le]
    nlinarith [le_max_left 0 A, le_max_right 0 A]

private lemma sum_rpow_eq_geom_sum {κ : ℝ} (hκ : 0 < κ) (r : ℝ) (L : ℕ) :
    ∑ ℓ ∈ range (L + 1), κ ^ (r * (ℓ : ℝ)) = ∑ ℓ ∈ range (L + 1), (κ ^ r) ^ ℓ :=
  sum_congr rfl fun ℓ _ ↦ by rw [Real.rpow_mul hκ.le, Real.rpow_natCast]

private lemma sum_rpow_le_of_neg {κ r : ℝ} (hκ : 1 < κ) (hr : r < 0) (L : ℕ) :
    ∑ ℓ ∈ range (L + 1), κ ^ (r * (ℓ : ℝ)) ≤ (1 - κ ^ r)⁻¹ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have ha_lt : κ ^ r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hκ hr
  rw [sum_rpow_eq_geom_sum hκ_pos, geom_sum_eq ha_lt.ne, inv_eq_one_div,
    show ((κ ^ r) ^ (L + 1) - 1) / (κ ^ r - 1) = (1 - (κ ^ r) ^ (L + 1)) / (1 - κ ^ r) by
      rw [← neg_div_neg_eq]; congr 1 <;> ring]
  exact div_le_div_of_nonneg_right
    (by linarith [pow_nonneg (Real.rpow_pos_of_pos hκ_pos r).le (L + 1)]) (sub_pos.mpr ha_lt).le

private lemma exists_sum_rpow_pos_le {κ q_w c_B θ r : ℝ}
    (hκ : 1 < κ) (hqw : 0 < q_w) (hcB : 0 < c_B) (hθ1 : θ < 1) (hr : 0 < r) :
    ∃ C > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      ∑ ℓ ∈ range (mlmcLevelCount κ q_w c_B θ tol + 1), κ ^ (r * (ℓ : ℝ)) ≤
        C * tol ^ (-(r / q_w)) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have ha_gt : 1 < κ ^ r := Real.one_lt_rpow hκ hr
  set Kκ : ℝ := max 1 (κ * (c_B / (1 - θ)) ^ (1 / q_w))
  have hKκ : 0 < Kκ := zero_lt_one.trans_le (le_max_left _ _)
  have hfac : 0 < κ ^ r / (κ ^ r - 1) := div_pos (zero_lt_one.trans ha_gt) (sub_pos.mpr ha_gt)
  refine ⟨(κ ^ r / (κ ^ r - 1)) * Kκ ^ r, mul_pos hfac (Real.rpow_pos_of_pos hKκ r),
    fun tol htol ↦ ?_⟩
  set L : ℕ := mlmcLevelCount κ q_w c_B θ tol
  have hgeom : ∑ ℓ ∈ range (L + 1), κ ^ (r * (ℓ : ℝ)) ≤
      (κ ^ r / (κ ^ r - 1)) * κ ^ (r * (L : ℝ)) := by
    rw [sum_rpow_eq_geom_sum hκ_pos, geom_sum_eq ha_gt.ne', mul_comm (κ ^ r / _), ← mul_div_assoc,
      mul_comm (κ ^ (r * (L : ℝ))),
      show κ ^ r * κ ^ (r * (L : ℝ)) = (κ ^ r) ^ (L + 1) by
        rw [pow_succ', Real.rpow_mul hκ_pos.le, Real.rpow_natCast]]
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr ha_gt).le
  have hpow : κ ^ (r * (L : ℝ)) ≤ Kκ ^ r * tol ^ (-(r / q_w)) := by
    calc κ ^ (r * (L : ℝ)) = (κ ^ (L : ℝ)) ^ r := by rw [mul_comm, Real.rpow_mul hκ_pos.le]
      _ ≤ (Kκ * tol ^ (-(1 / q_w))) ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hκ_pos.le _)
          (rpow_mlmcLevelCount_le hκ hqw hcB hθ1 htol.1 (lt_one_of_mem_Ioo htol)) hr.le
      _ = Kκ ^ r * tol ^ (-(r / q_w)) := by
          rw [Real.mul_rpow hKκ.le (Real.rpow_nonneg htol.1.le _), ← Real.rpow_mul htol.1.le]
          congr 2; ring
  rw [mul_assoc]; exact hgeom.trans (mul_le_mul_of_nonneg_left hpow hfac.le)

/-- Factorization of the variable-level-0 cost factor into `tol⁻²` times the level-0 work bound. -/
theorem mlmcVarLevel0CostFactor_eq_rpow_mul_workBound
    {q_s q_w γ ε tol : ℝ} (hqw : q_w ≠ 0) (htol : 0 < tol) :
    mlmcVarLevel0CostFactor q_s q_w γ ε tol =
      tol ^ (-(2 : ℝ)) * mlmcVarLevel0WorkBound q_s q_w γ ε tol := by
  simp only [mlmcVarLevel0CostFactor_apply, mlmcVarLevel0WorkBound_apply]
  split_ifs <;> first | rfl | (rw [← Real.rpow_add htol]; congr 1; field_simp [hqw]; ring)

private lemma mlmcVarLevel0WorkBound_zero_le {q_s q_w γ ε tol : ℝ}
    (hε : 0 ≤ ε) (htol : tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    mlmcVarLevel0WorkBound q_s q_w γ 0 tol ≤ mlmcVarLevel0WorkBound q_s q_w γ ε tol := by
  simp only [mlmcVarLevel0WorkBound_apply]
  split_ifs
  · rw [Real.rpow_zero]; exact Real.one_le_rpow (one_lt_log_inv_of_mem_Ioo htol).le hε
  all_goals exact le_rfl

private lemma mlmcVarLevel0WorkBound_nonneg {q_s q_w γ ε tol : ℝ}
    (htol : tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    0 ≤ mlmcVarLevel0WorkBound q_s q_w γ ε tol := by
  have hlog : 0 < Real.log tol⁻¹ := zero_lt_one.trans (one_lt_log_inv_of_mem_Ioo htol)
  have htol0 : 0 < tol := htol.1
  simp only [mlmcVarLevel0WorkBound_apply]
  split_ifs <;> positivity

/-- Ceiling dominance under Giles's rate balance `min(q_s, γ) / 2 ≤ q_w`. -/
theorem rpow_neg_div_le_mlmcVarLevel0CostFactor {q_s q_w γ ε tol : ℝ}
    (hqw : 0 < q_w) (hgiles : min q_s γ / 2 ≤ q_w) (hε : 0 ≤ ε)
    (htol : tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    tol ^ (-(γ / q_w)) ≤ mlmcVarLevel0CostFactor q_s q_w γ ε tol := by
  have htol1 : tol < 1 := lt_one_of_mem_Ioo htol
  have hlog : 1 < Real.log tol⁻¹ := one_lt_log_inv_of_mem_Ioo htol
  have hle2 : γ / 2 ≤ q_w → tol ^ (-(γ / q_w)) ≤ tol ^ (-(2 : ℝ)) := fun hmin ↦ by
    have hdiv : γ / q_w ≤ 2 := (div_le_iff₀ hqw).mpr (by linarith)
    exact Real.rpow_le_rpow_of_exponent_ge htol.1 htol1.le (by linarith)
  simp only [mlmcVarLevel0CostFactor_apply]
  split_ifs with h1 h2
  · have hpow := hle2 (by rwa [min_eq_right h1.le] at hgiles)
    have hlog_pow : 1 ≤ (Real.log tol⁻¹) ^ ε := Real.one_le_rpow hlog.le hε
    nlinarith [Real.rpow_pos_of_pos htol.1 (-(2 : ℝ))]
  · have hpow := hle2 (by rwa [h2, min_self] at hgiles)
    nlinarith [Real.rpow_pos_of_pos htol.1 (-(2 : ℝ)), show 1 ≤ (Real.log tol⁻¹) ^ 2 by nlinarith]
  · have hmin : q_s / 2 ≤ q_w := by
      rwa [min_eq_left (lt_of_le_of_ne (not_lt.mp h1) h2).le] at hgiles
    have hqs_div : q_s / q_w ≤ 2 := (div_le_iff₀ hqw).mpr (by linarith)
    have hrew : 2 * (1 + (γ - q_s) / (2 * q_w)) = 2 + γ / q_w - q_s / q_w := by
      field_simp [hqw.ne']; ring
    exact Real.rpow_le_rpow_of_exponent_ge htol.1 htol1.le (by linarith)

/-- Dominance of the level-0 work bound by the full MLMC cost factor on `(0, e⁻¹)`. -/
theorem mlmcVarLevel0WorkBound_le_mlmcVarLevel0CostFactor {q_s q_w γ ε tol : ℝ}
    (hqw : 0 < q_w) (htol : tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    mlmcVarLevel0WorkBound q_s q_w γ ε tol ≤ mlmcVarLevel0CostFactor q_s q_w γ ε tol := by
  rw [mlmcVarLevel0CostFactor_eq_rpow_mul_workBound hqw.ne' htol.1]
  have h1 : 1 ≤ tol ^ (-(2 : ℝ)) := by
    simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge htol.1 (lt_one_of_mem_Ioo htol).le
      (by norm_num : -(2 : ℝ) ≤ 0)
  nlinarith [mlmcVarLevel0WorkBound_nonneg (q_s := q_s) (q_w := q_w) (γ := γ) (ε := ε) htol]

private lemma exists_sum_sqrt_mul_le
    {κ q_s q_w γ c_V c_B c_W θ : ℝ} {V B W : ℕ → ℝ}
    (hA : MLMCComplexityAssumption κ q_s q_w γ c_V c_B c_W V B W) (hθ1 : θ < 1) :
    ∃ C_S > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      ∑ ℓ ∈ range (mlmcLevelCount κ q_w c_B θ tol + 1), Real.sqrt (V ℓ * W ℓ) ≤
        C_S * Real.sqrt (mlmcVarLevel0WorkBound q_s q_w γ 0 tol) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hA.hκ
  have hsum_le : ∀ L : ℕ, ∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * W ℓ) ≤
      Real.sqrt (c_V * c_W) * ∑ ℓ ∈ range (L + 1), κ ^ (((γ - q_s) / 2) * (ℓ : ℝ)) := fun L ↦ by
    rw [mul_sum]; refine sum_le_sum fun ℓ _ ↦ ?_
    have hprod : V ℓ * W ℓ ≤ (c_V * c_W) * κ ^ ((γ - q_s) * (ℓ : ℝ)) := by
      calc V ℓ * W ℓ ≤ (c_V * κ ^ (-q_s * (ℓ : ℝ))) * (c_W * κ ^ (γ * (ℓ : ℝ))) :=
            mul_le_mul (hA.hV ℓ).2 (hA.hW ℓ).2 (hA.hW ℓ).1
              (mul_nonneg hA.hcV.le (Real.rpow_nonneg hκ_pos.le _))
        _ = (c_V * c_W) * κ ^ ((γ - q_s) * (ℓ : ℝ)) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add hκ_pos]; congr 2; ring
    exact (Real.sqrt_le_sqrt hprod).trans_eq (by
      rw [Real.sqrt_mul (mul_nonneg hA.hcV.le hA.hcW.le), Real.sqrt_eq_rpow (κ ^ _),
        ← Real.rpow_mul hκ_pos.le]; congr 2; ring)
  have hcVW : 0 < Real.sqrt (c_V * c_W) := Real.sqrt_pos.mpr (mul_pos hA.hcV hA.hcW)
  by_cases h1 : γ < q_s
  · have hr : (γ - q_s) / 2 < 0 := by linarith
    refine ⟨Real.sqrt (c_V * c_W) * (1 - κ ^ ((γ - q_s) / 2))⁻¹,
      mul_pos hcVW (inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hA.hκ hr))),
      fun tol _ ↦ ?_⟩
    rw [mlmcVarLevel0WorkBound_apply, ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
      Real.rpow_zero, Real.sqrt_one, mul_one]
    exact (hsum_le _).trans (mul_le_mul_of_nonneg_left (sum_rpow_le_of_neg hA.hκ hr _) hcVW.le)
  · by_cases h2 : q_s = γ
    · obtain ⟨K_L, hKL_pos, hKL⟩ := mlmcLevelCount_add_one_le hA.hκ hA.hqw hA.hcB hθ1
      refine ⟨Real.sqrt (c_V * c_W) * K_L, mul_pos hcVW hKL_pos, fun tol htol ↦ ?_⟩
      rw [mlmcVarLevel0WorkBound_apply, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
        Real.sqrt_sq (zero_lt_one.trans (one_lt_log_inv_of_mem_Ioo htol)).le, mul_assoc]
      have hL : ∑ ℓ ∈ range (mlmcLevelCount κ q_w c_B θ tol + 1), Real.sqrt (V ℓ * W ℓ) ≤
          Real.sqrt (c_V * c_W) * ((mlmcLevelCount κ q_w c_B θ tol : ℝ) + 1) := by
        simpa [show (γ - q_s) / 2 = 0 by linarith] using hsum_le (mlmcLevelCount κ q_w c_B θ tol)
      exact hL.trans (mul_le_mul_of_nonneg_left (hKL tol htol) hcVW.le)
    · have hlt : q_s < γ := lt_of_le_of_ne (not_lt.mp h1) h2
      obtain ⟨C, hC_pos, hC⟩ := exists_sum_rpow_pos_le hA.hκ hA.hqw hA.hcB hθ1
        (show 0 < (γ - q_s) / 2 by linarith)
      refine ⟨Real.sqrt (c_V * c_W) * C, mul_pos hcVW hC_pos, fun tol htol ↦ ?_⟩
      rw [mlmcVarLevel0WorkBound_apply, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
        show Real.sqrt (tol ^ (-((γ - q_s) / q_w))) = tol ^ (-(((γ - q_s) / 2) / q_w)) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htol.1.le]; congr 1; ring, mul_assoc]
      exact (hsum_le _).trans (mul_le_mul_of_nonneg_left (hC tol htol) hcVW.le)

private lemma exists_sum_work_le
    {κ q_s q_w γ c_V c_B c_W θ : ℝ} {V B W : ℕ → ℝ}
    (hA : MLMCComplexityAssumption κ q_s q_w γ c_V c_B c_W V B W) (hθ1 : θ < 1) :
    ∃ C_W > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      ∑ ℓ ∈ range (mlmcLevelCount κ q_w c_B θ tol + 1), W ℓ ≤ C_W * tol ^ (-(γ / q_w)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_sum_rpow_pos_le hA.hκ hA.hqw hA.hcB hθ1 hA.hγ
  refine ⟨c_W * C, mul_pos hA.hcW hC_pos, fun tol htol ↦ ?_⟩
  rw [mul_assoc]
  exact (sum_le_sum fun ℓ _ ↦ (hA.hW ℓ).2).trans
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hC tol htol) hA.hcW.le)

private lemma mlmcCeilingWork_bound_of_sum_bounds
    {q_s q_w γ ε θ Cξ K0 CW tol : ℝ} {L : ℕ} {V W : ℕ → ℝ}
    (hqw : 0 < q_w) (hθ0 : 0 < θ) (htol : tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)))
    (hV : ∀ ℓ ≤ L, 0 ≤ V ℓ) (hW : ∀ ℓ ≤ L, 0 ≤ W ℓ)
    (hS : ∑ ℓ ∈ range (L + 1), Real.sqrt (W ℓ * V ℓ) ≤
      K0 * Real.sqrt (mlmcVarLevel0WorkBound q_s q_w γ ε tol))
    (hWsum : ∑ ℓ ∈ range (L + 1), W ℓ ≤ CW * mlmcVarLevel0CostFactor q_s q_w γ ε tol) :
    mlmcCeilingWork L θ Cξ tol V W ≤
      ((Cξ / θ * K0) ^ 2 + CW) * mlmcVarLevel0CostFactor q_s q_w γ ε tol := by
  have hceil := mlmcCeilingWork_le_mlmcWorkUpperBound (L := L) θ Cξ tol hV hW
  rw [mlmcWorkUpperBound_apply] at hceil
  have hsq : (∑ ℓ ∈ range (L + 1), Real.sqrt (W ℓ * V ℓ)) ^ 2 ≤
      K0 ^ 2 * mlmcVarLevel0WorkBound q_s q_w γ ε tol := by
    have h1 := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hS 2
    rwa [mul_pow, Real.sq_sqrt (mlmcVarLevel0WorkBound_nonneg htol)] at h1
  have hterm1 : (Cξ / (θ * tol)) ^ 2 * (∑ ℓ ∈ range (L + 1), Real.sqrt (W ℓ * V ℓ)) ^ 2 ≤
      (Cξ / θ * K0) ^ 2 * mlmcVarLevel0CostFactor q_s q_w γ ε tol := by
    rw [show (Cξ / (θ * tol)) ^ 2 = (Cξ / θ) ^ 2 * tol ^ (-(2 : ℝ)) by
        rw [Real.rpow_neg htol.1.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        field_simp [hθ0.ne', htol.1.ne'],
      mlmcVarLevel0CostFactor_eq_rpow_mul_workBound hqw.ne' htol.1]
    have hle := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (sq_nonneg (Cξ / θ)) (Real.rpow_nonneg htol.1.le (-(2 : ℝ))))
    linarith [show (Cξ / θ) ^ 2 * tol ^ (-(2 : ℝ)) *
        (K0 ^ 2 * mlmcVarLevel0WorkBound q_s q_w γ ε tol) =
        (Cξ / θ * K0) ^ 2 * (tol ^ (-(2 : ℝ)) * mlmcVarLevel0WorkBound q_s q_w γ ε tol) by ring]
  linarith

/-- Standard Giles MLMC complexity bound for arbitrary geometric base `κ > 1`. -/
theorem giles_complexity_kappa
    {κ q_s q_w γ c_V c_B c_W θ Cξ : ℝ} {V B W : ℕ → ℝ}
    (hA : MLMCComplexityAssumption κ q_s q_w γ c_V c_B c_W V B W)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCξ : 0 < Cξ) :
    ∃ C > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcCeilingWork (mlmcLevelCount κ q_w c_B θ tol) θ Cξ tol V W ≤
        C * mlmcVarLevel0CostFactor q_s q_w γ 0 tol := by
  obtain ⟨C_S, _, hCS⟩ := exists_sum_sqrt_mul_le hA hθ1
  obtain ⟨C_W, hCW_pos, hCW⟩ := exists_sum_work_le hA hθ1
  refine ⟨(Cξ / θ * C_S) ^ 2 + C_W, by positivity, fun tol htol ↦ ?_⟩
  exact mlmcCeilingWork_bound_of_sum_bounds hA.hqw hθ0 htol
    (fun ℓ _ ↦ (hA.hV ℓ).1) (fun ℓ _ ↦ (hA.hW ℓ).1)
    (by simpa only [mul_comm (W _)] using hCS tol htol)
    ((hCW tol htol).trans (mul_le_mul_of_nonneg_left
      (rpow_neg_div_le_mlmcVarLevel0CostFactor hA.hqw hA.hgiles le_rfl htol) hCW_pos.le))

/-! ### Part 3: MLMC Complexity with Variable Level 0 -/

private lemma sum_Ico_le_sum_range {f : ℕ → ℝ} {a b : ℕ} (hf : ∀ ℓ, 0 ≤ f ℓ) :
    ∑ ℓ ∈ Ico a b, f ℓ ≤ ∑ ℓ ∈ range b, f ℓ :=
  sum_le_sum_of_subset_of_nonneg (fun _ hℓ ↦ mem_range.mpr (mem_Ico.mp hℓ).2) (fun ℓ _ _ ↦ hf ℓ)

private lemma sum_shift_Ico (f : ℕ → ℝ) (k a b : ℕ) :
    ∑ j ∈ Ico a b, f (k + j) = ∑ ℓ ∈ Ico (k + a) (k + b), f ℓ :=
  sum_nbij' (fun j ↦ k + j) (fun ℓ ↦ ℓ - k)
    (fun j hj ↦ by rw [mem_Ico] at hj ⊢; omega) (fun ℓ hℓ ↦ by rw [mem_Ico] at hℓ ⊢; omega)
    (fun _ _ ↦ by omega) (fun ℓ hℓ ↦ by rw [mem_Ico] at hℓ; omega) (fun _ _ ↦ rfl)

/-- Algebraic equivalence governing the relative increase of the MLMC work sum when dropping
levels `0, ..., k - 1` and replacing level `k` variance by `Vhat`. -/
theorem mlmc_relative_increase_iff {V W : ℕ → ℝ} {Vhat K : ℝ} {k L : ℕ} (hk : k ≤ L) :
    Real.sqrt (Vhat * W k) + ∑ ℓ ∈ Ico (k + 1) (L + 1), Real.sqrt (V ℓ * W ℓ) ≤
        K * ∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * W ℓ) ↔
      Real.sqrt (Vhat * W k) ≤
        (K - 1) * ∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * W ℓ) +
          ∑ ℓ ∈ range (k + 1), Real.sqrt (V ℓ * W ℓ) := by
  have hsplit := sum_range_add_sum_Ico (fun ℓ ↦ Real.sqrt (V ℓ * W ℓ)) (Nat.succ_le_succ hk)
  constructor <;> intro h <;> linarith

/-- Relative-increase bound in the growing-product regime `q_s < γ`. -/
theorem relative_increase_of_qs_lt_gamma {V W : ℕ → ℝ} {Vhat Chat : ℝ} {k L : ℕ}
    (hk : k ≤ L) (hVhat : 0 ≤ Vhat) (hChat : 0 ≤ Chat) (hWk : W k ≤ Chat ^ 2 * V L * W L) :
    Real.sqrt (Vhat * W k) + ∑ ℓ ∈ Ico (k + 1) (L + 1), Real.sqrt (V ℓ * W ℓ) ≤
      (1 + Chat * Real.sqrt Vhat) * ∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * W ℓ) := by
  rw [mlmc_relative_increase_iff hk]
  have h1 : Real.sqrt (Vhat * W k) ≤ Chat * Real.sqrt Vhat * Real.sqrt (V L * W L) := by
    calc Real.sqrt (Vhat * W k) ≤ Real.sqrt ((Chat ^ 2 * Vhat) * (V L * W L)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Chat * Real.sqrt Vhat * Real.sqrt (V L * W L) := by
          rw [Real.sqrt_mul (mul_nonneg (sq_nonneg Chat) hVhat), Real.sqrt_mul (sq_nonneg Chat),
            Real.sqrt_sq hChat]
  have hL_le : Real.sqrt (V L * W L) ≤ ∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * W ℓ) :=
    single_le_sum (f := fun ℓ ↦ Real.sqrt (V ℓ * W ℓ)) (fun _ _ ↦ Real.sqrt_nonneg _)
      (mem_range.mpr (Nat.lt_succ_self L))
  have hk_nn : 0 ≤ ∑ ℓ ∈ range (k + 1), Real.sqrt (V ℓ * W ℓ) :=
    sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  linarith [mul_le_mul_of_nonneg_left hL_le (mul_nonneg hChat (Real.sqrt_nonneg Vhat))]

/-- Relative-increase bound in the balanced regime `q_s = γ`. -/
theorem relative_increase_of_qs_eq_gamma {V W : ℕ → ℝ} {Vhat Chat : ℝ} {k L : ℕ}
    (hk : k ≤ L) (hVhat : 0 ≤ Vhat) (hChat : 0 ≤ Chat) (hVW1 : 0 < V 1 * W 1)
    (hsum : ∑ ℓ ∈ Ico 1 (L + 1), Real.sqrt (V ℓ * W ℓ) = (L : ℝ) * Real.sqrt (V 1 * W 1))
    (hWk : W k ≤ (Chat * (L : ℝ)) ^ 2) :
    Real.sqrt (Vhat * W k) + ∑ ℓ ∈ Ico (k + 1) (L + 1), Real.sqrt (V ℓ * W ℓ) ≤
      (1 + Chat * Real.sqrt (Vhat / (V 1 * W 1))) *
        ∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * W ℓ) := by
  rw [mlmc_relative_increase_iff hk]
  have hsqrt1 : 0 < Real.sqrt (V 1 * W 1) := Real.sqrt_pos.mpr hVW1
  have h1 : Real.sqrt (Vhat * W k) ≤
      Chat * Real.sqrt (Vhat / (V 1 * W 1)) * ∑ ℓ ∈ Ico 1 (L + 1), Real.sqrt (V ℓ * W ℓ) := by
    rw [hsum]
    calc Real.sqrt (Vhat * W k) ≤ Real.sqrt (Vhat * (Chat * (L : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hWk hVhat)
      _ = Real.sqrt Vhat * (Chat * (L : ℝ)) := by
          rw [Real.sqrt_mul hVhat, Real.sqrt_sq (mul_nonneg hChat (Nat.cast_nonneg L))]
      _ = Chat * Real.sqrt (Vhat / (V 1 * W 1)) * ((L : ℝ) * Real.sqrt (V 1 * W 1)) := by
          rw [Real.sqrt_div hVhat]; field_simp [hsqrt1.ne']
  have hsub := sum_Ico_le_sum_range (a := 1) (b := L + 1) (fun ℓ ↦ Real.sqrt_nonneg (V ℓ * W ℓ))
  have hk_nn : 0 ≤ ∑ ℓ ∈ range (k + 1), Real.sqrt (V ℓ * W ℓ) :=
    sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hfac_nn := mul_nonneg hChat (Real.sqrt_nonneg (Vhat / (V 1 * W 1)))
  linarith [mul_le_mul_of_nonneg_left hsub hfac_nn]

/-- Relative-increase bound in the summable regime `q_s > γ`. -/
theorem relative_increase_of_qs_gt_gamma {V W : ℕ → ℝ} {f : ℝ → ℝ} {Vhat K tol : ℝ} {k L : ℕ}
    (hVhat : 0 ≤ Vhat) (hf1 : 1 ≤ f tol⁻¹) (hWk : W k ≤ f tol⁻¹)
    (hK : Real.sqrt Vhat ≤ (K - 1) * ∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * W ℓ)) :
    Real.sqrt (Vhat * W k) + ∑ ℓ ∈ Ico (k + 1) (L + 1), Real.sqrt (V ℓ * W ℓ) ≤
      K * Real.sqrt (f tol⁻¹) * ∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * W ℓ) := by
  have h1 : Real.sqrt (Vhat * W k) ≤
      (K - 1) * Real.sqrt (f tol⁻¹) * ∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * W ℓ) := by
    have hle := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hWk hVhat)).trans_eq
      (Real.sqrt_mul hVhat _)
    linarith [mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg (f tol⁻¹))]
  have h2 := (sum_Ico_le_sum_range (a := k + 1) (b := L + 1)
      (fun ℓ ↦ Real.sqrt_nonneg (V ℓ * W ℓ))).trans
    (le_mul_of_one_le_left (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt hf1))
  linarith

private lemma mlmc_var_level0_core
    {κ q_s q_w γ c_V c_B c_W ε θ Cξ V0_cap c_W0 : ℝ}
    {V B W : ℕ → ℝ} {V0 W0 : ℝ → ℝ} {k : ℝ → ℕ}
    (hA : MLMCComplexityAssumption κ q_s q_w γ c_V c_B c_W V B W)
    (hε : 0 ≤ ε) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCξ : 0 < Cξ)
    (hV0_cap : 0 < V0_cap) (hcW0 : 0 < c_W0)
    (hk : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), k tol ≤ mlmcLevelCount κ q_w c_B θ tol)
    (hV0 : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), 0 ≤ V0 tol ∧ V0 tol ≤ V0_cap)
    (hW0 : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      0 ≤ W0 tol ∧ W0 tol ≤ c_W0 * mlmcVarLevel0WorkBound q_s q_w γ ε tol) :
    let L := fun tol ↦ mlmcLevelCount κ q_w c_B θ tol
    let V_eff := fun tol j ↦ if j = 0 then V0 tol else V (k tol + j)
    let W_eff := fun tol j ↦ if j = 0 then W0 tol else W (k tol + j)
    ∃ C_tot > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcBiasConstraint (B (L tol)) θ tol ∧
        mlmcCeilingWork (L tol - k tol) θ Cξ tol (V_eff tol) (W_eff tol) ≤
          C_tot * mlmcVarLevel0CostFactor q_s q_w γ ε tol := by
  intro L V_eff W_eff
  obtain ⟨C_S, hCS_pos, hCS⟩ := exists_sum_sqrt_mul_le hA hθ1
  obtain ⟨C_W, hCW_pos, hCW⟩ := exists_sum_work_le hA hθ1
  refine ⟨(Cξ / θ * (Real.sqrt (c_W0 * V0_cap) + C_S)) ^ 2 + (c_W0 + C_W), by positivity,
    fun tol htol ↦ ⟨mlmcBiasConstraint_mlmcLevelCount hA hθ1 htol.1, ?_⟩⟩
  have hk_le : k tol ≤ L tol := hk tol htol
  have hadd : k tol + (L tol - k tol + 1) = L tol + 1 := by omega
  refine mlmcCeilingWork_bound_of_sum_bounds hA.hqw hθ0 htol
    (fun j _ ↦ by dsimp only [V_eff]; split_ifs; exacts [(hV0 tol htol).1, (hA.hV _).1])
    (fun j _ ↦ by dsimp only [W_eff]; split_ifs; exacts [(hW0 tol htol).1, (hA.hW _).1]) ?_ ?_
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos (L tol - k tol))]
    have h0 : Real.sqrt (W_eff tol 0 * V_eff tol 0) ≤
        Real.sqrt (c_W0 * V0_cap) * Real.sqrt (mlmcVarLevel0WorkBound q_s q_w γ ε tol) := by
      simp only [V_eff, W_eff, ↓reduceIte]
      have hprod : W0 tol * V0 tol ≤ (c_W0 * V0_cap) * mlmcVarLevel0WorkBound q_s q_w γ ε tol := by
        have := mul_le_mul (hW0 tol htol).2 (hV0 tol htol).2 (hV0 tol htol).1
          (mul_nonneg hcW0.le (mlmcVarLevel0WorkBound_nonneg htol)); linarith
      exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_mul (mul_nonneg hcW0.le hV0_cap.le) _)
    have hcongr : ∑ j ∈ Ico 1 (L tol - k tol + 1), Real.sqrt (W_eff tol j * V_eff tol j) =
        ∑ ℓ ∈ Ico (k tol + 1) (L tol + 1), Real.sqrt (V ℓ * W ℓ) := by
      rw [← hadd, ← sum_shift_Ico (fun ℓ ↦ Real.sqrt (V ℓ * W ℓ)) (k tol) 1 (L tol - k tol + 1)]
      exact sum_congr rfl fun j hj ↦ by
        simp only [V_eff, W_eff, show j ≠ 0 by have := (mem_Ico.mp hj).1; omega,
          ↓reduceIte, mul_comm]
    have htail := hcongr.trans_le (((sum_Ico_le_sum_range (a := k tol + 1)
        fun ℓ ↦ Real.sqrt_nonneg (V ℓ * W ℓ)).trans (hCS tol htol)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mlmcVarLevel0WorkBound_zero_le hε htol))
        hCS_pos.le))
    linarith
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos (L tol - k tol))]
    have h0 : W_eff tol 0 ≤ c_W0 * mlmcVarLevel0CostFactor q_s q_w γ ε tol := by
      simp only [W_eff, ↓reduceIte]
      exact (hW0 tol htol).2.trans (mul_le_mul_of_nonneg_left
        (mlmcVarLevel0WorkBound_le_mlmcVarLevel0CostFactor hA.hqw htol) hcW0.le)
    have hcongr : ∑ j ∈ Ico 1 (L tol - k tol + 1), W_eff tol j =
        ∑ ℓ ∈ Ico (k tol + 1) (L tol + 1), W ℓ := by
      rw [← hadd, ← sum_shift_Ico W (k tol) 1 (L tol - k tol + 1)]
      exact sum_congr rfl fun j hj ↦ by
        simp only [W_eff, show j ≠ 0 by have := (mem_Ico.mp hj).1; omega, ↓reduceIte]
    have htail := hcongr.trans_le (((sum_Ico_le_sum_range (a := k tol + 1)
        fun ℓ ↦ (hA.hW ℓ).1).trans (hCW tol htol)).trans
      (mul_le_mul_of_nonneg_left
        (rpow_neg_div_le_mlmcVarLevel0CostFactor hA.hqw hA.hgiles hε htol) hCW_pos.le))
    linarith

/-- MLMC complexity with variable level 0: allowing uniformly bounded base-level variance
`V0(tol)` and growing base-level work `W0(tol) ≤ c_W0 * mlmcVarLevel0WorkBound` yields total
discrete MLMC work bounded by `C_tot * mlmcVarLevel0CostFactor`. -/
theorem thm_mlmc_complexity_variable_level0
    {κ q_s q_w γ c_V c_B c_W ε θ Cξ V0_cap c_W0 : ℝ}
    {V B W : ℕ → ℝ} {V0 W0 : ℝ → ℝ}
    (hA : MLMCComplexityAssumption κ q_s q_w γ c_V c_B c_W V B W)
    (hε : 0 ≤ ε) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCξ : 0 < Cξ)
    (hV0_cap : 0 < V0_cap) (hcW0 : 0 < c_W0)
    (hV0 : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), 0 ≤ V0 tol ∧ V0 tol ≤ V0_cap)
    (hW0 : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      0 ≤ W0 tol ∧ W0 tol ≤ c_W0 * mlmcVarLevel0WorkBound q_s q_w γ ε tol) :
    let L := fun tol ↦ mlmcLevelCount κ q_w c_B θ tol
    let V_var := fun tol ℓ ↦ if ℓ = 0 then V0 tol else V ℓ
    let W_var := fun tol ℓ ↦ if ℓ = 0 then W0 tol else W ℓ
    ∃ C_tot > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcBiasConstraint (B (L tol)) θ tol ∧
        mlmcCeilingWork (L tol) θ Cξ tol (V_var tol) (W_var tol) ≤
          C_tot * mlmcVarLevel0CostFactor q_s q_w γ ε tol := by
  simpa using mlmc_var_level0_core hA hε hθ0 hθ1 hCξ hV0_cap hcW0
    (k := fun _ ↦ 0) (fun _ _ ↦ Nat.zero_le _) hV0 hW0

/-- Dropped-level formulation of variable-level-0 MLMC complexity: dropping the first `k(tol)`
levels (`k(tol) ≤ L(tol)`) and using single-level variance `Vhat(tol)` at the new coarsest level
preserves the same asymptotic complexity bound. -/
theorem thm_mlmc_complexity_dropped_levels
    {κ q_s q_w γ c_V c_B c_W ε θ Cξ V0_cap c_W0 : ℝ}
    {V B W : ℕ → ℝ} {Vhat : ℝ → ℝ} {k : ℝ → ℕ}
    (hA : MLMCComplexityAssumption κ q_s q_w γ c_V c_B c_W V B W)
    (hε : 0 ≤ ε) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCξ : 0 < Cξ)
    (hV0_cap : 0 < V0_cap) (hcW0 : 0 < c_W0)
    (hk : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), k tol ≤ mlmcLevelCount κ q_w c_B θ tol)
    (hVhat : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), 0 ≤ Vhat tol ∧ Vhat tol ≤ V0_cap)
    (hWk : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      0 ≤ W (k tol) ∧ W (k tol) ≤ c_W0 * mlmcVarLevel0WorkBound q_s q_w γ ε tol) :
    let L := fun tol ↦ mlmcLevelCount κ q_w c_B θ tol
    let V_shift := fun tol j ↦ if j = 0 then Vhat tol else V (k tol + j)
    let W_shift := fun tol j ↦ W (k tol + j)
    ∃ C_tot > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcBiasConstraint (B (L tol)) θ tol ∧
        mlmcCeilingWork (L tol - k tol) θ Cξ tol (V_shift tol) (W_shift tol) ≤
          C_tot * mlmcVarLevel0CostFactor q_s q_w γ ε tol := by
  have h := mlmc_var_level0_core hA hε hθ0 hθ1 hCξ hV0_cap hcW0 hk hVhat hWk
  have hW_eq : ∀ tol, (fun j ↦ if j = 0 then W (k tol) else W (k tol + j)) =
      fun j ↦ W (k tol + j) := fun tol ↦ funext fun j ↦ by split_ifs with hj <;> simp [hj]
  simpa [hW_eq] using h

/-- Probability-space instantiation of variable-level-0 MLMC complexity for
`ProbabilityTheory.randomMLMCEstimator`, certifying unbiasedness with respect to `qHat (L tol)`,
the bias constraint, the statistical variance constraint, and the asymptotic work bound. -/
theorem thm_mlmc_variable_level0_randomEstimator
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {κ q_s q_w γ c_V c_B c_W ε θ Cξ V0_cap c_W0 : ℝ}
    {V B W : ℕ → ℝ} {V0 W0 : ℝ → ℝ}
    {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {Y : ℝ → ℕ → ℕ → Ω → ℝ}
    (hA : MLMCComplexityAssumption κ q_s q_w γ c_V c_B c_W V B W)
    (hε : 0 ≤ ε) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCξ : 0 < Cξ)
    (hV0_cap : 0 < V0_cap) (hcW0 : 0 < c_W0)
    (hV_pos : ∀ ℓ, 0 < V ℓ) (hW_pos : ∀ ℓ, 0 < W ℓ)
    (hV0 : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), 0 < V0 tol ∧ V0 tol ≤ V0_cap)
    (hW0 : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      0 < W0 tol ∧ W0 tol ≤ c_W0 * mlmcVarLevel0WorkBound q_s q_w γ ε tol)
    (hintQHat : ∀ ℓ, Integrable (qHat ℓ) μ)
    (hB_eq : ∀ ℓ, B ℓ = (∫ ω, Q ω ∂μ) - ∫ ω, qHat ℓ ω ∂μ)
    (hY : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      let L := mlmcLevelCount κ q_w c_B θ tol
      let V_var := fun ℓ ↦ if ℓ = 0 then V0 tol else V ℓ
      let N := mlmcOptSampleCount L θ Cξ tol V_var (fun ℓ ↦ if ℓ = 0 then W0 tol else W ℓ)
      (∀ ℓ ≤ L, ∀ n < N ℓ, MemLp (Y tol ℓ n) 2 μ) ∧
      (↑((range (L + 1)).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
        (fun p q ↦ IndepFun (Y tol p.1 p.2) (Y tol q.1 q.2) μ) ∧
      (∀ ℓ ≤ L, ∀ n < N ℓ, ∫ ω, Y tol ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ) ∧
      (∀ ℓ ≤ L, ∀ n < N ℓ, variance (Y tol ℓ n) μ = V_var ℓ)) :
    let L := fun tol ↦ mlmcLevelCount κ q_w c_B θ tol
    let V_var := fun tol ℓ ↦ if ℓ = 0 then V0 tol else V ℓ
    let W_var := fun tol ℓ ↦ if ℓ = 0 then W0 tol else W ℓ
    let N := fun tol ↦ mlmcOptSampleCount (L tol) θ Cξ tol (V_var tol) (W_var tol)
    ∃ C_tot > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      (∫ ω, randomMLMCEstimator (L tol + 1) (N tol) (Y tol) ω ∂μ = ∫ ω, qHat (L tol) ω ∂μ) ∧
      mlmcBiasConstraint ((∫ ω, Q ω ∂μ) - ∫ ω, qHat (L tol) ω ∂μ) θ tol ∧
      variance (randomMLMCEstimator (L tol + 1) (N tol) (Y tol)) μ ≤ (θ * tol / Cξ) ^ 2 ∧
      mlmcCeilingWork (L tol) θ Cξ tol (V_var tol) (W_var tol) ≤
        C_tot * mlmcVarLevel0CostFactor q_s q_w γ ε tol := by
  intro L V_var W_var N
  obtain ⟨C_tot, hC_pos, hC⟩ := thm_mlmc_complexity_variable_level0 hA hε hθ0 hθ1 hCξ hV0_cap hcW0
    (fun tol htol ↦ ⟨(hV0 tol htol).1.le, (hV0 tol htol).2⟩)
    (fun tol htol ↦ ⟨(hW0 tol htol).1.le, (hW0 tol htol).2⟩)
  refine ⟨C_tot, hC_pos, fun tol htol ↦ ?_⟩
  obtain ⟨hmem, hindep, hmean, hvar⟩ := hY tol htol
  have hVv_pos : ∀ ℓ ≤ L tol, 0 < V_var tol ℓ := fun ℓ _ ↦ by
    dsimp only [V_var]; split_ifs; exacts [(hV0 tol htol).1, hV_pos ℓ]
  have hWv_pos : ∀ ℓ ≤ L tol, 0 < W_var tol ℓ := fun ℓ _ ↦ by
    dsimp only [W_var]; split_ifs; exacts [(hW0 tol htol).1, hW_pos ℓ]
  have hN_pos : ∀ ℓ ≤ L tol, 0 < N tol ℓ :=
    fun ℓ hℓ ↦ mlmcOptSampleCount_pos hθ0 hCξ htol.1 hVv_pos hWv_pos hℓ
  have hstat := mlmcStatConstraint_mlmcOptSampleCount hθ0 hCξ htol.1 hVv_pos hWv_pos
  rw [mlmcStatConstraint_iff] at hstat
  obtain ⟨hbias, hwork⟩ := hC tol htol
  rw [hB_eq (L tol)] at hbias
  exact ⟨mlmc_randomEstimator_expectation hN_pos (fun ℓ _ ↦ hintQHat ℓ)
      (fun ℓ hℓ n hn ↦ (hmem ℓ hℓ n hn).integrable one_le_two) hmean,
    hbias, (mlmc_randomEstimator_variance hN_pos hmem hindep hvar).le.trans hstat, hwork⟩

/-- Concrete three-regime non-vacuity witness for `thm_mlmc_complexity_variable_level0` with
`κ = 2`, `q_s = 2`, `q_w = 1`, `ε = 1 / 2`, growing `W0(tol)`, and `γ ∈ {1, 2, 3}`. -/
theorem thm_mlmc_complexity_variable_level0_nonvacuous :
    ∀ γ ∈ ({(1 : ℝ), 2, 3} : Set ℝ),
      let L := fun tol ↦ mlmcLevelCount 2 1 1 (1 / 2) tol
      let V_var : ℝ → ℕ → ℝ := fun _ ℓ ↦ if ℓ = 0 then 1 else (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ))
      let W_var : ℝ → ℕ → ℝ := fun tol ℓ ↦
        if ℓ = 0 then mlmcVarLevel0WorkBound 2 1 γ (1 / 2) tol else (2 : ℝ) ^ (γ * (ℓ : ℝ))
      ∃ C_tot > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
        mlmcBiasConstraint ((2 : ℝ) ^ (-(1 : ℝ) * (L tol : ℝ))) (1 / 2) tol ∧
          mlmcCeilingWork (L tol) (1 / 2) 1 tol (V_var tol) (W_var tol) ≤
            C_tot * mlmcVarLevel0CostFactor 2 1 γ (1 / 2) tol := by
  intro γ hγ
  have hγ_pos : 0 < γ := by rcases hγ with rfl | rfl | rfl <;> norm_num
  have hA : MLMCComplexityAssumption 2 2 1 γ 1 1 1
      (fun ℓ ↦ (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ))) (fun ℓ ↦ (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ)))
      (fun ℓ ↦ (2 : ℝ) ^ (γ * (ℓ : ℝ))) :=
    { hκ := by norm_num, hqs := by norm_num, hqw := by norm_num, hγ := hγ_pos
      hgiles := by linarith [min_le_left (2 : ℝ) γ]
      hcV := by norm_num, hcB := by norm_num, hcW := by norm_num
      hV := fun ℓ ↦ ⟨Real.rpow_nonneg (by norm_num) _, by simp⟩
      hB := fun ℓ ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]; simp
      hW := fun ℓ ↦ ⟨Real.rpow_nonneg (by norm_num) _, by simp⟩ }
  exact thm_mlmc_complexity_variable_level0 hA (ε := 1 / 2) (θ := 1 / 2) (Cξ := 1)
    (V0_cap := 1) (c_W0 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ _ ↦ ⟨by norm_num, le_rfl⟩)
    (fun tol htol ↦ ⟨mlmcVarLevel0WorkBound_nonneg (q_s := 2) (q_w := 1) (γ := γ) (ε := 1 / 2)
      htol, by simp⟩)

/-! ### Part 4: Deterministic FEM Complexity and Slowly Vanishing Base Tolerance -/

/-- Repaired deterministic FEM complexity with `q_w = 2`, `q_s = 4`, and per-sample cost
`h^{-(d * γ)}`, together with strict improvement over the Monte Carlo exponent `2 + d γ / 2`. -/
theorem remark1_deterministic_fem_complexity {d γ tol : ℝ} (hd : 0 < d) (hγ : 0 < γ) :
    mlmcVarLevel0CostFactor 4 2 (d * γ) 0 tol =
      tol ^ (-(max 2 (d * γ / 2))) * (Real.log tol⁻¹) ^ (if d * γ = 4 then (2 : ℕ) else 0) ∧
    max 2 (d * γ / 2) < 2 + d * γ / 2 := by
  have hdγ : 0 < d * γ := mul_pos hd hγ
  refine ⟨?_, max_lt (by linarith) (by linarith)⟩
  simp only [mlmcVarLevel0CostFactor_apply]
  rcases lt_trichotomy (d * γ) 4 with hlt | heq | hgt
  · simp [hlt, hlt.ne, max_eq_left (by linarith : d * γ / 2 ≤ 2)]
  · simp [heq, max_eq_left (by norm_num : (4 : ℝ) / 2 ≤ 2)]
  · simp only [not_lt.mpr hgt.le, hgt.ne, hgt.ne', ↓reduceIte, pow_zero, mul_one,
      max_eq_right (by linarith : (2 : ℝ) ≤ d * γ / 2)]
    congr 1; ring

/-- Erratum counterexample to the literal `h^{-(d + γ)}` exponent typo in the deterministic FEM
remark: at `d = 2, γ = 3` the literal exponent gives `5 / 2 ≠ 3 = max(2, d γ / 2)` and a distinct
cost factor at `tol = 1 / 2`, while at `d = 3, γ = 1` it gives `d + γ = 4 ≠ 3 = d * γ`. -/
theorem remark1_work_exponent_typo_counterexample :
    (2 * (1 + (((2 : ℝ) + 3) - 4) / (2 * 2)) = 5 / 2 ∧
      (5 / 2 : ℝ) ≠ max 2 ((2 : ℝ) * 3 / 2)) ∧
    mlmcVarLevel0CostFactor 4 2 ((2 : ℝ) + 3) 0 (1 / 2) ≠
      mlmcVarLevel0CostFactor 4 2 ((2 : ℝ) * 3) 0 (1 / 2) ∧
    ((3 : ℝ) + 1 = 4 ∧ (3 : ℝ) * 1 ≠ 4) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ⟨by norm_num, by norm_num⟩⟩
  simp only [mlmcVarLevel0CostFactor_apply]
  split_ifs <;> try linarith
  exact (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)).ne

/-- Specialization of variable-level-0 MLMC complexity to the adaptive hierarchy parameters
`κ = C⁻¹`, `q_s = 2`, `q_w = 1`, `γ = d / p` with slowly vanishing `tol₀(tol) → 0`. -/
theorem remark3_slowly_vanishing_tol0 {C d p c_V c_B c_W e₂ ε θ Cξ V0_cap c_W0 : ℝ}
    {V B W : ℕ → ℝ} {V0 tol₀ : ℝ → ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hd : 0 < d) (hp : 0 < p) (he₂ : 0 < e₂) (hε : 0 ≤ ε)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCξ : 0 < Cξ) (hV0_cap : 0 < V0_cap) (hcW0 : 0 < c_W0)
    (hcV : 0 < c_V) (hcB : 0 < c_B) (hcW : 0 < c_W)
    (hV : ∀ ℓ, 0 ≤ V ℓ ∧ V ℓ ≤ c_V * C⁻¹ ^ (-(2 : ℝ) * (ℓ : ℝ)))
    (hB : ∀ ℓ, |B ℓ| ≤ c_B * C⁻¹ ^ (-(1 : ℝ) * (ℓ : ℝ)))
    (hW : ∀ ℓ, 0 ≤ W ℓ ∧ W ℓ ≤ c_W * C⁻¹ ^ ((d / p) * (ℓ : ℝ)))
    (hV0 : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), 0 ≤ V0 tol ∧ V0 tol ≤ V0_cap)
    (htol₀_pos : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), 0 < tol₀ tol)
    (hW0 : ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      e₂ * (tol₀ tol) ^ (-(d / p)) ≤ c_W0 * mlmcVarLevel0WorkBound 2 1 (d / p) ε tol) :
    let L := fun tol ↦ mlmcLevelCount C⁻¹ 1 c_B θ tol
    let V_var := fun tol ℓ ↦ if ℓ = 0 then V0 tol else V ℓ
    let W_var := fun tol ℓ ↦ if ℓ = 0 then e₂ * (tol₀ tol) ^ (-(d / p)) else W ℓ
    ∃ C_tot > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcBiasConstraint (B (L tol)) θ tol ∧
        mlmcCeilingWork (L tol) θ Cξ tol (V_var tol) (W_var tol) ≤ C_tot *
          (if d < 2 * p then tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ ε
           else if d = 2 * p then tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2
           else tol ^ (-(d / p))) := by
  intro L V_var W_var
  have hA : MLMCComplexityAssumption C⁻¹ 2 1 (d / p) c_V c_B c_W V B W :=
    { hκ := one_lt_inv_iff₀.mpr ⟨hC0, hC1⟩, hqs := by norm_num, hqw := by norm_num
      hγ := div_pos hd hp, hgiles := by linarith [min_le_left (2 : ℝ) (d / p)]
      hcV := hcV, hcB := hcB, hcW := hcW, hV := hV, hB := hB, hW := hW }
  obtain ⟨C_tot, hC_pos, hC⟩ := thm_mlmc_complexity_variable_level0 hA hε hθ0 hθ1 hCξ hV0_cap hcW0
    hV0 (fun tol htol ↦ ⟨mul_nonneg he₂.le (Real.rpow_nonneg (htol₀_pos tol htol).le _),
      hW0 tol htol⟩)
  refine ⟨C_tot, hC_pos, fun tol htol ↦ ?_⟩
  obtain ⟨hbias, hwork⟩ := hC tol htol
  have hcf : mlmcVarLevel0CostFactor 2 1 (d / p) ε tol =
      if d < 2 * p then tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ ε
      else if d = 2 * p then tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2
      else tol ^ (-(d / p)) := by
    simp only [mlmcVarLevel0CostFactor_apply, div_lt_iff₀ hp,
      show (2 : ℝ) = d / p ↔ d = 2 * p by rw [eq_comm, div_eq_iff hp.ne']]
    split_ifs <;> first | rfl | (congr 1; ring)
  exact ⟨hbias, hcf ▸ hwork⟩

end Papers.arxiv_2206_10314

end
