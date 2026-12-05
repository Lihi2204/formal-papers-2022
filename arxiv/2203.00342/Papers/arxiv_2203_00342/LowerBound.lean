module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Adam Ibrahim,
   Baptiste Goujaud, and Ioannis Mitliagkas, "Gradient Descent Is Optimal Under Lower Restricted
   Secant Inequality And Upper Error Bound", arXiv:2203.00342, https://arxiv.org/abs/2203.00342.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00342.Algorithms
public import Papers.arxiv_2203_00342.Defs

import Papers.arxiv_2203_00342.AdversarialTower
import Papers.arxiv_2203_00342.Convergence

/-!
# Worst-Case Lower Bounds and Minimax Optimality

This module formalizes the matching worst-case convergence lower bounds for arbitrary first-order
algorithms on $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ (,
`\eqref{eq:th1}`, `\eqref{eq:th2}`) and the exact minimax optimality of constant-step and
two-phase gradient descent (`\eqref{eq:rem1}`, `\eqref{eq:rem2}`) from Section 5 of
Guille-Escuret, Ibrahim, Goujaud, and Mitliagkas (arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.exists_lower_bound_dist_sq`,
  `Papers.arxiv_2203_00342.exists_lower_bound_grad_norm_sq`,
  `Papers.arxiv_2203_00342.exists_lower_bound_grad_norm_sq_natPow`,
  `Papers.arxiv_2203_00342.lower_bound_lowerRSI_inter_upperEB`,
  `Papers.arxiv_2203_00342.distContractionRatios`,
  `Papers.arxiv_2203_00342.isGreatest_distContractionRatios_gradDescentAlg`,
  `Papers.arxiv_2203_00342.sSup_distContractionRatios_gradDescentAlg`,
  `Papers.arxiv_2203_00342.achievableDistRates`,
  `Papers.arxiv_2203_00342.isLeast_achievableDistRates`,
  `Papers.arxiv_2203_00342.sInf_achievableDistRates`,
  `Papers.arxiv_2203_00342.gradNormContractionRatios`,
  `Papers.arxiv_2203_00342.isGreatest_gradNormContractionRatios_twoPhase`,
  `Papers.arxiv_2203_00342.sSup_gradNormContractionRatios_twoPhase`,
  `Papers.arxiv_2203_00342.achievableGradNormRates`,
  `Papers.arxiv_2203_00342.isLeast_achievableGradNormRates`,
  `Papers.arxiv_2203_00342.sInf_achievableGradNormRates`.

## Source correspondence

- `sections/lower_bound.tex` (, `\eqref{eq:th1}`,
  `\eqref{eq:th2}`, , `\eqref{eq:rem1}`, `\eqref{eq:rem2}`):
  all main declarations above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_00342

/-! ### Worst-Case Lower Bounds on $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ -/

section LowerBoundTheorems

private lemma shifted_quad_witness {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin d) := x₀ - e₀
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (μ / 2) * ‖z - xStar‖ ^ 2
    xStar ≠ x₀ ∧ ‖x₀ - xStar‖ = 1 ∧ gradient f x₀ ≠ 0 ∧ ‖gradient f x₀‖ = μ ∧
      globalMinSet f = {xStar} ∧ f ∈ lowerRSI μ ∩ upperEB L := by
  intro e₀ xStar f
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  have hsub_x₀ : x₀ - xStar = e₀ := sub_sub_cancel x₀ e₀
  have hxStar_ne : xStar ≠ x₀ := fun heq ↦ by
    have h0 : ‖x₀ - xStar‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [hsub_x₀, he₀_norm] at h0; exact one_ne_zero h0
  have hgrad_at : ∀ z : EuclideanSpace ℝ (Fin d), HasGradientAt f (μ • (z - xStar)) z := fun z ↦ by
    simpa only [hilbertProjection_singleton, show 2 * (μ / 2) = μ by ring] using
      hasGradientAt_const_mul_norm_sub_hilbertProjection_sq (Set.singleton_nonempty xStar)
        isClosed_singleton.isComplete (convex_singleton xStar) (μ / 2) z
  have hf_diff : Differentiable ℝ f := fun z ↦ (hgrad_at z).differentiableAt
  have hf_grad : ∀ z, gradient f z = μ • (z - xStar) := fun z ↦ (hgrad_at z).gradient
  have hg₀_norm : ‖gradient f x₀‖ = μ := by
    rw [hf_grad x₀, hsub_x₀, norm_smul, Real.norm_of_nonneg hμ.le, he₀_norm, mul_one]
  have hg₀_ne : gradient f x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hg₀_norm; linarith
  obtain ⟨hmin, hmem⟩ := mem_lowerRSI_inter_upperEB_of_singleton hf_diff hμ (hμ.trans_le hμL)
    (fun z ↦ by rw [hf_grad z, real_inner_smul_left, real_inner_self_eq_norm_sq])
    (fun z ↦ by
      rw [hf_grad z, norm_smul, Real.norm_of_nonneg hμ.le]
      exact mul_le_mul_of_nonneg_right hμL (norm_nonneg _))
  exact ⟨hxStar_ne, by rw [hsub_x₀, he₀_norm], hg₀_ne, hg₀_norm, hmin, hmem⟩

/-- Worst-case initial-distance lower bound on `lowerRSI μ ∩ upperEB L` in dimension `1 ≤ d`: for
any deterministic first-order algorithm `A`, parameters `0 < μ ≤ L`, and starting point `x₀`,
there exist `xStar ≠ x₀` and `f ∈ lowerRSI μ ∩ upperEB L` uniquely globally minimized at `xStar`
such that `(1 - μ ^ 2 / L ^ 2) ^ i * ‖x_0 - x_0^*‖ ^ 2 ≤ ‖x_i - x_i^*‖ ^ 2` for every
`i ≤ d - 1`. -/
theorem exists_lower_bound_dist_sq {d : ℕ} (hd : 1 ≤ d)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (xStar : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (hf : f ∈ lowerRSI μ ∩ upperEB L),
      xStar ≠ x₀ ∧ globalMinSet f = {xStar} ∧
        ∀ i ≤ d - 1,
          (1 - μ ^ 2 / L ^ 2) ^ i *
              ‖firstOrderOrbit A f x₀ 0 -
                  projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                    (firstOrderOrbit A f x₀ 0)‖ ^ 2 ≤
            ‖firstOrderOrbit A f x₀ i -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ i)‖ ^ 2 := by
  by_cases hd2 : 2 ≤ d
  · rcases eq_or_lt_of_le hμL with rfl | hμ_lt_L
    · obtain ⟨hxStar_ne, _, _, _, hmin, hf⟩ := shifted_quad_witness hd hμ le_rfl x₀
      refine ⟨_, _, hf, hxStar_ne, hmin, fun i _ ↦ ?_⟩
      rcases eq_or_ne i 0 with rfl | hi_ne
      · simp
      · rw [div_self (pow_ne_zero 2 hμ.ne'), sub_self, zero_pow hi_ne, zero_mul]; exact sq_nonneg _
    · have hL : 0 < L := hμ.trans hμ_lt_L
      have hα₀ : μ / L ^ 2 ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ))) :=
        ⟨le_rfl, le_max_left _ _⟩
      obtain ⟨xStar, f, hf, hxStar_ne, _, hmin, hdist0, hsteps⟩ :=
        exists_simultaneous_adversarial_objective hd2 hμ hμ_lt_L hα₀ A x₀
      refine ⟨xStar, f, hf, hxStar_ne, hmin, fun i hi ↦ ?_⟩
      let hfc := mem_convexMinClass_of_mem_lowerRSI hf.1
      rw [firstOrderOrbit_zero, projGlobalMin_of_globalMinSet_singleton hfc hmin x₀,
        projGlobalMin_of_globalMinSet_singleton hfc hmin (firstOrderOrbit A f x₀ i)]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
      · simp
      · have hcoef : (μ / L ^ 2 / μ - (μ / L ^ 2) ^ 2) * ‖gradient f x₀‖ ^ 2 *
            (1 - μ ^ 2 / L ^ 2) ^ (i - 1) =
            (1 - μ ^ 2 / L ^ 2) ^ i * (μ / L ^ 2 * ‖gradient f x₀‖ ^ 2 / μ) := by
          conv_rhs => rw [show i = i - 1 + 1 by omega, pow_succ]
          have hμne : μ ≠ 0 := hμ.ne'; have hLne : L ≠ 0 := hL.ne'
          field_simp
        rw [hdist0, ← hcoef]
        exact hsteps i hi_pos hi
  · obtain ⟨hxStar_ne, _, _, _, hmin, hf⟩ := shifted_quad_witness hd hμ hμL x₀
    refine ⟨_, _, hf, hxStar_ne, hmin, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp

private lemma cond_number_sqrt_two_bounds {μ L : ℝ} (hμ : 0 < μ) (hcond : Real.sqrt 2 ≤ L / μ) :
    μ < L ∧ (1 / 2 : ℝ) ≤ 1 - μ ^ 2 / L ^ 2 ∧
      1 / (2 * μ) ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ))) := by
  have hL : 0 < L := by
    have hmul := mul_pos ((Real.sqrt_pos.mpr two_pos).trans_le hcond) hμ
    rwa [div_mul_cancel₀ _ hμ.ne'] at hmul
  have hsq : 2 ≤ L ^ 2 / μ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hcond 2
    rwa [Real.sq_sqrt two_pos.le, div_pow] at h1
  have h2μ_le : 2 * μ ^ 2 ≤ L ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg μ)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hμ.ne')] at hmul
  have hμ_lt_L : μ < L := by nlinarith [sq_pos_of_pos hμ]
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - μ ^ 2 / L ^ 2 := by
    have hdiv_le : μ ^ 2 / L ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hL) two_pos]; linarith
    linarith
  have hstep_le : μ / L ^ 2 ≤ 1 / (2 * μ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hL) (by positivity)]; linarith
  exact ⟨hμ_lt_L, hhalf_le, ⟨hstep_le, le_max_right _ _⟩⟩

/-- Worst-case initial-gradient lower bound on `lowerRSI μ ∩ upperEB L` in dimension `1 ≤ d` when
`√2 ≤ L / μ` (stated with integer exponent `(i : ℤ) - 1` across all `i ≤ d - 1`, including
`i = 0`): for any first-order algorithm `A` and starting point `x₀`, there exist `xStar ≠ x₀` and
`h ∈ lowerRSI μ ∩ upperEB L` with `gradient h x₀ ≠ 0` and `globalMinSet h = {xStar}` such that
`‖gradient h x_0‖ ^ 2 / (4 * μ ^ 2) * (1 - μ ^ 2 / L ^ 2) ^ ((i : ℤ) - 1) ≤ ‖z_i - z_i^*‖ ^ 2`
for every `i ≤ d - 1`. -/
theorem exists_lower_bound_grad_norm_sq {d : ℕ} (hd : 1 ≤ d)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcond : Real.sqrt 2 ≤ L / μ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (xStar : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (hh : h ∈ lowerRSI μ ∩ upperEB L),
      xStar ≠ x₀ ∧ gradient h x₀ ≠ 0 ∧ globalMinSet h = {xStar} ∧
        ∀ i ≤ d - 1,
          ‖gradient h (firstOrderOrbit A h x₀ 0)‖ ^ 2 / (4 * μ ^ 2) *
              (1 - μ ^ 2 / L ^ 2) ^ ((i : ℤ) - 1) ≤
            ‖firstOrderOrbit A h x₀ i -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hh.1)
                  (firstOrderOrbit A h x₀ i)‖ ^ 2 := by
  obtain ⟨hμ_lt_L, hhalf_le, hα₀⟩ := cond_number_sqrt_two_bounds hμ hcond
  have hrate_pos : 0 < 1 - μ ^ 2 / L ^ 2 := by linarith
  have hinv_le : (1 - μ ^ 2 / L ^ 2) ^ (-1 : ℤ) ≤ 2 := by
    rw [zpow_neg_one]
    have hmul := mul_le_mul_of_nonneg_left hhalf_le (inv_nonneg.mpr hrate_pos.le)
    rw [inv_mul_cancel₀ hrate_pos.ne'] at hmul; linarith
  by_cases hd2 : 2 ≤ d
  · obtain ⟨xStar, h, hh, hxStar_ne, hgrad_ne, hmin, hdist0, hsteps⟩ :=
      exists_simultaneous_adversarial_objective hd2 hμ hμ_lt_L hα₀ A x₀
    refine ⟨xStar, h, hh, hxStar_ne, hgrad_ne, hmin, fun i hi ↦ ?_⟩
    rw [firstOrderOrbit_zero,
      projGlobalMin_of_globalMinSet_singleton (mem_convexMinClass_of_mem_lowerRSI hh.1) hmin]
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · rw [firstOrderOrbit_zero, Nat.cast_zero, zero_sub, hdist0]
      have hle := mul_le_mul_of_nonneg_left hinv_le
        (div_nonneg (sq_nonneg ‖gradient h x₀‖) (by positivity : 0 ≤ 4 * μ ^ 2))
      have hrhs : ‖gradient h x₀‖ ^ 2 / (4 * μ ^ 2) * 2 =
          1 / (2 * μ) * ‖gradient h x₀‖ ^ 2 / μ := by
        have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring
      exact hle.trans_eq hrhs
    · have hzpow : (1 - μ ^ 2 / L ^ 2) ^ ((i : ℤ) - 1) = (1 - μ ^ 2 / L ^ 2) ^ (i - 1) := by
        rw [show ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      have hcoef : ‖gradient h x₀‖ ^ 2 / (4 * μ ^ 2) =
          (1 / (2 * μ) / μ - (1 / (2 * μ)) ^ 2) * ‖gradient h x₀‖ ^ 2 := by
        have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring
      rw [hzpow, hcoef]
      exact hsteps i hi_pos hi
  · obtain ⟨hxStar_ne, hx0_norm, hg₀_ne, hg₀_norm, hmin, hh⟩ := shifted_quad_witness hd hμ hμL x₀
    refine ⟨_, _, hh, hxStar_ne, hg₀_ne, hmin, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    rw [firstOrderOrbit_zero,
      projGlobalMin_of_globalMinSet_singleton (mem_convexMinClass_of_mem_lowerRSI hh.1) hmin,
      Nat.cast_zero, zero_sub, hx0_norm, hg₀_norm, one_pow,
      show μ ^ 2 / (4 * μ ^ 2) = 1 / 4 by have : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ.ne'; field_simp]
    linarith

/-- Natural-exponent worst-case initial-gradient lower bound on `lowerRSI μ ∩ upperEB L` in
dimension `1 ≤ d` when `√2 ≤ L / μ` (`1 ≤ i` and `i ≤ d - 1`). -/
theorem exists_lower_bound_grad_norm_sq_natPow {d : ℕ} (hd : 1 ≤ d)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcond : Real.sqrt 2 ≤ L / μ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (xStar : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (hh : h ∈ lowerRSI μ ∩ upperEB L),
      xStar ≠ x₀ ∧ gradient h x₀ ≠ 0 ∧ globalMinSet h = {xStar} ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ d - 1 →
          ‖gradient h (firstOrderOrbit A h x₀ 0)‖ ^ 2 / (4 * μ ^ 2) *
              (1 - μ ^ 2 / L ^ 2) ^ (i - 1) ≤
            ‖firstOrderOrbit A h x₀ i -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hh.1)
                  (firstOrderOrbit A h x₀ i)‖ ^ 2 := by
  obtain ⟨xStar, h, hh, hxStar_ne, hgrad_ne, hmin, hlow⟩ :=
    exists_lower_bound_grad_norm_sq hd A hμ hμL hcond x₀
  refine ⟨xStar, h, hh, hxStar_ne, hgrad_ne, hmin, fun i hi1 hi_le ↦ ?_⟩
  simpa only [show ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) by omega, zpow_natCast] using hlow i hi_le

/-- Combined worst-case convergence lower bound on `lowerRSI μ ∩ upperEB L` in dimension `1 ≤ d`
for any deterministic first-order algorithm `A`, parameters `0 < μ ≤ L`, and starting point `x₀`:
packages both the initial-distance lower bound `(1 - μ ^ 2 / L ^ 2) ^ i * ‖x_0 - x_0^*‖ ^ 2` and,
under `√2 ≤ L / μ`, the initial-gradient lower bound
`‖gradient h x_0‖ ^ 2 / (4 * μ ^ 2) * (1 - μ ^ 2 / L ^ 2) ^ ((i : ℤ) - 1)` for all `i ≤ d - 1`. -/
theorem lower_bound_lowerRSI_inter_upperEB {d : ℕ} (hd : 1 ≤ d)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∃ (xStar : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
        (hf : f ∈ lowerRSI μ ∩ upperEB L),
      xStar ≠ x₀ ∧ globalMinSet f = {xStar} ∧
        ∀ i ≤ d - 1,
          (1 - μ ^ 2 / L ^ 2) ^ i *
              ‖firstOrderOrbit A f x₀ 0 -
                  projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                    (firstOrderOrbit A f x₀ 0)‖ ^ 2 ≤
            ‖firstOrderOrbit A f x₀ i -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ i)‖ ^ 2) ∧
      (Real.sqrt 2 ≤ L / μ →
        ∃ (xStar : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d) → ℝ)
            (hh : h ∈ lowerRSI μ ∩ upperEB L),
          xStar ≠ x₀ ∧ gradient h x₀ ≠ 0 ∧ globalMinSet h = {xStar} ∧
            ∀ i ≤ d - 1,
              ‖gradient h (firstOrderOrbit A h x₀ 0)‖ ^ 2 / (4 * μ ^ 2) *
                  (1 - μ ^ 2 / L ^ 2) ^ ((i : ℤ) - 1) ≤
                ‖firstOrderOrbit A h x₀ i -
                    projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hh.1)
                      (firstOrderOrbit A h x₀ i)‖ ^ 2) :=
  ⟨exists_lower_bound_dist_sq hd A hμ hμL x₀,
    fun hcond ↦ exists_lower_bound_grad_norm_sq hd A hμ hμL hcond x₀⟩

end LowerBoundTheorems

/-! ### Exact Minimax Optimality of Constant-Step and Two-Phase Gradient Descent -/

section MinimaxOptimality

private lemma div_le_of_sq_le {a b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hsq : a ^ 2 ≤ (r * b) ^ 2) :
    a / b ≤ r :=
  (div_le_iff₀ hb).mpr (by nlinarith [mul_nonneg hr hb.le])

private lemma le_div_of_sq_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hsq : (r * b) ^ 2 ≤ a ^ 2) :
    r ≤ a / b :=
  (le_div_iff₀ hb).mpr (by nlinarith)

private lemma rate_one_sub_nonneg {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 ≤ 1 - μ ^ 2 / L ^ 2 :=
  sub_nonneg.mpr ((div_le_one (sq_pos_of_pos (hμ.trans_le hμL))).mpr
    (pow_le_pow_left₀ hμ.le hμL 2))

private lemma sqrt_rate_pow_sq {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (k : ℕ) :
    (Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ k) ^ 2 = (1 - μ ^ 2 / L ^ 2) ^ k := by
  rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (rate_one_sub_nonneg hμ hμL)]

/-- The set of distance-contraction ratios `‖x_n - x_n^*‖ / ‖x_0 - x_0^*‖` attained by a
first-order algorithm `A` after `n` steps across all `f ∈ lowerRSI μ ∩ upperEB L` and starting
points `x₀ ∉ globalMinSet f` in `EuclideanSpace ℝ (Fin d)`. -/
def distContractionRatios (d : ℕ) (μ L : ℝ) (n : ℕ)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {q : ℝ | ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
    (x₀ : EuclideanSpace ℝ (Fin d)), x₀ ∉ globalMinSet f ∧
      q = ‖firstOrderOrbit A f x₀ n -
            projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
              (firstOrderOrbit A f x₀ n)‖ /
          ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖}

/-- Definitional unfolding of `Papers.arxiv_2203_00342.distContractionRatios`. -/
theorem distContractionRatios_def (d : ℕ) (μ L : ℝ) (n : ℕ)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) :
    distContractionRatios d μ L n A =
      {q : ℝ | ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
        (x₀ : EuclideanSpace ℝ (Fin d)), x₀ ∉ globalMinSet f ∧
          q = ‖firstOrderOrbit A f x₀ n -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ n)‖ /
              ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖} := rfl

@[simp, grind =]
theorem mem_distContractionRatios_iff {d : ℕ} {μ L : ℝ} {n : ℕ}
    {A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))} {q : ℝ} :
    q ∈ distContractionRatios d μ L n A ↔
      ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
        (x₀ : EuclideanSpace ℝ (Fin d)), x₀ ∉ globalMinSet f ∧
          q = ‖firstOrderOrbit A f x₀ n -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ n)‖ /
              ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖ := Iff.rfl

private lemma dist_ratio_gradDescentAlg_le {d : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (n : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ lowerRSI μ ∩ upperEB L)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ globalMinSet f) :
    ‖firstOrderOrbit (gradDescentAlg (μ / L ^ 2)) f x₀ n -
        projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
          (firstOrderOrbit (gradDescentAlg (μ / L ^ 2)) f x₀ n)‖ /
      ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖ ≤
      Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ n := by
  let hfc := mem_convexMinClass_of_mem_lowerRSI hf.1
  have hxp_pos : 0 < ‖x₀ - projGlobalMin hfc x₀‖ :=
    norm_sub_pos_iff.mpr fun heq ↦ hx₀ (heq ▸ projGlobalMin_mem hfc x₀)
  refine div_le_of_sq_le hxp_pos (pow_nonneg (Real.sqrt_nonneg _) n) ?_
  rw [mul_pow, sqrt_rate_pow_sq hμ hμL n]
  exact norm_firstOrderOrbit_gradDescentAlg_sq_le hf x₀ n

private lemma exists_dist_ratio_ge {d : ℕ} (hd : 1 ≤ d)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {n : ℕ} (hn : n ≤ d - 1) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
      (x₀ : EuclideanSpace ℝ (Fin d)), x₀ ∉ globalMinSet f ∧
        Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ n ≤
          ‖firstOrderOrbit A f x₀ n -
              projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                (firstOrderOrbit A f x₀ n)‖ /
            ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖ := by
  obtain ⟨xStar, f, hf, hxStar_ne, hmin, hlow⟩ := exists_lower_bound_dist_sq hd A hμ hμL 0
  let hfc := mem_convexMinClass_of_mem_lowerRSI hf.1
  have hx0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉ globalMinSet f := by
    rw [hmin, Set.mem_singleton_iff]; exact hxStar_ne.symm
  have hd0_pos : 0 < ‖(0 : EuclideanSpace ℝ (Fin d)) - projGlobalMin hfc 0‖ :=
    norm_sub_pos_iff.mpr ((projGlobalMin_of_globalMinSet_singleton hfc hmin 0) ▸ hxStar_ne.symm)
  refine ⟨f, hf, 0, hx0_not, le_div_of_sq_le (norm_nonneg _) hd0_pos ?_⟩
  rw [mul_pow, sqrt_rate_pow_sq hμ hμL n]
  simpa only [firstOrderOrbit_zero] using hlow n hn

/-- For `1 ≤ d`, `0 < μ ≤ L`, and `n ≤ d - 1`, the worst-case distance-contraction ratio of
constant-step gradient descent `gradDescentAlg (μ / L ^ 2)` attains its maximum equal to
`√(1 - μ ^ 2 / L ^ 2) ^ n`. -/
theorem isGreatest_distContractionRatios_gradDescentAlg {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) {n : ℕ} (hn : n ≤ d - 1) :
    IsGreatest (distContractionRatios d μ L n (gradDescentAlg (μ / L ^ 2)))
      (Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ n) := by
  refine ⟨?_, fun q ⟨f, hf, x₀, hx₀, hq⟩ ↦ hq ▸ dist_ratio_gradDescentAlg_le hμ hμL n hf hx₀⟩
  obtain ⟨f, hf, x₀, hx₀, hge⟩ := exists_dist_ratio_ge hd (gradDescentAlg (μ / L ^ 2)) hμ hμL hn
  exact ⟨f, hf, x₀, hx₀, le_antisymm hge (dist_ratio_gradDescentAlg_le hμ hμL n hf hx₀)⟩

/-- Nonemptiness of `distContractionRatios` for `gradDescentAlg (μ / L ^ 2)`. -/
theorem distContractionRatios_gradDescentAlg_nonempty {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) {n : ℕ} (hn : n ≤ d - 1) :
    (distContractionRatios d μ L n (gradDescentAlg (μ / L ^ 2))).Nonempty :=
  ⟨_, (isGreatest_distContractionRatios_gradDescentAlg hd hμ hμL hn).1⟩

/-- Boundedness above of `distContractionRatios` for `gradDescentAlg (μ / L ^ 2)`. -/
theorem bddAbove_distContractionRatios_gradDescentAlg {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) {n : ℕ} (hn : n ≤ d - 1) :
    BddAbove (distContractionRatios d μ L n (gradDescentAlg (μ / L ^ 2))) :=
  (isGreatest_distContractionRatios_gradDescentAlg hd hμ hμL hn).bddAbove

/-- Exact `sSup` evaluation of the distance-contraction ratio set for constant-step gradient
descent `gradDescentAlg (μ / L ^ 2)` when `1 ≤ d`, `0 < μ ≤ L`, and `n ≤ d - 1`. -/
theorem sSup_distContractionRatios_gradDescentAlg {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) {n : ℕ} (hn : n ≤ d - 1) :
    sSup (distContractionRatios d μ L n (gradDescentAlg (μ / L ^ 2))) =
      Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ n :=
  (isGreatest_distContractionRatios_gradDescentAlg hd hμ hμL hn).csSup_eq

/-- The set of uniform `n`-step distance-contraction factors `0 ≤ r` achievable by some
deterministic first-order algorithm `A` across `lowerRSI μ ∩ upperEB L` on
`EuclideanSpace ℝ (Fin d)`. -/
def achievableDistRates (d : ℕ) (μ L : ℝ) (n : ℕ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ A : FirstOrderAlg (EuclideanSpace ℝ (Fin d)),
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
      (x₀ : EuclideanSpace ℝ (Fin d)), x₀ ∉ globalMinSet f →
        ‖firstOrderOrbit A f x₀ n -
            projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
              (firstOrderOrbit A f x₀ n)‖ /
          ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖ ≤ r}

/-- Definitional unfolding of `Papers.arxiv_2203_00342.achievableDistRates`. -/
theorem achievableDistRates_def (d : ℕ) (μ L : ℝ) (n : ℕ) :
    achievableDistRates d μ L n =
      {r : ℝ | 0 ≤ r ∧ ∃ A : FirstOrderAlg (EuclideanSpace ℝ (Fin d)),
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
          (x₀ : EuclideanSpace ℝ (Fin d)), x₀ ∉ globalMinSet f →
            ‖firstOrderOrbit A f x₀ n -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ n)‖ /
              ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖ ≤ r} := rfl

@[simp, grind =]
theorem mem_achievableDistRates_iff {d : ℕ} {μ L : ℝ} {n : ℕ} {r : ℝ} :
    r ∈ achievableDistRates d μ L n ↔
      0 ≤ r ∧ ∃ A : FirstOrderAlg (EuclideanSpace ℝ (Fin d)),
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
          (x₀ : EuclideanSpace ℝ (Fin d)), x₀ ∉ globalMinSet f →
            ‖firstOrderOrbit A f x₀ n -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ n)‖ /
              ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖ ≤ r := Iff.rfl

/-- Exact minimax optimality for initial-distance contraction (`1 ≤ d`, `0 < μ ≤ L`,
`n ≤ d - 1`): `√(1 - μ ^ 2 / L ^ 2) ^ n` is the least uniform `n`-step contraction rate in
`achievableDistRates d μ L n`, attained by constant-step gradient descent
`gradDescentAlg (μ / L ^ 2)`. -/
theorem isLeast_achievableDistRates {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {n : ℕ} (hn : n ≤ d - 1) :
    IsLeast (achievableDistRates d μ L n) (Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ n) := by
  refine ⟨⟨pow_nonneg (Real.sqrt_nonneg _) n, gradDescentAlg (μ / L ^ 2),
      fun f hf x₀ hx₀ ↦ dist_ratio_gradDescentAlg_le hμ hμL n hf hx₀⟩,
    fun r ⟨_, A, hA⟩ ↦ ?_⟩
  obtain ⟨f, hf, x₀, hx₀, hge⟩ := exists_dist_ratio_ge hd A hμ hμL hn
  exact hge.trans (hA f hf x₀ hx₀)

/-- Nonemptiness of `Papers.arxiv_2203_00342.achievableDistRates`. -/
theorem achievableDistRates_nonempty {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {n : ℕ} (hn : n ≤ d - 1) : (achievableDistRates d μ L n).Nonempty :=
  ⟨_, (isLeast_achievableDistRates hd hμ hμL hn).1⟩

/-- Boundedness below of `Papers.arxiv_2203_00342.achievableDistRates`. -/
theorem bddBelow_achievableDistRates (d : ℕ) (μ L : ℝ) (n : ℕ) :
    BddBelow (achievableDistRates d μ L n) := ⟨0, fun _ hr ↦ hr.1⟩

/-- Exact `sInf` evaluation of `Papers.arxiv_2203_00342.achievableDistRates` (`1 ≤ d`, `0 < μ ≤
L`,
`n ≤ d - 1`). -/
theorem sInf_achievableDistRates {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {n : ℕ} (hn : n ≤ d - 1) :
    sInf (achievableDistRates d μ L n) = Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ n :=
  (isLeast_achievableDistRates hd hμ hμL hn).csInf_eq

/-- The set of initial-gradient-normalized error ratios `‖x_n - x_n^*‖ / ‖∇ f(x_0)‖` attained by
a first-order algorithm `A` after `n` steps across all `f ∈ lowerRSI μ ∩ upperEB L` and starting
points `x₀` with `gradient f x₀ ≠ 0` in `EuclideanSpace ℝ (Fin d)`. -/
def gradNormContractionRatios (d : ℕ) (μ L : ℝ) (n : ℕ)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {q : ℝ | ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
    (x₀ : EuclideanSpace ℝ (Fin d)), gradient f x₀ ≠ 0 ∧
      q = ‖firstOrderOrbit A f x₀ n -
            projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
              (firstOrderOrbit A f x₀ n)‖ / ‖gradient f x₀‖}

/-- Definitional unfolding of `Papers.arxiv_2203_00342.gradNormContractionRatios`. -/
theorem gradNormContractionRatios_def (d : ℕ) (μ L : ℝ) (n : ℕ)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) :
    gradNormContractionRatios d μ L n A =
      {q : ℝ | ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
        (x₀ : EuclideanSpace ℝ (Fin d)), gradient f x₀ ≠ 0 ∧
          q = ‖firstOrderOrbit A f x₀ n -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ n)‖ / ‖gradient f x₀‖} := rfl

@[simp, grind =]
theorem mem_gradNormContractionRatios_iff {d : ℕ} {μ L : ℝ} {n : ℕ}
    {A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))} {q : ℝ} :
    q ∈ gradNormContractionRatios d μ L n A ↔
      ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
        (x₀ : EuclideanSpace ℝ (Fin d)), gradient f x₀ ≠ 0 ∧
          q = ‖firstOrderOrbit A f x₀ n -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ n)‖ / ‖gradient f x₀‖ := Iff.rfl

private lemma gradNorm_rate_mul_sq {μ L gNorm : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (n : ℕ) :
    (Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ (n - 1) / (2 * μ) * gNorm) ^ 2 =
      gNorm ^ 2 / (4 * μ ^ 2) * (1 - μ ^ 2 / L ^ 2) ^ (n - 1) := by
  rw [mul_pow, div_pow, sqrt_rate_pow_sq hμ hμL (n - 1)]
  have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring

private lemma gradNorm_ratio_twoPhase_le {d : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {n : ℕ} (hn1 : 1 ≤ n) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ lowerRSI μ ∩ upperEB L)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hg₀ : gradient f x₀ ≠ 0) :
    ‖firstOrderOrbit (varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2))) f x₀ n -
        projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
          (firstOrderOrbit
            (varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2))) f x₀ n)‖ /
      ‖gradient f x₀‖ ≤
      Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ (n - 1) / (2 * μ) := by
  refine div_le_of_sq_le (norm_pos_iff.mpr hg₀)
    (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (by positivity)) ?_
  rw [gradNorm_rate_mul_sq hμ hμL n]
  exact norm_firstOrderOrbit_twoPhase_sq_le hf x₀ hn1

private lemma exists_gradNorm_ratio_ge {d : ℕ} (hd : 1 ≤ d)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcond : Real.sqrt 2 ≤ L / μ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ d - 1) :
    ∃ (h : EuclideanSpace ℝ (Fin d) → ℝ) (hh : h ∈ lowerRSI μ ∩ upperEB L)
      (x₀ : EuclideanSpace ℝ (Fin d)), gradient h x₀ ≠ 0 ∧
        Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ (n - 1) / (2 * μ) ≤
          ‖firstOrderOrbit A h x₀ n -
              projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hh.1)
                (firstOrderOrbit A h x₀ n)‖ / ‖gradient h x₀‖ := by
  obtain ⟨_, h, hh, _, hgrad_ne, _, hlow⟩ :=
    exists_lower_bound_grad_norm_sq_natPow hd A hμ hμL hcond 0
  refine ⟨h, hh, 0, hgrad_ne, le_div_of_sq_le (norm_nonneg _) (norm_pos_iff.mpr hgrad_ne) ?_⟩
  rw [gradNorm_rate_mul_sq hμ hμL n]
  simpa only [firstOrderOrbit_zero] using hlow n hn1 hn

/-- For `1 ≤ d`, `0 < μ ≤ L`, `√2 ≤ L / μ`, and `1 ≤ n ≤ d - 1`, the worst-case
gradient-normalized error ratio of two-phase gradient descent
`varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2))` attains its maximum equal to
`√(1 - μ ^ 2 / L ^ 2) ^ (n - 1) / (2 * μ)`. -/
theorem isGreatest_gradNormContractionRatios_twoPhase {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hcond : Real.sqrt 2 ≤ L / μ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ d - 1) :
    IsGreatest
      (gradNormContractionRatios d μ L n
        (varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2))))
      (Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ (n - 1) / (2 * μ)) := by
  refine ⟨?_, fun q ⟨f, hf, x₀, hg₀, hq⟩ ↦ hq ▸ gradNorm_ratio_twoPhase_le hμ hμL hn1 hf hg₀⟩
  obtain ⟨h, hh, x₀, hg₀, hge⟩ := exists_gradNorm_ratio_ge hd
    (varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2))) hμ hμL hcond hn1 hn
  exact ⟨h, hh, x₀, hg₀, le_antisymm hge (gradNorm_ratio_twoPhase_le hμ hμL hn1 hh hg₀)⟩

/-- Nonemptiness of `gradNormContractionRatios` for two-phase gradient descent. -/
theorem gradNormContractionRatios_twoPhase_nonempty {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hcond : Real.sqrt 2 ≤ L / μ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ d - 1) :
    (gradNormContractionRatios d μ L n
      (varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2)))).Nonempty :=
  ⟨_, (isGreatest_gradNormContractionRatios_twoPhase hd hμ hμL hcond hn1 hn).1⟩

/-- Boundedness above of `gradNormContractionRatios` for two-phase gradient descent. -/
theorem bddAbove_gradNormContractionRatios_twoPhase {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hcond : Real.sqrt 2 ≤ L / μ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ d - 1) :
    BddAbove (gradNormContractionRatios d μ L n
      (varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2)))) :=
  (isGreatest_gradNormContractionRatios_twoPhase hd hμ hμL hcond hn1 hn).bddAbove

/-- Exact `sSup` evaluation of the gradient-normalized error ratio set for two-phase gradient
descent `varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2))` when `1 ≤ d`,
`0 < μ ≤ L`, `√2 ≤ L / μ`, and `1 ≤ n ≤ d - 1`. -/
theorem sSup_gradNormContractionRatios_twoPhase {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hcond : Real.sqrt 2 ≤ L / μ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ d - 1) :
    sSup (gradNormContractionRatios d μ L n
        (varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2)))) =
      Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ (n - 1) / (2 * μ) :=
  (isGreatest_gradNormContractionRatios_twoPhase hd hμ hμL hcond hn1 hn).csSup_eq

/-- The set of uniform `n`-step initial-gradient-normalized bounds `0 ≤ r` achievable by some
deterministic first-order algorithm `A` across `lowerRSI μ ∩ upperEB L` on
`EuclideanSpace ℝ (Fin d)`. -/
def achievableGradNormRates (d : ℕ) (μ L : ℝ) (n : ℕ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ A : FirstOrderAlg (EuclideanSpace ℝ (Fin d)),
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
      (x₀ : EuclideanSpace ℝ (Fin d)), gradient f x₀ ≠ 0 →
        ‖firstOrderOrbit A f x₀ n -
            projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
              (firstOrderOrbit A f x₀ n)‖ / ‖gradient f x₀‖ ≤ r}

/-- Definitional unfolding of `Papers.arxiv_2203_00342.achievableGradNormRates`. -/
theorem achievableGradNormRates_def (d : ℕ) (μ L : ℝ) (n : ℕ) :
    achievableGradNormRates d μ L n =
      {r : ℝ | 0 ≤ r ∧ ∃ A : FirstOrderAlg (EuclideanSpace ℝ (Fin d)),
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
          (x₀ : EuclideanSpace ℝ (Fin d)), gradient f x₀ ≠ 0 →
            ‖firstOrderOrbit A f x₀ n -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ n)‖ / ‖gradient f x₀‖ ≤ r} := rfl

@[simp, grind =]
theorem mem_achievableGradNormRates_iff {d : ℕ} {μ L : ℝ} {n : ℕ} {r : ℝ} :
    r ∈ achievableGradNormRates d μ L n ↔
      0 ≤ r ∧ ∃ A : FirstOrderAlg (EuclideanSpace ℝ (Fin d)),
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : f ∈ lowerRSI μ ∩ upperEB L)
          (x₀ : EuclideanSpace ℝ (Fin d)), gradient f x₀ ≠ 0 →
            ‖firstOrderOrbit A f x₀ n -
                projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
                  (firstOrderOrbit A f x₀ n)‖ / ‖gradient f x₀‖ ≤ r := Iff.rfl

/-- Exact minimax optimality for initial-gradient-normalized error (`1 ≤ d`, `0 < μ ≤ L`,
`√2 ≤ L / μ`, `1 ≤ n ≤ d - 1`): `√(1 - μ ^ 2 / L ^ 2) ^ (n - 1) / (2 * μ)` is the least uniform
rate in `achievableGradNormRates d μ L n`, attained by two-phase gradient descent
`varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2))`. -/
theorem isLeast_achievableGradNormRates {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hcond : Real.sqrt 2 ≤ L / μ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ d - 1) :
    IsLeast (achievableGradNormRates d μ L n)
      (Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ (n - 1) / (2 * μ)) := by
  refine ⟨⟨div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (by positivity),
      varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2)),
      fun f hf x₀ hg₀ ↦ gradNorm_ratio_twoPhase_le hμ hμL hn1 hf hg₀⟩,
    fun r ⟨_, A, hA⟩ ↦ ?_⟩
  obtain ⟨h, hh, x₀, hg₀, hge⟩ := exists_gradNorm_ratio_ge hd A hμ hμL hcond hn1 hn
  exact hge.trans (hA h hh x₀ hg₀)

/-- Nonemptiness of `Papers.arxiv_2203_00342.achievableGradNormRates`. -/
theorem achievableGradNormRates_nonempty {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hcond : Real.sqrt 2 ≤ L / μ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ d - 1) :
    (achievableGradNormRates d μ L n).Nonempty :=
  ⟨_, (isLeast_achievableGradNormRates hd hμ hμL hcond hn1 hn).1⟩

/-- Boundedness below of `Papers.arxiv_2203_00342.achievableGradNormRates`. -/
theorem bddBelow_achievableGradNormRates (d : ℕ) (μ L : ℝ) (n : ℕ) :
    BddBelow (achievableGradNormRates d μ L n) := ⟨0, fun _ hr ↦ hr.1⟩

/-- Exact `sInf` evaluation of `Papers.arxiv_2203_00342.achievableGradNormRates` (`1 ≤ d`, `0 < μ
≤ L`,
`√2 ≤ L / μ`, `1 ≤ n ≤ d - 1`). -/
theorem sInf_achievableGradNormRates {d : ℕ} (hd : 1 ≤ d) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hcond : Real.sqrt 2 ≤ L / μ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ d - 1) :
    sInf (achievableGradNormRates d μ L n) =
      Real.sqrt (1 - μ ^ 2 / L ^ 2) ^ (n - 1) / (2 * μ) :=
  (isLeast_achievableGradNormRates hd hμ hμL hcond hn1 hn).csInf_eq

end MinimaxOptimality

end Papers.arxiv_2203_00342
