module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2203_11696.BasicBoundaryCases
public import Papers.arxiv_2203_11696.BasicExtractionAsymptotics
public import Papers.arxiv_2203_11696.BasicNoisyLoop
public import Papers.arxiv_2203_11696.BasicZeroBoundaryExtraction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximal-Domain $\mathcal{O}(\epsilon^3)$ and $\mathcal{O}(\epsilon^2)$ Extraction Asymptotics

This module completes the maximal-domain formalization of Proposition III.1
from Metsch, Neuhauser, Jouffroy, Laleg-Kirati, and Reger, *Accelerating Extremum Seeking
Convergence by Richardson Extrapolation Methods* (`arXiv:2203.11696v1`), on genuine solutions of
the full noiseless Riccati ODE (Eq. (7), ) and the noiseless integral loop
equation (Eq. (6), ), under standard Lean axioms, and re-exports the split
boundary and noisy-loop modules.

## Main declarations

- `Papers.arxiv_2203_11696.basictheo_riccati_theta_isBigO_eps_cube`:
  $\hat{\theta}(g) - \theta = \mathcal{O}(\epsilon^3)$ as $\epsilon \to 0^+$ along genuine
  solutions of `IsBasicRiccatiSolOn` for all $y_0 \ge -\frac{\omega}{2b}$ with $y_0 \ne 0$.
- `Papers.arxiv_2203_11696.basictheo_riccati_isBigO_eps_sq`:
  unrestricted maximal-domain Proposition III.1 for arbitrary
  $y_0 \in \mathbb{R}$, uniting the non-crossing regimes ($y_0 > 0$ and
  $-\frac{\omega}{2b} < y_0 < 0$), the critical boundary $y_0 = -\frac{\omega}{2b}$, the
  equilibrium boundary $y_0 = 0$ (via `BasicZeroBoundary` and `BasicZeroBoundaryExtraction`), and
  the vacuous blowup regime $y_0 < -\frac{\omega}{2b}$ (via `BasicBoundaryCases`).
- `Papers.arxiv_2203_11696.basictheo_riccati_exists_isBigO_eps_sq`,
  `Papers.arxiv_2203_11696.basictheo_riccati_exists_with_bounds`, and
  `Papers.arxiv_2203_11696.basictheo_riccati_exists_with_L_bounds`:
  unconditional Picard–Lindelöf existence, $\mathcal{O}(\epsilon^2)$ extraction asymptotics,
  uniform reciprocal box bounds (for $y_0 > 0$ or $-\frac{\omega}{2b} < y_0 < 0$), and
  finite-$\epsilon$ limit extraction bounds for all $y_0 \ge -\frac{\omega}{2b}$.
- `Papers.arxiv_2203_11696.basictheo_integral_loop_isBigO_eps_sq`,
  `Papers.arxiv_2203_11696.basictheo_integral_loop_isBigO_eps_sq_on`,
  `Papers.arxiv_2203_11696.integral_loop_on_of_isBasicRiccatiSolOn`, and
  `Papers.arxiv_2203_11696.basictheo_integral_loop_exists_isBigO_eps_sq`:
  maximal-domain Proposition III.1 on solutions of the noiseless integral loop equation (Eq. (6))
  on $[0, \infty)$ and on $[0, t + 3T]$, FTC converse from `IsBasicRiccatiSolOn`, and
  unconditional existence and uniqueness for $y_0 \ge -\frac{\omega}{2b}$.

## Split modules re-exported

- `Papers.arxiv_2203_11696.BasicBoundaryCases`: finite-time blowup for $y_0 < -\frac{\omega}{2b}$
  and existence/expansion at $y_0 = -\frac{\omega}{2b}$.
- `Papers.arxiv_2203_11696.BasicZeroBoundary` &
  `Papers.arxiv_2203_11696.BasicZeroBoundaryExtraction`: equilibrium boundary $y_0 = 0$.
- `Papers.arxiv_2203_11696.BasicNoisyLoop`: Section IV.B (, Eq. (21))
  noisy-loop Grönwall comparison bounds and piecewise-constant noise witness.

## Source correspondence
- Section III.A, Proposition III.1, Equations (6)–(7), (10)–(13).

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Part 1: Helper Lemmas Across Non-Zero Regimes -/

private theorem isBasicRiccatiSolOn_mono {b L ε ω Tmax Tmax' : ℝ} {x : ℝ → ℝ}
    (hx : IsBasicRiccatiSolOn b L ε ω Tmax' x) (hT : Tmax ≤ Tmax') :
    IsBasicRiccatiSolOn b L ε ω Tmax x := by
  have hsub : Set.Icc (0 : ℝ) Tmax ⊆ Set.Icc 0 Tmax' := Set.Icc_subset_Icc_right hT
  exact ⟨hx.continuousOn.mono hsub, fun s hs ↦ (hx.hasDerivWithinAt s (hsub hs)).mono hsub⟩

private theorem inv_add_div_ne_zero_of_branch {b ω y₀ : ℝ} (hb : 0 < b) (hω : 0 < ω)
    (hy₀ : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0)) :
    y₀⁻¹ + b / ω ≠ 0 := by
  rcases hy₀ with hy_pos | ⟨_, hy_neg⟩
  · exact (add_pos (inv_pos.mpr hy_pos) (div_pos hb hω)).ne'
  · have hlt : (ω / (2 * b))⁻¹ < (-y₀)⁻¹ := inv_strictAnti₀ (neg_pos.mpr hy_neg) (by linarith)
    rw [inv_div, inv_neg] at hlt
    have hbw : 0 < b / ω := div_pos hb hω
    linarith [show 2 * b / ω = 2 * (b / ω) by ring]

private theorem riccati_pointwise_of_estimates (b L ω t c₀ : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hc₁_ne : c₀ + b / ω ≠ 0)
    {x : ℝ → ℝ → ℝ}
    (hest :
      let T : ℝ := 2 * Real.pi / ω
      let c₁ : ℝ := b * T * (c₀ + b / ω)
      let sgn : ℝ := if 0 < c₁ then 1 else -1
      ∃ Mz ≥ 0, ∃ Cv0 ≥ 0, ∃ Cuv ≥ 0, ∃ Cd ≥ 0, ∃ C5 : ℝ, C5 ≥ 0 ∧ ∃ Cnum ≥ 0,
        ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < ε ∧ ε ≤ 1 ∧ b * T * ε ≤ 1 / 2 ∧
          (∀ k : ℕ, k ≤ 3 → x ε (t + (k : ℝ) * T) - L ≠ 0 ∧
            |(x ε (t + (k : ℝ) * T) - L)⁻¹| ≤ Mz) ∧
          (|(basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε - c₁| ≤
              Cv0 * ε ∧
            |c₁| / 2 ≤
              sgn * ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ∧
            sgn * ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ≤
              3 * |c₁| / 2) ∧
          ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) -
              basicTheta ε b ω *
                (basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) = 0 ∧
            (basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) / ε =
              (basicTheta ε b ω)⁻¹ *
                ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ∧
            (basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)) / ε =
              (basicTheta ε b ω)⁻¹ ^ 2 *
                ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε)) ∧
          (∀ k : ℕ, k ≤ 2 →
            |((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε -
              (basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T) -
                basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * T)) / ε| ≤ Cuv * ε ^ 2 ∧
            |c₁| / 4 ≤
              sgn *
                (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                  (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε) ∧
            sgn *
                (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                  (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε) ≤
              7 * |c₁|) ∧
          (∀ k : ℕ, k ≤ 1 →
            |((((x ε (t + ((k + 2 : ℕ) : ℝ) * T) - L)⁻¹ -
                  (x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹) / ε) -
                (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                  (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε)) -
              (((basicBernoulliZ ε b ω c₀ (t + ((k + 2 : ℕ) : ℝ) * T) -
                  basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T)) / ε) -
                ((basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T) -
                  basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * T)) / ε))| ≤ Cd * ε ^ 3) ∧
          |((((x ε (t + 3 * T) - L)⁻¹ - (x ε (t + 2 * T) - L)⁻¹) / ε) -
              2 * (((x ε (t + 2 * T) - L)⁻¹ - (x ε (t + T) - L)⁻¹) / ε) +
              (((x ε (t + T) - L)⁻¹ - (x ε t - L)⁻¹) / ε)) -
            (((basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)) / ε) -
              2 * ((basicBernoulliZ ε b ω c₀ (t + 2 * T) -
                basicBernoulliZ ε b ω c₀ (t + T)) / ε) +
              ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε))| ≤
            8 * C5 * ε ^ 4 ∧
          (∀ θhat : ℝ,
            |((x ε (t + T) - L)⁻¹ - (x ε t - L)⁻¹) -
              θhat * ((x ε (t + 2 * T) - L)⁻¹ - (x ε (t + T) - L)⁻¹)| ≤
              Cnum * ε ^ 4 + |basicTheta ε b ω - θhat| * (7 * |c₁| * ε))) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ → ℝ := fun ε ↦ basicTheta ε b ω
    let g : ℝ → ℝ := fun ε ↦
      basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))
    ∃ C_L ≥ 0, ∃ C_θ ≥ 0, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      x ε t - (1 + θ ε) * x ε (t + T) + θ ε * x ε (t + 2 * T) ≠ 0 ∧
      |basicExtractL (θ ε) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L| ≤ C_L * ε ^ 2 ∧
      |basicExtractTheta (g ε) - θ ε| ≤ C_θ * ε ^ 3 ∧
      |basicExtractL (basicExtractTheta (g ε)) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L| ≤
        C_L * ε ^ 2 := by
  intro T θ g
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hω_eq : 2 * Real.pi / T = ω := by dsimp [T]; field_simp [hω.ne']
  let c₁ : ℝ := b * T * (c₀ + b / ω)
  let sgn : ℝ := if 0 < c₁ then 1 else -1
  have hc₁_ne' : c₁ ≠ 0 := by dsimp [c₁]; exact mul_ne_zero (mul_ne_zero hb.ne' hT_pos.ne') hc₁_ne
  have hc₁_sq_pos : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁_ne'
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
  have hratio := basictheo_riccati_ratio_sub_model_isBigO_of_estimates b L ω c₀ t hb hω hc₁_ne hest
  obtain ⟨Cg, hCg⟩ := hratio.bound
  obtain ⟨Mz, hMz_nn, _, _, _, _, _, _, _, _, Cnum, hCnum_nn, hest_ev⟩ := hest
  let Cg' : ℝ := max Cg 0
  have hCg'_nn : 0 ≤ Cg' := le_max_right _ _
  let Kθ : ℝ := 48 * Cg' / (b * T)
  have hKθ_nn : 0 ≤ Kθ := by positivity
  let KL : ℝ := (16 / c₁ ^ 2) * (Cnum + 7 * |c₁| * Kθ)
  have hKL_nn : 0 ≤ KL := by positivity
  let ε₁ : ℝ := min 1 (min (1 / (24 * (Cg' + 1))) (min ((b * T) ^ 2 / (48 * (Cg' + 1)))
    (c₁ ^ 2 / (16 * (Mz + 1) * (Cnum + 7 * |c₁| * Kθ + 1)))))
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  refine ⟨KL, hKL_nn, Kθ, hKθ_nn, ?_⟩
  filter_upwards [hCg, hest_ev, Ioc_mem_nhdsGT hε₁_pos] with ε h_g h_est hε_ioc
  obtain ⟨hε_pos, hε_le_top⟩ := hε_ioc
  obtain ⟨_, hε_le_one, hε_bt, hzε_bd, _, _, huv_bd, _, _, hnum_bd⟩ := h_est
  have hθ_bd := basicTheta_small_eps_bounds hε_pos hb hω hε_bt
  change 1 / 2 ≤ θ ε ∧ θ ε < 1 ∧ 1 - θ ε ≤ b * T * ε ∧ b * T * ε / 2 ≤ 1 - θ ε ∧
    1 < (θ ε)⁻¹ ∧ (θ ε)⁻¹ ≤ 2 ∧ (θ ε)⁻¹ - 1 ≤ 2 * b * T * ε at hθ_bd
  obtain ⟨hθ_half, hθ_lt, _, h1θ_ge, _, _, _⟩ := hθ_bd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε_pos.le 4)] at h_g
  have hg_diff : |g ε - basicTheta ε b (2 * Real.pi / T) /
      (1 + basicTheta ε b (2 * Real.pi / T) + basicTheta ε b (2 * Real.pi / T) ^ 2)| ≤
      Cg' * ε ^ 4 := by
    rw [hω_eq]
    exact h_g.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε_pos.le 4))
  have hθ_err : |basicExtractTheta (g ε) - θ ε| ≤ Kθ * ε ^ 3 := by
    have hpt := extractTheta_pointwise_cube_bound hb hT_pos hε_pos hε_le_one hCg'_nn
      (hε_le_top.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hε_le_top.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (by rwa [hω_eq]) (by rwa [hω_eq]) (by rwa [hω_eq]) hg_diff
    rwa [hω_eq] at hpt
  set z₀ := (x ε t - L)⁻¹
  set z₁ := (x ε (t + T) - L)⁻¹
  set z₂ := (x ε (t + 2 * T) - L)⁻¹
  have hz₀_sub : x ε t - L ≠ 0 := by simpa using (hzε_bd 0 (by omega)).1
  have hz₁_sub : x ε (t + T) - L ≠ 0 := by simpa using (hzε_bd 1 (by omega)).1
  have hz₂_sub : x ε (t + 2 * T) - L ≠ 0 := by simpa using (hzε_bd 2 (by omega)).1
  have hz₀_ne : z₀ ≠ 0 := inv_ne_zero hz₀_sub
  have hz₁_ne : z₁ ≠ 0 := inv_ne_zero hz₁_sub
  have hz₂_ne : z₂ ≠ 0 := inv_ne_zero hz₂_sub
  have hz₀_bd : |z₀| ≤ Mz := by simpa [z₀] using (hzε_bd 0 (by omega)).2
  have hs0 : t + ((0 : ℕ) : ℝ) * T = t := by simp
  have hs1 : t + ((0 + 1 : ℕ) : ℝ) * T = t + T := by simp
  have hs1' : t + ((1 : ℕ) : ℝ) * T = t + T := by simp
  have hs2 : t + ((1 + 1 : ℕ) : ℝ) * T = t + 2 * T := by push_cast; ring
  have hu₀_lo : |c₁| / 4 ≤ sgn * ((z₁ - z₀) / ε) := by
    have h := (huv_bd 0 (by omega)).2.1
    rw [hs1, hs0] at h; exact h
  have hu₁_lo : |c₁| / 4 ≤ sgn * ((z₂ - z₁) / ε) := by
    have h := (huv_bd 1 (by omega)).2.1
    rw [hs2, hs1'] at h; exact h
  have hx₀ : x ε t = L + z₀⁻¹ := by dsimp [z₀]; rw [inv_inv, add_sub_cancel]
  have hx₁ : x ε (t + T) = L + z₁⁻¹ := by dsimp [z₁]; rw [inv_inv, add_sub_cancel]
  have hx₂ : x ε (t + 2 * T) = L + z₂⁻¹ := by dsimp [z₂]; rw [inv_inv, add_sub_cancel]
  have hnum_known : |(z₁ - z₀) - θ ε * (z₂ - z₁)| ≤ (Cnum * ε ^ 2) * ε ^ 2 := by
    have h := hnum_bd (θ ε)
    dsimp [c₁, θ, z₀, z₁, z₂]
    rw [sub_self, abs_zero, zero_mul, add_zero] at h
    calc |(z₁ - z₀) - θ ε * (z₂ - z₁)| ≤ Cnum * ε ^ 4 := h
      _ = (Cnum * ε ^ 2) * ε ^ 2 := by ring
  have hε_sub : ε ≤ c₁ ^ 2 / (16 * (Mz + 1) * (Cnum + 7 * |c₁| * Kθ + 1)) :=
    hε_le_top.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall_known : Mz * (Cnum * ε ^ 2) ≤ c₁ ^ 2 / 16 :=
    small_quad_bound hMz_nn hCnum_nn hε_pos hε_le_one (le_add_of_nonneg_right (by positivity))
      hε_sub
  have hL1 := extractL_denom_pos_and_sub_bound (L := L) hc₁_ne' hsgn hε_pos hz₀_ne hz₁_ne
    hz₂_ne hz₀_bd hu₀_lo hu₁_lo hnum_known hsmall_known
  rw [← hx₀, ← hx₁, ← hx₂] at hL1
  have hL1' : |basicExtractL (θ ε) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L| ≤
      KL * ε ^ 2 := by
    refine hL1.2.trans ?_
    have h1 : Cnum ≤ Cnum + 7 * |c₁| * Kθ := le_add_of_nonneg_right (by positivity)
    dsimp [KL]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)) (by positivity)
  have hθ_err' : |θ ε - basicExtractTheta (g ε)| ≤ Kθ * ε ^ 3 := by
    rw [abs_sub_comm]; exact hθ_err
  have hterm : Cnum * ε ^ 2 + |θ ε - basicExtractTheta (g ε)| * (7 * |c₁| / ε) ≤
      (Cnum + 7 * |c₁| * Kθ) * ε ^ 2 := by
    have h1 : |θ ε - basicExtractTheta (g ε)| * (7 * |c₁| / ε) ≤
        (Kθ * ε ^ 3) * (7 * |c₁| / ε) := by gcongr
    have h2 : (Kθ * ε ^ 3) * (7 * |c₁| / ε) = 7 * |c₁| * Kθ * ε ^ 2 := by
      field_simp [hε_pos.ne']
    linarith
  have hsmall_unknown :
      Mz * (Cnum * ε ^ 2 + |θ ε - basicExtractTheta (g ε)| * (7 * |c₁| / ε)) ≤ c₁ ^ 2 / 16 := by
    have hsub := small_quad_bound hMz_nn (by positivity : 0 ≤ Cnum + 7 * |c₁| * Kθ)
      hε_pos hε_le_one le_rfl hε_sub
    exact (mul_le_mul_of_nonneg_left hterm hMz_nn).trans hsub
  have hnum_unknown : |(z₁ - z₀) - basicExtractTheta (g ε) * (z₂ - z₁)| ≤
      (Cnum * ε ^ 2 + |θ ε - basicExtractTheta (g ε)| * (7 * |c₁| / ε)) * ε ^ 2 := by
    have h := hnum_bd (basicExtractTheta (g ε))
    dsimp [c₁, θ, z₀, z₁, z₂]
    have h1 : (Cnum * ε ^ 2 + |θ ε - basicExtractTheta (g ε)| * (7 * |c₁| / ε)) * ε ^ 2 =
        Cnum * ε ^ 4 + |θ ε - basicExtractTheta (g ε)| * (7 * |c₁| * ε) := by
      field_simp [hε_pos.ne']
    linarith
  have hL2 := (extractL_denom_pos_and_sub_bound (L := L) hc₁_ne' hsgn hε_pos hz₀_ne hz₁_ne
    hz₂_ne hz₀_bd hu₀_lo hu₁_lo hnum_unknown hsmall_unknown).2
  rw [← hx₀, ← hx₁, ← hx₂] at hL2
  have hL2' : |basicExtractL (basicExtractTheta (g ε)) (x ε t) (x ε (t + T))
      (x ε (t + 2 * T)) - L| ≤ KL * ε ^ 2 := by
    refine hL2.trans ?_; dsimp [KL]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hterm (by positivity)
  exact ⟨hL1.1, hL1', hθ_err, hL2'⟩

private theorem riccati_pointwise_of_ge_neg_half_ne_zero (b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hy₀ : -(ω / (2 * b)) ≤ y₀) (hy₀_ne : y₀ ≠ 0) (ht : 0 ≤ t)
    {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ → ℝ := fun ε ↦ basicTheta ε b ω
    let g : ℝ → ℝ := fun ε ↦
      basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))
    ∃ C_L ≥ 0, ∃ C_θ ≥ 0, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      x ε t - (1 + θ ε) * x ε (t + T) + θ ε * x ε (t + 2 * T) ≠ 0 ∧
      |basicExtractL (θ ε) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L| ≤ C_L * ε ^ 2 ∧
      |basicExtractTheta (g ε) - θ ε| ≤ C_θ * ε ^ 3 ∧
      |basicExtractL (basicExtractTheta (g ε)) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L| ≤
        C_L * ε ^ 2 := by
  by_cases hy₀_eq : y₀ = -(ω / (2 * b))
  · have hc₀_eq : y₀⁻¹ = -(2 * b / ω) := by rw [hy₀_eq, inv_neg, inv_div]
    have hc₁_ne : y₀⁻¹ + b / ω ≠ 0 := by
      rw [hc₀_eq]
      have hbw : 0 < b / ω := div_pos hb hω
      have h2 : 2 * b / ω = 2 * (b / ω) := by ring
      linarith
    have hTmax : 0 ≤ t + 3 * (2 * Real.pi / ω) := by positivity
    obtain ⟨CB, hCB_nn, C5, hC5_nn, hexp⟩ := basic_riccati_inv_expansion_neg_half hb hω hTmax
      (hx.mono fun _ h ↦ ⟨h.1, by rw [h.2, hy₀_eq]; ring⟩)
    rw [← hy₀_eq] at hexp
    have hest := basic_riccati_sample_estimates_of_expansion hb hω ht y₀⁻¹ hc₁_ne
      ⟨CB, hCB_nn, C5, hC5_nn, hexp.mono fun _ h ↦ ⟨fun s hs ↦ (h.1 s hs).ne, h.2.1, h.2.2⟩⟩
    exact riccati_pointwise_of_estimates b L ω t y₀⁻¹ hb hω hc₁_ne hest
  · have hbr : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0) := by
      have hgt : -(ω / (2 * b)) < y₀ := lt_of_le_of_ne hy₀ (Ne.symm hy₀_eq)
      rcases lt_or_gt_of_ne hy₀_ne with hlt | hpos
      · exact Or.inr ⟨hgt, hlt⟩
      · exact Or.inl hpos
    exact riccati_pointwise_of_estimates b L ω t y₀⁻¹ hb hω
      (inv_add_div_ne_zero_of_branch hb hω hbr) (basic_riccati_sample_estimates hb hω hbr ht hx)

private theorem basic_riccati_exists_unique_of_ge_neg_half {b ω y₀ Tmax : ℝ} (L : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hy₀ : -(ω / (2 * b)) ≤ y₀) (hT : 0 ≤ Tmax) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∃ x : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω Tmax x ∧
        x 0 = L + y₀ ∧
        ∀ x' : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω Tmax x' → x' 0 = L + y₀ →
          Set.EqOn x' x (Set.Icc 0 Tmax) := by
  by_cases hy₀0 : y₀ = 0
  · refine (basic_riccati_exists_unique_zero L hb hω hT).mono fun _ ⟨x, hsol, hx0, huniq⟩ ↦ ?_
    exact ⟨x, hsol, by simpa [hy₀0] using hx0,
      fun x' hx' hx'0 ↦ huniq x' hx' (by simpa [hy₀0] using hx'0)⟩
  · by_cases hy₀_eq : y₀ = -(ω / (2 * b))
    · obtain ⟨_, _, hex⟩ := basic_riccati_exists_unique_neg_half L hb hω hT
      refine hex.mono fun _ ⟨x, hsol, hx0, _, _, huniq⟩ ↦ ?_
      exact ⟨x, hsol, by rw [hy₀_eq]; exact hx0,
        fun x' hx' hx'0 ↦ huniq x' hx' (by rw [← hy₀_eq]; exact hx'0)⟩
    · have hbr : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0) := by
        have hgt : -(ω / (2 * b)) < y₀ := lt_of_le_of_ne hy₀ (Ne.symm hy₀_eq)
        rcases lt_or_gt_of_ne hy₀0 with hlt | hpos
        · exact Or.inr ⟨hgt, hlt⟩
        · exact Or.inl hpos
      exact (basic_riccati_exists_unique_small_eps L hb hω hbr hT).mono
        fun _ ⟨x, hsol, hx0, _, _, huniq⟩ ↦ ⟨x, hsol, hx0, huniq⟩

/-! ### Part 2: Maximal-Domain Proposition III.1 Extraction Asymptotics and Bounds -/

/-- Sharp $\mathcal{O}(\epsilon^3)$ decay-multiplier extraction error: along any family of
solutions $x_\epsilon$ of the full noiseless Riccati ODE with $x_\epsilon(0) = L + y_0$
($b, \omega > 0$, $y_0 \ge -\frac{\omega}{2b}$, $y_0 \ne 0$), for every $t \ge 0$, the four-point
cross-ratio estimator $\hat{\theta}(g(x_\epsilon(t), x_\epsilon(t+T), x_\epsilon(t+2T),
x_\epsilon(t+3T)))$ satisfies $\hat{\theta}(g) - \theta = \mathcal{O}(\epsilon^3)$ as
$\epsilon \to 0^+$. -/
theorem basictheo_riccati_theta_isBigO_eps_cube (b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hy₀ : -(ω / (2 * b)) ≤ y₀) (hy₀_ne : y₀ ≠ 0) (ht : 0 ≤ t)
    {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀) :
    let T : ℝ := 2 * Real.pi / ω
    (fun ε : ℝ ↦
      basicExtractTheta
        (basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))) -
        basicTheta ε b ω)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 3) := by
  intro T
  obtain ⟨_, _, C_θ, _, hev⟩ :=
    riccati_pointwise_of_ge_neg_half_ne_zero b L ω y₀ t hb hω hy₀ hy₀_ne ht hx
  refine Asymptotics.IsBigO.of_bound C_θ ?_
  filter_upwards [hev, Ioc_mem_nhdsGT zero_lt_one] with ε h hε_ioc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε_ioc.1.le 3)]
  exact h.2.2.1

/-- Maximal-domain Proposition III.1 on genuine solutions of the full
noiseless Riccati ODE for arbitrary $y_0 \in \mathbb{R}$, $b, \omega > 0$, $t \ge 0$, as
$\epsilon \to 0^+$:
1. Known-$\theta$ three-point limit extraction satisfies $\hat{L}(\theta, x_\epsilon(t),
   x_\epsilon(t+T), x_\epsilon(t+2T)) - L = \mathcal{O}(\epsilon^2)$;
2. Unknown-$\theta$ cross-ratio decay extraction satisfies $\hat{\theta}(g) - \theta =
   \mathcal{O}(\epsilon^2)$;
3. Unknown-$\theta$ four-point limit extraction satisfies
   $\hat{L}(\hat{\theta}(g), x_\epsilon(t), x_\epsilon(t+T), x_\epsilon(t+2T)) - L =
   \mathcal{O}(\epsilon^2)$.
The blowup regime $y_0 < -\frac{\omega}{2b}$ holds vacuously by finite-time non-existence on
$[0, \pi/\omega]$. -/
theorem basictheo_riccati_isBigO_eps_sq (b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (ht : 0 ≤ t)
    {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ → ℝ := fun ε ↦ basicTheta ε b ω
    let g : ℝ → ℝ := fun ε ↦
      basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))
    (fun ε ↦ basicExtractL (θ ε) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦ basicExtractTheta (g ε) - θ ε)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦
        basicExtractL (basicExtractTheta (g ε)) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) := by
  intro T θ g
  by_cases hy₀_lt : y₀ < -(ω / (2 * b))
  · obtain ⟨ε₀, hε₀_pos, h_nonex⟩ := basic_riccati_not_exists_of_lt_neg_half L hb hω hy₀_lt
    have hle : Real.pi / ω ≤ t + 3 * (2 * Real.pi / ω) := by
      have hpi : 0 < Real.pi / ω := by positivity
      have h2 : 2 * Real.pi / ω = 2 * (Real.pi / ω) := by ring
      linarith
    have h_false : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [hx, Ioo_mem_nhdsGT hε₀_pos] with ε h_sol hε
      exact h_nonex ε hε ⟨x ε, isBasicRiccatiSolOn_mono h_sol.1 hle, h_sol.2⟩
    refine ⟨Asymptotics.IsBigO.of_bound 0 (h_false.mono fun _ h ↦ h.elim),
      Asymptotics.IsBigO.of_bound 0 (h_false.mono fun _ h ↦ h.elim),
      Asymptotics.IsBigO.of_bound 0 (h_false.mono fun _ h ↦ h.elim)⟩
  · push Not at hy₀_lt
    by_cases hy₀0 : y₀ = 0
    · subst hy₀0
      exact basictheo_riccati_zero_isBigO_eps_sq b L ω t hb hω ht
        (hx.mono fun _ h ↦ ⟨h.1, by simpa using h.2⟩)
    · obtain ⟨C_L, _, C_θ, hCθ_nn, hev⟩ :=
        riccati_pointwise_of_ge_neg_half_ne_zero b L ω y₀ t hb hω hy₀_lt hy₀0 ht hx
      refine ⟨Asymptotics.IsBigO.of_bound C_L ?_, Asymptotics.IsBigO.of_bound C_θ ?_,
        Asymptotics.IsBigO.of_bound C_L ?_⟩
      · filter_upwards [hev] with ε h
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
        exact h.2.1
      · filter_upwards [hev, Ioc_mem_nhdsGT zero_lt_one] with ε h hε_ioc
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
        have hpow : ε ^ 3 ≤ ε ^ 2 := by nlinarith [hε_ioc.1, hε_ioc.2, sq_nonneg ε]
        exact h.2.2.1.trans (mul_le_mul_of_nonneg_left hpow hCθ_nn)
      · filter_upwards [hev] with ε h
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
        exact h.2.2.2

/-- Unconditional existence plus Proposition III.1 $\mathcal{O}(\epsilon^2)$
limit and decay extraction on $[0, t + 3T]$ for all $b, \omega > 0$,
$y_0 \ge -\frac{\omega}{2b}$, $L \in \mathbb{R}$, and $t \ge 0$. -/
theorem basictheo_riccati_exists_isBigO_eps_sq (b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hy₀ : -(ω / (2 * b)) ≤ y₀) (ht : 0 ≤ t) :
    let T : ℝ := 2 * Real.pi / ω
    ∃ x : ℝ → ℝ → ℝ,
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IsBasicRiccatiSolOn b L ε ω (t + 3 * T) (x ε) ∧ x ε 0 = L + y₀ ∧
        ∀ x' : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) x' → x' 0 = L + y₀ →
          Set.EqOn x' (x ε) (Set.Icc 0 (t + 3 * T))) ∧
      (fun ε ↦
        basicExtractL (basicTheta ε b ω) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦
        basicExtractTheta
          (basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))) -
          basicTheta ε b ω)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦
        basicExtractL
          (basicExtractTheta
            (basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))))
          (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) := by
  intro T
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hTmax : 0 ≤ t + 3 * T := by positivity
  have hex := basic_riccati_exists_unique_of_ge_neg_half L hb hω hy₀ hTmax
  classical
  let x : ℝ → ℝ → ℝ := fun ε ↦
    if h : ∃ f : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f ∧ f 0 = L + y₀
    then h.choose else fun _ ↦ L + y₀
  have hx_prop : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * T) (x ε) ∧ x ε 0 = L + y₀ ∧
      ∀ x' : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) x' → x' 0 = L + y₀ →
        Set.EqOn x' (x ε) (Set.Icc 0 (t + 3 * T)) := by
    filter_upwards [hex] with ε hε
    have hex_f : ∃ f : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f ∧ f 0 = L + y₀ :=
      ⟨hε.choose, hε.choose_spec.1, hε.choose_spec.2.1⟩
    have hx_eq : x ε = hex_f.choose := by dsimp [x]; split_ifs; rfl
    rw [hx_eq]
    exact ⟨hex_f.choose_spec.1, hex_f.choose_spec.2,
      fun x' hx' hx'0 ↦ basic_riccati_unique_on hex_f.choose_spec.1 hx'
        (hx'0.trans hex_f.choose_spec.2.symm)⟩
  have hx_base : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀ :=
    hx_prop.mono (fun _ h ↦ ⟨h.1, h.2.1⟩)
  obtain ⟨h1, h2, h3⟩ := basictheo_riccati_isBigO_eps_sq b L ω y₀ t hb hω ht hx_base
  exact ⟨x, hx_prop, h1, h2, h3⟩

private theorem isBasicRiccatiSolOn_of_ideal_highpass_loop_on
    {a b L ε ω Tmax : ℝ} {x : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc 0 Tmax))
    (hloop : ∀ s ∈ Set.Icc 0 Tmax, x s = x 0 -
      ∫ τ in (0 : ℝ)..s,
        idealHighPass a (fun u ↦ quadObjective a b L (x u + ε * Real.sin (ω * u))) τ *
          Real.sin (ω * τ)) :
    IsBasicRiccatiSolOn b L ε ω Tmax x := by
  refine ⟨hx, fun s hs ↦ ?_⟩
  let F : ℝ → ℝ := fun τ ↦
    idealHighPass a (fun u ↦ quadObjective a b L (x u + ε * Real.sin (ω * u))) τ *
      Real.sin (ω * τ)
  have hF_eq : F = fun τ ↦ b * (x τ - L + ε * Real.sin (ω * τ)) ^ 2 * Real.sin (ω * τ) := by
    ext τ; dsimp [F]; rw [idealHighPass_def, quadObjective_dither_sub_const]
  have hsin_cont : ContinuousOn (fun τ : ℝ ↦ Real.sin (ω * τ)) (Set.Icc 0 Tmax) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hF_cont : ContinuousOn F (Set.Icc 0 Tmax) := by
    rw [hF_eq]
    exact (continuousOn_const.fun_mul
      (((hx.fun_sub continuousOn_const).fun_add
        (continuousOn_const.fun_mul hsin_cont)).fun_pow 2)).fun_mul hsin_cont
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 s :=
    (hF_cont.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have : Fact (s ∈ Set.Icc 0 Tmax) := ⟨hs⟩
  have hint_deriv : HasDerivWithinAt (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, F τ) (F s)
      (Set.Icc 0 Tmax) s :=
    intervalIntegral.integral_hasDerivWithinAt_right hF_int
      (hF_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hF_cont s hs)
  have hFs : -F s = -(b * (x s - L + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)) := by
    rw [hF_eq]
  rw [← hFs]
  exact (hint_deriv.const_sub (x 0)).congr hloop (hloop s hs)

/-- Maximal-domain Proposition III.1 directly on
$[0, \infty)$-continuous solutions $x_\epsilon$ of the noiseless integral loop equation
for arbitrary $y_0 \in \mathbb{R}$, $b, \omega > 0$, $t \ge 0$, with `idealHighPass a` and
`quadObjective a b L`. -/
theorem basictheo_integral_loop_isBigO_eps_sq (a b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (ht : 0 ≤ t)
    {x : ℝ → ℝ → ℝ}
    (hcont : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ContinuousOn (x ε) (Set.Ici 0))
    (hx0 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ε 0 = L + y₀)
    (hloop : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ s ∈ Set.Ici (0 : ℝ), x ε s = x ε 0 -
      ∫ τ in (0 : ℝ)..s,
        idealHighPass a (fun u ↦ quadObjective a b L (x ε u + ε * Real.sin (ω * u))) τ *
          Real.sin (ω * τ)) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ → ℝ := fun ε ↦ basicTheta ε b ω
    let g : ℝ → ℝ := fun ε ↦
      basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))
    (fun ε ↦ basicExtractL (θ ε) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦ basicExtractTheta (g ε) - θ ε)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦
        basicExtractL (basicExtractTheta (g ε)) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) := by
  have hx_ricc : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀ := by
    filter_upwards [hcont, hx0, hloop] with ε hc h0 hl
    exact ⟨isBasicRiccatiSolOn_of_ideal_highpass_loop_on (hc.mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ hl s (Set.Icc_subset_Ici_self hs)), h0⟩
  exact basictheo_riccati_isBigO_eps_sq b L ω y₀ t hb hω ht hx_ricc

/-- Maximal-domain Proposition III.1 directly on finite-horizon
$[0, t + 3T]$-continuous solutions $x_\epsilon$ of the noiseless integral loop equation for
arbitrary $y_0 \in \mathbb{R}$, $b, \omega > 0$, $t \ge 0$, with `idealHighPass a` and
`quadObjective a b L`. -/
theorem basictheo_integral_loop_isBigO_eps_sq_on (a b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (ht : 0 ≤ t)
    {x : ℝ → ℝ → ℝ}
    (hcont : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ContinuousOn (x ε) (Set.Icc 0 (t + 3 * (2 * Real.pi / ω))))
    (hx0 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ε 0 = L + y₀)
    (hloop : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ s ∈ Set.Icc 0 (t + 3 * (2 * Real.pi / ω)), x ε s = x ε 0 -
        ∫ τ in (0 : ℝ)..s,
          idealHighPass a (fun u ↦ quadObjective a b L (x ε u + ε * Real.sin (ω * u))) τ *
            Real.sin (ω * τ)) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ → ℝ := fun ε ↦ basicTheta ε b ω
    let g : ℝ → ℝ :=
      fun ε ↦ basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))
    (fun ε ↦ basicExtractL (θ ε) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
    (fun ε ↦ basicExtractTheta (g ε) - θ ε) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
    (fun ε ↦ basicExtractL (basicExtractTheta (g ε))
        (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) := by
  have hx_ricc : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀ := by
    filter_upwards [hcont, hx0, hloop] with ε hc h0 hl
    exact ⟨isBasicRiccatiSolOn_of_ideal_highpass_loop_on hc hl, h0⟩
  exact basictheo_riccati_isBigO_eps_sq b L ω y₀ t hb hω ht hx_ricc

/-- Converse to `isBasicRiccatiSolOn_of_ideal_highpass_loop`: any solution of the noiseless
Riccati ODE `IsBasicRiccatiSolOn b L ε ω Tmax x` on `[0, Tmax]` ($T_{\max} \ge 0$) satisfies
the ideal high-pass integral loop equation on $[0, T_{\max}]$. -/
theorem integral_loop_on_of_isBasicRiccatiSolOn (a b L ε ω Tmax : ℝ) (hT : 0 ≤ Tmax)
    {x : ℝ → ℝ} (hx : IsBasicRiccatiSolOn b L ε ω Tmax x) :
    ∀ s ∈ Set.Icc 0 Tmax, x s = x 0 -
      ∫ τ in (0 : ℝ)..s,
        idealHighPass a (fun u ↦ quadObjective a b L (x u + ε * Real.sin (ω * u))) τ *
          Real.sin (ω * τ) := by
  intro s hs
  have huIcc : Set.uIcc (0 : ℝ) s ⊆ Set.Icc 0 Tmax :=
    Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ hs
  have hcont : ContinuousOn x (Set.uIcc 0 s) := hx.continuousOn.mono huIcc
  let f' : ℝ → ℝ := fun τ ↦ -(b * (x τ - L + ε * Real.sin (ω * τ)) ^ 2 * Real.sin (ω * τ))
  have hderiv : ∀ τ ∈ Set.Ioo (min (0 : ℝ) s) (max (0 : ℝ) s),
      HasDerivWithinAt x (f' τ) (Set.Ioi τ) τ := fun τ hτ ↦ by
    rw [min_eq_left hs.1, max_eq_right hs.1] at hτ
    have hτ_mem : τ ∈ Set.Icc 0 Tmax := ⟨hτ.1.le, hτ.2.le.trans hs.2⟩
    exact ((hx.hasDerivWithinAt τ hτ_mem).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le hs.2))).hasDerivWithinAt
  have hsin_cont : ContinuousOn (fun τ : ℝ ↦ Real.sin (ω * τ)) (Set.uIcc 0 s) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hf'_cont : ContinuousOn f' (Set.uIcc 0 s) := by
    dsimp [f']
    exact ((continuousOn_const.fun_mul
      (((hcont.fun_sub continuousOn_const).fun_add
        (continuousOn_const.fun_mul hsin_cont)).fun_pow 2)).fun_mul hsin_cont).fun_neg
  have hftc : (∫ τ in (0 : ℝ)..s, f' τ) = x s - x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hf'_cont.intervalIntegrable
  have hneg : (∫ τ in (0 : ℝ)..s,
      idealHighPass a (fun u ↦ quadObjective a b L (x u + ε * Real.sin (ω * u))) τ *
        Real.sin (ω * τ)) = -(∫ τ in (0 : ℝ)..s, f' τ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp [f']; rw [idealHighPass_def, quadObjective_dither_sub_const, neg_neg]
  linarith [hftc, hneg]

/-- Unconditional existence, uniqueness on `[0, t + 3T]`, and Proposition III.1
$\mathcal{O}(\epsilon^2)$ limit and decay extraction for solutions of the
noiseless ideal high-pass integral loop equation for any $a \in \mathbb{R}$,
$b, \omega > 0$, $y_0 \ge -\frac{\omega}{2b}$, $L \in \mathbb{R}$, and $t \ge 0$. -/
theorem basictheo_integral_loop_exists_isBigO_eps_sq (a b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hy₀ : -(ω / (2 * b)) ≤ y₀) (ht : 0 ≤ t) :
    let T : ℝ := 2 * Real.pi / ω
    ∃ x : ℝ → ℝ → ℝ,
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ContinuousOn (x ε) (Set.Icc 0 (t + 3 * T)) ∧
        (∀ s ∈ Set.Icc 0 (t + 3 * T), x ε s = x ε 0 -
          ∫ τ in (0 : ℝ)..s,
            idealHighPass a (fun u ↦ quadObjective a b L (x ε u + ε * Real.sin (ω * u))) τ *
              Real.sin (ω * τ)) ∧
        x ε 0 = L + y₀ ∧
        ∀ x' : ℝ → ℝ, ContinuousOn x' (Set.Icc 0 (t + 3 * T)) →
          (∀ s ∈ Set.Icc 0 (t + 3 * T), x' s = x' 0 -
            ∫ τ in (0 : ℝ)..s,
              idealHighPass a (fun u ↦ quadObjective a b L (x' u + ε * Real.sin (ω * u))) τ *
                Real.sin (ω * τ)) →
          x' 0 = L + y₀ →
          Set.EqOn x' (x ε) (Set.Icc 0 (t + 3 * T))) ∧
      (fun ε ↦
        basicExtractL (basicTheta ε b ω) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦
        basicExtractTheta
          (basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))) -
          basicTheta ε b ω)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦
        basicExtractL
          (basicExtractTheta
            (basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))))
          (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) := by
  intro T
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hTmax : 0 ≤ t + 3 * T := by positivity
  obtain ⟨x, hx_ricc, h1, h2, h3⟩ :=
    basictheo_riccati_exists_isBigO_eps_sq b L ω y₀ t hb hω hy₀ ht
  refine ⟨x, ?_, h1, h2, h3⟩
  filter_upwards [hx_ricc] with ε hε
  obtain ⟨hx_sol, hx0, hx_uniq⟩ := hε
  refine ⟨hx_sol.continuousOn,
    integral_loop_on_of_isBasicRiccatiSolOn a b L ε ω (t + 3 * T) hTmax hx_sol, hx0, ?_⟩
  intro x' hx'_cont hx'_loop hx'0
  exact hx_uniq x' (isBasicRiccatiSolOn_of_ideal_highpass_loop_on hx'_cont hx'_loop) hx'0

/-- Quantitative finite-$\epsilon$ threshold and explicit error constants for Proposition III.1
on `[0, t + 3T]` with uniform reciprocal box bounds across both non-crossing regimes $y_0 > 0$ and
$-\frac{\omega}{2b} < y_0 < 0$. -/
theorem basictheo_riccati_exists_with_bounds (b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω)
    (hy₀ : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0)) (ht : 0 ≤ t) :
    let T : ℝ := 2 * Real.pi / ω
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 * b / ω|
    let M_z : ℝ := |c₀| + 2 * b / ω + m_z / 2
    ∃ ε₀ > 0, ∃ C_L ≥ 0, ∃ C_θ ≥ 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∃ x : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω (t + 3 * T) x ∧ x 0 = L + y₀ ∧
        (∀ s ∈ Set.Icc 0 (t + 3 * T),
          m_z / 2 ≤ |(x s - L)⁻¹| ∧ |(x s - L)⁻¹| ≤ M_z) ∧
        x t - (1 + basicTheta ε b ω) * x (t + T) + basicTheta ε b ω * x (t + 2 * T) ≠ 0 ∧
        |basicExtractL (basicTheta ε b ω) (x t) (x (t + T)) (x (t + 2 * T)) - L| ≤
          C_L * ε ^ 2 ∧
        |basicExtractTheta (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))) -
          basicTheta ε b ω| ≤ C_θ * ε ^ 3 ∧
        |basicExtractL
          (basicExtractTheta
            (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))))
          (x t) (x (t + T)) (x (t + 2 * T)) - L| ≤ C_L * ε ^ 2 := by
  intro T c₀ m_z M_z
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hTmax : 0 ≤ t + 3 * T := by positivity
  have hy₀_ge : -(ω / (2 * b)) ≤ y₀ := by
    rcases hy₀ with hy_pos | ⟨hy_lo, _⟩
    · have : 0 < ω / (2 * b) := by positivity
      linarith
    · exact hy_lo.le
  have hy₀_ne : y₀ ≠ 0 := by rcases hy₀ with h | ⟨_, h⟩ <;> linarith
  have hex_box := basic_riccati_exists_unique_small_eps L hb hω hy₀ hTmax
  classical
  let x : ℝ → ℝ → ℝ := fun ε ↦
    if h : ∃ f : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f ∧ f 0 = L + y₀
    then h.choose else fun _ ↦ L + y₀
  have hx_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * T) (x ε) ∧ x ε 0 = L + y₀ ∧
      (∀ s ∈ Set.Icc 0 (t + 3 * T), m_z / 2 ≤ |(x ε s - L)⁻¹| ∧ |(x ε s - L)⁻¹| ≤ M_z) := by
    filter_upwards [hex_box] with ε hε
    obtain ⟨f, hf_sol, hf0, _, hf_box, hf_uniq⟩ := hε
    have hex_f : ∃ g : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) g ∧ g 0 = L + y₀ :=
      ⟨f, hf_sol, hf0⟩
    have hx_eq : x ε = hex_f.choose := by dsimp [x]; split_ifs; rfl
    rw [hx_eq]
    have heq : Set.EqOn hex_f.choose f (Set.Icc 0 (t + 3 * T)) :=
      hf_uniq hex_f.choose hex_f.choose_spec.1 hex_f.choose_spec.2
    refine ⟨hex_f.choose_spec.1, hex_f.choose_spec.2, fun s hs ↦ ?_⟩
    rw [heq hs]; exact hf_box s hs
  have hx_base : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀ :=
    hx_ev.mono fun _ h ↦ ⟨h.1, h.2.1⟩
  obtain ⟨C_L, hCL_nn, C_θ, hCθ_nn, hpt⟩ :=
    riccati_pointwise_of_ge_neg_half_ne_zero b L ω y₀ t hb hω hy₀_ge hy₀_ne ht hx_base
  have h_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∃ f : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f ∧ f 0 = L + y₀ ∧
        (∀ s ∈ Set.Icc 0 (t + 3 * T), m_z / 2 ≤ |(f s - L)⁻¹| ∧ |(f s - L)⁻¹| ≤ M_z) ∧
        f t - (1 + basicTheta ε b ω) * f (t + T) + basicTheta ε b ω * f (t + 2 * T) ≠ 0 ∧
        |basicExtractL (basicTheta ε b ω) (f t) (f (t + T)) (f (t + 2 * T)) - L| ≤
          C_L * ε ^ 2 ∧
        |basicExtractTheta (basicRatioG (f t) (f (t + T)) (f (t + 2 * T)) (f (t + 3 * T))) -
          basicTheta ε b ω| ≤ C_θ * ε ^ 3 ∧
        |basicExtractL
          (basicExtractTheta
            (basicRatioG (f t) (f (t + T)) (f (t + 2 * T)) (f (t + 3 * T))))
          (f t) (f (t + T)) (f (t + 2 * T)) - L| ≤ C_L * ε ^ 2 := by
    filter_upwards [hx_ev, hpt] with ε h_x h_p
    exact ⟨x ε, h_x.1, h_x.2.1, h_x.2.2, h_p.1, h_p.2.1, h_p.2.2.1, h_p.2.2.2⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨ε₀, hε₀_pos, h_ball⟩ := h_ev
  refine ⟨ε₀, hε₀_pos, C_L, hCL_nn, C_θ, hCθ_nn, fun ε hε ↦ ?_⟩
  exact h_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2) hε.1

/-- Quantitative finite-$\epsilon$ existence, denominator non-vanishing, and
$\mathcal{O}(\epsilon^2)$ limit extraction bounds on $[0, t + 3T]$ across the entire
maximal existence domain $y_0 \ge -\frac{\omega}{2b}$. -/
theorem basictheo_riccati_exists_with_L_bounds (b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hy₀ : -(ω / (2 * b)) ≤ y₀) (ht : 0 ≤ t) :
    let T : ℝ := 2 * Real.pi / ω
    ∃ ε₀ > 0, ∃ C_L ≥ 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∃ x : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω (t + 3 * T) x ∧ x 0 = L + y₀ ∧
        x t - (1 + basicTheta ε b ω) * x (t + T) + basicTheta ε b ω * x (t + 2 * T) ≠ 0 ∧
        |basicExtractL (basicTheta ε b ω) (x t) (x (t + T)) (x (t + 2 * T)) - L| ≤
          C_L * ε ^ 2 ∧
        |basicExtractL
          (basicExtractTheta
            (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))))
          (x t) (x (t + T)) (x (t + 2 * T)) - L| ≤ C_L * ε ^ 2 := by
  intro T
  by_cases hy₀0 : y₀ = 0
  · subst hy₀0
    obtain ⟨ε₀, hε₀_pos, C_L, hCL_nn, h⟩ :=
      basictheo_riccati_zero_exists_with_L_bounds b L ω t hb hω ht
    refine ⟨ε₀, hε₀_pos, C_L, hCL_nn, fun ε hε ↦ ?_⟩
    obtain ⟨x, hx_sol, hx0, hden, hL1, hL2⟩ := h ε hε
    exact ⟨x, hx_sol, by simpa using hx0, hden, hL1, hL2⟩
  · by_cases hy₀_eq : y₀ = -(ω / (2 * b))
    · have hT_pos : 0 < T := by dsimp [T]; positivity
      have hTmax : 0 ≤ t + 3 * T := by positivity
      have hc₀_eq : y₀⁻¹ = -(2 * b / ω) := by rw [hy₀_eq, inv_neg, inv_div]
      have hc₁_ne : y₀⁻¹ + b / ω ≠ 0 := by
        rw [hc₀_eq]
        have hbw : 0 < b / ω := div_pos hb hω
        have h2 : 2 * b / ω = 2 * (b / ω) := by ring
        linarith
      obtain ⟨_, _, hex_nh⟩ := basic_riccati_exists_unique_neg_half L hb hω hTmax
      classical
      let x : ℝ → ℝ → ℝ := fun ε ↦
        if h : ∃ f : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f ∧ f 0 = L + y₀
        then h.choose else fun _ ↦ L + y₀
      have hx_base : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀ := by
        filter_upwards [hex_nh] with ε hε
        have hex_f : ∃ f : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f ∧ f 0 = L + y₀ :=
          ⟨hε.choose, hε.choose_spec.1, by rw [hε.choose_spec.2.1, hy₀_eq]⟩
        have hx_eq : x ε = hex_f.choose := by dsimp [x]; split_ifs; rfl
        rw [hx_eq]; exact ⟨hex_f.choose_spec.1, hex_f.choose_spec.2⟩
      obtain ⟨CB, hCB_nn, C5, hC5_nn, hexp⟩ := basic_riccati_inv_expansion_neg_half hb hω hTmax
        (hx_base.mono fun _ h ↦ ⟨h.1, by rw [h.2, hy₀_eq]; ring⟩)
      rw [← hy₀_eq] at hexp
      have hest := basic_riccati_sample_estimates_of_expansion hb hω ht y₀⁻¹ hc₁_ne
        ⟨CB, hCB_nn, C5, hC5_nn, hexp.mono fun _ h ↦ ⟨fun s hs ↦ (h.1 s hs).ne, h.2.1, h.2.2⟩⟩
      obtain ⟨C_L, hCL_nn, _, _, hpt⟩ :=
        riccati_pointwise_of_estimates b L ω t y₀⁻¹ hb hω hc₁_ne hest
      have h_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ∃ f : ℝ → ℝ,
            IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f ∧ f 0 = L + y₀ ∧
            f t - (1 + basicTheta ε b ω) * f (t + T) + basicTheta ε b ω * f (t + 2 * T) ≠ 0 ∧
            |basicExtractL (basicTheta ε b ω) (f t) (f (t + T)) (f (t + 2 * T)) - L| ≤
              C_L * ε ^ 2 ∧
            |basicExtractL
              (basicExtractTheta
                (basicRatioG (f t) (f (t + T)) (f (t + 2 * T)) (f (t + 3 * T))))
              (f t) (f (t + T)) (f (t + 2 * T)) - L| ≤ C_L * ε ^ 2 := by
        filter_upwards [hx_base, hpt] with ε h_x h_p
        exact ⟨x ε, h_x.1, h_x.2, h_p.1, h_p.2.1, h_p.2.2.2⟩
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
      obtain ⟨ε₀, hε₀_pos, h_ball⟩ := h_ev
      refine ⟨ε₀, hε₀_pos, C_L, hCL_nn, fun ε hε ↦ ?_⟩
      exact h_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2) hε.1
    · have hbr : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0) := by
        have hgt : -(ω / (2 * b)) < y₀ := lt_of_le_of_ne hy₀ (Ne.symm hy₀_eq)
        rcases lt_or_gt_of_ne hy₀0 with hlt | hpos
        · exact Or.inr ⟨hgt, hlt⟩
        · exact Or.inl hpos
      obtain ⟨ε₀, hε₀_pos, C_L, hCL_nn, _, _, h⟩ :=
        basictheo_riccati_exists_with_bounds b L ω y₀ t hb hω hbr ht
      refine ⟨ε₀, hε₀_pos, C_L, hCL_nn, fun ε hε ↦ ?_⟩
      obtain ⟨x, hx_sol, hx0, _, hden, hL1, _, hL2⟩ := h ε hε
      exact ⟨x, hx_sol, hx0, hden, hL1, hL2⟩

end Papers.arxiv_2203_11696
