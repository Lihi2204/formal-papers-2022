module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludo Dekker, Kerim Đelić, Maarten van Dijk,
   Sven Holtrop, Noah Keuper, Lizanne van der Laan, Tess van Leeuwen, Caspar Meijs, Hanneke
   Schroten, Lisanne van Wijk, "Interpolating Location Data with Brownian Motion",
   arXiv:2207.01618 (v1), https://arxiv.org/abs/2207.01618v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01618.Background
public import Papers.arxiv_2207_01618.BrownianBridgeModel
public import Papers.arxiv_2207_01618.RiceLaguerre

/-!
# Limiting Properties of Expected Path Length, Diffusion MLE, and Radius of Gyration

This module formalizes Section 4.1.3, Section 4.2, Section 4.3,
Section 5.2, and Section 6.1 of `arXiv:2207.01618v1`:

1. **Parameter limits of the expected path length function `f(σ_m, T, d, n)`**
   (Section 4.1.3, lines 368–395):
   * `expectedPathLengthFun σ_m T d n =`
     `σ_m √(T(n - 1)) √(π / 2) L_{1/2}(-‖d‖² / (2 σ_m² T (n - 1)))`,
     its agreement with `E[ℓ^n(Z)]`, the lower bound `‖d‖ ≤ f(σ_m, T, d, n)`, and the round-trip
     Rayleigh specialization `f(σ_m, T, 0, n) = σ_m √((π / 2) T (n - 1))`.
   * Limits with respect to the diffusion coefficient `σ_m`:
     `lim_{σ_m ↓ 0} f(σ_m, T, d, n) = ‖d‖` and `lim_{σ_m → ∞} f(σ_m, T, d, n) = ∞`.
   * Limits with respect to the time horizon `T`:
     `lim_{T ↓ 0} f(σ_m, T, d, n) = ‖d‖` and `lim_{T → ∞} f(σ_m, T, d, n) = ∞`.
   * Limits with respect to the number of discretization steps `n` (both under analytic continuation
     `n → 1⁺`, `n → ∞` and discrete `n : ℕ → ∞`):
     `lim_{n ↓ 1} f(σ_m, T, d, n) = ‖d‖` and `lim_{n → ∞} f(σ_m, T, d, n) = ∞`.
   * Limits with respect to the endpoint displacement `d`:
     `lim_{‖d‖ → ∞} f(σ_m, T, d, n) = ∞` and
     `lim_{d → 0} f(σ_m, T, d, n) = σ_m √((π / 2) T (n - 1))`.
2. **Gap path-length estimator `L̂`** (Section 6.1, lines 616–621):
   * `gapPathLengthEstimator σ_hat T d = expectedPathLengthFun σ_hat T d T` and the lower bound
     `‖d‖ ≤ gapPathLengthEstimator σ_hat T d`.
3. **Diffusion-coefficient likelihood and maximum likelihood estimation**
   (Section 4.2, Equation (6), lines 404–426):
   * Midpoint observation density `bridgeObsPDF` on each interval `[t_{2k}, t_{2k+2}]`,
     joint likelihood `diffusionLikelihood` (`L(σ_m | (z_0, t_0), ..., (z_{2n}, t_{2n}))`),
     and the closed-form maximum likelihood variance estimator `diffusionVarianceMLE` with its
     global likelihood optimality theorem `diffusionLikelihood_le_at_sqrt_mle`.
4. **Radius of Gyration (`RoG`) and relative estimation error**
   (Section 4.3, Equation (7), lines 429–443, and Section 5.2, lines 505–509):
   * Center of gravity `pathCenter`, Radius of Gyration `radiusOfGyration`,
     Steiner / Huygens–König decomposition `mean_sq_dist_eq_radiusOfGyration_sq_add`,
     center-of-gravity optimality `radiusOfGyration_le_sqrt_mean_sq_dist`, translation invariance,
     and relative RoG estimation error `rogRelativeError`.

## Main declarations

* `Papers.arxiv_2207_01618.expectedPathLengthFun`,
  `Papers.arxiv_2207_01618.expectation_uniformDiscretePathLength_eq_expectedPathLengthFun`,
  `Papers.arxiv_2207_01618.norm_le_expectedPathLengthFun`,
  `Papers.arxiv_2207_01618.expectedPathLengthFun_zero_dist`.
* `Papers.arxiv_2207_01618.tendsto_expectedPathLengthFun_sigma_zero`,
  `Papers.arxiv_2207_01618.tendsto_expectedPathLengthFun_sigma_atTop`,
  `Papers.arxiv_2207_01618.tendsto_expectedPathLengthFun_horizon_zero`,
  `Papers.arxiv_2207_01618.tendsto_expectedPathLengthFun_horizon_atTop`,
  `Papers.arxiv_2207_01618.tendsto_expectedPathLengthFun_steps_one`,
  `Papers.arxiv_2207_01618.tendsto_expectedPathLengthFun_steps_atTop`,
  `Papers.arxiv_2207_01618.tendsto_expectedPathLengthFun_nat_steps_atTop`,
  `Papers.arxiv_2207_01618.tendsto_expectedPathLengthFun_dist_atTop`,
  `Papers.arxiv_2207_01618.tendsto_expectedPathLengthFun_dist_zero`.
* `Papers.arxiv_2207_01618.gapPathLengthEstimator`,
  `Papers.arxiv_2207_01618.norm_le_gapPathLengthEstimator`.
* `Papers.arxiv_2207_01618.bridgeSegmentHorizon`,
  `Papers.arxiv_2207_01618.bridgeSegmentDisp`,
  `Papers.arxiv_2207_01618.bridgeSegmentMean`,
  `Papers.arxiv_2207_01618.bridgeSegmentVar`,
  `Papers.arxiv_2207_01618.bridgeObsPDF`,
  `Papers.arxiv_2207_01618.diffusionLikelihood`,
  `Papers.arxiv_2207_01618.diffusionVarianceMLE`,
  `Papers.arxiv_2207_01618.diffusionLikelihood_le_at_sqrt_mle`.
* `Papers.arxiv_2207_01618.pathCenter`,
  `Papers.arxiv_2207_01618.radiusOfGyration`,
  `Papers.arxiv_2207_01618.mean_sq_dist_eq_radiusOfGyration_sq_add`,
  `Papers.arxiv_2207_01618.radiusOfGyration_le_sqrt_mean_sq_dist`,
  `Papers.arxiv_2207_01618.rogRelativeError`.

## Source correspondence

* `cbs_project.tex` (`arXiv:2207.01618v1`):
  * Section 4.1.3 (`cbs_project.tex:366–395`):
    `expectedPathLengthFun` and all parameter limit theorems.
  * Section 4.2 (Equation (6), `cbs_project.tex:398–426`):
    `bridgeObsPDF`, `diffusionLikelihood`, `diffusionVarianceMLE`,
    `diffusionLikelihood_le_at_sqrt_mle`.
  * Section 4.3 (Equation (7), `cbs_project.tex:429–443`) and
    Section 5.2 (`cbs_project.tex:505–509`):
    `pathCenter`, `radiusOfGyration`, `mean_sq_dist_eq_radiusOfGyration_sq_add`,
    `radiusOfGyration_le_sqrt_mean_sq_dist`, `rogRelativeError`.
  * Section 6.1 (`cbs_project.tex:612–621`): `gapPathLengthEstimator`,
    `norm_le_gapPathLengthEstimator`.

## Formalization Notes

* Section 4.2, Equation (6) (`cbs_project.tex:404, 422–424`): for `2m + 1` points
  `(z₀, t₀), ..., (z_{2m}, t_{2m})`, the paper writes `∏_{k=0}^n f_k(z_{2k+1})`, which goes out of
  bounds at `k = n` (`z_{2n+1}`, `z_{2n+2}`). `diffusionLikelihood` indexes over the `m` bridge
  segments `Finset.range m` (`k = 0, ..., m - 1`), matching Figure 1 (`cbs_project.tex:128–133`).
* Section 4.3, Equation (7) (`cbs_project.tex:431–435`): `radiusOfGyration` uses `‖z_i - z_c‖²`
  (supplying the omitted subscript `i` in `cbs_project.tex:433`) over 1-based indices
  `i ∈ Finset.Icc 1 n` (`1, ..., n`), matching `z_c = (1/n) ∑_{i=1}^n z_i`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01618

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

/-! ### 1. Limiting Properties of the Expected Path Length
(Section 4.1.3) -/

section ExpectedPathLengthLimits

/-- **Expected path length function** `f(σ_m, T, d, n)` (Section 4.1.3, line 370):
`f(σ_m, T, d, n) = σ_m √(T(n - 1)) √(π / 2) L_{1/2}(-‖d‖² / (2 σ_m² T (n - 1)))`.
Taking `n : ℝ` encompasses both discrete grid sizes `(n : ℕ)` and the analytic continuation in `n`
analyzed in Section 4.1.3 (line 386). -/
def expectedPathLengthFun (σ_m T : ℝ) (d : EuclideanSpace ℝ (Fin 2)) (n : ℝ) : ℝ :=
  σ_m * Real.sqrt (T * (n - 1)) * Real.sqrt (Real.pi / 2) *
    laguerreHalf (-‖d‖ ^ 2 / (2 * σ_m ^ 2 * T * (n - 1)))

/-- Definitional unfolding of `expectedPathLengthFun`. -/
theorem expectedPathLengthFun_def (σ_m T : ℝ) (d : EuclideanSpace ℝ (Fin 2)) (n : ℝ) :
    expectedPathLengthFun σ_m T d n =
      σ_m * Real.sqrt (T * (n - 1)) * Real.sqrt (Real.pi / 2) *
        laguerreHalf (-‖d‖ ^ 2 / (2 * σ_m ^ 2 * T * (n - 1))) := by
  rfl

/-- Agreement of `expectedPathLengthFun` with `E[ℓ^n(Z)]` from Equation (4)
(`cbs_project.tex:356`, Section 4.1.3 `cbs_project.tex:370`). -/
theorem expectation_uniformDiscretePathLength_eq_expectedPathLengthFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    {σ_m : ℝ} {T : ℝ≥0} (hσ : 0 < σ_m) (hT : 0 < T) (d : EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ ω, uniformDiscretePathLength n T (generalBrownianBridge2D σ_m T d W₁ W₂) ω ∂P =
      expectedPathLengthFun σ_m (T : ℝ) d (n : ℝ) := by
  exact expectation_uniformDiscretePathLength hW₁ hW₂ hIndep hσ hT d hn

/-- **Lower bound `‖d‖ ≤ f(σ_m, T, d, n)`** (Section 4.1.2 line 362 and Section 4.1.3 line 388):
for `0 < σ_m`, `0 < T`, and `1 < n`, `‖d‖ ≤ expectedPathLengthFun σ_m T d n`. -/
theorem norm_le_expectedPathLengthFun {σ_m T n : ℝ} (hσ : 0 < σ_m) (hT : 0 < T) (hn : 1 < n)
    (d : EuclideanSpace ℝ (Fin 2)) :
    ‖d‖ ≤ expectedPathLengthFun σ_m T d n := by
  have hn_sub : 0 < n - 1 := sub_pos.mpr hn
  have hσ_eff : 0 < σ_m * Real.sqrt (T * (n - 1)) := by positivity
  have h := le_mul_sqrt_pi_div_two_mul_laguerreHalf (norm_nonneg d) hσ_eff
  have hσ_sq : (σ_m * Real.sqrt (T * (n - 1))) ^ 2 = σ_m ^ 2 * T * (n - 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hσ_sq, show -‖d‖ ^ 2 / (2 * (σ_m ^ 2 * T * (n - 1))) =
    -‖d‖ ^ 2 / (2 * σ_m ^ 2 * T * (n - 1)) by ring] at h
  exact h

/-- **Round-trip Rayleigh specialization at `d = 0`** (Section 4.1.3, lines 390–393):
`f(σ_m, T, 0, n) = σ_m * √((π / 2) * T * (n - 1))`. -/
theorem expectedPathLengthFun_zero_dist {σ_m T n : ℝ} (hT : 0 ≤ T) (hn : 1 ≤ n) :
    expectedPathLengthFun σ_m T 0 n =
      σ_m * Real.sqrt (Real.pi / 2 * (T * (n - 1))) := by
  have hTn : 0 ≤ T * (n - 1) := mul_nonneg hT (sub_nonneg.mpr hn)
  rw [expectedPathLengthFun_def, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    laguerreHalf_zero, mul_one]
  rw [mul_assoc σ_m, ← Real.sqrt_mul hTn, mul_comm (T * (n - 1))]

/-- Master small-scale limit: for `0 ≤ A`,
`lim_{s → 0⁺} s * √(π / 2) * L_{1/2}(-A² / (2 s²)) = A`, derived from Equation (5)
(`cbs_project.tex:374`, `tendsto_sqrt_pi_div_two_mul_laguerreHalf`). -/
theorem tendsto_scale_mul_laguerreHalf_nhdsGT_zero {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun s : ℝ ↦ s * Real.sqrt (Real.pi / 2) * laguerreHalf (-A ^ 2 / (2 * s ^ 2)))
      (𝓝[>] 0) (𝓝 A) := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have h0 : (fun s : ℝ ↦
        s * Real.sqrt (Real.pi / 2) * laguerreHalf (-(0 : ℝ) ^ 2 / (2 * s ^ 2))) =
        fun s : ℝ ↦ s * Real.sqrt (Real.pi / 2) := by
      ext s
      simp
    rw [h0]
    have hcont : Continuous (fun s : ℝ ↦ s * Real.sqrt (Real.pi / 2)) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  · have hinv : Tendsto (fun s : ℝ ↦ s⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop := by
      simpa only [sq, id_eq] using Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id
    have hx : Tendsto (fun s : ℝ ↦ A ^ 2 * (s⁻¹) ^ 2) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop (sq_pos_of_pos hA_pos) (hsq.comp hinv)
    have hlim := (tendsto_sqrt_pi_div_two_mul_laguerreHalf.comp hx).const_mul A
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := hs
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hA_ne : A ≠ 0 := hA_pos.ne'
    dsimp only [Function.comp_apply]
    have h1 : Real.pi / (2 * (A ^ 2 * (s⁻¹) ^ 2)) = (s / A) ^ 2 * (Real.pi / 2) := by
      field_simp [hs_ne, hA_ne]
    have h2 : Real.sqrt (Real.pi / (2 * (A ^ 2 * (s⁻¹) ^ 2))) =
        (s / A) * Real.sqrt (Real.pi / 2) := by
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h3 : -(1 / 2 : ℝ) * (A ^ 2 * (s⁻¹) ^ 2) = -A ^ 2 / (2 * s ^ 2) := by
      field_simp [hs_ne]
    rw [h2, h3]
    field_simp [hA_ne]

/-- Master large-scale limit: for any `A : ℝ`,
`lim_{s → ∞} s * √(π / 2) * L_{1/2}(-A² / (2 s²)) = ∞`. -/
theorem tendsto_scale_mul_laguerreHalf_atTop (A : ℝ) :
    Tendsto (fun s : ℝ ↦ s * Real.sqrt (Real.pi / 2) * laguerreHalf (-A ^ 2 / (2 * s ^ 2)))
      atTop atTop := by
  have hlin : Tendsto (fun s : ℝ ↦ s * Real.sqrt (Real.pi / 2)) atTop atTop :=
    Tendsto.atTop_mul_const (by positivity) tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hu : 0 ≤ A ^ 2 / (2 * s ^ 2) := by positivity
  have hlag : 1 ≤ laguerreHalf (-A ^ 2 / (2 * s ^ 2)) := by
    rw [neg_div]
    exact one_le_laguerreHalf_neg hu
  calc
    s * Real.sqrt (Real.pi / 2) = s * Real.sqrt (Real.pi / 2) * 1 := (mul_one _).symm
    _ ≤ s * Real.sqrt (Real.pi / 2) * laguerreHalf (-A ^ 2 / (2 * s ^ 2)) :=
      mul_le_mul_of_nonneg_left hlag (by positivity)

private lemma expectedPathLengthFun_eq_scale {σ_m T n : ℝ} (hT : 0 ≤ T)
    (hn : 1 ≤ n) (d : EuclideanSpace ℝ (Fin 2)) :
    expectedPathLengthFun σ_m T d n =
      (σ_m * Real.sqrt (T * (n - 1))) * Real.sqrt (Real.pi / 2) *
        laguerreHalf (-‖d‖ ^ 2 / (2 * (σ_m * Real.sqrt (T * (n - 1))) ^ 2)) := by
  have hTn : 0 ≤ T * (n - 1) := mul_nonneg hT (sub_nonneg.mpr hn)
  rw [expectedPathLengthFun_def, mul_pow, Real.sq_sqrt hTn]
  congr 2
  ring

/-- **Limit `lim_{σ_m ↓ 0} f(σ_m, T, d, n) = ‖d‖`**
(Section 4.1.3, line 379). -/
theorem tendsto_expectedPathLengthFun_sigma_zero {T n : ℝ} (hT : 0 < T) (hn : 1 < n)
    (d : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun σ_m : ℝ ↦ expectedPathLengthFun σ_m T d n) (𝓝[>] 0) (𝓝 ‖d‖) := by
  have hTn : 0 < T * (n - 1) := mul_pos hT (sub_pos.mpr hn)
  have hc : 0 < Real.sqrt (T * (n - 1)) := Real.sqrt_pos.mpr hTn
  have hscale : Tendsto (fun σ_m : ℝ ↦ σ_m * Real.sqrt (T * (n - 1))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun σ_m : ℝ ↦ σ_m * Real.sqrt (T * (n - 1))) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ_m hσ
      exact mul_pos hσ hc
  have hlim := (tendsto_scale_mul_laguerreHalf_nhdsGT_zero (norm_nonneg d)).comp hscale
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ_m _
  exact (expectedPathLengthFun_eq_scale hT.le hn.le d).symm

/-- **Limit `lim_{σ_m → ∞} f(σ_m, T, d, n) = ∞`**
(Section 4.1.3, line 379). -/
theorem tendsto_expectedPathLengthFun_sigma_atTop {T n : ℝ} (hT : 0 < T) (hn : 1 < n)
    (d : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun σ_m : ℝ ↦ expectedPathLengthFun σ_m T d n) atTop atTop := by
  have hTn : 0 < T * (n - 1) := mul_pos hT (sub_pos.mpr hn)
  have hc : 0 < Real.sqrt (T * (n - 1)) := Real.sqrt_pos.mpr hTn
  have hscale : Tendsto (fun σ_m : ℝ ↦ σ_m * Real.sqrt (T * (n - 1))) atTop atTop :=
    Tendsto.atTop_mul_const hc tendsto_id
  have hlim := (tendsto_scale_mul_laguerreHalf_atTop ‖d‖).comp hscale
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ_m _
  exact (expectedPathLengthFun_eq_scale hT.le hn.le d).symm

/-- **Limit `lim_{T ↓ 0} f(σ_m, T, d, n) = ‖d‖`**
(Section 4.1.3, line 384). -/
theorem tendsto_expectedPathLengthFun_horizon_zero {σ_m n : ℝ} (hσ : 0 < σ_m) (hn : 1 < n)
    (d : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun T : ℝ ↦ expectedPathLengthFun σ_m T d n) (𝓝[>] 0) (𝓝 ‖d‖) := by
  have hn_sub : 0 < n - 1 := sub_pos.mpr hn
  have hscale : Tendsto (fun T : ℝ ↦ σ_m * Real.sqrt (T * (n - 1))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun T : ℝ ↦ σ_m * Real.sqrt (T * (n - 1))) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with T hT
      have hT_pos : 0 < T := hT
      rw [Set.mem_Ioi]
      positivity
  have hlim := (tendsto_scale_mul_laguerreHalf_nhdsGT_zero (norm_nonneg d)).comp hscale
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT_pos : 0 < T := hT
  exact (expectedPathLengthFun_eq_scale hT_pos.le hn.le d).symm

/-- **Limit `lim_{T → ∞} f(σ_m, T, d, n) = ∞`**
(Section 4.1.3, line 384). -/
theorem tendsto_expectedPathLengthFun_horizon_atTop {σ_m n : ℝ} (hσ : 0 < σ_m) (hn : 1 < n)
    (d : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun T : ℝ ↦ expectedPathLengthFun σ_m T d n) atTop atTop := by
  have hn_sub : 0 < n - 1 := sub_pos.mpr hn
  have hscale : Tendsto (fun T : ℝ ↦ σ_m * Real.sqrt (T * (n - 1))) atTop atTop :=
    Tendsto.const_mul_atTop hσ
      (Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const hn_sub tendsto_id))
  have hlim := (tendsto_scale_mul_laguerreHalf_atTop ‖d‖).comp hscale
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (expectedPathLengthFun_eq_scale hT hn.le d).symm

/-- **Limit `lim_{n ↓ 1} f(σ_m, T, d, n) = ‖d‖`** under analytic continuation in `n`
(Section 4.1.3, line 386). -/
theorem tendsto_expectedPathLengthFun_steps_one {σ_m T : ℝ} (hσ : 0 < σ_m) (hT : 0 < T)
    (d : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℝ ↦ expectedPathLengthFun σ_m T d n) (𝓝[>] 1) (𝓝 ‖d‖) := by
  have hscale : Tendsto (fun n : ℝ ↦ σ_m * Real.sqrt (T * (n - 1))) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun n : ℝ ↦ σ_m * Real.sqrt (T * (n - 1))) := by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with n hn
      have hn_sub : 0 < n - 1 := sub_pos.mpr hn
      rw [Set.mem_Ioi]
      positivity
  have hlim := (tendsto_scale_mul_laguerreHalf_nhdsGT_zero (norm_nonneg d)).comp hscale
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with n hn
  have hn1 : 1 < n := hn
  exact (expectedPathLengthFun_eq_scale hT.le hn1.le d).symm

/-- **Limit `lim_{n → ∞} f(σ_m, T, d, n) = ∞` (continuous parameter `n : ℝ`)**
(Section 4.1.3, line 386). -/
theorem tendsto_expectedPathLengthFun_steps_atTop {σ_m T : ℝ} (hσ : 0 < σ_m) (hT : 0 < T)
    (d : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℝ ↦ expectedPathLengthFun σ_m T d n) atTop atTop := by
  have hsub : Tendsto (fun n : ℝ ↦ n - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  have hscale : Tendsto (fun n : ℝ ↦ σ_m * Real.sqrt (T * (n - 1))) atTop atTop :=
    Tendsto.const_mul_atTop hσ
      (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop hT hsub))
  have hlim := (tendsto_scale_mul_laguerreHalf_atTop ‖d‖).comp hscale
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
  exact (expectedPathLengthFun_eq_scale hT.le hn d).symm

/-- **Limit `lim_{n → ∞} f(σ_m, T, d, n) = ∞` (discrete step count `n : ℕ`)**
(Section 4.1.3, line 386). -/
theorem tendsto_expectedPathLengthFun_nat_steps_atTop {σ_m T : ℝ} (hσ : 0 < σ_m) (hT : 0 < T)
    (d : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ ↦ expectedPathLengthFun σ_m T d (n : ℝ)) atTop atTop :=
  (tendsto_expectedPathLengthFun_steps_atTop hσ hT d).comp tendsto_natCast_atTop_atTop

/-- **Limit `lim_{‖d‖ → ∞} f(σ_m, T, d, n) = ∞`** along `cocompact (EuclideanSpace ℝ (Fin 2))`
(Section 4.1.3, lines 388–390), proved via the lower bound
`‖d‖ ≤ f(σ_m, T, d, n)`. -/
theorem tendsto_expectedPathLengthFun_dist_atTop {σ_m T n : ℝ} (hσ : 0 < σ_m) (hT : 0 < T)
    (hn : 1 < n) :
    Tendsto (fun d : EuclideanSpace ℝ (Fin 2) ↦ expectedPathLengthFun σ_m T d n)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
  tendsto_atTop_mono (norm_le_expectedPathLengthFun hσ hT hn) tendsto_norm_cocompact_atTop

/-- **Round-trip limit `lim_{d → 0} f(σ_m, T, d, n) = σ_m √((π / 2) T (n - 1))`**
(Section 4.1.3, lines 390–393). -/
theorem tendsto_expectedPathLengthFun_dist_zero {σ_m T n : ℝ} (hT : 0 ≤ T) (hn : 1 ≤ n) :
    Tendsto (fun d : EuclideanSpace ℝ (Fin 2) ↦ expectedPathLengthFun σ_m T d n)
      (𝓝 0) (𝓝 (σ_m * Real.sqrt (Real.pi / 2 * (T * (n - 1))))) := by
  rw [← expectedPathLengthFun_zero_dist hT hn]
  have hcont : Continuous (fun d : EuclideanSpace ℝ (Fin 2) ↦ expectedPathLengthFun σ_m T d n) := by
    unfold expectedPathLengthFun
    fun_prop
  exact hcont.tendsto 0

end ExpectedPathLengthLimits

/-! ### 2. Gap Path-Length Estimator `L̂` (Section 6.1) -/

section GapEstimator

/-- **Gap path-length estimator `L̂`** with one simulated point per unit time (`n = T`,
Section 6.1, line 618):
`L̂ = σ̂_m √(T(T - 1)) √(π / 2) L_{1/2}(-‖d‖² / (2 σ̂_m² T (T - 1)))`. -/
def gapPathLengthEstimator (σ_hat T : ℝ) (d : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  expectedPathLengthFun σ_hat T d T

/-- Definitional unfolding of `gapPathLengthEstimator`. -/
theorem gapPathLengthEstimator_def (σ_hat T : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    gapPathLengthEstimator σ_hat T d =
      σ_hat * Real.sqrt (T * (T - 1)) * Real.sqrt (Real.pi / 2) *
        laguerreHalf (-‖d‖ ^ 2 / (2 * σ_hat ^ 2 * T * (T - 1))) := by
  rfl

/-- **Lower bound `‖d‖ ≤ L̂`** (Section 6.1, line 620):
for `0 < σ̂_m` and `1 < T`, the gap path-length estimator is bounded below by the straight-line
distance `‖d‖`. -/
theorem norm_le_gapPathLengthEstimator {σ_hat T : ℝ} (hσ : 0 < σ_hat) (hT : 1 < T)
    (d : EuclideanSpace ℝ (Fin 2)) :
    ‖d‖ ≤ gapPathLengthEstimator σ_hat T d := by
  exact norm_le_expectedPathLengthFun hσ (zero_lt_one.trans hT) hT d

end GapEstimator

/-! ### 3. Estimating the Diffusion Coefficient via Maximum Likelihood
(Section 4.2, Equation (6)) -/

section DiffusionLikelihood

/-- **Horizon `T_k = t_{2k+2} - t_{2k}`** of the `k`-th estimation bridge on `[t_{2k}, t_{2k+2}]`
(Section 4.2, line 408). -/
def bridgeSegmentHorizon (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  t (2 * k + 2) - t (2 * k)

/-- Definitional unfolding of `bridgeSegmentHorizon`. -/
theorem bridgeSegmentHorizon_def (t : ℕ → ℝ) (k : ℕ) :
    bridgeSegmentHorizon t k = t (2 * k + 2) - t (2 * k) := by
  rfl

/-- **Displacement `d_k = z_{2k+2} - z_{2k}`** of the `k`-th estimation bridge
(Section 4.2, line 409). -/
def bridgeSegmentDisp (z : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  z (2 * k + 2) - z (2 * k)

/-- Definitional unfolding of `bridgeSegmentDisp`. -/
theorem bridgeSegmentDisp_def (z : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    bridgeSegmentDisp z k = z (2 * k + 2) - z (2 * k) := by
  rfl

/-- **Mean `m_k(u) = (u / T_k) d_k`** of the `k`-th estimation bridge at relative time
`u ∈ [0, T_k]` (Section 4.2, line 410). -/
def bridgeSegmentMean (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (k : ℕ) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  bridgeMean (bridgeSegmentHorizon t k) (bridgeSegmentDisp z k) u

/-- Definitional unfolding of `bridgeSegmentMean`. -/
theorem bridgeSegmentMean_def (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (k : ℕ) (u : ℝ) :
    bridgeSegmentMean z t k u =
      bridgeMean (bridgeSegmentHorizon t k) (bridgeSegmentDisp z k) u := by
  rfl

/-- **Per-coordinate variance `s_k²(u) = σ_m² u (T_k - u) / T_k`** of the `k`-th estimation bridge
at relative time `u ∈ [0, T_k]` (Section 4.2, line 411). -/
def bridgeSegmentVar (σ_m : ℝ) (t : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  bridgeVar σ_m (bridgeSegmentHorizon t k) u

/-- Definitional unfolding of `bridgeSegmentVar`. -/
theorem bridgeSegmentVar_def (σ_m : ℝ) (t : ℕ → ℝ) (k : ℕ) (u : ℝ) :
    bridgeSegmentVar σ_m t k u = bridgeVar σ_m (bridgeSegmentHorizon t k) u := by
  rfl

/-- **Observation probability density function `f_k(w)`** for the midpoint realization `z_{2k+1}`
at time `t_{2k+1}` on the `k`-th Brownian bridge between `(z_{2k}, t_{2k})` and
`(z_{2k+2}, t_{2k+2})` (Section 4.2, line 419):
`f_k(w) = (2π s_k²(u))⁻¹ exp (-‖w - z_{2k} - m_k(u)‖² / (2 s_k²(u)))` where
`u = t_{2k+1} - t_{2k}`. -/
def bridgeObsPDF (σ_m : ℝ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (k : ℕ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let u := t (2 * k + 1) - t (2 * k)
  let s2 := bridgeSegmentVar σ_m t k u
  (2 * Real.pi * s2)⁻¹ *
    Real.exp (-‖w - z (2 * k) - bridgeSegmentMean z t k u‖ ^ 2 / (2 * s2))

/-- Definitional unfolding of `bridgeObsPDF`. -/
theorem bridgeObsPDF_def (σ_m : ℝ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (k : ℕ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    bridgeObsPDF σ_m z t k w =
      (2 * Real.pi * bridgeSegmentVar σ_m t k (t (2 * k + 1) - t (2 * k)))⁻¹ *
        Real.exp (-‖w - z (2 * k) - bridgeSegmentMean z t k (t (2 * k + 1) - t (2 * k))‖ ^ 2 /
          (2 * bridgeSegmentVar σ_m t k (t (2 * k + 1) - t (2 * k)))) := by
  rfl

/-- Identification of `bridgeObsPDF` with `isotropicBivariateNormalPDF` (Definition A.2,
`cbs_project.tex:707–712`, Section 4.2 `cbs_project.tex:420`) when `t_{2k} ≤ t_{2k+1} ≤ t_{2k+2}`
and `0 < T_k`. -/
theorem bridgeObsPDF_eq_isotropicBivariateNormalPDF (σ_m : ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (k : ℕ)
    (h1 : t (2 * k) ≤ t (2 * k + 1)) (h2 : t (2 * k + 1) ≤ t (2 * k + 2))
    (w : EuclideanSpace ℝ (Fin 2)) :
    bridgeObsPDF σ_m z t k w =
      isotropicBivariateNormalPDF
        (z (2 * k) + bridgeSegmentMean z t k (t (2 * k + 1) - t (2 * k)))
        (Real.sqrt (bridgeSegmentVar σ_m t k (t (2 * k + 1) - t (2 * k)))) w := by
  have hs2_nn : 0 ≤ bridgeSegmentVar σ_m t k (t (2 * k + 1) - t (2 * k)) := by
    rw [bridgeSegmentVar, bridgeVar_def, bridgeSegmentHorizon]
    have hu : 0 ≤ t (2 * k + 1) - t (2 * k) := sub_nonneg.mpr h1
    have hTu : 0 ≤ (t (2 * k + 2) - t (2 * k)) - (t (2 * k + 1) - t (2 * k)) := by linarith
    have hT : 0 ≤ t (2 * k + 2) - t (2 * k) := by linarith
    positivity
  rw [bridgeObsPDF_def, isotropicBivariateNormalPDF_def, Real.sq_sqrt hs2_nn, sub_add_eq_sub_sub]

/-- **Likelihood function `L(σ_m | (z_0, t_0), ..., (z_{2m}, t_{2m}))`** of the diffusion
coefficient `σ_m` across `m` independent Brownian bridge segments
(Section 4.2, Equation (6), line 423). -/
def diffusionLikelihood (m : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (σ_m : ℝ) : ℝ :=
  ∏ k ∈ Finset.range m, bridgeObsPDF σ_m z t k (z (2 * k + 1))

/-- Definitional unfolding of `diffusionLikelihood`. -/
theorem diffusionLikelihood_def (m : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ)
    (σ_m : ℝ) :
    diffusionLikelihood m z t σ_m =
      ∏ k ∈ Finset.range m, bridgeObsPDF σ_m z t k (z (2 * k + 1)) := by
  rfl

/-- Time-geometry factor `τ_k = (t_{2k+1} - t_{2k})(t_{2k+2} - t_{2k+1}) / (t_{2k+2} - t_{2k})`
of the `k`-th bridge segment, so that `s_k²(t_{2k+1} - t_{2k}) = σ_m² * τ_k`. -/
def bridgeSegmentTimeFactor (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  let u := t (2 * k + 1) - t (2 * k)
  let Tk := bridgeSegmentHorizon t k
  u * (Tk - u) / Tk

/-- Definitional unfolding of `bridgeSegmentTimeFactor`. -/
theorem bridgeSegmentTimeFactor_def (t : ℕ → ℝ) (k : ℕ) :
    bridgeSegmentTimeFactor t k =
      (t (2 * k + 1) - t (2 * k)) * (bridgeSegmentHorizon t k - (t (2 * k + 1) - t (2 * k))) /
        bridgeSegmentHorizon t k := by
  rfl

/-- Factorization
`bridgeSegmentVar σ_m t k (t_{2k+1} - t_{2k}) = σ_m² * bridgeSegmentTimeFactor t k`. -/
theorem bridgeSegmentVar_eq_mul_timeFactor (σ_m : ℝ) (t : ℕ → ℝ) (k : ℕ) :
    bridgeSegmentVar σ_m t k (t (2 * k + 1) - t (2 * k)) =
      σ_m ^ 2 * bridgeSegmentTimeFactor t k := by
  rw [bridgeSegmentVar_def, bridgeVar_def, bridgeSegmentTimeFactor_def]

/-- Normalized squared midpoint residual of the `k`-th bridge segment:
`R_k = ‖z_{2k+1} - z_{2k} - m_k(t_{2k+1} - t_{2k})‖² / τ_k`. -/
def bridgeNormalizedSqResidual (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  ‖z (2 * k + 1) - z (2 * k) - bridgeSegmentMean z t k (t (2 * k + 1) - t (2 * k))‖ ^ 2 /
    bridgeSegmentTimeFactor t k

/-- Definitional unfolding of `bridgeNormalizedSqResidual`. -/
theorem bridgeNormalizedSqResidual_def (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (k : ℕ) :
    bridgeNormalizedSqResidual z t k =
      ‖z (2 * k + 1) - z (2 * k) - bridgeSegmentMean z t k (t (2 * k + 1) - t (2 * k))‖ ^ 2 /
        bridgeSegmentTimeFactor t k := by
  rfl

/-- **Closed-form Maximum Likelihood Estimator `σ̂_m²`** for the diffusion variance `σ_m²`
maximizing the likelihood `diffusionLikelihood m z t` (Section 4.2, lines 422–426):
`σ̂_m² = (1 / (2m)) ∑_{k=0}^{m-1} ‖z_{2k+1} - z_{2k} - m_k(t_{2k+1} - t_{2k})‖² / τ_k`. -/
def diffusionVarianceMLE (m : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range m, bridgeNormalizedSqResidual z t k) / (2 * (m : ℝ))

/-- Definitional unfolding of `diffusionVarianceMLE`. -/
theorem diffusionVarianceMLE_def (m : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) :
    diffusionVarianceMLE m z t =
      (∑ k ∈ Finset.range m, bridgeNormalizedSqResidual z t k) / (2 * (m : ℝ)) := by
  rfl

/-- Explicit product-exponential factorization of `diffusionLikelihood`:
`L(σ_m) = (∏_{k=0}^{m-1} (2π τ_k)⁻¹) * (σ_m²)⁻ᵐ * exp (- (∑_{k=0}^{m-1} R_k) / (2 σ_m²))`. -/
theorem diffusionLikelihood_eq_prod_mul_exp (m : ℕ)
    (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (σ_m : ℝ) :
    diffusionLikelihood m z t σ_m =
      (∏ k ∈ Finset.range m, (2 * Real.pi * bridgeSegmentTimeFactor t k)⁻¹) *
        ((σ_m ^ 2) ^ m)⁻¹ *
        Real.exp (-(∑ k ∈ Finset.range m, bridgeNormalizedSqResidual z t k) / (2 * σ_m ^ 2)) := by
  rw [diffusionLikelihood_def]
  have hfactor : ∀ k : ℕ,
      bridgeObsPDF σ_m z t k (z (2 * k + 1)) =
        (2 * Real.pi * bridgeSegmentTimeFactor t k)⁻¹ * (σ_m ^ 2)⁻¹ *
          Real.exp (-bridgeNormalizedSqResidual z t k / (2 * σ_m ^ 2)) := by
    intro k
    rw [bridgeObsPDF_def, bridgeSegmentVar_eq_mul_timeFactor, bridgeNormalizedSqResidual]
    have h1 : (2 * Real.pi * (σ_m ^ 2 * bridgeSegmentTimeFactor t k))⁻¹ =
        (2 * Real.pi * bridgeSegmentTimeFactor t k)⁻¹ * (σ_m ^ 2)⁻¹ := by
      rw [← mul_inv]
      congr 1
      ring
    have h2 :
        -‖z (2 * k + 1) - z (2 * k) - bridgeSegmentMean z t k (t (2 * k + 1) - t (2 * k))‖ ^ 2 /
          (2 * (σ_m ^ 2 * bridgeSegmentTimeFactor t k)) =
        -(‖z (2 * k + 1) - z (2 * k) - bridgeSegmentMean z t k (t (2 * k + 1) - t (2 * k))‖ ^ 2 /
          bridgeSegmentTimeFactor t k) / (2 * σ_m ^ 2) := by
      ring
    rw [h1, h2]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Real.exp_sum, inv_pow]
  congr 2
  rw [neg_div, Finset.sum_div]
  simp [neg_div]

/-- **Global Maximum Likelihood Optimality Theorem** (Section 4.2,
lines 422–426):
when `t_{2k} < t_{2k+1} < t_{2k+2}` for all `k < m` and `0 < diffusionVarianceMLE m z t`,
`σ̂_m = √(diffusionVarianceMLE m z t)` is a global maximizer of `diffusionLikelihood m z t σ_m`
over all `σ_m : ℝ`. -/
theorem diffusionLikelihood_le_at_sqrt_mle {m : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ)
    (ht : ∀ k ∈ Finset.range m, t (2 * k) < t (2 * k + 1) ∧ t (2 * k + 1) < t (2 * k + 2))
    (hmle : 0 < diffusionVarianceMLE m z t) (σ_m : ℝ) :
    diffusionLikelihood m z t σ_m ≤
      diffusionLikelihood m z t (Real.sqrt (diffusionVarianceMLE m z t)) := by
  have hτ_pos : ∀ k ∈ Finset.range m, 0 < bridgeSegmentTimeFactor t k := by
    intro k hk
    rcases ht k hk with ⟨h1, h2⟩
    rw [bridgeSegmentTimeFactor, bridgeSegmentHorizon]
    have hu : 0 < t (2 * k + 1) - t (2 * k) := sub_pos.mpr h1
    have hTu : 0 < (t (2 * k + 2) - t (2 * k)) - (t (2 * k + 1) - t (2 * k)) := by linarith
    have hT : 0 < t (2 * k + 2) - t (2 * k) := by linarith
    positivity
  have hC_pos : 0 < ∏ k ∈ Finset.range m, (2 * Real.pi * bridgeSegmentTimeFactor t k)⁻¹ := by
    refine Finset.prod_pos fun k hk ↦ ?_
    have := hτ_pos k hk
    positivity
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    simp [diffusionVarianceMLE] at hmle
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  let vHat := diffusionVarianceMLE m z t
  have hsum : ∑ k ∈ Finset.range m, bridgeNormalizedSqResidual z t k = 2 * (m : ℝ) * vHat := by
    dsimp [vHat, diffusionVarianceMLE]
    field_simp [hm_pos.ne']
  rw [diffusionLikelihood_eq_prod_mul_exp, diffusionLikelihood_eq_prod_mul_exp,
    Real.sq_sqrt hmle.le, hsum]
  by_cases hσ0 : σ_m = 0
  · subst hσ0
    have h02 : (0 : ℝ) ^ 2 = 0 := by ring
    rw [h02, zero_pow hm0, inv_zero, mul_zero, zero_mul]
    positivity
  · have hσ2 : 0 < σ_m ^ 2 := sq_pos_of_ne_zero hσ0
    let u : ℝ := vHat / σ_m ^ 2
    have hu_pos : 0 < u := div_pos hmle hσ2
    have hbound : u * Real.exp (-u) ≤ Real.exp (-1) := by
      have h1 : u ≤ Real.exp (u - 1) := by
        linarith [Real.add_one_le_exp (u - 1)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
      rwa [← Real.exp_add, show u - 1 + -u = -1 by ring] at h2
    have hpow : (u * Real.exp (-u)) ^ m ≤ (Real.exp (-1)) ^ m :=
      pow_le_pow_left₀ (by positivity) hbound m
    have hv0 : vHat ≠ 0 := hmle.ne'
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      show (m : ℝ) * (-u) = -(2 * (m : ℝ) * vHat) / (2 * σ_m ^ 2) by
        dsimp [u]; field_simp [hσ2.ne'],
      show (m : ℝ) * (-1 : ℝ) = -(2 * (m : ℝ) * vHat) / (2 * vHat) by
        field_simp [hv0]] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hC_pos.le (inv_nonneg.mpr (pow_nonneg hmle.le m)))
    have hrew : (∏ k ∈ Finset.range m, (2 * Real.pi * bridgeSegmentTimeFactor t k)⁻¹) *
        (vHat ^ m)⁻¹ *
        (u ^ m * Real.exp (-(2 * (m : ℝ) * vHat) / (2 * σ_m ^ 2))) =
        (∏ k ∈ Finset.range m, (2 * Real.pi * bridgeSegmentTimeFactor t k)⁻¹) *
        ((σ_m ^ 2) ^ m)⁻¹ *
        Real.exp (-(2 * (m : ℝ) * vHat) / (2 * σ_m ^ 2)) := by
      have hu_pow : (vHat ^ m)⁻¹ * u ^ m = ((σ_m ^ 2) ^ m)⁻¹ := by
        dsimp [u]
        rw [div_pow]
        have hv_ne : vHat ^ m ≠ 0 := pow_ne_zero m hmle.ne'
        field_simp [hv_ne]
      calc
        (∏ k ∈ Finset.range m, (2 * Real.pi * bridgeSegmentTimeFactor t k)⁻¹) *
            (vHat ^ m)⁻¹ *
            (u ^ m * Real.exp (-(2 * (m : ℝ) * vHat) / (2 * σ_m ^ 2)))
          = (∏ k ∈ Finset.range m, (2 * Real.pi * bridgeSegmentTimeFactor t k)⁻¹) *
              ((vHat ^ m)⁻¹ * u ^ m) *
              Real.exp (-(2 * (m : ℝ) * vHat) / (2 * σ_m ^ 2)) := by ring
        _ = (∏ k ∈ Finset.range m, (2 * Real.pi * bridgeSegmentTimeFactor t k)⁻¹) *
              ((σ_m ^ 2) ^ m)⁻¹ *
              Real.exp (-(2 * (m : ℝ) * vHat) / (2 * σ_m ^ 2)) := by rw [hu_pow]
    linarith [hmul, hrew]

end DiffusionLikelihood

/-! ### 4. Radius of Gyration and Relative RoG Error
(Section 4.3, Equation (7), and Section 5.2) -/

section RadiusOfGyration

/-- **Weighted center / center of gravity** `z_c = z̄_n = (1 / n) ∑_{i=1}^n z_i` of a planar path
`z_1, ..., z_n` (Section 4.3, line 435). -/
def pathCenter (n : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, z i

/-- Definitional unfolding of `pathCenter`. -/
theorem pathCenter_def (n : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) :
    pathCenter n z = (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, z i := by
  rfl

/-- **Radius of Gyration (`RoG`)** of a planar path `P = ((z_1, t_1), ..., (z_n, t_n))`
(Section 4.3, Equation (7), line 433):
`RoG = √((1 / n) ∑_{i=1}^n ‖z_i - z_c‖²)`. -/
def radiusOfGyration (n : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ‖z i - pathCenter n z‖ ^ 2)

/-- Definitional unfolding of `radiusOfGyration`. -/
theorem radiusOfGyration_def (n : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) :
    radiusOfGyration n z =
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ‖z i - pathCenter n z‖ ^ 2) := by
  rfl

/-- `radiusOfGyration n z` is always nonnegative. -/
theorem radiusOfGyration_nonneg (n : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ radiusOfGyration n z := by
  exact Real.sqrt_nonneg _

/-- Squared Radius of Gyration:
`(radiusOfGyration n z)² = (1 / n) ∑_{i=1}^n ‖z_i - z_c‖²`. -/
theorem radiusOfGyration_sq (n : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin 2)) :
    radiusOfGyration n z ^ 2 =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ‖z i - pathCenter n z‖ ^ 2 := by
  rw [radiusOfGyration_def, Real.sq_sqrt]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The deviations `z_i - z_c` from the center of gravity sum to zero when `1 ≤ n`. -/
theorem sum_sub_pathCenter_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (z : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ∑ i ∈ Finset.Icc 1 n, (z i - pathCenter n z) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hcard : (Finset.Icc 1 n).card = n := by simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ,
    pathCenter_def, smul_smul, mul_inv_cancel₀ hn_ne, one_smul, sub_self]

/-- **Steiner / Huygens–König decomposition for the Radius of Gyration**:
for `1 ≤ n` and any reference point `a ∈ ℝ²`,
`(1 / n) ∑_{i=1}^n ‖z_i - a‖² = RoG(z)² + ‖z_c - a‖²`. -/
theorem mean_sq_dist_eq_radiusOfGyration_sq_add {n : ℕ} (hn : 1 ≤ n)
    (z : ℕ → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 2)) :
    (n : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 n, ‖z i - a‖ ^ 2) =
      radiusOfGyration n z ^ 2 + ‖pathCenter n z - a‖ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hcard : (Finset.Icc 1 n).card = n := by simp
  have hpt : ∀ i : ℕ,
      ‖z i - a‖ ^ 2 =
        ‖z i - pathCenter n z‖ ^ 2 + 2 * ⟪z i - pathCenter n z, pathCenter n z - a⟫ +
          ‖pathCenter n z - a‖ ^ 2 := by
    intro i
    have hsplit : z i - a = (z i - pathCenter n z) + (pathCenter n z - a) := by abel
    rw [hsplit, norm_add_sq_real]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    sum_sub_pathCenter_eq_zero hn z, inner_zero_left, mul_zero, add_zero, Finset.sum_const,
    hcard, nsmul_eq_mul, radiusOfGyration_sq]
  field_simp [hn_ne]

/-- **Optimality of the center of gravity `z_c`** (Section 4.3, line 435):
for `1 ≤ n` and any point `a ∈ ℝ²`, the Radius of Gyration around `z_c` is less than or equal to
the root-mean-square distance around `a`. -/
theorem radiusOfGyration_le_sqrt_mean_sq_dist {n : ℕ} (hn : 1 ≤ n)
    (z : ℕ → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 2)) :
    radiusOfGyration n z ≤
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ‖z i - a‖ ^ 2) := by
  rw [← Real.sqrt_sq (radiusOfGyration_nonneg n z),
    mean_sq_dist_eq_radiusOfGyration_sq_add hn z a]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Translation of a path by `c ∈ ℝ²` shifts its center of gravity by `c` when `1 ≤ n`. -/
theorem pathCenter_add_const {n : ℕ} (hn : 1 ≤ n)
    (z : ℕ → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    pathCenter n (fun i ↦ z i + c) = pathCenter n z + c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hcard : (Finset.Icc 1 n).card = n := by simp
  rw [pathCenter_def, pathCenter_def, Finset.sum_add_distrib, Finset.sum_const, hcard,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

/-- **Translation invariance of the Radius of Gyration**: for `1 ≤ n` and `c ∈ ℝ²`,
`RoG(z + c) = RoG(z)`. -/
theorem radiusOfGyration_add_const {n : ℕ} (hn : 1 ≤ n)
    (z : ℕ → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    radiusOfGyration n (fun i ↦ z i + c) = radiusOfGyration n z := by
  rw [radiusOfGyration_def, radiusOfGyration_def, pathCenter_add_const hn z c]
  simp [add_sub_add_right_eq_sub]

/-- For a stationary path `z_i = c`, the Radius of Gyration is `0`. -/
@[simp]
theorem radiusOfGyration_const {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) :
    radiusOfGyration n (fun _ ↦ c) = 0 := by
  have h := radiusOfGyration_add_const hn (fun _ ↦ 0) c
  simp only [zero_add] at h
  rw [h, radiusOfGyration_def, pathCenter_def]
  simp

/-- **Relative Radius-of-Gyration estimation error**
`error = RoG(P_after) / RoG(P_before)` (Section 5.2, lines 507–509). -/
def rogRelativeError (n : ℕ) (zAfter zBefore : ℕ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radiusOfGyration n zAfter / radiusOfGyration n zBefore

/-- Definitional unfolding of `rogRelativeError`. -/
theorem rogRelativeError_def (n : ℕ) (zAfter zBefore : ℕ → EuclideanSpace ℝ (Fin 2)) :
    rogRelativeError n zAfter zBefore =
      radiusOfGyration n zAfter / radiusOfGyration n zBefore := by
  rfl

/-- `rogRelativeError n zAfter zBefore` is always nonnegative. -/
theorem rogRelativeError_nonneg (n : ℕ) (zAfter zBefore : ℕ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ rogRelativeError n zAfter zBefore := by
  exact div_nonneg (radiusOfGyration_nonneg n zAfter) (radiusOfGyration_nonneg n zBefore)

/-- Perfect RoG estimation corresponds to `rogRelativeError = 1`
(Section 5.2, line 509). -/
theorem rogRelativeError_eq_one_iff (n : ℕ) (zAfter zBefore : ℕ → EuclideanSpace ℝ (Fin 2))
    (hBefore : 0 < radiusOfGyration n zBefore) :
    rogRelativeError n zAfter zBefore = 1 ↔
      radiusOfGyration n zAfter = radiusOfGyration n zBefore := by
  exact div_eq_one_iff_eq hBefore.ne'

/-- Underestimation of the Radius of Gyration corresponds to `rogRelativeError < 1`
(Section 5.2, line 509). -/
theorem rogRelativeError_lt_one_iff (n : ℕ) (zAfter zBefore : ℕ → EuclideanSpace ℝ (Fin 2))
    (hBefore : 0 < radiusOfGyration n zBefore) :
    rogRelativeError n zAfter zBefore < 1 ↔
      radiusOfGyration n zAfter < radiusOfGyration n zBefore := by
  exact div_lt_one hBefore

/-- Overestimation of the Radius of Gyration corresponds to `1 < rogRelativeError`
(Section 5.2, line 509). -/
theorem one_lt_rogRelativeError_iff (n : ℕ) (zAfter zBefore : ℕ → EuclideanSpace ℝ (Fin 2))
    (hBefore : 0 < radiusOfGyration n zBefore) :
    1 < rogRelativeError n zAfter zBefore ↔
      radiusOfGyration n zBefore < radiusOfGyration n zAfter := by
  exact one_lt_div hBefore

end RadiusOfGyration

end Papers.arxiv_2207_01618

end
