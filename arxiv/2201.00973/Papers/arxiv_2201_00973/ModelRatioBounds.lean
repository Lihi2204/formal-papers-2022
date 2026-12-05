module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeng Sun and Jorge Nocedal, "A Trust
   Region Method for the Optimization of Noisy Functions", arXiv:2201.00973,
   https://arxiv.org/abs/2201.00973. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2201_00973.Algorithm

/-!
# Model Error Bounds, Trust-Region Radius Lower Bounds, and Noisy Function Reduction

Formalization of Sections 3.1, 3.2, and 3.3 of Sun and Nocedal, *A Trust Region Method for the
Optimization of Noisy Functions* (`arXiv:2201.00973`), proving Taylor-remainder ratio bounds,
trust-region radius growth under small radii, asymptotic radius lower bounds, and noisy objective
reduction on accepted steps.

## Main declarations

- **Model error constant & Section 3.1 Taylor/ratio bounds**:
  - `Papers.arxiv_2201_00973.modelErrorConst`, `Papers.arxiv_2201_00973.modelErrorConst_def`,
    `Papers.arxiv_2201_00973.modelErrorConst_self`,
    `Papers.arxiv_2201_00973.modelErrorConst_nonneg`,
    `Papers.arxiv_2201_00973.modelErrorConst_pos`,
    `Papers.arxiv_2201_00973.opNorm_lt_two_mul_modelErrorConst`.
  - `Papers.arxiv_2201_00973.abs_quadraticModel_sub_noisyEval_le`,
    `Papers.arxiv_2201_00973.abs_quadraticModel_sub_noisyEval_le_of_norm_le`,
    `Papers.arxiv_2201_00973.cauchyDenom_le_ratioDenom`,
    `Papers.arxiv_2201_00973.noisyTrustRegionRatio_sub_one_abs_le`,
    `Papers.arxiv_2201_00973.noisyTrustRegionRatio_sub_one_abs_le_of_opNorm_ne_zero`.
- **Section 3.2 lower bound on trust-region radius**:
  - `Papers.arxiv_2201_00973.cauchyMinStep_eq_of_le_threshold`,
    `Papers.arxiv_2201_00973.noisyTrustRegionRatio_sub_one_abs_lt_of_le`,
    `Papers.arxiv_2201_00973.trustRegionRadius_succ_of_le`,
    `Papers.arxiv_2201_00973.trustRegionRadius_succ_eq_mul_of_le`,
    `Papers.arxiv_2201_00973.exists_forall_trustRegionRadius_gt`.
- **Section 3.3 noisy function reduction**:
  - `Papers.arxiv_2201_00973.trBeta`, `Papers.arxiv_2201_00973.trBeta_def`,
    `Papers.arxiv_2201_00973.trBeta_nonneg`,
    `Papers.arxiv_2201_00973.trBeta_zero_εf`, `Papers.arxiv_2201_00973.trBeta_sq`,
    `Papers.arxiv_2201_00973.mul_abs_εg_le_trBeta`, `Papers.arxiv_2201_00973.mul_εg_le_trBeta`.
  - `Papers.arxiv_2201_00973.trEta`, `Papers.arxiv_2201_00973.trEta_def`,
    `Papers.arxiv_2201_00973.trEta_zero_zero`,
    `Papers.arxiv_2201_00973.trEta_nonneg`, `Papers.arxiv_2201_00973.trEta_pos_of_εf_pos`,
    `Papers.arxiv_2201_00973.trEta_mul_add_eq`,
    `Papers.arxiv_2201_00973.trEta_add_half_mul_eq_half_trBeta`.
  - `Papers.arxiv_2201_00973.trGamma`, `Papers.arxiv_2201_00973.trGamma_def`,
    `Papers.arxiv_2201_00973.trGamma_zero`,
    `Papers.arxiv_2201_00973.trGamma_pos_of_pos`, `Papers.arxiv_2201_00973.trGamma_pos_of_εf_pos`,
    `Papers.arxiv_2201_00973.trGamma_add_mul_εg_mul_trGamma_eq`.
  - `Papers.arxiv_2201_00973.noisyFunRed_of_accepted`,
    `Papers.arxiv_2201_00973.noisyFunRed_pos_of_accepted_zero_mu`,
    `Papers.arxiv_2201_00973.noisyFunRed_of_accepted_of_radius_ge`,
    `Papers.arxiv_2201_00973.f_sub_f_succ_pos_of_lt_barDelta`,
    `Papers.arxiv_2201_00973.f_succ_le_of_lt_barDelta`.

## Source correspondence

- `main.tex`, Sections 3.1–3.3:
  - `\label{eq:tr-nu}`: `modelErrorConst`.
  - `\label{eq:tr-top}`: `abs_quadraticModel_sub_noisyEval_le`,
    `abs_quadraticModel_sub_noisyEval_le_of_norm_le`.
  - `\label{tr-modelred6}`, `\label{eq:tr-rhodist}`: `noisyTrustRegionRatio_sub_one_abs_le`,
    `noisyTrustRegionRatio_sub_one_abs_le_of_opNorm_ne_zero`.
  - `\label{tr-lb}`: `cauchyMinStep_eq_of_le_threshold`,
    `noisyTrustRegionRatio_sub_one_abs_lt_of_le`, `trustRegionRadius_succ_of_le`,
    `trustRegionRadius_succ_eq_mul_of_le`.
  - `\label{tr-lbprop}`: `exists_forall_trustRegionRadius_gt`.
  - `\label{eq:deldef}`, `\label{eq:gammap}`: `trBeta`, `trEta`, `trGamma`.
  - `\label{noisyfuncred}`: `noisyFunRed_of_accepted`,
    `noisyFunRed_pos_of_accepted_zero_mu`, `noisyFunRed_of_accepted_of_radius_ge`.
-/

@[expose] public section

open scoped InnerProductSpace
open Optimization

namespace Papers.arxiv_2201_00973

/-! ### Model error constant and Section 3.1 Taylor/ratio bounds -/

section ModelAndRatioBounds

/-- Combined Hessian-bound and gradient-Lipschitz constant `M = (1 / 2) * (L_B + L)`. -/
noncomputable def modelErrorConst (L_B L : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (L_B + L)

/-- Definitional equality unfolding `Optimization.modelErrorConst`. -/
theorem modelErrorConst_def (L_B L : ℝ) :
    modelErrorConst L_B L = (1 / 2 : ℝ) * (L_B + L) := rfl

/-- When `L_B = L`, `modelErrorConst L L = L`. -/
@[simp, grind =]
theorem modelErrorConst_self (L : ℝ) : modelErrorConst L L = L := by
  rw [modelErrorConst_def]
  ring

/-- Nonnegativity of `modelErrorConst L_B L` when `0 ≤ L_B` and `0 ≤ L`. -/
theorem modelErrorConst_nonneg {L_B L : ℝ} (hL_B : 0 ≤ L_B) (hL : 0 ≤ L) :
    0 ≤ modelErrorConst L_B L := by
  rw [modelErrorConst_def]
  linarith

/-- Positivity of `modelErrorConst L_B L` when `0 < L_B` and `0 ≤ L`. -/
theorem modelErrorConst_pos {L_B L : ℝ} (hL_B : 0 < L_B) (hL : 0 ≤ L) :
    0 < modelErrorConst L_B L := by
  rw [modelErrorConst_def]
  linarith

/-- Upper bound `‖B‖ < 2 * modelErrorConst L_B L` when `0 ≤ L` and `‖B‖ < L_B`. -/
theorem opNorm_lt_two_mul_modelErrorConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E} {L_B L : ℝ} (hL : 0 ≤ L) (hB : ‖B‖ < L_B) :
    ‖B‖ < 2 * modelErrorConst L_B L := by
  rw [modelErrorConst_def]
  linarith

/-- **Model-to-noisy-evaluation error bound**: under `L`-Lipschitz gradient, bounded oracle
noise `(εf, εg)`, and `‖B‖ ≤ L_B`,
`|quadraticModel (fTilde x) (gTilde x) B 0 p - fTilde (x + p)| ≤ M ‖p‖² + εg ‖p‖ + 2 εf`. -/
theorem abs_quadraticModel_sub_noisyEval_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L L_B εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    {B : E →L[ℝ] E} (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde) (hB : ‖B‖ ≤ L_B) (x p : E) :
    |quadraticModel (fTilde x) (gTilde x) B 0 p - fTilde (x + p)| ≤
      modelErrorConst L_B L * ‖p‖ ^ 2 + εg * ‖p‖ + 2 * εf := by
  have hdecomp :
      quadraticModel (fTilde x) (gTilde x) B 0 p - fTilde (x + p) =
        (fTilde x - f x) - (fTilde (x + p) - f (x + p)) + ⟪gTilde x - g x, p⟫_ℝ +
          (1 / 2 : ℝ) * ⟪p, B p⟫_ℝ - (f (x + p) - f x - ⟪g x, p⟫_ℝ) := by
    rw [quadraticModel_def, sub_zero, inner_sub_left]
    ring
  have hf1 : |fTilde x - f x| ≤ εf := hnoise.abs_f_sub_le x
  have hf2 : |fTilde (x + p) - f (x + p)| ≤ εf := hnoise.abs_f_sub_le (x + p)
  have hg_err : |⟪gTilde x - g x, p⟫_ℝ| ≤ εg * ‖p‖ :=
    (abs_real_inner_le_norm (gTilde x - g x) p).trans
      (mul_le_mul_of_nonneg_right (hnoise.norm_g_sub_le x) (norm_nonneg p))
  have hquad_err : |(1 / 2 : ℝ) * ⟪p, B p⟫_ℝ| ≤ (1 / 2 : ℝ) * L_B * ‖p‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hinner : |⟪p, B p⟫_ℝ| ≤ L_B * ‖p‖ ^ 2 := by
      calc |⟪p, B p⟫_ℝ| ≤ ‖p‖ * ‖B p‖ := abs_real_inner_le_norm p (B p)
        _ ≤ ‖p‖ * (‖B‖ * ‖p‖) := mul_le_mul_of_nonneg_left (B.le_opNorm p) (norm_nonneg p)
        _ = ‖B‖ * ‖p‖ ^ 2 := by ring
        _ ≤ L_B * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg ‖p‖)
    linarith
  have htaylor : |f (x + p) - f x - ⟪g x, p⟫_ℝ| ≤ L / 2 * ‖p‖ ^ 2 := by
    simpa only [add_sub_cancel_left] using hf.abs_sub_sub_inner_le x (x + p)
  have htri :
      |quadraticModel (fTilde x) (gTilde x) B 0 p - fTilde (x + p)| ≤
        |fTilde x - f x| + |fTilde (x + p) - f (x + p)| + |⟪gTilde x - g x, p⟫_ℝ| +
          |(1 / 2 : ℝ) * ⟪p, B p⟫_ℝ| + |f (x + p) - f x - ⟪g x, p⟫_ℝ| := by
    rw [hdecomp]
    have h1 := abs_sub ((fTilde x - f x) - (fTilde (x + p) - f (x + p)) +
      ⟪gTilde x - g x, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, B p⟫_ℝ) (f (x + p) - f x - ⟪g x, p⟫_ℝ)
    have h2 := abs_add_le ((fTilde x - f x) - (fTilde (x + p) - f (x + p)) +
      ⟪gTilde x - g x, p⟫_ℝ) ((1 / 2 : ℝ) * ⟪p, B p⟫_ℝ)
    have h3 := abs_add_le ((fTilde x - f x) - (fTilde (x + p) - f (x + p)))
      ⟪gTilde x - g x, p⟫_ℝ
    have h4 := abs_sub (fTilde x - f x) (fTilde (x + p) - f (x + p))
    linarith
  rw [modelErrorConst_def]
  linarith

/-- Radius-`Δ` model-to-noisy-evaluation error bound whenever `‖p‖ ≤ Δ`. -/
theorem abs_quadraticModel_sub_noisyEval_le_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L L_B εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    {B : E →L[ℝ] E} (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde) (hB : ‖B‖ ≤ L_B)
    {x p : E} {Δ : ℝ} (hp : ‖p‖ ≤ Δ) :
    |quadraticModel (fTilde x) (gTilde x) B 0 p - fTilde (x + p)| ≤
      modelErrorConst L_B L * Δ ^ 2 + εg * Δ + 2 * εf := by
  have hbase := abs_quadraticModel_sub_noisyEval_le hf hnoise hB x p
  have hM_nonneg : 0 ≤ modelErrorConst L_B L :=
    modelErrorConst_nonneg ((norm_nonneg B).trans hB) hf.nonneg
  have hp_sq : ‖p‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg p) hp 2
  have h1 : modelErrorConst L_B L * ‖p‖ ^ 2 ≤ modelErrorConst L_B L * Δ ^ 2 :=
    mul_le_mul_of_nonneg_left hp_sq hM_nonneg
  have h2 : εg * ‖p‖ ≤ εg * Δ := mul_le_mul_of_nonneg_left hp hnoise.εg_nonneg
  linarith

/-- Cauchy-decrease denominator lower bound for the relaxed trust-region ratio. -/
theorem cauchyDenom_le_ratioDenom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r εf : ℝ) (fTilde : E → ℝ) {gTilde : E → E} {B : E →L[ℝ] E} {x p : E} {Δ : ℝ}
    (hp : IsCauchyDecrease B (gTilde x) Δ p) :
    (1 / 2 : ℝ) * ‖gTilde x‖ * cauchyMinStep Δ (gTilde x) B + r * εf ≤
      quadraticModel (fTilde x) (gTilde x) B 0 0 -
        quadraticModel (fTilde x) (gTilde x) B 0 p + r * εf := by
  rw [quadraticModel_self]
  linarith [quadraticModel_decrease_ge_of_isCauchyDecrease (fTilde x) hp]

/-- **Ratio-deviation upper bound**: along a noisy trust-region trajectory (`IsNoisyTrustRegionRun`)
with `‖B k‖ ≤ L_B`,
`|ρ k - 1|` is bounded by `(M (Δ k)² + εg Δ k + 2 εf) / ((1 / 2) ‖g̃(x k)‖ cauchyMinStep + r εf)`
whenever the Cauchy denominator is strictly positive. -/
theorem noisyTrustRegionRatio_sub_one_abs_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    {k : ℕ} (hB : ‖B k‖ ≤ L_B)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hden : 0 < (1 / 2 : ℝ) * ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) +
      cfg.relaxConst * εf) :
    |noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) - 1| ≤
      (modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) + 2 * εf) /
        ((1 / 2 : ℝ) * ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) +
          cfg.relaxConst * εf) := by
  have hden_le :
      (1 / 2 : ℝ) * ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) +
          cfg.relaxConst * εf ≤
        quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
          quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) + cfg.relaxConst * εf :=
    cauchyDenom_le_ratioDenom cfg.relaxConst εf fTilde (hrun.isCauchyDecrease k)
  have hden_pos :
      0 < quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
        quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) + cfg.relaxConst * εf :=
    hden.trans_le hden_le
  rw [noisyTrustRegionRatio_sub_one_eq hden_pos, abs_div, abs_of_pos hden_pos]
  have hnum_le :
      |quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) - fTilde (x k + p k)| ≤
        modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) + 2 * εf :=
    abs_quadraticModel_sub_noisyEval_le_of_norm_le hf hnoise hB (hrun.norm_step_le k)
  exact div_le_div₀ ((abs_nonneg _).trans hnum_le) hnum_le hden hden_le

/-- Explicit `min (Δ k) (‖gTilde (x k)‖ / ‖B k‖)` variant of
`Optimization.noisyTrustRegionRatio_sub_one_abs_le` when `‖B k‖ ≠ 0`. -/
theorem noisyTrustRegionRatio_sub_one_abs_le_of_opNorm_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams}
    {L L_B εf εg : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E}
    {x p : ℕ → E} {Δ : ℕ → ℝ} (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    {k : ℕ} (hB : ‖B k‖ ≤ L_B) (hB_ne : ‖B k‖ ≠ 0)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hden : 0 < (1 / 2 : ℝ) * ‖gTilde (x k)‖ * min (Δ k) (‖gTilde (x k)‖ / ‖B k‖) +
      cfg.relaxConst * εf) :
    |noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) - 1| ≤
      (modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) + 2 * εf) /
        ((1 / 2 : ℝ) * ‖gTilde (x k)‖ * min (Δ k) (‖gTilde (x k)‖ / ‖B k‖) +
          cfg.relaxConst * εf) := by
  rw [← cauchyMinStep_eq_min hB_ne] at hden ⊢
  exact noisyTrustRegionRatio_sub_one_abs_le hf hnoise hB hrun hden

end ModelAndRatioBounds

/-! ### Section 3.2 lower bound on the trust-region radius -/

section RadiusLowerBound

/-- When `cfg.relaxConst * εg + γ < ‖gTilde‖` (`γ > 0`) and `Δ ≤ γ / (cfg.relaxConst * M)`,
`cauchyMinStep Δ gTilde B` collapses to `Δ`. -/
theorem cauchyMinStep_eq_of_le_threshold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {L L_B εg γ Δ : ℝ} {gTilde : E} {B : E →L[ℝ] E}
    (hL : 0 ≤ L) (hεg : 0 ≤ εg) (hB : ‖B‖ < L_B) (hγ : 0 < γ)
    (hg : cfg.relaxConst * εg + γ < ‖gTilde‖)
    (hΔ : Δ ≤ γ / (cfg.relaxConst * modelErrorConst L_B L)) :
    cauchyMinStep Δ gTilde B = Δ := by
  rw [cauchyMinStep_def]
  split_ifs with hB0
  · rfl
  · have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)
    have hL_B : 0 < L_B := hB_pos.trans hB
    have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hL
    have hr_gt : 2 < cfg.relaxConst := NoisyTrustRegionParams.two_lt_relaxConst hcfg
    have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
    have hB_lt : ‖B‖ < cfg.relaxConst * modelErrorConst L_B L := by
      calc ‖B‖ < 2 * modelErrorConst L_B L := opNorm_lt_two_mul_modelErrorConst hL hB
        _ < cfg.relaxConst * modelErrorConst L_B L := mul_lt_mul_of_pos_right hr_gt hM_pos
    have hγ_lt : γ < ‖gTilde‖ := by
      have hnonneg : 0 ≤ cfg.relaxConst * εg := mul_nonneg hr_pos.le hεg
      linarith
    have hΔ_lt : Δ < ‖gTilde‖ / ‖B‖ := by
      calc Δ ≤ γ / (cfg.relaxConst * modelErrorConst L_B L) := hΔ
        _ < γ / ‖B‖ := div_lt_div_of_pos_left hγ hB_pos hB_lt
        _ < ‖gTilde‖ / ‖B‖ := div_lt_div_of_pos_right hγ_lt hB_pos
    exact min_eq_left hΔ_lt.le

/-- **Ratio closeness under small radius and large gradient**: if `cfg.relaxConst * εg + γ <
‖gTilde (x k)‖` (`γ > 0`) and `Δ k ≤ γ / (cfg.relaxConst * modelErrorConst L_B L)`, then
`|ρ k - 1| < 1 - cfg.c₂`. -/
theorem noisyTrustRegionRatio_sub_one_abs_lt_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} {L L_B εf εg γ : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    {k : ℕ} (hB : ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hγ : 0 < γ) (hg : cfg.relaxConst * εg + γ < ‖gTilde (x k)‖)
    (hΔ : Δ k ≤ γ / (cfg.relaxConst * modelErrorConst L_B L)) :
    |noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) - 1| < 1 - cfg.c₂ := by
  have hΔ_pos : 0 < Δ k := hrun.radius_pos hcfg k
  have hL_B : 0 < L_B := (norm_nonneg (B k)).trans_lt hB
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hf.nonneg
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hcauchy : cauchyMinStep (Δ k) (gTilde (x k)) (B k) = Δ k :=
    cauchyMinStep_eq_of_le_threshold hcfg hf.nonneg hnoise.εg_nonneg hB hγ hg hΔ
  set A : ℝ := cfg.relaxConst * εg + γ
  have hA_pos : 0 < A := by
    have hnonneg : 0 ≤ cfg.relaxConst * εg := mul_nonneg hr_pos.le hnoise.εg_nonneg
    linarith
  have hden_A : 0 < (1 / 2 : ℝ) * A * Δ k + cfg.relaxConst * εf := by
    have hεf_nonneg : 0 ≤ cfg.relaxConst * εf := mul_nonneg hr_pos.le hnoise.εf_nonneg
    have hprod_pos : 0 < (1 / 2 : ℝ) * A * Δ k := by positivity
    linarith
  have hden_lt :
      (1 / 2 : ℝ) * A * Δ k + cfg.relaxConst * εf <
        (1 / 2 : ℝ) * ‖gTilde (x k)‖ * Δ k + cfg.relaxConst * εf := by
    have hmul : (1 / 2 : ℝ) * A * Δ k < (1 / 2 : ℝ) * ‖gTilde (x k)‖ * Δ k :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hg (by norm_num)) hΔ_pos
    linarith
  have hden_g : 0 < (1 / 2 : ℝ) * ‖gTilde (x k)‖ * Δ k + cfg.relaxConst * εf :=
    hden_A.trans hden_lt
  have hratio :
      |noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) - 1| ≤
        (modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) + 2 * εf) /
          ((1 / 2 : ℝ) * ‖gTilde (x k)‖ * Δ k + cfg.relaxConst * εf) := by
    have hbase := noisyTrustRegionRatio_sub_one_abs_le hf hnoise hB.le hrun
      (by rwa [hcauchy])
    rwa [hcauchy] at hbase
  have hnum_pos : 0 < modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) + 2 * εf := by
    have h1 : 0 < modelErrorConst L_B L * (Δ k) ^ 2 := mul_pos hM_pos (sq_pos_of_pos hΔ_pos)
    have h2 : 0 ≤ εg * Δ k := mul_nonneg hnoise.εg_nonneg hΔ_pos.le
    have h3 : 0 ≤ 2 * εf := mul_nonneg zero_le_two hnoise.εf_nonneg
    linarith
  have hstep1 :
      (modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) + 2 * εf) /
          ((1 / 2 : ℝ) * ‖gTilde (x k)‖ * Δ k + cfg.relaxConst * εf) <
        (modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) + 2 * εf) /
          ((1 / 2 : ℝ) * A * Δ k + cfg.relaxConst * εf) :=
    div_lt_div_of_pos_left hnum_pos hden_A hden_lt
  have hlin_le : modelErrorConst L_B L * Δ k + εg ≤ (1 / cfg.relaxConst) * A := by
    have hmul :
        modelErrorConst L_B L * Δ k ≤
          modelErrorConst L_B L * (γ / (cfg.relaxConst * modelErrorConst L_B L)) :=
      mul_le_mul_of_nonneg_left hΔ hM_pos.le
    have heq1 :
        modelErrorConst L_B L * (γ / (cfg.relaxConst * modelErrorConst L_B L)) =
          γ / cfg.relaxConst := by
      field_simp [hM_pos.ne', hr_pos.ne']
    have heq2 : γ / cfg.relaxConst + εg = (1 / cfg.relaxConst) * A := by
      dsimp only [A]
      field_simp [hr_pos.ne']
      ring
    linarith
  have hnum_le :
      modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) + 2 * εf ≤
        (1 / cfg.relaxConst) * A * Δ k + 2 * εf := by
    have h1 : (modelErrorConst L_B L * Δ k + εg) * Δ k ≤ ((1 / cfg.relaxConst) * A) * Δ k :=
      mul_le_mul_of_nonneg_right hlin_le hΔ_pos.le
    linarith [show modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) =
      (modelErrorConst L_B L * Δ k + εg) * Δ k by ring]
  have hstep2 :
      (modelErrorConst L_B L * (Δ k) ^ 2 + εg * (Δ k) + 2 * εf) /
          ((1 / 2 : ℝ) * A * Δ k + cfg.relaxConst * εf) ≤
        ((1 / cfg.relaxConst) * A * Δ k + 2 * εf) /
          ((1 / 2 : ℝ) * A * Δ k + cfg.relaxConst * εf) :=
    div_le_div_of_nonneg_right hnum_le hden_A.le
  have hstep3 :
      ((1 / cfg.relaxConst) * A * Δ k + 2 * εf) /
          ((1 / 2 : ℝ) * A * Δ k + cfg.relaxConst * εf) = 2 / cfg.relaxConst := by
    have hnum_eq :
        (1 / cfg.relaxConst) * A * Δ k + 2 * εf =
          (2 / cfg.relaxConst) * ((1 / 2 : ℝ) * A * Δ k + cfg.relaxConst * εf) := by
      field_simp [hr_pos.ne']
    rw [hnum_eq, mul_div_cancel_right₀ _ hden_A.ne']
  rw [← NoisyTrustRegionParams.two_div_relaxConst_eq hcfg]
  exact (hratio.trans_lt hstep1).trans_le (hstep2.trans_eq hstep3)

/-- **Radius increase under small radius and large gradient**: under the hypotheses of
`Optimization.noisyTrustRegionRatio_sub_one_abs_lt_of_le`, `cfg.c₂ < ρ k` and
`Δ (k + 1) = cfg.ν * Δ k`. -/
theorem trustRegionRadius_succ_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {cfg : NoisyTrustRegionParams} {L L_B εf εg γ : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    {k : ℕ} (hB : ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hγ : 0 < γ) (hg : cfg.relaxConst * εg + γ < ‖gTilde (x k)‖)
    (hΔ : Δ k ≤ γ / (cfg.relaxConst * modelErrorConst L_B L)) :
    cfg.c₂ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) ∧
      Δ (k + 1) = cfg.ν * Δ k := by
  have habs := noisyTrustRegionRatio_sub_one_abs_lt_of_le hf hnoise hB hcfg hrun hγ hg hΔ
  have hρ : cfg.c₂ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) := by
    linarith [(abs_sub_lt_iff.mp habs).2]
  exact ⟨hρ, by rw [hrun.radius_succ_eq k, noisyTRRadiusNext_of_gt hcfg hρ]⟩

/-- Standalone radius-expansion equality `Δ (k + 1) = cfg.ν * Δ k` under small radius and
large noisy gradient. -/
theorem trustRegionRadius_succ_eq_mul_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} {L L_B εf εg γ : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    {k : ℕ} (hB : ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hγ : 0 < γ) (hg : cfg.relaxConst * εg + γ < ‖gTilde (x k)‖)
    (hΔ : Δ k ≤ γ / (cfg.relaxConst * modelErrorConst L_B L)) :
    Δ (k + 1) = cfg.ν * Δ k :=
  (trustRegionRadius_succ_of_le hf hnoise hB hcfg hrun hγ hg hΔ).2

/-- **Asymptotic lower bound on trust-region radii**: if `cfg.relaxConst * εg + γ < ‖gTilde (x k)‖`
(`γ > 0`) for all `k ≥ K`, then there exists `K₀ ≥ K` such that
`γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) < Δ k` for all `k ≥ K₀`. -/
theorem exists_forall_trustRegionRadius_gt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} {L L_B εf εg γ : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde)
    (hB : ∀ k : ℕ, ‖B k‖ < L_B) (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hγ : 0 < γ) (K : ℕ) (hg : ∀ k ≥ K, cfg.relaxConst * εg + γ < ‖gTilde (x k)‖) :
    ∃ K₀ ≥ K, ∀ k ≥ K₀, γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) < Δ k := by
  have hL_B : 0 < L_B := (norm_nonneg (B 0)).trans_lt (hB 0)
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hf.nonneg
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hν_pos : 0 < cfg.ν := hcfg.ν_pos
  set barΔ : ℝ := γ / (cfg.relaxConst * modelErrorConst L_B L)
  have hbar_pos : 0 < barΔ := div_pos hγ (mul_pos hr_pos hM_pos)
  have hex : ∃ K₀ ≥ K, barΔ < Δ K₀ := by
    by_contra! hle
    have hpow : ∀ m : ℕ, Δ (K + m) = cfg.ν ^ m * Δ K := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hkm : K ≤ K + m := Nat.le_add_right K m
        have hstep := trustRegionRadius_succ_eq_mul_of_le hf hnoise (hB (K + m)) hcfg hrun hγ
          (hg (K + m) hkm) (hle (K + m) hkm)
        rw [← Nat.add_assoc, hstep, ih, pow_succ']
        ring
    have hΔK_pos : 0 < Δ K := hrun.radius_pos hcfg K
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (barΔ / Δ K) hcfg.one_lt_ν
    have hm_mul : barΔ < cfg.ν ^ m * Δ K := (div_lt_iff₀ hΔK_pos).mp hm
    rw [← hpow m] at hm_mul
    linarith [hle (K + m) (Nat.le_add_right K m)]
  obtain ⟨K₀, hK₀_ge, hΔK₀⟩ := hex
  refine ⟨K₀, hK₀_ge, fun k hk ↦ ?_⟩
  have hdiv_eq : γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) = barΔ / cfg.ν := by
    dsimp only [barΔ]
    ring
  rw [hdiv_eq]
  induction k, hk using Nat.le_induction with
  | base => exact (div_lt_self hbar_pos hcfg.one_lt_ν).trans hΔK₀
  | succ k hk ih =>
    by_cases hle_bar : Δ k ≤ barΔ
    · have hstep := trustRegionRadius_succ_eq_mul_of_le hf hnoise (hB k) hcfg hrun hγ
        (hg k (hK₀_ge.trans hk)) hle_bar
      have hbar_lt : barΔ < Δ (k + 1) := by
        rw [hstep]
        exact (div_lt_iff₀' hν_pos).mp ih
      exact (div_lt_self hbar_pos hcfg.one_lt_ν).trans hbar_lt
    · have hbar_lt_k : barΔ < Δ k := lt_of_not_ge hle_bar
      have hdiv_lt : barΔ / cfg.ν < Δ k / cfg.ν := div_lt_div_of_pos_right hbar_lt_k hν_pos
      exact hdiv_lt.trans_le (hrun.radius_div_le_succ hcfg k)

end RadiusLowerBound

/-! ### Section 3.3 noisy function reduction -/

section NoisyFunctionReduction

/-- Discriminant quantity `β = √((r εg)² + 8 ν r² (1 / c₀ - 1) M εf)`. -/
noncomputable def trBeta (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) : ℝ :=
  Real.sqrt
    ((cfg.relaxConst * εg) ^ 2 +
      8 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf)

/-- Definitional equality unfolding `Optimization.trBeta`. -/
theorem trBeta_def (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) :
    trBeta cfg εf εg L_B L =
      Real.sqrt
        ((cfg.relaxConst * εg) ^ 2 +
          8 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf) :=
  rfl

/-- `trBeta` is always nonnegative. -/
theorem trBeta_nonneg (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) :
    0 ≤ trBeta cfg εf εg L_B L :=
  Real.sqrt_nonneg _

/-- Evaluation of `trBeta` when `εf = 0`. -/
@[simp, grind =]
theorem trBeta_zero_εf (cfg : NoisyTrustRegionParams) (εg L_B L : ℝ) :
    trBeta cfg 0 εg L_B L = |cfg.relaxConst * εg| := by
  rw [trBeta_def, mul_zero, add_zero, Real.sqrt_sq_eq_abs]

private lemma trBeta_remainder_nonneg {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf L_B L : ℝ} (hεf : 0 ≤ εf) (hL_B : 0 ≤ L_B) (hL : 0 ≤ L) :
    0 ≤ 8 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf := by
  have hc₀_inv : 0 ≤ 1 / cfg.c₀ - 1 :=
    sub_nonneg.mpr ((one_le_div hcfg.c₀_pos).mpr hcfg.c₀_lt_one.le)
  have hν_nonneg : 0 ≤ cfg.ν := hcfg.ν_pos.le
  have hM_nonneg : 0 ≤ modelErrorConst L_B L := modelErrorConst_nonneg hL_B hL
  positivity

private lemma trBeta_remainder_pos {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf L_B L : ℝ} (hεf : 0 < εf) (hL_B : 0 < L_B) (hL : 0 ≤ L) :
    0 < 8 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf := by
  have hc₀_inv : 0 < 1 / cfg.c₀ - 1 :=
    sub_pos.mpr ((one_lt_div hcfg.c₀_pos).mpr hcfg.c₀_lt_one)
  have hν_pos : 0 < cfg.ν := hcfg.ν_pos
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hL
  positivity

/-- Squared identity for `trBeta` under admissible parameters and nonnegative `εf, L_B, L`. -/
theorem trBeta_sq {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible) {εf : ℝ}
    (hεf : 0 ≤ εf) (εg : ℝ) {L_B L : ℝ} (hL_B : 0 ≤ L_B) (hL : 0 ≤ L) :
    trBeta cfg εf εg L_B L ^ 2 =
      (cfg.relaxConst * εg) ^ 2 +
        8 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf := by
  rw [trBeta_def]
  have hrem := trBeta_remainder_nonneg hcfg hεf hL_B hL
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) hrem)

/-- Magnitude bound `cfg.relaxConst * |εg| ≤ trBeta cfg εf εg L_B L`. -/
theorem mul_abs_εg_le_trBeta {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf : ℝ} (hεf : 0 ≤ εf) (εg : ℝ) {L_B L : ℝ} (hL_B : 0 ≤ L_B) (hL : 0 ≤ L) :
    cfg.relaxConst * |εg| ≤ trBeta cfg εf εg L_B L := by
  have hsq : (cfg.relaxConst * |εg|) ^ 2 ≤ trBeta cfg εf εg L_B L ^ 2 := by
    rw [trBeta_sq hcfg hεf εg hL_B hL, mul_pow, sq_abs, ← mul_pow]
    linarith [trBeta_remainder_nonneg hcfg hεf hL_B hL]
  exact (abs_le_of_sq_le_sq' hsq (trBeta_nonneg cfg εf εg L_B L)).2

/-- Bound `cfg.relaxConst * εg ≤ trBeta cfg εf εg L_B L`. -/
theorem mul_εg_le_trBeta {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf : ℝ} (hεf : 0 ≤ εf) (εg : ℝ) {L_B L : ℝ} (hL_B : 0 ≤ L_B) (hL : 0 ≤ L) :
    cfg.relaxConst * εg ≤ trBeta cfg εf εg L_B L :=
  (mul_le_mul_of_nonneg_left (le_abs_self εg)
      (NoisyTrustRegionParams.relaxConst_pos hcfg).le).trans
    (mul_abs_εg_le_trBeta hcfg hεf εg hL_B hL)

/-- Positive root `η = (1 / 2) * (-r εg + β)` of the noisy-reduction quadratic. -/
noncomputable def trEta (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-(cfg.relaxConst * εg) + trBeta cfg εf εg L_B L)

/-- Definitional equality unfolding `Optimization.trEta`. -/
theorem trEta_def (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) :
    trEta cfg εf εg L_B L =
      (1 / 2 : ℝ) * (-(cfg.relaxConst * εg) + trBeta cfg εf εg L_B L) := rfl

/-- In the noiseless case `εf = 0, εg = 0`, `trEta cfg 0 0 L_B L = 0`. -/
@[simp, grind =]
theorem trEta_zero_zero (cfg : NoisyTrustRegionParams) (L_B L : ℝ) :
    trEta cfg 0 0 L_B L = 0 := by
  rw [trEta_def, trBeta_zero_εf]
  simp

/-- Nonnegativity of `trEta cfg εf εg L_B L` under admissible parameters and `0 ≤ εf, L_B, L`. -/
theorem trEta_nonneg {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf : ℝ} (hεf : 0 ≤ εf) (εg : ℝ) {L_B L : ℝ} (hL_B : 0 ≤ L_B) (hL : 0 ≤ L) :
    0 ≤ trEta cfg εf εg L_B L := by
  rw [trEta_def]
  linarith [mul_εg_le_trBeta hcfg hεf εg hL_B hL]

/-- Strict positivity of `trEta cfg εf εg L_B L` when `0 < εf`, `0 < L_B`, and `0 ≤ L`. -/
theorem trEta_pos_of_εf_pos {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf : ℝ} (hεf : 0 < εf) (εg : ℝ) {L_B L : ℝ} (hL_B : 0 < L_B) (hL : 0 ≤ L) :
    0 < trEta cfg εf εg L_B L := by
  rw [trEta_def]
  have hsq : (cfg.relaxConst * |εg|) ^ 2 < trBeta cfg εf εg L_B L ^ 2 := by
    rw [trBeta_sq hcfg hεf.le εg hL_B.le hL, mul_pow, sq_abs, ← mul_pow]
    linarith [trBeta_remainder_pos hcfg hεf hL_B hL]
  have habs_lt : cfg.relaxConst * |εg| < trBeta cfg εf εg L_B L := by
    by_contra! hle
    have hsq_le : trBeta cfg εf εg L_B L ^ 2 ≤ (cfg.relaxConst * |εg|) ^ 2 :=
      pow_le_pow_left₀ (trBeta_nonneg cfg εf εg L_B L) hle 2
    linarith
  have hlt : cfg.relaxConst * εg < trBeta cfg εf εg L_B L :=
    (mul_le_mul_of_nonneg_left (le_abs_self εg)
        (NoisyTrustRegionParams.relaxConst_pos hcfg).le).trans_lt habs_lt
  linarith

/-- Quadratic identity `(r εg + η) * η = 2 ν r² (1 / c₀ - 1) M εf`. -/
theorem trEta_mul_add_eq {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf : ℝ} (hεf : 0 ≤ εf) (εg : ℝ) {L_B L : ℝ} (hL_B : 0 ≤ L_B) (hL : 0 ≤ L) :
    (cfg.relaxConst * εg + trEta cfg εf εg L_B L) * trEta cfg εf εg L_B L =
      2 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf := by
  have hsq := trBeta_sq hcfg hεf εg hL_B hL
  rw [trEta_def]
  linear_combination (1 / 4 : ℝ) * hsq

/-- Identity `(1 / 2) * cfg.relaxConst * εg + trEta cfg εf εg L_B L = trBeta / 2`. -/
theorem trEta_add_half_mul_eq_half_trBeta (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) :
    (1 / 2 : ℝ) * cfg.relaxConst * εg + trEta cfg εf εg L_B L =
      trBeta cfg εf εg L_B L / 2 := by
  rw [trEta_def]
  ring

/-- Shifted threshold `γ = η + μ` used in the noisy function reduction and convergence
theorems. -/
noncomputable def trGamma (cfg : NoisyTrustRegionParams) (εf εg L_B L μ : ℝ) : ℝ :=
  trEta cfg εf εg L_B L + μ

/-- Definitional equality unfolding `Optimization.trGamma`. -/
theorem trGamma_def (cfg : NoisyTrustRegionParams) (εf εg L_B L μ : ℝ) :
    trGamma cfg εf εg L_B L μ = trEta cfg εf εg L_B L + μ := rfl

/-- When `μ = 0`, `trGamma cfg εf εg L_B L 0 = trEta cfg εf εg L_B L`. -/
@[simp, grind =]
theorem trGamma_zero (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) :
    trGamma cfg εf εg L_B L 0 = trEta cfg εf εg L_B L := by
  rw [trGamma_def, add_zero]

/-- Positivity of `trGamma` whenever `0 < μ` (and `0 ≤ εf, L_B, L`, admissible `cfg`). -/
theorem trGamma_pos_of_pos {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf : ℝ} (hεf : 0 ≤ εf) (εg : ℝ) {L_B L : ℝ} (hL_B : 0 ≤ L_B) (hL : 0 ≤ L)
    {μ : ℝ} (hμ : 0 < μ) :
    0 < trGamma cfg εf εg L_B L μ := by
  rw [trGamma_def]
  exact add_pos_of_nonneg_of_pos (trEta_nonneg hcfg hεf εg hL_B hL) hμ

/-- Positivity of `trGamma` whenever `0 < εf` and `0 ≤ μ` (with `0 < L_B`, `0 ≤ L`). -/
theorem trGamma_pos_of_εf_pos {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {εf : ℝ} (hεf : 0 < εf) (εg : ℝ) {L_B L : ℝ} (hL_B : 0 < L_B) (hL : 0 ≤ L)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < trGamma cfg εf εg L_B L μ := by
  rw [trGamma_def]
  exact add_pos_of_pos_of_nonneg (trEta_pos_of_εf_pos hcfg hεf εg hL_B hL) hμ

/-- Shifted quadratic identity `(r εg + γ) * γ = 2 ν r² (1 / c₀ - 1) M εf + (μ β + μ²)`. -/
theorem trGamma_add_mul_εg_mul_trGamma_eq {cfg : NoisyTrustRegionParams}
    (hcfg : cfg.IsAdmissible) {εf : ℝ} (hεf : 0 ≤ εf) (εg : ℝ) {L_B L : ℝ}
    (hL_B : 0 ≤ L_B) (hL : 0 ≤ L) (μ : ℝ) :
    (cfg.relaxConst * εg + trGamma cfg εf εg L_B L μ) * trGamma cfg εf εg L_B L μ =
      2 * cfg.ν * cfg.relaxConst ^ 2 * (1 / cfg.c₀ - 1) * modelErrorConst L_B L * εf +
        (μ * trBeta cfg εf εg L_B L + μ ^ 2) := by
  have heta := trEta_mul_add_eq hcfg hεf εg hL_B hL
  rw [trGamma_def]
  have hdiff :
      (cfg.relaxConst * εg + (trEta cfg εf εg L_B L + μ)) * (trEta cfg εf εg L_B L + μ) =
        (cfg.relaxConst * εg + trEta cfg εf εg L_B L) * trEta cfg εf εg L_B L +
          (μ * (cfg.relaxConst * εg + 2 * trEta cfg εf εg L_B L) + μ ^ 2) := by ring
  have hmid : cfg.relaxConst * εg + 2 * trEta cfg εf εg L_B L = trBeta cfg εf εg L_B L := by
    rw [trEta_def]
    ring
  rw [hdiff, heta, hmid]

private lemma noisyFunRed_of_accepted_base {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} {εf : ℝ}
    {fTilde : E → ℝ} {gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ}
    {k : ℕ} (hcfg : cfg.IsAdmissible)
    (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hεf : 0 ≤ εf) (hg_pos : 0 < ‖gTilde (x k)‖)
    (hcauchy_pos : 0 < cauchyMinStep (Δ k) (gTilde (x k)) (B k))
    (hacc : cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) :
    cfg.c₀ * ((1 / 2 : ℝ) * ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k)) +
        cfg.relaxConst * (cfg.c₀ - 1) * εf <
      fTilde (x k) - fTilde (x k + p k) := by
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hden : 0 < (1 / 2 : ℝ) * ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) +
      cfg.relaxConst * εf := by
    have h1 : 0 < (1 / 2 : ℝ) * ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) := by
      positivity
    have h2 : 0 ≤ cfg.relaxConst * εf := mul_nonneg hr_pos.le hεf
    linarith
  have hden_le := cauchyDenom_le_ratioDenom cfg.relaxConst εf fTilde (hrun.isCauchyDecrease k)
  have hden_pos :
      0 < quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
        quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) + cfg.relaxConst * εf :=
    hden.trans_le hden_le
  rw [noisyTrustRegionRatio_def, lt_div_iff₀ hden_pos] at hacc
  have hc₀_mul :
      cfg.c₀ * ((1 / 2 : ℝ) * ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) +
          cfg.relaxConst * εf) ≤
        cfg.c₀ * (quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
          quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) + cfg.relaxConst * εf) :=
    mul_le_mul_of_nonneg_left hden_le hcfg.c₀_pos.le
  linarith

private lemma cauchyMinStep_ge_of_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} (hcfg : cfg.IsAdmissible)
    {L L_B εg γ d : ℝ} {gTilde : E} {B : E →L[ℝ] E} {Δ : ℝ}
    (hL : 0 ≤ L) (hεg : 0 ≤ εg) (hB : ‖B‖ < L_B) (hγ : 0 ≤ γ)
    (hg : cfg.relaxConst * εg + γ < ‖gTilde‖) (hd_Δ : d ≤ Δ)
    (hd_γ : d ≤ γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) :
    d ≤ cauchyMinStep Δ gTilde B := by
  have hL_B : 0 < L_B := (norm_nonneg B).trans_lt hB
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hL
  have hr_gt : 2 < cfg.relaxConst := NoisyTrustRegionParams.two_lt_relaxConst hcfg
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hν_gt : 1 < cfg.ν := hcfg.one_lt_ν
  have hL_B_le : L_B ≤ cfg.ν * cfg.relaxConst * modelErrorConst L_B L := by
    have h1 : L_B ≤ 2 * modelErrorConst L_B L := by
      rw [modelErrorConst_def]
      linarith
    have h2 : 2 * modelErrorConst L_B L ≤ cfg.relaxConst * modelErrorConst L_B L :=
      mul_le_mul_of_nonneg_right hr_gt.le hM_pos.le
    have h3 : cfg.relaxConst * modelErrorConst L_B L ≤
        cfg.ν * (cfg.relaxConst * modelErrorConst L_B L) :=
      le_mul_of_one_le_left (mul_nonneg hr_pos.le hM_pos.le) hν_gt.le
    linarith
  have hγ_le_g : γ ≤ ‖gTilde‖ := by
    have hnonneg : 0 ≤ cfg.relaxConst * εg := mul_nonneg hr_pos.le hεg
    linarith
  have hd_g : d ≤ ‖gTilde‖ / L_B := by
    calc d ≤ γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) := hd_γ
      _ ≤ γ / L_B := div_le_div_of_nonneg_left hγ hL_B hL_B_le
      _ ≤ ‖gTilde‖ / L_B := div_le_div_of_nonneg_right hγ_le_g hL_B.le
  exact (le_min hd_Δ hd_g).trans (le_cauchyMinStep_of_opNorm_lt hB)

/-- **Noisy function reduction (`μ > 0`)**: on an accepted step where
`‖gTilde (x k)‖ > cfg.relaxConst * εg + trGamma ...` and
`Δ k ≥ trGamma ... / (cfg.ν * cfg.relaxConst * M)`, the noisy objective decreases by more than
`(cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * M)) * (μ * trBeta + μ ^ 2)`. -/
theorem noisyFunRed_of_accepted {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {cfg : NoisyTrustRegionParams} {L L_B εf εg μ : ℝ} {fTilde : E → ℝ} {gTilde : E → E}
    {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ} {k : ℕ}
    (hcfg : cfg.IsAdmissible) (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hB : ‖B k‖ < L_B) (hεf : 0 ≤ εf) (hεg : 0 ≤ εg) (hL : 0 ≤ L) (hμ : 0 < μ)
    (hg : cfg.relaxConst * εg + trGamma cfg εf εg L_B L μ < ‖gTilde (x k)‖)
    (hΔ : trGamma cfg εf εg L_B L μ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤ Δ k)
    (hacc : cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) :
    (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) *
        (μ * trBeta cfg εf εg L_B L + μ ^ 2) <
      fTilde (x k) - fTilde (x k + p k) := by
  have hL_B : 0 < L_B := (norm_nonneg (B k)).trans_lt hB
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hL
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hν_pos : 0 < cfg.ν := hcfg.ν_pos
  set γ : ℝ := trGamma cfg εf εg L_B L μ
  have hγ_pos : 0 < γ := trGamma_pos_of_pos hcfg hεf εg hL_B.le hL hμ
  set d : ℝ := γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)
  have hd_pos : 0 < d := div_pos hγ_pos (by positivity)
  have hcauchy_ge : d ≤ cauchyMinStep (Δ k) (gTilde (x k)) (B k) :=
    cauchyMinStep_ge_of_bounds hcfg hL hεg hB hγ_pos.le hg hΔ le_rfl
  have hg_pos : 0 < ‖gTilde (x k)‖ := by
    have hnonneg : 0 ≤ cfg.relaxConst * εg := mul_nonneg hr_pos.le hεg
    linarith
  have hcauchy_pos : 0 < cauchyMinStep (Δ k) (gTilde (x k)) (B k) := hd_pos.trans_le hcauchy_ge
  have hred := noisyFunRed_of_accepted_base hcfg hrun hεf hg_pos hcauchy_pos hacc
  have hstep1 :
      (cfg.relaxConst * εg + γ) * d <
        ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) := by
    have h1 : (cfg.relaxConst * εg + γ) * d < ‖gTilde (x k)‖ * d :=
      mul_lt_mul_of_pos_right hg hd_pos
    have h2 : ‖gTilde (x k)‖ * d ≤ ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) :=
      mul_le_mul_of_nonneg_left hcauchy_ge hg_pos.le
    exact h1.trans_le h2
  have hstep2 :
      cfg.c₀ * ((1 / 2 : ℝ) * ((cfg.relaxConst * εg + γ) * d)) +
          cfg.relaxConst * (cfg.c₀ - 1) * εf <
        fTilde (x k) - fTilde (x k + p k) := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hm := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hstep1 hhalf) hcfg.c₀_pos
    linarith
  have hid :
      cfg.c₀ * ((1 / 2 : ℝ) * ((cfg.relaxConst * εg + γ) * d)) +
          cfg.relaxConst * (cfg.c₀ - 1) * εf =
        (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) *
          (μ * trBeta cfg εf εg L_B L + μ ^ 2) := by
    have hgam := trGamma_add_mul_εg_mul_trGamma_eq hcfg hεf εg hL_B.le hL μ
    dsimp only [d, γ]
    have hrew :
        cfg.c₀ * ((1 / 2 : ℝ) * ((cfg.relaxConst * εg + trGamma cfg εf εg L_B L μ) *
            (trGamma cfg εf εg L_B L μ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)))) =
          (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) *
            ((cfg.relaxConst * εg + trGamma cfg εf εg L_B L μ) * trGamma cfg εf εg L_B L μ) := by
      ring
    rw [hrew, hgam]
    field_simp [hcfg.c₀_pos.ne', hν_pos.ne', hr_pos.ne', hM_pos.ne']
    ring
  linarith

/-- **Noisy function reduction (`μ = 0` boundary)**: on an accepted step where
`‖gTilde (x k)‖ > cfg.relaxConst * εg + trEta ...` and
`Δ k ≥ trEta ... / (cfg.ν * cfg.relaxConst * M)`, the noisy objective strictly decreases:
`0 < fTilde (x k) - fTilde (x k + p k)`. -/
theorem noisyFunRed_pos_of_accepted_zero_mu {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} {L L_B εf εg : ℝ}
    {fTilde : E → ℝ} {gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ} {k : ℕ}
    (hcfg : cfg.IsAdmissible) (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hB : ‖B k‖ < L_B) (hεf : 0 ≤ εf) (hεg : 0 ≤ εg) (hL : 0 ≤ L)
    (hg : cfg.relaxConst * εg + trEta cfg εf εg L_B L < ‖gTilde (x k)‖)
    (hΔ : trEta cfg εf εg L_B L / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) ≤ Δ k)
    (hacc : cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) :
    0 < fTilde (x k) - fTilde (x k + p k) := by
  have hL_B : 0 < L_B := (norm_nonneg (B k)).trans_lt hB
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hL
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hν_pos : 0 < cfg.ν := hcfg.ν_pos
  have heta_nonneg : 0 ≤ trEta cfg εf εg L_B L := trEta_nonneg hcfg hεf εg hL_B.le hL
  have hg_pos : 0 < ‖gTilde (x k)‖ := by
    have hnonneg : 0 ≤ cfg.relaxConst * εg := mul_nonneg hr_pos.le hεg
    linarith
  have hcauchy_pos : 0 < cauchyMinStep (Δ k) (gTilde (x k)) (B k) := by
    have hmin_pos : 0 < min (Δ k) (‖gTilde (x k)‖ / L_B) :=
      lt_min (hrun.radius_pos hcfg k) (div_pos hg_pos hL_B)
    exact hmin_pos.trans_le (le_cauchyMinStep_of_opNorm_lt hB)
  have hred := noisyFunRed_of_accepted_base hcfg hrun hεf hg_pos hcauchy_pos hacc
  rcases hεf.eq_or_lt with rfl | hεf_pos
  · have hc₀_pos := hcfg.c₀_pos
    have hpos : 0 < cfg.c₀ * ((1 / 2 : ℝ) * ‖gTilde (x k)‖ *
        cauchyMinStep (Δ k) (gTilde (x k)) (B k)) := by positivity
    linarith
  · have heta_pos : 0 < trEta cfg εf εg L_B L := trEta_pos_of_εf_pos hcfg hεf_pos εg hL_B hL
    set d : ℝ := trEta cfg εf εg L_B L / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)
    have hd_pos : 0 < d := div_pos heta_pos (by positivity)
    have hcauchy_ge : d ≤ cauchyMinStep (Δ k) (gTilde (x k)) (B k) :=
      cauchyMinStep_ge_of_bounds hcfg hL hεg hB heta_nonneg hg hΔ le_rfl
    have hstep1 :
        (cfg.relaxConst * εg + trEta cfg εf εg L_B L) * d ≤
          ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) := by
      have h1 : (cfg.relaxConst * εg + trEta cfg εf εg L_B L) * d ≤ ‖gTilde (x k)‖ * d :=
        mul_le_mul_of_nonneg_right hg.le hd_pos.le
      have h2 : ‖gTilde (x k)‖ * d ≤ ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) :=
        mul_le_mul_of_nonneg_left hcauchy_ge hg_pos.le
      exact h1.trans h2
    have hzero :
        cfg.c₀ * ((1 / 2 : ℝ) * ((cfg.relaxConst * εg + trEta cfg εf εg L_B L) * d)) +
            cfg.relaxConst * (cfg.c₀ - 1) * εf = 0 := by
      have heta_eq := trEta_mul_add_eq hcfg hεf εg hL_B.le hL
      dsimp only [d]
      have hrew :
          cfg.c₀ * ((1 / 2 : ℝ) * ((cfg.relaxConst * εg + trEta cfg εf εg L_B L) *
              (trEta cfg εf εg L_B L / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)))) =
            (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) *
              ((cfg.relaxConst * εg + trEta cfg εf εg L_B L) * trEta cfg εf εg L_B L) := by
        ring
      rw [hrew, heta_eq]
      field_simp [hcfg.c₀_pos.ne', hν_pos.ne', hr_pos.ne', hM_pos.ne']
      ring
    have hm :
        cfg.c₀ * ((1 / 2 : ℝ) * ((cfg.relaxConst * εg + trEta cfg εf εg L_B L) * d)) ≤
          cfg.c₀ * ((1 / 2 : ℝ) * ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k)) := by
      have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep1 hhalf)
        hcfg.c₀_pos.le
      linarith
    linarith

/-- **Uniform noisy function reduction for `εg = 0`, `εf > 0`**: whenever `d₀` satisfies
`γ / (cfg.ν * cfg.relaxConst * M) < d₀`, `d₀ ≤ Δ k`, and `d₀ ≤ γ / L_B` (where
`γ = trEta cfg εf 0 L_B L`), an accepted step with `γ < ‖gTilde (x k)‖` reduces `fTilde` by
more than the `k`-independent positive constant `(cfg.c₀ / 2) * γ * (d₀ - γ / (cfg.ν * r * M))`. -/
theorem noisyFunRed_of_accepted_of_radius_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} {L L_B εf d₀ : ℝ}
    {fTilde : E → ℝ} {gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ} {k : ℕ}
    (hcfg : cfg.IsAdmissible) (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hB : ‖B k‖ < L_B) (hεf : 0 < εf) (hL : 0 ≤ L)
    (hg : trEta cfg εf 0 L_B L < ‖gTilde (x k)‖)
    (hd₀_gt : trEta cfg εf 0 L_B L / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L) < d₀)
    (hd₀_le_Δ : d₀ ≤ Δ k) (hd₀_le_div : d₀ ≤ trEta cfg εf 0 L_B L / L_B)
    (hacc : cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k)) :
    (cfg.c₀ / 2 : ℝ) * trEta cfg εf 0 L_B L *
        (d₀ - trEta cfg εf 0 L_B L / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) <
      fTilde (x k) - fTilde (x k + p k) := by
  have hL_B : 0 < L_B := (norm_nonneg (B k)).trans_lt hB
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hL
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hν_pos : 0 < cfg.ν := hcfg.ν_pos
  set γ : ℝ := trEta cfg εf 0 L_B L
  have hγ_pos : 0 < γ := trEta_pos_of_εf_pos hcfg hεf 0 hL_B hL
  have hd₀_pos : 0 < d₀ :=
    lt_trans (div_pos hγ_pos (by positivity)) hd₀_gt
  have hg_pos : 0 < ‖gTilde (x k)‖ := hγ_pos.trans hg
  have hd₀_g : d₀ ≤ ‖gTilde (x k)‖ / L_B :=
    hd₀_le_div.trans (div_le_div_of_nonneg_right hg.le hL_B.le)
  have hcauchy_ge : d₀ ≤ cauchyMinStep (Δ k) (gTilde (x k)) (B k) :=
    (le_min hd₀_le_Δ hd₀_g).trans (le_cauchyMinStep_of_opNorm_lt hB)
  have hcauchy_pos : 0 < cauchyMinStep (Δ k) (gTilde (x k)) (B k) := hd₀_pos.trans_le hcauchy_ge
  have hred := noisyFunRed_of_accepted_base hcfg hrun hεf.le hg_pos hcauchy_pos hacc
  have hstep1 : γ * d₀ < ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) := by
    have h1 : γ * d₀ < ‖gTilde (x k)‖ * d₀ := mul_lt_mul_of_pos_right hg hd₀_pos
    have h2 : ‖gTilde (x k)‖ * d₀ ≤ ‖gTilde (x k)‖ * cauchyMinStep (Δ k) (gTilde (x k)) (B k) :=
      mul_le_mul_of_nonneg_left hcauchy_ge hg_pos.le
    exact h1.trans_le h2
  have hstep2 :
      (cfg.c₀ / 2 : ℝ) * γ * d₀ + cfg.relaxConst * (cfg.c₀ - 1) * εf <
        fTilde (x k) - fTilde (x k + p k) := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hm := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hstep1 hhalf) hcfg.c₀_pos
    linarith
  have hid :
      (cfg.c₀ / 2 : ℝ) * γ * d₀ + cfg.relaxConst * (cfg.c₀ - 1) * εf =
        (cfg.c₀ / 2 : ℝ) * γ * (d₀ - γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) := by
    have heta_eq := trEta_mul_add_eq hcfg hεf.le 0 hL_B.le hL
    rw [mul_zero, zero_add] at heta_eq
    have heta_sq :
        (cfg.c₀ / 2 : ℝ) * γ * (γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) +
            cfg.relaxConst * (cfg.c₀ - 1) * εf = 0 := by
      have hrew :
          (cfg.c₀ / 2 : ℝ) * γ * (γ / (cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) =
            (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) * (γ * γ) := by
        ring
      rw [hrew, heta_eq]
      field_simp [hcfg.c₀_pos.ne', hν_pos.ne', hr_pos.ne', hM_pos.ne']
      ring
    linarith
  linarith

/-- **True-objective descent under small radius and large noisy gradient**: if
`‖gTilde (x k)‖ > cfg.relaxConst * εg + γ` (`γ > 0`) and
`Δ k < γ / (cfg.relaxConst * modelErrorConst L_B L)`, then step `k` is accepted and strictly
decreases the true objective `f`: `0 < f (x k) - f (x (k + 1))`. -/
theorem f_sub_f_succ_pos_of_lt_barDelta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {cfg : NoisyTrustRegionParams} {L L_B εf εg γ : ℝ}
    {f fTilde : E → ℝ} {g gTilde : E → E} {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ} {k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde) (hcfg : cfg.IsAdmissible)
    (hB : ‖B k‖ < L_B) (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hγ : 0 < γ) (hg : cfg.relaxConst * εg + γ < ‖gTilde (x k)‖)
    (hΔ : Δ k < γ / (cfg.relaxConst * modelErrorConst L_B L)) :
    0 < f (x k) - f (x (k + 1)) := by
  have hρ := (trustRegionRadius_succ_of_le hf hnoise hB hcfg hrun hγ hg hΔ.le).1
  have hacc : cfg.c₀ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde (B k) (x k) (p k) :=
    (hcfg.c₀_le_c₁.trans_lt hcfg.c₁_lt_c₂).trans hρ
  have hx_succ : x (k + 1) = x k + p k := by
    rw [hrun.point_succ_eq k, noisyTRPointNext_of_gt hacc]
  rw [hx_succ]
  have hsmooth :
      f (x k + p k) - f (x k) ≤ ⟪g (x k), p k⟫_ℝ + (L / 2 : ℝ) * ‖p k‖ ^ 2 := by
    have hle := hf.apply_le_add_inner_add_div_norm_sq (x k) (x k + p k)
    rw [add_sub_cancel_left] at hle
    linarith
  have hquad_split :
      ⟪g (x k), p k⟫_ℝ =
        ⟪g (x k) - gTilde (x k), p k⟫_ℝ -
          (quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
            quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k)) -
          (1 / 2 : ℝ) * ⟪p k, B k (p k)⟫_ℝ := by
    rw [quadraticModel_self, quadraticModel_def, sub_zero, inner_sub_left]
    ring
  have hgrad_err : ⟪g (x k) - gTilde (x k), p k⟫_ℝ ≤ εg * Δ k := by
    calc ⟪g (x k) - gTilde (x k), p k⟫_ℝ
        ≤ ‖g (x k) - gTilde (x k)‖ * ‖p k‖ := real_inner_le_norm _ _
      _ = ‖gTilde (x k) - g (x k)‖ * ‖p k‖ := by rw [norm_sub_rev]
      _ ≤ εg * ‖p k‖ := mul_le_mul_of_nonneg_right (hnoise.norm_g_sub_le (x k)) (norm_nonneg _)
      _ ≤ εg * Δ k := mul_le_mul_of_nonneg_left (hrun.norm_step_le k) hnoise.εg_nonneg
  have hcurv_err : -(1 / 2 : ℝ) * ⟪p k, B k (p k)⟫_ℝ ≤ (1 / 2 : ℝ) * L_B * (Δ k) ^ 2 := by
    have hneg : -⟪p k, B k (p k)⟫_ℝ ≤ |⟪p k, B k (p k)⟫_ℝ| := neg_le_abs _
    have hnorm : |⟪p k, B k (p k)⟫_ℝ| ≤ L_B * (Δ k) ^ 2 := by
      calc |⟪p k, B k (p k)⟫_ℝ| ≤ ‖p k‖ * ‖B k (p k)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖p k‖ * (‖B k‖ * ‖p k‖) :=
            mul_le_mul_of_nonneg_left ((B k).le_opNorm (p k)) (norm_nonneg _)
        _ = ‖B k‖ * ‖p k‖ ^ 2 := by ring
        _ ≤ L_B * ‖p k‖ ^ 2 := mul_le_mul_of_nonneg_right hB.le (sq_nonneg _)
        _ ≤ L_B * (Δ k) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hrun.norm_step_le k) 2)
              ((norm_nonneg (B k)).trans_lt hB).le
    linarith
  have hL_err : (L / 2 : ℝ) * ‖p k‖ ^ 2 ≤ (L / 2 : ℝ) * (Δ k) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hrun.norm_step_le k) 2)
      (by linarith [hf.nonneg])
  have hcauchy_eq : cauchyMinStep (Δ k) (gTilde (x k)) (B k) = Δ k :=
    cauchyMinStep_eq_of_le_threshold hcfg hf.nonneg hnoise.εg_nonneg hB hγ hg hΔ.le
  have hmodel_red :
      (1 / 2 : ℝ) * ‖gTilde (x k)‖ * Δ k ≤
        quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 0 -
          quadraticModel (fTilde (x k)) (gTilde (x k)) (B k) 0 (p k) := by
    rw [quadraticModel_self, ← hcauchy_eq]
    exact quadraticModel_decrease_ge_of_isCauchyDecrease (fTilde (x k)) (hrun.isCauchyDecrease k)
  have hΔ_pos : 0 < Δ k := hrun.radius_pos hcfg k
  have hL_B : 0 < L_B := (norm_nonneg (B k)).trans_lt hB
  have hM_pos : 0 < modelErrorConst L_B L := modelErrorConst_pos hL_B hf.nonneg
  have hr_pos : 0 < cfg.relaxConst := NoisyTrustRegionParams.relaxConst_pos hcfg
  have hstrict_lin :
      -(1 / 2 : ℝ) * ‖gTilde (x k)‖ * Δ k <
        -(1 / 2 : ℝ) * (cfg.relaxConst * εg + γ) * Δ k := by
    have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hg (by norm_num : (0 : ℝ) < 1 / 2))
      hΔ_pos
    linarith
  have hquad_bound :
      modelErrorConst L_B L * Δ k + εg < (1 / cfg.relaxConst) * (cfg.relaxConst * εg + γ) := by
    have hmul :
        modelErrorConst L_B L * Δ k <
          modelErrorConst L_B L * (γ / (cfg.relaxConst * modelErrorConst L_B L)) :=
      mul_lt_mul_of_pos_left hΔ hM_pos
    have heq :
        modelErrorConst L_B L * (γ / (cfg.relaxConst * modelErrorConst L_B L)) + εg =
          (1 / cfg.relaxConst) * (cfg.relaxConst * εg + γ) := by
      field_simp [hM_pos.ne', hr_pos.ne']
      ring
    linarith
  have hcombined :
      f (x k + p k) - f (x k) <
        (-(1 / 2 : ℝ) + 1 / cfg.relaxConst) * (cfg.relaxConst * εg + γ) * Δ k := by
    have h1 :
        f (x k + p k) - f (x k) ≤
          -(1 / 2 : ℝ) * ‖gTilde (x k)‖ * Δ k +
            (modelErrorConst L_B L * Δ k + εg) * Δ k := by
      rw [modelErrorConst_def]
      linarith
    have h2 :
        (modelErrorConst L_B L * Δ k + εg) * Δ k <
          ((1 / cfg.relaxConst) * (cfg.relaxConst * εg + γ)) * Δ k :=
      mul_lt_mul_of_pos_right hquad_bound hΔ_pos
    linarith
  have hneg_coeff : -(1 / 2 : ℝ) + 1 / cfg.relaxConst < 0 := by
    have hdiv : 1 / cfg.relaxConst < 1 / 2 :=
      one_div_lt_one_div_of_lt zero_lt_two (NoisyTrustRegionParams.two_lt_relaxConst hcfg)
    linarith
  have hA_pos : 0 < cfg.relaxConst * εg + γ := by
    have hnonneg : 0 ≤ cfg.relaxConst * εg := mul_nonneg hr_pos.le hnoise.εg_nonneg
    linarith
  have hrhs_neg : (-(1 / 2 : ℝ) + 1 / cfg.relaxConst) * (cfg.relaxConst * εg + γ) * Δ k < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg_coeff hA_pos) hΔ_pos
  linarith

/-- Non-strict true-objective monotonicity `f (x (k + 1)) ≤ f (x k)` under the hypotheses of
`Optimization.f_sub_f_succ_pos_of_lt_barDelta`. -/
theorem f_succ_le_of_lt_barDelta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {cfg : NoisyTrustRegionParams} {L L_B εf εg γ : ℝ} {f fTilde : E → ℝ} {g gTilde : E → E}
    {B : ℕ → E →L[ℝ] E} {x p : ℕ → E} {Δ : ℕ → ℝ} {k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde) (hcfg : cfg.IsAdmissible)
    (hB : ‖B k‖ < L_B) (hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ)
    (hγ : 0 < γ) (hg : cfg.relaxConst * εg + γ < ‖gTilde (x k)‖)
    (hΔ : Δ k < γ / (cfg.relaxConst * modelErrorConst L_B L)) :
    f (x (k + 1)) ≤ f (x k) :=
  (sub_pos.mp (f_sub_f_succ_pos_of_lt_barDelta hf hnoise hcfg hB hrun hγ hg hΔ)).le

end NoisyFunctionReduction

end Papers.arxiv_2201_00973

end
