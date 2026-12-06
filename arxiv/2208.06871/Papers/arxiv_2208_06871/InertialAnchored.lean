module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Izuchukwu, Simeon Reich, Yekini
   Shehu, Adeolu Taiwo, "Strong Convergence of Forward–Reflected–Backward Splitting Methods for
   Solving Monotone Inclusions with Applications to Image Restoration and Optimal Control",
   arXiv:2208.06871v4, https://arxiv.org/abs/2208.06871, DOI:
   https://doi.org/10.1007/s10915-023-02132-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06871.InertialLyapunov

import PaperLib.Optimization.FirstOrder.SubsequenceRecurrence
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Inertial Modified Forward-Reflected-Backward Splitting

Boundedness and strong convergence to $P_{\mathrm{zer}(S + T)}(\hat{v})$ on general real Hilbert
spaces under standard Lean axioms for the inertial forward-reflected-anchored-backward splitting
methods with self-adaptive step sizes (both variable nondecreasing inertial extrapolation
$(\vartheta_n)_{n \ge 1}$ and constant inertial extrapolation $\bar{\vartheta}$) in Izuchukwu,
Reich, Shehu, and Taiwo (`arXiv:2208.06871v4`, `IRST.tex`):

1. **Variable-inertial boundedness and strong convergence**:
   for maximally monotone $S$, monotone $L$-Lipschitz $T$ ($L > 0$) with
   $\mathrm{zer}(S + T) \ne \emptyset$, $\delta_0, \delta_1 > 0$, $\bar{\beta} \in (0, 1/4)$,
   $\bar{r} \in (\bar{\beta}, (1 - 2\bar{\beta})/2)$, nondecreasing inertial weights
   $0 \le \vartheta_n \le \vartheta_{n+1} \le \bar{\vartheta} < \min\{\bar{\beta}/2,
   (1/2 - \bar{r})/2\}$, summable nonnegative perturbations $(c_n)_{n \ge 1}$, and anchoring
   weights $\sigma_n \in (0, 1)$ with $\sigma_n \to 0$, the iterates are bounded
   (`isBounded_range_varInertialAnchoredFRBSeq`), and under $\sum_{n=1}^\infty \sigma_n = \infty$
   converge strongly to $P_{\mathrm{zer}(S + T)}(\hat{v})$ (`tendsto_varInertialAnchoredFRBSeq`).
2. **Constant-inertial specialization**:
   boundedness (`isBounded_range_inertialAnchoredFRBSeq`) and strong convergence
   (`tendsto_inertialAnchoredFRBSeq`) for $0 \le \bar{\vartheta} < \min\{\bar{\beta}/2,
   (1/2 - \bar{r})/2\}$.

## Main declarations

- Boundedness and strong convergence on general real Hilbert spaces:
  `Papers.arxiv_2208_06871.isBounded_range_varInertialAnchoredFRBSeq`,
  `Papers.arxiv_2208_06871.tendsto_varInertialAnchoredFRBSeq`,
  `Papers.arxiv_2208_06871.isBounded_range_inertialAnchoredFRBSeq`,
  `Papers.arxiv_2208_06871.tendsto_inertialAnchoredFRBSeq`.

## Source correspondence

Anchored to `IRST.tex` (`arXiv:2208.06871v4`, lines 425–611):
- Lemma 4.2 (`IRST.tex:425-489`, boundedness of iterates for Algorithm 4.1):
  `isBounded_range_inertialAnchoredFRBSeq`.
- Theorem 4.3 (`IRST.tex:493-561`, strong convergence to $P_{(S + T)^{-1}(0)}\hat{v}$ for
  Algorithm 4.1):
  `tendsto_inertialAnchoredFRBSeq`.
- Theorem 4.6 (`IRST.tex:586-611`, boundedness and strong convergence to
  $P_{(S + T)^{-1}(0)}\hat{v}$ for Algorithm 4.5):
  `isBounded_range_varInertialAnchoredFRBSeq`, `tendsto_varInertialAnchoredFRBSeq`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2208_06871

open Filter Finset MonotoneOperator Optimization Set Topology
open scoped InnerProductSpace NNReal

/-! ### Residual Convergence Helpers -/

section Helpers

private lemma tendsto_of_sq_tendsto_zero {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hsq : Tendsto (fun k ↦ u k ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (hu _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma limsup_ereal_nonpos_of_forall_pos_eventually_le {g : ℕ → ℝ}
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, g i ≤ ε) :
    limsup (fun i ↦ (g i : EReal)) atTop ≤ (0 : EReal) := by
  have hle : ∀ ε : ℝ, 0 < ε → limsup (fun i ↦ (g i : EReal)) atTop ≤ (ε : EReal) := fun ε hε ↦
    limsup_le_of_le (by isBoundedDefault) ((hg ε hε).mono fun _ hi ↦ EReal.coe_le_coe_iff.mpr hi)
  generalize limsup (fun i ↦ (g i : EReal)) atTop = U at hle
  cases U using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_nonpos.mpr <| by
      by_contra hr; linarith [EReal.coe_le_coe_iff.mp (hle (r / 2) (by linarith))]
  | top => exact absurd (hle 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))

private lemma tendsto_sub_of_lipschitzWith {H : Type*} [NormedAddCommGroup H]
    {T : H → H} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {x y : ℕ → H} (hxy : Tendsto (fun i ↦ ‖x i - y i‖) atTop (𝓝 0)) :
    Tendsto (fun i ↦ T (x i) - T (y i)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ by simpa only [dist_eq_norm] using hT_lip.dist_le_mul (x i) (y i))
    (by simpa only [mul_zero] using hxy.const_mul (L : ℝ))

private lemma tendsto_varInertial_res_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : H → H} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {ϑBar δBar R : ℝ} (hδBar_pos : 0 < δBar)
    {ϑ σ δ : ℕ → ℝ} (hϑ_nn : ∀ n ≥ 1, 0 ≤ ϑ n) (hϑ_le : ∀ n ≥ 1, ϑ n ≤ ϑBar)
    (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hδ_lim : Tendsto δ atTop (𝓝 δBar))
    (hδ_ratio : Tendsto (fun n ↦ δ (n - 1) / δ n) atTop (𝓝 1))
    {vHat : H} {w : ℕ → H} (hw_sub_vHat : ∀ k, ‖w k - vHat‖ ≤ R) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hσφ_zero : Tendsto (fun i ↦ σ (φ i)) atTop (𝓝 0))
    (hZ1 : Tendsto (fun i ↦ ‖w (φ i + 1) - w (φ i)‖) atTop (𝓝 0))
    (hZ1_prev : Tendsto (fun i ↦ ‖w (φ i) - w (φ i - 1)‖) atTop (𝓝 0)) :
    Tendsto (fun i ↦
      (δ (φ i))⁻¹ •
          ((σ (φ i) • vHat + (1 - σ (φ i)) • (w (φ i) + ϑ (φ i) • (w (φ i) - w (φ i - 1)))) -
            w (φ i + 1)) +
        (T (w (φ i + 1)) - T (w (φ i))) -
        (δ (φ i - 1) / δ (φ i) * (1 - σ (φ i))) •
          (T (w (φ i)) - T (w (φ i - 1)))) atTop (𝓝 0) := by
  have ha_sub_w : Tendsto
      (fun i ↦
        (σ (φ i) • vHat + (1 - σ (φ i)) • (w (φ i) + ϑ (φ i) • (w (φ i) - w (φ i - 1)))) -
          w (φ i + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by
          simpa only [abs_zero, zero_mul, mul_zero, add_zero] using
            ((hσφ_zero.abs.mul_const R).add (hZ1_prev.const_mul ϑBar)).add hZ1)
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop 1] with i hi
    have hdecomp : (σ (φ i) • vHat +
          (1 - σ (φ i)) • (w (φ i) + ϑ (φ i) • (w (φ i) - w (φ i - 1)))) - w (φ i + 1) =
        σ (φ i) • (vHat - w (φ i)) + ((1 - σ (φ i)) * ϑ (φ i)) • (w (φ i) - w (φ i - 1)) +
          (w (φ i) - w (φ i + 1)) := by
      simp only [smul_add, mul_smul, smul_sub, sub_smul, one_smul]; abel
    have htri : ‖(σ (φ i) • vHat +
          (1 - σ (φ i)) • (w (φ i) + ϑ (φ i) • (w (φ i) - w (φ i - 1)))) - w (φ i + 1)‖ ≤
        |σ (φ i)| * ‖w (φ i) - vHat‖ +
          |(1 - σ (φ i)) * ϑ (φ i)| * ‖w (φ i) - w (φ i - 1)‖ +
          ‖w (φ i + 1) - w (φ i)‖ := by
      rw [hdecomp]
      have ha := norm_add_le
        (σ (φ i) • (vHat - w (φ i)) + ((1 - σ (φ i)) * ϑ (φ i)) • (w (φ i) - w (φ i - 1)))
        (w (φ i) - w (φ i + 1))
      have hb := norm_add_le
        (σ (φ i) • (vHat - w (φ i))) (((1 - σ (φ i)) * ϑ (φ i)) • (w (φ i) - w (φ i - 1)))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_sub_rev vHat (w (φ i))] at hb
      rw [norm_sub_rev (w (φ i)) (w (φ i + 1))] at ha
      linarith
    have h1 : |σ (φ i)| * ‖w (φ i) - vHat‖ ≤ |σ (φ i)| * R :=
      mul_le_mul_of_nonneg_left (hw_sub_vHat (φ i)) (abs_nonneg _)
    have h1σ_nn : 0 ≤ 1 - σ (φ i) := sub_nonneg.mpr (hσ_lt (φ i) hi).le
    have h1σ_le : 1 - σ (φ i) ≤ 1 := by linarith [hσ_pos (φ i) hi]
    have hϑ_nn_i : 0 ≤ ϑ (φ i) := hϑ_nn (φ i) hi
    have hcoef_le : |(1 - σ (φ i)) * ϑ (φ i)| ≤ ϑBar := by
      rw [abs_of_nonneg (mul_nonneg h1σ_nn hϑ_nn_i)]
      exact (mul_le_of_le_one_left hϑ_nn_i h1σ_le).trans (hϑ_le (φ i) hi)
    have h2 : |(1 - σ (φ i)) * ϑ (φ i)| * ‖w (φ i) - w (φ i - 1)‖ ≤
        ϑBar * ‖w (φ i) - w (φ i - 1)‖ :=
      mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)
    linarith
  have hδ_inv : Tendsto (fun i ↦ (δ (φ i))⁻¹) atTop (𝓝 δBar⁻¹) :=
    (hδ_lim.comp hφ.tendsto_atTop).inv₀ hδBar_pos.ne'
  have ht1 : Tendsto
      (fun i ↦ (δ (φ i))⁻¹ •
        ((σ (φ i) • vHat + (1 - σ (φ i)) • (w (φ i) + ϑ (φ i) • (w (φ i) - w (φ i - 1)))) -
          w (φ i + 1))) atTop (𝓝 0) := by
    simpa only [smul_zero] using hδ_inv.smul ha_sub_w
  have hcoef : Tendsto (fun i ↦ δ (φ i - 1) / δ (φ i) * (1 - σ (φ i))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero, mul_one] using
      (hδ_ratio.comp hφ.tendsto_atTop).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hσφ_zero)
  have ht3 : Tendsto
      (fun i ↦ (δ (φ i - 1) / δ (φ i) * (1 - σ (φ i))) • (T (w (φ i)) - T (w (φ i - 1))))
      atTop (𝓝 0) := by
    simpa only [one_smul] using hcoef.smul (tendsto_sub_of_lipschitzWith hT_lip hZ1_prev)
  simpa only [add_zero, sub_zero] using (ht1.add (tendsto_sub_of_lipschitzWith hT_lip hZ1)).sub ht3

private lemma abs_two_inner_sub_varInertialLyapunov_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} {L : ℝ≥0}
    (hT_lip : LipschitzWith L T) {ϑ δ : ℕ → ℝ} {ϑBar Cδ R : ℝ}
    (hϑBar_nn : 0 ≤ ϑBar) (hCδ_nn : 0 ≤ Cδ) (hR_nn : 0 ≤ R)
    (hδ_pos : ∀ k, 0 < δ k) (hδ_ub : ∀ k, δ k ≤ Cδ)
    {vHat wHat : H} {w : ℕ → H} (hw_sub_wHat : ∀ k, ‖w k - wHat‖ ≤ R)
    (hvHat_sub_wHat : ‖vHat - wHat‖ ≤ R) (hw_diff_le : ∀ a b, ‖w a - w b‖ ≤ 2 * R)
    {n : ℕ} (hϑ_nn : 0 ≤ ϑ n) (hϑ_le : ϑ n ≤ ϑBar) :
    |2 * ⟪vHat - wHat, w (n + 1) - wHat⟫_ℝ - varInertialLyapunov T ϑ δ w wHat n| ≤
      (5 + ϑBar + 4 * Cδ * (L : ℝ)) * R ^ 2 := by
  have hh_abs : |2 * ⟪vHat - wHat, w (n + 1) - wHat⟫_ℝ| ≤ 2 * R ^ 2 := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    linarith [(abs_real_inner_le_norm (vHat - wHat) (w (n + 1) - wHat)).trans
      (mul_le_mul hvHat_sub_wHat (hw_sub_wHat (n + 1)) (norm_nonneg _) hR_nn)]
  have hw_sq : ‖w n - wHat‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw_sub_wHat n) 2
  have hprev_sq : ‖w (n - 1) - wHat‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hw_sub_wHat (n - 1)) 2
  have hd_sq : ‖w n - w (n - 1)‖ ^ 2 ≤ (2 * R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hw_diff_le n (n - 1)) 2
  have hϑ_sq : 0 ≤ ϑ n * ‖w (n - 1) - wHat‖ ^ 2 ∧
      ϑ n * ‖w (n - 1) - wHat‖ ^ 2 ≤ ϑBar * R ^ 2 :=
    ⟨mul_nonneg hϑ_nn (sq_nonneg _), mul_le_mul hϑ_le hprev_sq (sq_nonneg _) hϑBar_nn⟩
  have hT_lip_n : ‖T (w n) - T (w (n - 1))‖ ≤ (L : ℝ) * (2 * R) := by
    have hlip : ‖T (w n) - T (w (n - 1))‖ ≤ (L : ℝ) * ‖w n - w (n - 1)‖ := by
      simpa only [dist_eq_norm] using hT_lip.dist_le_mul (w n) (w (n - 1))
    exact hlip.trans (mul_le_mul_of_nonneg_left (hw_diff_le n (n - 1)) (NNReal.coe_nonneg L))
  have hin_abs : |2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ| ≤
      4 * Cδ * (L : ℝ) * R ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (hδ_pos (n - 1))]
    have hcs : |⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ| ≤ (L : ℝ) * (2 * R) * R := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_sub_rev wHat (w n)]
      exact mul_le_mul hT_lip_n (hw_sub_wHat n) (norm_nonneg _) (by positivity)
    have h1 := mul_le_mul (hδ_ub (n - 1)) hcs (abs_nonneg _) hCδ_nn
    linarith
  obtain ⟨hh_lo, hh_hi⟩ := abs_le.mp hh_abs
  obtain ⟨hin_lo, hin_hi⟩ := abs_le.mp hin_abs
  rw [varInertialLyapunov_apply]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖w n - wHat‖, sq_nonneg ‖w n - w (n - 1)‖],
    by nlinarith [sq_nonneg ‖w n - wHat‖, sq_nonneg ‖w n - w (n - 1)‖]⟩

end Helpers

/-! ### Boundedness and Strong Convergence on Real Hilbert Spaces -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Boundedness of the variable-inertial anchored forward-reflected-backward iterate sequence on a
real Hilbert space when $S$ is maximally monotone, $T$ is monotone and $L$-Lipschitz continuous
($L > 0$) with $\mathrm{zer}(S + T)$ nonempty, $\delta_0, \delta_1 > 0$,
$\bar{\beta} \in (0, 1/4)$, $\bar{r} \in (\bar{\beta}, (1 - 2\bar{\beta})/2)$,
$0 \le \vartheta_n \le \vartheta_{n+1} \le \bar{\vartheta} < \min\{\bar{\beta}/2,
(1/2 - \bar{r})/2\}$, $(c_{k+1})_{k \in \mathbb{N}}$ is nonnegative and summable, and
$\sigma_n \in (0, 1)$ converges to $0$. -/
theorem isBounded_range_varInertialAnchoredFRBSeq
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S)
    (hT_mono : IsMonotoneOperator T) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {ϑ : ℕ → ℝ} {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : ∀ n ≥ 1, 0 ≤ ϑ n) (hϑ_mono : ∀ n ≥ 1, ϑ n ≤ ϑ (n + 1))
    (hϑ_le : ∀ n ≥ 1, ϑ n ≤ ϑBar) (hϑBar : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (vHat w₀ w₁ : H) :
    Bornology.IsBounded
      (Set.range (varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁)) := by
  obtain ⟨wHat, hwHat⟩ := hsol
  let w := varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
  let δ := varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
  let tHat : ℕ → ℝ := varInertialLyapunov T ϑ δ w wHat
  obtain ⟨γBar, hγ_pos, hdiss_ev⟩ := eventually_varInertial_dissipation hS hT_mono hL hT_lip
    hδ₀ hδ₁ hβ hr hϑ_nonneg hϑ_mono hϑ_le hϑBar hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero
    vHat w₀ w₁ hwHat
  have ht_nn : ∀ᶠ n in atTop, 0 ≤ tHat n :=
    hdiss_ev.mono fun n hn ↦ (by positivity : 0 ≤ γBar * _).trans hn.1
  have hrec_ev : ∀ᶠ n in atTop,
      tHat (n + 1) ≤ (1 - σ n) * tHat n + σ n * ‖vHat - wHat‖ ^ 2 + 0 := by
    filter_upwards [eventually_ge_atTop 1, hdiss_ev] with n hn hd
    have hσ0 : 0 ≤ σ n := (hσ_pos n hn).le
    linarith [hd.2, (by positivity : 0 ≤ γBar * (‖w (n + 1) - w n‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2)),
      mul_nonneg hσ0 (sq_nonneg ‖w (n + 1) - vHat‖)]
  obtain ⟨Ct, hCt⟩ := isBounded_iff_forall_norm_le.mp <|
    mainge_isBounded_range_of_eventually ht_nn
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hσ_pos n hn).le)
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hσ_lt n hn).le)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) summable_zero
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) hrec_ev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hdiss_ev
  let B_init : ℝ := ∑ j ∈ Finset.range N₀, ‖w j‖
  let B_tail : ℝ := 1 + max 0 Ct / γBar + ‖wHat‖
  refine isBounded_iff_forall_norm_le.mpr ⟨max B_init B_tail, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N₀ with hn | hn
  · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (w j)) (Finset.mem_range.mpr hn)).trans
      (le_max_left _ _)
  · have htn_le : tHat n ≤ max 0 Ct :=
      (le_abs_self (tHat n)).trans <|
        (Real.norm_eq_abs (tHat n) ▸ hCt (tHat n) (mem_range_self n)).trans (le_max_right 0 Ct)
    have hsq_le : ‖w n - wHat‖ ^ 2 ≤ max 0 Ct / γBar := by
      rw [le_div_iff₀ hγ_pos, mul_comm]
      linarith [(hN₀ n hn).1, (by positivity : 0 ≤ γBar * ‖w n - w (n - 1)‖ ^ 2)]
    have htail : ‖w n‖ ≤ B_tail := by
      dsimp only [B_tail]
      nlinarith [sq_nonneg (‖w n - wHat‖ - 1), norm_le_norm_sub_add (w n) wHat]
    exact htail.trans (le_max_right _ _)

/-- Strong convergence of the variable-inertial anchored forward-reflected-backward iterate
sequence to the metric projection $P_{\mathrm{zer}(S + T)}(\hat{v})$ on a real Hilbert space when
$S$ is maximally monotone, $T$ is monotone and $L$-Lipschitz continuous ($L > 0$) with
$\mathrm{zer}(S + T)$ nonempty, $\delta_0, \delta_1 > 0$, $\bar{\beta} \in (0, 1/4)$,
$\bar{r} \in (\bar{\beta}, (1 - 2\bar{\beta})/2)$, $0 \le \vartheta_n \le \vartheta_{n+1} \le
\bar{\vartheta} < \min\{\bar{\beta}/2, (1/2 - \bar{r})/2\}$, $(c_{k+1})_{k \in \mathbb{N}}$ is
nonnegative and summable, and $\sigma_n \in (0, 1)$ satisfies $\sigma_n \to 0$ and
$\sum_{n=1}^\infty \sigma_n = \infty$. -/
theorem tendsto_varInertialAnchoredFRBSeq
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S)
    (hT_mono : IsMonotoneOperator T) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {ϑ : ℕ → ℝ} {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : ∀ n ≥ 1, 0 ≤ ϑ n) (hϑ_mono : ∀ n ≥ 1, ϑ n ≤ ϑ (n + 1))
    (hϑ_le : ∀ n ≥ 1, ϑ n ≤ ϑBar) (hϑBar : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : H) :
    Tendsto (varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop
      (𝓝 (Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat)) := by
  let w := varInertialAnchoredFRBSeq S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
  let δ := varInertialAnchoredFRBStep S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁
  let wHat : H := Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat
  have hwHat := nearestPointProj_zeroSet_opAdd_mem hS hT_mono hT_lip hsol vHat
  have hr_pos : 0 < rBar := hβ.1.trans hr.1
  have hϑBar_nn : 0 ≤ ϑBar := (hϑ_nonneg 1 le_rfl).trans (hϑ_le 1 le_rfl)
  have hw_bdd := isBounded_range_varInertialAnchoredFRBSeq hS hT_mono hL hT_lip hsol
    hδ₀ hδ₁ hβ hr hϑ_nonneg hϑ_mono hϑ_le hϑBar hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero vHat w₀ w₁
  obtain ⟨Cw₀, hCw₀⟩ := isBounded_iff_forall_norm_le.mp hw_bdd
  let Cw : ℝ := max 0 Cw₀
  have hw_norm : ∀ k, ‖w k‖ ≤ Cw :=
    fun k ↦ (hCw₀ (w k) (mem_range_self k)).trans (le_max_right _ _)
  let R : ℝ := Cw + ‖vHat‖ + ‖wHat‖
  have hR_nn : 0 ≤ R := by dsimp only [R, Cw]; positivity
  have hw_sub_vHat : ∀ k, ‖w k - vHat‖ ≤ R := fun k ↦ by
    linarith [norm_sub_le (w k) vHat, hw_norm k, norm_nonneg wHat]
  have hw_sub_wHat : ∀ k, ‖w k - wHat‖ ≤ R := fun k ↦ by
    linarith [norm_sub_le (w k) wHat, hw_norm k, norm_nonneg vHat]
  have hvHat_sub_wHat : ‖vHat - wHat‖ ≤ R := by
    dsimp only [R, Cw]; linarith [norm_sub_le vHat wHat, le_max_left 0 Cw₀]
  have hw_diff_le : ∀ a b, ‖w a - w b‖ ≤ 2 * R := fun a b ↦ by
    linarith [norm_sub_le (w a) (w b), hw_norm a, hw_norm b, norm_nonneg vHat, norm_nonneg wHat]
  have hδ_pos : ∀ n, 0 < δ n :=
    varInertialAnchoredFRBStep_pos S ϑ σ hδ₀ hδ₁ hr_pos hL hT_lip hc_nonneg vHat w₀ w₁
  obtain ⟨δBar, ⟨hδBar_lo, -⟩, hδ_lim⟩ :=
    exists_tendsto_varInertialAnchoredFRBStep S ϑ δ₀ σ hδ₁ hr_pos hL hT_lip hc_nonneg hc_sum
      vHat w₀ w₁
  have hδBar_pos : 0 < δBar :=
    (lt_min (mul_pos hr_pos (inv_pos.mpr (NNReal.coe_pos.mpr hL))) hδ₁).trans_le hδBar_lo
  have hδ_ratio : Tendsto (fun n ↦ δ (n - 1) / δ n) atTop (𝓝 1) :=
    tendsto_div_adaptiveFRBStep_one
      (varInertialAnchoredFRBStep_one S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁)
      (fun _ hk ↦ varInertialAnchoredFRBStep_succ_of_one_le S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ hk)
      hδ₁ hr_pos hL hT_lip hc_nonneg hc_sum
  let Cδ : ℝ := max δ₀ (δ₁ + ∑' k : ℕ, c (k + 1))
  have hCδ_nn : 0 ≤ Cδ := le_trans hδ₀.le (le_max_left _ _)
  have hδ_ub : ∀ k, δ k ≤ Cδ := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · dsimp only [δ, Cδ]; rw [varInertialAnchoredFRBStep_zero]; exact le_max_left _ _
    · exact (adaptiveFRBStep_le_add_tsum
        (varInertialAnchoredFRBStep_one S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁)
        (fun _ hm ↦ varInertialAnchoredFRBStep_succ_of_one_le S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ hm)
        hc_nonneg hc_sum hk).trans (le_max_right _ _)
  let tHat : ℕ → ℝ := varInertialLyapunov T ϑ δ w wHat
  let h : ℕ → ℝ := fun n ↦ 2 * ⟪vHat - wHat, w (n + 1) - wHat⟫_ℝ
  obtain ⟨γBar, hγ_pos, hdiss_raw⟩ := eventually_varInertial_dissipation hS hT_mono hL hT_lip
    hδ₀ hδ₁ hβ hr hϑ_nonneg hϑ_mono hϑ_le hϑBar hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero
    vHat w₀ w₁ hwHat
  have hdiss_ev : ∀ᶠ n in atTop,
      γBar * (‖w n - wHat‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤ tHat n ∧
      tHat (n + 1) + γBar * (‖w (n + 1) - w n‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤
        (1 - σ n) * tHat n + σ n * h n := by
    filter_upwards [eventually_ge_atTop 1, hdiss_raw] with n hn hd
    have hpol : ‖vHat - wHat‖ ^ 2 - ‖w (n + 1) - vHat‖ ^ 2 ≤ h n := by
      have hexp := norm_sub_sq_real (w (n + 1) - wHat) (vHat - wHat)
      rw [sub_sub_sub_cancel_right, real_inner_comm] at hexp
      dsimp only [h]; linarith [sq_nonneg ‖w (n + 1) - wHat‖]
    have hσ_pol := mul_le_mul_of_nonneg_left hpol (hσ_pos n hn).le
    exact ⟨hd.1, by dsimp only [tHat, w, δ, wHat] at hd ⊢; linarith [hd.2]⟩
  have ht_nn : ∀ᶠ n in atTop, 0 ≤ tHat n :=
    hdiss_ev.mono fun n hn ↦ (by positivity : 0 ≤ γBar * _).trans hn.1
  have hrec_ev : ∀ᶠ n in atTop, tHat (n + 1) ≤ (1 - σ n) * tHat n + σ n * h n :=
    hdiss_ev.mono fun n hn ↦ by
      linarith [hn.2, (by positivity : 0 ≤ γBar * (‖w (n + 1) - w n‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2))]
  have hrange_div : Tendsto (fun N ↦ ∑ n ∈ range N, σ n) atTop atTop := by
    refine (tendsto_atTop_add_const_left atTop (σ 0)
      (hσ_div.comp (tendsto_sub_atTop_nat 1))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hIcc : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    dsimp only [Function.comp_def]; rw [hIcc, ← sum_range_add_sum_Ico σ hN, sum_range_one]
  let B_ht : ℝ := (5 + ϑBar + 4 * Cδ * (L : ℝ)) * R ^ 2
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (0 : EReal) ≤ liminf (fun i ↦ ((tHat (φ i + 1) - tHat (φ i) : ℝ) : EReal)) atTop →
      limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal) := by
    intro φ hφ hli
    have hσφ_zero : Tendsto (fun i ↦ σ (φ i)) atTop (𝓝 0) := hσ_zero.comp hφ.tendsto_atTop
    have hσht_zero : Tendsto (fun i ↦ σ (φ i) * (h (φ i) - tHat (φ i))) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun i ↦ |σ (φ i)| * B_ht)
        ((hφ.tendsto_atTop.eventually_ge_atTop 1).mono fun i hi ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_two_inner_sub_varInertialLyapunov_le hT_lip hϑBar_nn hCδ_nn hR_nn hδ_pos hδ_ub
              hw_sub_wHat hvHat_sub_wHat hw_diff_le (hϑ_nonneg (φ i) hi) (hϑ_le (φ i) hi))
            (abs_nonneg _))
        (by simpa only [abs_zero, zero_mul] using hσφ_zero.abs.mul_const B_ht)
    have hsum_sq_zero : Tendsto
        (fun i ↦ ‖w (φ i + 1) - w (φ i)‖ ^ 2 + ‖w (φ i) - w (φ i - 1)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun c hc ↦ Filter.Eventually.of_forall fun _ ↦
        hc.trans_le (by positivity), fun ε hε ↦ ?_⟩
      have hlt : (((-(γBar * ε / 2)) : ℝ) : EReal) <
          liminf (fun i ↦ ((tHat (φ i + 1) - tHat (φ i) : ℝ) : EReal)) atTop :=
        (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr (by positivity))).trans_le hli
      filter_upwards [hφ.tendsto_atTop.eventually hdiss_ev,
        (eventually_lt_of_lt_liminf hlt).mono fun _ hi ↦ EReal.coe_lt_coe_iff.mp hi,
        (tendsto_order.mp hσht_zero).2 (γBar * ε / 2) (by positivity)] with i hdiss hgt hpert
      exact lt_of_mul_lt_mul_left (by linarith [hdiss.2] :
        γBar * (‖w (φ i + 1) - w (φ i)‖ ^ 2 + ‖w (φ i) - w (φ i - 1)‖ ^ 2) < γBar * ε) hγ_pos.le
    have hZ1 : Tendsto (fun i ↦ ‖w (φ i + 1) - w (φ i)‖) atTop (𝓝 0) :=
      tendsto_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) <|
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _))
          hsum_sq_zero
    have hZ1_prev : Tendsto (fun i ↦ ‖w (φ i) - w (φ i - 1)‖) atTop (𝓝 0) :=
      tendsto_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) <|
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _))
          hsum_sq_zero
    exact limsup_ereal_nonpos_of_forall_pos_eventually_le fun ε hε ↦
      eventually_two_mul_inner_succ_le hS hT_mono hT_lip hsol vHat hw_bdd
        (fun hn ↦ frb_step_mem_opAdd hS (hδ_pos _)
          (varInertialAnchoredFRBSeq_succ_of_one_le S T ϑ rBar δ₀ δ₁ σ c vHat w₀ w₁ hn))
        hφ (tendsto_varInertial_res_zero hT_lip hδBar_pos hϑ_nonneg hϑ_le hσ_pos hσ_lt
          hδ_lim hδ_ratio hw_sub_vHat hφ hσφ_zero hZ1 hZ1_prev) hε
  have ht_zero : Tendsto tHat atTop (𝓝 0) :=
    saejung_yotkaew_tendsto_zero_of_eventually ht_nn
      ((eventually_ge_atTop 1).mono hσ_pos) ((eventually_ge_atTop 1).mono hσ_lt)
      hrange_div hrec_ev hsub
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) <|
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
        (by simpa only [zero_div] using ht_zero.div_const γBar)
  filter_upwards [hdiss_ev] with n hd
  rw [le_div_iff₀ hγ_pos, mul_comm]
  linarith [hd.1, (by positivity : 0 ≤ γBar * ‖w n - w (n - 1)‖ ^ 2)]

/-- Boundedness of the constant-inertial anchored forward-reflected-backward iterate sequence on a
real Hilbert space when $S$ is maximally monotone, $T$ is monotone and $L$-Lipschitz continuous
($L > 0$) with $\mathrm{zer}(S + T)$ nonempty, $\delta_0, \delta_1 > 0$,
$\bar{\beta} \in (0, 1/4)$, $\bar{r} \in (\bar{\beta}, (1 - 2\bar{\beta})/2)$,
$0 \le \bar{\vartheta} < \min\{\bar{\beta}/2, (1/2 - \bar{r})/2\}$, $(c_{k+1})_{k \in \mathbb{N}}$
is nonnegative and summable, and $\sigma_n \in (0, 1)$ converges to $0$. -/
theorem isBounded_range_inertialAnchoredFRBSeq
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S)
    (hT_mono : IsMonotoneOperator T) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : 0 ≤ ϑBar) (hϑ_lt : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (vHat w₀ w₁ : H) :
    Bornology.IsBounded
      (Set.range (inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁)) := by
  rw [inertialAnchoredFRBSeq_eq_varInertial]
  exact isBounded_range_varInertialAnchoredFRBSeq hS hT_mono hL hT_lip hsol hδ₀ hδ₁ hβ hr
    (fun _ _ ↦ hϑ_nonneg) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hϑ_lt
    hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero vHat w₀ w₁

/-- Strong convergence of the constant-inertial anchored forward-reflected-backward iterate
sequence to the metric projection $P_{\mathrm{zer}(S + T)}(\hat{v})$ on a real Hilbert space when
$S$ is maximally monotone, $T$ is monotone and $L$-Lipschitz continuous ($L > 0$) with
$\mathrm{zer}(S + T)$ nonempty, $\delta_0, \delta_1 > 0$, $\bar{\beta} \in (0, 1/4)$,
$\bar{r} \in (\bar{\beta}, (1 - 2\bar{\beta})/2)$, $0 \le \bar{\vartheta} < \min\{\bar{\beta}/2,
(1/2 - \bar{r})/2\}$, $(c_{k+1})_{k \in \mathbb{N}}$ is nonnegative and summable, and
$\sigma_n \in (0, 1)$ satisfies $\sigma_n \to 0$ and $\sum_{n=1}^\infty \sigma_n = \infty$. -/
theorem tendsto_inertialAnchoredFRBSeq
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S)
    (hT_mono : IsMonotoneOperator T) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : 0 ≤ ϑBar) (hϑ_lt : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : H) :
    Tendsto (inertialAnchoredFRBSeq S T ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop
      (𝓝 (Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat)) := by
  rw [inertialAnchoredFRBSeq_eq_varInertial]
  exact tendsto_varInertialAnchoredFRBSeq hS hT_mono hL hT_lip hsol hδ₀ hδ₁ hβ hr
    (fun _ _ ↦ hϑ_nonneg) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hϑ_lt
    hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero hσ_div vHat w₀ w₁

end Convergence

end Papers.arxiv_2208_06871
