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

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

import Papers.arxiv_2208_06871.AdaptiveStep
import PaperLib.Optimization.FirstOrder.SubsequenceRecurrence
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Constant-Stepsize Anchored Forward-Reflected-Backward Splitting

Constant-stepsize forward-reflected-anchored-backward splitting method and its boundedness and
strong convergence to $P_{\mathrm{zer}(S + T)}(\hat{v})$ under standard Lean axioms in Izuchukwu,
Reich, Shehu, and Taiwo (`arXiv:2208.06871v4`, `IRST.tex`):

1. **Constant-stepsize anchored FRB state and iterate sequence**:
   `constStepAnchoredFRBState` and `constStepAnchoredFRBSeq`, with definitional and
   `@[simp]` recurrence equations for $w_0$, $w_1$, $w_{m+2}$, and $w_{n+1}$ ($n \ge 1$).
2. **Boundedness and strong convergence**:
   for maximally monotone $S$, monotone $L$-Lipschitz $T$ ($L > 0$) with
   $\mathrm{zer}(S + T) \ne \emptyset$, $\bar{\delta} \in (0, (2L)^{-1})$, and $\sigma_n \in (0, 1)$
   with $\sigma_n \to 0$, the iterates are bounded (`isBounded_range_constStepAnchoredFRBSeq`), and
   under $\sum_{n=1}^\infty \sigma_n = \infty$ converge strongly to
   $P_{\mathrm{zer}(S + T)}(\hat{v})$ (`tendsto_constStepAnchoredFRBSeq`).

## Main declarations

- Constant-stepsize anchored FRB splitting:
  `Papers.arxiv_2208_06871.constStepAnchoredFRBState`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBState_def`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBState_zero`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBState_succ`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq_def`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq_zero`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq_one`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq_add_two`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq_succ_of_one_le`.
- Boundedness, strong convergence, and sharpness of anchoring hypotheses:
  `Papers.arxiv_2208_06871.isBounded_range_constStepAnchoredFRBSeq`,
  `Papers.arxiv_2208_06871.tendsto_constStepAnchoredFRBSeq`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq_not_tendsto_without_sigma_zero`,
  `Papers.arxiv_2208_06871.constStepAnchoredFRBSeq_not_tendsto_without_sigma_div`.

## Source correspondence

Anchored to `IRST.tex` (`arXiv:2208.06871v4`):
- Algorithm 3.6 (`IRST.tex:393-399`, constant-stepsize anchored FRB splitting iteration):
  `constStepAnchoredFRBState`, `constStepAnchoredFRBState_def`, `constStepAnchoredFRBState_zero`,
  `constStepAnchoredFRBState_succ`, `constStepAnchoredFRBSeq`, `constStepAnchoredFRBSeq_def`,
  `constStepAnchoredFRBSeq_zero`, `constStepAnchoredFRBSeq_one`,
  `constStepAnchoredFRBSeq_add_two`, `constStepAnchoredFRBSeq_succ_of_one_le`.
- Remark 3.7 (`IRST.tex:403-405`, boundedness and strong convergence to
  $P_{(S + T)^{-1}(0)}\hat{v}$ under Assumption 3.1 and sharpness of anchoring conditions):
  `isBounded_range_constStepAnchoredFRBSeq`, `tendsto_constStepAnchoredFRBSeq`,
  `constStepAnchoredFRBSeq_not_tendsto_without_sigma_zero`,
  `constStepAnchoredFRBSeq_not_tendsto_without_sigma_div`.

## Formalization Notes

In Remark 3.7 (`IRST.tex:403-405` of `arXiv:2208.06871v4`), the anchoring conditions
$\lim_{n \to \infty} \sigma_n = 0$ and $\sum_{n=1}^\infty \sigma_n = \infty$ from Lemma 3.4
(`IRST.tex:227-228`) and Theorem 3.5 (`IRST.tex:306-307`) are omitted from the literal statement
(left implicit in the reference to those arguments); they are stated explicitly in
`isBounded_range_constStepAnchoredFRBSeq` and `tendsto_constStepAnchoredFRBSeq`, and their
necessity under Assumption 3.1 (`IRST.tex:187-194`) and Algorithm 3.6 (`IRST.tex:393-399`) is
proved by counterexample in `constStepAnchoredFRBSeq_not_tendsto_without_sigma_zero` and
`constStepAnchoredFRBSeq_not_tendsto_without_sigma_div` (documented in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2208_06871

open Filter Finset MonotoneOperator Optimization Set Topology
open scoped InnerProductSpace NNReal

/-! ### Constant-Stepsize Anchored FRB Splitting Iteration -/

section Iteration

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Two-step state sequence $(w_n, w_{n+1})$ for the constant-stepsize anchored
forward-reflected-backward splitting method with step size $\bar{\delta}$, anchoring weights
$\sigma : \mathbb{N} \to \mathbb{R}$, anchor $\hat{v} \in H$, and initial points
$w_0, w_1 \in H$. -/
noncomputable def constStepAnchoredFRBState (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) : ℕ → H × H
  | 0 => (w₀, w₁)
  | m + 1 =>
    let (wPrev, wCurr) := constStepAnchoredFRBState S T δBar σ vHat w₀ w₁ m
    (wCurr, resolvent S δBar (σ (m + 1) • vHat + (1 - σ (m + 1)) • wCurr -
      δBar • T wCurr - (δBar * (1 - σ (m + 1))) • (T wCurr - T wPrev)))

/-- Stepwise definitional equation for `constStepAnchoredFRBState`. -/
theorem constStepAnchoredFRBState_def (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) :
    ∀ n : ℕ, constStepAnchoredFRBState S T δBar σ vHat w₀ w₁ n =
      match n with
      | 0 => (w₀, w₁)
      | m + 1 =>
        let (wPrev, wCurr) := constStepAnchoredFRBState S T δBar σ vHat w₀ w₁ m
        (wCurr, resolvent S δBar (σ (m + 1) • vHat + (1 - σ (m + 1)) • wCurr -
          δBar • T wCurr - (δBar * (1 - σ (m + 1))) • (T wCurr - T wPrev)))
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Initial state of `constStepAnchoredFRBState` at index $0$. -/
@[simp, grind =] theorem constStepAnchoredFRBState_zero (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) :
    constStepAnchoredFRBState S T δBar σ vHat w₀ w₁ 0 = (w₀, w₁) := by
  rfl

/-- Successor state transition of `constStepAnchoredFRBState` at index $m + 1$. -/
@[simp, grind =] theorem constStepAnchoredFRBState_succ (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    constStepAnchoredFRBState S T δBar σ vHat w₀ w₁ (m + 1) =
      let (wPrev, wCurr) := constStepAnchoredFRBState S T δBar σ vHat w₀ w₁ m
      (wCurr, resolvent S δBar (σ (m + 1) • vHat + (1 - σ (m + 1)) • wCurr -
        δBar • T wCurr - (δBar * (1 - σ (m + 1))) • (T wCurr - T wPrev))) := by
  rfl

/-- Iterate sequence $(w_n)_{n \in \mathbb{N}}$ of the constant-stepsize anchored
forward-reflected-backward splitting method: $w_0$ at $0$, $w_1$ at $1$, and
$w_{n+1} = J_{\bar{\delta}}^S\bigl(\sigma_n \hat{v} + (1 - \sigma_n) w_n - \bar{\delta} T w_n -
\bar{\delta}(1 - \sigma_n)(T w_n - T w_{n-1})\bigr)$ for $n \ge 1$. -/
noncomputable def constStepAnchoredFRBSeq (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) : H :=
  (constStepAnchoredFRBState S T δBar σ vHat w₀ w₁ n).1

/-- Definitional unfolding of `constStepAnchoredFRBSeq`. -/
theorem constStepAnchoredFRBSeq_def (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) :
    constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ n =
      (constStepAnchoredFRBState S T δBar σ vHat w₀ w₁ n).1 := by
  rfl

/-- Initial iterate $w_0$ of `constStepAnchoredFRBSeq`. -/
@[simp, grind =] theorem constStepAnchoredFRBSeq_zero (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) :
    constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ 0 = w₀ := by
  rfl

/-- Second initial iterate $w_1$ of `constStepAnchoredFRBSeq`. -/
@[simp, grind =] theorem constStepAnchoredFRBSeq_one (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) :
    constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ 1 = w₁ := by
  rfl

/-- Two-step recurrence equation for `constStepAnchoredFRBSeq` at index $m + 2$. -/
@[simp, grind =] theorem constStepAnchoredFRBSeq_add_two (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ (m + 2) =
      resolvent S δBar
        (σ (m + 1) • vHat +
          (1 - σ (m + 1)) • constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ (m + 1) -
          δBar • T (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ (m + 1)) -
          (δBar * (1 - σ (m + 1))) •
            (T (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ (m + 1)) -
              T (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ m))) := by
  rfl

/-- One-step recurrence for `constStepAnchoredFRBSeq` for every $n \ge 1$. -/
theorem constStepAnchoredFRBSeq_succ_of_one_le (S : H → Set H) (T : H → H) (δBar : ℝ)
    (σ : ℕ → ℝ) (vHat w₀ w₁ : H) {n : ℕ} (hn : 1 ≤ n) :
    constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ (n + 1) =
      resolvent S δBar
        (σ n • vHat +
          (1 - σ n) • constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ n -
          δBar • T (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ n) -
          (δBar * (1 - σ n)) •
            (T (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ n) -
              T (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁ (n - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using constStepAnchoredFRBSeq_add_two S T δBar σ vHat w₀ w₁ m

end Iteration

/-! ### Boundedness and Strong Convergence -/

section ScalarHelpers

private lemma mul_coe_lt_half_of_lt_inv_two_mul {L : ℝ≥0} (hL : 0 < L) {δBar : ℝ}
    (hδ_lt : δBar < 1 / (2 * (L : ℝ))) : δBar * (L : ℝ) < 1 / 2 := by
  have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hmul := mul_lt_mul_of_pos_right hδ_lt (by positivity : 0 < 2 * (L : ℝ))
  rw [one_div_mul_cancel (by positivity : 2 * (L : ℝ) ≠ 0)] at hmul; linarith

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

end ScalarHelpers

section NormedHelpers

variable {H : Type*} [NormedAddCommGroup H]

private lemma delta_mul_norm_sub_le {T : H → H} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {δBar : ℝ} (hδ_nn : 0 ≤ δBar) (x y : H) :
    δBar * ‖T x - T y‖ ≤ (δBar * (L : ℝ)) * ‖x - y‖ := by
  have hlip : ‖T x - T y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hT_lip.dist_le_mul x y
  calc δBar * ‖T x - T y‖ ≤ δBar * ((L : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left hlip hδ_nn
    _ = (δBar * (L : ℝ)) * ‖x - y‖ := by ring

private lemma tendsto_sub_of_lipschitzWith {T : H → H} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {x y : ℕ → H} (hxy : Tendsto (fun i ↦ ‖x i - y i‖) atTop (𝓝 0)) :
    Tendsto (fun i ↦ T (x i) - T (y i)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ by simpa only [dist_eq_norm] using hT_lip.dist_le_mul (x i) (y i))
    (by simpa only [mul_zero] using hxy.const_mul (L : ℝ))

end NormedHelpers

section NormedSpaceHelpers

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma tendsto_constStep_res_zero {T : H → H} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {δBar R : ℝ} (hδ_pos : 0 < δBar) {σ : ℕ → ℝ} {vHat : H} {w : ℕ → H}
    (hw_sub_vHat : ∀ k, ‖w k - vHat‖ ≤ R) {φ : ℕ → ℕ}
    (hσφ_zero : Tendsto (fun i ↦ σ (φ i)) atTop (𝓝 0))
    (hZ1 : Tendsto (fun i ↦ ‖w (φ i + 1) - w (φ i)‖) atTop (𝓝 0))
    (hZ1_prev : Tendsto (fun i ↦ ‖w (φ i) - w (φ i - 1)‖) atTop (𝓝 0)) :
    Tendsto (fun i ↦
      δBar⁻¹ • ((σ (φ i) • vHat + (1 - σ (φ i)) • w (φ i)) - w (φ i + 1)) +
        (T (w (φ i + 1)) - T (w (φ i))) -
        (δBar / δBar * (1 - σ (φ i))) • (T (w (φ i)) - T (w (φ i - 1)))) atTop (𝓝 0) := by
  have ha_sub_w : Tendsto
      (fun i ↦ (σ (φ i) • vHat + (1 - σ (φ i)) • w (φ i)) - w (φ i + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        (by simpa only [abs_zero, zero_mul, add_zero] using (hσφ_zero.abs.mul_const R).add hZ1)
    have haw : (σ (φ i) • vHat + (1 - σ (φ i)) • w (φ i)) - w (φ i) =
        σ (φ i) • (vHat - w (φ i)) := by simp only [smul_sub, sub_smul, one_smul]; abel
    have h1 : ‖(σ (φ i) • vHat + (1 - σ (φ i)) • w (φ i)) - w (φ i + 1)‖ ≤
        ‖(σ (φ i) • vHat + (1 - σ (φ i)) • w (φ i)) - w (φ i)‖ + ‖w (φ i) - w (φ i + 1)‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le ((σ (φ i) • vHat + (1 - σ (φ i)) • w (φ i)) - w (φ i))
          (w (φ i) - w (φ i + 1))
    rw [haw, norm_smul, Real.norm_eq_abs, norm_sub_rev vHat (w (φ i)),
      norm_sub_rev (w (φ i)) (w (φ i + 1))] at h1
    linarith [mul_le_mul_of_nonneg_left (hw_sub_vHat (φ i)) (abs_nonneg (σ (φ i)))]
  have hcoef : Tendsto (fun i ↦ δBar / δBar * (1 - σ (φ i))) atTop (𝓝 1) := by
    simpa only [div_self hδ_pos.ne', sub_zero, one_mul] using
      (tendsto_const_nhds.sub hσφ_zero).const_mul (δBar / δBar)
  have ht1 : Tendsto
      (fun i ↦ δBar⁻¹ • ((σ (φ i) • vHat + (1 - σ (φ i)) • w (φ i)) - w (φ i + 1)))
      atTop (𝓝 0) := by simpa only [smul_zero] using ha_sub_w.const_smul δBar⁻¹
  have ht3 : Tendsto
      (fun i ↦ (δBar / δBar * (1 - σ (φ i))) • (T (w (φ i)) - T (w (φ i - 1)))) atTop (𝓝 0) := by
    simpa only [one_smul] using hcoef.smul (tendsto_sub_of_lipschitzWith hT_lip hZ1_prev)
  simpa only [add_zero, sub_zero] using (ht1.add (tendsto_sub_of_lipschitzWith hT_lip hZ1)).sub ht3

end NormedSpaceHelpers

section InnerProductHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def constStepLyapunov (T : H → H) (δBar : ℝ) (w : ℕ → H) (wHat : H)
    (n : ℕ) : ℝ :=
  ‖w n - wHat‖ ^ 2 + 2 * δBar * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ +
    (1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2

private lemma constStepLyapunov_lower_bound {T : H → H} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {δBar βBar : ℝ} (hδ_pos : 0 < δBar) (hr_le : δBar * (L : ℝ) ≤ 1 / 2 - βBar)
    (w : ℕ → H) (wHat : H) (n : ℕ) :
    (1 / 2 + βBar) * ‖w n - wHat‖ ^ 2 + βBar * ‖w n - w (n - 1)‖ ^ 2 ≤
      constStepLyapunov T δBar w wHat n := by
  let rBar : ℝ := δBar * (L : ℝ)
  have hr_nn : 0 ≤ rBar := mul_nonneg hδ_pos.le (NNReal.coe_nonneg L)
  have hlip := delta_mul_norm_sub_le hT_lip hδ_pos.le (w n) (w (n - 1))
  have hin : -⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ ≤
      ‖T (w n) - T (w (n - 1))‖ * ‖w n - wHat‖ := by
    rw [← inner_neg_right, neg_sub]; exact real_inner_le_norm _ _
  have hcs : -2 * δBar * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ ≤
      rBar * (‖w n - w (n - 1)‖ ^ 2 + ‖w n - wHat‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 2 * δBar)
    have h2 : 2 * (δBar * ‖T (w n) - T (w (n - 1))‖) * ‖w n - wHat‖ ≤
        2 * (rBar * ‖w n - w (n - 1)‖) * ‖w n - wHat‖ := by gcongr
    nlinarith [sq_nonneg (‖w n - w (n - 1)‖ - ‖w n - wHat‖)]
  have hdom := mul_le_mul_of_nonneg_right hr_le
    (by positivity : 0 ≤ ‖w n - w (n - 1)‖ ^ 2 + ‖w n - wHat‖ ^ 2)
  dsimp only [constStepLyapunov]; linarith

end InnerProductHelpers

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma constStepLyapunov_succ_le {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T)
    {δBar βBar : ℝ} (hδ_pos : 0 < δBar) (hr_le : δBar * (L : ℝ) ≤ 1 / 2 - βBar)
    {σ : ℕ → ℝ} (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (vHat w₀ w₁ : H) {wHat : H} (hwHat : wHat ∈ zeroSet (opAdd S (ofFun T)))
    {n : ℕ} (hn : 1 ≤ n) :
    let w := constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁
    constStepLyapunov T δBar w wHat (n + 1) +
        (1 / 2 - σ n - δBar * (L : ℝ) * (1 - σ n)) * ‖w (n + 1) - w n‖ ^ 2 +
        βBar * (1 - σ n) * ‖w n - w (n - 1)‖ ^ 2 ≤
      (1 - σ n) * constStepLyapunov T δBar w wHat n +
        σ n * (‖vHat - wHat‖ ^ 2 - ‖w (n + 1) - vHat‖ ^ 2) := by
  intro w
  have hτ : 0 ≤ 1 - σ n := sub_nonneg.mpr (hσ_lt n hn).le
  have hr_nn : 0 ≤ δBar * (L : ℝ) := mul_nonneg hδ_pos.le (NNReal.coe_nonneg L)
  have hstep := frb_one_step_norm_sq_le hS hT_mono hδ_pos.le hδ_pos hτ hr_nn hwHat
    (constStepAnchoredFRBSeq_succ_of_one_le S T δBar σ vHat w₀ w₁ hn)
    (delta_mul_norm_sub_le hT_lip hδ_pos.le (w n) (w (n - 1)))
  rw [div_self hδ_pos.ne', one_mul] at hstep
  have hcombo := norm_combo_sub_sq_sub_norm_combo_sub_sq (σ n) vHat (w n) wHat (w (n + 1))
  have hprev_sq : δBar * (L : ℝ) * (1 - σ n) * ‖w n - w (n - 1)‖ ^ 2 ≤
      ((1 - σ n) * (1 / 2) - βBar * (1 - σ n)) * ‖w n - w (n - 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  dsimp only [constStepLyapunov]; rw [Nat.add_sub_cancel]; linarith

/-- Boundedness of the constant-stepsize anchored forward-reflected-backward iterate sequence when
$S$ is maximally monotone, $T$ is monotone and $L$-Lipschitz continuous ($L > 0$) with
$\mathrm{zer}(S + T)$ nonempty, $\bar{\delta} \in (0, (2L)^{-1})$, and $\sigma_n \in (0, 1)$
converges to $0$. -/
theorem isBounded_range_constStepAnchoredFRBSeq
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T)
    (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {δBar : ℝ} (hδ_pos : 0 < δBar) (hδ_lt : δBar < 1 / (2 * (L : ℝ)))
    {σ : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (vHat w₀ w₁ : H) :
    Bornology.IsBounded (Set.range (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁)) := by
  obtain ⟨wHat, hwHat⟩ := hsol
  let w := constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁
  let rBar : ℝ := δBar * (L : ℝ)
  have hr_pos : 0 < rBar := mul_pos hδ_pos (NNReal.coe_pos.mpr hL)
  have hr_lt : rBar < 1 / 2 := mul_coe_lt_half_of_lt_inv_two_mul hL hδ_lt
  let βBar : ℝ := (1 / 2 - rBar) / 2
  have hβ_pos : 0 < βBar := by dsimp only [βBar]; linarith
  have hr_le : rBar ≤ 1 / 2 - βBar := by dsimp only [βBar]; linarith
  let t : ℕ → ℝ := constStepLyapunov T δBar w wHat
  have ht_lb := constStepLyapunov_lower_bound hT_lip hδ_pos hr_le w wHat
  have ht_nn : ∀ n, 0 ≤ t n := fun n ↦ by
    linarith [ht_lb n, (by positivity : 0 ≤ (1 / 2 + βBar) * ‖w n - wHat‖ ^ 2),
      (by positivity : 0 ≤ βBar * ‖w n - w (n - 1)‖ ^ 2)]
  have hrec_ev : ∀ᶠ n in atTop, t (n + 1) ≤ (1 - σ n) * t n + σ n * ‖vHat - wHat‖ ^ 2 + 0 := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hσ_zero).2 βBar hβ_pos] with n hn hσβ
    have hbase :=
      constStepLyapunov_succ_le hS hT_mono hT_lip hδ_pos hr_le hσ_lt vHat w₀ w₁ hwHat hn
    have hσ0 : 0 < σ n := hσ_pos n hn
    have hσ1 : 0 < 1 - σ n := sub_pos.mpr (hσ_lt n hn)
    have hcoef : 0 ≤ 1 / 2 - σ n - rBar * (1 - σ n) := by
      have : 1 / 2 - rBar = 2 * βBar := by dsimp only [βBar]; ring
      nlinarith
    have hd1 := mul_nonneg hcoef (sq_nonneg ‖w (n + 1) - w n‖)
    dsimp only [t, rBar] at hbase ⊢
    linarith [(by positivity : 0 ≤ βBar * (1 - σ n) * ‖w n - w (n - 1)‖ ^ 2),
      (by positivity : 0 ≤ σ n * ‖w (n + 1) - vHat‖ ^ 2)]
  obtain ⟨Ct, hCt⟩ := isBounded_iff_forall_norm_le.mp <|
    mainge_isBounded_range_of_eventually (Filter.Eventually.of_forall ht_nn)
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hσ_pos n hn).le)
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hσ_lt n hn).le)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) summable_zero
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) hrec_ev
  refine isBounded_iff_forall_norm_le.mpr ⟨1 + max 0 Ct / (1 / 2 + βBar) + ‖wHat‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have htn_le : t n ≤ max 0 Ct :=
    (le_abs_self (t n)).trans <| (Real.norm_eq_abs (t n) ▸ hCt (t n) (mem_range_self n)).trans
      (le_max_right 0 Ct)
  have hsq_le : ‖w n - wHat‖ ^ 2 ≤ max 0 Ct / (1 / 2 + βBar) := by
    rw [le_div_iff₀ (by positivity : 0 < 1 / 2 + βBar), mul_comm]
    linarith [ht_lb n, (by positivity : 0 ≤ βBar * ‖w n - w (n - 1)‖ ^ 2)]
  nlinarith [sq_nonneg (‖w n - wHat‖ - 1), norm_le_norm_sub_add (w n) wHat]

/-- Strong convergence of the constant-stepsize anchored forward-reflected-backward iterate
sequence to the metric projection $P_{\mathrm{zer}(S + T)}(\hat{v})$ when $S$ is maximally
monotone, $T$ is monotone and $L$-Lipschitz continuous ($L > 0$) with $\mathrm{zer}(S + T)$
nonempty, $\bar{\delta} \in (0, (2L)^{-1})$, and $\sigma_n \in (0, 1)$ satisfies $\sigma_n \to 0$
and $\sum_{n=1}^\infty \sigma_n = \infty$. -/
theorem tendsto_constStepAnchoredFRBSeq
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T)
    (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {δBar : ℝ} (hδ_pos : 0 < δBar) (hδ_lt : δBar < 1 / (2 * (L : ℝ)))
    {σ : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : H) :
    Tendsto (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁) atTop
      (𝓝 (Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat)) := by
  let w := constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁
  let wHat : H := Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat
  have hwHat := nearestPointProj_zeroSet_opAdd_mem hS hT_mono hT_lip hsol vHat
  have hw_bdd := isBounded_range_constStepAnchoredFRBSeq hS hT_mono hL hT_lip hsol hδ_pos hδ_lt
    hσ_pos hσ_lt hσ_zero vHat w₀ w₁
  obtain ⟨Cw₀, hCw₀⟩ := isBounded_iff_forall_norm_le.mp hw_bdd
  let Cw : ℝ := max 0 Cw₀
  have hCw_nn : 0 ≤ Cw := le_max_left 0 Cw₀
  have hw_norm : ∀ k, ‖w k‖ ≤ Cw :=
    fun k ↦ (hCw₀ (w k) (mem_range_self k)).trans (le_max_right _ _)
  let R : ℝ := Cw + ‖vHat‖ + ‖wHat‖
  have hR_nn : 0 ≤ R := by positivity
  have hw_sub_vHat : ∀ k, ‖w k - vHat‖ ≤ R := fun k ↦ by
    linarith [norm_sub_le (w k) vHat, hw_norm k, norm_nonneg wHat]
  have hw_sub_wHat : ∀ k, ‖w k - wHat‖ ≤ R := fun k ↦ by
    linarith [norm_sub_le (w k) wHat, hw_norm k, norm_nonneg vHat]
  have hvHat_sub_wHat : ‖vHat - wHat‖ ≤ R := by linarith [norm_sub_le vHat wHat]
  have hw_diff_le : ∀ a b, ‖w a - w b‖ ≤ 2 * R := fun a b ↦ by
    linarith [norm_sub_le (w a) (w b), hw_norm a, hw_norm b, norm_nonneg vHat, norm_nonneg wHat]
  let rBar : ℝ := δBar * (L : ℝ)
  have hr_pos : 0 < rBar := mul_pos hδ_pos (NNReal.coe_pos.mpr hL)
  have hr_lt : rBar < 1 / 2 := mul_coe_lt_half_of_lt_inv_two_mul hL hδ_lt
  let βBar : ℝ := (1 / 2 - rBar) / 2
  have hβ_pos : 0 < βBar := by dsimp only [βBar]; linarith
  have hr_le : rBar ≤ 1 / 2 - βBar := by dsimp only [βBar]; linarith
  let γBar : ℝ := βBar / 2
  have hγ_pos : 0 < γBar := half_pos hβ_pos
  let t : ℕ → ℝ := constStepLyapunov T δBar w wHat
  let h : ℕ → ℝ := fun n ↦ 2 * ⟪vHat - wHat, w (n + 1) - wHat⟫_ℝ
  have ht_lb := constStepLyapunov_lower_bound hT_lip hδ_pos hr_le w wHat
  have ht_nn : ∀ n, 0 ≤ t n := fun n ↦ by
    linarith [ht_lb n, (by positivity : 0 ≤ (1 / 2 + βBar) * ‖w n - wHat‖ ^ 2),
      (by positivity : 0 ≤ βBar * ‖w n - w (n - 1)‖ ^ 2)]
  have hdiss_ev : ∀ᶠ n in atTop,
      t (n + 1) + γBar * (‖w (n + 1) - w n‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤
        (1 - σ n) * t n + σ n * h n := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_order.mp hσ_zero).2 (min γBar (1 / 2)) (lt_min hγ_pos one_half_pos)] with n hn hσ_sm
    have hbase :=
      constStepLyapunov_succ_le hS hT_mono hT_lip hδ_pos hr_le hσ_lt vHat w₀ w₁ hwHat hn
    have hσ0 : 0 < σ n := hσ_pos n hn
    have hσ_lt_γ : σ n < γBar := hσ_sm.trans_le (min_le_left _ _)
    have hσ_lt_half : σ n < 1 / 2 := hσ_sm.trans_le (min_le_right _ _)
    have hpol : ‖vHat - wHat‖ ^ 2 - ‖w (n + 1) - vHat‖ ^ 2 ≤ h n := by
      have hexp := norm_sub_sq_real (w (n + 1) - wHat) (vHat - wHat)
      rw [sub_sub_sub_cancel_right, real_inner_comm] at hexp
      dsimp only [h]; linarith [sq_nonneg ‖w (n + 1) - wHat‖]
    have hσ_pol := mul_le_mul_of_nonneg_left hpol hσ0.le
    have hc1 : γBar ≤ 1 / 2 - σ n - rBar * (1 - σ n) := by
      have : 1 / 2 - rBar = 4 * γBar := by dsimp only [γBar, βBar]; ring
      nlinarith
    have hd1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖w (n + 1) - w n‖)
    have hd2 := mul_le_mul_of_nonneg_right
      (by dsimp only [γBar]; nlinarith : γBar ≤ βBar * (1 - σ n)) (sq_nonneg ‖w n - w (n - 1)‖)
    dsimp only [t, rBar] at hbase ⊢; linarith
  have hrec_ev : ∀ᶠ n in atTop, t (n + 1) ≤ (1 - σ n) * t n + σ n * h n :=
    hdiss_ev.mono fun n hn ↦ by
      linarith [(by positivity : 0 ≤ γBar * (‖w (n + 1) - w n‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2))]
  have hrange_div : Tendsto (fun N ↦ ∑ n ∈ range N, σ n) atTop atTop := by
    refine (tendsto_atTop_add_const_left atTop (σ 0)
      (hσ_div.comp (tendsto_sub_atTop_nat 1))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hIcc : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    dsimp only [Function.comp_def]; rw [hIcc, ← sum_range_add_sum_Ico σ hN, sum_range_one]
  have hht_bd : ∀ n, |h n - t n| ≤ 7 * R ^ 2 := fun n ↦ by
    have hh_abs : |h n| ≤ 2 * R ^ 2 := by
      dsimp only [h]; rw [abs_mul, abs_of_pos zero_lt_two]
      linarith [(abs_real_inner_le_norm (vHat - wHat) (w (n + 1) - wHat)).trans
        (mul_le_mul hvHat_sub_wHat (hw_sub_wHat (n + 1)) (norm_nonneg _) hR_nn)]
    have ht_le : t n ≤ 5 * R ^ 2 := by
      have hw_sq := pow_le_pow_left₀ (norm_nonneg _) (hw_sub_wHat n) 2
      have hd_sq := pow_le_pow_left₀ (norm_nonneg _) (hw_diff_le n (n - 1)) 2
      have hlip := delta_mul_norm_sub_le hT_lip hδ_pos.le (w n) (w (n - 1))
      have hcs : ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ ≤
          ‖T (w n) - T (w (n - 1))‖ * ‖w n - wHat‖ := by
        simpa only [norm_sub_rev wHat (w n)] using
          real_inner_le_norm (T (w n) - T (w (n - 1))) (wHat - w n)
      have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * δBar)
      have h2 := mul_le_mul_of_nonneg_right hlip (norm_nonneg (w n - wHat))
      have hprod := mul_le_mul (hw_diff_le n (n - 1)) (hw_sub_wHat n) (norm_nonneg _)
        (by positivity : 0 ≤ 2 * R)
      dsimp only [t, constStepLyapunov]; nlinarith
    exact (abs_sub (h n) (t n)).trans <| by rw [abs_of_nonneg (ht_nn n)]; linarith
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop →
      limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal) := by
    intro φ hφ hli
    have hσφ_zero : Tendsto (fun i ↦ σ (φ i)) atTop (𝓝 0) := hσ_zero.comp hφ.tendsto_atTop
    have hσht_zero : Tendsto (fun i ↦ σ (φ i) * (h (φ i) - t (φ i))) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun i ↦ |σ (φ i)| * (7 * R ^ 2))
        (fun i ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hht_bd (φ i)) (abs_nonneg _))
        (by simpa only [abs_zero, zero_mul] using hσφ_zero.abs.mul_const (7 * R ^ 2))
    have hsum_sq_zero : Tendsto
        (fun i ↦ ‖w (φ i + 1) - w (φ i)‖ ^ 2 + ‖w (φ i) - w (φ i - 1)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun c hc ↦ Filter.Eventually.of_forall fun _ ↦
        hc.trans_le (by positivity), fun ε hε ↦ ?_⟩
      have hlt : (((-(γBar * ε / 2)) : ℝ) : EReal) <
          liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop :=
        (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr (by positivity))).trans_le hli
      filter_upwards [hφ.tendsto_atTop.eventually hdiss_ev,
        (eventually_lt_of_lt_liminf hlt).mono fun _ hi ↦ EReal.coe_lt_coe_iff.mp hi,
        (tendsto_order.mp hσht_zero).2 (γBar * ε / 2) (by positivity)] with i hdiss hgt hpert
      exact lt_of_mul_lt_mul_left (by linarith :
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
        (fun hn ↦ frb_step_mem_opAdd hS hδ_pos
          (constStepAnchoredFRBSeq_succ_of_one_le S T δBar σ vHat w₀ w₁ hn))
        hφ (tendsto_constStep_res_zero hT_lip hδ_pos hw_sub_vHat hσφ_zero hZ1 hZ1_prev) hε
  have ht_zero : Tendsto t atTop (𝓝 0) :=
    saejung_yotkaew_tendsto_zero_of_eventually (Filter.Eventually.of_forall ht_nn)
      ((eventually_ge_atTop 1).mono hσ_pos) ((eventually_ge_atTop 1).mono hσ_lt)
      hrange_div hrec_ev hsub
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) <|
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (by simpa only [zero_div] using ht_zero.div_const (1 / 2 + βBar))
  rw [le_div_iff₀ (by positivity : 0 < 1 / 2 + βBar), mul_comm]
  linarith [ht_lb n, (by positivity : 0 ≤ βBar * ‖w n - w (n - 1)‖ ^ 2)]

end Convergence

/-! ### Sharpness of the Anchoring Conditions -/

section AnchoringSharpness

private lemma isMaximalMonotone_const_singleton_zero :
    IsMaximalMonotone (fun _ : ℝ ↦ ({0} : Set ℝ)) :=
  (funext fun x ↦ (ofFun_def (0 : ℝ → ℝ) x).symm) ▸ isMaximalMonotone_zero

private lemma resolvent_const_singleton_zero {δBar : ℝ} (hδ : 0 < δBar) (y : ℝ) :
    resolvent (fun _ : ℝ ↦ ({0} : Set ℝ)) δBar y = y :=
  ((isMaximalMonotone_const_singleton_zero.eq_resolvent_iff_mem hδ).mpr
    (by simp only [sub_self, smul_zero, mem_singleton_iff])).symm

/-- Necessity of $\sigma_n \to 0$ for strong convergence of `constStepAnchoredFRBSeq`: on
$\mathbb{R}$ with $S(x) = \{0\}$, $T = \mathrm{id}$, $L = 1$, $\bar{\delta} = 1/4$,
$\sigma_n = 1/2$, $\hat{v} = 1$, and $w_0 = w_1 = 0$, $S$ is maximally monotone, $T$ is monotone
and $1$-Lipschitz with $\mathrm{zer}(S + T)$ nonempty, $\bar{\delta} \in (0, (2L)^{-1})$, and
$\sigma_n \in (0, 1)$ satisfies $\sum_{n=1}^\infty \sigma_n = \infty$, yet $(w_n)$ does not
converge to $P_{\mathrm{zer}(S + T)}(\hat{v})$. -/
theorem constStepAnchoredFRBSeq_not_tendsto_without_sigma_zero :
    let S : ℝ → Set ℝ := fun _ ↦ {0}
    let T : ℝ → ℝ := id
    let L : ℝ≥0 := 1
    let δBar : ℝ := 1 / 4
    let σ : ℕ → ℝ := fun _ ↦ 1 / 2
    let vHat : ℝ := 1
    let w₀ : ℝ := 0
    let w₁ : ℝ := 0
    IsMaximalMonotone S ∧
      (IsMonotoneOperator T ∧ (0 : ℝ≥0) < L ∧ LipschitzWith L T) ∧
      (zeroSet (opAdd S (ofFun T))).Nonempty ∧
      (0 < δBar ∧ δBar < 1 / (2 * (L : ℝ))) ∧
      ((∀ n ≥ 1, 0 < σ n ∧ σ n < 1) ∧
        Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop) ∧
      ¬ Tendsto (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁) atTop
        (𝓝 (Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat)) := by
  intro S T L δBar σ vHat w₀ w₁
  have hS : IsMaximalMonotone S := isMaximalMonotone_const_singleton_zero
  have hT_mono : IsMonotoneOperator T :=
    isMonotoneOperator_iff.mpr fun x y ↦ by
      dsimp only [T, id]; rw [real_inner_self_eq_norm_sq]; positivity
  have hT_lip : LipschitzWith L T := LipschitzWith.id
  have hzero_eq : zeroSet (opAdd S (ofFun T)) = {0} := by
    ext x; dsimp only [S, T]
    simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_singleton_iff, mem_ofFun_iff, id_eq,
      exists_eq_left, zero_add]
  have hsol : (zeroSet (opAdd S (ofFun T))).Nonempty := hzero_eq ▸ singleton_nonempty 0
  have hδ_pos : 0 < δBar := by dsimp only [δBar]; norm_num
  have hdiv : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (2 * B))
    refine eventually_atTop.mpr ⟨M, fun N hN ↦ ?_⟩
    have hsum : ∑ n ∈ Finset.Icc 1 N, σ n = (N : ℝ) / 2 := by
      dsimp only [σ]
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    have hMN : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have h2B : 2 * B < (M : ℝ) := (le_max_right 0 (2 * B)).trans_lt hM
    linarith
  refine ⟨hS, ⟨hT_mono, zero_lt_one, hT_lip⟩, hsol, ⟨hδ_pos, by dsimp only [δBar, L]; norm_num⟩,
    ⟨fun _ _ ↦ by dsimp only [σ]; norm_num, hdiv⟩, fun hw_lim ↦ ?_⟩
  let w := constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁
  have hproj : Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat = 0 :=
    mem_singleton_iff.mp <|
      hzero_eq.subset (nearestPointProj_zeroSet_opAdd_mem hS hT_mono hT_lip hsol vHat)
  have hw_rec : ∀ m : ℕ, w (m + 2) = 1 / 2 + (1 / 8) * w (m + 1) + (1 / 8) * w m := fun m ↦ by
    dsimp only [w]
    rw [constStepAnchoredFRBSeq_add_two, resolvent_const_singleton_zero hδ_pos]
    dsimp only [σ, vHat, δBar, T, id]
    simp only [smul_eq_mul]; ring
  have hw_nn : ∀ n : ℕ, 0 ≤ w n ∧ 0 ≤ w (n + 1) := by
    intro n; induction n with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ m ih => exact ⟨ih.2, by linarith [hw_rec m, ih.1, ih.2]⟩
  have hw_ge : ∀ m : ℕ, 1 / 2 ≤ w (m + 2) := fun m ↦ by
    linarith [hw_rec m, (hw_nn m).1, (hw_nn m).2]
  have hw0 : Tendsto (fun m ↦ w (m + 2)) atTop (𝓝 0) :=
    (hproj ▸ hw_lim).comp (tendsto_add_atTop_nat 2)
  linarith [ge_of_tendsto hw0 (Filter.Eventually.of_forall hw_ge)]

/-- Necessity of $\sum_{n=1}^\infty \sigma_n = \infty$ for strong convergence of
`constStepAnchoredFRBSeq`: on $\mathbb{R}$ with $S(x) = \{0\}$, $T = 0$, $L = 1$,
$\bar{\delta} = 1/4$, $\sigma_n = (1/2)^{n+1}$, $\hat{v} = 1$, and $w_0 = w_1 = 0$, $S$ is
maximally monotone, $T$ is monotone and $1$-Lipschitz with $\mathrm{zer}(S + T)$ nonempty,
$\bar{\delta} \in (0, (2L)^{-1})$, and $\sigma_n \in (0, 1)$ satisfies $\sigma_n \to 0$, yet
$(w_n)$ does not converge to $P_{\mathrm{zer}(S + T)}(\hat{v})$. -/
theorem constStepAnchoredFRBSeq_not_tendsto_without_sigma_div :
    let S : ℝ → Set ℝ := fun _ ↦ {0}
    let T : ℝ → ℝ := fun _ ↦ 0
    let L : ℝ≥0 := 1
    let δBar : ℝ := 1 / 4
    let σ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    let vHat : ℝ := 1
    let w₀ : ℝ := 0
    let w₁ : ℝ := 0
    IsMaximalMonotone S ∧
      (IsMonotoneOperator T ∧ (0 : ℝ≥0) < L ∧ LipschitzWith L T) ∧
      (zeroSet (opAdd S (ofFun T))).Nonempty ∧
      (0 < δBar ∧ δBar < 1 / (2 * (L : ℝ))) ∧
      ((∀ n ≥ 1, 0 < σ n ∧ σ n < 1) ∧ Tendsto σ atTop (𝓝 0)) ∧
      ¬ Tendsto (constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁) atTop
        (𝓝 (Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat)) := by
  intro S T L δBar σ vHat w₀ w₁
  have hS : IsMaximalMonotone S := isMaximalMonotone_const_singleton_zero
  have hT_mono : IsMonotoneOperator T :=
    isMonotoneOperator_iff.mpr fun _ _ ↦ by
      dsimp only [T]; simp only [sub_self, inner_zero_left, le_rfl]
  have hT_lip : LipschitzWith L T := (LipschitzWith.const 0).weaken zero_le_one
  have hv_mem : vHat ∈ zeroSet (opAdd S (ofFun T)) :=
    mem_zeroSet_iff.mpr ⟨0, rfl, 0, rfl, add_zero 0⟩
  have hsol : (zeroSet (opAdd S (ofFun T))).Nonempty := ⟨vHat, hv_mem⟩
  have hδ_pos : 0 < δBar := by dsimp only [δBar]; norm_num
  have hσ_bounds : ∀ n ≥ 1, 0 < σ n ∧ σ n < 1 := fun n _ ↦
    ⟨by dsimp only [σ]; positivity,
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)⟩
  have hσ_zero : Tendsto σ atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine ⟨hS, ⟨hT_mono, zero_lt_one, hT_lip⟩, hsol, ⟨hδ_pos, by dsimp only [δBar, L]; norm_num⟩,
    ⟨hσ_bounds, hσ_zero⟩, fun hw_lim ↦ ?_⟩
  let w := constStepAnchoredFRBSeq S T δBar σ vHat w₀ w₁
  have hproj : Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat = 1 := by
    let p := Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat
    have hvi := inner_sub_nearestPointProj_zeroSet_opAdd_nonpos hS hT_mono hT_lip hsol vHat hv_mem
    rw [real_inner_self_eq_norm_sq] at hvi
    have h0 : vHat - p = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (vHat - p)])
    linarith [sub_eq_zero.mp h0, show vHat = 1 from rfl]
  have hw_rec : ∀ m : ℕ,
      w (m + 2) = (1 / 2 : ℝ) ^ (m + 2) + (1 - (1 / 2 : ℝ) ^ (m + 2)) * w (m + 1) := fun m ↦ by
    dsimp only [w]
    rw [constStepAnchoredFRBSeq_add_two, resolvent_const_singleton_zero hδ_pos]
    dsimp only [σ, vHat, δBar, T]
    simp only [smul_eq_mul]; ring
  have hw_bd : ∀ m : ℕ, 0 ≤ w (m + 1) ∧ w (m + 1) ≤ 1 / 2 - (1 / 2 : ℝ) ^ (m + 1) := by
    intro m; induction m with
    | zero =>
      dsimp only [w, w₁]
      rw [constStepAnchoredFRBSeq_one]
      norm_num
    | succ k ih =>
      let p : ℝ := (1 / 2 : ℝ) ^ (k + 2)
      have hp_nn : 0 ≤ p := by dsimp only [p]; positivity
      have hp_le : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hp_prev : (1 / 2 : ℝ) ^ (k + 1) = 2 * p := by dsimp only [p]; ring
      have hrec : w (k + 2) = p + (1 - p) * w (k + 1) := hw_rec k
      exact ⟨by nlinarith [ih.1], by nlinarith [ih.1, ih.2]⟩
  have hw_le : ∀ m : ℕ, w (m + 1) ≤ 1 / 2 := fun m ↦ by
    linarith [(hw_bd m).2, (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1))]
  have hw1 : Tendsto (fun m ↦ w (m + 1)) atTop (𝓝 1) :=
    (hproj ▸ hw_lim).comp (tendsto_add_atTop_nat 1)
  linarith [le_of_tendsto hw1 (Filter.Eventually.of_forall hw_le)]

end AnchoringSharpness

end Papers.arxiv_2208_06871
