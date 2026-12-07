module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Izuchukwu, Simeon Reich, Yekini
   Shehu, Adeolu Taiwo, "Strong Convergence of Forward–Reflected–Backward Splitting Methods for
   Solving Monotone Inclusions with Applications to Image Restoration and Optimal Control",
   arXiv:2208.06871v1, https://arxiv.org/abs/2208.06871, DOI:
   https://doi.org/10.1007/s10915-023-02132-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06871.AdaptiveStep

import PaperLib.Optimization.FirstOrder.SubsequenceRecurrence
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Self-Adaptive Anchored Forward-Reflected-Backward Splitting

Self-adaptive forward-reflected-anchored-backward splitting method, step-size positivity and
convergence, iterate boundedness, strong convergence to $P_{\mathrm{zer}(S + T)}(\hat{v})$ on
general real Hilbert spaces, and the forward-backward stopping-criterion characterization under
standard Lean axioms in Izuchukwu, Reich, Shehu, and Taiwo (`arXiv:2208.06871v1`,
`IRST.tex`):

1. **Self-adaptive anchored FRB state, iterate sequence, and step-size sequence**:
   `anchoredFRBState`, `anchoredFRBSeq`, and `anchoredFRBStep`, with definitional and `@[simp]`
   recurrence equations at $0$, $1$, $m + 2$, and $n + 1$ ($n \ge 1$).
2. **Step-size positivity and convergence**:
   strict positivity $\delta_n > 0$ (`anchoredFRBStep_pos`), convergence to
   $\bar{\delta} \in [\min\{\bar{r} L^{-1}, \delta_1\}, \delta_1 + \sum_{n=1}^\infty c_n]$
   (`exists_tendsto_anchoredFRBStep`), and $\delta_{n-1} / \delta_n \to 1$
   (`tendsto_div_anchoredFRBStep_one`).
3. **Boundedness and strong convergence on general real Hilbert spaces**:
   iterate boundedness under $\sigma_n \to 0$ (`isBounded_range_anchoredFRBSeq`,
   `isBounded_range_anchoredFRBSeq_of_mem_Ioo`) and strong convergence to
   $P_{\mathrm{zer}(S + T)}(\hat{v})$ under $\sum_{n=1}^\infty \sigma_n = \infty$
   (`tendsto_anchoredFRBSeq`, `tendsto_anchoredFRBSeq_of_mem_Ioo`).
4. **Forward-backward stopping-criterion characterization**:
   $\frac{1}{2} \|w - J_{\bar{\delta}}^S(w - \bar{\delta} T w)\|^2 = 0 \iff w \in
   \mathrm{zer}(S + T)$ (`half_norm_sub_resolvent_forward_sq_eq_zero_iff`,
   `half_norm_sub_resolvent_one_forward_sq_eq_zero_iff`).

## Main declarations

- Iteration & step sizes: `Papers.arxiv_2208_06871.anchoredFRBState`,
  `Papers.arxiv_2208_06871.anchoredFRBState_def`,
  `Papers.arxiv_2208_06871.anchoredFRBState_zero`,
  `Papers.arxiv_2208_06871.anchoredFRBState_succ`, `Papers.arxiv_2208_06871.anchoredFRBSeq`,
  `Papers.arxiv_2208_06871.anchoredFRBSeq_def`, `Papers.arxiv_2208_06871.anchoredFRBSeq_zero`,
  `Papers.arxiv_2208_06871.anchoredFRBSeq_one`,
  `Papers.arxiv_2208_06871.anchoredFRBSeq_add_two`,
  `Papers.arxiv_2208_06871.anchoredFRBSeq_succ_of_one_le`,
  `Papers.arxiv_2208_06871.anchoredFRBStep`, `Papers.arxiv_2208_06871.anchoredFRBStep_def`,
  `Papers.arxiv_2208_06871.anchoredFRBStep_zero`,
  `Papers.arxiv_2208_06871.anchoredFRBStep_one`,
  `Papers.arxiv_2208_06871.anchoredFRBStep_add_two`,
  `Papers.arxiv_2208_06871.anchoredFRBStep_succ_of_one_le`,
  `Papers.arxiv_2208_06871.anchoredFRBStep_pos`,
  `Papers.arxiv_2208_06871.exists_tendsto_anchoredFRBStep`,
  `Papers.arxiv_2208_06871.tendsto_div_anchoredFRBStep_one`.
- Boundedness, strong convergence & stopping criterion:
  `Papers.arxiv_2208_06871.isBounded_range_anchoredFRBSeq`,
  `Papers.arxiv_2208_06871.tendsto_anchoredFRBSeq`,
  `Papers.arxiv_2208_06871.isBounded_range_anchoredFRBSeq_of_mem_Ioo`,
  `Papers.arxiv_2208_06871.tendsto_anchoredFRBSeq_of_mem_Ioo`,
  `Papers.arxiv_2208_06871.half_norm_sub_resolvent_forward_sq_eq_zero_iff`,
  `Papers.arxiv_2208_06871.half_norm_sub_resolvent_one_forward_sq_eq_zero_iff`.

## Source correspondence

Anchored to `IRST.tex` (`arXiv:2208.06871v1`):
- Algorithm 3.2 and Eqs. (3.1)-(3.2) (`IRST.tex:199-212`): `anchoredFRBState`,
  `anchoredFRBState_def`, `anchoredFRBState_zero`, `anchoredFRBState_succ`, `anchoredFRBSeq`,
  `anchoredFRBSeq_def`, `anchoredFRBSeq_zero`, `anchoredFRBSeq_one`, `anchoredFRBSeq_add_two`,
  `anchoredFRBSeq_succ_of_one_le`, `anchoredFRBStep`, `anchoredFRBStep_def`,
  `anchoredFRBStep_zero`, `anchoredFRBStep_one`, `anchoredFRBStep_add_two`,
  `anchoredFRBStep_succ_of_one_le`.
- Remark 3.3 (`IRST.tex:218-221`): `anchoredFRBStep_pos`, `exists_tendsto_anchoredFRBStep`,
  `tendsto_div_anchoredFRBStep_one`.
- Assumption 3.1 and Lemma 3.4 (`IRST.tex:187-194, 227-302`): `isBounded_range_anchoredFRBSeq`,
  `isBounded_range_anchoredFRBSeq_of_mem_Ioo`.
- Theorem 3.5 (`IRST.tex:306-384`): `tendsto_anchoredFRBSeq`, `tendsto_anchoredFRBSeq_of_mem_Ioo`.
- Section 6 stopping criterion (`IRST.tex:890, 935, 1015`):
  `half_norm_sub_resolvent_forward_sq_eq_zero_iff`,
  `half_norm_sub_resolvent_one_forward_sq_eq_zero_iff`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2208_06871

open Filter Finset MonotoneOperator Optimization Set Topology
open scoped InnerProductSpace NNReal

/-! ### Self-Adaptive Anchored FRB Splitting Iteration and Step-Size Convergence -/

section Iteration

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Coupled two-step state sequence $(w_n, w_{n+1}, \delta_n, \delta_{n+1})$ for the self-adaptive
anchored forward-reflected-backward splitting method with parameter $\bar{r}$, initial step sizes
$\delta_0, \delta_1 \in \mathbb{R}$, anchoring weights $\sigma : \mathbb{N} \to \mathbb{R}$,
step-size perturbations $c : \mathbb{N} \to \mathbb{R}$, anchor $\hat{v} \in H$, and initial points
$w_0, w_1 \in H$. -/
noncomputable def anchoredFRBState (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) : ℕ → H × H × ℝ × ℝ
  | 0 => (w₀, w₁, δ₀, δ₁)
  | m + 1 =>
    let (wPrev, wCurr, δPrev, δCurr) := anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ m
    let wNext := resolvent S δCurr
      (σ (m + 1) • vHat + (1 - σ (m + 1)) • wCurr - δCurr • T wCurr -
        (δPrev * (1 - σ (m + 1))) • (T wCurr - T wPrev))
    let δNext := adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1))
    (wCurr, wNext, δCurr, δNext)

/-- Stepwise definitional equation for `anchoredFRBState`. -/
theorem anchoredFRBState_def (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    ∀ n : ℕ, anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n =
      match n with
      | 0 => (w₀, w₁, δ₀, δ₁)
      | m + 1 =>
        let (wPrev, wCurr, δPrev, δCurr) := anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ m
        let wNext := resolvent S δCurr
          (σ (m + 1) • vHat + (1 - σ (m + 1)) • wCurr - δCurr • T wCurr -
            (δPrev * (1 - σ (m + 1))) • (T wCurr - T wPrev))
        let δNext := adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1))
        (wCurr, wNext, δCurr, δNext)
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Initial state of `anchoredFRBState` at index $0$. -/
@[simp, grind =] theorem anchoredFRBState_zero (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ 0 = (w₀, w₁, δ₀, δ₁) := by rfl

/-- Successor state transition of `anchoredFRBState` at index $m + 1$. -/
@[simp, grind =] theorem anchoredFRBState_succ (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1) =
      let (wPrev, wCurr, δPrev, δCurr) := anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ m
      let wNext := resolvent S δCurr
        (σ (m + 1) • vHat + (1 - σ (m + 1)) • wCurr - δCurr • T wCurr -
          (δPrev * (1 - σ (m + 1))) • (T wCurr - T wPrev))
      let δNext := adaptiveFRBStepUpdate T rBar wCurr wNext δCurr (c (m + 1))
      (wCurr, wNext, δCurr, δNext) := by rfl

/-- Iterate sequence $(w_n)_{n \in \mathbb{N}}$ of the self-adaptive anchored
forward-reflected-backward splitting method: $w_0$ at $0$, $w_1$ at $1$, and
$w_{n+1} = J_{\delta_n}^S\bigl(\sigma_n \hat{v} + (1 - \sigma_n) w_n - \delta_n T w_n -
\delta_{n-1}(1 - \sigma_n)(T w_n - T w_{n-1})\bigr)$ for $n \ge 1$. -/
noncomputable def anchoredFRBSeq (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) : H :=
  (anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n).1

/-- Definitional unfolding of `anchoredFRBSeq`. -/
theorem anchoredFRBSeq_def (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) :
    anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n =
      (anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n).1 := by rfl

/-- Self-adaptive step-size sequence $(\delta_n)_{n \in \mathbb{N}}$ coupled to `anchoredFRBSeq`,
with $\delta_0$ at $0$, $\delta_1$ at $1$, and
$\delta_{n+1} = \mathrm{adaptiveFRBStepUpdate}(T, \bar{r}, w_n, w_{n+1}, \delta_n, c_n)$ for
$n \ge 1$. -/
noncomputable def anchoredFRBStep (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) : ℝ :=
  (anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n).2.2.1

/-- Definitional unfolding of `anchoredFRBStep`. -/
theorem anchoredFRBStep_def (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) :
    anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n =
      (anchoredFRBState S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n).2.2.1 := by rfl

/-- Initial iterate $w_0$ of `anchoredFRBSeq`. -/
@[simp, grind =] theorem anchoredFRBSeq_zero (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ 0 = w₀ := by rfl

/-- Second initial iterate $w_1$ of `anchoredFRBSeq`. -/
@[simp, grind =] theorem anchoredFRBSeq_one (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ 1 = w₁ := by rfl

/-- Two-step recurrence equation for `anchoredFRBSeq` at index $m + 2$. -/
@[simp, grind =] theorem anchoredFRBSeq_add_two (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 2) =
      resolvent S (anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1))
        (σ (m + 1) • vHat +
          (1 - σ (m + 1)) • anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1) -
          anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1) •
            T (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1)) -
          (anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ m * (1 - σ (m + 1))) •
            (T (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1)) -
              T (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ m))) := by rfl

/-- One-step recurrence for `anchoredFRBSeq` for every $n \ge 1$. -/
theorem anchoredFRBSeq_succ_of_one_le (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) {n : ℕ} (hn : 1 ≤ n) :
    anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1) =
      resolvent S (anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n)
        (σ n • vHat +
          (1 - σ n) • anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n -
          anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n •
            T (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n) -
          (anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n - 1) * (1 - σ n)) •
            (T (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n) -
              T (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using anchoredFRBSeq_add_two S T rBar δ₀ δ₁ σ c vHat w₀ w₁ m

/-- Initial step size $\delta_0$ of `anchoredFRBStep`. -/
@[simp, grind =] theorem anchoredFRBStep_zero (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ 0 = δ₀ := by rfl

/-- Second initial step size $\delta_1$ of `anchoredFRBStep`. -/
@[simp, grind =] theorem anchoredFRBStep_one (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ 1 = δ₁ := by rfl

/-- Two-step recurrence equation for `anchoredFRBStep` at index $m + 2$. -/
@[simp, grind =] theorem anchoredFRBStep_add_two (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) (m : ℕ) :
    anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 2) =
      adaptiveFRBStepUpdate T rBar (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1))
        (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 2))
        (anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (m + 1)) (c (m + 1)) := by rfl

/-- One-step recurrence for `anchoredFRBStep` for every $n \ge 1$. -/
theorem anchoredFRBStep_succ_of_one_le (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) {n : ℕ} (hn : 1 ≤ n) :
    anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1) =
      adaptiveFRBStepUpdate T rBar (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n)
        (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1))
        (anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n) (c n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact anchoredFRBStep_add_two S T rBar δ₀ δ₁ σ c vHat w₀ w₁ m

private lemma anchoredFRBStep_rec (S : H → Set H) (T : H → H) (rBar δ₀ δ₁ : ℝ)
    (σ c : ℕ → ℝ) (vHat w₀ w₁ : H) :
    ∀ n ≥ 1, anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1) =
      adaptiveFRBStepUpdate T rBar (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n)
        (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n + 1))
        (anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n) (c n) :=
  fun n hn ↦ anchoredFRBStep_succ_of_one_le S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n := n) hn

/-- Strict positivity $\delta_n > 0$ for all $n \in \mathbb{N}$ of the self-adaptive step-size
sequence `anchoredFRBStep` when $\delta_0 > 0$, $\delta_1 > 0$, $\bar{r} > 0$, $T$ is
$L$-Lipschitz continuous with $L > 0$, and $c_n \ge 0$ for all $n \ge 1$. -/
theorem anchoredFRBStep_pos {T : H → H} {rBar δ₀ δ₁ : ℝ} {L : ℝ≥0} {c : ℕ → ℝ}
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n)
    (S : H → Set H) (σ : ℕ → ℝ) (vHat w₀ w₁ : H) (n : ℕ) :
    0 < anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n :=
  adaptiveFRBStep_pos (anchoredFRBStep_zero S T rBar δ₀ δ₁ σ c vHat w₀ w₁)
    (anchoredFRBStep_one S T rBar δ₀ δ₁ σ c vHat w₀ w₁)
    (anchoredFRBStep_rec S T rBar δ₀ δ₁ σ c vHat w₀ w₁) hδ₀ hδ₁ hrBar hL hT_lip hc_nonneg n

/-- Convergence of the self-adaptive step-size sequence `anchoredFRBStep` to a positive limit
$\bar{\delta} \in [\min\{\bar{r} L^{-1}, \delta_1\},\, \delta_1 + \sum_{k=0}^\infty c_{k+1}]$ when
$\delta_1 > 0$, $\bar{r} > 0$, $T$ is $L$-Lipschitz continuous with $L > 0$, $c_n \ge 0$ for
$n \ge 1$, and $(c_{k+1})_{k \in \mathbb{N}}$ is summable. -/
theorem exists_tendsto_anchoredFRBStep {T : H → H} {rBar δ₁ : ℝ} {L : ℝ≥0} {c : ℕ → ℝ}
    (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (S : H → Set H) (δ₀ : ℝ) (σ : ℕ → ℝ) (vHat w₀ w₁ : H) :
    ∃ δBar ∈ Set.Icc (min (rBar * (L : ℝ)⁻¹) δ₁) (δ₁ + ∑' k : ℕ, c (k + 1)),
      Tendsto (anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop (𝓝 δBar) :=
  exists_tendsto_adaptiveFRBStep (anchoredFRBStep_one S T rBar δ₀ δ₁ σ c vHat w₀ w₁)
    (anchoredFRBStep_rec S T rBar δ₀ δ₁ σ c vHat w₀ w₁) hδ₁ hrBar hL hT_lip hc_nonneg hc_sum

/-- Ratio convergence $\delta_{n-1} / \delta_n \to 1$ as $n \to \infty$ for the self-adaptive
step-size sequence `anchoredFRBStep` under $\delta_1 > 0$, $\bar{r} > 0$, $L$-Lipschitz $T$ with
$L > 0$, and nonnegative summable $(c_{k+1})_{k \in \mathbb{N}}$. -/
theorem tendsto_div_anchoredFRBStep_one {T : H → H} {rBar δ₁ : ℝ} {L : ℝ≥0} {c : ℕ → ℝ}
    (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (S : H → Set H) (δ₀ : ℝ) (σ : ℕ → ℝ) (vHat w₀ w₁ : H) :
    Tendsto (fun n ↦ anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n - 1) /
      anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n) atTop (𝓝 1) :=
  tendsto_div_adaptiveFRBStep_one (anchoredFRBStep_one S T rBar δ₀ δ₁ σ c vHat w₀ w₁)
    (anchoredFRBStep_rec S T rBar δ₀ δ₁ σ c vHat w₀ w₁) hδ₁ hrBar hL hT_lip hc_nonneg hc_sum

end Iteration

/-! ### Boundedness and Strong Convergence on General Real Hilbert Spaces -/

section Helpers

private lemma exists_beta_of_mem_Ioo_half {rBar : ℝ} (hr : rBar ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ βBar ∈ Set.Ioo (0 : ℝ) (1 / 4), rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2) := by
  let βBar : ℝ := min (rBar / 2) ((1 - 2 * rBar) / 4)
  have hr_pos : 0 < rBar := hr.1
  have hr_lt : rBar < 1 / 2 := hr.2
  have hβ_pos : 0 < βBar := lt_min (by linarith) (by linarith)
  exact ⟨βBar, ⟨hβ_pos, by linarith [min_le_right (rBar / 2) ((1 - 2 * rBar) / 4)]⟩,
    ⟨by linarith [min_le_left (rBar / 2) ((1 - 2 * rBar) / 4)],
      by linarith [min_le_right (rBar / 2) ((1 - 2 * rBar) / 4)]⟩⟩

private lemma eventually_ratio_and_dissipation {δ σ : ℕ → ℝ} {βBar rBar : ℝ}
    (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hdiv : Tendsto (fun n ↦ δ (n - 1) / δ n) atTop (𝓝 1))
    (hσ_zero : Tendsto σ atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (δ (n - 1) / δ n) * rBar ≤ 1 / 2 - βBar) ∧
      (∀ᶠ n in atTop, βBar < 1 / 2 - σ n - (δ (n - 1) / δ n) * rBar * (1 - σ n)) := by
  have hr_lt : rBar < 1 / 2 - βBar := by linarith [hr.2]
  have hrat_lim : Tendsto (fun n ↦ (δ (n - 1) / δ n) * rBar) atTop (𝓝 rBar) := by
    simpa only [one_mul] using hdiv.mul_const rBar
  have h1 : Tendsto (fun n ↦ 1 / 2 - σ n) atTop (𝓝 (1 / 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hσ_zero
  have h2 : Tendsto (fun n ↦ (δ (n - 1) / δ n) * rBar * (1 - σ n)) atTop (𝓝 rBar) := by
    simpa only [sub_zero, mul_one] using
      hrat_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hσ_zero)
  exact ⟨((tendsto_order.mp hrat_lim).2 (1 / 2 - βBar) hr_lt).mono fun _ hn ↦ hn.le,
    (tendsto_order.mp (h1.sub h2)).1 βBar (by linarith)⟩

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

private lemma tendsto_anchored_res_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : H → H} {L : ℝ≥0} (hT_lip : LipschitzWith L T)
    {δBar R : ℝ} (hδBar_pos : 0 < δBar) {δ σ : ℕ → ℝ} {vHat : H} {w : ℕ → H}
    (hw_sub_vHat : ∀ k, ‖w k - vHat‖ ≤ R) {φ : ℕ → ℕ}
    (hδφ_lim : Tendsto (fun i ↦ δ (φ i)) atTop (𝓝 δBar))
    (hdivφ_one : Tendsto (fun i ↦ δ (φ i - 1) / δ (φ i)) atTop (𝓝 1))
    (hσφ_zero : Tendsto (fun i ↦ σ (φ i)) atTop (𝓝 0))
    (hZ1 : Tendsto (fun i ↦ ‖w (φ i + 1) - w (φ i)‖) atTop (𝓝 0))
    (hZ1_prev : Tendsto (fun i ↦ ‖w (φ i) - w (φ i - 1)‖) atTop (𝓝 0)) :
    Tendsto (fun i ↦
      (δ (φ i))⁻¹ • ((σ (φ i) • vHat + (1 - σ (φ i)) • w (φ i)) - w (φ i + 1)) +
        (T (w (φ i + 1)) - T (w (φ i))) -
        (δ (φ i - 1) / δ (φ i) * (1 - σ (φ i))) • (T (w (φ i)) - T (w (φ i - 1))))
      atTop (𝓝 0) := by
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
  have ht1 : Tendsto
      (fun i ↦ (δ (φ i))⁻¹ • ((σ (φ i) • vHat + (1 - σ (φ i)) • w (φ i)) - w (φ i + 1)))
      atTop (𝓝 0) := by
    simpa only [smul_zero] using (hδφ_lim.inv₀ hδBar_pos.ne').smul ha_sub_w
  have hcoef : Tendsto (fun i ↦ δ (φ i - 1) / δ (φ i) * (1 - σ (φ i))) atTop (𝓝 1) := by
    simpa only [sub_zero, mul_one] using
      hdivφ_one.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hσφ_zero)
  have ht3 : Tendsto
      (fun i ↦ (δ (φ i - 1) / δ (φ i) * (1 - σ (φ i))) • (T (w (φ i)) - T (w (φ i - 1))))
      atTop (𝓝 0) := by
    simpa only [one_smul] using hcoef.smul (tendsto_sub_of_lipschitzWith hT_lip hZ1_prev)
  simpa only [add_zero, sub_zero] using (ht1.add (tendsto_sub_of_lipschitzWith hT_lip hZ1)).sub ht3

end Helpers

section InnerProductHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def anchoredLyapunov (T : H → H) (δ : ℕ → ℝ) (w : ℕ → H) (wHat : H)
    (n : ℕ) : ℝ :=
  ‖w n - wHat‖ ^ 2 + 2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ +
    (1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2

private lemma anchoredLyapunov_lower_bound {T : H → H} {rBar βBar : ℝ} {w : ℕ → H} {δ c : ℕ → ℝ}
    (hrBar : 0 ≤ rBar)
    (hδ_rec : ∀ n ≥ 1, δ (n + 1) = adaptiveFRBStepUpdate T rBar (w n) (w (n + 1)) (δ n) (c n))
    {n : ℕ} (hn : 2 ≤ n) (hδPrev : 0 ≤ δ (n - 1)) (hδCurr : 0 < δ n)
    (hratio_le : (δ (n - 1) / δ n) * rBar ≤ 1 / 2 - βBar) (wHat : H) :
    (1 / 2 + βBar) * ‖w n - wHat‖ ^ 2 + βBar * ‖w n - w (n - 1)‖ ^ 2 ≤
      anchoredLyapunov T δ w wHat n := by
  have hstep := adaptiveFRBStep_mul_norm_sub_pred_le hrBar hδ_rec hn
  have hin : -⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ ≤
      ‖T (w n) - T (w (n - 1))‖ * ‖w n - wHat‖ := by
    rw [← inner_neg_right, neg_sub]; exact real_inner_le_norm _ _
  have h2cs : -2 * δ n * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ ≤
      rBar * (‖w n - w (n - 1)‖ ^ 2 + ‖w n - wHat‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 2 * δ n)
    have h2 : 2 * (δ n * ‖T (w n) - T (w (n - 1))‖) * ‖w n - wHat‖ ≤
        2 * (rBar * ‖w n - w (n - 1)‖) * ‖w n - wHat‖ := by gcongr
    nlinarith [sq_nonneg (‖w n - w (n - 1)‖ - ‖w n - wHat‖)]
  have hmult := mul_le_mul_of_nonneg_left h2cs (div_nonneg hδPrev hδCurr.le)
  have hlhs : (δ (n - 1) / δ n) * (-2 * δ n * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ) =
      -2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ := by field_simp [hδCurr.ne']
  have hrhs : (δ (n - 1) / δ n) * (rBar * (‖w n - w (n - 1)‖ ^ 2 + ‖w n - wHat‖ ^ 2)) =
      (δ (n - 1) / δ n) * rBar * (‖w n - w (n - 1)‖ ^ 2 + ‖w n - wHat‖ ^ 2) := by ring
  rw [hlhs, hrhs] at hmult
  have hdom := mul_le_mul_of_nonneg_right hratio_le
    (by positivity : 0 ≤ ‖w n - w (n - 1)‖ ^ 2 + ‖w n - wHat‖ ^ 2)
  dsimp only [anchoredLyapunov]; linarith

private lemma abs_two_inner_sub_anchoredLyapunov_le {T : H → H} {L : ℝ≥0}
    (hT_lip : LipschitzWith L T) {δ : ℕ → ℝ} {Cδ R : ℝ} (hCδ_pos : 0 < Cδ) (hR_nn : 0 ≤ R)
    (hδ_pos : ∀ m, 0 < δ m) (hδ_le : ∀ m, δ m ≤ Cδ) {w : ℕ → H} {vHat wHat : H}
    (hvHat_sub_wHat : ‖vHat - wHat‖ ≤ R) (hw_sub_wHat : ∀ k, ‖w k - wHat‖ ≤ R)
    (hw_diff_le : ∀ a b, ‖w a - w b‖ ≤ 2 * R) (n : ℕ) :
    |2 * ⟪vHat - wHat, w (n + 1) - wHat⟫_ℝ - anchoredLyapunov T δ w wHat n| ≤
      (5 + 4 * Cδ * (L : ℝ)) * R ^ 2 := by
  have hh_abs : |2 * ⟪vHat - wHat, w (n + 1) - wHat⟫_ℝ| ≤ 2 * R ^ 2 := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    linarith [(abs_real_inner_le_norm (vHat - wHat) (w (n + 1) - wHat)).trans
      (mul_le_mul hvHat_sub_wHat (hw_sub_wHat (n + 1)) (norm_nonneg _) hR_nn)]
  have hw_sq := pow_le_pow_left₀ (norm_nonneg _) (hw_sub_wHat n) 2
  have hd_sq := pow_le_pow_left₀ (norm_nonneg _) (hw_diff_le n (n - 1)) 2
  have hlip : ‖T (w n) - T (w (n - 1))‖ ≤ (L : ℝ) * (2 * R) := by
    have h0 : ‖T (w n) - T (w (n - 1))‖ ≤ (L : ℝ) * ‖w n - w (n - 1)‖ := by
      simpa only [dist_eq_norm] using hT_lip.dist_le_mul (w n) (w (n - 1))
    exact h0.trans (mul_le_mul_of_nonneg_left (hw_diff_le n (n - 1)) (NNReal.coe_nonneg L))
  have hin_abs : |⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ| ≤ (L : ℝ) * (2 * R) * R := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev wHat (w n)]
    exact mul_le_mul hlip (hw_sub_wHat n) (norm_nonneg _) (by positivity)
  have hmid_abs : |2 * δ (n - 1) * ⟪T (w n) - T (w (n - 1)), wHat - w n⟫_ℝ| ≤
      4 * Cδ * (L : ℝ) * R ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (hδ_pos (n - 1))]
    nlinarith [mul_le_mul (hδ_le (n - 1)) hin_abs (abs_nonneg _) hCδ_pos.le]
  have hd_sq' : (1 / 2 : ℝ) * ‖w n - w (n - 1)‖ ^ 2 ≤ 2 * R ^ 2 := by nlinarith
  obtain ⟨hh_lo, hh_hi⟩ := abs_le.mp hh_abs
  obtain ⟨hm_lo, hm_hi⟩ := abs_le.mp hmid_abs
  dsimp only [anchoredLyapunov]
  exact abs_le.mpr ⟨by linarith [sq_nonneg ‖w n - wHat‖, sq_nonneg ‖w n - w (n - 1)‖],
    by linarith [sq_nonneg ‖w n - wHat‖, sq_nonneg ‖w n - w (n - 1)‖]⟩

end InnerProductHelpers

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma anchoredLyapunov_succ_le {S : H → Set H} {T : H → H}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T)
    {βBar rBar δ₀ δ₁ : ℝ} (hrBar : 0 ≤ rBar) {σ c : ℕ → ℝ} (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (vHat w₀ w₁ : H) {wHat : H} (hwHat : wHat ∈ zeroSet (opAdd S (ofFun T)))
    {n : ℕ} (hn : 2 ≤ n)
    (hδPrev : 0 ≤ anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n - 1))
    (hδCurr : 0 < anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n)
    (hratio_le :
      (anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ (n - 1) /
        anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁ n) * rBar ≤ 1 / 2 - βBar) :
    let w := anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁
    let δ := anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁
    anchoredLyapunov T δ w wHat (n + 1) +
        (1 / 2 - σ n - (δ (n - 1) / δ n) * rBar * (1 - σ n)) * ‖w (n + 1) - w n‖ ^ 2 +
        βBar * (1 - σ n) * ‖w n - w (n - 1)‖ ^ 2 ≤
      (1 - σ n) * anchoredLyapunov T δ w wHat n +
        σ n * (‖vHat - wHat‖ ^ 2 - ‖w (n + 1) - vHat‖ ^ 2) := by
  intro w δ
  have hn1 : 1 ≤ n := by omega
  have hτ : 0 ≤ 1 - σ n := sub_nonneg.mpr (hσ_lt n hn1).le
  have hstep := frb_one_step_norm_sq_le hS hT_mono hδPrev hδCurr hτ hrBar hwHat
    (anchoredFRBSeq_succ_of_one_le S T rBar δ₀ δ₁ σ c vHat w₀ w₁ hn1)
    (adaptiveFRBStep_mul_norm_sub_pred_le hrBar
      (anchoredFRBStep_rec S T rBar δ₀ δ₁ σ c vHat w₀ w₁) hn)
  have hcombo := norm_combo_sub_sq_sub_norm_combo_sub_sq (σ n) vHat (w n) wHat (w (n + 1))
  have hprev_sq : (δ (n - 1) / δ n) * rBar * (1 - σ n) * ‖w n - w (n - 1)‖ ^ 2 ≤
      ((1 - σ n) * (1 / 2) - βBar * (1 - σ n)) * ‖w n - w (n - 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  dsimp only [anchoredLyapunov]; rw [Nat.add_sub_cancel]; linarith

/-- Boundedness of the self-adaptive anchored forward-reflected-backward iterate sequence on a real
Hilbert space when $S$ is maximally monotone, $T$ is monotone and $L$-Lipschitz continuous ($L > 0$)
with $\mathrm{zer}(S + T)$ nonempty, $\delta_0, \delta_1 > 0$, $\bar{\beta} \in (0, 1/4)$,
$\bar{r} \in (\bar{\beta}, (1 - 2\bar{\beta})/2)$, $(c_n)_{n \ge 1}$ is nonnegative and summable,
and $\sigma_n \in (0, 1)$ converges to $0$. -/
theorem isBounded_range_anchoredFRBSeq
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T)
    (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (vHat w₀ w₁ : H) :
    Bornology.IsBounded (Set.range (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁)) := by
  obtain ⟨wHat, hwHat⟩ := hsol
  let w := anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁
  let δ := anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁
  have hβ_pos : 0 < βBar := hβ.1
  have hrBar : 0 < rBar := hβ_pos.trans hr.1
  have hδ_pos : ∀ n, 0 < δ n :=
    anchoredFRBStep_pos hδ₀ hδ₁ hrBar hL hT_lip hc_nonneg S σ vHat w₀ w₁
  obtain ⟨hratio_ev, hcoef_ev⟩ := eventually_ratio_and_dissipation hr
    (tendsto_div_anchoredFRBStep_one hδ₁ hrBar hL hT_lip hc_nonneg hc_sum S δ₀ σ vHat w₀ w₁)
    hσ_zero
  let t : ℕ → ℝ := anchoredLyapunov T δ w wHat
  have ht_lb_ev : ∀ᶠ n in atTop,
      (1 / 2 + βBar) * ‖w n - wHat‖ ^ 2 + βBar * ‖w n - w (n - 1)‖ ^ 2 ≤ t n := by
    filter_upwards [eventually_ge_atTop 2, hratio_ev] with n hn hrat
    exact anchoredLyapunov_lower_bound hrBar.le
      (anchoredFRBStep_rec S T rBar δ₀ δ₁ σ c vHat w₀ w₁)
      hn (hδ_pos (n - 1)).le (hδ_pos n) hrat wHat
  have ht_nn_ev : ∀ᶠ n in atTop, 0 ≤ t n :=
    ht_lb_ev.mono fun n hlb ↦ by
      linarith [(by positivity : 0 ≤ (1 / 2 + βBar) * ‖w n - wHat‖ ^ 2),
        (by positivity : 0 ≤ βBar * ‖w n - w (n - 1)‖ ^ 2)]
  have hrec_ev : ∀ᶠ n in atTop, t (n + 1) ≤ (1 - σ n) * t n + σ n * ‖vHat - wHat‖ ^ 2 + 0 := by
    filter_upwards [eventually_ge_atTop 2, hratio_ev, hcoef_ev] with n hn hrat hcoef
    have hn1 : 1 ≤ n := by omega
    have hbase := anchoredLyapunov_succ_le hS hT_mono hrBar.le hσ_lt vHat w₀ w₁ hwHat hn
      (hδ_pos (n - 1)).le (hδ_pos n) hrat
    have hσ0 : 0 < σ n := hσ_pos n hn1
    have hσ1 : 0 < 1 - σ n := sub_pos.mpr (hσ_lt n hn1)
    have hd1 := mul_nonneg (hβ_pos.trans hcoef).le (sq_nonneg ‖w (n + 1) - w n‖)
    dsimp only [t, w, δ] at hbase ⊢
    linarith [(by positivity : 0 ≤ βBar * (1 - σ n) * ‖w n - w (n - 1)‖ ^ 2),
      (by positivity : 0 ≤ σ n * ‖w (n + 1) - vHat‖ ^ 2)]
  obtain ⟨Ct, hCt⟩ := isBounded_iff_forall_norm_le.mp <|
    mainge_isBounded_range_of_eventually ht_nn_ev
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hσ_pos n hn).le)
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hσ_lt n hn).le)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) summable_zero
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) hrec_ev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ht_lb_ev
  refine isBounded_iff_forall_norm_le.mpr
    ⟨max (∑ j ∈ Finset.range N₀, ‖w j‖) (1 + max 0 Ct / (1 / 2 + βBar) + ‖wHat‖), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N₀ with hn | hn
  · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (w j)) (Finset.mem_range.mpr hn)).trans
      (le_max_left _ _)
  · refine (?_ : ‖w n‖ ≤ 1 + max 0 Ct / (1 / 2 + βBar) + ‖wHat‖).trans (le_max_right _ _)
    have htn_le : t n ≤ max 0 Ct :=
      (le_abs_self (t n)).trans <| (Real.norm_eq_abs (t n) ▸ hCt (t n) (mem_range_self n)).trans
        (le_max_right 0 Ct)
    have hsq_le : ‖w n - wHat‖ ^ 2 ≤ max 0 Ct / (1 / 2 + βBar) := by
      rw [le_div_iff₀ (by positivity : 0 < 1 / 2 + βBar), mul_comm]
      linarith [hN₀ n hn, (by positivity : 0 ≤ βBar * ‖w n - w (n - 1)‖ ^ 2)]
    nlinarith [sq_nonneg (‖w n - wHat‖ - 1), norm_le_norm_sub_add (w n) wHat]

/-- Strong convergence of the self-adaptive anchored forward-reflected-backward iterate sequence to
the metric projection $P_{\mathrm{zer}(S + T)}(\hat{v})$ on a real Hilbert space when $S$ is
maximally monotone, $T$ is monotone and $L$-Lipschitz continuous ($L > 0$) with
$\mathrm{zer}(S + T)$ nonempty, $\delta_0, \delta_1 > 0$, $\bar{\beta} \in (0, 1/4)$,
$\bar{r} \in (\bar{\beta}, (1 - 2\bar{\beta})/2)$, $(c_n)_{n \ge 1}$ is nonnegative and summable,
and $\sigma_n \in (0, 1)$ satisfies $\sigma_n \to 0$ and $\sum_{n=1}^\infty \sigma_n = \infty$. -/
theorem tendsto_anchoredFRBSeq
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T)
    (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : H) :
    Tendsto (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop
      (𝓝 (Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat)) := by
  let w := anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁
  let δ := anchoredFRBStep S T rBar δ₀ δ₁ σ c vHat w₀ w₁
  let wHat : H := Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat
  have hwHat := nearestPointProj_zeroSet_opAdd_mem hS hT_mono hT_lip hsol vHat
  have hw_bdd := isBounded_range_anchoredFRBSeq hS hT_mono hL hT_lip hsol hδ₀ hδ₁ hβ hr
    hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero vHat w₀ w₁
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
  have hβ_pos : 0 < βBar := hβ.1
  have hrBar : 0 < rBar := hβ_pos.trans hr.1
  let γBar : ℝ := βBar / 2
  have hγ_pos : 0 < γBar := half_pos hβ_pos
  have hδ_pos : ∀ n, 0 < δ n :=
    anchoredFRBStep_pos hδ₀ hδ₁ hrBar hL hT_lip hc_nonneg S σ vHat w₀ w₁
  obtain ⟨δBar, ⟨hδBar_lo, -⟩, hδ_lim⟩ :=
    exists_tendsto_anchoredFRBStep hδ₁ hrBar hL hT_lip hc_nonneg hc_sum S δ₀ σ vHat w₀ w₁
  have hδBar_pos : 0 < δBar :=
    (lt_min (mul_pos hrBar (inv_pos.mpr (NNReal.coe_pos.mpr hL))) hδ₁).trans_le hδBar_lo
  have hdiv : Tendsto (fun n ↦ δ (n - 1) / δ n) atTop (𝓝 1) :=
    tendsto_div_anchoredFRBStep_one hδ₁ hrBar hL hT_lip hc_nonneg hc_sum S δ₀ σ vHat w₀ w₁
  let Cδ : ℝ := max δ₀ (δ₁ + ∑' k : ℕ, c (k + 1))
  have hCδ_pos : 0 < Cδ := hδ₀.trans_le (le_max_left _ _)
  have hδ_le_Cδ : ∀ m, δ m ≤ Cδ := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact le_max_left _ _
    · exact (adaptiveFRBStep_le_add_tsum (anchoredFRBStep_one S T rBar δ₀ δ₁ σ c vHat w₀ w₁)
        (anchoredFRBStep_rec S T rBar δ₀ δ₁ σ c vHat w₀ w₁)
        hc_nonneg hc_sum hm).trans (le_max_right _ _)
  obtain ⟨hratio_ev, hcoef_ev⟩ := eventually_ratio_and_dissipation hr hdiv hσ_zero
  let t : ℕ → ℝ := anchoredLyapunov T δ w wHat
  let h : ℕ → ℝ := fun n ↦ 2 * ⟪vHat - wHat, w (n + 1) - wHat⟫_ℝ
  have ht_lb_ev : ∀ᶠ n in atTop,
      (1 / 2 + βBar) * ‖w n - wHat‖ ^ 2 + βBar * ‖w n - w (n - 1)‖ ^ 2 ≤ t n := by
    filter_upwards [eventually_ge_atTop 2, hratio_ev] with n hn hrat
    exact anchoredLyapunov_lower_bound hrBar.le
      (anchoredFRBStep_rec S T rBar δ₀ δ₁ σ c vHat w₀ w₁)
      hn (hδ_pos (n - 1)).le (hδ_pos n) hrat wHat
  have ht_nn_ev : ∀ᶠ n in atTop, 0 ≤ t n :=
    ht_lb_ev.mono fun n hlb ↦ by
      linarith [(by positivity : 0 ≤ (1 / 2 + βBar) * ‖w n - wHat‖ ^ 2),
        (by positivity : 0 ≤ βBar * ‖w n - w (n - 1)‖ ^ 2)]
  have hdiss_ev : ∀ᶠ n in atTop,
      t (n + 1) + γBar * (‖w (n + 1) - w n‖ ^ 2 + ‖w n - w (n - 1)‖ ^ 2) ≤
        (1 - σ n) * t n + σ n * h n := by
    filter_upwards [eventually_ge_atTop 2, hratio_ev, hcoef_ev,
      (tendsto_order.mp hσ_zero).2 (1 / 2) one_half_pos] with n hn hrat hcoef hσ_half
    have hn1 : 1 ≤ n := by omega
    have hbase := anchoredLyapunov_succ_le hS hT_mono hrBar.le hσ_lt vHat w₀ w₁ hwHat hn
      (hδ_pos (n - 1)).le (hδ_pos n) hrat
    have hσ0 : 0 < σ n := hσ_pos n hn1
    have hpol : ‖vHat - wHat‖ ^ 2 - ‖w (n + 1) - vHat‖ ^ 2 ≤ h n := by
      have hexp := norm_sub_sq_real (w (n + 1) - wHat) (vHat - wHat)
      rw [sub_sub_sub_cancel_right, real_inner_comm] at hexp
      dsimp only [h]; linarith [sq_nonneg ‖w (n + 1) - wHat‖]
    have hσ_pol := mul_le_mul_of_nonneg_left hpol hσ0.le
    have hc1 : γBar ≤ 1 / 2 - σ n - (δ (n - 1) / δ n) * rBar * (1 - σ n) := by
      dsimp only [γBar]; linarith
    have hd1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖w (n + 1) - w n‖)
    have hd2 := mul_le_mul_of_nonneg_right
      (by dsimp only [γBar]; nlinarith : γBar ≤ βBar * (1 - σ n)) (sq_nonneg ‖w n - w (n - 1)‖)
    dsimp only [t, w, δ] at hbase ⊢; linarith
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
  let Bht : ℝ := (5 + 4 * Cδ * (L : ℝ)) * R ^ 2
  have hht_bd : ∀ n, |h n - t n| ≤ Bht :=
    abs_two_inner_sub_anchoredLyapunov_le hT_lip hCδ_pos hR_nn hδ_pos hδ_le_Cδ
      hvHat_sub_wHat hw_sub_wHat hw_diff_le
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop →
      limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal) := by
    intro φ hφ hli
    have hσφ_zero : Tendsto (fun i ↦ σ (φ i)) atTop (𝓝 0) := hσ_zero.comp hφ.tendsto_atTop
    have hσht_zero : Tendsto (fun i ↦ σ (φ i) * (h (φ i) - t (φ i))) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun i ↦ |σ (φ i)| * Bht)
        (fun i ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hht_bd (φ i)) (abs_nonneg _))
        (by simpa only [abs_zero, zero_mul] using hσφ_zero.abs.mul_const Bht)
    have hsum_sq_zero : Tendsto
        (fun i ↦ ‖w (φ i + 1) - w (φ i)‖ ^ 2 + ‖w (φ i) - w (φ i - 1)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun c₀ hc₀ ↦ Filter.Eventually.of_forall fun _ ↦
        hc₀.trans_le (by positivity), fun ε hε ↦ ?_⟩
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
        (fun {n} hn ↦ frb_step_mem_opAdd hS (hδ_pos n)
          (anchoredFRBSeq_succ_of_one_le S T rBar δ₀ δ₁ σ c vHat w₀ w₁ hn))
        hφ (tendsto_anchored_res_zero hT_lip hδBar_pos hw_sub_vHat
          (hδ_lim.comp hφ.tendsto_atTop) (hdiv.comp hφ.tendsto_atTop) hσφ_zero hZ1 hZ1_prev) hε
  have ht_zero : Tendsto t atTop (𝓝 0) :=
    saejung_yotkaew_tendsto_zero_of_eventually ht_nn_ev
      ((eventually_ge_atTop 1).mono hσ_pos) ((eventually_ge_atTop 1).mono hσ_lt)
      hrange_div hrec_ev hsub
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) <|
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ht_lb_ev.mono fun n hlb ↦ ?_)
        (by simpa only [zero_div] using ht_zero.div_const (1 / 2 + βBar))
  rw [le_div_iff₀ (by positivity : 0 < 1 / 2 + βBar), mul_comm]
  linarith [hlb, (by positivity : 0 ≤ βBar * ‖w n - w (n - 1)‖ ^ 2)]

/-- Parameter-simplified boundedness of `anchoredFRBSeq` for any $\bar{r} \in (0, 1/2)$, deduced by
choosing $\bar{\beta} = \min\{\bar{r}/2,\, (1 - 2\bar{r})/4\} \in (0, 1/4)$ so that
$\bar{r} \in (\bar{\beta}, (1 - 2\bar{\beta})/2)$. -/
theorem isBounded_range_anchoredFRBSeq_of_mem_Ioo {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hr : rBar ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0)) (vHat w₀ w₁ : H) :
    Bornology.IsBounded (Set.range (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁)) := by
  obtain ⟨βBar, hβ, hrβ⟩ := exists_beta_of_mem_Ioo_half hr
  exact isBounded_range_anchoredFRBSeq hS hT_mono hL hT_lip hsol hδ₀ hδ₁ hβ hrβ
    hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero vHat w₀ w₁

/-- Parameter-simplified strong convergence of `anchoredFRBSeq` to
$P_{\mathrm{zer}(S + T)}(\hat{v})$ for any $\bar{r} \in (0, 1/2)$. -/
theorem tendsto_anchoredFRBSeq_of_mem_Ioo {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hr : rBar ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop) (vHat w₀ w₁ : H) :
    Tendsto (anchoredFRBSeq S T rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop
      (𝓝 (Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat)) := by
  obtain ⟨βBar, hβ, hrβ⟩ := exists_beta_of_mem_Ioo_half hr
  exact tendsto_anchoredFRBSeq hS hT_mono hL hT_lip hsol hδ₀ hδ₁ hβ hrβ
    hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero hσ_div vHat w₀ w₁

/-! ### Forward-Backward Stopping-Criterion Characterization -/

/-- Forward-backward residual stopping-criterion characterization: for maximally monotone $S$ on a
real Hilbert space, $\bar{\delta} > 0$, single-valued $T : H \to H$, and $w \in H$, the half
squared forward-backward residual $\frac{1}{2} \|w - J_{\bar{\delta}}^S(w - \bar{\delta} T w)\|^2$
vanishes if and only if $w \in \mathrm{zer}(S + T)$. -/
theorem half_norm_sub_resolvent_forward_sq_eq_zero_iff {S : H → Set H}
    (hS : IsMaximalMonotone S) {δBar : ℝ} (hδ : 0 < δBar) (T : H → H) (w : H) :
    (1 / 2 : ℝ) * ‖w - resolvent S δBar (w - δBar • T w)‖ ^ 2 = 0 ↔
      w ∈ zeroSet (opAdd S (ofFun T)) := by
  have hzero : (1 / 2 : ℝ) * ‖w - resolvent S δBar (w - δBar • T w)‖ ^ 2 = 0 ↔
      w = resolvent S δBar (w - δBar • T w) := by
    rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), sq_eq_zero_iff, norm_eq_zero,
      sub_eq_zero]
  rw [hzero, hS.eq_resolvent_iff_mem hδ, show (w - δBar • T w) - w = -(δBar • T w) by abel,
    smul_neg, inv_smul_smul₀ hδ.ne', mem_zeroSet_iff, mem_opAdd_iff]
  refine ⟨fun hmem ↦ ⟨-T w, hmem, T w, rfl, neg_add_cancel (T w)⟩, ?_⟩
  rintro ⟨u, hu, _, rfl, huT⟩
  exact (eq_neg_of_add_eq_zero_left huT) ▸ hu

/-- Unit-stepsize forward-backward stopping-criterion characterization: for maximally monotone $S$
on a real Hilbert space, single-valued $T : H \to H$, and $w \in H$,
$\frac{1}{2} \|w - J_1^S(w - T w)\|^2 = 0$ if and only if $w \in \mathrm{zer}(S + T)$. -/
theorem half_norm_sub_resolvent_one_forward_sq_eq_zero_iff {S : H → Set H}
    (hS : IsMaximalMonotone S) (T : H → H) (w : H) :
    (1 / 2 : ℝ) * ‖w - resolvent S 1 (w - T w)‖ ^ 2 = 0 ↔
      w ∈ zeroSet (opAdd S (ofFun T)) := by
  simpa only [one_smul] using half_norm_sub_resolvent_forward_sq_eq_zero_iff hS zero_lt_one T w

end Convergence

end Papers.arxiv_2208_06871
