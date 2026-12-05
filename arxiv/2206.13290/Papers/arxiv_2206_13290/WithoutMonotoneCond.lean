module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness", arXiv:2206.13290 (v1), https://arxiv.org/abs/2206.13290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_13290.Errata
public import Papers.arxiv_2206_13290.AppendixLemmas
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Convergence Analysis of Stochastic Adam Without Second-Moment Monotonicity

Formalization of Section 3.1 and the corresponding Appendix A proofs of
Hideaki Iiduka, *"Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness"* (`arXiv:2206.13290v1`). Under `(S1)`--`(S3)` and `(A1)`--`(A2)` without the monotone
bias-corrected second-moment condition `\eqref{max_1}`, this module establishes finite-step and
asymptotic (`limsup`) upper bounds on `𝔼[⟪m_k, θ_k - θ★⟫]` and `𝔼[⟪∇f(θ_k), θ_k - θ⟫]` for both
constant (`\eqref{constant_lr}`) and diminishing (`\eqref{diminishing_lr}`) hyperparameter
schedules, together with all hyperparameter monotonicity properties of the upper-bound terms.

## Main declarations

- **Constant-schedule upper-bound terms (`\label{c1}`, `\eqref{tilde_c_2}`)**:
  `constBoundC1`, `constBoundC2`, `constBoundC2Bar`, `constBoundU2`, `constBoundC3`,
  `constBoundC4`, `constBoundC5`, and monotonicity / comparison theorems
  `constBoundC3_antitoneOn_beta1`, `constBoundC1_antitoneOn_beta1`,
  `constBoundC1_antitoneOn_batch`, `constBoundC4_antitoneOn_beta1`,
  `constBoundC4_antitoneOn_batch`, `constBoundC5_antitoneOn_beta1`,
  `constBoundC5_antitoneOn_batch`, `constBoundC2_le_constBoundU2`, `constBoundC2_mono_lr`,
  `constBoundC2_antitoneOn_beta2`, `constBoundC2_antitoneOn_batch`,
  `inv_mul_one_sub_pow_succ_antitone`, `inv_mul_one_sub_pow_succ_monoOn`,
  `inv_mul_one_sub_pow_succ_antitoneOn`, `sqrt_one_sub_pow_succ_mono`,
  `sqrt_one_sub_pow_succ_le_one`, `div_mul_one_sub_monoOn`, `constBoundU2_monoOn_beta1`, and
  `tendsto_constBoundC2`.
- **Constant learning rate rule**:
  `StochasticAdam.thm_c1_firstMoment`, `StochasticAdam.thm_c1_grad`, `StochasticAdam.thm_c1`,
  `StochasticAdam.isBoundedUnder_firstMoment_inner`,
  `StochasticAdam.isCoboundedUnder_firstMoment_inner`, `StochasticAdam.isBoundedUnder_grad_inner`,
  `StochasticAdam.isCoboundedUnder_grad_inner`, `StochasticAdam.cor_1_firstMoment`,
  `StochasticAdam.cor_1_grad`, and `StochasticAdam.cor_1`.
- **Diminishing learning rate rule**:
  `StochasticAdam.thm_d1_firstMoment`, `StochasticAdam.thm_d1_grad_repaired`,
  `StochasticAdam.thm_d1_grad`, `StochasticAdam.thm_d1`, `StochasticAdam.cor_2_firstMoment`,
  `StochasticAdam.cor_2_grad`, and `StochasticAdam.cor_2`.

## Source correspondence

- `arXiv:2206.13290v1`, Section 3.1, lines 440--622 (`\eqref{constant_lr}`,
  `\eqref{tilde_c_2}`, `\eqref{diminishing_lr}`).
- `arXiv:2206.13290v1`, Appendix A, lines 1633--1743 (proofs of `\label{c1}`, and `\label{cor:2}`).

## Formalization Notes

In `\label{d1}` (`arXiv:2206.13290v1` lines 565, 590, and 1727), at `k = 1` the denominator
`1^{b_1} - 1` vanishes (`erratum_diminishing_k_one_denom_zero`), so finite-step bounds under
`\eqref{diminishing_lr}` require `2 ≤ k`. Moreover, combining `(1 - k^{-b_1})^{-1} + 2 k^{-b_1}`
gives numerator `k^{2 b_1} + 2 k^{b_1} - 2` (`erratum_diminishing_exponent_repaired`) rather than
`k^{b_1^2} + 2 k^{b_1} - 2`; we formalize both the Lemma A.5 derivation with `k^{2 b_1}`
(`StochasticAdam.thm_d1_grad_repaired`) and the literal compiled inequality with `k^{b_1^2}`
(`StochasticAdam.thm_d1_grad`, which remains true for all `2 ≤ k` because the leading term `D_1`
already dominates `D * G`). See `Papers.arxiv-2206.13290.Errata` and
`README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Optimization Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2206_13290

/-! ### Constant-schedule upper-bound terms and hyperparameter monotonicity -/

section ConstantScheduleBounds

/-- Constant-schedule upper-bound term
`C_1(β_1, b) = (D * M^{1/4} / (v_*^{1/4} * β_1)) * √(σ^2 / b + G^2)`. -/
noncomputable def constBoundC1 (D M vStar σ G β₁ b : ℝ) : ℝ :=
  D * M ^ ((1 : ℝ) / 4) / (vStar ^ ((1 : ℝ) / 4) * β₁) * Real.sqrt (σ ^ 2 / b + G ^ 2)

@[simp] theorem constBoundC1_def (D M vStar σ G β₁ b : ℝ) :
    constBoundC1 D M vStar σ G β₁ b =
      D * M ^ ((1 : ℝ) / 4) / (vStar ^ ((1 : ℝ) / 4) * β₁) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) := by rfl

/-- Constant-schedule step-`k` upper-bound term
`C_2(α, β_1, β_2, b, k) = (α * √(1 - β_2^{k+1}) / (2 * √v_* * β_1 * (1 - β_1^{k+1}))) *
(σ^2 / b + G^2)` (`\label{c1}`, `\eqref{tilde_c_2}`). -/
noncomputable def constBoundC2 (vStar σ G α β₁ β₂ b : ℝ) (k : ℕ) : ℝ :=
  α * Real.sqrt (1 - β₂ ^ (k + 1)) /
    (2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1))) * (σ ^ 2 / b + G ^ 2)

@[simp] theorem constBoundC2_def (vStar σ G α β₁ β₂ b : ℝ) (k : ℕ) :
    constBoundC2 vStar σ G α β₁ β₂ b k =
      α * Real.sqrt (1 - β₂ ^ (k + 1)) /
        (2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1))) * (σ ^ 2 / b + G ^ 2) := by rfl

/-- Asymptotic limit term `C̄_2(α, β_1, b) = (α / (2 * √v_* * β_1)) * (σ^2 / b + G^2)`. -/
noncomputable def constBoundC2Bar (vStar σ G α β₁ b : ℝ) : ℝ :=
  α / (2 * Real.sqrt vStar * β₁) * (σ ^ 2 / b + G ^ 2)

@[simp] theorem constBoundC2Bar_def (vStar σ G α β₁ b : ℝ) :
    constBoundC2Bar vStar σ G α β₁ b =
      α / (2 * Real.sqrt vStar * β₁) * (σ ^ 2 / b + G ^ 2) := by rfl

/-- Step-independent upper bound
`U_2(α, β_1, b) = (α / (2 * √v_* * β_1 * (1 - β_1))) * (σ^2 / b + G^2)` (`\eqref{tilde_c_2}`). -/
noncomputable def constBoundU2 (vStar σ G α β₁ b : ℝ) : ℝ :=
  α / (2 * Real.sqrt vStar * β₁ * (1 - β₁)) * (σ ^ 2 / b + G ^ 2)

@[simp] theorem constBoundU2_def (vStar σ G α β₁ b : ℝ) :
    constBoundU2 vStar σ G α β₁ b =
      α / (2 * Real.sqrt vStar * β₁ * (1 - β₁)) * (σ ^ 2 / b + G ^ 2) := by rfl

/-- Constant-schedule upper-bound term `C_3(β_1) = ((1 - β_1) / β_1) * D * G`. -/
noncomputable def constBoundC3 (D G β₁ : ℝ) : ℝ :=
  (1 - β₁) / β₁ * D * G

@[simp] theorem constBoundC3_def (D G β₁ : ℝ) :
    constBoundC3 D G β₁ = (1 - β₁) / β₁ * D * G := by rfl

/-- Constant-schedule first-moment residual bound
`C_4(β_1, b) = (1 - β_1) * D * (B + √(σ^2 / b + G^2))`. -/
noncomputable def constBoundC4 (D B σ G β₁ b : ℝ) : ℝ :=
  (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))

@[simp] theorem constBoundC4_def (D B σ G β₁ b : ℝ) :
    constBoundC4 D B σ G β₁ b = (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by rfl

/-- Constant-schedule gradient residual bound
`C_5(β_1, b) = (1 / β_1 + 2 * (1 - β_1)) * D * (B + √(σ^2 / b + G^2))`. -/
noncomputable def constBoundC5 (D B σ G β₁ b : ℝ) : ℝ :=
  (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))

@[simp] theorem constBoundC5_def (D B σ G β₁ b : ℝ) :
    constBoundC5 D B σ G β₁ b =
      (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by rfl

private lemma sqrt_div_add_sq_antitoneOn (σ G : ℝ) :
    AntitoneOn (fun b : ℝ ↦ Real.sqrt (σ ^ 2 / b + G ^ 2)) (Set.Ioi 0) := by
  intro b₁ hb₁ b₂ _ hle
  have hb₁_pos : 0 < b₁ := Set.mem_Ioi.mp hb₁
  exact Real.sqrt_le_sqrt (add_le_add_left
    (div_le_div_of_nonneg_left (sq_nonneg σ) hb₁_pos hle) (G ^ 2))

/-- `C_3(β_1)` is monotone decreasing for `β_1 ∈ (0, 1)` (`arXiv:2206.13290v1` lines 490--493). -/
theorem constBoundC3_antitoneOn_beta1 {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) :
    AntitoneOn (fun β₁ ↦ constBoundC3 D G β₁) (Set.Ioo 0 1) := by
  intro x hx y _ hxy
  simp only [constBoundC3_def]
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hdiv : (1 - y) / y ≤ (1 - x) / x := by
    rw [sub_div, sub_div, div_self hy0.ne', div_self hx0.ne']
    exact sub_le_sub_right (one_div_le_one_div_of_le hx0 hxy) 1
  have hDG : 0 ≤ D * G := mul_nonneg hD hG
  calc
    (1 - y) / y * D * G = (1 - y) / y * (D * G) := by ring
    _ ≤ (1 - x) / x * (D * G) := mul_le_mul_of_nonneg_right hdiv hDG
    _ = (1 - x) / x * D * G := by ring

/-- `C_1(β_1, b)` is monotone decreasing for `β_1 ∈ (0, 1)` (`arXiv:2206.13290v1`
lines 495--504). -/
theorem constBoundC1_antitoneOn_beta1 {D M vStar : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hv : 0 < vStar) (σ G b : ℝ) :
    AntitoneOn (fun β₁ ↦ constBoundC1 D M vStar σ G β₁ b) (Set.Ioo 0 1) := by
  intro x hx y _ hxy
  simp only [constBoundC1_def]
  have hv4 : 0 < vStar ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hv _
  have hnum : 0 ≤ D * M ^ ((1 : ℝ) / 4) := mul_nonneg hD (Real.rpow_nonneg hM _)
  have hden : vStar ^ ((1 : ℝ) / 4) * x ≤ vStar ^ ((1 : ℝ) / 4) * y :=
    mul_le_mul_of_nonneg_left hxy hv4.le
  have hfrac : D * M ^ ((1 : ℝ) / 4) / (vStar ^ ((1 : ℝ) / 4) * y) ≤
      D * M ^ ((1 : ℝ) / 4) / (vStar ^ ((1 : ℝ) / 4) * x) :=
    div_le_div_of_nonneg_left hnum (mul_pos hv4 hx.1) hden
  exact mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg _)

/-- `C_1(β_1, b)` is monotone decreasing in the batch size `b > 0` (`arXiv:2206.13290v1`
lines 495--504, 513). -/
theorem constBoundC1_antitoneOn_batch {D M vStar β₁ : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hv : 0 ≤ vStar) (hβ₁ : 0 ≤ β₁) (σ G : ℝ) :
    AntitoneOn (fun b ↦ constBoundC1 D M vStar σ G β₁ b) (Set.Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hle
  simp only [constBoundC1_def]
  have hc : 0 ≤ D * M ^ ((1 : ℝ) / 4) / (vStar ^ ((1 : ℝ) / 4) * β₁) :=
    div_nonneg (mul_nonneg hD (Real.rpow_nonneg hM _))
      (mul_nonneg (Real.rpow_nonneg hv _) hβ₁)
  exact mul_le_mul_of_nonneg_left (sqrt_div_add_sq_antitoneOn σ G hb₁ hb₂ hle) hc

/-- `C_4(β_1, b)` is monotone decreasing for `β_1 ∈ (0, 1)` (`arXiv:2206.13290v1`
lines 498--504). -/
theorem constBoundC4_antitoneOn_beta1 {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (σ G b : ℝ) :
    AntitoneOn (fun β₁ ↦ constBoundC4 D B σ G β₁ b) (Set.Ioo 0 1) := by
  intro x _ y _ hxy
  simp only [constBoundC4_def]
  have hrhs : 0 ≤ D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) :=
    mul_nonneg hD (add_nonneg hB (Real.sqrt_nonneg _))
  calc
    (1 - y) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))
        = (1 - y) * (D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by ring
    _ ≤ (1 - x) * (D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hxy 1) hrhs
    _ = (1 - x) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by ring

/-- `C_4(β_1, b)` is monotone decreasing in the batch size `b > 0` (`arXiv:2206.13290v1`
lines 498--504, 513). -/
theorem constBoundC4_antitoneOn_batch {D β₁ : ℝ} (hD : 0 ≤ D) (hβ₁ : β₁ ≤ 1) (B σ G : ℝ) :
    AntitoneOn (fun b ↦ constBoundC4 D B σ G β₁ b) (Set.Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hle
  simp only [constBoundC4_def]
  have hs : Real.sqrt (σ ^ 2 / b₂ + G ^ 2) ≤ Real.sqrt (σ ^ 2 / b₁ + G ^ 2) :=
    sqrt_div_add_sq_antitoneOn σ G hb₁ hb₂ hle
  exact mul_le_mul_of_nonneg_left (add_le_add_right hs B) (mul_nonneg (sub_nonneg.mpr hβ₁) hD)

/-- `C_5(β_1, b)` is monotone decreasing for `β_1 ∈ (0, 1)` (`arXiv:2206.13290v1`
lines 500--504). -/
theorem constBoundC5_antitoneOn_beta1 {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (σ G b : ℝ) :
    AntitoneOn (fun β₁ ↦ constBoundC5 D B σ G β₁ b) (Set.Ioo 0 1) := by
  intro x hx y _ hxy
  simp only [constBoundC5_def]
  have hcoeff : 1 / y + 2 * (1 - y) ≤ 1 / x + 2 * (1 - x) :=
    add_le_add (one_div_le_one_div_of_le hx.1 hxy)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy 1) (by norm_num))
  have hrhs : 0 ≤ D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) :=
    mul_nonneg hD (add_nonneg hB (Real.sqrt_nonneg _))
  calc
    (1 / y + 2 * (1 - y)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))
        = (1 / y + 2 * (1 - y)) * (D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by ring
    _ ≤ (1 / x + 2 * (1 - x)) * (D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
        mul_le_mul_of_nonneg_right hcoeff hrhs
    _ = (1 / x + 2 * (1 - x)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by ring

/-- `C_5(β_1, b)` is monotone decreasing in the batch size `b > 0` (`arXiv:2206.13290v1`
lines 500--504, 513). -/
theorem constBoundC5_antitoneOn_batch {D β₁ : ℝ} (hD : 0 ≤ D) (hβ₁_0 : 0 ≤ β₁)
    (hβ₁_1 : β₁ ≤ 1) (B σ G : ℝ) :
    AntitoneOn (fun b ↦ constBoundC5 D B σ G β₁ b) (Set.Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hle
  simp only [constBoundC5_def]
  have hc : 0 ≤ (1 / β₁ + 2 * (1 - β₁)) * D :=
    mul_nonneg (add_nonneg (one_div_nonneg.mpr hβ₁_0) (by linarith)) hD
  have hs : Real.sqrt (σ ^ 2 / b₂ + G ^ 2) ≤ Real.sqrt (σ ^ 2 / b₁ + G ^ 2) :=
    sqrt_div_add_sq_antitoneOn σ G hb₁ hb₂ hle
  exact mul_le_mul_of_nonneg_left (add_le_add_right hs B) hc

/-- Upper bound `√(1 - β_2^{k+1}) ≤ 1` for `β_2 ≥ 0` (`arXiv:2206.13290v1` line 511). -/
theorem sqrt_one_sub_pow_succ_le_one {β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (k : ℕ) :
    Real.sqrt (1 - β₂ ^ (k + 1)) ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self 1 (pow_nonneg hβ₂ (k + 1)))

/-- Monotonicity of `k ↦ √(1 - β_2^{k+1})` for `β_2 ∈ [0, 1]` (`arXiv:2206.13290v1` line 511). -/
theorem sqrt_one_sub_pow_succ_mono {β₂ : ℝ} (hβ₂_0 : 0 ≤ β₂) (hβ₂_1 : β₂ ≤ 1) :
    Monotone (fun k : ℕ ↦ Real.sqrt (1 - β₂ ^ (k + 1))) := by
  intro j k hjk
  exact Real.sqrt_le_sqrt
    (sub_le_sub_left (pow_le_pow_of_le_one hβ₂_0 hβ₂_1 (Nat.add_le_add_right hjk 1)) 1)

/-- Stepwise upper bound `C_2(α, β_1, β_2, b, k) ≤ U_2(α, β_1, b)` (`\eqref{tilde_c_2}`,
`arXiv:2206.13290v1` lines 506--509). -/
theorem constBoundC2_le_constBoundU2 {vStar α β₁ β₂ b : ℝ} (hv : 0 < vStar) (hα : 0 ≤ α)
    (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) (hβ₂ : 0 ≤ β₂) (hb : 0 < b) (σ G : ℝ) (k : ℕ) :
    constBoundC2 vStar σ G α β₁ β₂ b k ≤ constBoundU2 vStar σ G α β₁ b := by
  simp only [constBoundC2_def, constBoundU2_def]
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁_1
  have hpow : 1 - β₁ ≤ 1 - β₁ ^ (k + 1) := by
    have hle : β₁ ^ (k + 1) ≤ β₁ ^ 1 :=
      pow_le_pow_of_le_one hβ₁_0.le hβ₁_1.le (Nat.succ_pos k)
    simpa only [pow_one] using sub_le_sub_left hle 1
  have hv2 : 0 < 2 * Real.sqrt vStar * β₁ := by positivity
  have hnum : α * Real.sqrt (1 - β₂ ^ (k + 1)) ≤ α := by
    calc
      α * Real.sqrt (1 - β₂ ^ (k + 1)) ≤ α * 1 :=
        mul_le_mul_of_nonneg_left (sqrt_one_sub_pow_succ_le_one hβ₂ k) hα
      _ = α := mul_one α
  have hden : 2 * Real.sqrt vStar * β₁ * (1 - β₁) ≤
      2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1)) :=
    mul_le_mul_of_nonneg_left hpow hv2.le
  have hfrac : α * Real.sqrt (1 - β₂ ^ (k + 1)) /
      (2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1))) ≤
      α / (2 * Real.sqrt vStar * β₁ * (1 - β₁)) := by
    calc
      α * Real.sqrt (1 - β₂ ^ (k + 1)) / (2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1)))
          ≤ α / (2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1))) :=
            div_le_div_of_nonneg_right hnum (lt_of_lt_of_le (mul_pos hv2 h1β) hden).le
      _ ≤ α / (2 * Real.sqrt vStar * β₁ * (1 - β₁)) :=
            div_le_div_of_nonneg_left hα (mul_pos hv2 h1β) hden
  have hvar : 0 ≤ σ ^ 2 / b + G ^ 2 := add_nonneg (div_nonneg (sq_nonneg σ) hb.le) (sq_nonneg G)
  exact mul_le_mul_of_nonneg_right hfrac hvar

/-- `C_2(α, β_1, β_2, b, k)` is monotone increasing in `α` (`arXiv:2206.13290v1` line 511). -/
theorem constBoundC2_mono_lr {vStar β₁ b : ℝ} (hv : 0 < vStar) (hβ₁_0 : 0 < β₁)
    (hβ₁_1 : β₁ < 1) (hb : 0 < b) (σ G β₂ : ℝ) (k : ℕ) :
    Monotone (fun α ↦ constBoundC2 vStar σ G α β₁ β₂ b k) := by
  intro α₁ α₂ hle
  simp only [constBoundC2_def]
  have hden : 0 < 2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hv)) hβ₁_0)
      (sub_pos.mpr (pow_lt_one₀ hβ₁_0.le hβ₁_1 (Nat.succ_ne_zero k)))
  have hvar : 0 ≤ σ ^ 2 / b + G ^ 2 := add_nonneg (div_nonneg (sq_nonneg σ) hb.le) (sq_nonneg G)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)) hden.le) hvar

/-- `C_2(α, β_1, β_2, b, k)` is monotone decreasing for `β_2 ∈ [0, 1)` (`arXiv:2206.13290v1`
line 511). -/
theorem constBoundC2_antitoneOn_beta2 {vStar α β₁ b : ℝ} (hv : 0 < vStar) (hα : 0 ≤ α)
    (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) (hb : 0 < b) (σ G : ℝ) (k : ℕ) :
    AntitoneOn (fun β₂ ↦ constBoundC2 vStar σ G α β₁ β₂ b k) (Set.Ico 0 1) := by
  intro x hx y _ hxy
  simp only [constBoundC2_def]
  have hsqrt : Real.sqrt (1 - y ^ (k + 1)) ≤ Real.sqrt (1 - x ^ (k + 1)) :=
    Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx.1 hxy (k + 1)) 1)
  have hden : 0 < 2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hv)) hβ₁_0)
      (sub_pos.mpr (pow_lt_one₀ hβ₁_0.le hβ₁_1 (Nat.succ_ne_zero k)))
  have hvar : 0 ≤ σ ^ 2 / b + G ^ 2 := add_nonneg (div_nonneg (sq_nonneg σ) hb.le) (sq_nonneg G)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hα) hden.le) hvar

/-- `C_2(α, β_1, β_2, b, k)` is monotone decreasing in the batch size `b > 0` (`arXiv:2206.13290v1`
lines 511, 513). -/
theorem constBoundC2_antitoneOn_batch {vStar α β₁ : ℝ} (hv : 0 < vStar) (hα : 0 ≤ α)
    (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) (σ G β₂ : ℝ) (k : ℕ) :
    AntitoneOn (fun b ↦ constBoundC2 vStar σ G α β₁ β₂ b k) (Set.Ioi 0) := by
  intro b₁ hb₁ b₂ _ hle
  simp only [constBoundC2_def]
  have hc : 0 ≤ α * Real.sqrt (1 - β₂ ^ (k + 1)) /
      (2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1))) :=
    div_nonneg (mul_nonneg hα (Real.sqrt_nonneg _))
      (mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hv)) hβ₁_0)
        (sub_pos.mpr (pow_lt_one₀ hβ₁_0.le hβ₁_1 (Nat.succ_ne_zero k)))).le
  have hb₁_pos : 0 < b₁ := Set.mem_Ioi.mp hb₁
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg σ) hb₁_pos hle) (G ^ 2)) hc

/-- Antitonicity of `k ↦ 1 / (β_1 * (1 - β_1^{k+1}))` for `β_1 ∈ (0, 1)` (`arXiv:2206.13290v1`
line 511). -/
theorem inv_mul_one_sub_pow_succ_antitone {β₁ : ℝ} (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) :
    Antitone (fun k : ℕ ↦ 1 / (β₁ * (1 - β₁ ^ (k + 1)))) := by
  intro j k hjk
  have h1j : 0 < 1 - β₁ ^ (j + 1) := sub_pos.mpr (pow_lt_one₀ hβ₁_0.le hβ₁_1 (Nat.succ_ne_zero j))
  have hle : 1 - β₁ ^ (j + 1) ≤ 1 - β₁ ^ (k + 1) :=
    sub_le_sub_left (pow_le_pow_of_le_one hβ₁_0.le hβ₁_1.le (Nat.add_le_add_right hjk 1)) 1
  exact one_div_le_one_div_of_le (mul_pos hβ₁_0 h1j) (mul_le_mul_of_nonneg_left hle hβ₁_0.le)

private lemma mul_one_sub_pow_succ_sub (k : ℕ) (x y : ℝ) :
    x * (1 - x ^ (k + 1)) - y * (1 - y ^ (k + 1)) =
      (y - x) * ((∑ i ∈ Finset.range (k + 2), y ^ i * x ^ (k + 1 - i)) - 1) := by
  have hgeom := geom_sum₂_mul y x (k + 2)
  have hsum : (∑ i ∈ Finset.range (k + 2), y ^ i * x ^ (k + 2 - 1 - i)) =
      ∑ i ∈ Finset.range (k + 2), y ^ i * x ^ (k + 1 - i) := rfl
  rw [hsum] at hgeom
  linear_combination -hgeom

/-- Monotonicity of `β_1 ↦ 1 / (β_1 * (1 - β_1^{k+1}))` on
`{β_1 ∈ (0, 1) | 1 / (k + 2) ≤ β_1^{k+1}}` (`arXiv:2206.13290v1` line 511). -/
theorem inv_mul_one_sub_pow_succ_monoOn (k : ℕ) :
    MonotoneOn (fun β₁ : ℝ ↦ 1 / (β₁ * (1 - β₁ ^ (k + 1))))
      {β₁ : ℝ | 0 < β₁ ∧ β₁ < 1 ∧ 1 / ((k : ℝ) + 2) ≤ β₁ ^ (k + 1)} := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, _, hxk⟩
  rcases hy with ⟨hy0, hy1, _⟩
  have hterm : ∀ i ∈ Finset.range (k + 2), x ^ (k + 1) ≤ y ^ i * x ^ (k + 1 - i) := by
    intro i hi
    have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      x ^ (k + 1) = x ^ i * x ^ (k + 1 - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
      _ ≤ y ^ i * x ^ (k + 1 - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hxy i) (pow_nonneg hx0.le _)
  have hsum_ge : 1 ≤ ∑ i ∈ Finset.range (k + 2), y ^ i * x ^ (k + 1 - i) := by
    have h1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h2 : 1 ≤ ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) := by
      push_cast
      exact (div_le_iff₀' hk2).mp hxk
    exact h2.trans h1
  have hdiff : 0 ≤ x * (1 - x ^ (k + 1)) - y * (1 - y ^ (k + 1)) := by
    rw [mul_one_sub_pow_succ_sub]
    exact mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hsum_ge)
  have hy_pos : 0 < y * (1 - y ^ (k + 1)) :=
    mul_pos hy0 (sub_pos.mpr (pow_lt_one₀ hy0.le hy1 (Nat.succ_ne_zero k)))
  exact one_div_le_one_div_of_le hy_pos (sub_nonneg.mp hdiff)

/-- Antitonicity of `β_1 ↦ 1 / (β_1 * (1 - β_1^{k+1}))` on
`{β_1 ∈ (0, 1) | β_1^{k+1} ≤ 1 / (k + 2)}` (`arXiv:2206.13290v1` line 511). -/
theorem inv_mul_one_sub_pow_succ_antitoneOn (k : ℕ) :
    AntitoneOn (fun β₁ : ℝ ↦ 1 / (β₁ * (1 - β₁ ^ (k + 1))))
      {β₁ : ℝ | 0 < β₁ ∧ β₁ < 1 ∧ β₁ ^ (k + 1) ≤ 1 / ((k : ℝ) + 2)} := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, hx1, _⟩
  rcases hy with ⟨hy0, _, hyk⟩
  have hterm : ∀ i ∈ Finset.range (k + 2), y ^ i * x ^ (k + 1 - i) ≤ y ^ (k + 1) := by
    intro i hi
    have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      y ^ i * x ^ (k + 1 - i) ≤ y ^ i * y ^ (k + 1 - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxy _) (pow_nonneg hy0.le _)
      _ = y ^ (k + 1) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
  have hsum_le : ∑ i ∈ Finset.range (k + 2), y ^ i * x ^ (k + 1 - i) ≤ 1 := by
    have h1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h2 : ((k + 2 : ℕ) : ℝ) * y ^ (k + 1) ≤ 1 := by
      push_cast
      exact (le_div_iff₀' hk2).mp hyk
    exact h1.trans h2
  have hdiff : x * (1 - x ^ (k + 1)) - y * (1 - y ^ (k + 1)) ≤ 0 := by
    rw [mul_one_sub_pow_succ_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr hsum_le)
  have hx_pos : 0 < x * (1 - x ^ (k + 1)) :=
    mul_pos hx0 (sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero k)))
  exact one_div_le_one_div_of_le hx_pos (by linarith)

/-- Monotonicity of `β_1 ↦ α / (β_1 * (1 - β_1))` on `[1/2, 1)` for `α ≥ 0` (`arXiv:2206.13290v1`
line 511). -/
theorem div_mul_one_sub_monoOn {α : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (fun β₁ : ℝ ↦ α / (β₁ * (1 - β₁))) (Set.Ico (1 / 2) 1) := by
  intro x hx y hy hxy
  have hy_pos : 0 < y * (1 - y) := mul_pos (by linarith [hy.1]) (sub_pos.mpr hy.2)
  have hquad : y * (1 - y) ≤ x * (1 - x) := by nlinarith [hx.1, hy.1]
  exact div_le_div_of_nonneg_left hα hy_pos hquad

/-- Monotonicity of `U_2(α, β_1, b)` in `β_1 ∈ [1/2, 1)` (`arXiv:2206.13290v1` line 511). -/
theorem constBoundU2_monoOn_beta1 {vStar α b : ℝ} (hv : 0 < vStar) (hα : 0 ≤ α) (hb : 0 < b)
    (σ G : ℝ) :
    MonotoneOn (fun β₁ ↦ constBoundU2 vStar σ G α β₁ b) (Set.Ico (1 / 2) 1) := by
  intro x hx y hy hxy
  simp only [constBoundU2_def]
  have h1 := div_mul_one_sub_monoOn hα hx hy hxy
  have hv2 : (0 : ℝ) < 2 * Real.sqrt vStar := by positivity
  have hvar : 0 ≤ σ ^ 2 / b + G ^ 2 := add_nonneg (div_nonneg (sq_nonneg σ) hb.le) (sq_nonneg G)
  have hrew : ∀ z : ℝ, α / (2 * Real.sqrt vStar * z * (1 - z)) =
      (2 * Real.sqrt vStar)⁻¹ * (α / (z * (1 - z))) := fun z ↦ by
    rw [mul_assoc (2 * Real.sqrt vStar) z (1 - z), div_mul_eq_div_div_swap, inv_eq_one_div,
      one_div_mul_eq_div]
  rw [hrew x, hrew y]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hv2.le)) hvar

/-- Convergence `C_2(α, β_1, β_2, b, k) → C̄_2(α, β_1, b)` as `k → ∞` for `β_1 ∈ (0, 1)` and
`β_2 ∈ [0, 1)` (`\label{cor:1}`, `arXiv:2206.13290v1` lines 1673--1675). -/
theorem tendsto_constBoundC2 {vStar β₁ β₂ : ℝ} (hv : 0 < vStar) (hβ₁_0 : 0 < β₁)
    (hβ₁_1 : β₁ < 1) (hβ₂_0 : 0 ≤ β₂) (hβ₂_1 : β₂ < 1) (σ G α b : ℝ) :
    Tendsto (fun k ↦ constBoundC2 vStar σ G α β₁ β₂ b k) atTop
      (𝓝 (constBoundC2Bar vStar σ G α β₁ b)) := by
  simp only [constBoundC2_def, constBoundC2Bar_def]
  have hp1 : Tendsto (fun k : ℕ ↦ 1 - β₁ ^ (k + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_def] using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ₁_0.le hβ₁_1).comp (tendsto_add_atTop_nat 1))
  have hp2 : Tendsto (fun k : ℕ ↦ Real.sqrt (1 - β₂ ^ (k + 1))) atTop (𝓝 1) := by
    have hsub : Tendsto (fun k : ℕ ↦ 1 - β₂ ^ (k + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero, Function.comp_def] using tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ₂_0 hβ₂_1).comp (tendsto_add_atTop_nat 1))
    simpa only [Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsub
  have hnum : Tendsto (fun k : ℕ ↦ α * Real.sqrt (1 - β₂ ^ (k + 1))) atTop (𝓝 α) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hp2
  have hden : Tendsto (fun k : ℕ ↦ 2 * Real.sqrt vStar * β₁ * (1 - β₁ ^ (k + 1))) atTop
      (𝓝 (2 * Real.sqrt vStar * β₁)) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hp1
  have hden_ne : 2 * Real.sqrt vStar * β₁ ≠ 0 := by positivity
  exact (hnum.div hden hden_ne).mul tendsto_const_nhds

end ConstantScheduleBounds

/-! ### Boundedness helpers and constant learning rate rule -/

section ScheduleTheorems

variable {d b : ℕ} [NeZero b] {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
  (adam : StochasticAdam d b Ω Ξ) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (f : EuclideanSpace ℝ (Fin d) → ℝ)

private lemma limsup_le_of_eventually_le_tendsto {u w : ℕ → ℝ} {L B : ℝ}
    (hlow : ∀ k, -B ≤ u k) (hle : ∀ᶠ k in atTop, u k ≤ w k) (hw : Tendsto w atTop (𝓝 L)) :
    Filter.limsup u atTop ≤ L :=
  (limsup_le_limsup hle (isCoboundedUnder_le_of_le atTop hlow) hw.isBoundedUnder_le).trans_eq
    hw.limsup_eq

omit [NeZero b] [MeasurableSpace Ξ] in
private lemma abs_integral_firstMoment_inner_le {B D : ℝ}
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ k ω, ‖adam.params k ω - θ‖ ≤ D) (k : ℕ) :
    |∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ⟫_ℝ ∂μ| ≤ D * B := by
  have : Nonempty Ω := Measure.nonempty_of_neZero μ
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 0 ω₀)
  have hpt : ∀ ω, ‖⟪adam.firstMoment k ω, adam.params k ω - θ⟫_ℝ‖ ≤ D * B := by
    intro ω
    rw [Real.norm_eq_abs, real_inner_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hD k ω) (adam.norm_firstMoment_le_of_grad_le hβ1_0 hβ1_1 hBatchNorm k ω)
        (norm_nonneg _) hD0)
  have hint := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hpt)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hint

omit [NeZero b] [MeasurableSpace Ξ] in
private lemma abs_integral_grad_inner_le {G D : ℝ}
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ k ω, ‖adam.params k ω - θ‖ ≤ D) (k : ℕ) :
    |∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ| ≤ D * G := by
  have : Nonempty Ω := Measure.nonempty_of_neZero μ
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 0 ω₀)
  have hpt : ∀ ω, ‖⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ‖ ≤ D * G := by
    intro ω
    rw [Real.norm_eq_abs, real_inner_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hD k ω) (hGradNorm k ω) (norm_nonneg _) hD0)
  have hint := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hpt)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hint

omit [NeZero b] [MeasurableSpace Ξ] in
/-- Eventual upper-boundedness of `k ↦ 𝔼[⟪m_k, θ_k - θ⟫]` under `(A1)`--`(A2)` and
`β_{1k} ∈ [0, 1]`. -/
theorem StochasticAdam.isBoundedUnder_firstMoment_inner {B D : ℝ}
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ k ω, ‖adam.params k ω - θ‖ ≤ D) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ⟫_ℝ ∂μ) :=
  isBoundedUnder_of ⟨D * B, fun k ↦
    (abs_le.mp (abs_integral_firstMoment_inner_le adam μ hβ1_0 hβ1_1 hBatchNorm θ hD k)).2⟩

omit [NeZero b] [MeasurableSpace Ξ] in
/-- Coboundedness (`≤`) of `k ↦ 𝔼[⟪m_k, θ_k - θ⟫]` under `(A1)`--`(A2)` and `β_{1k} ∈ [0, 1]`,
guarding `Filter.limsup` against totalized lattice defaults. -/
theorem StochasticAdam.isCoboundedUnder_firstMoment_inner {B D : ℝ}
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ k ω, ‖adam.params k ω - θ‖ ≤ D) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ⟫_ℝ ∂μ) :=
  isCoboundedUnder_le_of_le atTop fun k ↦
    (abs_le.mp (abs_integral_firstMoment_inner_le adam μ hβ1_0 hβ1_1 hBatchNorm θ hD k)).1

omit [NeZero b] [MeasurableSpace Ξ] in
/-- Eventual upper-boundedness of `k ↦ 𝔼[⟪∇f(θ_k), θ_k - θ⟫]` under `(A1)`--`(A2)`. -/
theorem StochasticAdam.isBoundedUnder_grad_inner {G D : ℝ}
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ k ω, ‖adam.params k ω - θ‖ ≤ D) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ) :=
  isBoundedUnder_of ⟨D * G, fun k ↦
    (abs_le.mp (abs_integral_grad_inner_le adam μ f hGradNorm θ hD k)).2⟩

omit [NeZero b] [MeasurableSpace Ξ] in
/-- Coboundedness (`≤`) of `k ↦ 𝔼[⟪∇f(θ_k), θ_k - θ⟫]` under `(A1)`--`(A2)`, guarding
`Filter.limsup` against totalized lattice defaults. -/
theorem StochasticAdam.isCoboundedUnder_grad_inner {G D : ℝ}
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ k ω, ‖adam.params k ω - θ‖ ≤ D) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ) :=
  isCoboundedUnder_le_of_le atTop fun k ↦
    (abs_le.mp (abs_integral_grad_inner_le adam μ f hGradNorm θ hD k)).1

/-- First-moment bound under constant learning rate and decay parameters (`\label{c1}`,
`arXiv:2206.13290v1` lines 460--470 and 1635--1654). Note that stationarity of `θ_star` is not
required by the proof, so the inequality holds for arbitrary `θ_star ∈ ℝ^d`. -/
theorem StochasticAdam.thm_c1_firstMoment [NeZero d]
    {σ G B D α β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = constLr α) (hβ1 : adam.beta1 = constLr β₁) (hβ2 : adam.beta2 = constLr β₂)
    (hα : 0 < α) (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) (hβ₂_0 : 0 ≤ β₂) (hβ₂_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf) (θ_star : EuclideanSpace ℝ (Fin d))
    (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D) (k : ℕ) :
    ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) / (adam.secondMomentInf ^ ((1 : ℝ) / 4) * β₁) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      α * Real.sqrt (1 - β₂ ^ (k + 1)) /
          (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁ ^ (k + 1))) *
        (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have hlem := adam.lem_2_1_1 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    (fun j ↦ by rw [hβ1, constLr_apply]; exact hβ₁_0.le)
    (fun j ↦ by rw [hβ1, constLr_apply]; exact hβ₁_1)
    (fun j ↦ by rw [hβ2, constLr_apply]; exact hβ₂_0)
    (fun j ↦ by rw [hβ2, constLr_apply]; exact hβ₂_1)
    hvStar k (by rw [hlr, constLr_apply]; exact hα)
    (by rw [hβ1, constLr_apply]; exact hβ₁_0) θ_star hD
  have hcomm : (∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ) =
      ∫ ω, ⟪adam.params k ω - θ_star, adam.firstMoment k ω⟫_ℝ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_comm _ _)
  rw [hcomm]
  rw [hlr, hβ1, hβ2, constLr_apply, constLr_apply, constLr_apply] at hlem
  linarith

/-- Full-gradient bound under constant learning rate and decay parameters (`\label{c1}`,
`arXiv:2206.13290v1` lines 471--486 and 1655--1669). -/
theorem StochasticAdam.thm_c1_grad [NeZero d]
    {σ G B D α β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = constLr α) (hβ1 : adam.beta1 = constLr β₁) (hβ2 : adam.beta2 = constLr β₂)
    (hα : 0 < α) (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) (hβ₂_0 : 0 ≤ β₂) (hβ₂_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf) (θ : EuclideanSpace ℝ (Fin d))
    (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) (k : ℕ) :
    ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) / (adam.secondMomentInf ^ ((1 : ℝ) / 4) * β₁) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      α * Real.sqrt (1 - β₂ ^ (k + 1)) /
          (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁ ^ (k + 1))) *
        (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have hlem := adam.lem_3 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    (fun j ↦ by rw [hβ1, constLr_apply]; exact hβ₁_0.le)
    (fun j ↦ by rw [hβ1, constLr_apply]; exact hβ₁_1)
    (fun j ↦ by rw [hβ2, constLr_apply]; exact hβ₂_0)
    (fun j ↦ by rw [hβ2, constLr_apply]; exact hβ₂_1)
    hvStar k (by rw [hlr, constLr_apply]; exact hα)
    (by rw [hβ1, constLr_apply]; exact hβ₁_0) θ hD
  have hcomm : (∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ) =
      ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_comm _ _)
  rw [hcomm]
  rw [hlr, hβ1, hβ2, constLr_apply, constLr_apply, constLr_apply] at hlem
  linarith

/-- Combined finite-step performance bounds under constant learning rate and decay parameters
(`\label{c1}`, `arXiv:2206.13290v1` lines 458--487). Holds for arbitrary `θ_star, θ ∈ ℝ^d`
without requiring stationarity of `θ_star`. -/
theorem StochasticAdam.thm_c1 [NeZero d]
    {σ G B α β₁ β₂ : ℝ} {D : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = constLr α) (hβ1 : adam.beta1 = constLr β₁) (hβ2 : adam.beta2 = constLr β₂)
    (hα : 0 < α) (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) (hβ₂_0 : 0 ≤ β₂) (hβ₂_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hD : ∀ θ' j ω, ‖adam.params j ω - θ'‖ ≤ D θ') (θ_star : EuclideanSpace ℝ (Fin d)) :
    (∀ k : ℕ,
      ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
        D θ_star * adam.gradSqSup ^ ((1 : ℝ) / 4) /
            (adam.secondMomentInf ^ ((1 : ℝ) / 4) * β₁) *
          Real.sqrt (σ ^ 2 / b + G ^ 2) +
        α * Real.sqrt (1 - β₂ ^ (k + 1)) /
            (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁ ^ (k + 1))) *
          (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D θ_star * G +
        (1 - β₁) * D θ_star * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ),
      ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
        D θ * adam.gradSqSup ^ ((1 : ℝ) / 4) /
            (adam.secondMomentInf ^ ((1 : ℝ) / 4) * β₁) *
          Real.sqrt (σ ^ 2 / b + G ^ 2) +
        α * Real.sqrt (1 - β₂ ^ (k + 1)) /
            (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁ ^ (k + 1))) *
          (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D θ * G +
        (1 / β₁ + 2 * (1 - β₁)) * D θ * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
  ⟨fun k ↦ adam.thm_c1_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
      hlr hβ1 hβ2 hα hβ₁_0 hβ₁_1 hβ₂_0 hβ₂_1 hvStar θ_star (hD θ_star) k,
    fun θ k ↦ adam.thm_c1_grad μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
      hlr hβ1 hβ2 hα hβ₁_0 hβ₁_1 hβ₂_0 hβ₂_1 hvStar θ (hD θ) k⟩

/-- Asymptotic `limsup` bound on `𝔼[⟪m_k, θ_k - θ★⟫]` under constant learning rate and decay
parameters (`\label{cor:1}`, `arXiv:2206.13290v1` lines 520--529 and 1672--1675). -/
theorem StochasticAdam.cor_1_firstMoment [NeZero d]
    {σ G B D α β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = constLr α) (hβ1 : adam.beta1 = constLr β₁) (hβ2 : adam.beta2 = constLr β₂)
    (hα : 0 < α) (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) (hβ₂_0 : 0 ≤ β₂) (hβ₂_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf) (θ_star : EuclideanSpace ℝ (Fin d))
    (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D) :
    Filter.limsup (fun k ↦ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ) atTop ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) / (adam.secondMomentInf ^ ((1 : ℝ) / 4) * β₁) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      α / (2 * Real.sqrt adam.secondMomentInf * β₁) * (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have hlow : ∀ k, -(D * B) ≤ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ :=
    fun k ↦ (abs_le.mp (abs_integral_firstMoment_inner_le adam μ
      (fun j ↦ by rw [hβ1, constLr_apply]; exact hβ₁_0.le)
      (fun j ↦ by rw [hβ1, constLr_apply]; exact hβ₁_1.le) hBatchNorm θ_star hD k)).1
  have hle : ∀ᶠ k in atTop, ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      constBoundC1 D adam.gradSqSup adam.secondMomentInf σ G β₁ b +
        constBoundC2 adam.secondMomentInf σ G α β₁ β₂ b k +
        constBoundC3 D G β₁ + constBoundC4 D B σ G β₁ b :=
    Eventually.of_forall fun k ↦ by
      simpa only [constBoundC1_def, constBoundC2_def, constBoundC3_def, constBoundC4_def] using
        adam.thm_c1_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
          hlr hβ1 hβ2 hα hβ₁_0 hβ₁_1 hβ₂_0 hβ₂_1 hvStar θ_star hD k
  have htend : Tendsto (fun k ↦ constBoundC1 D adam.gradSqSup adam.secondMomentInf σ G β₁ b +
      constBoundC2 adam.secondMomentInf σ G α β₁ β₂ b k +
      constBoundC3 D G β₁ + constBoundC4 D B σ G β₁ b) atTop
      (𝓝 (constBoundC1 D adam.gradSqSup adam.secondMomentInf σ G β₁ b +
        constBoundC2Bar adam.secondMomentInf σ G α β₁ b +
        constBoundC3 D G β₁ + constBoundC4 D B σ G β₁ b)) :=
    ((tendsto_const_nhds.add
      (tendsto_constBoundC2 hvStar hβ₁_0 hβ₁_1 hβ₂_0 hβ₂_1 σ G α b)).add
      tendsto_const_nhds).add tendsto_const_nhds
  simpa only [constBoundC1_def, constBoundC2Bar_def, constBoundC3_def, constBoundC4_def] using
    limsup_le_of_eventually_le_tendsto hlow hle htend

/-- Asymptotic `limsup` bound on `𝔼[⟪∇f(θ_k), θ_k - θ⟫]` under constant learning rate and decay
parameters (`\label{cor:1}`, `arXiv:2206.13290v1` lines 530--545 and 1672--1675). -/
theorem StochasticAdam.cor_1_grad [NeZero d]
    {σ G B D α β₁ β₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = constLr α) (hβ1 : adam.beta1 = constLr β₁) (hβ2 : adam.beta2 = constLr β₂)
    (hα : 0 < α) (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) (hβ₂_0 : 0 ≤ β₂) (hβ₂_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf) (θ : EuclideanSpace ℝ (Fin d))
    (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) :
    Filter.limsup (fun k ↦ ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ) atTop ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) / (adam.secondMomentInf ^ ((1 : ℝ) / 4) * β₁) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      α / (2 * Real.sqrt adam.secondMomentInf * β₁) * (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have hlow : ∀ k, -(D * G) ≤ ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ :=
    fun k ↦ (abs_le.mp (abs_integral_grad_inner_le adam μ f hGradNorm θ hD k)).1
  have hle : ∀ᶠ k in atTop, ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
      constBoundC1 D adam.gradSqSup adam.secondMomentInf σ G β₁ b +
        constBoundC2 adam.secondMomentInf σ G α β₁ β₂ b k +
        constBoundC3 D G β₁ + constBoundC5 D B σ G β₁ b :=
    Eventually.of_forall fun k ↦ by
      simpa only [constBoundC1_def, constBoundC2_def, constBoundC3_def, constBoundC5_def] using
        adam.thm_c1_grad μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
          hlr hβ1 hβ2 hα hβ₁_0 hβ₁_1 hβ₂_0 hβ₂_1 hvStar θ hD k
  have htend : Tendsto (fun k ↦ constBoundC1 D adam.gradSqSup adam.secondMomentInf σ G β₁ b +
      constBoundC2 adam.secondMomentInf σ G α β₁ β₂ b k +
      constBoundC3 D G β₁ + constBoundC5 D B σ G β₁ b) atTop
      (𝓝 (constBoundC1 D adam.gradSqSup adam.secondMomentInf σ G β₁ b +
        constBoundC2Bar adam.secondMomentInf σ G α β₁ b +
        constBoundC3 D G β₁ + constBoundC5 D B σ G β₁ b)) :=
    ((tendsto_const_nhds.add
      (tendsto_constBoundC2 hvStar hβ₁_0 hβ₁_1 hβ₂_0 hβ₂_1 σ G α b)).add
      tendsto_const_nhds).add tendsto_const_nhds
  simpa only [constBoundC1_def, constBoundC2Bar_def, constBoundC3_def, constBoundC5_def] using
    limsup_le_of_eventually_le_tendsto hlow hle htend

/-- Combined asymptotic `limsup` performance bounds under constant learning rate and decay
parameters (`\label{cor:1}`, `arXiv:2206.13290v1` lines 517--546). -/
theorem StochasticAdam.cor_1 [NeZero d]
    {σ G B α β₁ β₂ : ℝ} {D : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = constLr α) (hβ1 : adam.beta1 = constLr β₁) (hβ2 : adam.beta2 = constLr β₂)
    (hα : 0 < α) (hβ₁_0 : 0 < β₁) (hβ₁_1 : β₁ < 1) (hβ₂_0 : 0 ≤ β₂) (hβ₂_1 : β₂ < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hD : ∀ θ' j ω, ‖adam.params j ω - θ'‖ ≤ D θ') (θ_star : EuclideanSpace ℝ (Fin d)) :
    (Filter.limsup (fun k ↦ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ) atTop ≤
      D θ_star * adam.gradSqSup ^ ((1 : ℝ) / 4) /
          (adam.secondMomentInf ^ ((1 : ℝ) / 4) * β₁) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      α / (2 * Real.sqrt adam.secondMomentInf * β₁) * (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D θ_star * G +
      (1 - β₁) * D θ_star * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) ∧
    (∀ θ : EuclideanSpace ℝ (Fin d),
      Filter.limsup (fun k ↦ ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ)
          atTop ≤
        D θ * adam.gradSqSup ^ ((1 : ℝ) / 4) /
            (adam.secondMomentInf ^ ((1 : ℝ) / 4) * β₁) *
          Real.sqrt (σ ^ 2 / b + G ^ 2) +
        α / (2 * Real.sqrt adam.secondMomentInf * β₁) * (σ ^ 2 / b + G ^ 2) +
        (1 - β₁) / β₁ * D θ * G +
        (1 / β₁ + 2 * (1 - β₁)) * D θ * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
  ⟨adam.cor_1_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
      hlr hβ1 hβ2 hα hβ₁_0 hβ₁_1 hβ₂_0 hβ₂_1 hvStar θ_star (hD θ_star),
    fun θ ↦ adam.cor_1_grad μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
      hlr hβ1 hβ2 hα hβ₁_0 hβ₁_1 hβ₂_0 hβ₂_1 hvStar θ (hD θ)⟩

/-! ### Diminishing learning rate rule -/

private lemma diminishingLr_of_one_le (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    diminishingLr a k = (k : ℝ) ^ (-a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp

private lemma diminishingBeta1_of_one_le (b₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    diminishingBeta1 b₁ k = 1 - (k : ℝ) ^ (-b₁) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp

private lemma diminishingBeta1_eq_div {b₁ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    diminishingBeta1 b₁ k = ((k : ℝ) ^ b₁ - 1) / (k : ℝ) ^ b₁ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : (k : ℝ) ^ b₁ ≠ 0 := (Real.rpow_pos_of_pos hk0 b₁).ne'
  rw [diminishingBeta1_of_one_le b₁ hk, Real.rpow_neg hk0.le]
  field_simp [hx0]

private lemma diminishing_d2_coeff_le {a b₁ b₂ vStar : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hv : 0 < vStar) {k : ℕ} (hk : 2 ≤ k) :
    diminishingLr a k * Real.sqrt (1 - diminishingBeta2 b₂ k ^ (k + 1)) /
        (2 * Real.sqrt vStar * diminishingBeta1 b₁ k *
          (1 - diminishingBeta1 b₁ k ^ (k + 1))) ≤
      1 / (2 * Real.sqrt vStar * ((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) := by
  have hk1 : 1 ≤ k := by omega
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < k := by positivity
  set β := diminishingBeta1 b₁ k
  have hβ_pos : 0 < β := diminishingBeta1_pos_of_two_le hb₁ hk
  have hβ_lt : β < 1 := diminishingBeta1_lt_one b₁ k
  have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hpow : 1 - β ≤ 1 - β ^ (k + 1) := by
    simpa only [pow_one] using
      sub_le_sub_left (pow_le_pow_of_le_one hβ_pos.le hβ_lt.le (Nat.succ_pos k)) 1
  have hnum_eq : diminishingLr a k * Real.sqrt (1 - diminishingBeta2 b₂ k ^ (k + 1)) =
      (k : ℝ) ^ (-a - b₂ / 2) := by
    rw [diminishingLr_of_one_le a hk1, one_sub_diminishingBeta2_pow_succ hb₂ hk1,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hk0.le, ← Real.rpow_add hk0]
    congr 1
    ring
  rw [hnum_eq]
  have hv2 : 0 < 2 * Real.sqrt vStar * β := by positivity
  have hstep1 : (k : ℝ) ^ (-a - b₂ / 2) / (2 * Real.sqrt vStar * β * (1 - β ^ (k + 1))) ≤
      (k : ℝ) ^ (-a - b₂ / 2) / (2 * Real.sqrt vStar * β * (1 - β)) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hk0.le _) (mul_pos hv2 h1β)
      (mul_le_mul_of_nonneg_left hpow hv2.le)
  refine hstep1.trans_eq ?_
  have hxm : 0 < (k : ℝ) ^ b₁ - 1 := sub_pos.mpr (Real.one_lt_rpow hk_gt1 hb₁)
  have hβ_prod : β * (1 - β) = ((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (-2 * b₁) := by
    have hβ_def : β = 1 - (k : ℝ) ^ (-b₁) := diminishingBeta1_of_one_le b₁ hk1
    have h1_sub : 1 - β = (k : ℝ) ^ (-b₁) := by linarith
    have hinv_mul : (k : ℝ) ^ b₁ * (k : ℝ) ^ (-b₁) = 1 := by
      rw [← Real.rpow_add hk0, add_neg_cancel, Real.rpow_zero]
    have hsq_neg : (k : ℝ) ^ (-b₁) * (k : ℝ) ^ (-b₁) = (k : ℝ) ^ (-2 * b₁) := by
      rw [← Real.rpow_add hk0]
      congr 1
      ring
    calc
      β * (1 - β)
          = ((k : ℝ) ^ b₁ * (k : ℝ) ^ (-b₁) - (k : ℝ) ^ (-b₁)) * (k : ℝ) ^ (-b₁) := by
            rw [hinv_mul, h1_sub, ← hβ_def]
      _ = ((k : ℝ) ^ b₁ - 1) * ((k : ℝ) ^ (-b₁) * (k : ℝ) ^ (-b₁)) := by ring
      _ = ((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (-2 * b₁) := by rw [hsq_neg]
  rw [mul_assoc (2 * Real.sqrt vStar) β (1 - β), hβ_prod]
  have hden1 : 2 * Real.sqrt vStar * (((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (-2 * b₁)) ≠ 0 :=
    (mul_pos (by positivity) (mul_pos hxm (Real.rpow_pos_of_pos hk0 _))).ne'
  have hden2 : 2 * Real.sqrt vStar * ((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁) ≠ 0 :=
    (mul_pos (mul_pos (by positivity) hxm) (Real.rpow_pos_of_pos hk0 _)).ne'
  rw [div_eq_div_iff hden1 hden2]
  have hexp : (k : ℝ) ^ (-a - b₂ / 2) * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁) =
      (k : ℝ) ^ (-2 * b₁) := by
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  calc
    (k : ℝ) ^ (-a - b₂ / 2) *
        (2 * Real.sqrt vStar * ((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁))
        = 2 * Real.sqrt vStar * ((k : ℝ) ^ b₁ - 1) *
            ((k : ℝ) ^ (-a - b₂ / 2) * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) := by ring
    _ = 2 * Real.sqrt vStar * ((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (-2 * b₁) := by rw [hexp]
    _ = 1 * (2 * Real.sqrt vStar * (((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (-2 * b₁))) := by ring

/-- First-moment bound under the diminishing learning rate and decay schedule (`\label{d1}`,
`arXiv:2206.13290v1` lines 566--576 and 1679--1705) for all `k ≥ 2` (`1^{b_1} - 1 = 0` at
`k = 1`). Holds for arbitrary `a : ℝ` and `θ_star ∈ ℝ^d`. -/
theorem StochasticAdam.thm_d1_firstMoment [NeZero d]
    {σ G B D a b₁ b₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = diminishingLr a) (hβ1 : adam.beta1 = diminishingBeta1 b₁)
    (hβ2 : adam.beta2 = diminishingBeta2 b₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hvStar : 0 < adam.secondMomentInf) (θ_star : EuclideanSpace ℝ (Fin d))
    (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D) {k : ℕ} (hk : 2 ≤ k) :
    ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
          (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
          (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) *
        (σ ^ 2 / b + G ^ 2) +
      1 / ((k : ℝ) ^ b₁ - 1) * D * G +
      1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have hk1 : 1 ≤ k := by omega
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < k := by positivity
  have hlr_pos : 0 < adam.lr k := by
    rw [hlr, diminishingLr_of_one_le a hk1]
    exact Real.rpow_pos_of_pos hk0 (-a)
  have hlem := adam.lem_2_1_1 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    (fun j ↦ by rw [hβ1]; exact diminishingBeta1_nonneg hb₁ j)
    (fun j ↦ by rw [hβ1]; exact diminishingBeta1_lt_one b₁ j)
    (fun j ↦ by rw [hβ2]; exact diminishingBeta2_nonneg hb₂ j)
    (fun j ↦ by rw [hβ2]; exact diminishingBeta2_lt_one hb₂ j)
    hvStar k hlr_pos (by rw [hβ1]; exact diminishingBeta1_pos_of_two_le hb₁ hk) θ_star hD
  have hcomm : (∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ) =
      ∫ ω, ⟪adam.params k ω - θ_star, adam.firstMoment k ω⟫_ℝ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_comm _ _)
  rw [hcomm]
  rw [hlr, hβ1, hβ2] at hlem
  have hx0 : (k : ℝ) ^ b₁ ≠ 0 := (Real.rpow_pos_of_pos hk0 b₁).ne'
  have hxm : (k : ℝ) ^ b₁ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hk_gt1 hb₁)).ne'
  have hv4 : adam.secondMomentInf ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hvStar _).ne'
  have ht1 : D * adam.gradSqSup ^ ((1 : ℝ) / 4) /
      (adam.secondMomentInf ^ ((1 : ℝ) / 4) * diminishingBeta1 b₁ k) =
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
        (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) := by
    rw [diminishingBeta1_eq_div hk1]
    field_simp [hx0, hxm, hv4]
  have ht2 : diminishingLr a k * Real.sqrt (1 - diminishingBeta2 b₂ k ^ (k + 1)) /
      (2 * Real.sqrt adam.secondMomentInf * diminishingBeta1 b₁ k *
        (1 - diminishingBeta1 b₁ k ^ (k + 1))) * (σ ^ 2 / b + G ^ 2) ≤
      1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
        (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) * (σ ^ 2 / b + G ^ 2) :=
    mul_le_mul_of_nonneg_right (diminishing_d2_coeff_le hb₁ hb₂ hvStar hk) (by positivity)
  have ht3 : D * G * ((1 - diminishingBeta1 b₁ k) / diminishingBeta1 b₁ k) =
      1 / ((k : ℝ) ^ b₁ - 1) * D * G := by
    rw [diminishingBeta1_eq_div hk1]
    field_simp [hx0, hxm]
    ring
  have ht4 : (1 - diminishingBeta1 b₁ k) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) =
      1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
    rw [diminishingBeta1_of_one_le b₁ hk1, sub_sub_cancel, Real.rpow_neg hk0.le, inv_eq_one_div]
  rw [ht1, ht3, ht4] at hlem
  linarith

/-- Full-gradient bound under the diminishing schedule via Lemma A.5 with repaired exponent
`2 * b_1` (`\label{d1}`, `arXiv:2206.13290v1` lines 578--592 and 1707--1729; see
`erratum_diminishing_exponent_repaired`). -/
theorem StochasticAdam.thm_d1_grad_repaired [NeZero d]
    {σ G B D a b₁ b₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = diminishingLr a) (hβ1 : adam.beta1 = diminishingBeta1 b₁)
    (hβ2 : adam.beta2 = diminishingBeta2 b₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hvStar : 0 < adam.secondMomentInf) (θ : EuclideanSpace ℝ (Fin d))
    (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) {k : ℕ} (hk : 2 ≤ k) :
    ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
          (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
          (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) *
        (σ ^ 2 / b + G ^ 2) +
      1 / ((k : ℝ) ^ b₁ - 1) * D * G +
      1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) +
      ((k : ℝ) ^ (2 * b₁) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) *
        D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have : Nonempty Ω := Measure.nonempty_of_neZero μ
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 0 ω₀)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hBatchNorm 0 ω₀)
  have hk1 : 1 ≤ k := by omega
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < k := by positivity
  have hlr_pos : 0 < adam.lr k := by
    rw [hlr, diminishingLr_of_one_le a hk1]
    exact Real.rpow_pos_of_pos hk0 (-a)
  have hlem := adam.lem_3 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    (fun j ↦ by rw [hβ1]; exact diminishingBeta1_nonneg hb₁ j)
    (fun j ↦ by rw [hβ1]; exact diminishingBeta1_lt_one b₁ j)
    (fun j ↦ by rw [hβ2]; exact diminishingBeta2_nonneg hb₂ j)
    (fun j ↦ by rw [hβ2]; exact diminishingBeta2_lt_one hb₂ j)
    hvStar k hlr_pos (by rw [hβ1]; exact diminishingBeta1_pos_of_two_le hb₁ hk) θ hD
  have hcomm : (∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ) =
      ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_comm _ _)
  rw [hcomm]
  rw [hlr, hβ1, hβ2] at hlem
  have hx_pos : 0 < (k : ℝ) ^ b₁ := Real.rpow_pos_of_pos hk0 b₁
  have hx0 : (k : ℝ) ^ b₁ ≠ 0 := hx_pos.ne'
  have hxm : (k : ℝ) ^ b₁ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hk_gt1 hb₁)).ne'
  have hv4 : adam.secondMomentInf ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hvStar _).ne'
  have ht1 : D * adam.gradSqSup ^ ((1 : ℝ) / 4) /
      (adam.secondMomentInf ^ ((1 : ℝ) / 4) * diminishingBeta1 b₁ k) =
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
        (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) := by
    rw [diminishingBeta1_eq_div hk1]
    field_simp [hx0, hxm, hv4]
  have ht2 : diminishingLr a k * Real.sqrt (1 - diminishingBeta2 b₂ k ^ (k + 1)) /
      (2 * Real.sqrt adam.secondMomentInf * diminishingBeta1 b₁ k *
        (1 - diminishingBeta1 b₁ k ^ (k + 1))) * (σ ^ 2 / b + G ^ 2) ≤
      1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
        (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) * (σ ^ 2 / b + G ^ 2) :=
    mul_le_mul_of_nonneg_right (diminishing_d2_coeff_le hb₁ hb₂ hvStar hk) (by positivity)
  have ht3 : D * G * ((1 - diminishingBeta1 b₁ k) / diminishingBeta1 b₁ k) =
      1 / ((k : ℝ) ^ b₁ - 1) * D * G := by
    rw [diminishingBeta1_eq_div hk1]
    field_simp [hx0, hxm]
    ring
  have ht5 : D * (1 / diminishingBeta1 b₁ k + 2 * (1 - diminishingBeta1 b₁ k)) *
      (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) =
      ((k : ℝ) ^ (2 * b₁) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) *
        D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
    have hcoeff : 1 / diminishingBeta1 b₁ k + 2 * (1 - diminishingBeta1 b₁ k) =
        ((k : ℝ) ^ (2 * b₁) + 2 * (k : ℝ) ^ b₁ - 2) /
          ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) := by
      rw [diminishingBeta1_of_one_le b₁ hk1, sub_sub_cancel, one_div]
      exact erratum_diminishing_exponent_repaired hb₁ hk
    rw [hcoeff]
    ring
  have hd4_nn : 0 ≤ 1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) :=
    mul_nonneg (mul_nonneg (one_div_nonneg.mpr hx_pos.le) hD0)
      (add_nonneg hB0 (Real.sqrt_nonneg _))
  rw [ht1, ht3, ht5] at hlem
  linarith

omit [NeZero b] [MeasurableSpace Ξ] in
/-- Literal compiled full-gradient bound in `\label{d1}` (`arXiv:2206.13290v1` lines 578--592)
with numerator `k^{b_1^2} + 2 k^{b_1} - 2` for all `k ≥ 2`: although the proof step on line 1727
conflated `k^{2 b_1}` with `k^{b_1^2}`, the compiled inequality itself holds because `D_1 ≥ D * G`
and `D_2, D_3, D_4, D_5 ≥ 0` for `k ≥ 2`. -/
theorem StochasticAdam.thm_d1_grad [NeZero d]
    {G B D b₁ b₂ : ℝ} (σ a : ℝ)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ2 : adam.beta2 = diminishingBeta2 b₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hvStar : 0 < adam.secondMomentInf) (θ : EuclideanSpace ℝ (Fin d))
    (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) {k : ℕ} (hk : 2 ≤ k) :
    ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
          (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
          (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) *
        (σ ^ 2 / b + G ^ 2) +
      1 / ((k : ℝ) ^ b₁ - 1) * D * G +
      1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) +
      ((k : ℝ) ^ (b₁ ^ 2) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) *
        D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have : Nonempty Ω := Measure.nonempty_of_neZero μ
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 0 ω₀)
  have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hGradNorm 0 ω₀)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hBatchNorm 0 ω₀)
  have hlhs : ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤ D * G :=
    (abs_le.mp (abs_integral_grad_inner_le adam μ f hGradNorm θ hD k)).2
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < k := by positivity
  have hx1 : 1 < (k : ℝ) ^ b₁ := Real.one_lt_rpow hk_gt1 hb₁
  have hx_pos : 0 < (k : ℝ) ^ b₁ := by linarith
  have hxm_pos : 0 < (k : ℝ) ^ b₁ - 1 := by linarith
  have hx_sq1 : 1 < (k : ℝ) ^ (b₁ ^ 2) := Real.one_lt_rpow hk_gt1 (sq_pos_of_pos hb₁)
  have hvM : adam.secondMomentInf ≤ adam.gradSqSup :=
    adam.secondMomentInf_le_gradSqSup
      (fun j ↦ by rw [hβ2]; exact diminishingBeta2_nonneg hb₂ j)
      (fun j ↦ by rw [hβ2]; exact (diminishingBeta2_lt_one hb₂ j).le) hBatchNorm
  have hv4_pos : 0 < adam.secondMomentInf ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hvStar _
  have hv4_le : adam.secondMomentInf ^ ((1 : ℝ) / 4) ≤ adam.gradSqSup ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hvStar.le hvM (by norm_num)
  have hratio_ge1 : 1 ≤ adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
      (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) := by
    rw [one_le_div (mul_pos hv4_pos hxm_pos)]
    exact mul_le_mul hv4_le (by linarith) hxm_pos.le (hv4_pos.le.trans hv4_le)
  have hG_le_sqrt : G ≤ Real.sqrt (σ ^ 2 / b + G ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hG0]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity : 0 ≤ σ ^ 2 / (b : ℝ)))
  have hd1_ge : D * G ≤ D * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
      (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) := by
    calc
      D * G = D * 1 * G := by ring
      _ ≤ D * (adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
            (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1))) *
            Real.sqrt (σ ^ 2 / b + G ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio_ge1 hD0) hG_le_sqrt hG0
            (mul_nonneg hD0 (by linarith))
      _ = D * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
            (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
            Real.sqrt (σ ^ 2 / b + G ^ 2) := by ring
  have hd2_nn : 0 ≤ 1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
      (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) * (σ ^ 2 / b + G ^ 2) := by
    have hden : 0 < 2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
        (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁) :=
      mul_pos (mul_pos (by positivity) hxm_pos) (Real.rpow_pos_of_pos hk0 _)
    exact mul_nonneg (one_div_nonneg.mpr hden.le) (by positivity)
  have hd3_nn : 0 ≤ 1 / ((k : ℝ) ^ b₁ - 1) * D * G :=
    mul_nonneg (mul_nonneg (one_div_nonneg.mpr hxm_pos.le) hD0) hG0
  have hd4_nn : 0 ≤ 1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) :=
    mul_nonneg (mul_nonneg (one_div_nonneg.mpr hx_pos.le) hD0)
      (add_nonneg hB0 (Real.sqrt_nonneg _))
  have hd5_nn : 0 ≤ ((k : ℝ) ^ (b₁ ^ 2) + 2 * (k : ℝ) ^ b₁ - 2) /
      ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) (mul_pos hx_pos hxm_pos).le) hD0)
      (add_nonneg hB0 (Real.sqrt_nonneg _))
  linarith

/-- Combined finite-step performance bounds under the diminishing learning rate and decay schedule
(`\label{d1}`, `arXiv:2206.13290v1` lines 564--594) for all `k ≥ 2`. -/
theorem StochasticAdam.thm_d1 [NeZero d]
    {σ G B a b₁ b₂ : ℝ} {D : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = diminishingLr a) (hβ1 : adam.beta1 = diminishingBeta1 b₁)
    (hβ2 : adam.beta2 = diminishingBeta2 b₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hvStar : 0 < adam.secondMomentInf)
    (hD : ∀ θ' j ω, ‖adam.params j ω - θ'‖ ≤ D θ') (θ_star : EuclideanSpace ℝ (Fin d)) :
    (∀ k : ℕ, 2 ≤ k →
      ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
        D θ_star * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
            (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
          Real.sqrt (σ ^ 2 / b + G ^ 2) +
        1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
            (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) *
          (σ ^ 2 / b + G ^ 2) +
        1 / ((k : ℝ) ^ b₁ - 1) * D θ_star * G +
        1 / (k : ℝ) ^ b₁ * D θ_star * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) ∧
    (∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ), 2 ≤ k →
      ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
        D θ * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
            (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
          Real.sqrt (σ ^ 2 / b + G ^ 2) +
        1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
            (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) *
          (σ ^ 2 / b + G ^ 2) +
        1 / ((k : ℝ) ^ b₁ - 1) * D θ * G +
        1 / (k : ℝ) ^ b₁ * D θ * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) +
        ((k : ℝ) ^ (b₁ ^ 2) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) *
          D θ * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
  ⟨fun _ hk ↦ adam.thm_d1_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hlr hβ1 hβ2 hb₁ hb₂ hvStar θ_star (hD θ_star) hk,
    fun θ _ hk ↦ adam.thm_d1_grad μ f σ a hGradNorm hBatchNorm hβ2 hb₁ hb₂ hvStar θ (hD θ) hk⟩

private lemma tendsto_nat_rpow_neg {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-p)) atTop (𝓝 0) := by
  simpa only [Function.comp_def] using (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

private lemma tendsto_inv_one_sub_rpow_neg {b₁ : ℝ} (hb₁ : 0 < b₁) :
    Tendsto (fun k : ℕ ↦ (1 - (k : ℝ) ^ (-b₁))⁻¹) atTop (𝓝 1) := by
  have hsub : Tendsto (fun k : ℕ ↦ 1 - (k : ℝ) ^ (-b₁)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_nat_rpow_neg hb₁)
  simpa only [inv_one] using hsub.inv₀ one_ne_zero

private lemma tendsto_rpow_div_rpow_sub_one {b₁ : ℝ} (hb₁ : 0 < b₁) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ b₁ / ((k : ℝ) ^ b₁ - 1)) atTop (𝓝 1) := by
  refine (tendsto_inv_one_sub_rpow_neg hb₁).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < k := by positivity
  have hx0 : (k : ℝ) ^ b₁ ≠ 0 := (Real.rpow_pos_of_pos hk0 b₁).ne'
  have hxm : (k : ℝ) ^ b₁ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hk_gt1 hb₁)).ne'
  rw [Real.rpow_neg hk0.le]
  field_simp [hx0, hxm]

private lemma tendsto_diminishing_d2_coeff {a b₁ b₂ vStar : ℝ} (hb₁ : 0 < b₁)
    (hab : 0 < a - b₁ + b₂ / 2) :
    Tendsto (fun k : ℕ ↦
      1 / (2 * Real.sqrt vStar * ((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ ↦
      (2 * Real.sqrt vStar)⁻¹ * (1 - (k : ℝ) ^ (-b₁))⁻¹ * (k : ℝ) ^ (-(a - b₁ + b₂ / 2)))
      atTop (𝓝 0) := by
    simpa only [mul_one, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_one_sub_rpow_neg hb₁)).mul (tendsto_nat_rpow_neg hab)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < k := by positivity
  have hxm : (k : ℝ) ^ b₁ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hk_gt1 hb₁)).ne'
  have hinv_mul : (k : ℝ) ^ b₁ * (k : ℝ) ^ (-b₁) = 1 := by
    rw [← Real.rpow_add hk0, add_neg_cancel, Real.rpow_zero]
  have hexp : (k : ℝ) ^ b₁ * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁) =
      (k : ℝ) ^ (a - b₁ + b₂ / 2) := by
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  have hden_eq : ((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁) =
      (1 - (k : ℝ) ^ (-b₁)) * (k : ℝ) ^ (a - b₁ + b₂ / 2) := by
    calc
      ((k : ℝ) ^ b₁ - 1) * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)
          = ((k : ℝ) ^ b₁ - 1) * 1 * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁) := by ring
      _ = ((k : ℝ) ^ b₁ - 1) * ((k : ℝ) ^ b₁ * (k : ℝ) ^ (-b₁)) *
            (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁) := by rw [hinv_mul]
      _ = ((k : ℝ) ^ b₁ * (k : ℝ) ^ (-b₁) - (k : ℝ) ^ (-b₁)) *
            ((k : ℝ) ^ b₁ * (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) := by ring
      _ = (1 - (k : ℝ) ^ (-b₁)) * (k : ℝ) ^ (a - b₁ + b₂ / 2) := by rw [hinv_mul, hexp]
  conv_rhs =>
    rw [mul_assoc (2 * Real.sqrt vStar), hden_eq, one_div, mul_inv (2 * Real.sqrt vStar),
      mul_inv (1 - (k : ℝ) ^ (-b₁)), ← Real.rpow_neg hk0.le, ← mul_assoc]

private lemma tendsto_inv_rpow_sub_one {b₁ : ℝ} (hb₁ : 0 < b₁) :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) ^ b₁ - 1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-b₁) * (1 - (k : ℝ) ^ (-b₁))⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nat_rpow_neg hb₁).mul (tendsto_inv_one_sub_rpow_neg hb₁)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < k := by positivity
  have hx0 : (k : ℝ) ^ b₁ ≠ 0 := (Real.rpow_pos_of_pos hk0 b₁).ne'
  have hxm : (k : ℝ) ^ b₁ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hk_gt1 hb₁)).ne'
  rw [Real.rpow_neg hk0.le]
  field_simp [hx0, hxm]

private lemma tendsto_inv_rpow {b₁ : ℝ} (hb₁ : 0 < b₁) :
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) ^ b₁) atTop (𝓝 0) := by
  refine (tendsto_nat_rpow_neg hb₁).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_neg hk0.le, one_div]

private lemma tendsto_diminishing_d5_coeff {b₁ : ℝ} (hb₁ : 0 < b₁) :
    Tendsto (fun k : ℕ ↦
      ((k : ℝ) ^ (2 * b₁) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ ↦ (1 - (k : ℝ) ^ (-b₁))⁻¹ + 2 * (k : ℝ) ^ (-b₁)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_inv_one_sub_rpow_neg hb₁).add (tendsto_const_nhds.mul (tendsto_nat_rpow_neg hb₁))
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  exact erratum_diminishing_exponent_repaired hb₁ hk

omit [NeZero b] in
private lemma tendsto_diminishing_firstMoment_rhs {D M vStar σ G B a b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hab : 0 < a - b₁ + b₂ / 2) :
    Tendsto (fun k : ℕ ↦
      D * M ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
          (vStar ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      1 / (2 * Real.sqrt vStar * ((k : ℝ) ^ b₁ - 1) *
          (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) *
        (σ ^ 2 / b + G ^ 2) +
      1 / ((k : ℝ) ^ b₁ - 1) * D * G +
      1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) atTop
      (𝓝 (D * M ^ ((1 : ℝ) / 4) / vStar ^ ((1 : ℝ) / 4) *
        Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
  have ht1 : Tendsto (fun k : ℕ ↦
      D * M ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
          (vStar ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
        Real.sqrt (σ ^ 2 / b + G ^ 2)) atTop
      (𝓝 (D * M ^ ((1 : ℝ) / 4) / vStar ^ ((1 : ℝ) / 4) *
        Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
    have hmul : Tendsto (fun k : ℕ ↦
        (D * M ^ ((1 : ℝ) / 4) / vStar ^ ((1 : ℝ) / 4) * Real.sqrt (σ ^ 2 / b + G ^ 2)) *
          ((k : ℝ) ^ b₁ / ((k : ℝ) ^ b₁ - 1))) atTop
        (𝓝 (D * M ^ ((1 : ℝ) / 4) / vStar ^ ((1 : ℝ) / 4) *
          Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
      simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_rpow_div_rpow_sub_one hb₁)
    refine hmul.congr fun k ↦ ?_
    rw [mul_right_comm, div_mul_div_comm]
  have ht2 : Tendsto (fun k : ℕ ↦
      1 / (2 * Real.sqrt vStar * ((k : ℝ) ^ b₁ - 1) *
          (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) * (σ ^ 2 / b + G ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_diminishing_d2_coeff (vStar := vStar) hb₁ hab).mul tendsto_const_nhds
  have ht3 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) ^ b₁ - 1) * D * G) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_inv_rpow_sub_one hb₁).mul tendsto_const_nhds).mul
      tendsto_const_nhds
  have ht4 : Tendsto (fun k : ℕ ↦
      1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_inv_rpow hb₁).mul tendsto_const_nhds).mul
      tendsto_const_nhds
  simpa only [add_zero] using ((ht1.add ht2).add ht3).add ht4

/-- Asymptotic `limsup` bound on `𝔼[⟪m_k, θ_k - θ★⟫]` under the diminishing learning rate and decay
schedule (`\label{cor:2}`, `arXiv:2206.13290v1` lines 600--606 and 1732--1743). -/
theorem StochasticAdam.cor_2_firstMoment [NeZero d]
    {σ G B D a b₁ b₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = diminishingLr a) (hβ1 : adam.beta1 = diminishingBeta1 b₁)
    (hβ2 : adam.beta2 = diminishingBeta2 b₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hab : 0 < a - b₁ + b₂ / 2) (hvStar : 0 < adam.secondMomentInf)
    (θ_star : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ_star‖ ≤ D) :
    Filter.limsup (fun k ↦ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ) atTop ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) / adam.secondMomentInf ^ ((1 : ℝ) / 4) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) := by
  have hlow : ∀ k, -(D * B) ≤ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ :=
    fun k ↦ (abs_le.mp (abs_integral_firstMoment_inner_le adam μ
      (fun j ↦ by rw [hβ1]; exact diminishingBeta1_nonneg hb₁ j)
      (fun j ↦ by rw [hβ1]; exact (diminishingBeta1_lt_one b₁ j).le) hBatchNorm θ_star hD k)).1
  have hle : ∀ᶠ k in atTop, ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
          (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
          (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) *
        (σ ^ 2 / b + G ^ 2) +
      1 / ((k : ℝ) ^ b₁ - 1) * D * G +
      1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact adam.thm_d1_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
      hlr hβ1 hβ2 hb₁ hb₂ hvStar θ_star hD hk
  exact limsup_le_of_eventually_le_tendsto hlow hle
    (tendsto_diminishing_firstMoment_rhs (b := b) hb₁ hab)

/-- Asymptotic `limsup` bound on `𝔼[⟪∇f(θ_k), θ_k - θ⟫]` under the diminishing learning rate and
decay schedule (`\label{cor:2}`, `arXiv:2206.13290v1` lines 607--618 and 1732--1743). -/
theorem StochasticAdam.cor_2_grad [NeZero d]
    {σ G B D a b₁ b₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = diminishingLr a) (hβ1 : adam.beta1 = diminishingBeta1 b₁)
    (hβ2 : adam.beta2 = diminishingBeta2 b₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hab : 0 < a - b₁ + b₂ / 2) (hvStar : 0 < adam.secondMomentInf)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) :
    Filter.limsup (fun k ↦ ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ) atTop ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) / adam.secondMomentInf ^ ((1 : ℝ) / 4) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have hlow : ∀ k, -(D * G) ≤ ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ :=
    fun k ↦ (abs_le.mp (abs_integral_grad_inner_le adam μ f hGradNorm θ hD k)).1
  have hle : ∀ᶠ k in atTop, ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ b₁ /
          (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ b₁ - 1)) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ b₁ - 1) *
          (k : ℝ) ^ (a + b₂ / 2 - 2 * b₁)) *
        (σ ^ 2 / b + G ^ 2) +
      1 / ((k : ℝ) ^ b₁ - 1) * D * G +
      1 / (k : ℝ) ^ b₁ * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) +
      ((k : ℝ) ^ (2 * b₁) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) *
        D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact adam.thm_d1_grad_repaired μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
      hlr hβ1 hβ2 hb₁ hb₂ hvStar θ hD hk
  have ht5 : Tendsto (fun k : ℕ ↦
      ((k : ℝ) ^ (2 * b₁) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) *
        D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) atTop
      (𝓝 (D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)))) := by
    simpa only [one_mul] using
      ((tendsto_diminishing_d5_coeff hb₁).mul tendsto_const_nhds).mul tendsto_const_nhds
  exact limsup_le_of_eventually_le_tendsto hlow hle
    ((tendsto_diminishing_firstMoment_rhs (b := b) hb₁ hab).add ht5)

/-- Combined asymptotic `limsup` performance bounds under the diminishing learning rate and decay
schedule (`\label{cor:2}`, `arXiv:2206.13290v1` lines 598--619). -/
theorem StochasticAdam.cor_2 [NeZero d]
    {σ G B a b₁ b₂ : ℝ} {D : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hlr : adam.lr = diminishingLr a) (hβ1 : adam.beta1 = diminishingBeta1 b₁)
    (hβ2 : adam.beta2 = diminishingBeta2 b₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hab : 0 < a - b₁ + b₂ / 2) (hvStar : 0 < adam.secondMomentInf)
    (hD : ∀ θ' j ω, ‖adam.params j ω - θ'‖ ≤ D θ') (θ_star : EuclideanSpace ℝ (Fin d)) :
    (Filter.limsup (fun k ↦ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - θ_star⟫_ℝ ∂μ) atTop ≤
      D θ_star * adam.gradSqSup ^ ((1 : ℝ) / 4) / adam.secondMomentInf ^ ((1 : ℝ) / 4) *
        Real.sqrt (σ ^ 2 / b + G ^ 2)) ∧
    (∀ θ : EuclideanSpace ℝ (Fin d),
      Filter.limsup (fun k ↦ ∫ ω, ⟪gradient f (adam.params k ω), adam.params k ω - θ⟫_ℝ ∂μ)
          atTop ≤
        D θ * adam.gradSqSup ^ ((1 : ℝ) / 4) / adam.secondMomentInf ^ ((1 : ℝ) / 4) *
          Real.sqrt (σ ^ 2 / b + G ^ 2) +
        D θ * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) :=
  ⟨adam.cor_2_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
      hlr hβ1 hβ2 hb₁ hb₂ hab hvStar θ_star (hD θ_star),
    fun θ ↦ adam.cor_2_grad μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
      hlr hβ1 hβ2 hb₁ hb₂ hab hvStar θ (hD θ)⟩

end ScheduleTheorems

end Papers.arxiv_2206_13290
