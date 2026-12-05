module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Van Dung Nguyen and Nguyen The Vinh,
"A Tseng type stochastic forward-backward algorithm for monotone inclusions", arXiv:2202.09759 (v1),
https://arxiv.org/abs/2202.09759. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_09759.Preliminaries

/-!
# Stochastic Tseng Forward-Backward Algorithm and Almost-Sure Convergence

This module formalizes Assumption 3.1, Algorithm 3.2, Lemma 3.4, Theorem 3.5, and Remark 3.6(1)
of Nguyen and Vinh (`arXiv:2202.09759v1`), establishing almost-sure weak convergence in the
general monotone setting and almost-sure strong convergence to the unique solution when either
operator is uniformly monotone.

## Main declarations

* `StandingAssumptions`: Assumption 3.1: maximal monotonicity of `A`,
  monotonicity and `L`-Lipschitz continuity of `B`, and nonemptiness of `zer(A + B)`.
* `inertialParam`, `inertialParam_mul_norm_le`: inertial step rule and bound
  `α_n * ‖x_n - x_{n-1}‖ ≤ ε_n`.
* `StochasticTsengFB`: Algorithm 3.2 stochastic forward-backward-forward
  iteration with inertial extrapolation and conditional unbiasedness.
* `one_step_norm_sq_bound`: Lemma 3.4, the pointwise one-step Lyapunov
  descent inequality.
* `condExp_norm_sq_le_of_modulus`: one-step conditional expectation inequality (`\eqref{eq20}`).
* `ae_tendsto_toWeakSpace_zeroSet`: Theorem 3.5(i), almost-sure weak
  convergence to a `zer(A + B)`-valued measurable random variable.
* `ae_tendsto_unique_zeroSet_of_uniformlyMonotone`: Theorem 3.5(ii),
  almost-sure strong convergence to the unique solution under uniform monotonicity.
* `ae_summable_weighted_sq_of_bounded_condExp`: Remark 3.6(1) sufficient condition for
  weighted error summability.

## Source correspondence

* `main.tex`, Section 3:
  * Assumption 3.1: `StandingAssumptions`.
  * Algorithm 3.2: `inertialParam`,
    `StochasticTsengFB`.
  * Remark 3.3(4): `inertialParam_mul_norm_le`.
  * Lemma 3.4: `one_step_norm_sq_bound`.
  * Theorem 3.5(i):
    `ae_tendsto_toWeakSpace_zeroSet`.
  * Theorem 3.5(ii):
    `ae_tendsto_unique_zeroSet_of_uniformlyMonotone`.
  * Remark 3.6(1): `ae_summable_weighted_sq_of_bounded_condExp`.

## Formalization Notes

None.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2202_09759

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Standing assumptions**: `B : H → H` is monotone and `L`-Lipschitz,
`A : H → Set H` is maximally monotone, and `zer(A + B)` is nonempty. -/
structure StandingAssumptions (A : H → Set H) (B : H → H) (L : ℝ≥0) : Prop where
  /-- `(A1)`: `B` is monotone on `H`. -/
  B_mono : IsMonotoneOperator B
  /-- `(A1)`: `B` is `L`-Lipschitz continuous on `H`. -/
  B_lip : LipschitzWith L B
  /-- `(A2)`: `A` is maximally monotone on `H`. -/
  A_maxMono : MonotoneOperator.IsMaximalMonotone A
  /-- `(A3)`: the solution set `zer(A + B)` is nonempty. -/
  sol_nonempty : (MonotoneOperator.zeroSet
    (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty

/-- **Inertial extrapolation parameter rule**: returns `θ` when
`xCurr = xPrev`, and `min (eps / ‖xCurr - xPrev‖) θ` otherwise. -/
noncomputable def inertialParam (θ eps : ℝ) (xCurr xPrev : H) : ℝ :=
  by classical exact if xCurr = xPrev then θ else min (eps / ‖xCurr - xPrev‖) θ

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem inertialParam_def (θ eps : ℝ) (xCurr xPrev : H) :
    inertialParam θ eps xCurr xPrev =
      by classical exact if xCurr = xPrev then θ else min (eps / ‖xCurr - xPrev‖) θ := by
  rw [inertialParam]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
@[simp] theorem inertialParam_self (θ eps : ℝ) (x : H) :
    inertialParam θ eps x x = θ := by
  classical simp [inertialParam]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem inertialParam_of_ne (θ eps : ℝ) {xCurr xPrev : H} (h : xCurr ≠ xPrev) :
    inertialParam θ eps xCurr xPrev = min (eps / ‖xCurr - xPrev‖) θ := by
  classical simp [inertialParam, h]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem inertialParam_nonneg {θ eps : ℝ} (hθ : 0 ≤ θ) (heps : 0 ≤ eps) (xCurr xPrev : H) :
    0 ≤ inertialParam θ eps xCurr xPrev := by
  classical
  simp only [inertialParam]
  split_ifs with h
  · exact hθ
  · exact le_min (div_nonneg heps (norm_nonneg _)) hθ

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem inertialParam_le {θ eps : ℝ} (xCurr xPrev : H) :
    inertialParam θ eps xCurr xPrev ≤ θ := by
  classical
  simp only [inertialParam]
  split_ifs with h
  · exact le_rfl
  · exact min_le_right _ _

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- **Inertial step-norm bound**:
`inertialParam θ eps xCurr xPrev * ‖xCurr - xPrev‖ ≤ eps` whenever `0 ≤ eps`. -/
theorem inertialParam_mul_norm_le {θ eps : ℝ} (heps : 0 ≤ eps) (xCurr xPrev : H) :
    inertialParam θ eps xCurr xPrev * ‖xCurr - xPrev‖ ≤ eps := by
  classical
  simp only [inertialParam]
  split_ifs with h
  · subst h
    simp [heps]
  · have hpos : 0 < ‖xCurr - xPrev‖ := norm_sub_pos_iff.2 h
    calc min (eps / ‖xCurr - xPrev‖) θ * ‖xCurr - xPrev‖
        ≤ (eps / ‖xCurr - xPrev‖) * ‖xCurr - xPrev‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le
      _ = eps := div_mul_cancel₀ eps hpos.ne'

/-- **Stochastic Tseng forward-backward-forward algorithm**: packages the
parameters `θ ∈ [0, 1]`, positive step sizes `(λ_n)`, summable nonnegative tolerances `(ε_n)`,
square-integrable adapted processes `(x_n, w_n, y_n, r_n, s_n)` satisfying the recurrence
`\eqref{dka1}`–`\eqref{3.9}`, and conditional unbiasedness `E[s_n | ℱ_n] = B(y_n)` a.s. -/
structure StochasticTsengFB {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace H] [BorelSpace H]
    (A : H → Set H) (B : H → H) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) where
  /-- Inertial extrapolation upper bound `θ ∈ [0, 1]`. -/
  θ : ℝ
  /-- `0 ≤ θ`. -/
  θ_nonneg : 0 ≤ θ
  /-- `θ ≤ 1`. -/
  θ_le_one : θ ≤ 1
  /-- Positive step-size sequence `(λ_n)`. -/
  lam : ℕ → ℝ
  /-- Positivity `0 < λ_n`. -/
  lam_pos : ∀ n, 0 < lam n
  /-- Nonnegative inertial tolerance sequence `(ε_n)`. -/
  eps : ℕ → ℝ
  /-- Nonnegativity `0 ≤ ε_n`. -/
  eps_nonneg : ∀ n, 0 ≤ eps n
  /-- Summability `∑ n, ε_n < ∞`. -/
  eps_summable : Summable eps
  /-- Initial point `x_{-1}`. -/
  xNeg1 : Ω → H
  /-- Main iterate sequence `(x_n)_{n ∈ ℕ}`. -/
  x : ℕ → Ω → H
  /-- Extrapolated iterate sequence `(w_n)_{n ∈ ℕ}`. -/
  w : ℕ → Ω → H
  /-- Resolvent intermediate iterate sequence `(y_n)_{n ∈ ℕ}`. -/
  y : ℕ → Ω → H
  /-- First stochastic operator evaluation `(r_n)_{n ∈ ℕ}`. -/
  r : ℕ → Ω → H
  /-- Second stochastic operator evaluation `(s_n)_{n ∈ ℕ}`. -/
  s : ℕ → Ω → H
  /-- Extrapolation step `w_n = x_n + α_n (x_n - x_{n-1})`. -/
  w_eq : ∀ n ω, w n ω = x n ω +
    inertialParam θ (eps n) (x n ω) (if n = 0 then xNeg1 ω else x (n - 1) ω) •
      (x n ω - (if n = 0 then xNeg1 ω else x (n - 1) ω))
  /-- Forward-backward resolvent step `y_n = J_{λ_n A}(w_n - λ_n r_n)`. -/
  y_eq : ∀ n ω, y n ω = MonotoneOperator.resolvent A (lam n) (w n ω - lam n • r n ω)
  /-- Forward-backward-forward correction step `x_{n+1} = y_n - λ_n (s_n - r_n)`. -/
  x_succ_eq : ∀ n ω, x (n + 1) ω = y n ω - lam n • (s n ω - r n ω)
  /-- Adaptedness of `(x_n)` to `ℱ`. -/
  x_adapted : StronglyAdapted ℱ x
  /-- Adaptedness of `(w_n)` to `ℱ`. -/
  w_adapted : StronglyAdapted ℱ w
  /-- Adaptedness of `(y_n)` to `ℱ`. -/
  y_adapted : StronglyAdapted ℱ y
  /-- Adaptedness of `(r_n)` to `ℱ`. -/
  r_adapted : StronglyAdapted ℱ r
  /-- Measurability of `(s_n)` on `(Ω, mΩ)`. -/
  s_measurable : ∀ n, Measurable (s n)
  /-- Square-integrability of `x_n`. -/
  x_memLp : ∀ n, MemLp (x n) 2 P
  /-- Square-integrability of `w_n`. -/
  w_memLp : ∀ n, MemLp (w n) 2 P
  /-- Square-integrability of `y_n`. -/
  y_memLp : ∀ n, MemLp (y n) 2 P
  /-- Square-integrability of `r_n`. -/
  r_memLp : ∀ n, MemLp (r n) 2 P
  /-- Square-integrability of `s_n`. -/
  s_memLp : ∀ n, MemLp (s n) 2 P
  /-- Unbiasedness `E[s_n | ℱ_n] = B(y_n)` almost surely. -/
  s_unbiased : ∀ n, P[s n | ℱ n] =ᵐ[P] fun ω ↦ B (y n ω)

end Definitions

section PointwiseDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma one_step_norm_sq_eq (B : H → H) (lam : ℝ) (w y r s p : H) :
    ‖(y - lam • (s - r)) - p‖ ^ 2 =
      ‖w - p‖ ^ 2 - ‖w - y‖ ^ 2 + lam ^ 2 * ‖s - r‖ ^ 2 +
        2 * ⟪y - w - lam • (B y - r), y - p⟫_ℝ +
        2 * lam * ⟪B y - s, y - p⟫_ℝ := by
  have h1 : (y - lam • (s - r)) - p = (y - w - lam • (s - r)) + (w - p) := by abel
  have h2 : w - p = (w - y) + (y - p) := by abel
  have hyw : y - w - lam • (s - r) = (y - w) - lam • (s - r) := by abel
  have hsr : y - w - lam • (s - r) = (y - w - lam • (B y - r)) + lam • (B y - s) := by
    rw [smul_sub, smul_sub, smul_sub]; abel
  have hexp1 : ‖(y - w) - lam • (s - r)‖ ^ 2 =
      ‖w - y‖ ^ 2 + lam ^ 2 * ‖s - r‖ ^ 2 - 2 * ⟪y - w, lam • (s - r)⟫_ℝ := by
    rw [norm_sub_sq_real, norm_sub_rev y w, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hexp2 : 2 * ⟪(y - w) - lam • (s - r), w - y⟫_ℝ =
      -2 * ‖w - y‖ ^ 2 + 2 * ⟪y - w, lam • (s - r)⟫_ℝ := by
    have hwy : w - y = -(y - w) := by abel
    rw [inner_sub_left, hwy, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_neg, real_inner_comm (lam • (s - r)) (y - w)]
    ring
  have hexp3 : 2 * ⟪(y - w - lam • (B y - r)) + lam • (B y - s), y - p⟫_ℝ =
      2 * ⟪y - w - lam • (B y - r), y - p⟫_ℝ + 2 * lam * ⟪B y - s, y - p⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  calc ‖(y - lam • (s - r)) - p‖ ^ 2
      = ‖(y - w - lam • (s - r)) + (w - p)‖ ^ 2 := by rw [h1]
    _ = ‖y - w - lam • (s - r)‖ ^ 2 + ‖w - p‖ ^ 2 +
          2 * ⟪y - w - lam • (s - r), w - p⟫_ℝ := by rw [norm_add_sq_real]; ring
    _ = ‖w - p‖ ^ 2 + ‖y - w - lam • (s - r)‖ ^ 2 +
          2 * ⟪y - w - lam • (s - r), (w - y) + (y - p)⟫_ℝ := by rw [h2]; ring
    _ = ‖w - p‖ ^ 2 + (‖(y - w) - lam • (s - r)‖ ^ 2 +
          2 * ⟪(y - w) - lam • (s - r), w - y⟫_ℝ) +
          2 * ⟪(y - w - lam • (B y - r)) + lam • (B y - s), y - p⟫_ℝ := by
        rw [inner_add_right]; nth_rw 1 [hyw]; nth_rw 2 [hyw]; nth_rw 3 [hsr]; ring
    _ = ‖w - p‖ ^ 2 - ‖w - y‖ ^ 2 + lam ^ 2 * ‖s - r‖ ^ 2 +
          2 * ⟪y - w - lam • (B y - r), y - p⟫_ℝ +
          2 * lam * ⟪B y - s, y - p⟫_ℝ := by
        rw [hexp1, hexp2, hexp3]; ring

omit [CompleteSpace H] in
private lemma norm_sub_estimator_sq_le {B : H → H} {L : ℝ≥0} (hB_lip : LipschitzWith L B)
    (w y r s : H) :
    ‖s - r‖ ^ 2 ≤ ‖s - B y‖ ^ 2 + ‖r - B w‖ ^ 2 + (L : ℝ) ^ 2 * ‖y - w‖ ^ 2 +
      2 * (⟪s - B y, B y - r⟫_ℝ + ⟪B y - B w, B w - r⟫_ℝ) := by
  have h1 : s - r = (s - B y) + (B y - r) := by abel
  have h2 : B y - r = (B y - B w) + (B w - r) := by abel
  have hlip : ‖B y - B w‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖y - w‖ ^ 2 := by
    have h := hB_lip.norm_sub_le y w
    calc ‖B y - B w‖ ^ 2 ≤ ((L : ℝ) * ‖y - w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = (L : ℝ) ^ 2 * ‖y - w‖ ^ 2 := by ring
  calc ‖s - r‖ ^ 2
      = ‖(s - B y) + (B y - r)‖ ^ 2 := by rw [h1]
    _ = ‖s - B y‖ ^ 2 + ‖B y - r‖ ^ 2 + 2 * ⟪s - B y, B y - r⟫_ℝ := by
        rw [norm_add_sq_real]; ring
    _ = ‖s - B y‖ ^ 2 + ‖(B y - B w) + (B w - r)‖ ^ 2 +
          2 * ⟪s - B y, B y - r⟫_ℝ := by rw [h2]
    _ = ‖s - B y‖ ^ 2 + (‖B y - B w‖ ^ 2 + ‖B w - r‖ ^ 2 +
          2 * ⟪B y - B w, B w - r⟫_ℝ) + 2 * ⟪s - B y, B y - r⟫_ℝ := by
        rw [norm_add_sq_real]; ring
    _ ≤ ‖s - B y‖ ^ 2 + ((L : ℝ) ^ 2 * ‖y - w‖ ^ 2 + ‖r - B w‖ ^ 2 +
          2 * ⟪B y - B w, B w - r⟫_ℝ) + 2 * ⟪s - B y, B y - r⟫_ℝ := by
        rw [norm_sub_rev (B w) r]; linarith
    _ = ‖s - B y‖ ^ 2 + ‖r - B w‖ ^ 2 + (L : ℝ) ^ 2 * ‖y - w‖ ^ 2 +
          2 * (⟪s - B y, B y - r⟫_ℝ + ⟪B y - B w, B w - r⟫_ℝ) := by ring

omit [CompleteSpace H] in
/-- **One-step squared-norm descent inequality**: for every
`p ∈ zer(A + B)` and every step `n`, the iterates of Algorithm 3.2 satisfy the pointwise
descent bound `\eqref{elm1}`. -/
theorem one_step_norm_sq_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace H] [BorelSpace H]
    {A : H → Set H} {B : H → H} {L : ℝ≥0}
    (hAssump : StandingAssumptions A B L)
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (alg : StochasticTsengFB A B ℱ P)
    (n : ℕ) (ω : Ω) (p : H) :
    ‖alg.x (n + 1) ω - p‖ ^ 2 ≤
      ‖alg.w n ω - p‖ ^ 2 - (1 - (alg.lam n) ^ 2 * (L : ℝ) ^ 2) * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
        (alg.lam n) ^ 2 * (‖alg.s n ω - B (alg.y n ω)‖ ^ 2 + ‖alg.r n ω - B (alg.w n ω)‖ ^ 2) +
        2 * (alg.lam n) ^ 2 * (⟪alg.s n ω - B (alg.y n ω), B (alg.y n ω) - alg.r n ω⟫_ℝ +
          ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ) +
        2 * ⟪alg.y n ω - alg.w n ω - alg.lam n • (B (alg.y n ω) - alg.r n ω), alg.y n ω - p⟫_ℝ +
        2 * alg.lam n * ⟪B (alg.y n ω) - alg.s n ω, alg.y n ω - p⟫_ℝ := by
  rw [alg.x_succ_eq n ω, one_step_norm_sq_eq (H := H) B (alg.lam n) (alg.w n ω)]
  have hnorm_eq : ‖alg.w n ω - alg.y n ω‖ ^ 2 = ‖alg.y n ω - alg.w n ω‖ ^ 2 := by
    rw [norm_sub_rev]
  have hsr := norm_sub_estimator_sq_le hAssump.B_lip (alg.w n ω) (alg.y n ω) (alg.r n ω) (alg.s n ω)
  rw [← hnorm_eq] at hsr
  have hlam2 : 0 ≤ (alg.lam n) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hsr hlam2
  linarith

private lemma inner_resolvent_sub_le_neg_mul_modulus
    {A : H → Set H} {B : H → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {φ : ℝ → ℝ≥0∞}
    (hmono : VariationalAnalysis.IsMonotoneWithModulus φ
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    {lam : ℝ} (hlam : 0 < lam) {w r p : H}
    (hp : p ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    let y := MonotoneOperator.resolvent A lam (w - lam • r)
    2 * ⟪y - w - lam • (B y - r), y - p⟫_ℝ ≤ -2 * lam * (φ ‖y - p‖).toReal := by
  intro y
  have hy_mem : lam⁻¹ • ((w - lam • r) - y) + B y ∈
      MonotoneOperator.opAdd A (MonotoneOperator.ofFun B) y :=
    ⟨lam⁻¹ • ((w - lam • r) - y), hA.sub_resolvent_mem hlam (w - lam • r), B y,
      MonotoneOperator.mem_ofFun_iff.2 rfl, rfl⟩
  have hp_mem : (0 : H) ∈ MonotoneOperator.opAdd A (MonotoneOperator.ofFun B) p :=
    MonotoneOperator.mem_zeroSet_iff.1 hp
  have hφE : (φ ‖y - p‖ : EReal) ≤
      (⟪y - p, (lam⁻¹ • ((w - lam • r) - y) + B y) - 0⟫_ℝ : EReal) :=
    hmono hy_mem hp_mem
  have hφ_ne_top : φ ‖y - p‖ ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hφE
    exact EReal.coe_ne_top _ (top_le_iff.1 hφE)
  have hφ : (φ ‖y - p‖).toReal ≤ ⟪lam⁻¹ • ((w - lam • r) - y) + B y, y - p⟫_ℝ := by
    rw [sub_zero, ← EReal.coe_ennreal_toReal hφ_ne_top, EReal.coe_le_coe_iff] at hφE
    rwa [real_inner_comm]
  have hvec : y - w - lam • (B y - r) =
      -(lam • (lam⁻¹ • ((w - lam • r) - y) + B y)) := by
    rw [smul_add, smul_inv_smul₀ hlam.ne', smul_sub]
    abel
  rw [hvec, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  nlinarith

omit [CompleteSpace H] in
private lemma norm_extrapolated_sub_sq_le {θ eps : ℝ} (hθ : 0 ≤ θ) (heps : 0 ≤ eps)
    (x xPrev p : H) :
    ‖(x + inertialParam θ eps x xPrev • (x - xPrev)) - p‖ ^ 2 ≤
      (1 + eps) * ‖x - p‖ ^ 2 + (eps ^ 2 + eps) := by
  set α := inertialParam θ eps x xPrev
  have hα_nn : 0 ≤ α := inertialParam_nonneg hθ heps x xPrev
  have hα_bd : α * ‖x - xPrev‖ ≤ eps := inertialParam_mul_norm_le heps x xPrev
  have hsplit : (x + α • (x - xPrev)) - p = (x - p) + α • (x - xPrev) := by abel
  have hcs : ⟪x - p, α • (x - xPrev)⟫_ℝ ≤ eps * ‖x - p‖ := by
    rw [inner_smul_right]
    calc α * ⟪x - p, x - xPrev⟫_ℝ ≤ α * (‖x - p‖ * ‖x - xPrev‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hα_nn
      _ = (α * ‖x - xPrev‖) * ‖x - p‖ := by ring
      _ ≤ eps * ‖x - p‖ := mul_le_mul_of_nonneg_right hα_bd (norm_nonneg _)
  have hsq_bd : ‖α • (x - xPrev)‖ ^ 2 ≤ eps ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nn]
    exact pow_le_pow_left₀ (mul_nonneg hα_nn (norm_nonneg _)) hα_bd 2
  have h2norm : 2 * ‖x - p‖ ≤ ‖x - p‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖x - p‖ - 1)]
  calc ‖(x + α • (x - xPrev)) - p‖ ^ 2
      = ‖(x - p) + α • (x - xPrev)‖ ^ 2 := by rw [hsplit]
    _ = ‖x - p‖ ^ 2 + ‖α • (x - xPrev)‖ ^ 2 + 2 * ⟪x - p, α • (x - xPrev)⟫_ℝ := by
        rw [norm_add_sq_real]; ring
    _ ≤ ‖x - p‖ ^ 2 + eps ^ 2 + 2 * (eps * ‖x - p‖) := by linarith
    _ = ‖x - p‖ ^ 2 + eps * (2 * ‖x - p‖) + eps ^ 2 := by ring
    _ ≤ ‖x - p‖ ^ 2 + eps * (‖x - p‖ ^ 2 + 1) + eps ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left h2norm heps]
    _ = (1 + eps) * ‖x - p‖ ^ 2 + (eps ^ 2 + eps) := by ring

end PointwiseDescent

section ConditionalExpectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
private lemma memLp_lipschitz_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {B : H → H} {L : ℝ≥0} (hB_lip : LipschitzWith L B)
    {f : Ω → H} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ B (f ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ B (f ω)) P :=
    hB_lip.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hconst : MemLp (fun _ : Ω ↦ B 0) 2 P := memLp_const (B 0)
  have hdiff : MemLp (fun ω ↦ B (f ω) - B 0) 2 P := by
    refine hf.norm.of_le_mul (c := (L : ℝ)) (hmeas.sub aestronglyMeasurable_const) ?_
    filter_upwards with ω
    simpa [Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg] using hB_lip.norm_sub_le (f ω) 0
  convert hdiff.add hconst using 1
  ext ω
  simp

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
private lemma integrable_inner_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → H} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hprod : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) P := hf.norm.integrable_mul hg.norm
  refine hprod.mono' hmeas ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm (f ω) (g ω)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
private lemma integrable_norm_sq_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → H} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  simpa [real_inner_self_eq_norm_sq] using integrable_inner_of_memLp hf hf

private lemma condExp_inner_estimator_ae_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    {A : H → Set H} {B : H → H} {L : ℝ≥0} (hAssump : StandingAssumptions A B L)
    {ℱ : Filtration ℕ mΩ} (alg : StochasticTsengFB A B ℱ P) (n : ℕ) (p : H) :
    P[fun ω ↦ ⟪B (alg.y n ω) - alg.s n ω, alg.y n ω - p⟫_ℝ | ℱ n] =ᵐ[P] 0 := by
  have hBy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ B (alg.y n ω)) :=
    hAssump.B_lip.continuous.comp_stronglyMeasurable (alg.y_adapted n)
  have hBy_L2 : MemLp (fun ω ↦ B (alg.y n ω)) 2 P :=
    memLp_lipschitz_comp hAssump.B_lip (alg.y_memLp n)
  have hd_L2 : MemLp (fun ω ↦ B (alg.y n ω) - alg.s n ω) 2 P := hBy_L2.sub (alg.s_memLp n)
  have hX_meas : StronglyMeasurable[ℱ n] (fun ω ↦ alg.y n ω - p) :=
    (alg.y_adapted n).sub stronglyMeasurable_const
  have hX_L2 : MemLp (fun ω ↦ alg.y n ω - p) 2 P := (alg.y_memLp n).sub (memLp_const p)
  have hpull : P[fun ω ↦ ⟪alg.y n ω - p, B (alg.y n ω) - alg.s n ω⟫_ℝ | ℱ n] =ᵐ[P]
      fun ω ↦ ⟪alg.y n ω - p, P[fun ω' ↦ B (alg.y n ω') - alg.s n ω' | ℱ n] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas
      (integrable_inner_of_memLp hX_L2 hd_L2) (hd_L2.integrable one_le_two)
  have hsub := condExp_sub (hBy_L2.integrable one_le_two)
    ((alg.s_memLp n).integrable one_le_two) (ℱ n)
  have hself := condExp_of_stronglyMeasurable (ℱ.le n) hBy_meas (hBy_L2.integrable one_le_two)
  have hcomm : P[fun ω ↦ ⟪B (alg.y n ω) - alg.s n ω, alg.y n ω - p⟫_ℝ | ℱ n] =
      P[fun ω ↦ ⟪alg.y n ω - p, B (alg.y n ω) - alg.s n ω⟫_ℝ | ℱ n] := by
    congr 1; ext ω; exact real_inner_comm _ _
  rw [hcomm]
  filter_upwards [hpull, hsub, alg.s_unbiased n] with ω hp hs1 hs2
  have hs1' : P[fun ω' ↦ B (alg.y n ω') - alg.s n ω' | ℱ n] ω =
      P[fun ω ↦ B (alg.y n ω) | ℱ n] ω - P[alg.s n | ℱ n] ω := hs1
  rw [Pi.zero_apply, hp, hs1', hself, hs2, sub_self, inner_zero_right]

private lemma condExp_inner_s_err_ae_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    {A : H → Set H} {B : H → H} {L : ℝ≥0} (hAssump : StandingAssumptions A B L)
    {ℱ : Filtration ℕ mΩ} (alg : StochasticTsengFB A B ℱ P) (n : ℕ) :
    P[fun ω ↦ ⟪alg.s n ω - B (alg.y n ω), B (alg.y n ω) - alg.r n ω⟫_ℝ | ℱ n] =ᵐ[P] 0 := by
  have hBy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ B (alg.y n ω)) :=
    hAssump.B_lip.continuous.comp_stronglyMeasurable (alg.y_adapted n)
  have hBy_L2 : MemLp (fun ω ↦ B (alg.y n ω)) 2 P :=
    memLp_lipschitz_comp hAssump.B_lip (alg.y_memLp n)
  have hd_L2 : MemLp (fun ω ↦ alg.s n ω - B (alg.y n ω)) 2 P := (alg.s_memLp n).sub hBy_L2
  have hX_meas : StronglyMeasurable[ℱ n] (fun ω ↦ B (alg.y n ω) - alg.r n ω) :=
    hBy_meas.sub (alg.r_adapted n)
  have hX_L2 : MemLp (fun ω ↦ B (alg.y n ω) - alg.r n ω) 2 P := hBy_L2.sub (alg.r_memLp n)
  have hpull : P[fun ω ↦ ⟪B (alg.y n ω) - alg.r n ω, alg.s n ω - B (alg.y n ω)⟫_ℝ | ℱ n] =ᵐ[P]
      fun ω ↦ ⟪B (alg.y n ω) - alg.r n ω, P[fun ω' ↦ alg.s n ω' - B (alg.y n ω') | ℱ n] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas
      (integrable_inner_of_memLp hX_L2 hd_L2) (hd_L2.integrable one_le_two)
  have hsub := condExp_sub ((alg.s_memLp n).integrable one_le_two)
    (hBy_L2.integrable one_le_two) (ℱ n)
  have hself := condExp_of_stronglyMeasurable (ℱ.le n) hBy_meas (hBy_L2.integrable one_le_two)
  have hcomm : P[fun ω ↦ ⟪alg.s n ω - B (alg.y n ω), B (alg.y n ω) - alg.r n ω⟫_ℝ | ℱ n] =
      P[fun ω ↦ ⟪B (alg.y n ω) - alg.r n ω, alg.s n ω - B (alg.y n ω)⟫_ℝ | ℱ n] := by
    congr 1; ext ω; exact real_inner_comm _ _
  rw [hcomm]
  filter_upwards [hpull, hsub, alg.s_unbiased n] with ω hp hs1 hs2
  have hs1' : P[fun ω' ↦ alg.s n ω' - B (alg.y n ω') | ℱ n] ω =
      P[alg.s n | ℱ n] ω - P[fun ω ↦ B (alg.y n ω) | ℱ n] ω := hs1
  rw [Pi.zero_apply, hp, hs1', hself, hs2, sub_self, inner_zero_right]

/-- **One-step conditional expectation descent inequality** (`\eqref{ethr1add}`, `\eqref{eq20}`):
for any modulus `φ : ℝ → ℝ≥0∞` of `A + B` and any `p ∈ zer(A + B)`, `E[‖x_{n+1} - p‖^2 | ℱ_n]`
satisfies the conditional supermartingale recursion `\eqref{eq20}` almost surely (note
`φ ‖alg.y n ω - p‖ < ⊤` everywhere since `alg.y n ω ∈ dom A`). -/
theorem condExp_norm_sq_le_of_modulus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    {A : H → Set H} {B : H → H} {L : ℝ≥0} (hAssump : StandingAssumptions A B L)
    {ℱ : Filtration ℕ mΩ} (alg : StochasticTsengFB A B ℱ P)
    {φ : ℝ → ℝ≥0∞}
    (hmono : VariationalAnalysis.IsMonotoneWithModulus φ
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    (n : ℕ) {p : H}
    (hp : p ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    P[fun ω ↦ ‖alg.x (n + 1) ω - p‖ ^ 2 | ℱ n] ≤ᵐ[P] fun ω ↦
      (1 + alg.eps n) * ‖alg.x n ω - p‖ ^ 2 -
        (1 - (alg.lam n) ^ 2 * (L : ℝ) ^ 2) * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
        (alg.lam n) ^ 2 * P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω +
        (alg.lam n) ^ 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
        2 * (alg.lam n) ^ 2 * ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ -
        2 * alg.lam n * (φ ‖alg.y n ω - p‖).toReal + ((alg.eps n) ^ 2 + alg.eps n) := by
  have hx1_int : Integrable (fun ω ↦ ‖alg.x (n + 1) ω - p‖ ^ 2) P :=
    integrable_norm_sq_of_memLp ((alg.x_memLp (n + 1)).sub (memLp_const p))
  have hw_L2 : MemLp (fun ω ↦ alg.w n ω - p) 2 P := (alg.w_memLp n).sub (memLp_const p)
  have hwy_L2 : MemLp (fun ω ↦ alg.w n ω - alg.y n ω) 2 P := (alg.w_memLp n).sub (alg.y_memLp n)
  have hsB_L2 : MemLp (fun ω ↦ alg.s n ω - B (alg.y n ω)) 2 P :=
    (alg.s_memLp n).sub (memLp_lipschitz_comp hAssump.B_lip (alg.y_memLp n))
  have hrB_L2 : MemLp (fun ω ↦ alg.r n ω - B (alg.w n ω)) 2 P :=
    (alg.r_memLp n).sub (memLp_lipschitz_comp hAssump.B_lip (alg.w_memLp n))
  have hByBw_L2 : MemLp (fun ω ↦ B (alg.y n ω) - B (alg.w n ω)) 2 P :=
    (memLp_lipschitz_comp hAssump.B_lip (alg.y_memLp n)).sub
      (memLp_lipschitz_comp hAssump.B_lip (alg.w_memLp n))
  have hBwr_L2 : MemLp (fun ω ↦ B (alg.w n ω) - alg.r n ω) 2 P :=
    (memLp_lipschitz_comp hAssump.B_lip (alg.w_memLp n)).sub (alg.r_memLp n)
  have hByr_L2 : MemLp (fun ω ↦ B (alg.y n ω) - alg.r n ω) 2 P :=
    (memLp_lipschitz_comp hAssump.B_lip (alg.y_memLp n)).sub (alg.r_memLp n)
  have hres_L2 :
      MemLp (fun ω ↦ alg.y n ω - alg.w n ω - alg.lam n • (B (alg.y n ω) - alg.r n ω)) 2 P :=
    ((alg.y_memLp n).sub (alg.w_memLp n)).sub (hByr_L2.const_smul (alg.lam n))
  have hyp_L2 : MemLp (fun ω ↦ alg.y n ω - p) 2 P := (alg.y_memLp n).sub (memLp_const p)
  have hBs_L2 : MemLp (fun ω ↦ B (alg.y n ω) - alg.s n ω) 2 P :=
    (memLp_lipschitz_comp hAssump.B_lip (alg.y_memLp n)).sub (alg.s_memLp n)
  let t1 : Ω → ℝ := fun ω ↦ ‖alg.w n ω - p‖ ^ 2 -
    (1 - (alg.lam n) ^ 2 * (L : ℝ) ^ 2) * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
    (alg.lam n) ^ 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
    2 * (alg.lam n) ^ 2 * ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ +
    2 * ⟪alg.y n ω - alg.w n ω - alg.lam n • (B (alg.y n ω) - alg.r n ω), alg.y n ω - p⟫_ℝ
  let t2 : Ω → ℝ := fun ω ↦ (alg.lam n) ^ 2 * ‖alg.s n ω - B (alg.y n ω)‖ ^ 2
  let t3 : Ω → ℝ := fun ω ↦ 2 * (alg.lam n) ^ 2 *
    ⟪alg.s n ω - B (alg.y n ω), B (alg.y n ω) - alg.r n ω⟫_ℝ
  let t4 : Ω → ℝ := fun ω ↦ 2 * alg.lam n * ⟪B (alg.y n ω) - alg.s n ω, alg.y n ω - p⟫_ℝ
  have ht1_meas : StronglyMeasurable[ℱ n] t1 := by
    have hBy_m : StronglyMeasurable[ℱ n] (fun ω ↦ B (alg.y n ω)) :=
      hAssump.B_lip.continuous.comp_stronglyMeasurable (alg.y_adapted n)
    have hBw_m : StronglyMeasurable[ℱ n] (fun ω ↦ B (alg.w n ω)) :=
      hAssump.B_lip.continuous.comp_stronglyMeasurable (alg.w_adapted n)
    exact (((((alg.w_adapted n).sub stronglyMeasurable_const).norm.pow 2).sub
      (stronglyMeasurable_const.mul (((alg.w_adapted n).sub (alg.y_adapted n)).norm.pow 2))).add
      (stronglyMeasurable_const.mul (((alg.r_adapted n).sub hBw_m).norm.pow 2))).add
      (stronglyMeasurable_const.mul ((hBy_m.sub hBw_m).inner (hBw_m.sub (alg.r_adapted n)))) |>.add
      (stronglyMeasurable_const.mul ((((alg.y_adapted n).sub (alg.w_adapted n)).sub
        ((hBy_m.sub (alg.r_adapted n)).const_smul (alg.lam n))).inner
        ((alg.y_adapted n).sub stronglyMeasurable_const)))
  have ht1_int : Integrable t1 P :=
    ((((integrable_norm_sq_of_memLp hw_L2).sub
      ((integrable_norm_sq_of_memLp hwy_L2).const_mul _)).add
      ((integrable_norm_sq_of_memLp hrB_L2).const_mul _)).add
      ((integrable_inner_of_memLp hByBw_L2 hBwr_L2).const_mul _)).add
      ((integrable_inner_of_memLp hres_L2 hyp_L2).const_mul _)
  have ht2_int : Integrable t2 P := (integrable_norm_sq_of_memLp hsB_L2).const_mul _
  have ht3_int : Integrable t3 P := (integrable_inner_of_memLp hsB_L2 hByr_L2).const_mul _
  have ht4_int : Integrable t4 P := (integrable_inner_of_memLp hBs_L2 hyp_L2).const_mul _
  have hmono_ce := condExp_mono (m := ℱ n) hx1_int ((ht1_int.add ht2_int).add (ht3_int.add ht4_int))
    (Eventually.of_forall fun ω ↦ by
      have hpt := one_step_norm_sq_bound hAssump alg n ω p
      dsimp only [t1, t2, t3, t4, Pi.add_apply]
      linarith)
  have hadd1 := condExp_add (ht1_int.add ht2_int) (ht3_int.add ht4_int) (ℱ n)
  have hadd2 := condExp_add ht1_int ht2_int (ℱ n)
  have hadd3 := condExp_add ht3_int ht4_int (ℱ n)
  have ht1_ce := condExp_of_stronglyMeasurable (ℱ.le n) ht1_meas ht1_int
  have ht2_ce := condExp_smul (μ := P) ((alg.lam n) ^ 2)
    (fun ω ↦ ‖alg.s n ω - B (alg.y n ω)‖ ^ 2) (ℱ n)
  have ht3_ce := condExp_smul (μ := P) (2 * (alg.lam n) ^ 2)
    (fun ω ↦ ⟪alg.s n ω - B (alg.y n ω), B (alg.y n ω) - alg.r n ω⟫_ℝ) (ℱ n)
  have ht4_ce := condExp_smul (μ := P) (2 * alg.lam n)
    (fun ω ↦ ⟪B (alg.y n ω) - alg.s n ω, alg.y n ω - p⟫_ℝ) (ℱ n)
  have hz3 := condExp_inner_s_err_ae_eq_zero hAssump alg n
  have hz4 := condExp_inner_estimator_ae_eq_zero hAssump alg n p
  filter_upwards [hmono_ce, hadd1, hadd2, hadd3, ht2_ce, ht3_ce, ht4_ce, hz3, hz4] with
    ω hm ha1 ha2 ha3 hc2 hc3 hc4 h03 h04
  have hval : P[fun ω' ↦ ‖alg.x (n + 1) ω' - p‖ ^ 2 | ℱ n] ω ≤
      t1 ω + (alg.lam n) ^ 2 * P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω := by
    have hstep := hm
    rw [ha1, Pi.add_apply, ha2, ha3, Pi.add_apply, Pi.add_apply, ht1_ce] at hstep
    change P[fun ω' ↦ ‖alg.x (n + 1) ω' - p‖ ^ 2 | ℱ n] ω ≤
      t1 ω + P[((alg.lam n) ^ 2) • (fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2) | ℱ n] ω +
        (P[(2 * (alg.lam n) ^ 2) •
          (fun ω' ↦ ⟪alg.s n ω' - B (alg.y n ω'), B (alg.y n ω') - alg.r n ω'⟫_ℝ) | ℱ n] ω +
         P[(2 * alg.lam n) •
          (fun ω' ↦ ⟪B (alg.y n ω') - alg.s n ω', alg.y n ω' - p⟫_ℝ) | ℱ n] ω) at hstep
    rw [hc2, hc3, hc4] at hstep
    simp only [Pi.smul_apply, smul_eq_mul, h03, h04, Pi.zero_apply, mul_zero, add_zero] at hstep
    exact hstep
  have hres_bd : 2 * ⟪alg.y n ω - alg.w n ω - alg.lam n • (B (alg.y n ω) - alg.r n ω),
      alg.y n ω - p⟫_ℝ ≤ -2 * alg.lam n * (φ ‖alg.y n ω - p‖).toReal := by
    have h0 := inner_resolvent_sub_le_neg_mul_modulus hAssump.A_maxMono hmono
      (alg.lam_pos n) (w := alg.w n ω) (r := alg.r n ω) hp
    dsimp only at h0
    rwa [← alg.y_eq n ω] at h0
  have hw_bd : ‖alg.w n ω - p‖ ^ 2 ≤
      (1 + alg.eps n) * ‖alg.x n ω - p‖ ^ 2 + ((alg.eps n) ^ 2 + alg.eps n) := by
    have h0 := norm_extrapolated_sub_sq_le alg.θ_nonneg (alg.eps_nonneg n)
      (alg.x n ω) (if n = 0 then alg.xNeg1 ω else alg.x (n - 1) ω) p
    rwa [← alg.w_eq n ω] at h0
  dsimp only [t1] at hval
  linarith

end ConditionalExpectation

section ConvergenceTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

private lemma summable_sq_of_summable_nonneg {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (hu_sum : Summable u) :
    Summable (fun n ↦ (u n) ^ 2) := by
  have hlim : Tendsto u atTop (𝓝 0) := hu_sum.tendsto_atTop_zero
  have hev := (tendsto_order.1 hlim).2 1 zero_lt_one
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [← summable_nat_add_iff N] at hu_sum ⊢
  refine hu_sum.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
  have hlt : u (n + N) ≤ 1 := (hN (n + N) (Nat.le_add_left N n)).le
  have hnn : 0 ≤ u (n + N) := hu_nn (n + N)
  nlinarith

/-- **Almost-sure weak convergence of Algorithm 3.2**:
in a separable real Hilbert space, if `L > 0`, `0 < ε < 1` with `ε < λ_n` and `λ_n * L ≤ 1 - ε`,
`∑ n, E[‖s_n - B(y_n)‖^2 | ℱ_n] < ∞` a.s., and `∑ n, ‖r_n - B(w_n)‖^2 < ∞` a.s., then `(x_n)`
converges weakly almost surely to a `zer(A + B)`-valued measurable random variable. -/
theorem ae_tendsto_toWeakSpace_zeroSet [TopologicalSpace.SeparableSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {A : H → Set H} {B : H → H} {L : ℝ≥0} (hAssump : StandingAssumptions A B L)
    (hL_pos : 0 < (L : ℝ))
    {ℱ : Filtration ℕ mΩ} (alg : StochasticTsengFB A B ℱ P)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt_one : ε < 1)
    (hlam_lo : ∀ n, ε < alg.lam n) (hlam_hi : ∀ n, alg.lam n * (L : ℝ) ≤ 1 - ε)
    (hs_sum : ∀ᵐ ω ∂P,
      Summable (fun n ↦ P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω))
    (hr_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ ‖alg.r n ω - B (alg.w n ω)‖ ^ 2)) :
    ∃ xStar : Ω → H, Measurable xStar ∧
      (∀ᵐ ω ∂P, xStar ω ∈
        MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ toWeakSpace ℝ H (alg.x n ω)) atTop
        (𝓝 (toWeakSpace ℝ H (xStar ω))) := by
  have h1e : 0 < 1 - ε := sub_pos.2 hε_lt_one
  have hlam_ub : ∀ n, alg.lam n ≤ (1 - ε) / (L : ℝ) := fun n ↦
    (le_div_iff₀ hL_pos).2 (hlam_hi n)
  let M : ℝ := ((1 - ε) / (L : ℝ)) ^ 2
  have hlam2_ub : ∀ n, (alg.lam n) ^ 2 ≤ M := fun n ↦
    pow_le_pow_left₀ (alg.lam_pos n).le (hlam_ub n) 2
  have hmono0 : VariationalAnalysis.IsMonotoneWithModulus (0 : ℝ → ℝ≥0∞)
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) := by
    rw [VariationalAnalysis.isMonotoneWithModulus_zero_iff]
    exact (maximalMonotone_add_lipschitz hAssump.A_maxMono
      hAssump.B_mono hAssump.B_lip).isSetMonotone
  have hpoint_key : ∀ (p : H)
      (hp : p ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))),
      (∀ᵐ ω ∂P, Summable (fun n ↦ ε * ‖alg.w n ω - alg.y n ω‖ ^ 2)) ∧
      (∀ᵐ ω ∂P, ∃ r : ℝ, Tendsto (fun n ↦ ‖alg.x n ω - p‖) atTop (𝓝 r)) := by
    intro p hp
    let V : ℕ → Ω → ℝ := fun n ω ↦ ‖alg.x n ω - p‖ ^ 2
    let β : ℕ → Ω → ℝ := fun n _ ↦ alg.eps n
    let D : ℕ → Ω → ℝ := fun n ω ↦ ε * ‖alg.w n ω - alg.y n ω‖ ^ 2
    let ξ : ℕ → Ω → ℝ := fun n ω ↦
      (alg.lam n) ^ 2 * P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω +
        ((alg.lam n) ^ 2 / ε) * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
        ((alg.eps n) ^ 2 + alg.eps n)
    have hV_adp : StronglyAdapted ℱ V := fun n ↦
      ((alg.x_adapted n).sub stronglyMeasurable_const).norm.pow 2
    have hβ_adp : StronglyAdapted ℱ β := fun _ ↦ stronglyMeasurable_const
    have hD_adp : StronglyAdapted ℱ D := fun n ↦
      stronglyMeasurable_const.mul (((alg.w_adapted n).sub (alg.y_adapted n)).norm.pow 2)
    have hξ_adp : StronglyAdapted ℱ ξ := fun n ↦
      ((stronglyMeasurable_const.mul stronglyMeasurable_condExp).add
        (stronglyMeasurable_const.mul
          (((alg.r_adapted n).sub
            (hAssump.B_lip.continuous.comp_stronglyMeasurable (alg.w_adapted n))).norm.pow 2))).add
        stronglyMeasurable_const
    have hV_int : ∀ n, Integrable (V n) P := fun n ↦
      integrable_norm_sq_of_memLp ((alg.x_memLp n).sub (memLp_const p))
    have hce_nn : ∀ n, 0 ≤ᵐ[P] P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] := fun _ ↦
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hξ_nn : ∀ n, 0 ≤ᵐ[P] ξ n := by
      intro n
      filter_upwards [hce_nn n] with ω hω
      dsimp only [ξ, Pi.zero_apply]
      have h1 : 0 ≤ (alg.lam n) ^ 2 *
          P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω :=
        mul_nonneg (sq_nonneg _) hω
      have h2 : 0 ≤ ((alg.lam n) ^ 2 / ε) * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 :=
        mul_nonneg (div_nonneg (sq_nonneg _) hε_pos.le) (sq_nonneg _)
      have h3 : 0 ≤ (alg.eps n) ^ 2 + alg.eps n := add_nonneg (sq_nonneg _) (alg.eps_nonneg n)
      linarith
    have hce_ineq : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + β n ω) * V n ω - D n ω + ξ n ω := by
      intro n
      have hbase := condExp_norm_sq_le_of_modulus hAssump alg hmono0 n hp
      filter_upwards [hbase] with ω hω
      simp only [Pi.zero_apply, ENNReal.toReal_zero] at hω
      dsimp only [V, β, D, ξ] at hω ⊢
      have hyoung : 2 * ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ ≤
          (ε / (1 - ε)) * (L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
          ((1 - ε) / ε) * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 := by
        have hsq : 2 * (Real.sqrt (ε / (1 - ε)) * ‖B (alg.y n ω) - B (alg.w n ω)‖) *
            (Real.sqrt ((1 - ε) / ε) * ‖B (alg.w n ω) - alg.r n ω‖) ≤
            (Real.sqrt (ε / (1 - ε)) * ‖B (alg.y n ω) - B (alg.w n ω)‖) ^ 2 +
            (Real.sqrt ((1 - ε) / ε) * ‖B (alg.w n ω) - alg.r n ω‖) ^ 2 := by
          nlinarith [sq_nonneg (Real.sqrt (ε / (1 - ε)) * ‖B (alg.y n ω) - B (alg.w n ω)‖ -
            Real.sqrt ((1 - ε) / ε) * ‖B (alg.w n ω) - alg.r n ω‖)]
        have hsqrt_prod : Real.sqrt (ε / (1 - ε)) * Real.sqrt ((1 - ε) / ε) = 1 := by
          rw [← Real.sqrt_mul (div_nonneg hε_pos.le h1e.le), div_mul_div_cancel₀ h1e.ne',
            div_self hε_pos.ne', Real.sqrt_one]
        have hcs := real_inner_le_norm (B (alg.y n ω) - B (alg.w n ω)) (B (alg.w n ω) - alg.r n ω)
        have hlip : ‖B (alg.y n ω) - B (alg.w n ω)‖ ^ 2 ≤
            (L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 := by
          rw [norm_sub_rev (alg.w n ω) (alg.y n ω)]
          have hl := hAssump.B_lip.norm_sub_le (alg.y n ω) (alg.w n ω)
          calc ‖B (alg.y n ω) - B (alg.w n ω)‖ ^ 2 ≤ ((L : ℝ) * ‖alg.y n ω - alg.w n ω‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hl 2
            _ = (L : ℝ) ^ 2 * ‖alg.y n ω - alg.w n ω‖ ^ 2 := by ring
        rw [mul_pow, Real.sq_sqrt (div_nonneg hε_pos.le h1e.le),
          mul_pow, Real.sq_sqrt (div_nonneg h1e.le hε_pos.le),
          norm_sub_rev (B (alg.w n ω)) (alg.r n ω)] at hsq
        have hmul1 : (ε / (1 - ε)) * ‖B (alg.y n ω) - B (alg.w n ω)‖ ^ 2 ≤
            (ε / (1 - ε)) * ((L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlip (div_nonneg hε_pos.le h1e.le)
        have hcross : 2 * ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ ≤
            2 * (Real.sqrt (ε / (1 - ε)) * ‖B (alg.y n ω) - B (alg.w n ω)‖) *
            (Real.sqrt ((1 - ε) / ε) * ‖B (alg.w n ω) - alg.r n ω‖) := by
          have hcalc : 2 * (Real.sqrt (ε / (1 - ε)) * ‖B (alg.y n ω) - B (alg.w n ω)‖) *
              (Real.sqrt ((1 - ε) / ε) * ‖B (alg.w n ω) - alg.r n ω‖) =
              2 * (Real.sqrt (ε / (1 - ε)) * Real.sqrt ((1 - ε) / ε)) *
              (‖B (alg.y n ω) - B (alg.w n ω)‖ * ‖B (alg.w n ω) - alg.r n ω‖) := by ring
          rw [hcalc, hsqrt_prod, mul_one]
          linarith
        rw [norm_sub_rev (B (alg.w n ω)) (alg.r n ω)] at hcross
        have hmul1' : (ε / (1 - ε)) * ‖B (alg.y n ω) - B (alg.w n ω)‖ ^ 2 ≤
            (ε / (1 - ε)) * (L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 := by
          linarith [show (ε / (1 - ε)) * ((L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2) =
            (ε / (1 - ε)) * (L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 by ring]
        linarith
      have hlamL_sq : (alg.lam n) ^ 2 * (L : ℝ) ^ 2 ≤ (1 - ε) ^ 2 := by
        have h0 : 0 ≤ alg.lam n * (L : ℝ) := mul_nonneg (alg.lam_pos n).le L.coe_nonneg
        calc (alg.lam n) ^ 2 * (L : ℝ) ^ 2 = (alg.lam n * (L : ℝ)) ^ 2 := by ring
          _ ≤ (1 - ε) ^ 2 := pow_le_pow_left₀ h0 (hlam_hi n) 2
      have hcoeff_wy : ε ≤ 1 - (alg.lam n) ^ 2 * (L : ℝ) ^ 2 * (1 + ε / (1 - ε)) := by
        have h1plus : 1 + ε / (1 - ε) = 1 / (1 - ε) := by
          field_simp [h1e.ne']; ring
        rw [h1plus]
        have hdiv : (alg.lam n) ^ 2 * (L : ℝ) ^ 2 * (1 / (1 - ε)) ≤
            (1 - ε) ^ 2 * (1 / (1 - ε)) :=
          mul_le_mul_of_nonneg_right hlamL_sq (by positivity)
        have hsimp : (1 - ε) ^ 2 * (1 / (1 - ε)) = 1 - ε := by
          field_simp [h1e.ne']
        linarith
      have hcoeff_r : (alg.lam n) ^ 2 * (1 + (1 - ε) / ε) = (alg.lam n) ^ 2 / ε := by
        field_simp [hε_pos.ne']; ring
      have hlam2 : 0 ≤ (alg.lam n) ^ 2 := sq_nonneg _
      have hwy_nn : 0 ≤ ‖alg.w n ω - alg.y n ω‖ ^ 2 := sq_nonneg _
      have h1 : 2 * (alg.lam n) ^ 2 *
          ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ ≤
          (alg.lam n) ^ 2 * ((ε / (1 - ε)) * (L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
            ((1 - ε) / ε) * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2) := by
        calc 2 * (alg.lam n) ^ 2 *
              ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ
            = (alg.lam n) ^ 2 * (2 *
                ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ) := by ring
          _ ≤ (alg.lam n) ^ 2 * ((ε / (1 - ε)) * (L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
                ((1 - ε) / ε) * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hyoung hlam2
      have h2 : ε * ‖alg.w n ω - alg.y n ω‖ ^ 2 ≤
          (1 - (alg.lam n) ^ 2 * (L : ℝ) ^ 2 * (1 + ε / (1 - ε))) *
            ‖alg.w n ω - alg.y n ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff_wy hwy_nn
      calc P[fun ω' ↦ ‖alg.x (n + 1) ω' - p‖ ^ 2 | ℱ n] ω
          ≤ (1 + alg.eps n) * ‖alg.x n ω - p‖ ^ 2 -
              (1 - (alg.lam n) ^ 2 * (L : ℝ) ^ 2) * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
              (alg.lam n) ^ 2 *
                P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω +
              (alg.lam n) ^ 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
              2 * (alg.lam n) ^ 2 *
                ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ -
              2 * alg.lam n * 0 +
              ((alg.eps n) ^ 2 + alg.eps n) := hω
        _ ≤ (1 + alg.eps n) * ‖alg.x n ω - p‖ ^ 2 -
              (1 - (alg.lam n) ^ 2 * (L : ℝ) ^ 2) * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
              (alg.lam n) ^ 2 *
                P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω +
              (alg.lam n) ^ 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
              (alg.lam n) ^ 2 * ((ε / (1 - ε)) * (L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
                ((1 - ε) / ε) * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2) -
              2 * alg.lam n * 0 +
              ((alg.eps n) ^ 2 + alg.eps n) := by linarith [h1]
        _ = (1 + alg.eps n) * ‖alg.x n ω - p‖ ^ 2 -
              (1 - (alg.lam n) ^ 2 * (L : ℝ) ^ 2 * (1 + ε / (1 - ε))) *
                ‖alg.w n ω - alg.y n ω‖ ^ 2 +
              (alg.lam n) ^ 2 *
                P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω +
              ((alg.lam n) ^ 2 * (1 + (1 - ε) / ε)) * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
              ((alg.eps n) ^ 2 + alg.eps n) := by ring
        _ ≤ (1 + alg.eps n) * ‖alg.x n ω - p‖ ^ 2 - ε * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
              ((alg.lam n) ^ 2 *
                P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω +
              ((alg.lam n) ^ 2 / ε) * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
              ((alg.eps n) ^ 2 + alg.eps n)) := by
            rw [hcoeff_r]; linarith [h2]
    have hasm : MeasureTheory.IsAlmostSupermartingale V β D ξ ℱ P := by
      rw [MeasureTheory.isAlmostSupermartingale_iff]
      exact ⟨hV_adp, hβ_adp, hD_adp, hξ_adp, hV_int,
        fun _ ↦ Eventually.of_forall fun _ ↦ sq_nonneg _,
        fun n ↦ Eventually.of_forall fun _ ↦ alg.eps_nonneg n,
        fun _ ↦ Eventually.of_forall fun _ ↦ mul_nonneg hε_pos.le (sq_nonneg _),
        hξ_nn, hce_ineq⟩
    have hξ_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ ξ n ω) := by
      have hall_ce_nn : ∀ᵐ ω ∂P, ∀ n,
          0 ≤ P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω :=
        ae_all_iff.2 hce_nn
      filter_upwards [hs_sum, hr_sum, hall_ce_nn] with ω hsω hrω hceω
      have hs_dom : Summable (fun n ↦
          (alg.lam n) ^ 2 * P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω) :=
        (hsω.mul_left M).of_nonneg_of_le
          (fun n ↦ mul_nonneg (sq_nonneg _) (hceω n))
          (fun n ↦ mul_le_mul_of_nonneg_right (hlam2_ub n) (hceω n))
      have hr_dom : Summable (fun n ↦
          ((alg.lam n) ^ 2 / ε) * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2) :=
        (hrω.mul_left (M / ε)).of_nonneg_of_le
          (fun n ↦ mul_nonneg (div_nonneg (sq_nonneg _) hε_pos.le) (sq_nonneg _))
          (fun n ↦ mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hlam2_ub n) hε_pos.le) (sq_nonneg _))
      have heps_dom : Summable (fun n ↦ (alg.eps n) ^ 2 + alg.eps n) :=
        (summable_sq_of_summable_nonneg alg.eps_nonneg alg.eps_summable).add alg.eps_summable
      exact (hs_dom.add hr_dom).add heps_dom
    obtain ⟨hD_sum, hV_lim⟩ := robbins_siegmund_convergence hasm
      (Eventually.of_forall fun _ ↦ alg.eps_summable) hξ_sum
    refine ⟨hD_sum, ?_⟩
    filter_upwards [hV_lim] with ω ⟨v, _, hv⟩
    refine ⟨Real.sqrt v, ?_⟩
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (V n ω)) atTop (𝓝 (Real.sqrt v)) :=
      (Real.continuous_sqrt.tendsto v).comp hv
    simpa [V, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  obtain ⟨p₀, hp₀⟩ := hAssump.sol_nonempty
  have hD0 := (hpoint_key p₀ hp₀).1
  have hcluster : ∀ᵐ ω ∂P, ∀ (y : H) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (alg.x (φ k) ω)) atTop (𝓝 (toWeakSpace ℝ H y)) →
      y ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) := by
    filter_upwards [hD0, hr_sum] with ω hDω hrω y φ hφ hweak
    have hwy_lim : Tendsto (fun n ↦ ‖alg.w n ω - alg.y n ω‖) atTop (𝓝 0) := by
      have hsq_lim : Tendsto (fun n ↦ ‖alg.w n ω - alg.y n ω‖ ^ 2) atTop (𝓝 0) := by
        have h0 := hDω.tendsto_atTop_zero.const_mul ε⁻¹
        simpa [hε_pos.ne'] using h0
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hr_lim : Tendsto (fun n ↦ ‖alg.r n ω - B (alg.w n ω)‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hrω.tendsto_atTop_zero
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hxw_lim : Tendsto (fun n ↦ ‖alg.x n ω - alg.w n ω‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) alg.eps_summable.tendsto_atTop_zero
      rw [alg.w_eq n ω, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inertialParam_nonneg alg.θ_nonneg (alg.eps_nonneg n) _ _)]
      exact inertialParam_mul_norm_le (alg.eps_nonneg n) _ _
    let z : ℕ → H := fun n ↦
      MonotoneOperator.resolvent A (alg.lam n) (alg.w n ω - alg.lam n • B (alg.w n ω))
    have hyz_lim : Tendsto (fun n ↦ ‖alg.y n ω - z n‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hr_lim.const_mul ((1 - ε) / (L : ℝ)))
      rw [alg.y_eq n ω]
      have hlip1 :=
        (hAssump.A_maxMono.isFirmlyNonexpansive_resolvent (alg.lam_pos n)).lipschitzWith_one
      have hdiff : (alg.w n ω - alg.lam n • alg.r n ω) -
          (alg.w n ω - alg.lam n • B (alg.w n ω)) =
          alg.lam n • (B (alg.w n ω) - alg.r n ω) := by
        rw [smul_sub]; abel
      calc ‖MonotoneOperator.resolvent A (alg.lam n) (alg.w n ω - alg.lam n • alg.r n ω) - z n‖
          ≤ (1 : ℝ≥0) * ‖(alg.w n ω - alg.lam n • alg.r n ω) -
              (alg.w n ω - alg.lam n • B (alg.w n ω))‖ :=
            hlip1.norm_sub_le _ _
        _ = alg.lam n * ‖alg.r n ω - B (alg.w n ω)‖ := by
            rw [NNReal.coe_one, one_mul, hdiff, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (alg.lam_pos n).le, norm_sub_rev]
        _ ≤ ((1 - ε) / (L : ℝ)) * ‖alg.r n ω - B (alg.w n ω)‖ :=
            mul_le_mul_of_nonneg_right (hlam_ub n) (norm_nonneg _)
    have hwz_lim : Tendsto (fun n ↦ ‖alg.w n ω - z n‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hwy_lim.add hyz_lim)
      calc ‖alg.w n ω - z n‖ = ‖(alg.w n ω - alg.y n ω) + (alg.y n ω - z n)‖ := by abel_nf
        _ ≤ ‖alg.w n ω - alg.y n ω‖ + ‖alg.y n ω - z n‖ := norm_add_le _ _
    have hxz_lim : Tendsto (fun n ↦ ‖alg.x n ω - z n‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hxw_lim.add hwz_lim)
      calc ‖alg.x n ω - z n‖ = ‖(alg.x n ω - alg.w n ω) + (alg.w n ω - z n)‖ := by abel_nf
        _ ≤ ‖alg.x n ω - alg.w n ω‖ + ‖alg.w n ω - z n‖ := norm_add_le _ _
    let u : ℕ → H := fun n ↦ (alg.lam n)⁻¹ • (alg.w n ω - z n) - B (alg.w n ω) + B (z n)
    have hu_mem : ∀ n, u n ∈ MonotoneOperator.opAdd A (MonotoneOperator.ofFun B) (z n) := by
      intro n
      rw [MonotoneOperator.mem_opAdd_iff]
      refine ⟨(alg.lam n)⁻¹ • (alg.w n ω - alg.lam n • B (alg.w n ω) - z n),
        hAssump.A_maxMono.sub_resolvent_mem (alg.lam_pos n) _, B (z n),
        MonotoneOperator.mem_ofFun_iff.2 rfl, ?_⟩
      dsimp only [u]
      rw [smul_sub, smul_sub, inv_smul_smul₀ (alg.lam_pos n).ne']
      module
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hwz_lim.const_mul (ε⁻¹ + (L : ℝ)))
      have hsplit : u n = (alg.lam n)⁻¹ • (alg.w n ω - z n) + (B (z n) - B (alg.w n ω)) := by
        dsimp only [u]; abel
      rw [hsplit]
      have h1 : ‖(alg.lam n)⁻¹ • (alg.w n ω - z n)‖ ≤ ε⁻¹ * ‖alg.w n ω - z n‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (alg.lam_pos n).le)]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ hε_pos (hlam_lo n).le) (norm_nonneg _)
      have h2 : ‖B (z n) - B (alg.w n ω)‖ ≤ (L : ℝ) * ‖alg.w n ω - z n‖ := by
        rw [norm_sub_rev]
        exact hAssump.B_lip.norm_sub_le (alg.w n ω) (z n)
      calc ‖(alg.lam n)⁻¹ • (alg.w n ω - z n) + (B (z n) - B (alg.w n ω))‖
          ≤ ‖(alg.lam n)⁻¹ • (alg.w n ω - z n)‖ + ‖B (z n) - B (alg.w n ω)‖ := norm_add_le _ _
        _ ≤ ε⁻¹ * ‖alg.w n ω - z n‖ + (L : ℝ) * ‖alg.w n ω - z n‖ := add_le_add h1 h2
        _ = (ε⁻¹ + (L : ℝ)) * ‖alg.w n ω - z n‖ := by ring
    have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (z (φ k))) atTop (𝓝 (toWeakSpace ℝ H y)) := by
      have hdiff_zero : Tendsto (fun k ↦ toWeakSpace ℝ H (z (φ k) - alg.x (φ k) ω))
          atTop (𝓝 0) := by
        have hnorm_zero : Tendsto (fun k ↦ z (φ k) - alg.x (φ k) ω) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simpa [Function.comp_def, norm_sub_rev] using hxz_lim.comp hφ.tendsto_atTop
        simpa [Function.comp_def] using ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hnorm_zero
      have hsum := hweak.add hdiff_zero
      simpa [map_sub, add_sub_cancel] using hsum
    have hmax := maximalMonotone_add_lipschitz hAssump.A_maxMono hAssump.B_mono hAssump.B_lip
    rw [MonotoneOperator.mem_zeroSet_iff]
    exact hmax.mem_of_tendsto_toWeakSpace_of_tendsto hz_weak
      (hu_lim.comp hφ.tendsto_atTop) (fun k ↦ hu_mem (φ k))
  refine stochastic_opial_weak_tendsto hAssump.sol_nonempty
    (fun n ↦ (alg.x_adapted n).measurable.mono (ℱ.le n) le_rfl) (fun p hp ↦ ?_) hcluster
  filter_upwards [(hpoint_key p hp).2] with ω ⟨r, hr⟩
  exact ⟨r, hr.comp (tendsto_add_atTop_nat 1)⟩

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- If either `A` or `B` is monotone with modulus `φ : ℝ → ℝ≥0∞` and both `A` and `B` are
monotone, then `A + B` is monotone with modulus `φ`. -/
theorem opAdd_modulus_of_left_or_right {A : H → Set H} {B : H → H}
    (hA_mono : MonotoneOperator.IsSetMonotone A) (hB_mono : IsMonotoneOperator B)
    {φ : ℝ → ℝ≥0∞}
    (hmod : VariationalAnalysis.IsMonotoneWithModulus φ A ∨
      VariationalAnalysis.IsMonotoneWithModulus φ (MonotoneOperator.ofFun B)) :
    VariationalAnalysis.IsMonotoneWithModulus φ
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) := by
  intro x y u v hu hv
  rw [MonotoneOperator.mem_opAdd_iff] at hu hv
  obtain ⟨uA, huA, _, hBx, rfl⟩ := hu
  obtain ⟨vA, hvA, _, hBy, rfl⟩ := hv
  rw [MonotoneOperator.mem_ofFun_iff] at hBx hBy
  subst hBx hBy
  have hsplit : (uA + B x) - (vA + B y) = (uA - vA) + (B x - B y) := by abel
  rw [hsplit, inner_add_right, EReal.coe_add]
  rcases hmod with hA_mod | hB_mod
  · have hB_nn : (0 : EReal) ≤ (⟪x - y, B x - B y⟫_ℝ : EReal) := by
      have h2 := hB_mono x y
      rw [real_inner_comm] at h2
      exact EReal.coe_nonneg.2 h2
    calc (φ ‖x - y‖ : EReal) ≤ (⟪x - y, uA - vA⟫_ℝ : EReal) := hA_mod huA hvA
      _ ≤ (⟪x - y, uA - vA⟫_ℝ : EReal) + (⟪x - y, B x - B y⟫_ℝ : EReal) :=
          le_add_of_nonneg_right hB_nn
  · have hA_nn : (0 : EReal) ≤ (⟪x - y, uA - vA⟫_ℝ : EReal) :=
      EReal.coe_nonneg.2 (hA_mono huA hvA)
    have hB : (φ ‖x - y‖ : EReal) ≤ (⟪x - y, B x - B y⟫_ℝ : EReal) :=
      hB_mod (MonotoneOperator.mem_ofFun_iff.2 rfl) (MonotoneOperator.mem_ofFun_iff.2 rfl)
    calc (φ ‖x - y‖ : EReal) ≤ (⟪x - y, B x - B y⟫_ℝ : EReal) := hB
      _ ≤ (⟪x - y, uA - vA⟫_ℝ : EReal) + (⟪x - y, B x - B y⟫_ℝ : EReal) :=
          le_add_of_nonneg_left hA_nn

/-- **Almost-sure strong convergence of Algorithm 3.2 under uniform monotonicity**: if either
`A` or `B` is uniformly monotone with
an increasing modulus `φ : ℝ → ℝ≥0∞`, `(λ_n) ∈ ℓ_2(ℕ) \ ℓ_1(ℕ)`,
`∑ n, λ_n^2 ‖r_n - B(w_n)‖^2 < ∞` a.s., and `∑ n, λ_n^2 E[‖s_n - B(y_n)‖^2 | ℱ_n] < ∞` a.s., then
`zer(A + B) = {p}` is a singleton and `(x_n)` converges strongly to `p` almost surely. -/
theorem ae_tendsto_unique_zeroSet_of_uniformlyMonotone
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {A : H → Set H} {B : H → H} {L : ℝ≥0} (hAssump : StandingAssumptions A B L)
    {ℱ : Filtration ℕ mΩ} (alg : StochasticTsengFB A B ℱ P)
    {φ : ℝ → ℝ≥0∞} (hφ : VariationalAnalysis.IsIncreasingModulus φ)
    (hmod : VariationalAnalysis.IsMonotoneWithModulus φ A ∨
      VariationalAnalysis.IsMonotoneWithModulus φ (MonotoneOperator.ofFun B))
    (hlam_sq_sum : Summable (fun n ↦ (alg.lam n) ^ 2))
    (hlam_not_sum : ¬ Summable alg.lam)
    (hr_wsum : ∀ᵐ ω ∂P, Summable (fun n ↦ (alg.lam n) ^ 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2))
    (hs_wsum : ∀ᵐ ω ∂P, Summable (fun n ↦
      (alg.lam n) ^ 2 * P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω)) :
    ∃! p : H,
      p ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ alg.x n ω) atTop (𝓝 p) := by
  have hAB_mod : VariationalAnalysis.IsMonotoneWithModulus φ
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) :=
    opAdd_modulus_of_left_or_right hAssump.A_maxMono.isSetMonotone hAssump.B_mono hmod
  obtain ⟨p, hp⟩ := hAssump.sol_nonempty
  have hp_uniq :
      ∀ q ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)),
      q = p := by
    intro q hq
    by_contra hne
    have hpos : 0 < ‖q - p‖ := norm_sub_pos_iff.2 hne
    have hle := hAB_mod (MonotoneOperator.mem_zeroSet_iff.1 hq)
      (MonotoneOperator.mem_zeroSet_iff.1 hp)
    rw [sub_self, inner_zero_right, EReal.coe_zero] at hle
    have hlt := EReal.coe_ennreal_lt_coe_ennreal_iff.2 (hφ.1.2 _ hpos)
    exact (lt_of_lt_of_le (by simpa using hlt) hle).false
  refine ⟨p, ⟨hp, ?_⟩, fun q ⟨hq, _⟩ ↦ hp_uniq q hq⟩
  have hlam2_zero : Tendsto (fun n ↦ (alg.lam n) ^ 2 * (L : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa using hlam_sq_sum.tendsto_atTop_zero.mul_const ((L : ℝ) ^ 2)
  have hev_N0 := (tendsto_order.1 hlam2_zero).2 (1 / 4 : ℝ) (by norm_num)
  rw [eventually_atTop] at hev_N0
  obtain ⟨N₀, hN₀⟩ := hev_N0
  let φ₁ : ℝ → ℝ≥0∞ := fun t ↦ min (φ t) 1
  let ψ : ℝ → ℝ := fun t ↦ (φ₁ t).toReal
  have hφ₁_ne_top : ∀ t : ℝ, φ₁ t ≠ ⊤ := fun t ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hAB_mod₁ : VariationalAnalysis.IsMonotoneWithModulus φ₁
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) :=
    hAB_mod.mono fun _ _ ↦ min_le_left _ _
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ₁, hφ.1.1]
  have hψ_pos : ∀ t : ℝ, 0 < t → 0 < ψ t := fun t ht ↦
    ENNReal.toReal_pos (lt_min (hφ.1.2 t ht) one_pos).ne' (hφ₁_ne_top t)
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := fun a ha b hb hab ↦
    ENNReal.toReal_mono (hφ₁_ne_top b) (min_le_min_right 1 (hφ.2 ha hb hab))
  let ℱ' : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (k + N₀)
      mono' := fun i j hij ↦ ℱ.mono (Nat.add_le_add_right hij N₀)
      le' := fun k ↦ ℱ.le (k + N₀) }
  let V : ℕ → Ω → ℝ := fun k ω ↦ ‖alg.x (k + N₀) ω - p‖ ^ 2
  let β : ℕ → Ω → ℝ := fun k _ ↦ alg.eps (k + N₀)
  let D : ℕ → Ω → ℝ := fun k ω ↦
    (1 / 2 : ℝ) * ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 +
      2 * alg.lam (k + N₀) * ψ ‖alg.y (k + N₀) ω - p‖
  let ξ : ℕ → Ω → ℝ := fun k ω ↦
    (alg.lam (k + N₀)) ^ 2 *
        P[fun ω' ↦ ‖alg.s (k + N₀) ω' - B (alg.y (k + N₀) ω')‖ ^ 2 | ℱ (k + N₀)] ω +
      2 * (alg.lam (k + N₀)) ^ 2 * ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2 +
      ((alg.eps (k + N₀)) ^ 2 + alg.eps (k + N₀))
  have hψ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ ψ t := fun _ _ ↦ ENNReal.toReal_nonneg
  let ψ₀ : ℝ → ℝ := fun t ↦ if 0 ≤ t then ψ t else 0
  have hψ₀_mono : Monotone ψ₀ := by
    intro a b hab
    dsimp only [ψ₀]
    split_ifs with ha hb hb
    · exact hψ_mono ha hb hab
    · exact False.elim (hb (ha.trans hab))
    · exact hψ_nn b hb
    · exact le_rfl
  have hψ₀_meas : Measurable ψ₀ := hψ₀_mono.measurable
  have hV_adp : StronglyAdapted ℱ' V := fun k ↦
    ((alg.x_adapted (k + N₀)).sub stronglyMeasurable_const).norm.pow 2
  have hβ_adp : StronglyAdapted ℱ' β := fun _ ↦ stronglyMeasurable_const
  have hD_adp : StronglyAdapted ℱ' D := by
    intro k
    have hψ_y : StronglyMeasurable[ℱ (k + N₀)] (fun ω ↦ ψ ‖alg.y (k + N₀) ω - p‖) := by
      have hnorm_m : Measurable[ℱ (k + N₀)] (fun ω ↦ ‖alg.y (k + N₀) ω - p‖) :=
        ((alg.y_adapted (k + N₀)).sub (stronglyMeasurable_const (b := p))).norm.measurable
      convert (hψ₀_meas.comp hnorm_m).stronglyMeasurable using 1
      ext ω
      simp [ψ₀, norm_nonneg _]
    exact (stronglyMeasurable_const.mul
      (((alg.w_adapted (k + N₀)).sub (alg.y_adapted (k + N₀))).norm.pow 2)).add
      (stronglyMeasurable_const.mul hψ_y)
  have hξ_adp : StronglyAdapted ℱ' ξ := fun k ↦
    ((stronglyMeasurable_const.mul stronglyMeasurable_condExp).add
      (stronglyMeasurable_const.mul
        (((alg.r_adapted (k + N₀)).sub
          (hAssump.B_lip.continuous.comp_stronglyMeasurable
            (alg.w_adapted (k + N₀)))).norm.pow 2))).add
      stronglyMeasurable_const
  have hV_int : ∀ k, Integrable (V k) P := fun k ↦
    integrable_norm_sq_of_memLp ((alg.x_memLp (k + N₀)).sub (memLp_const p))
  have hce_nn : ∀ n, 0 ≤ᵐ[P] P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] := fun _ ↦
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hD_nn : ∀ k, 0 ≤ᵐ[P] D k := fun k ↦ Eventually.of_forall fun ω ↦
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (alg.lam_pos _).le) (hψ_nn _ (norm_nonneg _)))
  have hξ_nn : ∀ k, 0 ≤ᵐ[P] ξ k := by
    intro k
    filter_upwards [hce_nn (k + N₀)] with ω hω
    dsimp only [ξ, Pi.zero_apply]
    have h1 : 0 ≤ (alg.lam (k + N₀)) ^ 2 *
        P[fun ω' ↦ ‖alg.s (k + N₀) ω' - B (alg.y (k + N₀) ω')‖ ^ 2 | ℱ (k + N₀)] ω :=
      mul_nonneg (sq_nonneg _) hω
    have h2 : 0 ≤ 2 * (alg.lam (k + N₀)) ^ 2 *
        ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    have h3 : 0 ≤ (alg.eps (k + N₀)) ^ 2 + alg.eps (k + N₀) :=
      add_nonneg (sq_nonneg _) (alg.eps_nonneg _)
    linarith
  have hce_ineq : ∀ k, P[V (k + 1) | ℱ' k] ≤ᵐ[P] fun ω ↦ (1 + β k ω) * V k ω - D k ω + ξ k ω := by
    intro k
    have hidx : k + 1 + N₀ = (k + N₀) + 1 := by omega
    have hbase := condExp_norm_sq_le_of_modulus hAssump alg hAB_mod₁ (k + N₀) hp
    filter_upwards [hbase] with ω hω
    dsimp only [V, β, D, ξ, ℱ'] at hω ⊢
    rw [hidx]
    have hyoung : 2 * ⟪B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω),
        B (alg.w (k + N₀) ω) - alg.r (k + N₀) ω⟫_ℝ ≤
        (L : ℝ) ^ 2 * ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 +
        ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2 := by
      have hcs := real_inner_le_norm (B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω))
        (B (alg.w (k + N₀) ω) - alg.r (k + N₀) ω)
      have hsq : 2 * (‖B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω)‖ *
          ‖B (alg.w (k + N₀) ω) - alg.r (k + N₀) ω‖) ≤
          ‖B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω)‖ ^ 2 +
          ‖B (alg.w (k + N₀) ω) - alg.r (k + N₀) ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω)‖ -
          ‖B (alg.w (k + N₀) ω) - alg.r (k + N₀) ω‖)]
      have hlip : ‖B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω)‖ ^ 2 ≤
          (L : ℝ) ^ 2 * ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 := by
        rw [norm_sub_rev (alg.w (k + N₀) ω) (alg.y (k + N₀) ω)]
        have hl := hAssump.B_lip.norm_sub_le (alg.y (k + N₀) ω) (alg.w (k + N₀) ω)
        calc ‖B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω)‖ ^ 2
              ≤ ((L : ℝ) * ‖alg.y (k + N₀) ω - alg.w (k + N₀) ω‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hl 2
          _ = (L : ℝ) ^ 2 * ‖alg.y (k + N₀) ω - alg.w (k + N₀) ω‖ ^ 2 := by ring
      rw [norm_sub_rev (B (alg.w (k + N₀) ω)) (alg.r (k + N₀) ω)] at hcs hsq
      linarith
    have hlam2 : 0 ≤ (alg.lam (k + N₀)) ^ 2 := sq_nonneg _
    have hcoeff : (1 / 2 : ℝ) ≤ 1 - 2 * (alg.lam (k + N₀)) ^ 2 * (L : ℝ) ^ 2 := by
      have hlt := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      linarith
    have hwy_nn : 0 ≤ ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 := sq_nonneg _
    have h1 : 2 * (alg.lam (k + N₀)) ^ 2 *
        ⟪B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω),
          B (alg.w (k + N₀) ω) - alg.r (k + N₀) ω⟫_ℝ ≤
        (alg.lam (k + N₀)) ^ 2 * ((L : ℝ) ^ 2 * ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 +
          ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2) := by
      calc 2 * (alg.lam (k + N₀)) ^ 2 *
            ⟪B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω),
              B (alg.w (k + N₀) ω) - alg.r (k + N₀) ω⟫_ℝ
          = (alg.lam (k + N₀)) ^ 2 * (2 *
              ⟪B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω),
                B (alg.w (k + N₀) ω) - alg.r (k + N₀) ω⟫_ℝ) := by ring
        _ ≤ (alg.lam (k + N₀)) ^ 2 * ((L : ℝ) ^ 2 * ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 +
              ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hyoung hlam2
    have h2 : (1 / 2 : ℝ) * ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 ≤
        (1 - 2 * (alg.lam (k + N₀)) ^ 2 * (L : ℝ) ^ 2) *
          ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff hwy_nn
    calc P[fun ω' ↦ ‖alg.x ((k + N₀) + 1) ω' - p‖ ^ 2 | ℱ (k + N₀)] ω
        ≤ (1 + alg.eps (k + N₀)) * ‖alg.x (k + N₀) ω - p‖ ^ 2 -
            (1 - (alg.lam (k + N₀)) ^ 2 * (L : ℝ) ^ 2) *
              ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 +
            (alg.lam (k + N₀)) ^ 2 *
              P[fun ω' ↦ ‖alg.s (k + N₀) ω' - B (alg.y (k + N₀) ω')‖ ^ 2 | ℱ (k + N₀)] ω +
            (alg.lam (k + N₀)) ^ 2 * ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2 +
            2 * (alg.lam (k + N₀)) ^ 2 *
              ⟪B (alg.y (k + N₀) ω) - B (alg.w (k + N₀) ω),
                B (alg.w (k + N₀) ω) - alg.r (k + N₀) ω⟫_ℝ -
            2 * alg.lam (k + N₀) * ψ ‖alg.y (k + N₀) ω - p‖ +
            ((alg.eps (k + N₀)) ^ 2 + alg.eps (k + N₀)) := hω
      _ ≤ (1 + alg.eps (k + N₀)) * ‖alg.x (k + N₀) ω - p‖ ^ 2 -
            (1 - (alg.lam (k + N₀)) ^ 2 * (L : ℝ) ^ 2) *
              ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 -
            2 * alg.lam (k + N₀) * ψ ‖alg.y (k + N₀) ω - p‖ +
            (alg.lam (k + N₀)) ^ 2 *
              P[fun ω' ↦ ‖alg.s (k + N₀) ω' - B (alg.y (k + N₀) ω')‖ ^ 2 | ℱ (k + N₀)] ω +
            (alg.lam (k + N₀)) ^ 2 * ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2 +
            (alg.lam (k + N₀)) ^ 2 * ((L : ℝ) ^ 2 * ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 +
              ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2) +
            ((alg.eps (k + N₀)) ^ 2 + alg.eps (k + N₀)) := by linarith [h1]
      _ = (1 + alg.eps (k + N₀)) * ‖alg.x (k + N₀) ω - p‖ ^ 2 -
            ((1 - 2 * (alg.lam (k + N₀)) ^ 2 * (L : ℝ) ^ 2) *
              ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 +
              2 * alg.lam (k + N₀) * ψ ‖alg.y (k + N₀) ω - p‖) +
            ((alg.lam (k + N₀)) ^ 2 *
              P[fun ω' ↦ ‖alg.s (k + N₀) ω' - B (alg.y (k + N₀) ω')‖ ^ 2 | ℱ (k + N₀)] ω +
            2 * (alg.lam (k + N₀)) ^ 2 * ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2 +
            ((alg.eps (k + N₀)) ^ 2 + alg.eps (k + N₀))) := by ring
      _ ≤ (1 + alg.eps (k + N₀)) * ‖alg.x (k + N₀) ω - p‖ ^ 2 -
            ((1 / 2 : ℝ) * ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2 +
              2 * alg.lam (k + N₀) * ψ ‖alg.y (k + N₀) ω - p‖) +
            ((alg.lam (k + N₀)) ^ 2 *
              P[fun ω' ↦ ‖alg.s (k + N₀) ω' - B (alg.y (k + N₀) ω')‖ ^ 2 | ℱ (k + N₀)] ω +
            2 * (alg.lam (k + N₀)) ^ 2 * ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2 +
            ((alg.eps (k + N₀)) ^ 2 + alg.eps (k + N₀))) := by linarith [h2]
  have hasm : MeasureTheory.IsAlmostSupermartingale V β D ξ ℱ' P := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    exact ⟨hV_adp, hβ_adp, hD_adp, hξ_adp, hV_int,
      fun _ ↦ Eventually.of_forall fun _ ↦ sq_nonneg _,
      fun _ ↦ Eventually.of_forall fun _ ↦ alg.eps_nonneg _,
      hD_nn, hξ_nn, hce_ineq⟩
  have hβ_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ β k ω) :=
    Eventually.of_forall fun _ ↦ (summable_nat_add_iff N₀).2 alg.eps_summable
  have hξ_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ ξ k ω) := by
    filter_upwards [hs_wsum, hr_wsum] with ω hsω hrω
    have hs' := (summable_nat_add_iff N₀).2 hsω
    have hr' := ((summable_nat_add_iff N₀).2 hrω).mul_left 2
    have he' := (summable_nat_add_iff N₀).2
      ((summable_sq_of_summable_nonneg alg.eps_nonneg alg.eps_summable).add alg.eps_summable)
    have hr'' : Summable (fun k ↦ 2 * (alg.lam (k + N₀)) ^ 2 *
        ‖alg.r (k + N₀) ω - B (alg.w (k + N₀) ω)‖ ^ 2) := by
      simpa [mul_assoc] using hr'
    exact (hs'.add hr'').add he'
  obtain ⟨hD_sum, hV_lim⟩ := robbins_siegmund_convergence hasm hβ_sum hξ_sum
  filter_upwards [hD_sum, hV_lim] with ω hDω ⟨v, hv_nn, hv⟩
  have hnorm_lim : Tendsto (fun n ↦ ‖alg.x n ω - p‖) atTop (𝓝 (Real.sqrt v)) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hsqrt := (Real.continuous_sqrt.tendsto v).comp hv
    simpa [V, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hwy_sum : Summable (fun k ↦ (1 / 2 : ℝ) * ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2) :=
    hDω.of_nonneg_of_le (fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
      (fun k ↦ le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) (alg.lam_pos _).le) (hψ_nn _ (norm_nonneg _))))
  have hψ_sum : Summable (fun k ↦ 2 * alg.lam (k + N₀) * ψ ‖alg.y (k + N₀) ω - p‖) :=
    hDω.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) (alg.lam_pos _).le) (hψ_nn _ (norm_nonneg _)))
      (fun k ↦ le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _)))
  have hwy_lim : Tendsto (fun n ↦ ‖alg.w n ω - alg.y n ω‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hsq_lim : Tendsto (fun k ↦ ‖alg.w (k + N₀) ω - alg.y (k + N₀) ω‖ ^ 2) atTop (𝓝 0) := by
      simpa using hwy_sum.tendsto_atTop_zero.const_mul 2
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hxw_lim : Tendsto (fun n ↦ ‖alg.x n ω - alg.w n ω‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) alg.eps_summable.tendsto_atTop_zero
    rw [alg.w_eq n ω, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inertialParam_nonneg alg.θ_nonneg (alg.eps_nonneg n) _ _)]
    exact inertialParam_mul_norm_le (alg.eps_nonneg n) _ _
  have hxy_lim : Tendsto (fun n ↦ ‖alg.x n ω - alg.y n ω‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hxw_lim.add hwy_lim)
    calc ‖alg.x n ω - alg.y n ω‖ = ‖(alg.x n ω - alg.w n ω) + (alg.w n ω - alg.y n ω)‖ := by abel_nf
      _ ≤ ‖alg.x n ω - alg.w n ω‖ + ‖alg.w n ω - alg.y n ω‖ := norm_add_le _ _
  have hψ_full_sum : Summable (fun n ↦ alg.lam n * ψ ‖alg.y n ω - p‖) := by
    rw [← summable_nat_add_iff N₀]
    have hhalf : Summable (fun k ↦ (1 / 2 : ℝ) *
        (2 * alg.lam (k + N₀) * ψ ‖alg.y (k + N₀) ω - p‖)) := hψ_sum.mul_left (1 / 2 : ℝ)
    convert hhalf using 1
    ext k
    ring
  have hsqrt_zero : Real.sqrt v = 0 := by
    by_contra hne0
    have hpos_r : 0 < Real.sqrt v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne0)
    have hfreq_y : ∀ η > 0, ∃ᶠ n in atTop, ‖alg.y n ω - p‖ < η := by
      intro η hη
      by_contra hnot_freq
      rw [not_frequently] at hnot_freq
      have hψ_ge : ∀ᶠ n in atTop, ψ η ≤ ψ ‖alg.y n ω - p‖ := by
        filter_upwards [hnot_freq] with n hn
        push Not at hn
        exact hψ_mono hη.le (norm_nonneg _) hn
      rw [eventually_atTop] at hψ_ge
      obtain ⟨N₃, hN₃⟩ := hψ_ge
      have hlam_sum : Summable alg.lam := by
        rw [← summable_nat_add_iff N₃]
        have hdom : Summable (fun k ↦ ψ η * alg.lam (k + N₃)) := by
          refine ((summable_nat_add_iff N₃).2 hψ_full_sum).of_nonneg_of_le
            (fun k ↦ mul_nonneg (hψ_pos η hη).le (alg.lam_pos _).le) (fun k ↦ ?_)
          calc ψ η * alg.lam (k + N₃) ≤ ψ ‖alg.y (k + N₃) ω - p‖ * alg.lam (k + N₃) :=
                mul_le_mul_of_nonneg_right (hN₃ (k + N₃) (Nat.le_add_left N₃ k)) (alg.lam_pos _).le
            _ = alg.lam (k + N₃) * ψ ‖alg.y (k + N₃) ω - p‖ := mul_comm _ _
        have hscaled := hdom.mul_left (ψ η)⁻¹
        convert hscaled using 1
        ext k
        field_simp [(hψ_pos η hη).ne']
      exact hlam_not_sum hlam_sum
    have hN₁' := (tendsto_order.1 hnorm_lim).1 (Real.sqrt v / 2) (by linarith)
    have hN₂' := (tendsto_order.1 hxy_lim).2 (Real.sqrt v / 4) (by linarith)
    rw [eventually_atTop] at hN₁' hN₂'
    obtain ⟨N₁, hN₁⟩ := hN₁'
    obtain ⟨N₂, hN₂⟩ := hN₂'
    have hev : ∀ᶠ n in atTop, Real.sqrt v / 4 ≤ ‖alg.y n ω - p‖ := by
      rw [eventually_atTop]
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : Real.sqrt v / 2 < ‖alg.x n ω - p‖ := hN₁ n (le_of_max_le_left hn)
      have h2 : ‖alg.x n ω - alg.y n ω‖ < Real.sqrt v / 4 := hN₂ n (le_of_max_le_right hn)
      have htri : ‖alg.x n ω - p‖ ≤ ‖alg.x n ω - alg.y n ω‖ + ‖alg.y n ω - p‖ := by
        calc ‖alg.x n ω - p‖ = ‖(alg.x n ω - alg.y n ω) + (alg.y n ω - p)‖ := by abel_nf
          _ ≤ ‖alg.x n ω - alg.y n ω‖ + ‖alg.y n ω - p‖ := norm_add_le _ _
      linarith
    have hcontra := (hfreq_y (Real.sqrt v / 4) (by linarith)).and_eventually hev
    obtain ⟨n, hn1, hn2⟩ := hcontra.exists
    linarith
  rw [hsqrt_zero] at hnorm_lim
  rwa [tendsto_iff_norm_sub_tendsto_zero]

omit [CompleteSpace H] in
/-- **Remark 3.6(1)**: if `(λ_n)` is square-summable and the conditional second moments of
`r_n - B(w_n)` and `s_n - B(y_n)` are uniformly bounded almost surely, then the weighted
stochastic error series `\eqref{dkv}` converge almost surely. -/
theorem ae_summable_weighted_sq_of_bounded_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {A : H → Set H} {B : H → H} {ℱ : Filtration ℕ mΩ} (alg : StochasticTsengFB A B ℱ P)
    (hlam_sq : Summable (fun n ↦ (alg.lam n) ^ 2))
    (hbdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n,
      ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 ≤ C ∧
      P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω ≤ C) :
    (∀ᵐ ω ∂P, Summable (fun n ↦ (alg.lam n) ^ 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂P, Summable (fun n ↦
        (alg.lam n) ^ 2 * P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω)) := by
  have hce_nn : ∀ᵐ ω ∂P, ∀ n,
      0 ≤ P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω :=
    ae_all_iff.2 fun _ ↦ condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  refine ⟨?_, ?_⟩
  · filter_upwards [hbdd] with ω ⟨C, hC⟩
    refine (hlam_sq.mul_right (max C 0)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left ((hC n).1.trans (le_max_left C 0)) (sq_nonneg _))
  · filter_upwards [hbdd, hce_nn] with ω ⟨C, hC⟩ hnn
    refine (hlam_sq.mul_right (max C 0)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (sq_nonneg _) (hnn n))
      (fun n ↦ mul_le_mul_of_nonneg_left ((hC n).2.trans (le_max_left C 0)) (sq_nonneg _))

end ConvergenceTheorems

end Papers.arxiv_2202_09759
