module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolas Koumpis, Anastasios Tsiamis, and Dionysios Kalogerias, "State-Output Risk-Constrained
Quadratic Control of Partially Observed Linear Systems", arXiv:2204.08548 (arXiv:2204.08548v1),
https://arxiv.org/abs/2204.08548. Original paper copyright (c) 2022 Nikolas Koumpis, Anastasios
Tsiamis, and Dionysios Kalogerias, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.Riccati.Basic
public import Papers.arxiv_2204_08548.RiskReformulation
public import Papers.arxiv_2204_08548.Separation

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Risk-Averse Policies and Dynamic Programming (Theorem 2)

This module formalizes Theorem 2 (Section 3.2, eq. (16), `main.tex:347–375`) and
Appendix 6.3 (`main.tex:858–1033`) of `arXiv:2204.08548v1`, solving the finite-horizon
dynamic programming relaxation of the TQCQP variational Lagrangian in closed form.

## Main declarations

- `Papers.arxiv_2204_08548.riskTrackingTStep`,
  `Papers.arxiv_2204_08548.riskLinearSStep`: steps-to-go backward recursions for `T_t` and
  `S_t` with corrected left-multiplication transposes `(A + B K)ᵀ`.
- `Papers.arxiv_2204_08548.riskRiccatiV`, `Papers.arxiv_2204_08548.riskFeedbackK`,
  `Papers.arxiv_2204_08548.riskTrackingT`, `Papers.arxiv_2204_08548.riskLinearS`,
  `Papers.arxiv_2204_08548.riskMeanBiasH`, `Papers.arxiv_2204_08548.riskSkewBiasL`:
  time-indexed backward policy parameters for horizon `N`.
- `Papers.arxiv_2204_08548.bellmanStepCompletion`: single-step algebraic completion of
  squares including the linear drift (`w̄`) and risk-skewness (`M_{μ_{s,o}}`) terms.
- `Papers.arxiv_2204_08548.noiseBellmanConst`,
  `Papers.arxiv_2204_08548.bellmanValueFunc`: `ℱ_t`-measurable Bellman value function and
  conditional tail cost-to-go identities.
- `Papers.arxiv_2204_08548.condExp_tailDpCost_terminal`,
  `Papers.arxiv_2204_08548.condExp_stage_add_bellmanValueFunc_step`,
  `Papers.arxiv_2204_08548.condExp_tailDpCost_eq_bellmanValueFunc_add_sum`: finite-horizon
  Bellman conditional expectation identities (Theorem 2 causal controller construction, optimality,
  and discrepancy counterexamples live in `Papers.arxiv_2204_08548.PolicyOptimality`).

## Source correspondence

Corresponds to Section 3.2 (Theorem 2, eq. (16)) and Appendix 6.3 (`main.tex:858–1033`) of
`arXiv:2204.08548v1`, with the following adjustments:

- In `arXiv:2204.08548v1` Theorem 2, the recursions print
  `T_{t-1} = (V_t + T_t)(A + B K_{t-1})` and `S_{t-1} = S_t(A + B K_{t-1}) + I`, omitting the
  transposes `(A + B K_{t-1})ᵀ` on the left (whereas Appendix 6.3 at `main.tex:1023–1024` prints
  the transposed order).
- In Theorem 2 (`main.tex:371`), `p_{t-1}` prints `+ Mᵀ S_t w̄` (which fails to conform when `q ≠ n`
  and differs from `w̄ᵀ S_t M_{μ_{s,o}}` when `S_t` is asymmetric).
- In Theorem 2 (`main.tex:371`), `p_{t-1}` prints `+ tr(Q_{μ_{s,o}} Σ_{t|t})` instead of
  `+ tr(Q_{μ_{s,o}} Σ_{t-1|t-1}) + tr(V_t Σ_{t|t-1})`, and treats `Σ_{t|t}` as deterministic
  (whereas in general non-Gaussian systems `p_t` propagates `E[p_t | ℱ_{t-1}]`).
- In Appendix 6.3 (`main.tex:967, 975, 1022, 1025`), the expression for `V_{N-1}` prints
  `Aᵀ V_N` instead of `Aᵀ V_N A`, and the expression for `p_{N-1}` omits
  `tr(Q_{μ_{s,o}} Σ_{N-1|N-1})` and writes `tr(V_N Σ_{N-1|N-1})` instead of
  `tr(Aᵀ V_N A Σ_{N-1|N-1})`.
-/

public section

namespace Papers.arxiv_2204_08548

open MeasureTheory
open scoped Matrix MeasureTheory ProbabilityTheory ENNReal

section BackwardRecursions

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Steps-to-go backward recursion for the drift-tracking matrix `T_k`: `T_0 = 0` and
`T_{k+1} = (A + B K_k)ᵀ (V_k + T_k)` where `V_k = riccatiIter A B Qμ R Qμ k` and
`K_k = -lqrGain A B R V_k`. -/
@[expose] noncomputable def riskTrackingTStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | k + 1 =>
      let Vk := Matrix.riccatiIter A B Qμ R Qμ k
      let Kk := -(Matrix.lqrGain A B R Vk)
      (A + B * Kk)ᵀ * (Vk + riskTrackingTStep A B Qμ R k)

@[simp, grind =]
lemma riskTrackingTStep_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) :
    riskTrackingTStep A B Qμ R 0 = 0 := rfl

@[simp, grind =]
lemma riskTrackingTStep_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (k : ℕ) :
    riskTrackingTStep A B Qμ R (k + 1) =
      (A + B * (-(Matrix.lqrGain A B R (Matrix.riccatiIter A B Qμ R Qμ k))))ᵀ *
        (Matrix.riccatiIter A B Qμ R Qμ k + riskTrackingTStep A B Qμ R k) := rfl

/-- Steps-to-go backward recursion for the linear risk-compensation matrix `S_k`: `S_0 = 1` and
`S_{k+1} = (A + B K_k)ᵀ S_k + 1`. -/
@[expose] noncomputable def riskLinearSStep [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | k + 1 =>
      let Vk := Matrix.riccatiIter A B Qμ R Qμ k
      let Kk := -(Matrix.lqrGain A B R Vk)
      (A + B * Kk)ᵀ * riskLinearSStep A B Qμ R k + 1

@[simp, grind =]
lemma riskLinearSStep_zero [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) :
    riskLinearSStep A B Qμ R 0 = 1 := rfl

@[simp, grind =]
lemma riskLinearSStep_succ [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (k : ℕ) :
    riskLinearSStep A B Qμ R (k + 1) =
      (A + B * (-(Matrix.lqrGain A B R (Matrix.riccatiIter A B Qμ R Qμ k))))ᵀ *
        riskLinearSStep A B Qμ R k + 1 := rfl

/-- Time-indexed Riccati value matrix `V_t` for horizon `N`, starting from `V_N = Q_μ`. -/
@[expose] noncomputable def riskRiccatiV (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N t : ℕ) : Matrix n n ℝ :=
  Matrix.riccatiIter A B Qμ R Qμ (N - t)

/-- Time-indexed optimal linear feedback gain `K_t = -(Bᵀ V_{t+1} B + R)⁻¹ Bᵀ V_{t+1} A`. -/
@[expose] noncomputable def riskFeedbackK (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N t : ℕ) : Matrix m n ℝ :=
  -(Matrix.lqrGain A B R (riskRiccatiV A B Qμ R N (t + 1)))

/-- Time-indexed drift-tracking matrix `T_t` for horizon `N`, starting from `T_N = 0`. -/
@[expose] noncomputable def riskTrackingT (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N t : ℕ) : Matrix n n ℝ :=
  riskTrackingTStep A B Qμ R (N - t)

/-- Time-indexed linear risk matrix `S_t` for horizon `N`, starting from `S_N = 1`. -/
@[expose] noncomputable def riskLinearS [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N t : ℕ) : Matrix n n ℝ :=
  riskLinearSStep A B Qμ R (N - t)

/-- Time-indexed affine mean-drift compensation
`h_t = -(Bᵀ V_{t+1} B + R)⁻¹ Bᵀ (V_{t+1} + T_{t+1}) w̄`. -/
@[expose] noncomputable def riskMeanBiasH (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar : n → ℝ) (N t : ℕ) : m → ℝ :=
  -((Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))⁻¹ *ᵥ
    (Bᵀ *ᵥ ((riskRiccatiV A B Qμ R N (t + 1) + riskTrackingT A B Qμ R N (t + 1)) *ᵥ wbar)))

/-- Time-indexed affine skewness compensation
`l_t = -(1/2) (Bᵀ V_{t+1} B + R)⁻¹ Bᵀ S_{t+1} M_μ`. -/
@[expose] noncomputable def riskSkewBiasL [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (Mμ : n → ℝ) (N t : ℕ) : m → ℝ :=
  -((1 / 2 : ℝ) •
    ((Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))⁻¹ *ᵥ
      (Bᵀ *ᵥ (riskLinearS A B Qμ R N (t + 1) *ᵥ Mμ))))

lemma riskRiccatiV_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N t : ℕ) :
    riskRiccatiV A B Qμ R N t = Matrix.riccatiIter A B Qμ R Qμ (N - t) := rfl

lemma riskFeedbackK_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N t : ℕ) :
    riskFeedbackK A B Qμ R N t = -(Matrix.lqrGain A B R (riskRiccatiV A B Qμ R N (t + 1))) := rfl

lemma riskTrackingT_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N t : ℕ) :
    riskTrackingT A B Qμ R N t = riskTrackingTStep A B Qμ R (N - t) := rfl

lemma riskLinearS_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N t : ℕ) :
    riskLinearS A B Qμ R N t = riskLinearSStep A B Qμ R (N - t) := rfl

lemma riskMeanBiasH_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (wbar : n → ℝ) (N t : ℕ) :
    riskMeanBiasH A B Qμ R wbar N t =
      -((Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))⁻¹ *ᵥ
        (Bᵀ *ᵥ ((riskRiccatiV A B Qμ R N (t + 1) +
          riskTrackingT A B Qμ R N (t + 1)) *ᵥ wbar))) := rfl

lemma riskSkewBiasL_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (Mμ : n → ℝ) (N t : ℕ) :
    riskSkewBiasL A B Qμ R Mμ N t =
      -((1 / 2 : ℝ) •
        ((Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))⁻¹ *ᵥ
          (Bᵀ *ᵥ (riskLinearS A B Qμ R N (t + 1) *ᵥ Mμ)))) := rfl

@[simp, grind =]
lemma riskRiccatiV_terminal (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) :
    riskRiccatiV A B Qμ R N N = Qμ := by simp [riskRiccatiV]

@[simp, grind =]
lemma riskTrackingT_terminal (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) :
    riskTrackingT A B Qμ R N N = 0 := by simp [riskTrackingT]

@[simp, grind =]
lemma riskLinearS_terminal [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) :
    riskLinearS A B Qμ R N N = 1 := by simp [riskLinearS]

lemma riskRiccatiV_step (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) {N t : ℕ} (ht : t < N) :
    riskRiccatiV A B Qμ R N t =
      Matrix.riccatiStep A B Qμ R (riskRiccatiV A B Qμ R N (t + 1)) := by
  have hexp : N - t = (N - (t + 1)) + 1 := by omega
  rw [riskRiccatiV_def, riskRiccatiV_def, hexp, Matrix.riccatiIter_succ]

lemma riskTrackingT_step (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) {N t : ℕ} (ht : t < N) :
    riskTrackingT A B Qμ R N t =
      (A + B * riskFeedbackK A B Qμ R N t)ᵀ *
        (riskRiccatiV A B Qμ R N (t + 1) + riskTrackingT A B Qμ R N (t + 1)) := by
  have hexp : N - t = (N - (t + 1)) + 1 := by omega
  rw [riskTrackingT_def, riskTrackingT_def, riskRiccatiV_def, riskFeedbackK_def,
    riskRiccatiV_def, hexp, riskTrackingTStep_succ]

lemma riskLinearS_step [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) {N t : ℕ} (ht : t < N) :
    riskLinearS A B Qμ R N t =
      (A + B * riskFeedbackK A B Qμ R N t)ᵀ * riskLinearS A B Qμ R N (t + 1) + 1 := by
  have hexp : N - t = (N - (t + 1)) + 1 := by omega
  rw [riskLinearS_def, riskLinearS_def, riskFeedbackK_def, riskRiccatiV_def, hexp,
    riskLinearSStep_succ]

lemma posSemidef_riskRiccatiV (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Qμ : Matrix n n ℝ} {R : Matrix m m ℝ} (hQμ : Qμ.PosSemidef) (hR : R.PosDef) (N t : ℕ) :
    (riskRiccatiV A B Qμ R N t).PosSemidef :=
  Matrix.posSemidef_riccatiIter A B hQμ hR hQμ (N - t)

end BackwardRecursions

section SingleStepAlgebra

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Single-step algebraic completion of squares with drift `w̄` and linear weight `M_μ`:
completes the quadratic-plus-affine Bellman objective into the next-step value function plus the
control-deviation quadratic penalty `quadForm (R + Bᵀ V B) (u - (K x + h + l))`. -/
theorem bellmanStepCompletion (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Qμ : Matrix n n ℝ) {R : Matrix m m ℝ} {V : Matrix n n ℝ}
    (T S : Matrix n n ℝ) (hR : R.PosDef) (hV : V.PosSemidef)
    (wbar Mμ : n → ℝ) (x : n → ℝ) (u : m → ℝ) :
    let H := Matrix.lqrControlHessian B R V
    let K := -(Matrix.lqrGain A B R V)
    let h := -(H⁻¹ *ᵥ (Bᵀ *ᵥ ((V + T) *ᵥ wbar)))
    let l := -((1 / 2 : ℝ) • (H⁻¹ *ᵥ (Bᵀ *ᵥ (S *ᵥ Mμ))))
    let uStar := K *ᵥ x + h + l
    let V' := Matrix.riccatiStep A B Qμ R V
    let T' := (A + B * K)ᵀ * (V + T)
    let S' := (A + B * K)ᵀ * S + 1
    quadForm Qμ x + x ⬝ᵥ Mμ + quadForm R u +
      quadForm V (A *ᵥ x + B *ᵥ u + wbar) +
      2 * ((A *ᵥ x + B *ᵥ u + wbar) ⬝ᵥ (T *ᵥ wbar)) +
      (A *ᵥ x + B *ᵥ u + wbar) ⬝ᵥ (S *ᵥ Mμ) =
    quadForm V' x + 2 * (x ⬝ᵥ (T' *ᵥ wbar)) + x ⬝ᵥ (S' *ᵥ Mμ) +
      quadForm H (u - uStar) - quadForm H (h + l) +
      wbar ⬝ᵥ ((V + (2 : ℝ) • T) *ᵥ wbar) + wbar ⬝ᵥ (S *ᵥ Mμ) := by
  intro H K h l uStar V' T' S'
  have hVsymm : V.IsSymm := hV.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hHpd : H.PosDef := Matrix.posDef_lqrControlHessian B hR hV
  have hHsymm : H.IsSymm := Matrix.isSymm_lqrControlHessian B hRsymm hVsymm
  have hHunit : IsUnit H := hHpd.isUnit
  have hH_mul_inv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hHunit)
  have hcomp := Matrix.lqr_step_completion_of_squares A B Qμ hR hV x u
  change x ⬝ᵥ (Qμ *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (V *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (V' *ᵥ x) +
        (u + Matrix.lqrGain A B R V *ᵥ x) ⬝ᵥ (H *ᵥ (u + Matrix.lqrGain A B R V *ᵥ x)) at hcomp
  have huv_eq : u + Matrix.lqrGain A B R V *ᵥ x = u - K *ᵥ x := by
    simp [K, Matrix.neg_mulVec, sub_eq_add_neg]
  rw [huv_eq] at hcomp
  let v : m → ℝ := u - K *ᵥ x
  have hHhl : H *ᵥ (h + l) =
      -(Bᵀ *ᵥ ((V + T) *ᵥ wbar) + (1 / 2 : ℝ) • (Bᵀ *ᵥ (S *ᵥ Mμ))) := by
    rw [Matrix.mulVec_add]
    have hh : H *ᵥ h = -(Bᵀ *ᵥ ((V + T) *ᵥ wbar)) := by
      dsimp only [h]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hH_mul_inv, Matrix.one_mulVec]
    have hl : H *ᵥ l = -((1 / 2 : ℝ) • (Bᵀ *ᵥ (S *ᵥ Mμ))) := by
      dsimp only [l]
      rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hH_mul_inv,
        Matrix.one_mulVec]
    rw [hh, hl]; abel
  have hquad_u : quadForm H (u - uStar) =
      quadForm H v - 2 * (v ⬝ᵥ (H *ᵥ (h + l))) + quadForm H (h + l) := by
    have hdiff : u - uStar = v - (h + l) := by
      dsimp only [uStar, v]; ext i; simp; ring
    rw [hdiff, quadForm_sub_of_isSymm hHsymm]
  have hv_lin : 2 * (v ⬝ᵥ (H *ᵥ (h + l))) =
      -(2 * ((u - K *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ ((V + T) *ᵥ wbar))) +
        (u - K *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ (S *ᵥ Mμ))) := by
    rw [hHhl, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul]
    dsimp only [v]; ring
  have hdot_BT : ∀ (z : m → ℝ) (y : n → ℝ), z ⬝ᵥ (Bᵀ *ᵥ y) = (B *ᵥ z) ⬝ᵥ y := fun z y ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hquad_V : quadForm V (A *ᵥ x + B *ᵥ u + wbar) =
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (V *ᵥ (A *ᵥ x + B *ᵥ u)) +
        2 * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (V *ᵥ wbar)) + wbar ⬝ᵥ (V *ᵥ wbar) := by
    simpa [quadForm_def] using quadForm_add_of_isSymm hVsymm (A *ᵥ x + B *ᵥ u) wbar
  have hT'_w : x ⬝ᵥ (T' *ᵥ wbar) =
      (A *ᵥ x) ⬝ᵥ ((V + T) *ᵥ wbar) + (B *ᵥ (K *ᵥ x)) ⬝ᵥ ((V + T) *ᵥ wbar) := by
    dsimp only [T']
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.add_mulVec, Matrix.mulVec_mulVec, add_dotProduct]
  have hS'_M : x ⬝ᵥ (S' *ᵥ Mμ) =
      (A *ᵥ x) ⬝ᵥ (S *ᵥ Mμ) + (B *ᵥ (K *ᵥ x)) ⬝ᵥ (S *ᵥ Mμ) + x ⬝ᵥ Mμ := by
    dsimp only [S']
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      add_dotProduct]
  have hVT_expand : ∀ z : n → ℝ, z ⬝ᵥ ((V + T) *ᵥ wbar) = z ⬝ᵥ (V *ᵥ wbar) + z ⬝ᵥ (T *ᵥ wbar) :=
    fun z ↦ by rw [Matrix.add_mulVec, dotProduct_add]
  have hw_expand : wbar ⬝ᵥ ((V + (2 : ℝ) • T) *ᵥ wbar) =
      wbar ⬝ᵥ (V *ᵥ wbar) + 2 * (wbar ⬝ᵥ (T *ᵥ wbar)) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [quadForm_def Qμ x, quadForm_def R u, hquad_V, quadForm_def V' x]
  rw [hquad_u, hv_lin, hT'_w, hS'_M, hw_expand]
  simp only [Matrix.mulVec_sub, hdot_BT, hVT_expand]
  have hadd_split : ∀ (a b c : n → ℝ), (a + b + c) ⬝ᵥ (T *ᵥ wbar) =
      a ⬝ᵥ (T *ᵥ wbar) + b ⬝ᵥ (T *ᵥ wbar) + c ⬝ᵥ (T *ᵥ wbar) := fun a b c ↦ by
    simp only [add_dotProduct]
  have hadd_split_S : ∀ (a b c : n → ℝ), (a + b + c) ⬝ᵥ (S *ᵥ Mμ) =
      a ⬝ᵥ (S *ᵥ Mμ) + b ⬝ᵥ (S *ᵥ Mμ) + c ⬝ᵥ (S *ᵥ Mμ) := fun a b c ↦ by
    simp only [add_dotProduct]
  have hadd_split_V : ∀ (a b : n → ℝ), (a + b) ⬝ᵥ (V *ᵥ wbar) =
      a ⬝ᵥ (V *ᵥ wbar) + b ⬝ᵥ (V *ᵥ wbar) := fun a b ↦ by
    simp only [add_dotProduct]
  have hsub_split_V : ∀ (a b : n → ℝ), (a - b) ⬝ᵥ (V *ᵥ wbar) =
      a ⬝ᵥ (V *ᵥ wbar) - b ⬝ᵥ (V *ᵥ wbar) := fun a b ↦ by
    simp only [sub_dotProduct]
  have hsub_split_T : ∀ (a b : n → ℝ), (a - b) ⬝ᵥ (T *ᵥ wbar) =
      a ⬝ᵥ (T *ᵥ wbar) - b ⬝ᵥ (T *ᵥ wbar) := fun a b ↦ by
    simp only [sub_dotProduct]
  have hsub_split_S : ∀ (a b : n → ℝ), (a - b) ⬝ᵥ (S *ᵥ Mμ) =
      a ⬝ᵥ (S *ᵥ Mμ) - b ⬝ᵥ (S *ᵥ Mμ) := fun a b ↦ by
    simp only [sub_dotProduct]
  rw [hadd_split_V, hadd_split, hadd_split_S, hsub_split_V, hsub_split_T, hsub_split_S]
  have hcomp' : x ⬝ᵥ (Qμ *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (V *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (V' *ᵥ x) + quadForm H v := hcomp
  linarith

end SingleStepAlgebra

section BellmanValueAndIdentities

open scoped MeasureTheory

section Helpers

variable {Ω n m : Type*}

private lemma measurable_mulVec_op [Fintype m] (mΩ : MeasurableSpace Ω)
    (M : Matrix n m ℝ) {f : Ω → m → ℝ} (hf : Measurable[mΩ] f) :
    Measurable[mΩ] (fun ω ↦ M *ᵥ f ω) := by
  have hm : Measurable (fun v : m → ℝ ↦ M *ᵥ v) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)
  exact hm.comp hf

private lemma memLp_mulVec_op [Fintype n] [Fintype m] [MeasurableSpace Ω]
    {μ : Measure Ω} (M : Matrix n m ℝ) {f : Ω → m → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun ω ↦ M *ᵥ f ω) p μ := by
  rw [memLp_pi_iff] at hf ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hf j).const_mul (M i j)

private lemma integrable_dotProduct_L2 [MeasurableSpace Ω] [Fintype n] {μ : Measure Ω}
    {f g : Ω → n → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ g ω) μ := by
  have hfc := memLp_pi_iff.mp hf
  have hgc := memLp_pi_iff.mp hg
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hfc i).integrable_mul (hgc i)

private lemma integrable_quadForm_L2_op [MeasurableSpace Ω] [Fintype n] {μ : Measure Ω}
    (M : Matrix n n ℝ) {f : Ω → n → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ quadForm M (f ω)) μ := by
  have hfc := memLp_pi_iff.mp hf
  have hMfc := memLp_pi_iff.mp (memLp_mulVec_op M hf)
  have hfun : (fun ω ↦ quadForm M (f ω)) = fun ω ↦ ∑ i : n, f ω i * (M *ᵥ f ω) i := by
    ext ω; simp [quadForm_def, dotProduct]
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hfc i).integrable_mul (hMfc i)

private lemma stronglyMeasurable_quadForm_op [Fintype n] {m₁ : MeasurableSpace Ω}
    (M : Matrix n n ℝ) {f : Ω → n → ℝ} (hf : StronglyMeasurable[m₁] f) :
    StronglyMeasurable[m₁] (fun ω ↦ quadForm M (f ω)) := by
  have hfun : (fun ω ↦ quadForm M (f ω)) =
      ∑ i : n, ∑ j : n, fun ω ↦ M i j * (f ω j * f ω i) := by
    ext ω; simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ stronglyMeasurable_const.mul
      (((continuous_apply j).comp_stronglyMeasurable hf).mul
        ((continuous_apply i).comp_stronglyMeasurable hf))

private lemma stronglyMeasurable_dotProduct_const_op [Fintype n] {m₁ : MeasurableSpace Ω}
    (v : n → ℝ) {f : Ω → n → ℝ} (hf : StronglyMeasurable[m₁] f) :
    StronglyMeasurable[m₁] (fun ω ↦ f ω ⬝ᵥ v) := by
  have hfun : (fun ω ↦ f ω ⬝ᵥ v) = ∑ i : n, fun ω ↦ f ω i * v i := by
    ext ω; simp [dotProduct]
  rw [hfun]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    ((continuous_apply i).comp_stronglyMeasurable hf).mul_const (v i)

private lemma condExp_dotProduct_const_eq_zero_of_condExp_zero [MeasurableSpace Ω] [Fintype n]
    {μ : Measure Ω} (m₁ : MeasurableSpace Ω) {e : Ω → n → ℝ}
    (he : Integrable e μ) (he0 : μ[e | m₁] =ᵐ[μ] 0) (v : n → ℝ) :
    μ[fun ω ↦ e ω ⬝ᵥ v | m₁] =ᵐ[μ] 0 := by
  have hec := integrable_pi_iff.mp he
  have hcoord : ∀ i : n, μ[fun ω ↦ e ω i | m₁] =ᵐ[μ] 0 := fun i ↦ by
    have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp_condExp_comm
      (m := m₁) he
    refine hc.symm.trans ?_; filter_upwards [he0] with ω hω; simp [hω]
  have hfun : (fun ω ↦ e ω ⬝ᵥ v) = ∑ i : n, fun ω ↦ e ω i * v i := by
    ext ω; simp [dotProduct]
  rw [hfun]
  refine (condExp_finsetSum (fun i _ ↦ (hec i).mul_const (v i)) m₁).trans ?_
  have hi : ∀ i : n, μ[fun ω ↦ e ω i * v i | m₁] =ᵐ[μ] 0 := fun i ↦ by
    have hsm : (fun ω ↦ e ω i * v i) = (v i) • (fun ω ↦ e ω i) := by
      ext ω; simp [smul_eq_mul, mul_comm]
    rw [hsm]
    refine (condExp_smul (v i) (fun ω ↦ e ω i) m₁).trans ?_
    filter_upwards [hcoord i] with ω hω; simp [hω]
  filter_upwards [ae_all_iff.mpr hi] with ω hω; simp [Finset.sum_apply, hω]

private lemma condExp_dotProduct_const_eq_zero_of_indep [m₀ : MeasurableSpace Ω] [Fintype n]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : Ω → n → ℝ} (hδ_m : Measurable[m₀] δ) (hδ_int : Integrable δ μ)
    (hδ_mean : vecMean μ δ = 0) {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₀)
    (hind : ProbabilityTheory.Indep m₁ (MeasurableSpace.comap δ inferInstance) μ) (v : n → ℝ) :
    μ[fun ω ↦ δ ω ⬝ᵥ v | m₁] =ᵐ[μ] 0 := by
  have hc : Continuous (fun x : n → ℝ ↦ x ⬝ᵥ v) := by
    simp only [dotProduct]
    fun_prop
  have hsm_comap : StronglyMeasurable[MeasurableSpace.comap δ inferInstance]
      (fun ω ↦ δ ω ⬝ᵥ v) :=
    (hc.measurable.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hce := condExp_indep_eq hδ_m.comap_le hm₁ hsm_comap hind.symm
  have hint_zero : ∫ ω, δ ω ⬝ᵥ v ∂μ = 0 := by
    have hδc := integrable_pi_iff.mp hδ_int
    simp only [dotProduct]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hδc i).mul_const (v i)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_mul_const, ← @vecMean_apply Ω n m₀ _ μ δ hδ_int i, hδ_mean]; simp
  filter_upwards [hce] with ω hω; simp [hω, hint_zero]

private lemma condExp_quadForm_estError_succ [MeasurableSpace Ω] [Fintype n] {μ : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → n → ℝ} {t : ℕ}
    (hx : MemLp (x (t + 1)) 2 μ) (M : Matrix n n ℝ) :
    μ[fun ω ↦ quadForm M (estError μ ℱ x (t + 1) ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ (M * predErrorCov μ ℱ x t ω).trace := by
  have he := memLp_estError (ℱ := ℱ) hx
  have hec := memLp_pi_iff.mp he
  have hint : ∀ i j : n,
      Integrable (fun ω ↦ M i j * (estError μ ℱ x (t + 1) ω j *
        estError μ ℱ x (t + 1) ω i)) μ :=
    fun i j ↦ ((hec j).integrable_mul (hec i)).const_mul (M i j)
  have hfun : (fun ω ↦ quadForm M (estError μ ℱ x (t + 1) ω)) =
      ∑ i : n, fun ω ↦ ∑ j : n, M i j *
        (estError μ ℱ x (t + 1) ω j * estError μ ℱ x (t + 1) ω i) := by
    ext ω; simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  have hs1 := condExp_finsetSum (s := Finset.univ)
    (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j) (ℱ t)
  have hs2 : ∀ i : n,
      μ[fun ω ↦ ∑ j : n, M i j *
          (estError μ ℱ x (t + 1) ω j * estError μ ℱ x (t + 1) ω i) | ℱ t] =ᵐ[μ]
        ∑ j : n, M i j • μ[fun ω ↦ estError μ ℱ x (t + 1) ω j *
          estError μ ℱ x (t + 1) ω i | ℱ t] := fun i ↦ by
    have hfi : (fun ω ↦ ∑ j : n, M i j *
        (estError μ ℱ x (t + 1) ω j * estError μ ℱ x (t + 1) ω i)) =
        ∑ j : n, fun ω ↦ M i j * (estError μ ℱ x (t + 1) ω j *
          estError μ ℱ x (t + 1) ω i) := by ext ω; simp
    rw [hfi]
    refine (condExp_finsetSum (s := Finset.univ) (fun j _ ↦ hint i j) (ℱ t)).trans ?_
    filter_upwards [ae_all_iff.mpr fun j ↦
      condExp_smul (M i j) (fun ω ↦ estError μ ℱ x (t + 1) ω j *
        estError μ ℱ x (t + 1) ω i) (ℱ t)] with ω hω
    simp only [Finset.sum_apply] at hω ⊢; exact Finset.sum_congr rfl fun j _ ↦ hω j
  filter_upwards [hs1, ae_all_iff.mpr hs2] with ω h1 h2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [h1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, predErrorCov_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

private lemma stronglyMeasurable_trace_condExp_mat [MeasurableSpace Ω] [Fintype n] (μ : Measure Ω)
    (m₁ : MeasurableSpace Ω) (M : Matrix n n ℝ) (f : Ω → n → ℝ) (g : Ω → n → ℝ) :
    StronglyMeasurable[m₁]
      (fun ω ↦ (M * Matrix.of (fun i j ↦ μ[fun ω' ↦ f ω' i * g ω' j | m₁] ω)).trace) := by
  have hfun : (fun ω ↦ (M * Matrix.of (fun i j ↦ μ[fun ω' ↦ f ω' i * g ω' j | m₁] ω)).trace) =
      ∑ i : n, ∑ j : n, fun ω ↦ M i j * μ[fun ω' ↦ f ω' j * g ω' i | m₁] ω := by
    ext ω; simp [Matrix.trace, Matrix.mul_apply]
  rw [hfun]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
      stronglyMeasurable_const.mul stronglyMeasurable_condExp

private lemma integrable_trace_condExp_mat [MeasurableSpace Ω] [Fintype n] (μ : Measure Ω)
    (m₁ : MeasurableSpace Ω) (M : Matrix n n ℝ) (f : Ω → n → ℝ) (g : Ω → n → ℝ) :
    Integrable
      (fun ω ↦ (M * Matrix.of (fun i j ↦ μ[fun ω' ↦ f ω' i * g ω' j | m₁] ω)).trace) μ := by
  have hfun' : (fun ω ↦ (M * Matrix.of (fun i j ↦ μ[fun ω' ↦ f ω' i * g ω' j | m₁] ω)).trace) =
      fun ω ↦ ∑ i : n, ∑ j : n, M i j * μ[fun ω' ↦ f ω' j * g ω' i | m₁] ω := by
    ext ω; simp [Matrix.trace, Matrix.mul_apply]
  rw [hfun']
  exact integrable_finsetSum Finset.univ
    (f := fun i ω ↦ ∑ j : n, M i j * μ[fun ω' ↦ f ω' j * g ω' i | m₁] ω) fun i _ ↦
    integrable_finsetSum Finset.univ
      (f := fun j ω ↦ M i j * μ[fun ω' ↦ f ω' j * g ω' i | m₁] ω) fun j _ ↦
      integrable_condExp.const_mul (M i j)

private lemma condExp_congr_ae_of_eq_filt [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {m₁ m₂ : MeasurableSpace Ω}
    (hm : m₁ = m₂) {f : Ω → E} :
    μ[f | m₁] =ᵐ[μ] μ[f | m₂] := by
  subst hm; exact Filter.EventuallyEq.rfl

end Helpers

section NoiseBellmanConstSection

variable {Ω n m q : Type*} [m₀ : MeasurableSpace Ω] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

/-- Auxiliary steps-to-go recursion for `noiseBellmanConst`. -/
@[expose] noncomputable def noiseBellmanConstAux (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    (N : ℕ) : ℕ → Ω → ℝ
  | 0 => fun ω ↦
      (Qμ * estErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) N ω).trace
  | k + 1 =>
      let t := N - (k + 1)
      let ℱr := noiseObsFiltration (noiseOutputProcess C A x₀ w ε)
      let xr := noiseStateProcess A x₀ w
      let V1 := riskRiccatiV A B Qμ R N (t + 1)
      let T1 := riskTrackingT A B Qμ R N (t + 1)
      let S1 := riskLinearS A B Qμ R N (t + 1)
      let H1 := Matrix.lqrControlHessian B R V1
      let ht := riskMeanBiasH A B Qμ R wbar N t
      let lt := riskSkewBiasL A B Qμ R Mμ N t
      let prev := noiseBellmanConstAux μ A B C Qμ R W wbar Mμ x₀ w ε N k
      fun ω ↦
        μ[prev | ℱr t] ω - quadForm H1 (ht + lt) +
          wbar ⬝ᵥ ((V1 + (2 : ℝ) • T1) *ᵥ wbar) + wbar ⬝ᵥ (S1 *ᵥ Mμ) +
          (Qμ * estErrorCov μ ℱr xr t ω).trace +
          (V1 * predErrorCov μ ℱr xr t ω).trace -
          2 * (V1 * crossErrorCov μ ℱr xr t ω).trace +
          ((Aᵀ * V1 * A) * estErrorCov μ ℱr xr t ω).trace +
          (V1 * W).trace

/-- Policy-independent Bellman scalar/random constant process `p^r_t : Ω → ℝ` defined on the
noise-only observation filtration `σ(y^r_{0:t})`. For general non-Gaussian systems where
`Σ_{t|t}, Σ_{t|t-1}, H_{t|t-1}` are `ℱ^r`-measurable random matrices, `p^r_t` propagates
`E[p^r_{t+1} | ℱ^r_t]`. -/
@[expose] noncomputable def noiseBellmanConst (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    (N t : ℕ) : Ω → ℝ :=
  noiseBellmanConstAux μ A B C Qμ R W wbar Mμ x₀ w ε N (N - t)

@[simp]
lemma noiseBellmanConst_terminal (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    (N : ℕ) (ω : Ω) :
    noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N N ω =
      (Qμ * estErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) N ω).trace := by
  simp [noiseBellmanConst, noiseBellmanConstAux]

lemma noiseBellmanConst_step (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    {N t : ℕ} (ht : t < N) (ω : Ω) :
    let ℱr := noiseObsFiltration (noiseOutputProcess C A x₀ w ε)
    let xr := noiseStateProcess A x₀ w
    let V1 := riskRiccatiV A B Qμ R N (t + 1)
    let T1 := riskTrackingT A B Qμ R N (t + 1)
    let S1 := riskLinearS A B Qμ R N (t + 1)
    let H1 := Matrix.lqrControlHessian B R V1
    let h_t := riskMeanBiasH A B Qμ R wbar N t
    let l_t := riskSkewBiasL A B Qμ R Mμ N t
    noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N t ω =
      μ[noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1) | ℱr t] ω -
        quadForm H1 (h_t + l_t) +
        wbar ⬝ᵥ ((V1 + (2 : ℝ) • T1) *ᵥ wbar) + wbar ⬝ᵥ (S1 *ᵥ Mμ) +
        (Qμ * estErrorCov μ ℱr xr t ω).trace +
        (V1 * predErrorCov μ ℱr xr t ω).trace -
        2 * (V1 * crossErrorCov μ ℱr xr t ω).trace +
        ((Aᵀ * V1 * A) * estErrorCov μ ℱr xr t ω).trace +
        (V1 * W).trace := by
  have hexp : N - t = (N - (t + 1)) + 1 := by omega
  have hsub : N - ((N - (t + 1)) + 1) = t := by omega
  dsimp only [noiseBellmanConst]
  rw [hexp, noiseBellmanConstAux, hsub]

lemma stronglyMeasurable_noiseBellmanConst (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    {N t : ℕ} (ht : t ≤ N) :
    StronglyMeasurable[noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t]
      (noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N t) := by
  let ℱr := noiseObsFiltration (noiseOutputProcess C A x₀ w ε)
  let xr := noiseStateProcess A x₀ w
  rcases eq_or_lt_of_le ht with ht_eq | ht_lt
  · subst ht_eq
    have heq : noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε t t =
        fun ω ↦ (Qμ * estErrorCov μ ℱr xr t ω).trace := by
      ext ω; exact noiseBellmanConst_terminal μ A B C Qμ R W wbar Mμ x₀ w ε t ω
    rw [heq]
    exact stronglyMeasurable_trace_condExp_mat μ (ℱr t) Qμ
      (estError μ ℱr xr t) (estError μ ℱr xr t)
  · let V1 := riskRiccatiV A B Qμ R N (t + 1)
    let T1 := riskTrackingT A B Qμ R N (t + 1)
    let S1 := riskLinearS A B Qμ R N (t + 1)
    let H1 := Matrix.lqrControlHessian B R V1
    let ht_v := riskMeanBiasH A B Qμ R wbar N t
    let lt_v := riskSkewBiasL A B Qμ R Mμ N t
    let c₀ : ℝ :=
      -quadForm H1 (ht_v + lt_v) + wbar ⬝ᵥ ((V1 + (2 : ℝ) • T1) *ᵥ wbar) +
        wbar ⬝ᵥ (S1 *ᵥ Mμ) + (V1 * W).trace
    let t₁ : Ω → ℝ := μ[noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1) | ℱr t]
    let t₂ : Ω → ℝ := fun ω ↦ (Qμ * estErrorCov μ ℱr xr t ω).trace
    let t₃ : Ω → ℝ := fun ω ↦ (V1 * predErrorCov μ ℱr xr t ω).trace
    let t₄ : Ω → ℝ := fun ω ↦ (V1 * crossErrorCov μ ℱr xr t ω).trace
    let t₅ : Ω → ℝ := fun ω ↦ ((Aᵀ * V1 * A) * estErrorCov μ ℱr xr t ω).trace
    have heq : noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N t =
        fun ω ↦ t₁ ω + c₀ + t₂ ω + t₃ ω - 2 * t₄ ω + t₅ ω := by
      ext ω
      rw [noiseBellmanConst_step μ A B C Qμ R W wbar Mμ x₀ w ε ht_lt ω]
      dsimp only [t₁, c₀, t₂, t₃, t₄, t₅, V1, T1, S1, H1, ht_v, lt_v]
      ring
    rw [heq]
    have h1 : StronglyMeasurable[ℱr t] t₁ := stronglyMeasurable_condExp
    have h2 : StronglyMeasurable[ℱr t] t₂ :=
      stronglyMeasurable_trace_condExp_mat μ (ℱr t) Qμ (estError μ ℱr xr t) (estError μ ℱr xr t)
    have h3 : StronglyMeasurable[ℱr t] t₃ :=
      stronglyMeasurable_trace_condExp_mat μ (ℱr t)
        V1 (estError μ ℱr xr (t + 1)) (estError μ ℱr xr (t + 1))
    have h4 : StronglyMeasurable[ℱr t] t₄ :=
      stronglyMeasurable_trace_condExp_mat μ (ℱr t)
        V1 (estError μ ℱr xr (t + 1)) (predError μ ℱr xr t)
    have h5 : StronglyMeasurable[ℱr t] t₅ :=
      stronglyMeasurable_trace_condExp_mat μ (ℱr t)
        (Aᵀ * V1 * A) (estError μ ℱr xr t) (estError μ ℱr xr t)
    exact ((((h1.add stronglyMeasurable_const).add h2).add h3).sub (h4.const_mul 2)).add h5

lemma integrable_noiseBellmanConst (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    {N t : ℕ} (ht : t ≤ N) :
    Integrable (noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N t) μ := by
  let ℱr := noiseObsFiltration (noiseOutputProcess C A x₀ w ε)
  let xr := noiseStateProcess A x₀ w
  rcases eq_or_lt_of_le ht with ht_eq | ht_lt
  · subst ht_eq
    have heq : noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε t t =
        fun ω ↦ (Qμ * estErrorCov μ ℱr xr t ω).trace := by
      ext ω; exact noiseBellmanConst_terminal μ A B C Qμ R W wbar Mμ x₀ w ε t ω
    rw [heq]
    exact integrable_trace_condExp_mat μ (ℱr t) Qμ (estError μ ℱr xr t) (estError μ ℱr xr t)
  · let V1 := riskRiccatiV A B Qμ R N (t + 1)
    let T1 := riskTrackingT A B Qμ R N (t + 1)
    let S1 := riskLinearS A B Qμ R N (t + 1)
    let H1 := Matrix.lqrControlHessian B R V1
    let ht_v := riskMeanBiasH A B Qμ R wbar N t
    let lt_v := riskSkewBiasL A B Qμ R Mμ N t
    let c₀ : ℝ :=
      -quadForm H1 (ht_v + lt_v) + wbar ⬝ᵥ ((V1 + (2 : ℝ) • T1) *ᵥ wbar) +
        wbar ⬝ᵥ (S1 *ᵥ Mμ) + (V1 * W).trace
    let t₁ : Ω → ℝ := μ[noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1) | ℱr t]
    let t₂ : Ω → ℝ := fun ω ↦ (Qμ * estErrorCov μ ℱr xr t ω).trace
    let t₃ : Ω → ℝ := fun ω ↦ (V1 * predErrorCov μ ℱr xr t ω).trace
    let t₄ : Ω → ℝ := fun ω ↦ (V1 * crossErrorCov μ ℱr xr t ω).trace
    let t₅ : Ω → ℝ := fun ω ↦ ((Aᵀ * V1 * A) * estErrorCov μ ℱr xr t ω).trace
    have heq : noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N t =
        fun ω ↦ t₁ ω + c₀ + t₂ ω + t₃ ω - 2 * t₄ ω + t₅ ω := by
      ext ω
      rw [noiseBellmanConst_step μ A B C Qμ R W wbar Mμ x₀ w ε ht_lt ω]
      dsimp only [t₁, c₀, t₂, t₃, t₄, t₅, V1, T1, S1, H1, ht_v, lt_v]
      ring
    rw [heq]
    have h1 : Integrable t₁ μ := integrable_condExp
    have h2 : Integrable t₂ μ :=
      integrable_trace_condExp_mat μ (ℱr t) Qμ (estError μ ℱr xr t) (estError μ ℱr xr t)
    have h3 : Integrable t₃ μ :=
      integrable_trace_condExp_mat μ (ℱr t)
        V1 (estError μ ℱr xr (t + 1)) (estError μ ℱr xr (t + 1))
    have h4 : Integrable t₄ μ :=
      integrable_trace_condExp_mat μ (ℱr t)
        V1 (estError μ ℱr xr (t + 1)) (predError μ ℱr xr t)
    have h5 : Integrable t₅ μ :=
      integrable_trace_condExp_mat μ (ℱr t)
        (Aᵀ * V1 * A) (estError μ ℱr xr t) (estError μ ℱr xr t)
    exact ((((h1.add (integrable_const c₀)).add h2).add h3).sub (h4.const_mul 2)).add h5

end NoiseBellmanConstSection

section BellmanIdentities

variable {Ω n m q : Type*} [m₀ : MeasurableSpace Ω] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

/-- Bellman quadratic-affine value function at time `t ≤ N` along policy `u`:
`W_t(u) = x̂_{t|t}ᵀ V_t x̂_{t|t} + 2 x̂_{t|t}ᵀ T_t w̄ + x̂_{t|t}ᵀ S_t M_μ + p^r_t`. -/
@[expose] noncomputable def bellmanValueFunc (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    (u : ℕ → Ω → m → ℝ) (N t : ℕ) (ω : Ω) : ℝ :=
  let x := stateProcess A B x₀ w u
  let ℱ := obsFiltration (outputProcess C x ε) u
  let xhat := stateEstimate μ ℱ x t ω
  quadForm (riskRiccatiV A B Qμ R N t) xhat +
    2 * (xhat ⬝ᵥ (riskTrackingT A B Qμ R N t *ᵥ wbar)) +
    xhat ⬝ᵥ (riskLinearS A B Qμ R N t *ᵥ Mμ) +
    noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N t ω

/-- Definitional evaluation of `bellmanValueFunc`. -/
lemma bellmanValueFunc_apply (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    (u : ℕ → Ω → m → ℝ) (N t : ℕ) (ω : Ω) :
    bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N t ω =
      let x := stateProcess A B x₀ w u
      let ℱ := obsFiltration (outputProcess C x ε) u
      let xhat := stateEstimate μ ℱ x t ω
      quadForm (riskRiccatiV A B Qμ R N t) xhat +
        2 * (xhat ⬝ᵥ (riskTrackingT A B Qμ R N t *ᵥ wbar)) +
        xhat ⬝ᵥ (riskLinearS A B Qμ R N t *ᵥ Mμ) +
        noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N t ω := rfl

/-- Tail dynamic-programming Lagrangian cost from time `k` to `N`:
`g_N(x_N) + ∑_{t=k}^{N-1} g(x_t, u_t)`. -/
@[expose] noncomputable def tailDpCost (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N k : ℕ) (ω : Ω) : ℝ :=
  dpTerminalCost Qμ Mμ (x N ω) +
    ∑ t ∈ Finset.Ico k N, dpStageCost Qμ Mμ R (x t ω) (u t ω)

omit m₀ [DecidableEq n] [DecidableEq m] in
/-- Definitional evaluation of `tailDpCost`. -/
lemma tailDpCost_apply (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N k : ℕ) (ω : Ω) :
    tailDpCost Qμ Mμ R x u N k ω =
      dpTerminalCost Qμ Mμ (x N ω) +
        ∑ t ∈ Finset.Ico k N, dpStageCost Qμ Mμ R (x t ω) (u t ω) := rfl

omit m₀ [DecidableEq n] [DecidableEq m] in
@[simp]
lemma tailDpCost_terminal (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) (ω : Ω) :
    tailDpCost Qμ Mμ R x u N N ω = dpTerminalCost Qμ Mμ (x N ω) := by
  simp [tailDpCost]

omit m₀ [DecidableEq n] [DecidableEq m] in
lemma tailDpCost_step (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) {N k : ℕ} (hk : k < N) (ω : Ω) :
    tailDpCost Qμ Mμ R x u N k ω =
      dpStageCost Qμ Mμ R (x k ω) (u k ω) + tailDpCost Qμ Mμ R x u N (k + 1) ω := by
  simp only [tailDpCost, Finset.sum_eq_sum_Ico_succ_bot hk]
  ring

private lemma bellmanValueFunc_integrable {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ}
    {u : ℕ → Ω → m → ℝ} {N t : ℕ}
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (ht : t ≤ N) :
    Integrable (bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N t) μ := by
  let x := stateProcess A B x₀ w u
  let ℱ := obsFiltration (outputProcess C x ε) u
  have hxL2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu_adm
  have hxhatL2 : MemLp (stateEstimate μ ℱ x t) 2 μ := memLp_stateEstimate (hxL2 t ht)
  have h1 := integrable_quadForm_L2_op (riskRiccatiV A B Qμ R N t) hxhatL2
  have h2 := (integrable_dotProduct_L2 hxhatL2
    (memLp_const (riskTrackingT A B Qμ R N t *ᵥ wbar))).const_mul 2
  have h3 := integrable_dotProduct_L2 hxhatL2
    (memLp_const (riskLinearS A B Qμ R N t *ᵥ Mμ))
  have h4 := integrable_noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε ht
  exact ((h1.add h2).add h3).add h4

private lemma bellmanValueFunc_stronglyMeasurable {μ : Measure Ω}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ}
    {u : ℕ → Ω → m → ℝ} {N t : ℕ}
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (ht : t ≤ N) :
    StronglyMeasurable[obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u t]
      (bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N t) := by
  let x := stateProcess A B x₀ w u
  let ℱ := obsFiltration (outputProcess C x ε) u
  have hℱ_eq : ℱ t = noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t :=
    obsFiltration_eq_noiseObsFiltration A B C (fun k hk ↦ (hu_adm k hk).1) t ht
  have hxhat_sm : StronglyMeasurable[ℱ t] (stateEstimate μ ℱ x t) := stronglyMeasurable_condExp
  have h1 := stronglyMeasurable_quadForm_op (riskRiccatiV A B Qμ R N t) hxhat_sm
  have h2 := (stronglyMeasurable_dotProduct_const_op
    (riskTrackingT A B Qμ R N t *ᵥ wbar) hxhat_sm).const_mul 2
  have h3 := stronglyMeasurable_dotProduct_const_op
    (riskLinearS A B Qμ R N t *ᵥ Mμ) hxhat_sm
  have h4 : StronglyMeasurable[ℱ t] (noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N t) := by
    rw [hℱ_eq]; exact stronglyMeasurable_noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε ht
  exact ((h1.add h2).add h3).add h4

omit [DecidableEq n] [DecidableEq m] in
private lemma tailDpCost_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (R : Matrix m m ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (k : ℕ) (_hk : k ≤ N) :
    Integrable (tailDpCost Qμ Mμ R (stateProcess A B x₀ w u) u N k) μ := by
  let x := stateProcess A B x₀ w u
  have hxL2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu_adm
  have hterm : Integrable (fun ω ↦ dpTerminalCost Qμ Mμ (x N ω)) μ :=
    (integrable_quadForm_L2_op Qμ (hxL2 N le_rfl)).add
      (integrable_dotProduct_L2 (hxL2 N le_rfl) (memLp_const Mμ))
  have hsum : Integrable (fun ω ↦ ∑ t ∈ Finset.Ico k N, dpStageCost Qμ Mμ R (x t ω) (u t ω)) μ :=
    integrable_finsetSum (Finset.Ico k N) fun t ht ↦ by
      have ht_lt : t < N := (Finset.mem_Ico.mp ht).2
      exact ((integrable_quadForm_L2_op Qμ (hxL2 t ht_lt.le)).add
        (integrable_dotProduct_L2 (hxL2 t ht_lt.le) (memLp_const Mμ))).add
        (integrable_quadForm_L2_op R (hu_adm t ht_lt).2)
  exact hterm.add hsum

/-- Terminal conditional expectation of `tailDpCost` at `t = N`:
`E[g_N(x_N) | ℱ_N] = W_N(u)` a.e. -/
theorem condExp_tailDpCost_terminal {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {Qμ : Matrix n n ℝ} (R : Matrix m m ℝ) (W : Matrix n n ℝ)
    (wbar Mμ : n → ℝ) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ}
    {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    let x := stateProcess A B x₀ w u
    let ℱ := obsFiltration (outputProcess C x ε) u
    μ[tailDpCost Qμ Mμ R x u N N | ℱ N] =ᵐ[μ]
      bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N N := by
  intro x ℱ
  have hfilt := admissible_filtrations_le_and_measurable A B C hx₀_meas
    (fun t _ ↦ hw_meas t) (fun t _ ↦ hε_meas t) (fun t ht ↦ (hu_adm t ht).1)
  have hxL2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu_adm
  have hquad := condExp_quadForm_state_eq_estimate_add_cov (hfilt N le_rfl).1 (hxL2 N le_rfl) Qμ
  have hcov := estErrorCov_ae_eq_noiseEstErrorCov A B C hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2
    hu_adm N le_rfl
  have hxhatL2 : MemLp (stateEstimate μ ℱ x N) 2 μ := memLp_stateEstimate (hxL2 N le_rfl)
  have hxhat_sm : StronglyMeasurable[ℱ N] (stateEstimate μ ℱ x N) := stronglyMeasurable_condExp
  have hlin_int1 : Integrable (fun ω ↦ stateEstimate μ ℱ x N ω ⬝ᵥ Mμ) μ :=
    integrable_dotProduct_L2 hxhatL2 (memLp_const Mμ)
  have hlin_int2 : Integrable (fun ω ↦ estError μ ℱ x N ω ⬝ᵥ Mμ) μ :=
    integrable_dotProduct_L2 (memLp_estError (hxL2 N le_rfl)) (memLp_const Mμ)
  have hlin : μ[fun ω ↦ x N ω ⬝ᵥ Mμ | ℱ N] =ᵐ[μ] fun ω ↦ stateEstimate μ ℱ x N ω ⬝ᵥ Mμ := by
    let f₁ : Ω → ℝ := fun ω ↦ stateEstimate μ ℱ x N ω ⬝ᵥ Mμ
    let f₂ : Ω → ℝ := fun ω ↦ estError μ ℱ x N ω ⬝ᵥ Mμ
    have hsplit : (fun ω ↦ x N ω ⬝ᵥ Mμ) = f₁ + f₂ := by
      ext ω; exact by rw [state_eq_stateEstimate_add_estError μ ℱ x N ω, add_dotProduct]; rfl
    rw [hsplit]
    have ha := condExp_add hlin_int1 hlin_int2 (ℱ N)
    have hsm := condExp_of_stronglyMeasurable (hfilt N le_rfl).1
      (stronglyMeasurable_dotProduct_const_op Mμ hxhat_sm) hlin_int1
    have hz := condExp_dotProduct_const_eq_zero_of_condExp_zero (ℱ N)
      ((memLp_estError (hxL2 N le_rfl)).integrable one_le_two)
      (condExp_estError ℱ x N ((hxL2 N le_rfl).integrable one_le_two)) Mμ
    filter_upwards [ha, hz] with ω h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
    exact by rw [h1, hsm, h2, add_zero]
  let g₁ : Ω → ℝ := fun ω ↦ quadForm Qμ (x N ω)
  let g₂ : Ω → ℝ := fun ω ↦ x N ω ⬝ᵥ Mμ
  have hadd := condExp_add (integrable_quadForm_L2_op Qμ (hxL2 N le_rfl))
    (integrable_dotProduct_L2 (hxL2 N le_rfl) (memLp_const Mμ)) (ℱ N)
  have htail_eq : tailDpCost Qμ Mμ R x u N N = g₁ + g₂ := by
    ext ω; simp [tailDpCost, dpTerminalCost_def, g₁, g₂]
  rw [htail_eq]
  filter_upwards [hadd, hquad, hlin, hcov] with ω ha hq hl hc
  simp only [Pi.add_apply] at ha
  simp only [bellmanValueFunc, riskRiccatiV_terminal, riskTrackingT_terminal,
    riskLinearS_terminal, noiseBellmanConst_terminal, Matrix.zero_mulVec, Matrix.one_mulVec,
    dotProduct_zero, mul_zero, add_zero]
  rw [ha]
  have hq' : μ[g₁ | ℱ N] ω = quadForm Qμ (stateEstimate μ ℱ x N ω) +
      (Qμ * estErrorCov μ ℱ x N ω).trace := hq
  have hl' : μ[g₂ | ℱ N] ω = stateEstimate μ ℱ x N ω ⬝ᵥ Mμ := hl
  rw [hq', hl', hc]; ring

/-- Single-step Bellman conditional identity for `t < N` and any admissible policy `u`:
`E[g(x_t, u_t) + W_{t+1}(u) | ℱ_t] = W_t(u) + quadForm H1 (u_t - (K_t x̂_{t|t} + h_t + l_t))`
almost surely. -/
theorem condExp_stage_add_bellmanValueFunc_step {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {Qμ : Matrix n n ℝ} {R : Matrix m m ℝ} (hQμ : Qμ.PosSemidef) (hR : R.PosDef)
    (W : Matrix n n ℝ) (wbar Mμ : n → ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N t : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ s, Measurable (w s)) (hε_meas : ∀ s, Measurable (ε s))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ)
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (hw_mean : ∀ s ∈ Set.Icc 1 N, vecMean μ (w s) = wbar)
    (hw_cov : ∀ s ∈ Set.Icc 1 N, covMatrix μ (w s) = W)
    (ht : t < N) :
    let x := stateProcess A B x₀ w u
    let ℱ := obsFiltration (outputProcess C x ε) u
    let V1 := riskRiccatiV A B Qμ R N (t + 1)
    let H1 := Matrix.lqrControlHessian B R V1
    let Kt := riskFeedbackK A B Qμ R N t
    let h_t := riskMeanBiasH A B Qμ R wbar N t
    let l_t := riskSkewBiasL A B Qμ R Mμ N t
    μ[fun ω ↦ dpStageCost Qμ Mμ R (x t ω) (u t ω) +
        bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N (t + 1) ω | ℱ t] =ᵐ[μ]
      fun ω ↦ bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N t ω +
        quadForm H1 (u t ω - (Kt *ᵥ stateEstimate μ ℱ x t ω + h_t + l_t)) := by
  intro x ℱ V1 H1 Kt h_t l_t
  let ℱr := noiseObsFiltration (noiseOutputProcess C A x₀ w ε)
  let xr := noiseStateProcess A x₀ w
  let ℱbar := extFiltration x (outputProcess C x ε) u
  let T1 := riskTrackingT A B Qμ R N (t + 1)
  let S1 := riskLinearS A B Qμ R N (t + 1)
  let xhat := stateEstimate μ ℱ x t
  let xhat1 := stateEstimate μ ℱ x (t + 1)
  let e := estError μ ℱ x t
  let e1 := estError μ ℱ x (t + 1)
  have ht1_mem : t + 1 ∈ Set.Icc 1 N := ⟨Nat.succ_pos t, ht⟩
  have hfilt := admissible_filtrations_le_and_measurable A B C hx₀_meas
    (fun s _ ↦ hw_meas s) (fun s _ ↦ hε_meas s) (fun s hs ↦ (hu_adm s hs).1)
  have hℱ_le : ℱ t ≤ m₀ := (hfilt t ht.le).1
  have hℱ1_le : ℱ (t + 1) ≤ m₀ := (hfilt (t + 1) ht).1
  have hℱbar_le : ℱbar t ≤ m₀ := (hfilt t ht.le).2.1
  have hℱ_mono : ℱ t ≤ ℱ (t + 1) := obsFiltration_mono (outputProcess C x ε) u (Nat.le_succ t)
  have hℱ_eq : ℱ t = ℱr t :=
    obsFiltration_eq_noiseObsFiltration A B C (fun s hs ↦ (hu_adm s hs).1) t ht.le
  have hxL2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu_adm
  have huL2 := (hu_adm t ht).2
  have hu_sm : StronglyMeasurable[ℱ t] (u t) := (hu_adm t ht).1
  have hxhatL2 : MemLp xhat 2 μ := memLp_stateEstimate (hxL2 t ht.le)
  have hxhat1L2 : MemLp xhat1 2 μ := memLp_stateEstimate (hxL2 (t + 1) ht)
  have heL2 : MemLp e 2 μ := memLp_estError (hxL2 t ht.le)
  have he1L2 : MemLp e1 2 μ := memLp_estError (hxL2 (t + 1) ht)
  have hxhat_sm : StronglyMeasurable[ℱ t] xhat := stronglyMeasurable_condExp
  have hV1_psd : V1.PosSemidef := posSemidef_riskRiccatiV A B hQμ hR N (t + 1)
  have hV1_symm : V1.IsSymm := hV1_psd.isHermitian.isSymm
  -- Stage cost conditional expectation
  have hstage_int : Integrable (fun ω ↦ dpStageCost Qμ Mμ R (x t ω) (u t ω)) μ :=
    ((integrable_quadForm_L2_op Qμ (hxL2 t ht.le)).add
      (integrable_dotProduct_L2 (hxL2 t ht.le) (memLp_const Mμ))).add
      (integrable_quadForm_L2_op R huL2)
  have hstage_ce : μ[fun ω ↦ dpStageCost Qμ Mμ R (x t ω) (u t ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ quadForm Qμ (xhat ω) + xhat ω ⬝ᵥ Mμ + quadForm R (u t ω) +
        (Qμ * estErrorCov μ ℱ x t ω).trace := by
    have hq := condExp_quadForm_state_eq_estimate_add_cov hℱ_le (hxL2 t ht.le) Qμ
    have hl : μ[fun ω ↦ x t ω ⬝ᵥ Mμ | ℱ t] =ᵐ[μ] fun ω ↦ xhat ω ⬝ᵥ Mμ := by
      let f₁ : Ω → ℝ := fun ω ↦ xhat ω ⬝ᵥ Mμ
      let f₂ : Ω → ℝ := fun ω ↦ e ω ⬝ᵥ Mμ
      have hsp : (fun ω ↦ x t ω ⬝ᵥ Mμ) = f₁ + f₂ := by
        ext ω; exact by rw [state_eq_stateEstimate_add_estError μ ℱ x t ω, add_dotProduct]; rfl
      rw [hsp]
      have ha := condExp_add (integrable_dotProduct_L2 hxhatL2 (memLp_const Mμ))
        (integrable_dotProduct_L2 heL2 (memLp_const Mμ)) (ℱ t)
      have hsm := condExp_of_stronglyMeasurable hℱ_le
        (stronglyMeasurable_dotProduct_const_op Mμ hxhat_sm)
        (integrable_dotProduct_L2 hxhatL2 (memLp_const Mμ))
      have hz := condExp_dotProduct_const_eq_zero_of_condExp_zero (ℱ t)
        (heL2.integrable one_le_two) (condExp_estError ℱ x t ((hxL2 t ht.le).integrable one_le_two))
        Mμ
      filter_upwards [ha, hz] with ω h1 h2
      simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
      rw [h1, hsm, h2, add_zero]
    have hru : μ[fun ω ↦ quadForm R (u t ω) | ℱ t] =ᵐ[μ] fun ω ↦ quadForm R (u t ω) :=
      Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hℱ_le
        (stronglyMeasurable_quadForm_op R hu_sm) (integrable_quadForm_L2_op R huL2)
    let st₁ : Ω → ℝ := fun ω ↦ quadForm Qμ (x t ω)
    let st₂ : Ω → ℝ := fun ω ↦ x t ω ⬝ᵥ Mμ
    let st₃ : Ω → ℝ := fun ω ↦ quadForm R (u t ω)
    have ha1 := condExp_add (f := st₁ + st₂) (g := st₃)
      ((integrable_quadForm_L2_op Qμ (hxL2 t ht.le)).add
        (integrable_dotProduct_L2 (hxL2 t ht.le) (memLp_const Mμ)))
      (integrable_quadForm_L2_op R huL2) (ℱ t)
    have ha2 := condExp_add (f := st₁) (g := st₂)
      (integrable_quadForm_L2_op Qμ (hxL2 t ht.le))
      (integrable_dotProduct_L2 (hxL2 t ht.le) (memLp_const Mμ)) (ℱ t)
    have hdp : (fun ω ↦ dpStageCost Qμ Mμ R (x t ω) (u t ω)) = (st₁ + st₂) + st₃ := by
      ext ω; simp [dpStageCost_def, st₁, st₂, st₃]
    rw [hdp]
    filter_upwards [ha1, ha2, hq, hl, hru] with ω h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2]; dsimp only [st₁, st₂, st₃]; rw [h3, h4, h5]; ring
  -- Future quadratic term E[x̂_{t+1|t+1}ᵀ V_1 x̂_{t+1|t+1} | ℱ_t]
  let Z0 : Ω → n → ℝ := fun ω ↦ A *ᵥ xhat ω + B *ᵥ u t ω + wbar
  have hZ0_sm : StronglyMeasurable[ℱ t] Z0 := by
    have hsm1 : Measurable[ℱ t] (fun ω ↦ A *ᵥ xhat ω + B *ᵥ u t ω + wbar) :=
      ((measurable_mulVec_op (ℱ t) A hxhat_sm.measurable).add
        (measurable_mulVec_op (ℱ t) B hu_sm.measurable)).add measurable_const
    exact hsm1.stronglyMeasurable
  have hZ0_L2 : MemLp Z0 2 μ :=
    ((memLp_mulVec_op A hxhatL2).add (memLp_mulVec_op B huL2)).add (memLp_const wbar)
  have hAe_L2 : MemLp (fun ω ↦ A *ᵥ e ω) 2 μ := memLp_mulVec_op A heL2
  have hZ_L2 : MemLp (fun ω ↦ A *ᵥ x t ω + B *ᵥ u t ω + wbar) 2 μ :=
    ((memLp_mulVec_op A (hxL2 t ht.le)).add (memLp_mulVec_op B huL2)).add (memLp_const wbar)
  have hZ_sm : StronglyMeasurable[ℱbar t] (fun ω ↦ A *ᵥ x t ω + B *ᵥ u t ω + wbar) := by
    have hxm : Measurable[ℱbar t] (x t) := measurable_extFiltration_state x _ u le_rfl
    have hum : Measurable[ℱbar t] (u t) :=
      hu_sm.measurable.mono (obsFiltration_le_extFiltration x _ u t) le_rfl
    exact (((measurable_mulVec_op (ℱbar t) A hxm).add
      (measurable_mulVec_op (ℱbar t) B hum)).add measurable_const).stronglyMeasurable
  have hind_step := indep_extFiltration_noise_of_admissible A B C hx₀_meas hw_meas hε_meas hind
    (fun s hs ↦ (hu_adm s hs).1) (t + 1) ht1_mem
  have hδ_m : Measurable (centeredVec μ (w (t + 1))) := (hw_meas (t + 1)).sub measurable_const
  have hδ_L2 : MemLp (centeredVec μ (w (t + 1))) 2 μ :=
    memLp_centeredVec (hw_L2 (t + 1) ht1_mem)
  have hδ_0 : vecMean μ (centeredVec μ (w (t + 1))) = 0 :=
    vecMean_centeredVec μ ((hw_L2 (t + 1) ht1_mem).integrable one_le_two)
  have hδ_ind : ProbabilityTheory.Indep (ℱbar t)
      (MeasurableSpace.comap (centeredVec μ (w (t + 1))) inferInstance) μ := by
    refine ProbabilityTheory.indep_of_indep_of_le_right hind_step ?_
    change MeasurableSpace.comap
      ((fun pair : (n → ℝ) × (q → ℝ) ↦ pair.1 - vecMean μ (w (t + 1))) ∘
        fun ω ↦ (w (t + 1) ω, ε (t + 1) ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_fst.sub measurable_const).comap_le
  have hcov_w : covMatrix μ (centeredVec μ (w (t + 1))) = W := by
    rw [← hw_cov (t + 1) ht1_mem]
    ext i j; simp [covMatrix_apply, centeredVec_of_vecMean_eq_zero hδ_0]
  have hx1_split : ∀ ω, x (t + 1) ω =
      (A *ᵥ x t ω + B *ᵥ u t ω + wbar) + centeredVec μ (w (t + 1)) ω := fun ω ↦ by
    simp only [x, stateProcess_succ, centeredVec_def, hw_mean (t + 1) ht1_mem]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hquad_x1_bar := condExp_quadForm_add_indep (fun _ ↦ ℱbar t) hℱbar_le V1 hZ_sm hZ_L2
    hδ_m hδ_L2 hδ_0 hδ_ind
  simp_rw [← hx1_split] at hquad_x1_bar
  have hquad_x1_tower : μ[fun ω ↦ quadForm V1 (x (t + 1) ω) | ℱ t] =ᵐ[μ]
      μ[fun ω ↦ quadForm V1 (A *ᵥ x t ω + B *ᵥ u t ω + wbar) + (V1 * W).trace | ℱ t] := by
    have htow : μ[μ[fun ω ↦ quadForm V1 (x (t + 1) ω) | ℱbar t] | ℱ t] =ᵐ[μ]
        μ[fun ω ↦ quadForm V1 (x (t + 1) ω) | ℱ t] :=
      condExp_condExp_of_le (obsFiltration_le_extFiltration x _ u t) hℱbar_le
    refine htow.symm.trans (condExp_congr_ae ?_)
    filter_upwards [hquad_x1_bar] with ω hω
    simpa [hcov_w] using hω
  have hZ_split : ∀ ω, A *ᵥ x t ω + B *ᵥ u t ω + wbar = Z0 ω + A *ᵥ e ω := fun ω ↦ by
    have hx := state_eq_stateEstimate_add_estError μ ℱ x t ω
    dsimp only [Z0, xhat, e]; rw [hx, Matrix.mulVec_add]; ext i; simp; ring
  have hquad_Z_ce : μ[fun ω ↦ quadForm V1 (A *ᵥ x t ω + B *ᵥ u t ω + wbar) | ℱ t] =ᵐ[μ]
      fun ω ↦ quadForm V1 (Z0 ω) + ((Aᵀ * V1 * A) * estErrorCov μ ℱ x t ω).trace := by
    let q₁ : Ω → ℝ := fun ω ↦ quadForm V1 (Z0 ω)
    let q₂ : Ω → ℝ := fun ω ↦ 2 * (Z0 ω ⬝ᵥ ((V1 * A) *ᵥ e ω))
    let q₃ : Ω → ℝ := fun ω ↦ quadForm (Aᵀ * V1 * A) (e ω)
    have hpt : (fun ω ↦ quadForm V1 (A *ᵥ x t ω + B *ᵥ u t ω + wbar)) = (q₁ + q₂) + q₃ := by
      ext ω
      rw [hZ_split ω, quadForm_add_of_isSymm hV1_symm, ← quadForm_transpose_mul_mul V1 A (e ω),
        Matrix.mulVec_mulVec]
      rfl
    rw [hpt]
    have ha1 := condExp_add (f := q₁ + q₂) (g := q₃) ((integrable_quadForm_L2_op V1 hZ0_L2).add
      ((integrable_dotProduct_L2 hZ0_L2 (memLp_mulVec_op (V1 * A) heL2)).const_mul 2))
      (integrable_quadForm_L2_op (Aᵀ * V1 * A) heL2) (ℱ t)
    have ha2 := condExp_add (f := q₁) (g := q₂) (integrable_quadForm_L2_op V1 hZ0_L2)
      ((integrable_dotProduct_L2 hZ0_L2 (memLp_mulVec_op (V1 * A) heL2)).const_mul 2) (ℱ t)
    have h1 := condExp_of_stronglyMeasurable hℱ_le (stronglyMeasurable_quadForm_op V1 hZ0_sm)
      (integrable_quadForm_L2_op V1 hZ0_L2)
    have h2 : μ[q₂ | ℱ t] =ᵐ[μ] 0 := by
      refine (condExp_smul (2 : ℝ) (fun ω ↦ Z0 ω ⬝ᵥ ((V1 * A) *ᵥ e ω)) (ℱ t)).trans ?_
      filter_upwards [condExp_dotProduct_mulVec_estError (ℱ := ℱ) (t := t) hZ0_sm hZ0_L2
        (hxL2 t ht.le) (V1 * A)] with ω hω
      change 2 * μ[fun ω' ↦ Z0 ω' ⬝ᵥ ((V1 * A) *ᵥ estError μ ℱ x t ω') | ℱ t] ω = 0
      have hω' : μ[fun ω' ↦ Z0 ω' ⬝ᵥ ((V1 * A) *ᵥ estError μ ℱ x t ω') | ℱ t] ω = 0 := hω
      rw [hω', mul_zero]
    have h3 : μ[q₃ | ℱ t] =ᵐ[μ] fun ω ↦ ((Aᵀ * V1 * A) * estErrorCov μ ℱ x t ω).trace :=
      condExp_quadForm_estError (ℱ := ℱ) (hxL2 t ht.le) (Aᵀ * V1 * A)
    filter_upwards [ha1, ha2, h2, h3] with ω h1' h2' h2z h3'
    simp only [Pi.add_apply, Pi.zero_apply] at h1' h2' h2z h3'
    rw [h1', h2']; dsimp only [q₁, q₃]; rw [h1, h2z, h3', add_zero]
  have hquad_x1_ce : μ[fun ω ↦ quadForm V1 (x (t + 1) ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ quadForm V1 (Z0 ω) + ((Aᵀ * V1 * A) * estErrorCov μ ℱ x t ω).trace +
        (V1 * W).trace := by
    let qt₁ : Ω → ℝ := fun ω ↦ quadForm V1 (A *ᵥ x t ω + B *ᵥ u t ω + wbar)
    let qt₂ : Ω → ℝ := fun _ ↦ (V1 * W).trace
    have ha := condExp_add (f := qt₁) (g := qt₂) (integrable_quadForm_L2_op V1 hZ_L2)
      (integrable_const (V1 * W).trace) (ℱ t)
    have hc := condExp_const (hℱ_le) (V1 * W).trace (μ := μ)
    filter_upwards [hquad_x1_tower, ha, hquad_Z_ce] with ω h1 h2 h3
    simp only [Pi.add_apply] at h2
    change μ[fun ω' ↦ quadForm V1 (x (t + 1) ω') | ℱ t] ω = _
    rw [h1]
    change μ[qt₁ + qt₂ | ℱ t] ω = _
    rw [h2]; dsimp only [qt₁, qt₂]; rw [h3, hc]
  have hquad_xhat1_ce : μ[fun ω ↦ quadForm V1 (xhat1 ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ quadForm V1 (Z0 ω) + ((Aᵀ * V1 * A) * estErrorCov μ ℱ x t ω).trace +
        (V1 * W).trace - 2 * (V1 * crossErrorCov μ ℱ x t ω).trace +
        (V1 * predErrorCov μ ℱ x t ω).trace := by
    let p₁ : Ω → ℝ := fun ω ↦ quadForm V1 (x (t + 1) ω)
    let p₂ : Ω → ℝ := fun ω ↦ 2 * (x (t + 1) ω ⬝ᵥ (V1 *ᵥ e1 ω))
    let p₃ : Ω → ℝ := fun ω ↦ quadForm V1 (e1 ω)
    have hpt : (fun ω ↦ quadForm V1 (xhat1 ω)) = (p₁ - p₂) + p₃ := by
      ext ω
      have hx1_hat : xhat1 ω = x (t + 1) ω - e1 ω := by
        dsimp only [xhat1, e1, estError_def]; ext i; simp
      change quadForm V1 (xhat1 ω) = _
      rw [hx1_hat, quadForm_sub_of_isSymm hV1_symm]
      rfl
    rw [hpt]
    have ha1 := condExp_add (f := p₁ - p₂) (g := p₃)
      ((integrable_quadForm_L2_op V1 (hxL2 (t + 1) ht)).sub
        ((integrable_dotProduct_L2 (hxL2 (t + 1) ht) (memLp_mulVec_op V1 he1L2)).const_mul 2))
      (integrable_quadForm_L2_op V1 he1L2) (ℱ t)
    have ha2 := condExp_sub (f := p₁) (g := p₂) (integrable_quadForm_L2_op V1 (hxL2 (t + 1) ht))
      ((integrable_dotProduct_L2 (hxL2 (t + 1) ht) (memLp_mulVec_op V1 he1L2)).const_mul 2) (ℱ t)
    have hcr : μ[p₂ | ℱ t] =ᵐ[μ] fun ω ↦ 2 * (V1 * crossErrorCov μ ℱ x t ω).trace := by
      refine (condExp_smul (2 : ℝ) (fun ω ↦ x (t + 1) ω ⬝ᵥ (V1 *ᵥ e1 ω)) (ℱ t)).trans ?_
      filter_upwards [condExp_state_succ_dotProduct_mulVec_estError hℱ_mono hℱ1_le
        (hxL2 (t + 1) ht) V1] with ω hω
      simp only [Pi.smul_apply, smul_eq_mul]; rw [hω]
    have hpe := condExp_quadForm_estError_succ (ℱ := ℱ) (hxL2 (t + 1) ht) V1
    filter_upwards [ha1, ha2, hquad_x1_ce, hcr, hpe] with ω h1 h2 hq1 h2' h3
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [h1, h2]; dsimp only [p₁, p₂, p₃] at *; rw [hq1, h2', h3]
  -- Linear term E[x̂_{t+1|t+1}ᵀ v | ℱ_t] = Z0ᵀ v
  have hlin_xhat1_ce : ∀ v : n → ℝ,
      μ[fun ω ↦ xhat1 ω ⬝ᵥ v | ℱ t] =ᵐ[μ] fun ω ↦ Z0 ω ⬝ᵥ v := fun v ↦ by
    let l₁ : Ω → ℝ := fun ω ↦ x (t + 1) ω ⬝ᵥ v
    let l₂ : Ω → ℝ := fun ω ↦ e1 ω ⬝ᵥ v
    have hpt1 : (fun ω ↦ xhat1 ω ⬝ᵥ v) = l₁ - l₂ := by
      ext ω
      have hx1_hat : xhat1 ω = x (t + 1) ω - e1 ω := by
        dsimp only [xhat1, e1, estError_def]; ext i; simp
      change xhat1 ω ⬝ᵥ v = _
      rw [hx1_hat, sub_dotProduct]; rfl
    have ha_12 := condExp_sub (f := l₁) (g := l₂)
      (integrable_dotProduct_L2 (hxL2 (t + 1) ht) (memLp_const v))
      (integrable_dotProduct_L2 he1L2 (memLp_const v)) (ℱ t)
    have he1_0 : μ[l₂ | ℱ t] =ᵐ[μ] 0 :=
      condExp_dotProduct_const_eq_zero_of_condExp_zero (ℱ t) (he1L2.integrable one_le_two)
        (condExp_estError_of_le x hℱ_mono hℱ1_le ((hxL2 (t + 1) ht).integrable one_le_two)) v
    let m₁ : Ω → ℝ := fun ω ↦ Z0 ω ⬝ᵥ v
    let m₂ : Ω → ℝ := fun ω ↦ (A *ᵥ e ω) ⬝ᵥ v
    let m₃ : Ω → ℝ := fun ω ↦ centeredVec μ (w (t + 1)) ω ⬝ᵥ v
    have hpt2 : l₁ = (m₁ + m₂) + m₃ := by
      ext ω
      change x (t + 1) ω ⬝ᵥ v = _
      rw [hx1_split ω, hZ_split ω, add_dotProduct, add_dotProduct]; rfl
    have ha_x := condExp_add (f := m₁ + m₂) (g := m₃)
      ((integrable_dotProduct_L2 hZ0_L2 (memLp_const v)).add
        (integrable_dotProduct_L2 hAe_L2 (memLp_const v)))
      (integrable_dotProduct_L2 hδ_L2 (memLp_const v)) (ℱ t)
    have ha_ed := condExp_add (f := m₁) (g := m₂)
      (integrable_dotProduct_L2 hZ0_L2 (memLp_const v))
      (integrable_dotProduct_L2 hAe_L2 (memLp_const v)) (ℱ t)
    have hZ0_ce := condExp_of_stronglyMeasurable hℱ_le
      (stronglyMeasurable_dotProduct_const_op v hZ0_sm)
      (integrable_dotProduct_L2 hZ0_L2 (memLp_const v))
    have he_ce : μ[m₂ | ℱ t] =ᵐ[μ] 0 := by
      have hm2 : m₂ = fun ω ↦ e ω ⬝ᵥ (Aᵀ *ᵥ v) := by
        ext ω
        calc (A *ᵥ e ω) ⬝ᵥ v = v ⬝ᵥ (A *ᵥ e ω) := dotProduct_comm _ _
          _ = (v ᵥ* A) ⬝ᵥ e ω := by rw [← Matrix.dotProduct_mulVec]
          _ = (Aᵀ *ᵥ v) ⬝ᵥ e ω := by rw [← Matrix.mulVec_transpose]
          _ = e ω ⬝ᵥ (Aᵀ *ᵥ v) := dotProduct_comm _ _
      rw [hm2]
      exact condExp_dotProduct_const_eq_zero_of_condExp_zero (ℱ t)
        (heL2.integrable one_le_two) (condExp_estError ℱ x t ((hxL2 t ht.le).integrable one_le_two))
        (Aᵀ *ᵥ v)
    have hδ_ind_ℱ : ProbabilityTheory.Indep (ℱ t)
        (MeasurableSpace.comap (centeredVec μ (w (t + 1))) inferInstance) μ :=
      ProbabilityTheory.indep_of_indep_of_le_left hδ_ind (obsFiltration_le_extFiltration x _ u t)
    have hδ_ce : μ[m₃ | ℱ t] =ᵐ[μ] 0 :=
      condExp_dotProduct_const_eq_zero_of_indep hδ_m (hδ_L2.integrable one_le_two) hδ_0 hℱ_le
        hδ_ind_ℱ v
    have hx1v : μ[l₁ | ℱ t] =ᵐ[μ] fun ω ↦ Z0 ω ⬝ᵥ v := by
      rw [hpt2]
      filter_upwards [ha_x, ha_ed, he_ce, hδ_ce] with ω hxa heda hea hδa
      simp only [Pi.add_apply, Pi.zero_apply] at hxa heda hea hδa
      rw [hxa, heda]; dsimp only [m₁, m₂, m₃]; rw [hZ0_ce, hea, hδa, add_zero, add_zero]
    rw [hpt1]
    filter_upwards [ha_12, hx1v, he1_0] with ω h1 h2 h3
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 h3
    rw [h1, h2, h3, sub_zero]
  have hp_ce : μ[noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1) | ℱ t] =ᵐ[μ]
      μ[noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1) | ℱr t] :=
    condExp_congr_ae_of_eq_filt hℱ_eq
  have hcov_est := estErrorCov_ae_eq_noiseEstErrorCov A B C hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2
    hu_adm t ht.le
  have hcov_pred := predErrorCov_ae_eq_noisePredErrorCov A B C hx₀_meas hw_meas hε_meas hx₀_L2
    hw_L2 hu_adm t ht
  have hcov_cross := crossErrorCov_ae_eq_noiseCrossErrorCov A B C hx₀_meas hw_meas hε_meas hx₀_L2
    hw_L2 hu_adm t ht
  have hW1_int : Integrable (bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N (t + 1)) μ :=
    bellmanValueFunc_integrable A B C Qμ R W wbar Mμ hx₀_L2 hw_L2 hu_adm ht
  have hq_int : Integrable (fun ω ↦ quadForm V1 (xhat1 ω)) μ :=
    integrable_quadForm_L2_op V1 hxhat1L2
  have hT_int : Integrable (fun ω ↦ 2 * (xhat1 ω ⬝ᵥ (T1 *ᵥ wbar))) μ :=
    (integrable_dotProduct_L2 hxhat1L2 (memLp_const (T1 *ᵥ wbar))).const_mul 2
  have hS_int : Integrable (fun ω ↦ xhat1 ω ⬝ᵥ (S1 *ᵥ Mμ)) μ :=
    integrable_dotProduct_L2 hxhat1L2 (memLp_const (S1 *ᵥ Mμ))
  have hp_int : Integrable (noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1)) μ :=
    integrable_noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε ht
  let w_st : Ω → ℝ := fun ω ↦ dpStageCost Qμ Mμ R (x t ω) (u t ω)
  let w_w1 : Ω → ℝ := bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N (t + 1)
  let w_q : Ω → ℝ := fun ω ↦ quadForm V1 (xhat1 ω)
  let w_T : Ω → ℝ := fun ω ↦ 2 * (xhat1 ω ⬝ᵥ (T1 *ᵥ wbar))
  let w_S : Ω → ℝ := fun ω ↦ xhat1 ω ⬝ᵥ (S1 *ᵥ Mμ)
  let w_p : Ω → ℝ := noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1)
  have ha_sum := condExp_add (f := w_st) (g := w_w1) hstage_int hW1_int (ℱ t)
  have hW1_a1 := condExp_add (f := (w_q + w_T) + w_S) (g := w_p)
    ((hq_int.add hT_int).add hS_int) hp_int (ℱ t)
  have hW1_a2 := condExp_add (f := w_q + w_T) (g := w_S) (hq_int.add hT_int) hS_int (ℱ t)
  have hW1_a3 := condExp_add (f := w_q) (g := w_T) hq_int hT_int (ℱ t)
  have hT_sm := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ xhat1 ω ⬝ᵥ (T1 *ᵥ wbar)) (ℱ t)
  have hT_lin := hlin_xhat1_ce (T1 *ᵥ wbar)
  have hS_lin := hlin_xhat1_ce (S1 *ᵥ Mμ)
  have hW1_eq : w_w1 = (w_q + w_T + w_S) + w_p := by
    ext ω; rfl
  have hsum_eq : (fun ω ↦ dpStageCost Qμ Mμ R (x t ω) (u t ω) +
      bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N (t + 1) ω) = w_st + w_w1 := rfl
  rw [hsum_eq]
  filter_upwards [ha_sum, hstage_ce, hW1_a1, hW1_a2, hW1_a3, hT_sm, hT_lin, hS_lin,
    hquad_xhat1_ce, hp_ce, hcov_est, hcov_pred, hcov_cross] with ω
      has hst hwa1 hwa2 hwa3 htsm htl hsl hqh hpc hce hcp hcc
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at has hwa1 hwa2 hwa3 htsm
  have hstep_alg := bellmanStepCompletion A B Qμ T1 S1 hR hV1_psd wbar Mμ (xhat ω) (u t ω)
  dsimp only at hstep_alg
  have hV_step : Matrix.riccatiStep A B Qμ R V1 = riskRiccatiV A B Qμ R N t :=
    (riskRiccatiV_step A B Qμ R ht).symm
  have hT_step : (A + B * Kt)ᵀ * (V1 + T1) = riskTrackingT A B Qμ R N t :=
    (riskTrackingT_step A B Qμ R ht).symm
  have hS_step : (A + B * Kt)ᵀ * S1 + 1 = riskLinearS A B Qμ R N t :=
    (riskLinearS_step A B Qμ R ht).symm
  have hp_step : noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N t ω =
      μ[noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1) | ℱr t] ω -
        quadForm H1 (h_t + l_t) +
        wbar ⬝ᵥ ((V1 + (2 : ℝ) • T1) *ᵥ wbar) + wbar ⬝ᵥ (S1 *ᵥ Mμ) +
        (Qμ * estErrorCov μ ℱr xr t ω).trace +
        (V1 * predErrorCov μ ℱr xr t ω).trace -
        2 * (V1 * crossErrorCov μ ℱr xr t ω).trace +
        ((Aᵀ * V1 * A) * estErrorCov μ ℱr xr t ω).trace +
        (V1 * W).trace :=
    noiseBellmanConst_step μ A B C Qμ R W wbar Mμ x₀ w ε ht ω
  have hKt_eq : -(Matrix.lqrGain A B R V1) = Kt := rfl
  have hht_eq : -(H1⁻¹ *ᵥ (Bᵀ *ᵥ ((V1 + T1) *ᵥ wbar))) = h_t := rfl
  have hlt_eq : -((1 / 2 : ℝ) • (H1⁻¹ *ᵥ (Bᵀ *ᵥ (S1 *ᵥ Mμ)))) = l_t := rfl
  rw [hV_step, hKt_eq, hht_eq, hlt_eq, hT_step, hS_step] at hstep_alg
  change μ[w_st + w_w1 | ℱ t] ω = _
  rw [has]
  have hst' : μ[w_st | ℱ t] ω = quadForm Qμ (xhat ω) + xhat ω ⬝ᵥ Mμ + quadForm R (u t ω) +
      (Qμ * estErrorCov μ ℱ x t ω).trace := hst
  have hq' : μ[w_q | ℱ t] ω = quadForm V1 (Z0 ω) + ((Aᵀ * V1 * A) * estErrorCov μ ℱ x t ω).trace +
      (V1 * W).trace - 2 * (V1 * crossErrorCov μ ℱ x t ω).trace +
      (V1 * predErrorCov μ ℱ x t ω).trace := hqh
  have ht' : μ[w_T | ℱ t] ω = 2 * (Z0 ω ⬝ᵥ (T1 *ᵥ wbar)) := by
    change μ[(2 : ℝ) • fun ω' ↦ xhat1 ω' ⬝ᵥ (T1 *ᵥ wbar) | ℱ t] ω = _
    rw [htsm]; exact congrArg (2 * ·) htl
  have hs' : μ[w_S | ℱ t] ω = Z0 ω ⬝ᵥ (S1 *ᵥ Mμ) := hsl
  have hp' : μ[w_p | ℱ t] ω =
      μ[noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1) | ℱr t] ω := hpc
  rw [hst', hW1_eq, hwa1, hwa2, hwa3, hq', ht', hs', hp']
  simp only [bellmanValueFunc]
  rw [hp_step, hce, hcp, hcc]
  change quadForm Qμ (xhat ω) + xhat ω ⬝ᵥ Mμ + quadForm R (u t ω) +
      (Qμ * estErrorCov μ ℱr xr t ω).trace +
    (quadForm V1 (Z0 ω) + ((Aᵀ * V1 * A) * estErrorCov μ ℱr xr t ω).trace + (V1 * W).trace -
      2 * (V1 * crossErrorCov μ ℱr xr t ω).trace + (V1 * predErrorCov μ ℱr xr t ω).trace +
      2 * (Z0 ω ⬝ᵥ (T1 *ᵥ wbar)) + Z0 ω ⬝ᵥ (S1 *ᵥ Mμ) +
      μ[noiseBellmanConst μ A B C Qμ R W wbar Mμ x₀ w ε N (t + 1) | ℱr t] ω) = _
  dsimp only [Z0] at hstep_alg ⊢
  linarith

/-- **Multi-step Bellman tail cost-to-go identity**: for every `k ≤ N` and every admissible policy
`u`, `E[tailDpCost k | ℱ_k]` equals `W_k(u) + ∑_{t=k}^{N-1} E[quadForm H1 (u_t - u*_t) | ℱ_k]`
almost surely. -/
theorem condExp_tailDpCost_eq_bellmanValueFunc_add_sum {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {Qμ : Matrix n n ℝ} {R : Matrix m m ℝ} (hQμ : Qμ.PosSemidef) (hR : R.PosDef)
    (W : Matrix n n ℝ) (wbar Mμ : n → ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ s, Measurable (w s)) (hε_meas : ∀ s, Measurable (ε s))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ s ∈ Set.Icc 1 N, MemLp (w s) 2 μ)
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (hw_mean : ∀ s ∈ Set.Icc 1 N, vecMean μ (w s) = wbar)
    (hw_cov : ∀ s ∈ Set.Icc 1 N, covMatrix μ (w s) = W)
    {k : ℕ} (hk : k ≤ N) :
    let x := stateProcess A B x₀ w u
    let ℱ := obsFiltration (outputProcess C x ε) u
    μ[tailDpCost Qμ Mμ R x u N k | ℱ k] =ᵐ[μ]
      fun ω ↦ bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N k ω +
        μ[fun ω' ↦ ∑ t ∈ Finset.Ico k N,
          quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
            (u t ω' - (riskFeedbackK A B Qμ R N t *ᵥ stateEstimate μ ℱ x t ω' +
              riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t)) | ℱ k] ω := by
  intro x ℱ
  have hfilt := admissible_filtrations_le_and_measurable A B C hx₀_meas
    (fun s _ ↦ hw_meas s) (fun s _ ↦ hε_meas s) (fun s hs ↦ (hu_adm s hs).1)
  have hxL2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu_adm
  let dev : ℕ → Ω → ℝ := fun t ω ↦
    quadForm (Matrix.lqrControlHessian B R (riskRiccatiV A B Qμ R N (t + 1)))
      (u t ω - (riskFeedbackK A B Qμ R N t *ᵥ stateEstimate μ ℱ x t ω +
        riskMeanBiasH A B Qμ R wbar N t + riskSkewBiasL A B Qμ R Mμ N t))
  have hdev_L2 : ∀ t < N, MemLp (fun ω ↦ u t ω - (riskFeedbackK A B Qμ R N t *ᵥ
      stateEstimate μ ℱ x t ω + riskMeanBiasH A B Qμ R wbar N t +
      riskSkewBiasL A B Qμ R Mμ N t)) 2 μ := fun t ht ↦
    ((hu_adm t ht).2).sub (((memLp_mulVec_op (riskFeedbackK A B Qμ R N t)
      (memLp_stateEstimate (hxL2 t ht.le))).add (memLp_const _)).add (memLp_const _))
  have hdev_int : ∀ t < N, Integrable (dev t) μ := fun t ht ↦
    integrable_quadForm_L2_op _ (hdev_L2 t ht)
  have hdev_sm : ∀ t < N, StronglyMeasurable[ℱ t] (dev t) := fun t ht ↦ by
    have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ u t ω - (riskFeedbackK A B Qμ R N t *ᵥ
        stateEstimate μ ℱ x t ω + riskMeanBiasH A B Qμ R wbar N t +
        riskSkewBiasL A B Qμ R Mμ N t)) :=
      (hu_adm t ht).1.sub (((measurable_mulVec_op (ℱ t) _
        (stronglyMeasurable_condExp (μ := μ) (m := ℱ t)
          (f := x t)).measurable).stronglyMeasurable.add stronglyMeasurable_const).add
        stronglyMeasurable_const)
    exact stronglyMeasurable_quadForm_op _ hsm
  obtain ⟨m_gap, hm_eq⟩ := Nat.exists_eq_add_of_le hk
  have hgen : ∀ d : ℕ, ∀ j ≤ N, j + d = N →
      μ[tailDpCost Qμ Mμ R x u N j | ℱ j] =ᵐ[μ]
        fun ω ↦ bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N j ω +
          μ[fun ω' ↦ ∑ t ∈ Finset.Ico j N, dev t ω' | ℱ j] ω := by
    intro d
    induction d with
    | zero =>
      intro j _ h0
      have hjN : j = N := by omega
      subst hjN
      simp only [Finset.Ico_self, Finset.sum_empty]
      have hterm := condExp_tailDpCost_terminal A B C R W wbar Mμ hx₀_meas hw_meas hε_meas
        hx₀_L2 hw_L2 hu_adm (Qμ := Qμ)
      filter_upwards [hterm] with ω hω
      change μ[tailDpCost Qμ Mμ R x u j j | ℱ j] ω =
        bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u j j ω + μ[(0 : Ω → ℝ) | ℱ j] ω
      rw [hω, condExp_zero, Pi.zero_apply, add_zero]
    | succ d ih =>
      intro j _ hsd
      have hj_lt : j < N := by omega
      have hih := ih (j + 1) hj_lt (by omega)
      have hℱj_le : ℱ j ≤ ℱ (j + 1) := obsFiltration_mono (outputProcess C x ε) u (Nat.le_succ j)
      have hℱj1_le : ℱ (j + 1) ≤ m₀ := (hfilt (j + 1) hj_lt).1
      let st_j : Ω → ℝ := fun ω ↦ dpStageCost Qμ Mμ R (x j ω) (u j ω)
      let tl_1 : Ω → ℝ := tailDpCost Qμ Mμ R x u N (j + 1)
      let W_1 : Ω → ℝ := bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N (j + 1)
      let s_1 : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Ico (j + 1) N, dev t ω
      have htail_split : tailDpCost Qμ Mμ R x u N j = st_j + tl_1 := by
        ext ω; exact tailDpCost_step Qμ Mμ R x u hj_lt ω
      have hstage_int : Integrable st_j μ :=
        ((integrable_quadForm_L2_op Qμ (hxL2 j hj_lt.le)).add
          (integrable_dotProduct_L2 (hxL2 j hj_lt.le) (memLp_const Mμ))).add
          (integrable_quadForm_L2_op R (hu_adm j hj_lt).2)
      have htail1_int := tailDpCost_integrable A B C Qμ Mμ R hx₀_L2 hw_L2 hu_adm (j + 1) hj_lt
      have hW1_int := bellmanValueFunc_integrable A B C Qμ R W wbar Mμ hx₀_L2 hw_L2 hu_adm hj_lt
      have hsum1_int : Integrable s_1 μ :=
        integrable_finsetSum (Finset.Ico (j + 1) N) fun t ht ↦ hdev_int t (Finset.mem_Ico.mp ht).2
      have hsum_split : (fun ω ↦ ∑ t ∈ Finset.Ico j N, dev t ω) = dev j + s_1 := by
        ext ω; exact Finset.sum_eq_sum_Ico_succ_bot (f := fun t ↦ dev t ω) hj_lt
      have hce_sum_split := condExp_add (f := dev j) (g := s_1) (hdev_int j hj_lt) hsum1_int (ℱ j)
      have hdevj_ce := condExp_of_stronglyMeasurable (hfilt j hj_lt.le).1 (hdev_sm j hj_lt)
        (hdev_int j hj_lt)
      have ha1 := condExp_add (f := st_j) (g := tl_1) hstage_int htail1_int (ℱ j)
      have htow_tail : μ[μ[tl_1 | ℱ (j + 1)] | ℱ j] =ᵐ[μ] μ[tl_1 | ℱ j] :=
        condExp_condExp_of_le hℱj_le hℱj1_le
      have htow_sum : μ[μ[s_1 | ℱ (j + 1)] | ℱ j] =ᵐ[μ] μ[s_1 | ℱ j] :=
        condExp_condExp_of_le hℱj_le hℱj1_le
      have hcongr_ih : μ[μ[tl_1 | ℱ (j + 1)] | ℱ j] =ᵐ[μ]
          μ[W_1 + μ[s_1 | ℱ (j + 1)] | ℱ j] :=
        condExp_congr_ae hih
      have ha_W1_sum := condExp_add (f := W_1) (g := μ[s_1 | ℱ (j + 1)]) hW1_int
        (integrable_condExp (f := s_1) (m := ℱ (j + 1))) (ℱ j)
      have ha_st_W1 := condExp_add (f := st_j) (g := W_1) hstage_int hW1_int (ℱ j)
      have hstep_b := condExp_stage_add_bellmanValueFunc_step A B C hQμ hR W wbar Mμ
        hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hind hu_adm hw_mean hw_cov hj_lt
      rw [htail_split, hsum_split]
      filter_upwards [ha1, htow_tail, hcongr_ih, ha_W1_sum, htow_sum, ha_st_W1, hstep_b,
        hce_sum_split] with ω h_a1 h_tt h_ci h_w1s h_ts h_sw h_sb h_css
      simp only [Pi.add_apply] at h_a1 h_w1s h_sw h_css
      rw [h_a1, ← h_tt, h_ci, h_w1s, h_ts, ← add_assoc, ← h_sw]
      have h_sb' : μ[st_j + W_1 | ℱ j] ω =
          bellmanValueFunc μ A B C Qμ R W wbar Mμ x₀ w ε u N j ω + dev j ω := h_sb
      change μ[st_j + W_1 | ℱ j] ω + μ[s_1 | ℱ j] ω = _
      rw [h_sb', h_css, hdevj_ce]; ring
  exact hgen m_gap k hk hm_eq.symm

end BellmanIdentities

end BellmanValueAndIdentities

end Papers.arxiv_2204_08548
