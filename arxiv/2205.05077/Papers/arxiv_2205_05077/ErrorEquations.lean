module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05077.CaputoConsistency
public import Papers.arxiv_2205_05077.SpatialOperators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Error Equations and Consistency Residual Bounds

Formalizes the sampled exact PDE grid solution, the two-layer exact boundary condition, the
error grid function `e = u - U`, the exact algebraic error equations for the initial half-step
(`n = 0`), odd half-steps (`n ≥ 1`), and Crank–Nicolson full steps, and the uniform `gridNorm`
consistency bounds `‖r‖_2 ≤ √(L - L₀) * C_res * k * (k + k^{2 - β̄} + k^2 + h^4)` from
Sections 2–3 of Eric Ngondiep (`arXiv:2205.05077v1`).

## Main declarations

- **Exact grid solution & error**: `exactGrid`, `gridError`, `HasExactTwoLayerBC`,
  `gridError_zero`, `hasHomogeneousTwoLayerBC_gridError`.
- **Truncation residuals & error equations**: `step0Residual`, `step1Residual`, `step2Residual`,
  `gridError_step0_eq`, `gridError_step1_eq`, `gridError_step2_eq`.
- **Residual `L^2` bounds**: `errorResConst`, `gridNorm_step0Residual_le`,
  `gridNorm_step1Residual_le`, `gridNorm_step2Residual_le`.

## Source correspondence

- `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex`:
  - Sections 2–3 (`\label{32a}`, `\label{29}`, `\label{32}`, `\label{48}`, `\label{52a}`,
    `\label{52}`, `\label{53}`, `\label{62}`): `step0Residual`, `step1Residual`, `step2Residual`,
    `gridError_step0_eq`, `gridError_step1_eq`, `gridError_step2_eq`, and
    `gridNorm_step{0,1,2}Residual_le`.

## Formalization notes

1. Equations `\label{52a}`, `\label{52}`, and `\label{53}` in the paper write `k ∑ θ δ_t e` (and
   factor `2` after doubling) in the first-step error equation (as if the factor were `k` instead
   of `k / 2`), whereas `\label{29}` and `\label{30}` carry `k / 2`; `gridError_step1_eq`
   preserves the exact `(k / 2)` factor from `IsTwoStepEulerCNSol`.
2. Literal `\label{t}` assumes single-layer Dirichlet BCs `u(L₀, t) = g₁(t)`, `u(L, t) = g₂(t)`
   while `L_h` requires two-layer boundary data (`HasExactTwoLayerBC`) at `x_1` and `x_{M-1}`
   for `HasHomogeneousTwoLayerBC (gridError ... m)`.
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped ContDiff Topology

/-! ### 1. Exact Grid Solution, Error Function, and Two-Layer Boundary Conditions -/

section GridErrorAndBC

/-- Sampled exact PDE grid vector `u^m_j = u(x_j, t_{m/2})` at half-step `m`. -/
def exactGrid (L₀ L T : ℝ) (M N : ℕ) (u : ℝ → ℝ → ℝ) (m : ℕ) : Fin (M + 1) → ℝ :=
  sampleGrid L₀ (gridStepX L₀ L M) M (fun x ↦ u x (gridNodeHalfT (gridStepT T N) m))

lemma exactGrid_def (L₀ L T : ℝ) (M N : ℕ) (u : ℝ → ℝ → ℝ) (m : ℕ) :
    exactGrid L₀ L T M N u m =
      sampleGrid L₀ (gridStepX L₀ L M) M (fun x ↦ u x (gridNodeHalfT (gridStepT T N) m)) := by
  rfl

lemma valAt_exactGrid {L₀ L T : ℝ} {M N m j : ℕ} (u : ℝ → ℝ → ℝ) (hj : j ≤ M) :
    valAt (exactGrid L₀ L T M N u m) j =
      u (gridNodeX L₀ (gridStepX L₀ L M) j) (gridNodeHalfT (gridStepT T N) m) := by
  rw [exactGrid_def, valAt_sampleGrid _ hj]

/-- Discrete grid error `e^m = u^m - U^m` at half-step `m`. -/
def gridError (L₀ L T : ℝ) (M N : ℕ) (u : ℝ → ℝ → ℝ) (U : ℕ → Fin (M + 1) → ℝ) (m : ℕ) :
    Fin (M + 1) → ℝ :=
  exactGrid L₀ L T M N u m - U m

lemma gridError_def (L₀ L T : ℝ) (M N : ℕ) (u : ℝ → ℝ → ℝ) (U : ℕ → Fin (M + 1) → ℝ)
    (m : ℕ) : gridError L₀ L T M N u U m = exactGrid L₀ L T M N u m - U m := by rfl

lemma valAt_gridError {L₀ L T : ℝ} {M N m : ℕ} (u : ℝ → ℝ → ℝ)
    (U : ℕ → Fin (M + 1) → ℝ) (j : ℕ) :
    valAt (gridError L₀ L T M N u U m) j =
      valAt (exactGrid L₀ L T M N u m) j - valAt (U m) j := by
  rw [gridError_def, valAt_sub]

/-- Exact two-layer boundary matching `U^m_1 = u(x_1, t_{m/2})` and
`U^m_{M-1} = u(x_{M-1}, t_{m/2})` for `1 ≤ m ≤ 2 * N`. -/
def HasExactTwoLayerBC (L₀ L T : ℝ) (M N : ℕ) (u : ℝ → ℝ → ℝ)
    (U : ℕ → Fin (M + 1) → ℝ) : Prop :=
  let h := gridStepX L₀ L M; let k := gridStepT T N
  ∀ m : ℕ, 1 ≤ m → m ≤ 2 * N →
    valAt (U m) 1 = u (gridNodeX L₀ h 1) (gridNodeHalfT k m) ∧
    valAt (U m) (M - 1) = u (gridNodeX L₀ h (M - 1)) (gridNodeHalfT k m)

@[simp, grind =] lemma hasExactTwoLayerBC_iff (L₀ L T : ℝ) (M N : ℕ) (u : ℝ → ℝ → ℝ)
    (U : ℕ → Fin (M + 1) → ℝ) :
    HasExactTwoLayerBC L₀ L T M N u U ↔
      let h := gridStepX L₀ L M; let k := gridStepT T N
      ∀ m : ℕ, 1 ≤ m → m ≤ 2 * N →
        valAt (U m) 1 = u (gridNodeX L₀ h 1) (gridNodeHalfT k m) ∧
        valAt (U m) (M - 1) = u (gridNodeX L₀ h (M - 1)) (gridNodeHalfT k m) := by rfl

/-- Initial error vanishes identically: `e^0 = 0`. -/
theorem gridError_zero {L₀ L T T_ext α : ℝ} {M N : ℕ} {β f : ℝ → ℝ → ℝ}
    {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ ≤ L) (hM : 0 < M) (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U) :
    gridError L₀ L T M N u U 0 = 0 := by
  ext j
  rw [gridError_def, Pi.sub_apply, exactGrid_def, sampleGrid_apply, gridNodeHalfT_zero,
    hsol.ic_eq (gridNodeX_mem_Icc hL hM (Nat.le_of_lt_succ j.isLt)), hU.ic j, sub_self]
  rfl

/-- Under `IsMobileImmobilePdeSolOn`, `IsTwoStepEulerCNSol`, and `HasExactTwoLayerBC`, the error
`gridError L₀ L T M N u U m` satisfies homogeneous two-layer boundary conditions for `m ≤ 2 * N`.
-/
theorem hasHomogeneousTwoLayerBC_gridError {L₀ L T T_ext α : ℝ} {M N : ℕ} {β f : ℝ → ℝ → ℝ}
    {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ ≤ L) (hT : 0 ≤ T) (hExt : T ≤ T_ext) (hM : 4 ≤ M) (hN : 0 < N)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U)
    (hbc2 : HasExactTwoLayerBC L₀ L T M N u U) {m : ℕ} (hm : m ≤ 2 * N) :
    HasHomogeneousTwoLayerBC (gridError L₀ L T M N u U m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [gridError_zero hL (by omega) hsol hU]; exact hasHomogeneousTwoLayerBC_zero M
  · have hmem := gridNodeHalfT_mem_Icc hT hN hm
    have hmem' : gridNodeHalfT (gridStepT T N) m ∈ Set.Icc 0 T_ext :=
      ⟨hmem.1, hmem.2.trans hExt⟩
    have hbc_u := hsol.bc_eq hmem'
    have hbc_U := hU.bc hm
    have hbc_two := (hasExactTwoLayerBC_iff L₀ L T M N u U).mp hbc2 m hm1 hm
    rw [hasHomogeneousTwoLayerBC_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [valAt_gridError, valAt_exactGrid u (Nat.zero_le M), gridNodeX_zero, hbc_u.1,
        hbc_U.1, sub_self]
    · rw [valAt_gridError, valAt_exactGrid u (by omega : 1 ≤ M), hbc_two.1, sub_self]
    · rw [valAt_gridError, valAt_exactGrid u (Nat.sub_le M 1), hbc_two.2, sub_self]
    · rw [valAt_gridError, valAt_exactGrid u le_rfl, gridNodeX_last (by omega), hbc_u.2,
        hbc_U.2, sub_self]

end GridErrorAndBC

/-! ### 2. Explicit Truncation Residuals and Exact Error Equations -/

section ErrorEquations

/-- Truncation residual `r₀` at the initial half-step (`m = 1`). -/
def step0Residual (L₀ L T : ℝ) (M N : ℕ) (α : ℝ) (β f : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Fin (M + 1) → ℝ :=
  let h := gridStepX L₀ L M; let k := gridStepT T N
  let uE := exactGrid L₀ L T M N u
  fun j ↦
    valAt (uE 1) j.1 - α * k * valAt (discreteAdvDiffOp h (uE 1)) j.1 -
      (valAt (uE 0) j.1 -
        α * k * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j.1) (gridNodeTShift k α 0)) *
          valAt (halfStepTimeDiff k (uE 0) (uE 1)) j.1 +
        (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (uE 0)) j.1 +
        (k / 2) * f (gridNodeX L₀ h j.1) (gridNodeTShift k α 0))

lemma step0Residual_apply (L₀ L T : ℝ) (M N : ℕ) (α : ℝ) (β f : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (j : Fin (M + 1)) :
    step0Residual L₀ L T M N α β f u j =
      let h := gridStepX L₀ L M; let k := gridStepT T N
      let uE := exactGrid L₀ L T M N u
      valAt (uE 1) j.1 - α * k * valAt (discreteAdvDiffOp h (uE 1)) j.1 -
        (valAt (uE 0) j.1 -
          α * k * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j.1) (gridNodeTShift k α 0)) *
            valAt (halfStepTimeDiff k (uE 0) (uE 1)) j.1 +
          (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (uE 0)) j.1 +
          (k / 2) * f (gridNodeX L₀ h j.1) (gridNodeTShift k α 0)) := by rfl

/-- Truncation residual `r₁(n)` at odd half-step `2 * n + 1` (`1 ≤ n < N`). -/
def step1Residual (L₀ L T : ℝ) (M N : ℕ) (α : ℝ) (β f : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (n : ℕ) : Fin (M + 1) → ℝ :=
  let h := gridStepX L₀ L M; let k := gridStepT T N
  let uE := exactGrid L₀ L T M N u
  fun j ↦
    valAt (uE (2 * n + 1)) j.1 - α * k * valAt (discreteAdvDiffOp h (uE (2 * n + 1))) j.1 -
      (valAt (uE (2 * n)) j.1 -
        (k / 2) * discreteCaputoFull k α
          (β (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n)))
          (fun m ↦ valAt (uE m) j.1) (n - 1) +
        (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (uE (2 * n))) j.1 +
        (k / 2) * f (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n)))

lemma step1Residual_apply (L₀ L T : ℝ) (M N : ℕ) (α : ℝ) (β f : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (n : ℕ) (j : Fin (M + 1)) :
    step1Residual L₀ L T M N α β f u n j =
      let h := gridStepX L₀ L M; let k := gridStepT T N
      let uE := exactGrid L₀ L T M N u
      valAt (uE (2 * n + 1)) j.1 - α * k * valAt (discreteAdvDiffOp h (uE (2 * n + 1))) j.1 -
        (valAt (uE (2 * n)) j.1 -
          (k / 2) * discreteCaputoFull k α
            (β (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n)))
            (fun m ↦ valAt (uE m) j.1) (n - 1) +
          (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (uE (2 * n))) j.1 +
          (k / 2) * f (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n))) := by rfl

/-- Truncation residual `r₂(n)` at Crank–Nicolson full step `2 * n + 2` (`n < N`). -/
def step2Residual (L₀ L T : ℝ) (M N : ℕ) (α : ℝ) (β f : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (n : ℕ) : Fin (M + 1) → ℝ :=
  let h := gridStepX L₀ L M; let k := gridStepT T N
  let uE := exactGrid L₀ L T M N u
  fun j ↦
    valAt (uE (2 * n + 2)) j.1 -
      ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (uE (2 * n + 2))) j.1 +
      (k / 4) * (discreteCaputoFull k α
          (β (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n + 2)))
          (fun m ↦ valAt (uE m) j.1) n +
        discreteCaputoHalfRepaired k α
          (β (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n + 1)))
          (fun m ↦ valAt (uE m) j.1) n) -
      (valAt (uE (2 * n + 1)) j.1 +
        ((1 - 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (uE (2 * n + 1))) j.1 +
        (k / 4) * (f (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n + 2)) +
          f (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n + 1))))

lemma step2Residual_apply (L₀ L T : ℝ) (M N : ℕ) (α : ℝ) (β f : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (n : ℕ) (j : Fin (M + 1)) :
    step2Residual L₀ L T M N α β f u n j =
      let h := gridStepX L₀ L M; let k := gridStepT T N
      let uE := exactGrid L₀ L T M N u
      valAt (uE (2 * n + 2)) j.1 -
        ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (uE (2 * n + 2))) j.1 +
        (k / 4) * (discreteCaputoFull k α
            (β (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n + 2)))
            (fun m ↦ valAt (uE m) j.1) n +
          discreteCaputoHalfRepaired k α
            (β (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n + 1)))
            (fun m ↦ valAt (uE m) j.1) n) -
        (valAt (uE (2 * n + 1)) j.1 +
          ((1 - 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (uE (2 * n + 1))) j.1 +
          (k / 4) * (f (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n + 2)) +
            f (gridNodeX L₀ h j.1) (gridNodeTShift k α (2 * n + 1)))) := by rfl

/-- Exact algebraic error equation at the initial half-step (`m = 1`). -/
theorem gridError_step0_eq {L₀ L T T_ext α : ℝ} {M N : ℕ} {β f : ℝ → ℝ → ℝ}
    {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ ≤ L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let e := gridError L₀ L T M N u U
    ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
      (1 + 2 * α * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j) (gridNodeTShift k α 0))) *
          valAt (e 1) j - α * k * valAt (discreteAdvDiffOp h (e 1)) j =
        valAt (step0Residual L₀ L T M N α β f u) j := by
  intro h k e j hj2 hjM
  have hj_le : j ≤ M := by omega
  have hk_ne : k ≠ 0 := (gridStepT_pos hT hN).ne'
  have he0 : e 0 = 0 := gridError_zero hL (by omega) hsol hU
  have hU0 := hU.step0 hN hj2 hjM
  have hr0 := step0Residual_apply L₀ L T M N α β f u ⟨j, Nat.lt_succ_of_le hj_le⟩
  rw [← valAt_of_le (step0Residual L₀ L T M N α β f u) hj_le] at hr0
  dsimp only [e] at he0 hr0 ⊢
  change valAt (U 1) j - α * k * valAt (discreteAdvDiffOp h (U 1)) j =
    valAt (U 0) j -
      α * k * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j) (gridNodeTShift k α 0)) *
        valAt (halfStepTimeDiff k (U 0) (U 1)) j +
      (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (U 0)) j +
      (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α 0) at hU0
  change valAt (step0Residual L₀ L T M N α β f u) j =
    valAt (exactGrid L₀ L T M N u 1) j -
      α * k * valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u 1)) j -
      (valAt (exactGrid L₀ L T M N u 0) j -
        α * k * thetaWeightInitAlpha k α (β (gridNodeX L₀ h j) (gridNodeTShift k α 0)) *
          valAt (halfStepTimeDiff k (exactGrid L₀ L T M N u 0) (exactGrid L₀ L T M N u 1)) j +
        (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u 0)) j +
        (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α 0)) at hr0
  rw [valAt_halfStepTimeDiff _ _ _ hj_le] at hU0 hr0
  have he0_j : valAt (exactGrid L₀ L T M N u 0) j = valAt (U 0) j := by
    have := congrArg (fun v : Fin (M + 1) → ℝ ↦ valAt v j) he0
    rwa [valAt_gridError, valAt_zero, sub_eq_zero] at this
  have hL0_j : valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u 0)) j =
      valAt (discreteAdvDiffOp h (U 0)) j := by
    have := congrArg (fun v : Fin (M + 1) → ℝ ↦ valAt (discreteAdvDiffOp h v) j) he0
    rwa [gridError_def, discreteAdvDiffOp_sub, valAt_sub, discreteAdvDiffOp_zero, valAt_zero,
      sub_eq_zero] at this
  simp_rw [valAt_gridError, gridError_def, discreteAdvDiffOp_sub, valAt_sub]
  rw [hr0, he0_j, hL0_j]
  set θ := thetaWeightInitAlpha k α (β (gridNodeX L₀ h j) (gridNodeTShift k α 0))
  have hterm : 2 * α * θ * (valAt (exactGrid L₀ L T M N u 1) j - valAt (U 1) j) =
      α * k * θ * ((valAt (exactGrid L₀ L T M N u 1) j - valAt (U 0) j) / (k / 2)) -
      α * k * θ * ((valAt (U 1) j - valAt (U 0) j) / (k / 2)) := by
    field_simp [hk_ne]; ring
  linarith [hU0, hterm]

/-- Exact algebraic error equation at odd half-step `2 * n + 1` (`1 ≤ n < N`). -/
theorem gridError_step1_eq {L₀ L T : ℝ} {M N n : ℕ} {α : ℝ} {β f : ℝ → ℝ → ℝ}
    {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hM : 4 ≤ M) (hn1 : 1 ≤ n) (hnN : n < N)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let e := gridError L₀ L T M N u U
    ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
      valAt (e (2 * n + 1)) j - α * k * valAt (discreteAdvDiffOp h (e (2 * n + 1))) j =
        valAt (e (2 * n)) j -
          (k / 2) * discreteCaputoFull k α
            (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)))
            (fun m ↦ valAt (e m) j) (n - 1) +
          (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (e (2 * n))) j +
          valAt (step1Residual L₀ L T M N α β f u n) j := by
  intro h k e j hj2 hjM
  have hj_le : j ≤ M := by omega
  have hU1 := hU.step1 hn1 hnN hj2 hjM
  have hr1 := step1Residual_apply L₀ L T M N α β f u n ⟨j, Nat.lt_succ_of_le hj_le⟩
  rw [← valAt_of_le (step1Residual L₀ L T M N α β f u n) hj_le] at hr1
  have hcap : discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)))
      (fun m ↦ valAt (e m) j) (n - 1) =
      discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)))
        (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) (n - 1) -
      discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)))
        (fun m ↦ valAt (U m) j) (n - 1) := by
    rw [show (fun m ↦ valAt (e m) j) = (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) -
        (fun m ↦ valAt (U m) j) from funext fun m ↦ valAt_gridError u U j]
    exact discreteCaputoFull_sub _ _ _ _ _ _
  dsimp only [e] at hr1 ⊢
  rw [hcap]
  change valAt (U (2 * n + 1)) j - α * k * valAt (discreteAdvDiffOp h (U (2 * n + 1))) j =
    valAt (U (2 * n)) j -
      (k / 2) * discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)))
        (fun m ↦ valAt (U m) j) (n - 1) +
      (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (U (2 * n))) j +
      (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)) at hU1
  change valAt (step1Residual L₀ L T M N α β f u n) j =
    valAt (exactGrid L₀ L T M N u (2 * n + 1)) j -
      α * k * valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u (2 * n + 1))) j -
      (valAt (exactGrid L₀ L T M N u (2 * n)) j -
        (k / 2) * discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n)))
          (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) (n - 1) +
        (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u (2 * n))) j +
        (k / 2) * f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n))) at hr1
  simp_rw [valAt_gridError, gridError_def, discreteAdvDiffOp_sub, valAt_sub]
  rw [hr1]
  linarith [hU1]

/-- Exact algebraic error equation at Crank–Nicolson full step `2 * n + 2` (`n < N`). -/
theorem gridError_step2_eq {L₀ L T : ℝ} {M N n : ℕ} {α : ℝ} {β f : ℝ → ℝ → ℝ}
    {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hM : 4 ≤ M) (hnN : n < N) (hU : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let e := gridError L₀ L T M N u U
    ∀ j : ℕ, 2 ≤ j → j ≤ M - 2 →
      valAt (e (2 * n + 2)) j -
        ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (e (2 * n + 2))) j +
        (k / 4) * (discreteCaputoFull k α
            (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)))
            (fun m ↦ valAt (e m) j) n +
          discreteCaputoHalfRepaired k α
            (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))
            (fun m ↦ valAt (e m) j) n) =
        valAt (e (2 * n + 1)) j +
          ((1 - 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (e (2 * n + 1))) j +
          valAt (step2Residual L₀ L T M N α β f u n) j := by
  intro h k e j hj2 hjM
  have hj_le : j ≤ M := by omega
  have hU2 := hU.step2 hnN hj2 hjM
  have hr2 := step2Residual_apply L₀ L T M N α β f u n ⟨j, Nat.lt_succ_of_le hj_le⟩
  rw [← valAt_of_le (step2Residual L₀ L T M N α β f u n) hj_le] at hr2
  have hcap1 : discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)))
      (fun m ↦ valAt (e m) j) n =
      discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)))
        (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) n -
      discreteCaputoFull k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)))
        (fun m ↦ valAt (U m) j) n := by
    rw [show (fun m ↦ valAt (e m) j) = (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) -
        (fun m ↦ valAt (U m) j) from funext fun m ↦ valAt_gridError u U j]
    exact discreteCaputoFull_sub _ _ _ _ _ _
  have hcap2 : discreteCaputoHalfRepaired k α
      (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))
      (fun m ↦ valAt (e m) j) n =
      discreteCaputoHalfRepaired k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))
        (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) n -
      discreteCaputoHalfRepaired k α (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))
        (fun m ↦ valAt (U m) j) n := by
    rw [show (fun m ↦ valAt (e m) j) = (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) -
        (fun m ↦ valAt (U m) j) from funext fun m ↦ valAt_gridError u U j]
    exact discreteCaputoHalfRepaired_sub _ _ _ _ _ _
  dsimp only [e] at hr2 ⊢
  rw [hcap1, hcap2]
  change valAt (U (2 * n + 2)) j -
      ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (U (2 * n + 2))) j +
      (k / 4) * (discreteCaputoFull k α
          (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2))) (fun m ↦ valAt (U m) j) n +
        discreteCaputoHalfRepaired k α
          (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))
          (fun m ↦ valAt (U m) j) n) =
    valAt (U (2 * n + 1)) j +
      ((1 - 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (U (2 * n + 1))) j +
      (k / 4) * (f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)) +
        f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1))) at hU2
  change valAt (step2Residual L₀ L T M N α β f u n) j =
    valAt (exactGrid L₀ L T M N u (2 * n + 2)) j -
      ((1 + 4 * α) / 4) * k *
        valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u (2 * n + 2))) j +
      (k / 4) * (discreteCaputoFull k α
          (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)))
          (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) n +
        discreteCaputoHalfRepaired k α
          (β (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))
          (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) n) -
      (valAt (exactGrid L₀ L T M N u (2 * n + 1)) j +
        ((1 - 4 * α) / 4) * k *
          valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u (2 * n + 1))) j +
        (k / 4) * (f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 2)) +
          f (gridNodeX L₀ h j) (gridNodeTShift k α (2 * n + 1)))) at hr2
  simp_rw [valAt_gridError, gridError_def, discreteAdvDiffOp_sub, valAt_sub]
  rw [hr2]
  linarith [hU2]

end ErrorEquations

/-! ### 3. Uniform `gridNorm` Consistency Residual Bounds -/

section ResidualBounds

/-- Uniform residual constant independent of `α`, `β`, `M`, `N`, `h`, and `k`. -/
def errorResConst (T_ext B : ℝ) : ℝ :=
  (1 / 2 : ℝ) * B +
    max ((7 / 4 : ℝ) * B * Real.exp 2) ((1 / 2 : ℝ) * caputoConsistencyConstUnif T_ext B) +
    (83 / 64 : ℝ) * B + (7 / 18 : ℝ) * B

lemma errorResConst_def (T_ext B : ℝ) :
    errorResConst T_ext B = (1 / 2 : ℝ) * B +
      max ((7 / 4 : ℝ) * B * Real.exp 2)
        ((1 / 2 : ℝ) * caputoConsistencyConstUnif T_ext B) +
      (83 / 64 : ℝ) * B + (7 / 18 : ℝ) * B := by rfl

lemma errorResConst_nonneg {T_ext B : ℝ} (hB : 0 ≤ B) :
    0 ≤ errorResConst T_ext B := by
  have hcc : 0 ≤ caputoConsistencyConstUnif T_ext B := caputoConsistencyConstUnif_nonneg hB
  rw [errorResConst_def]
  have hmax : 0 ≤ max ((7 / 4 : ℝ) * B * Real.exp 2)
      ((1 / 2 : ℝ) * caputoConsistencyConstUnif T_ext B) := le_max_of_le_right (by positivity)
  positivity

lemma errorResConst_pos {T_ext B : ℝ} (hB : 0 < B) :
    0 < errorResConst T_ext B := by
  have hcc : 0 ≤ caputoConsistencyConstUnif T_ext B := caputoConsistencyConstUnif_nonneg hB.le
  rw [errorResConst_def]
  have hmax : 0 ≤ max ((7 / 4 : ℝ) * B * Real.exp 2)
      ((1 / 2 : ℝ) * caputoConsistencyConstUnif T_ext B) := le_max_of_le_right (by positivity)
  positivity

private lemma gridNorm_le_of_interior_le {L₀ L C : ℝ} {M : ℕ} (hL : L₀ ≤ L) (hM : 0 < M)
    (hC : 0 ≤ C) {v : Fin (M + 1) → ℝ} (hv : ∀ j, 2 ≤ j → j ≤ M - 2 → |valAt v j| ≤ C) :
    gridNorm (gridStepX L₀ L M) v ≤ Real.sqrt (L - L₀) * C := by
  set h := gridStepX L₀ L M
  have hsum : h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt v j ^ 2 ≤ (L - L₀) * C ^ 2 := by
    have hle : ∑ j ∈ Finset.Icc 2 (M - 2), valAt v j ^ 2 ≤ (M : ℝ) * C ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ ↦ C ^ 2) fun j hj ↦ ?_).trans ?_
      · rw [Finset.mem_Icc] at hj; rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (valAt v j)]) (hv j hj.1 hj.2)
      · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : M - 2 + 1 - 2 ≤ M))
          (sq_nonneg C)
    exact (mul_le_mul_of_nonneg_left hle (gridStepX_nonneg hL)).trans_eq <| by
      rw [← mul_assoc, mul_comm h (M : ℝ), mul_gridStepX hM]
  rw [gridNorm_def, gridNormSq_def, gridInner_def]; simp_rw [← sq]
  exact (Real.sqrt_le_sqrt hsum).trans_eq <| by
    rw [Real.sqrt_mul (sub_nonneg.mpr hL), Real.sqrt_sq hC]

private lemma abs_deriv_sub_le_of_Ioo {g : ℝ → ℝ} {T_ext B s₁ s₂ : ℝ}
    (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ s ≤ 3, |iteratedDeriv s g t| ≤ B)
    (hs₁ : s₁ ∈ Set.Ioo 0 T_ext) (hs₂ : s₂ ∈ Set.Ioo 0 T_ext) :
    |deriv g s₁ - deriv g s₂| ≤ B * |s₁ - s₂| := by
  have hdiff : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 T_ext) :=
    ((hg.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (m := 2)
      (by norm_num)).differentiableOn (by norm_num)
  have hle : ∀ y ∈ Set.Ioo 0 T_ext, ‖deriv (deriv g) y‖ ≤ B := fun y hy ↦ by
    rw [Real.norm_eq_abs, ← iteratedDeriv_one, ← iteratedDeriv_succ']
    exact hB y (Set.Ioo_subset_Icc_self hy) 2 (by omega)
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo 0 T_ext).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ hdiff.differentiableAt (isOpen_Ioo.mem_nhds hy)) hle hs₂ hs₁

private lemma rpow_neg_le_five {α β : ℝ} (hα : 1 / 5 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    α ^ (-β) ≤ 5 := by
  have hα0 : 0 < α := by linarith
  calc α ^ (-β) ≤ (1 / 5 : ℝ) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hα (by linarith)
    _ = 5 ^ β := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    _ ≤ 5 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1.le
    _ = 5 := Real.rpow_one 5

private lemma mul_rpow_sub_eq {k β : ℝ} (hk : 0 < k) : k ^ (1 - β) * k ^ 2 = k * k ^ (2 - β) := by
  rw [← Real.rpow_natCast k 2, ← Real.rpow_add hk,
    show (1 - β + ((2 : ℕ) : ℝ)) = 1 + (2 - β) by push_cast; ring,
    Real.rpow_add hk, Real.rpow_one]

private lemma combine_res_bound {h k β c₁ c₂ c₃ c₄ E₁ E₂ E₃ E₄ : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hc₁ : c₁ ≤ E₁) (hc₂ : c₂ ≤ E₂) (hc₃ : c₃ ≤ E₃) (hc₄ : c₄ ≤ E₄)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hE₃ : 0 ≤ E₃) (hE₄ : 0 ≤ E₄)
    {r : ℝ} (hr : r ≤ c₁ * k ^ 2 + c₂ * (k * k ^ (2 - β)) + c₃ * k ^ 3 + c₄ * (k * h ^ 4)) :
    r ≤ (E₁ + E₂ + E₃ + E₄) * (k * (k + k ^ (2 - β) + k ^ 2 + h ^ 4)) := by
  have h1 : 0 ≤ k ^ 2 := sq_nonneg k
  have h2 : 0 ≤ k * k ^ (2 - β) := mul_nonneg hk (Real.rpow_nonneg hk _)
  have h3 : 0 ≤ k ^ 3 := pow_nonneg hk 3
  have h4 : 0 ≤ k * h ^ 4 := mul_nonneg hk (pow_nonneg hh 4)
  have hsum : E₁ * k ^ 2 + E₂ * (k * k ^ (2 - β)) + E₃ * k ^ 3 + E₄ * (k * h ^ 4) ≤
      (E₁ + E₂ + E₃ + E₄) * (k ^ 2 + k * k ^ (2 - β) + k ^ 3 + k * h ^ 4) := by
    nlinarith [mul_nonneg hE₁ h2, mul_nonneg hE₁ h3, mul_nonneg hE₁ h4,
      mul_nonneg hE₂ h1, mul_nonneg hE₂ h3, mul_nonneg hE₂ h4,
      mul_nonneg hE₃ h1, mul_nonneg hE₃ h2, mul_nonneg hE₃ h4,
      mul_nonneg hE₄ h1, mul_nonneg hE₄ h2, mul_nonneg hE₄ h3]
  calc r ≤ c₁ * k ^ 2 + c₂ * (k * k ^ (2 - β)) + c₃ * k ^ 3 + c₄ * (k * h ^ 4) := hr
    _ ≤ E₁ * k ^ 2 + E₂ * (k * k ^ (2 - β)) + E₃ * k ^ 3 + E₄ * (k * h ^ 4) := by
        gcongr
    _ ≤ (E₁ + E₂ + E₃ + E₄) * (k ^ 2 + k * k ^ (2 - β) + k ^ 3 + k * h ^ 4) := hsum
    _ = (E₁ + E₂ + E₃ + E₄) * (k * (k + k ^ (2 - β) + k ^ 2 + h ^ 4)) := by ring

private lemma gridNorm_residual_le_of_pointwise {L₀ L T T_ext α βbar B : ℝ} {M N : ℕ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N)
    (hαlo : 1 / 5 ≤ α) (hExt : T + α * gridStepT T N ≤ T_ext) (hB : 0 ≤ B)
    {v : Fin (M + 1) → ℝ}
    (hpt : let h := gridStepX L₀ L M; let k := gridStepT T N
      0 < h → 0 < k → 0 < α → T < T_ext → 0 ≤ B →
        0 ≤ caputoConsistencyConstUnif T_ext B →
        ∀ j, 2 ≤ j → j ≤ M - 2 →
          |valAt v j| ≤
            errorResConst T_ext B * (k * (k + k ^ (2 - βbar) + k ^ 2 + h ^ 4))) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    gridNorm h v ≤
      Real.sqrt (L - L₀) * errorResConst T_ext B *
        (k * (k + k ^ (2 - βbar) + k ^ 2 + h ^ 4)) := by
  intro h k
  have hh : 0 < h := gridStepX_pos hL (by omega)
  have hk : 0 < k := gridStepT_pos hT hN
  have hα0 : 0 < α := by linarith
  have hkExt : T < T_ext := by linarith [mul_pos hα0 hk]
  have hcc : 0 ≤ caputoConsistencyConstUnif T_ext B := caputoConsistencyConstUnif_nonneg hB
  refine (gridNorm_le_of_interior_le hL.le (show 0 < M by omega)
    (mul_nonneg (errorResConst_nonneg (T_ext := T_ext) hB) (mul_nonneg hk.le
      (add_nonneg (add_nonneg (add_nonneg hk.le (Real.rpow_nonneg hk.le (2 - βbar)))
        (sq_nonneg k)) (pow_nonneg hh.le 4))))
    (v := v) (hpt hh hk hα0 hkExt hB hcc)).trans_eq (mul_assoc _ _ _).symm

/-- Uniform `L^2` consistency bound on `step0Residual` (`m = 1`) for arbitrary space-and-time
variable order `β(x, t) ∈ (0, βbar]` with `βbar < 1`. -/
theorem gridNorm_step0Residual_le {L₀ L T T_ext α βbar B : ℝ} {M N : ℕ}
    {β f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hβ1 : βbar < 1)
    (hβ : ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, 0 < β x t ∧ β x t ≤ βbar)
    (hk1 : gridStepT T N ≤ 1) (hExt : T + α * gridStepT T N ≤ T_ext)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    gridNorm h (step0Residual L₀ L T M N α β f u) ≤
      Real.sqrt (L - L₀) * errorResConst T_ext B *
        (k * (k + k ^ (2 - βbar) + k ^ 2 + h ^ 4)) := by
  refine gridNorm_residual_le_of_pointwise hL hT hM hN hαlo hExt hu.nonneg ?_
  intro h k hh hk hα0 hkExt hB hcc j hj2 hjM
  have hkT : k / 2 ≤ T := by
    have := (gridNodeHalfT_mem_Icc hT.le hN (by omega : 1 ≤ 2 * N)).2
    rwa [gridNodeHalfT_succ, gridNodeHalfT_zero, zero_add] at this
  have hj_le : j ≤ M := by omega
  have hx := gridNodeX_mem_Ioo hL (by omega) (by omega : j < M)
  have hx_cc := gridNodeX_mem_Icc hL.le (by omega) hj_le
  set x := gridNodeX L₀ h j
  set tα := gridNodeTShift k α 0
  have htα_eq : tα = α * k := gridNodeTShift_zero k α
  have htα_oc : tα ∈ Set.Ioc 0 T_ext :=
    gridNodeTShift_mem_Ioc hT hN hα0 (Nat.zero_le _) hExt
  have htα_oo : tα ∈ Set.Ioo 0 T_ext :=
    ⟨htα_oc.1, by rw [htα_eq]; linarith [mul_pos hα0 hk]⟩
  set b := β x tα
  obtain ⟨hb0, hble⟩ := hβ x hx_cc tα (Set.Ioc_subset_Icc_self htα_oc)
  have hb1 : b < 1 := lt_of_le_of_lt hble hβ1
  have hG2 : 0 < Real.Gamma (2 - b) := Real.Gamma_pos_of_pos (by linarith)
  have hGinv : (Real.Gamma (2 - b))⁻¹ ≤ Real.exp 2 := inv_Gamma_two_sub_le hb1
  have hkpow : k ^ (2 - b) ≤ k ^ (2 - βbar) :=
    Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith)
  have hpde := (hsol.pde_eq hx htα_oc).2.2
  have hg_cd := hu.temporal_contDiffOn hx_cc
  have hg_bd : ∀ t ∈ Set.Icc 0 T_ext, ∀ s ≤ 3, |iteratedDeriv s (fun s' ↦ u x s') t| ≤ B :=
    fun t ht s hs ↦ hu.abs_temporal_le hx_cc ht hs
  have hr_eq : valAt (step0Residual L₀ L T M N α β f u) j =
      (u x (k / 2) - u x 0 - (k / 2) * deriv (fun s ↦ u x s) tα) +
      thetaWeightInitAlpha k α b *
        (2 * α * u x (k / 2) + (1 - 2 * α) * u x 0 - u x tα) -
      (k / 2) * (caputoDeriv b 0 (fun s ↦ u x s) tα -
        discreteCaputoInitAlpha k α b (u x 0) (u x tα)) -
      (k / 2) * (2 * α * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y (k / 2)))) j +
        (1 - 2 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y 0))) j -
        continuousAdvDiffOp u x tα) := by
    rw [valAt_of_le _ hj_le, step0Residual_apply]
    change valAt (exactGrid L₀ L T M N u 1) j -
        α * k * valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u 1)) j -
        (valAt (exactGrid L₀ L T M N u 0) j -
          α * k * thetaWeightInitAlpha k α b *
            valAt (halfStepTimeDiff k (exactGrid L₀ L T M N u 0)
              (exactGrid L₀ L T M N u 1)) j +
          (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u 0)) j +
          (k / 2) * f x tα) = _
    rw [valAt_halfStepTimeDiff k _ _ hj_le]
    simp_rw [valAt_exactGrid u hj_le, exactGrid_def, gridNodeHalfT_succ, gridNodeHalfT_zero,
      zero_add]
    rw [discreteCaputoInitAlpha_def, initAlphaTimeDiff_apply, hpde]
    field_simp [hk.ne']; ring
  have hmvt : |u x (k / 2) - u x 0 - (k / 2) * deriv (fun s ↦ u x s) tα| ≤
      (1 / 4 : ℝ) * B * k ^ 2 := by
    have hsub : Set.Ioo 0 (k / 2) ⊆ Set.Icc 0 T_ext := fun s hs ↦
      ⟨hs.1.le, hs.2.le.trans (hkT.trans hkExt.le)⟩
    have hdiff : DifferentiableOn ℝ (fun s ↦ u x s) (Set.Ioo 0 (k / 2)) :=
      ((hg_cd.mono hsub).of_le (by norm_num)).differentiableOn one_ne_zero
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ u x s)
      (deriv (fun s ↦ u x s)) (half_pos hk)
      (hg_cd.continuousOn.mono (Set.Icc_subset_Icc le_rfl (hkT.trans hkExt.le)))
      fun s hs ↦ (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hsub_eq : u x (k / 2) - u x 0 - (k / 2) * deriv (fun s ↦ u x s) tα =
        (k / 2) * (deriv (fun s ↦ u x s) ξ - deriv (fun s ↦ u x s) tα) := by
      rw [hslope]; field_simp [hk.ne']; ring
    have hξ_oo : ξ ∈ Set.Ioo 0 T_ext := ⟨hξ.1, hξ.2.trans (lt_of_le_of_lt hkT hkExt)⟩
    have hd_bd := abs_deriv_sub_le_of_Ioo hg_cd hg_bd hξ_oo htα_oo
    have hgap : |ξ - tα| ≤ k / 2 := abs_le.mpr
      ⟨by rw [htα_eq]; nlinarith [hξ.1], by rw [htα_eq]; nlinarith [hξ.2]⟩
    rw [hsub_eq, abs_mul, abs_of_pos (half_pos hk)]
    exact (mul_le_mul_of_nonneg_left (hd_bd.trans (mul_le_mul_of_nonneg_left hgap hB))
      (half_pos hk).le).trans_eq (by ring)
  have hθ_bd : 0 ≤ thetaWeightInitAlpha k α b ∧
      thetaWeightInitAlpha k α b ≤ (5 / 2 : ℝ) * k ^ (1 - b) / Real.Gamma (2 - b) := by
    rw [thetaWeightInitAlpha_def]
    have h5 := rpow_neg_le_five hαlo hb0 hb1
    refine ⟨by positivity, ?_⟩
    calc k ^ (1 - b) / Real.Gamma (2 - b) * ((1 / 2) * α ^ (-b)) ≤
          k ^ (1 - b) / Real.Gamma (2 - b) * ((1 / 2) * 5) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by norm_num)) (by positivity)
      _ = (5 / 2 : ℝ) * k ^ (1 - b) / Real.Gamma (2 - b) := by ring
  have hti := abs_temporalInterp_sub_le hk.le hα0.le hαhi.le le_rfl
    (by linarith : 0 + k / 2 ≤ T_ext) (hg_cd.of_le (by norm_num))
    fun s hs ↦ hg_bd s hs 2 (by omega)
  simp only [zero_add] at hti; rw [← htα_eq] at hti
  have hBdiv : B / Real.Gamma (2 - b) ≤ B * Real.exp 2 := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hGinv hB
  have hterm2 : |thetaWeightInitAlpha k α b *
      (2 * α * u x (k / 2) + (1 - 2 * α) * u x 0 - u x tα)| ≤
      (5 / 4 : ℝ) * B * Real.exp 2 * (k * k ^ (2 - βbar)) := by
    rw [abs_mul, abs_of_nonneg hθ_bd.1]
    calc thetaWeightInitAlpha k α b *
          |2 * α * u x (k / 2) + (1 - 2 * α) * u x 0 - u x tα| ≤
          ((5 / 2 : ℝ) * k ^ (1 - b) / Real.Gamma (2 - b)) * ((1 / 2 : ℝ) * B * k ^ 2) :=
        mul_le_mul hθ_bd.2 hti (abs_nonneg _) (by positivity)
      _ = (5 / 4 : ℝ) * (B / Real.Gamma (2 - b)) * (k * k ^ (2 - b)) := by
        rw [← mul_rpow_sub_eq hk]; ring
      _ ≤ (5 / 4 : ℝ) * (B * Real.exp 2) * (k * k ^ (2 - βbar)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBdiv (by norm_num))
          (mul_le_mul_of_nonneg_left hkpow hk.le) (by positivity) (by positivity)
      _ = (5 / 4 : ℝ) * B * Real.exp 2 * (k * k ^ (2 - βbar)) := by ring
  have hcap := abs_caputoDeriv_sub_discreteCaputoInitAlpha_le hk hα0 (by linarith)
    (by linarith [hkExt, hα0, hk, (gridNodeHalfT_mem_Icc hT.le hN (Nat.zero_le _)).2])
    hb1 hg_cd hg_bd
  have hterm3 : |(k / 2) * (caputoDeriv b 0 (fun s ↦ u x s) tα -
      discreteCaputoInitAlpha k α b (u x 0) (u x tα))| ≤
      (1 / 2 : ℝ) * B * Real.exp 2 * (k * k ^ (2 - βbar)) := by
    rw [abs_mul, abs_of_pos (half_pos hk)]
    calc (k / 2) * |caputoDeriv b 0 (fun s ↦ u x s) tα -
          discreteCaputoInitAlpha k α b (u x 0) (u x tα)| ≤
          (k / 2) * (B / Real.Gamma (2 - b) * k ^ (2 - b)) :=
        mul_le_mul_of_nonneg_left hcap (half_pos hk).le
      _ = (1 / 2 : ℝ) * (B / Real.Gamma (2 - b)) * (k * k ^ (2 - b)) := by ring
      _ ≤ (1 / 2 : ℝ) * (B * Real.exp 2) * (k * k ^ (2 - βbar)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBdiv (by norm_num))
          (mul_le_mul_of_nonneg_left hkpow hk.le) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * B * Real.exp 2 * (k * k ^ (2 - βbar)) := by ring
  have hsp := abs_temporalInterp_discreteAdvDiffOp_sub_le (M := M) hL hj2 (by omega) hk.le
    hα0.le hαhi.le le_rfl (by linarith : 0 + k / 2 ≤ T_ext) hu
  simp only [zero_add] at hsp; rw [← htα_eq] at hsp
  have hterm4 : |(k / 2) *
      (2 * α * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y (k / 2)))) j +
        (1 - 2 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y 0))) j -
        continuousAdvDiffOp u x tα)| ≤
      (1 / 2 : ℝ) * B * k ^ 3 + (7 / 36 : ℝ) * B * (k * h ^ 4) := by
    rw [abs_mul, abs_of_pos (half_pos hk)]
    exact (mul_le_mul_of_nonneg_left hsp (half_pos hk).le).trans_eq (by ring)
  have htri : |valAt (step0Residual L₀ L T M N α β f u) j| ≤
      (1 / 4 : ℝ) * B * k ^ 2 + (7 / 4 : ℝ) * B * Real.exp 2 * (k * k ^ (2 - βbar)) +
      (1 / 2 : ℝ) * B * k ^ 3 + (7 / 36 : ℝ) * B * (k * h ^ 4) := by
    rw [hr_eq]
    set t1 := u x (k / 2) - u x 0 - (k / 2) * deriv (fun s ↦ u x s) tα
    set t2 := thetaWeightInitAlpha k α b *
      (2 * α * u x (k / 2) + (1 - 2 * α) * u x 0 - u x tα)
    set t3 := (k / 2) * (caputoDeriv b 0 (fun s ↦ u x s) tα -
      discreteCaputoInitAlpha k α b (u x 0) (u x tα))
    set t4 := (k / 2) *
      (2 * α * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y (k / 2)))) j +
        (1 - 2 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y 0))) j -
        continuousAdvDiffOp u x tα)
    have ha := abs_sub (t1 + t2 - t3) t4
    have hb := abs_sub (t1 + t2) t3
    have hc := abs_add_le t1 t2
    linarith [show (5 / 4 : ℝ) * B * Real.exp 2 * (k * k ^ (2 - βbar)) +
      (1 / 2 : ℝ) * B * Real.exp 2 * (k * k ^ (2 - βbar)) =
      (7 / 4 : ℝ) * B * Real.exp 2 * (k * k ^ (2 - βbar)) by ring]
  rw [errorResConst_def]
  exact combine_res_bound hh.le hk.le (by linarith) (le_max_left _ _) (by linarith) (by linarith)
    (by positivity) (le_max_of_le_right (by positivity)) (by positivity) (by positivity) htri

/-- Uniform `L^2` consistency bound on `step1Residual` (`1 ≤ n < N`) for arbitrary space-and-time
variable order `β(x, t) ∈ (0, βbar]` with `βbar < 1`. -/
theorem gridNorm_step1Residual_le {L₀ L T T_ext α βbar B : ℝ} {M N n : ℕ}
    {β f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N) (hn1 : 1 ≤ n) (hnN : n < N)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hβ1 : βbar < 1)
    (hβ : ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, 0 < β x t ∧ β x t ≤ βbar)
    (hk1 : gridStepT T N ≤ 1) (hExt : T + α * gridStepT T N ≤ T_ext)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    gridNorm h (step1Residual L₀ L T M N α β f u n) ≤
      Real.sqrt (L - L₀) * errorResConst T_ext B *
        (k * (k + k ^ (2 - βbar) + k ^ 2 + h ^ 4)) := by
  refine gridNorm_residual_le_of_pointwise hL hT hM hN hαlo hExt hu.nonneg ?_
  intro h k hh hk hα0 hkExt hB hcc j hj2 hjM
  have hj_le : j ≤ M := by omega
  have hx := gridNodeX_mem_Ioo hL (by omega) (by omega : j < M)
  have hx_cc := gridNodeX_mem_Icc hL.le (by omega) hj_le
  set x := gridNodeX L₀ h j
  set t₀ := gridNodeHalfT k (2 * n)
  set tα := gridNodeTShift k α (2 * n)
  have ht₀_pos : 0 < t₀ := by
    dsimp [t₀]; rw [gridNodeHalfT_def]; positivity
  have ht₁_eq : t₀ + k / 2 = gridNodeHalfT k (2 * n + 1) := (gridNodeHalfT_succ k (2 * n)).symm
  have ht₁_le_T : t₀ + k / 2 ≤ T := by
    rw [ht₁_eq]; exact (gridNodeHalfT_mem_Icc hT.le hN (by omega : 2 * n + 1 ≤ 2 * N)).2
  have ht₀_oo : t₀ ∈ Set.Ioo 0 T_ext := ⟨ht₀_pos, by linarith⟩
  have htα_eq : tα = t₀ + α * k := gridNodeTShift_eq_add k α (2 * n)
  have htα_oc : tα ∈ Set.Ioc 0 T_ext :=
    gridNodeTShift_mem_Ioc hT hN hα0 (by omega : 2 * n ≤ 2 * N) hExt
  have htα_oo : tα ∈ Set.Ioo 0 T_ext := ⟨htα_oc.1, by rw [htα_eq]; linarith⟩
  set b := β x tα
  obtain ⟨hb0, hble⟩ := hβ x hx_cc tα (Set.Ioc_subset_Icc_self htα_oc)
  have hb1 : b < 1 := lt_of_le_of_lt hble hβ1
  have hpde := (hsol.pde_eq hx htα_oc).2.2
  have hg_cd := hu.temporal_contDiffOn hx_cc
  have hg_bd : ∀ t ∈ Set.Icc 0 T_ext, ∀ s ≤ 3, |iteratedDeriv s (fun s' ↦ u x s') t| ≤ B :=
    fun t ht s hs ↦ hu.abs_temporal_le hx_cc ht hs
  have hr_eq : valAt (step1Residual L₀ L T M N α β f u n) j =
      (u x (t₀ + k / 2) - u x t₀ - (k / 2) * deriv (fun s ↦ u x s) t₀) -
      (k / 2) * (deriv (fun s ↦ u x s) tα - deriv (fun s ↦ u x s) t₀) -
      (k / 2) * (caputoDeriv b 0 (fun s ↦ u x s) (gridNodeTShift k α (2 * (n - 1) + 2)) -
        discreteCaputoFull k α b (fun m ↦ u x (gridNodeHalfT k m)) (n - 1)) -
      (k / 2) * (2 * α * valAt (discreteAdvDiffOp h
          (sampleGrid L₀ h M (fun y ↦ u y (t₀ + k / 2)))) j +
        (1 - 2 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t₀))) j -
        continuousAdvDiffOp u x tα) := by
    have hidx : 2 * (n - 1) + 2 = 2 * n := by omega
    have hu_eq : (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) =
        fun m ↦ u x (gridNodeHalfT k m) := funext fun m ↦ valAt_exactGrid u hj_le
    rw [valAt_of_le _ hj_le, step1Residual_apply]
    change valAt (exactGrid L₀ L T M N u (2 * n + 1)) j -
        α * k * valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u (2 * n + 1))) j -
        (valAt (exactGrid L₀ L T M N u (2 * n)) j -
          (k / 2) * discreteCaputoFull k α b
            (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) (n - 1) +
          (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u (2 * n))) j +
          (k / 2) * f x tα) = _
    rw [valAt_exactGrid u hj_le, valAt_exactGrid u hj_le, hu_eq, exactGrid_def, exactGrid_def]
    simp_rw [gridNodeHalfT_succ _ (2 * n)]
    rw [hidx, hpde]
    dsimp only [t₀, tα]; ring
  have hfe := abs_forwardEulerHalfStep_sub_le hk.le ht₀_oo (ht₁_le_T.trans hkExt.le)
    (hg_cd.of_le (by norm_num)) fun s hs ↦ hg_bd s hs 2 (by omega)
  have hshift : |(k / 2) * (deriv (fun s ↦ u x s) tα - deriv (fun s ↦ u x s) t₀)| ≤
      (1 / 4 : ℝ) * B * k ^ 2 := by
    rw [abs_mul, abs_of_pos (half_pos hk)]
    have hgap : |tα - t₀| ≤ k / 2 := by
      rw [htα_eq, add_sub_cancel_left, abs_of_pos (mul_pos hα0 hk)]
      nlinarith
    have hd := (abs_deriv_sub_le_of_Ioo hg_cd hg_bd htα_oo ht₀_oo).trans
      (mul_le_mul_of_nonneg_left hgap hB)
    exact (mul_le_mul_of_nonneg_left hd (half_pos hk).le).trans_eq (by ring)
  have hcap := (abs_caputoDeriv_sub_discreteCaputoFull_le hk hα0 hαhi
    (gridNodeTShift_mem_Ioc hT hN hα0 (by omega : 2 * (n - 1) + 2 ≤ 2 * N) hExt).2
    hb0 hb1 hg_cd hg_bd).trans
    (mul_le_mul (caputoConsistencyConst_le_unif hB hb0 hb1)
      (Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith : 2 - βbar ≤ 2 - b))
      (Real.rpow_nonneg hk.le _) hcc)
  have hterm3 : |(k / 2) * (caputoDeriv b 0 (fun s ↦ u x s)
      (gridNodeTShift k α (2 * (n - 1) + 2)) -
      discreteCaputoFull k α b (fun m ↦ u x (gridNodeHalfT k m)) (n - 1))| ≤
      (1 / 2 : ℝ) * caputoConsistencyConstUnif T_ext B * (k * k ^ (2 - βbar)) := by
    rw [abs_mul, abs_of_pos (half_pos hk)]
    exact (mul_le_mul_of_nonneg_left hcap (half_pos hk).le).trans_eq (by ring)
  have hsp := abs_temporalInterp_discreteAdvDiffOp_sub_le (M := M) hL hj2 (by omega) hk.le
    hα0.le hαhi.le ht₀_pos.le (ht₁_le_T.trans hkExt.le) hu
  rw [← htα_eq] at hsp
  have hterm4 : |(k / 2) * (2 * α * valAt (discreteAdvDiffOp h
        (sampleGrid L₀ h M (fun y ↦ u y (t₀ + k / 2)))) j +
      (1 - 2 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t₀))) j -
      continuousAdvDiffOp u x tα)| ≤
      (1 / 2 : ℝ) * B * k ^ 3 + (7 / 36 : ℝ) * B * (k * h ^ 4) := by
    rw [abs_mul, abs_of_pos (half_pos hk)]
    exact (mul_le_mul_of_nonneg_left hsp (half_pos hk).le).trans_eq (by ring)
  have htri : |valAt (step1Residual L₀ L T M N α β f u n) j| ≤
      (1 / 2 : ℝ) * B * k ^ 2 + (1 / 2 : ℝ) * caputoConsistencyConstUnif T_ext B *
        (k * k ^ (2 - βbar)) +
      (1 / 2 : ℝ) * B * k ^ 3 + (7 / 36 : ℝ) * B * (k * h ^ 4) := by
    rw [hr_eq]
    set t1 := u x (t₀ + k / 2) - u x t₀ - (k / 2) * deriv (fun s ↦ u x s) t₀
    set t2 := (k / 2) * (deriv (fun s ↦ u x s) tα - deriv (fun s ↦ u x s) t₀)
    set t3 := (k / 2) * (caputoDeriv b 0 (fun s ↦ u x s)
      (gridNodeTShift k α (2 * (n - 1) + 2)) -
      discreteCaputoFull k α b (fun m ↦ u x (gridNodeHalfT k m)) (n - 1))
    set t4 := (k / 2) * (2 * α * valAt (discreteAdvDiffOp h
        (sampleGrid L₀ h M (fun y ↦ u y (t₀ + k / 2)))) j +
      (1 - 2 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t₀))) j -
      continuousAdvDiffOp u x tα)
    have ha := abs_sub (t1 - t2 - t3) t4
    have hb := abs_sub (t1 - t2) t3
    have hc := abs_sub t1 t2
    linarith
  rw [errorResConst_def]
  exact combine_res_bound hh.le hk.le le_rfl (le_max_right _ _) (by linarith) (by linarith)
    (by positivity) (le_max_of_le_right (by positivity)) (by positivity) (by positivity) htri

/-- Uniform `L^2` consistency bound on `step2Residual` (`n < N`) for arbitrary space-and-time
variable order `β(x, t) ∈ (0, βbar]` with `βbar < 1`. -/
theorem gridNorm_step2Residual_le {L₀ L T T_ext α βbar B : ℝ} {M N n : ℕ}
    {β f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N) (hnN : n < N)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hβ1 : βbar < 1)
    (hβ : ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, 0 < β x t ∧ β x t ≤ βbar)
    (hk1 : gridStepT T N ≤ 1) (hExt : T + α * gridStepT T N < T_ext)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    gridNorm h (step2Residual L₀ L T M N α β f u n) ≤
      Real.sqrt (L - L₀) * errorResConst T_ext B *
        (k * (k + k ^ (2 - βbar) + k ^ 2 + h ^ 4)) := by
  refine gridNorm_residual_le_of_pointwise hL hT hM hN hαlo hExt.le hu.nonneg ?_
  intro h k hh hk hα0 hkExt hB hcc j hj2 hjM
  have hExt_le : T + α * gridStepT T N ≤ T_ext := hExt.le
  have hj_le : j ≤ M := by omega
  have hx := gridNodeX_mem_Ioo hL (by omega) (by omega : j < M)
  have hx_cc := gridNodeX_mem_Icc hL.le (by omega) hj_le
  set x := gridNodeX L₀ h j
  set t₀ := gridNodeHalfT k (2 * n + 1)
  set tα₁ := gridNodeTShift k α (2 * n + 1)
  set tα₂ := gridNodeTShift k α (2 * n + 2)
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; rw [gridNodeHalfT_def]; positivity
  have ht₁_eq : t₀ + k / 2 = gridNodeHalfT k (2 * n + 2) := (gridNodeHalfT_succ k (2 * n + 1)).symm
  have ht₁_le_T : t₀ + k / 2 ≤ T := by
    rw [ht₁_eq]; exact (gridNodeHalfT_mem_Icc hT.le hN (by omega : 2 * n + 2 ≤ 2 * N)).2
  have ht₀_oo : t₀ ∈ Set.Ioo 0 T_ext := ⟨ht₀_pos, by linarith⟩
  have ht₁_oo : t₀ + k / 2 ∈ Set.Ioo 0 T_ext := ⟨by linarith, lt_of_le_of_lt ht₁_le_T hkExt⟩
  have htα₁_eq : tα₁ = t₀ + α * k := gridNodeTShift_eq_add k α (2 * n + 1)
  have htα₂_eq : tα₂ = t₀ + (1 / 2 + α) * k := by
    dsimp [tα₂, t₀]; rw [gridNodeTShift_def, gridNodeHalfT_def]; push_cast; ring
  have htα₂_eq' : tα₂ = (t₀ + k / 2) + α * k := by linarith [htα₂_eq]
  have htα₁_oc : tα₁ ∈ Set.Ioc 0 T_ext :=
    gridNodeTShift_mem_Ioc hT hN hα0 (by omega : 2 * n + 1 ≤ 2 * N) hExt_le
  have htα₂_oc : tα₂ ∈ Set.Ioc 0 T_ext :=
    gridNodeTShift_mem_Ioc hT hN hα0 (by omega : 2 * n + 2 ≤ 2 * N) hExt_le
  have htα₁_oo : tα₁ ∈ Set.Ioo 0 T_ext := ⟨htα₁_oc.1, by rw [htα₁_eq]; linarith⟩
  have htα₂_oo : tα₂ ∈ Set.Ioo 0 T_ext := ⟨htα₂_oc.1, by
    rw [htα₂_eq']
    have hT2 : t₀ + k / 2 ≤ T := ht₁_le_T
    change t₀ + k / 2 + α * k < T_ext
    linarith⟩
  have htα₂_le : t₀ + (1 / 2 + α) * k ≤ T_ext := by rw [← htα₂_eq]; exact htα₂_oc.2
  set b₁ := β x tα₁
  set b₂ := β x tα₂
  obtain ⟨hb₁0, hb₁le⟩ := hβ x hx_cc tα₁ (Set.Ioc_subset_Icc_self htα₁_oc)
  obtain ⟨hb₂0, hb₂le⟩ := hβ x hx_cc tα₂ (Set.Ioc_subset_Icc_self htα₂_oc)
  have hb₁1 : b₁ < 1 := lt_of_le_of_lt hb₁le hβ1
  have hb₂1 : b₂ < 1 := lt_of_le_of_lt hb₂le hβ1
  have hpde1 := (hsol.pde_eq hx htα₁_oc).2.2
  have hpde2 := (hsol.pde_eq hx htα₂_oc).2.2
  have hg_cd := hu.temporal_contDiffOn hx_cc
  have hg_bd : ∀ t ∈ Set.Icc 0 T_ext, ∀ s ≤ 3, |iteratedDeriv s (fun s' ↦ u x s') t| ≤ B :=
    fun t ht s hs ↦ hu.abs_temporal_le hx_cc ht hs
  have hr_eq : valAt (step2Residual L₀ L T M N α β f u n) j =
      (u x (t₀ + k / 2) - u x t₀ -
        (k / 4) * (deriv (fun s ↦ u x s) (t₀ + k / 2) + deriv (fun s ↦ u x s) t₀)) -
      (k / 4) * (deriv (fun s ↦ u x s) tα₂ - deriv (fun s ↦ u x s) (t₀ + k / 2)) -
      (k / 4) * (deriv (fun s ↦ u x s) tα₁ - deriv (fun s ↦ u x s) t₀) -
      (k / 4) * (caputoDeriv b₂ 0 (fun s ↦ u x s) tα₂ -
        discreteCaputoFull k α b₂ (fun m ↦ u x (gridNodeHalfT k m)) n) -
      (k / 4) * (caputoDeriv b₁ 0 (fun s ↦ u x s) tα₁ -
        discreteCaputoHalfRepaired k α b₁ (fun m ↦ u x (gridNodeHalfT k m)) n) -
      (k / 4) * ((1 + 4 * α) * valAt (discreteAdvDiffOp h
          (sampleGrid L₀ h M (fun y ↦ u y (t₀ + k / 2)))) j +
        (1 - 4 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t₀))) j -
        (continuousAdvDiffOp u x tα₂ + continuousAdvDiffOp u x tα₁)) := by
    have hu_eq : (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) =
        fun m ↦ u x (gridNodeHalfT k m) := funext fun m ↦ valAt_exactGrid u hj_le
    rw [valAt_of_le _ hj_le, step2Residual_apply]
    change valAt (exactGrid L₀ L T M N u (2 * n + 2)) j -
        ((1 + 4 * α) / 4) * k *
          valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u (2 * n + 2))) j +
        (k / 4) * (discreteCaputoFull k α b₂ (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) n +
          discreteCaputoHalfRepaired k α b₁
            (fun m ↦ valAt (exactGrid L₀ L T M N u m) j) n) -
        (valAt (exactGrid L₀ L T M N u (2 * n + 1)) j +
          ((1 - 4 * α) / 4) * k *
            valAt (discreteAdvDiffOp h (exactGrid L₀ L T M N u (2 * n + 1))) j +
          (k / 4) * (f x tα₂ + f x tα₁)) = _
    rw [valAt_exactGrid u hj_le, valAt_exactGrid u hj_le, hu_eq, exactGrid_def, exactGrid_def]
    simp_rw [gridNodeHalfT_succ _ (2 * n + 1)]
    rw [hpde1, hpde2]
    dsimp only [t₀, tα₁, tα₂]; ring
  have hcn := abs_crankNicolsonHalfStep_sub_le hk.le ht₀_oo ht₁_oo hg_cd
    (fun s hs ↦ hg_bd s hs 3 le_rfl)
  have hsh2 : |(k / 4) * (deriv (fun s ↦ u x s) tα₂ - deriv (fun s ↦ u x s) (t₀ + k / 2))| ≤
      (1 / 8 : ℝ) * B * k ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < k / 4)]
    have hgap : |tα₂ - (t₀ + k / 2)| ≤ k / 2 := by
      rw [htα₂_eq', add_sub_cancel_left, abs_of_pos (mul_pos hα0 hk)]; nlinarith
    exact (mul_le_mul_of_nonneg_left ((abs_deriv_sub_le_of_Ioo hg_cd hg_bd htα₂_oo ht₁_oo).trans
      (mul_le_mul_of_nonneg_left hgap hB)) (by positivity)).trans_eq (by ring)
  have hsh1 : |(k / 4) * (deriv (fun s ↦ u x s) tα₁ - deriv (fun s ↦ u x s) t₀)| ≤
      (1 / 8 : ℝ) * B * k ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < k / 4)]
    have hgap : |tα₁ - t₀| ≤ k / 2 := by
      rw [htα₁_eq, add_sub_cancel_left, abs_of_pos (mul_pos hα0 hk)]; nlinarith
    exact (mul_le_mul_of_nonneg_left ((abs_deriv_sub_le_of_Ioo hg_cd hg_bd htα₁_oo ht₀_oo).trans
      (mul_le_mul_of_nonneg_left hgap hB)) (by positivity)).trans_eq (by ring)
  have hkT : k ≤ T_ext := by
    have := (gridNodeHalfT_mem_Icc hT.le hN (by omega : 2 ≤ 2 * N)).2
    have hk_eq : gridNodeHalfT k 2 = k := by rw [gridNodeHalfT_def]; norm_num
    linarith
  have hcap_f := (abs_caputoDeriv_sub_discreteCaputoFull_le hk hα0 hαhi htα₂_oc.2
    hb₂0 hb₂1 hg_cd hg_bd).trans
    (mul_le_mul (caputoConsistencyConst_le_unif hB hb₂0 hb₂1)
      (Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith : 2 - βbar ≤ 2 - b₂))
      (Real.rpow_nonneg hk.le _) hcc)
  have hcap_h := (abs_caputoDeriv_sub_discreteCaputoHalfRepaired_le hk hkT hα0 hαhi htα₁_oc.2
    hb₁0 hb₁1 hg_cd hg_bd).trans
    (mul_le_mul (caputoConsistencyConst_le_unif hB hb₁0 hb₁1)
      (Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith : 2 - βbar ≤ 2 - b₁))
      (Real.rpow_nonneg hk.le _) hcc)
  have hsp := abs_temporalSum_discreteAdvDiffOp_sub_le (M := M) hL hj2 (by omega) hk.le
    hα0.le hαhi.le ht₀_pos.le htα₂_le hu
  rw [← htα₂_eq, ← htα₁_eq] at hsp
  have hterm6 : |(k / 4) * ((1 + 4 * α) * valAt (discreteAdvDiffOp h
        (sampleGrid L₀ h M (fun y ↦ u y (t₀ + k / 2)))) j +
      (1 - 4 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t₀))) j -
      (continuousAdvDiffOp u x tα₂ + continuousAdvDiffOp u x tα₁))| ≤
      (5 / 4 : ℝ) * B * k ^ 3 + (7 / 18 : ℝ) * B * (k * h ^ 4) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < k / 4)]
    exact (mul_le_mul_of_nonneg_left hsp (by positivity : 0 ≤ k / 4)).trans_eq (by ring)
  have hterm4 : |(k / 4) * (caputoDeriv b₂ 0 (fun s ↦ u x s) tα₂ -
      discreteCaputoFull k α b₂ (fun m ↦ u x (gridNodeHalfT k m)) n)| ≤
      (1 / 4 : ℝ) * caputoConsistencyConstUnif T_ext B * (k * k ^ (2 - βbar)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < k / 4)]
    exact (mul_le_mul_of_nonneg_left hcap_f (by positivity : 0 ≤ k / 4)).trans_eq (by ring)
  have hterm5 : |(k / 4) * (caputoDeriv b₁ 0 (fun s ↦ u x s) tα₁ -
      discreteCaputoHalfRepaired k α b₁ (fun m ↦ u x (gridNodeHalfT k m)) n)| ≤
      (1 / 4 : ℝ) * caputoConsistencyConstUnif T_ext B * (k * k ^ (2 - βbar)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < k / 4)]
    exact (mul_le_mul_of_nonneg_left hcap_h (by positivity : 0 ≤ k / 4)).trans_eq (by ring)
  have htri : |valAt (step2Residual L₀ L T M N α β f u n) j| ≤
      (1 / 4 : ℝ) * B * k ^ 2 + (1 / 2 : ℝ) * caputoConsistencyConstUnif T_ext B *
        (k * k ^ (2 - βbar)) +
      (83 / 64 : ℝ) * B * k ^ 3 + (7 / 18 : ℝ) * B * (k * h ^ 4) := by
    rw [hr_eq]
    set t1 := u x (t₀ + k / 2) - u x t₀ -
      (k / 4) * (deriv (fun s ↦ u x s) (t₀ + k / 2) + deriv (fun s ↦ u x s) t₀)
    set t2 := (k / 4) * (deriv (fun s ↦ u x s) tα₂ - deriv (fun s ↦ u x s) (t₀ + k / 2))
    set t3 := (k / 4) * (deriv (fun s ↦ u x s) tα₁ - deriv (fun s ↦ u x s) t₀)
    set t4 := (k / 4) * (caputoDeriv b₂ 0 (fun s ↦ u x s) tα₂ -
      discreteCaputoFull k α b₂ (fun m ↦ u x (gridNodeHalfT k m)) n)
    set t5 := (k / 4) * (caputoDeriv b₁ 0 (fun s ↦ u x s) tα₁ -
      discreteCaputoHalfRepaired k α b₁ (fun m ↦ u x (gridNodeHalfT k m)) n)
    set t6 := (k / 4) * ((1 + 4 * α) * valAt (discreteAdvDiffOp h
        (sampleGrid L₀ h M (fun y ↦ u y (t₀ + k / 2)))) j +
      (1 - 4 * α) * valAt (discreteAdvDiffOp h (sampleGrid L₀ h M (fun y ↦ u y t₀))) j -
      (continuousAdvDiffOp u x tα₂ + continuousAdvDiffOp u x tα₁))
    have h1 := abs_sub (t1 - t2 - t3 - t4 - t5) t6
    have h2 := abs_sub (t1 - t2 - t3 - t4) t5
    have h3 := abs_sub (t1 - t2 - t3) t4
    have h4 := abs_sub (t1 - t2) t3
    have h5 := abs_sub t1 t2
    linarith
  rw [errorResConst_def]
  exact combine_res_bound hh.le hk.le (by linarith) (le_max_right _ _) le_rfl le_rfl
    (by positivity) (le_max_of_le_right (by positivity)) (by positivity) (by positivity) htri

end ResidualBounds

end

end Papers.arxiv_2205_05077
