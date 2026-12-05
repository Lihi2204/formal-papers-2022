module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12158.DDP
public import Papers.arxiv_2202_12158.DDPBackwardPass
public import Papers.arxiv_2202_12158.DoubleIntegrator
public import Papers.arxiv_2202_12158.LowThrust

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DDP Benchmark Instantiations: Double Integrator and Low-Thrust Earth–Mars

This module instantiates the DDP / Riccati backward pass and Bellman value bounds on the two
numerical trajectory optimization benchmarks of Ozaki, Campagnola, and Funase
(`arXiv:2202.12158v1`):

1. **Section 4 Double Integrator**: closed-form DDP control Hessian `doubleIntegLqrQuu`,
   feedback gain `doubleIntegLqrGain_eq`, Riccati update `doubleIntegUpdatedVxx_eq`,
   Schur-complement positive-semidefiniteness preservation `posSemidef_doubleIntegUpdatedVxx`,
   Table 1 evaluations, and optimal Bellman value bounds `doubleInteg_bellmanValue_bounds`.
2. **Section 5 Low-Thrust Earth–Mars Transfer**: exact gradient `lowThrustStageGrad` and Hessian
   `lowThrustStageHessian` of the mass-leak regularized stage cost `√(‖u‖² + ε)`, Fréchet
   differentiability `hasFDerivAt_lowThrustStageGrad`, global strict positive definiteness
   `posDef_lowThrustStageHessian`, non-singularity of the DDP control Hessian
   `lowThrustControlHessian_posDef`, and Bellman value bounds `lowThrust_bellmanValue_bounds`.

## Source correspondence

Anchored to `arXiv:2202.12158v1`:
- `contents/4_num_example_double_integ.tex` (, Eq. (40),
  ).
- `contents/5_num_example_low_thrust.tex` (, Eq. (43),
  ).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

open Matrix PaperLib

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

/-! ### Section 4: Concrete Benchmark Bridges (Double Integrator and Low-Thrust) -/

section DoubleIntegratorDDP

/-- Single-channel control Hessian `1 + (doubleIntegB b)ᵀ * (cf • 1) * doubleIntegB b` for the
one-dimensional double integrator with terminal scalar weight `cf`. -/
def doubleIntegLqrQuu (b cf : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 : Matrix (Fin 1) (Fin 1) ℝ) +
    (doubleIntegB b)ᵀ * (cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * doubleIntegB b

/-- Definitional formula for `doubleIntegLqrQuu`. -/
theorem doubleIntegLqrQuu_def (b cf : ℝ) :
    doubleIntegLqrQuu b cf =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        (doubleIntegB b)ᵀ * (cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * doubleIntegB b :=
  rfl

/-- Closed-form scalar-multiple evaluation `doubleIntegLqrQuu b cf = (1 + b ^ 2 * cf) • 1`. -/
theorem doubleIntegLqrQuu_eq_smul (b cf : ℝ) :
    doubleIntegLqrQuu b cf = (1 + b ^ 2 * cf) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [doubleIntegLqrQuu_def, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, mul_one, Matrix.mul_apply, Matrix.transpose_apply, doubleIntegB_apply,
    Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]
  ring

/-- Entrywise evaluation of `doubleIntegLqrQuu`. -/
@[simp, grind =]
lemma doubleIntegLqrQuu_apply (b cf : ℝ) (i j : Fin 1) :
    doubleIntegLqrQuu b cf i j = 1 + b ^ 2 * cf := by
  rw [doubleIntegLqrQuu_eq_smul]
  fin_cases i
  fin_cases j
  simp

/-- Identification of `doubleIntegLqrQuu b cf` with `Matrix.lqrControlHessian`. -/
theorem doubleIntegLqrQuu_eq_lqrControlHessian (b cf : ℝ) :
    doubleIntegLqrQuu b cf =
      Matrix.lqrControlHessian (doubleIntegB b) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  (Matrix.lqrControlHessian_def _ _ _).symm

/-- For every `cf ≥ 0`, `doubleIntegLqrQuu b cf` is strictly positive definite. -/
theorem posDef_doubleIntegLqrQuu (b : ℝ) {cf : ℝ} (hcf : 0 ≤ cf) :
    (doubleIntegLqrQuu b cf).PosDef := by
  rw [doubleIntegLqrQuu_eq_lqrControlHessian]
  exact Matrix.posDef_lqrControlHessian (doubleIntegB b) Matrix.PosDef.one
    (Matrix.PosSemidef.one.smul hcf)

private lemma inv_doubleIntegLqrQuu_eq (b cf : ℝ) :
    (doubleIntegLqrQuu b cf)⁻¹ = (1 + b ^ 2 * cf)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [doubleIntegLqrQuu_eq_smul]
  by_cases hden : 1 + b ^ 2 * cf = 0
  · simp [hden]
  · refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ hden]

/-- Closed-form DDP feedback gain (and negative LQR Kalman gain) for the one-dimensional double
integrator with terminal weight `cf • 1`: `[0, -b * cf / (1 + b^2 * cf)]`. -/
theorem doubleIntegLqrGain_eq (Δt b cf : ℝ) :
    ddpFeedbackGain
        ((doubleIntegA Δt)ᵀ * (cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * doubleIntegB b)
        (doubleIntegLqrQuu b cf) =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 1 then -(b * cf / (1 + b ^ 2 * cf)) else 0 := by
  have hVxx : (cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm :=
    (Matrix.isSymm_one.smul cf)
  rw [doubleIntegLqrQuu_def, ddpFeedbackGain_lqr_eq (doubleIntegA Δt) (doubleIntegB b) 1 hVxx,
    Matrix.lqrGain_def, ← doubleIntegLqrQuu_eq_lqrControlHessian, inv_doubleIntegLqrQuu_eq]
  ext i j
  fin_cases i
  fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv];
    ring

/-- Closed-form DDP / Riccati value-Hessian update for the double integrator with state weight
`q • 1`, control weight `1`, and terminal weight `cf • 1` (`1 + b^2 * cf ≠ 0`). -/
theorem doubleIntegUpdatedVxx_eq {Δt b q cf : ℝ} (hden : 1 + b ^ 2 * cf ≠ 0) :
    ddpUpdatedVxx
        (q • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (doubleIntegA Δt)ᵀ * (cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * doubleIntegA Δt)
        ((doubleIntegA Δt)ᵀ * (cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * doubleIntegB b)
        (doubleIntegLqrQuu b cf) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then q + cf
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then cf * Δt
        else q + cf * Δt ^ 2 + cf / (1 + b ^ 2 * cf) := by
  have hden' : 1 + cf * b ^ 2 ≠ 0 := by rwa [mul_comm]
  rw [ddpUpdatedVxx_def, inv_doubleIntegLqrQuu_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two];
    field_simp [hden, hden'];
    ring

/-- Schur-complement preservation of positive semidefiniteness for the double integrator DDP
backward update whenever `q ≥ 0` and `cf ≥ 0`. -/
theorem posSemidef_doubleIntegUpdatedVxx (Δt b : ℝ) {q cf : ℝ} (hq : 0 ≤ q) (hcf : 0 ≤ cf) :
    (ddpUpdatedVxx
        (q • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (doubleIntegA Δt)ᵀ * (cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * doubleIntegA Δt)
        ((doubleIntegA Δt)ᵀ * (cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * doubleIntegB b)
        (doubleIntegLqrQuu b cf)).PosSemidef := by
  refine ddpUpdatedVxx_posSemidef (posDef_doubleIntegLqrQuu b hcf) ?_
  rw [doubleIntegLqrQuu_def]
  exact posSemidef_fromBlocks_lqr (doubleIntegA Δt) (doubleIntegB b)
    (Matrix.PosSemidef.one.smul hq) Matrix.PosSemidef.one (Matrix.PosSemidef.one.smul hcf)

/-- At the Table 1 double integrator parameters (`b = 1 / 4`, `cf = 10000`), the single-step DDP
control Hessian equals `626 • 1` and is strictly positive definite. -/
theorem doubleIntegLqrQuu_table1_eq :
    doubleIntegLqrQuu doubleIntegAccel doubleIntegFinalWeight =
        (626 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (doubleIntegLqrQuu doubleIntegAccel doubleIntegFinalWeight).PosDef := by
  refine ⟨?_, posDef_doubleIntegLqrQuu doubleIntegAccel (by norm_num [doubleIntegFinalWeight_def])⟩
  rw [doubleIntegLqrQuu_eq_smul, doubleIntegAccel_def, doubleIntegFinalWeight_def]
  norm_num

/-- At the Table 1 double integrator parameters (`Δt = 3 / 20`, `b = 1 / 4`, `cf = 10000`), the
one-step DDP feedback gain equals `[0, -1250 / 313]`. -/
theorem doubleIntegFeedbackGain_table1_apply :
    ddpFeedbackGain
          ((doubleIntegA doubleIntegDt)ᵀ *
            (doubleIntegFinalWeight • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            doubleIntegB doubleIntegAccel)
          (doubleIntegLqrQuu doubleIntegAccel doubleIntegFinalWeight) 0 0 = 0 ∧
      ddpFeedbackGain
          ((doubleIntegA doubleIntegDt)ᵀ *
            (doubleIntegFinalWeight • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            doubleIntegB doubleIntegAccel)
          (doubleIntegLqrQuu doubleIntegAccel doubleIntegFinalWeight) 0 1 = -(1250 / 313) := by
  rw [doubleIntegLqrGain_eq]
  simp only [Matrix.of_apply, doubleIntegAccel_def, doubleIntegFinalWeight_def]
  norm_num

/-- Zero-noise deterministic Bellman cost-to-go for the Table 1 double integrator equals
`doubleIntegTotalCost`. -/
theorem doubleIntegBellmanTailCost_zero_eq_doubleIntegTotalCost (u : ℕ → ℝ) :
    bellmanTailCost doubleIntegHorizon
        (fun _ x v ↦ doubleIntegStep doubleIntegDt doubleIntegAccel x v 0)
        (fun _ _ v ↦ doubleIntegStageCost v)
        (doubleIntegTerminalCost doubleIntegFinalWeight doubleIntegFinalState)
        0 doubleIntegInitState u =
      doubleIntegTotalCost doubleIntegHorizon doubleIntegFinalWeight doubleIntegFinalState u
        (doubleIntegRollout doubleIntegDt doubleIntegAccel doubleIntegInitState u 0
          doubleIntegHorizon) := by
  rw [bellmanTailCost_zero, doubleIntegTotalCost_def, doubleIntegRollout_def]
  rfl

/-- **Table 1 Double Integrator Bellman value bounds**: for the deterministic `81%`-duty-cycle
benchmark (`|u| ≤ 81 / 100`), the optimal Bellman value `V_0(x̄_0)` is nonnegative and bounded above
by `3159 / 100` (via `exists_doubleInteg_feasible_bangCoastBang`). -/
theorem doubleInteg_bellmanValue_bounds :
    let F : ℕ → (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) :=
      fun _ x v ↦ doubleIntegStep doubleIntegDt doubleIntegAccel x v 0
    let L : ℕ → (Fin 2 → ℝ) → ℝ → ℝ := fun _ _ v ↦ doubleIntegStageCost v
    let Φ : (Fin 2 → ℝ) → ℝ :=
      doubleIntegTerminalCost doubleIntegFinalWeight doubleIntegFinalState
    let Uad : ℕ → Set ℝ := fun _ ↦ Set.Icc (-(81 / 100 : ℝ)) (81 / 100)
    0 ≤ bellmanValue doubleIntegHorizon F L Φ 0 doubleIntegInitState Uad ∧
      bellmanValue doubleIntegHorizon F L Φ 0 doubleIntegInitState Uad ≤ 3159 / 100 := by
  intro F L Φ Uad
  have hUad : ∀ t < doubleIntegHorizon, (Uad t).Nonempty := fun _ _ ↦
    ⟨0, by simp [Uad]; norm_num⟩
  have hL : ∀ t < doubleIntegHorizon, ∀ x : Fin 2 → ℝ, ∀ v ∈ Uad t, (0 : ℝ) ≤ L t x v :=
    fun _ _ _ v _ ↦ doubleIntegStageCost_nonneg v
  have hΦ : ∀ z : Fin 2 → ℝ, (0 : ℝ) ≤ Φ z := fun z ↦
    doubleIntegTerminalCost_nonneg (by norm_num [doubleIntegFinalWeight_def])
      doubleIntegFinalState z
  refine ⟨?_, ?_⟩
  · have hlb := bellmanValue_lower_bound (F := F) hUad hL hΦ 0 (Nat.zero_le _) doubleIntegInitState
    simpa using hlb
  · obtain ⟨u, hu_bd, _, hreach⟩ := exists_doubleInteg_feasible_bangCoastBang
    have hu_adm : ∀ t, 0 ≤ t → t < doubleIntegHorizon → u t ∈ Uad t := fun t _ ht ↦
      abs_le.mp (hu_bd t ht)
    have hle := bellmanValue_le_bellmanTailCost (F := F) hUad hL hΦ (Nat.zero_le _)
      doubleIntegInitState hu_adm
    have hcost_eq : bellmanTailCost doubleIntegHorizon F L Φ 0 doubleIntegInitState u =
        ∑ k ∈ Finset.range doubleIntegHorizon, |u k| := by
      rw [doubleIntegBellmanTailCost_zero_eq_doubleIntegTotalCost u, hreach,
        doubleIntegTotalCost_of_eq_target]
    have hsum_le : ∑ k ∈ Finset.range doubleIntegHorizon, |u k| ≤ 3159 / 100 := by
      have hbd_sum : ∑ k ∈ Finset.range doubleIntegHorizon, |u k| ≤
          ∑ _k ∈ Finset.range doubleIntegHorizon, (81 / 100 : ℝ) :=
        Finset.sum_le_sum fun k hk ↦ hu_bd k (Finset.mem_range.mp hk)
      refine hbd_sum.trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, doubleIntegHorizon_def]
      norm_num
    exact hle.trans (hcost_eq ▸ hsum_le)

end DoubleIntegratorDDP

/-! ### Section 5: Low-Thrust Mass-Leak Regularization and Bellman Value Bounds -/

section LowThrustDDP

/-- Gradient vector field `∇ℓ_ε(u) = (lowThrustStageCost ε u)⁻¹ • u` of the mass-leak
regularized low-thrust stage cost `√(‖u‖² + ε)`. -/
noncomputable def lowThrustStageGrad (ε : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (lowThrustStageCost ε u)⁻¹ • u

/-- Definitional formula for `lowThrustStageGrad`. -/
theorem lowThrustStageGrad_def (ε : ℝ) (u : Fin 2 → ℝ) :
    lowThrustStageGrad ε u = (lowThrustStageCost ε u)⁻¹ • u :=
  rfl

/-- Coordinatewise evaluation of `lowThrustStageGrad`. -/
@[simp, grind =]
lemma lowThrustStageGrad_apply (ε : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    lowThrustStageGrad ε u i = (lowThrustStageCost ε u)⁻¹ * u i :=
  rfl

/-- Exact Hessian matrix of the mass-leak regularized low-thrust stage cost `√(‖u‖² + ε)`:
`H_ε(u) = ((‖u‖² + ε) √(‖u‖² + ε))⁻¹ • ((‖u‖² + ε) I_2 - u uᵀ)`. -/
noncomputable def lowThrustStageHessian (ε : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((vecNormSq2 u + ε) * Real.sqrt (vecNormSq2 u + ε))⁻¹ •
    ((vecNormSq2 u + ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.vecMulVec u u)

/-- Definitional formula for `lowThrustStageHessian`. -/
theorem lowThrustStageHessian_def (ε : ℝ) (u : Fin 2 → ℝ) :
    lowThrustStageHessian ε u =
      ((vecNormSq2 u + ε) * Real.sqrt (vecNormSq2 u + ε))⁻¹ •
        ((vecNormSq2 u + ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.vecMulVec u u) :=
  rfl

/-- Entrywise evaluation of `lowThrustStageHessian`. -/
@[simp, grind =]
lemma lowThrustStageHessian_apply (ε : ℝ) (u : Fin 2 → ℝ) (i j : Fin 2) :
    lowThrustStageHessian ε u i j =
      ((vecNormSq2 u + ε) * Real.sqrt (vecNormSq2 u + ε))⁻¹ *
        (((vecNormSq2 u + ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j - u i * u j) :=
  rfl

/-- Symmetry of `lowThrustStageHessian ε u` for all `ε` and `u`. -/
theorem isSymm_lowThrustStageHessian (ε : ℝ) (u : Fin 2 → ℝ) :
    (lowThrustStageHessian ε u).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- At zero thrust `u = 0`, `lowThrustStageHessian ε 0` equals `(Real.sqrt ε)⁻¹ • 1` whenever
`0 < ε`. -/
theorem lowThrustStageHessian_zero {ε : ℝ} (hε : 0 < ε) :
    lowThrustStageHessian ε 0 = (Real.sqrt ε)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hε.ne']

/-- Exact Fréchet derivative of the regularized stage-cost gradient `lowThrustStageGrad ε` at
any `u : Fin 2 → ℝ` for `ε > 0`, realized by matrix-vector multiplication with
`lowThrustStageHessian ε u`. -/
theorem hasFDerivAt_lowThrustStageGrad {ε : ℝ} (hε : 0 < ε) (u : Fin 2 → ℝ) :
    ∃ D : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      (∀ h : Fin 2 → ℝ, D h = lowThrustStageHessian ε u *ᵥ h) ∧
      HasFDerivAt (lowThrustStageGrad ε) D u := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) p0 u := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) p1 u := p1.hasFDerivAt
  have hden_pos : 0 < vecNormSq2 u + ε := by
    rw [vecNormSq2_apply]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hsqrt_pos : 0 < Real.sqrt (vecNormSq2 u + ε) := Real.sqrt_pos.mpr hden_pos
  have hden_ne : vecNormSq2 u + ε ≠ 0 := hden_pos.ne'
  have hsqrt_ne : Real.sqrt (vecNormSq2 u + ε) ≠ 0 := hsqrt_pos.ne'
  have hsq : HasFDerivAt (fun w : Fin 2 → ℝ ↦ vecNormSq2 w + ε)
      ((2 * u 0) • p0 + (2 * u 1) • p1) u := by
    have hfun : (fun w : Fin 2 → ℝ ↦ vecNormSq2 w + ε) =
        fun w : Fin 2 → ℝ ↦ w 0 ^ 2 + w 1 ^ 2 + ε := by
      funext w; rw [vecNormSq2_apply]
    rw [hfun]
    have h0' : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 2) ((2 * u 0) • p0) u := by
      simpa [pow_one] using hp0.pow 2
    have h1' : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 ^ 2) ((2 * u 1) • p1) u := by
      simpa [pow_one] using hp1.pow 2
    exact (h0'.add h1').add_const ε
  have hnorm : HasFDerivAt (fun w : Fin 2 → ℝ ↦ lowThrustStageCost ε w)
      ((1 / (2 * Real.sqrt (vecNormSq2 u + ε))) • ((2 * u 0) • p0 + (2 * u 1) • p1)) u := by
    have hfun : (fun w : Fin 2 → ℝ ↦ lowThrustStageCost ε w) =
        fun w : Fin 2 → ℝ ↦ Real.sqrt (vecNormSq2 w + ε) := by
      funext w; rw [lowThrustStageCost_apply]
    rw [hfun]
    exact hsq.sqrt hden_ne
  have hinv : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (lowThrustStageCost ε w)⁻¹)
      (-((lowThrustStageCost ε u) ^ 2)⁻¹ •
        ((1 / (2 * Real.sqrt (vecNormSq2 u + ε))) • ((2 * u 0) • p0 + (2 * u 1) • p1))) u :=
    (hasDerivAt_inv (by rw [lowThrustStageCost_apply]; exact hsqrt_ne)).comp_hasFDerivAt u hnorm
  let D : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
    ((vecNormSq2 u + ε) * Real.sqrt (vecNormSq2 u + ε))⁻¹ •
      ((vecNormSq2 u + ε) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i -
        (u i * u 0) • p0 - (u i * u 1) • p1)
  refine ⟨D, fun h ↦ ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [D, p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  · rw [hasFDerivAt_pi]
    intro i
    have hpi : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
    have hmul := hinv.mul hpi
    have hfun : (fun w : Fin 2 → ℝ ↦ lowThrustStageGrad ε w i) =
        fun w : Fin 2 → ℝ ↦ (lowThrustStageCost ε w)⁻¹ * w i := by
      funext w; rw [lowThrustStageGrad_apply]
    rw [hfun]
    convert hmul using 1
    ext h
    simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.proj_apply, p0, p1,
      smul_eq_mul, lowThrustStageCost_apply, Real.sq_sqrt hden_pos.le]
    field_simp [hden_ne, hsqrt_ne]
    ring

/-- **Strict positive definiteness of the regularized low-thrust stage Hessian**: for every
`ε > 0` and every thrust vector `u : Fin 2 → ℝ`, `lowThrustStageHessian ε u` is positive definite,
eliminating the DDP control-Hessian singularity at zero thrust. -/
theorem posDef_lowThrustStageHessian {ε : ℝ} (hε : 0 < ε) (u : Fin 2 → ℝ) :
    (lowThrustStageHessian ε u).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_lowThrustStageHessian ε u)) fun h hh ↦ ?_
  have hs_pos : 0 < vecNormSq2 u + ε := by
    rw [vecNormSq2_apply]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hden_pos : 0 < (vecNormSq2 u + ε) * Real.sqrt (vecNormSq2 u + ε) :=
    mul_pos hs_pos (Real.sqrt_pos.mpr hs_pos)
  have hh_sq_pos : 0 < h 0 ^ 2 + h 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : h 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)])
    have h1 : h 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)])
    exact hh (by ext i; fin_cases i <;> simp [h0, h1])
  have hquad : h ⬝ᵥ (lowThrustStageHessian ε u *ᵥ h) =
      ((u 0 * h 1 - u 1 * h 0) ^ 2 + ε * (h 0 ^ 2 + h 1 ^ 2)) /
        ((vecNormSq2 u + ε) * Real.sqrt (vecNormSq2 u + ε)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, lowThrustStageHessian_apply,
      vecNormSq2_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero]
    rw [div_eq_inv_mul]
    ring
  rw [star_trivial, hquad]
  exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hε hh_sq_pos)) hden_pos

/-- **Non-singularity of the Low-Thrust DDP backward pass**: for any linearized state-to-control
dynamics Jacobian `B : Matrix (Fin 4) (Fin 2) ℝ`, any positive-semidefinite value Hessian
`Vxx : Matrix (Fin 4) (Fin 4) ℝ`, and the Earth–Mars mass-leak parameter `earthMarsMassLeakEps`,
the DDP control Hessian `lowThrustStageHessian earthMarsMassLeakEps u + Bᵀ * Vxx * B` is strictly
positive definite for every `u : Fin 2 → ℝ`. -/
theorem lowThrustControlHessian_posDef (B : Matrix (Fin 4) (Fin 2) ℝ)
    {Vxx : Matrix (Fin 4) (Fin 4) ℝ} (hVxx : Vxx.PosSemidef) (u : Fin 2 → ℝ) :
    (lowThrustStageHessian earthMarsMassLeakEps u + Bᵀ * Vxx * B).PosDef :=
  (posDef_lowThrustStageHessian (by norm_num [earthMarsMassLeakEps_def]) u).add_posSemidef
    (posSemidef_transpose_mul_mul B hVxx)

/-- Quadratic form representation of the Earth–Mars terminal penalty `lowThrustTerminalCost`:
`lowThrustTerminalCost cf xTarget x = (x - xTarget) · ((cf • 1) *ᵥ (x - xTarget))`. -/
theorem lowThrustTerminalCost_eq_quadratic (cf : ℝ) (xTarget x : Fin 4 → ℝ) :
    lowThrustTerminalCost cf xTarget x =
      (x - xTarget) ⬝ᵥ ((cf • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ (x - xTarget)) := by
  rw [lowThrustTerminalCost_apply, vecNormSq2_apply, vecNormSq2_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, lowThrustPos_zero, lowThrustPos_one, lowThrustVel_zero,
    lowThrustVel_one, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul, dotProduct,
    Fin.sum_univ_four]
  ring

/-- The Earth–Mars terminal penalty Hessian matrix `earthMarsFinalWeight • 1` is positive
definite. -/
theorem posDef_earthMarsTerminalHessian :
    (earthMarsFinalWeight • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (by norm_num [earthMarsFinalWeight_def])

/-- **Earth–Mars Low-Thrust Bellman value bounds**: for the RK4-discretized planar two-body
transfer with mass-leak regularized stage cost and thrust bound `‖u‖ ≤ earthMarsUUB`, the optimal
Bellman value `V_0(x₀)` is nonnegative and bounded above by the zero-thrust ballistic cost. -/
theorem lowThrust_bellmanValue_bounds (x₀ : Fin 4 → ℝ) :
    let F : ℕ → (Fin 4 → ℝ) → (Fin 2 → ℝ) → (Fin 4 → ℝ) :=
      fun _ x u ↦ lowThrustRK4Step sunGM earthMarsDt x u
    let L : ℕ → (Fin 4 → ℝ) → (Fin 2 → ℝ) → ℝ :=
      fun _ _ u ↦ lowThrustStageCost earthMarsMassLeakEps u
    let Φ : (Fin 4 → ℝ) → ℝ :=
      lowThrustTerminalCost earthMarsFinalWeight (lowThrustState marsFinalPos marsFinalVel)
    let Uad : ℕ → Set (Fin 2 → ℝ) := fun _ ↦ {u : Fin 2 → ℝ | vecNorm2 u ≤ earthMarsUUB}
    0 ≤ bellmanValue earthMarsHorizon F L Φ 0 x₀ Uad ∧
      bellmanValue earthMarsHorizon F L Φ 0 x₀ Uad ≤
        40 * Real.sqrt earthMarsMassLeakEps +
          Φ (Dynamics.stateRollout F x₀ 0 earthMarsHorizon) := by
  intro F L Φ Uad
  have hzero_mem : (0 : Fin 2 → ℝ) ∈ Uad 0 := by
    simp [Uad, vecNorm2_apply, vecNormSq2_apply, earthMarsUUB_def]
    norm_num
  have hUad : ∀ t < earthMarsHorizon, (Uad t).Nonempty := fun _ _ ↦ ⟨0, hzero_mem⟩
  have hL : ∀ t < earthMarsHorizon, ∀ x : Fin 4 → ℝ, ∀ v ∈ Uad t, (0 : ℝ) ≤ L t x v :=
    fun _ _ _ v _ ↦ Real.sqrt_nonneg _
  have hΦ : ∀ z : Fin 4 → ℝ, (0 : ℝ) ≤ Φ z := fun z ↦
    lowThrustTerminalCost_nonneg (by norm_num [earthMarsFinalWeight_def]) _ z
  refine ⟨?_, ?_⟩
  · have hlb := bellmanValue_lower_bound (F := F) hUad hL hΦ 0 (Nat.zero_le _) x₀
    simpa using hlb
  · have hu_adm : ∀ t, 0 ≤ t → t < earthMarsHorizon → (0 : Fin 2 → ℝ) ∈ Uad t :=
      fun _ _ _ ↦ hzero_mem
    have hle := bellmanValue_le_bellmanTailCost (F := F) hUad hL hΦ (Nat.zero_le _) x₀ hu_adm
    have hcost : bellmanTailCost earthMarsHorizon F L Φ 0 x₀ 0 =
        40 * Real.sqrt earthMarsMassLeakEps +
          Φ (Dynamics.stateRollout F x₀ 0 earthMarsHorizon) := by
      rw [bellmanTailCost_zero]
      simp [L, lowThrustStageCost_apply, vecNormSq2_apply, earthMarsHorizon_def]
    exact hle.trans_eq hcost

end LowThrustDDP

end Papers.arxiv_2202_12158
