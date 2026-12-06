module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, James D. Baeder,
   "Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion
   Equations", arXiv:2210.14075 (v1), https://arxiv.org/abs/2210.14075. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Papers.arxiv_2210_14075.LDirk3OneD

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2210_14075.Dirk3ResolventHelpers

/-!
# 1D Scalar/Euler Time-Limiters, Convection–Diffusion, Huynh Parabolic Monotonicity, and Global TVD

Formalizes the 1D scalar, observable, and compressible-Euler time-limiters (Section 4.1), the
conservative minimum interface limiter (Section 5.6), the convection–diffusion extension and
benchmark diffusive fluxes (Sections 4.1 & 5.4), the legacy Duraisamy–Baeder time-limiter and
Huynh's parabolic monotonicity theory (Section 4.3), and TVD global time limiting with its
unconditional TVD, mass-conservation, linear $A$-stability inheritance, and restart/order-reduction
analysis (Section 4.4) from Lu and Baeder (`arXiv:2210.14075v1`).

## Main declarations

- **Section 4.1 & 5.6 scalar, observable, Euler, and interface limiters**: `periodicGradRatio`,
  `intGradRatio`, `periodicScalarTimeLimiter`, `intScalarTimeLimiter`,
  `periodicScalarTimeLimiter_eq_minmod_div`, `intScalarTimeLimiter_eq_minmod_div`,
  `periodicObservableTimeLimiter`, `intObservableTimeLimiter`, `periodicEulerDensityLimiter`,
  `periodicEulerPressureLimiter`, `intEulerDensityLimiter`, `intEulerPressureLimiter`,
  `euler_gamma75_admissible_witness`, `periodicMinFaceLimiter`,
  `periodicMinFaceLimiter_le_periodicFaceLimiter`.
- **Section 4.1 & 5.4 convection–diffusion extension**: `modifiedConvDiffFlux`,
  `IsParabolicDiffusiveFlux`, `isParabolicDiffusiveFlux_of_hasDerivAt_nonneg`,
  `viscousBurgersDiffFlux`, `discontinuousDiffCoeff`, `tanhDiffCoeff`, `buckleyLeverettFlux`,
  `buckleyLeverettFlux_lipschitz`, `convDiffInterfaceFlux`,
  `isPeriodicImplicitConvDiff_rusanov_tvd_and_bounds`.
- **Section 4.3 Duraisamy–Baeder limiter & Huynh parabolic monotonicity**: `duraisamyTimeLimiter`,
  `parabolicInterp0`, `parabolicInterp1`, `parabolicInterp0_monotoneOn_Icc_iff`,
  `parabolicInterp0_antitoneOn_Icc_iff`, `parabolicInterp1_monotoneOn_Icc_iff`,
  `parabolicInterp1_antitoneOn_Icc_iff`, `duraisamyTimeLimiter_pos_iff`,
  `duraisamyTimeLimiter_pos_trapezoidal_monotone`,
  `duraisamyTimeLimiter_eq_one_implies_parabolic_monotone`,
  `duraisamy_vs_periodicScalar_separation_witness`.
- **Section 4.4 TVD global time limiting**: `globalTvSensor`, `intGlobalTvSensor`,
  `globalTimeLimitedUpdate`, `intGlobalTimeLimitedUpdate`,
  `globalTimeLimitedUpdate_periodicTotalVariation_le`,
  `intGlobalTimeLimitedUpdate_discreteTotalVariation_le`, `sum_globalTimeLimitedUpdate`,
  `globalTimeLimited_linear_aStability`, `globalTimeLimited_restart_and_order_reduction_witness`.

## Source correspondence

`main.tex`: Section 4.1 (Eq. (4.4),
Eq. (4.5), lines 249–276), Section 4.3 (Eq. (4.8),
lines 352–363), Section 4.4 (lines 364–376; note line 373 writes "If $\sigma = 0$" a second time
where the global sensor definition on lines 368–371 triggers the `IE-IE-IE` fallback on the
complement $\sigma = 1$), Section 5.4 (Eq. (5.2), lines 617–651), and
Section 5.6 (line 823).
-/

public section

namespace Papers.arxiv_2210_14075

open NumericalAnalysis NumericalAnalysis.FiniteVolume

private lemma pNext {N : ℕ} [NeZero N] (j k : Fin N) (h : (j.1 + 1) % N = k.1 := by decide) :
    periodicNext j = k := Fin.ext ((periodicNext_val j).trans h)

private lemma pPrev {N : ℕ} [NeZero N] (j k : Fin N) (h : (j.1 + N - 1) % N = k.1 := by decide) :
    periodicPrev j = k := Fin.ext ((periodicPrev_val j).trans h)

/-! ## 1. Scalar, Observable, Compressible Euler, and Minimum Interface Limiters -/

section ScalarAndSystemLimiters

private lemma minmod_div_one_eq_zero_of_mul_nonpos {a b : ℝ} (h : a * b ≤ 0) :
    minmod (a / b) 1 = 0 := by
  have hr : a / b ≤ 0 := by
    rcases lt_trichotomy b 0 with hp | hp | hp
    · exact div_nonpos_of_nonneg_of_nonpos (by nlinarith) hp.le
    · rw [hp, div_zero]
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hp.le
  exact minmod_eq_zero_of_mul_nonpos (by linarith)

/-- Periodic guarded monotonicity indicator `r^(k)_j` (Eq. (4.4), `main.tex:253`) at
cell `j : Fin N`, returning `0` when `uPrev (periodicNext j) - uPrev (periodicPrev j) = 0`
(matching `dirIndicatorX2D` in 2D). -/
noncomputable def periodicGradRatio {N : ℕ} [NeZero N]
    (uPrev uCurr : Fin N → ℝ) (j : Fin N) : ℝ :=
  if uPrev (periodicNext j) - uPrev (periodicPrev j) = 0 then 0
  else (uCurr (periodicNext j) - uCurr (periodicPrev j)) /
    (uPrev (periodicNext j) - uPrev (periodicPrev j))
/-- Definitional unfolding of `periodicGradRatio`. -/
lemma periodicGradRatio_def {N : ℕ} [NeZero N] (uPrev uCurr : Fin N → ℝ) :
    periodicGradRatio uPrev uCurr = fun j ↦
      if uPrev (periodicNext j) - uPrev (periodicPrev j) = 0 then 0
      else (uCurr (periodicNext j) - uCurr (periodicPrev j)) /
        (uPrev (periodicNext j) - uPrev (periodicPrev j)) := by rfl
/-- Pointwise evaluation of `periodicGradRatio`. -/
@[simp, grind =] lemma periodicGradRatio_apply {N : ℕ} [NeZero N]
    (uPrev uCurr : Fin N → ℝ) (j : Fin N) :
    periodicGradRatio uPrev uCurr j =
      if uPrev (periodicNext j) - uPrev (periodicPrev j) = 0 then 0
      else (uCurr (periodicNext j) - uCurr (periodicPrev j)) /
        (uPrev (periodicNext j) - uPrev (periodicPrev j)) := by rfl

/-- Exact quotient formula for `periodicGradRatio` when the central difference is nonzero. -/
theorem periodicGradRatio_of_ne {N : ℕ} [NeZero N] {uPrev uCurr : Fin N → ℝ} {j : Fin N}
    (hneq : uPrev (periodicNext j) ≠ uPrev (periodicPrev j)) :
    periodicGradRatio uPrev uCurr j =
      (uCurr (periodicNext j) - uCurr (periodicPrev j)) /
        (uPrev (periodicNext j) - uPrev (periodicPrev j)) := by
  rw [periodicGradRatio_apply, ite_eq_right (sub_ne_zero.mpr hneq)]

/-- Guarded zero value of `periodicGradRatio` when `uPrev (periodicNext j)` equals
`uPrev (periodicPrev j)`. -/
theorem periodicGradRatio_of_eq {N : ℕ} [NeZero N] {uPrev uCurr : Fin N → ℝ} {j : Fin N}
    (heq : uPrev (periodicNext j) = uPrev (periodicPrev j)) :
    periodicGradRatio uPrev uCurr j = 0 := by
  rw [periodicGradRatio_apply, ite_eq_left (sub_eq_zero.mpr heq)]

/-- Integer-grid guarded monotonicity indicator `r^(k)_j` (Eq. (4.4)) at `j : ℤ`. -/
noncomputable def intGradRatio (uPrev uCurr : ℤ → ℝ) (j : ℤ) : ℝ :=
  if uPrev (j + 1) - uPrev (j - 1) = 0 then 0
  else (uCurr (j + 1) - uCurr (j - 1)) / (uPrev (j + 1) - uPrev (j - 1))
/-- Definitional unfolding of `intGradRatio`. -/
lemma intGradRatio_def (uPrev uCurr : ℤ → ℝ) :
    intGradRatio uPrev uCurr = fun j ↦
      if uPrev (j + 1) - uPrev (j - 1) = 0 then 0
      else (uCurr (j + 1) - uCurr (j - 1)) / (uPrev (j + 1) - uPrev (j - 1)) := by rfl
/-- Pointwise evaluation of `intGradRatio`. -/
@[simp, grind =] lemma intGradRatio_apply (uPrev uCurr : ℤ → ℝ) (j : ℤ) :
    intGradRatio uPrev uCurr j =
      if uPrev (j + 1) - uPrev (j - 1) = 0 then 0
      else (uCurr (j + 1) - uCurr (j - 1)) / (uPrev (j + 1) - uPrev (j - 1)) := by rfl

/-- Exact quotient formula for `intGradRatio` when `uPrev (j + 1) ≠ uPrev (j - 1)`. -/
theorem intGradRatio_of_ne {uPrev uCurr : ℤ → ℝ} {j : ℤ}
    (hneq : uPrev (j + 1) ≠ uPrev (j - 1)) :
    intGradRatio uPrev uCurr j =
      (uCurr (j + 1) - uCurr (j - 1)) / (uPrev (j + 1) - uPrev (j - 1)) := by
  rw [intGradRatio_apply, ite_eq_right (sub_ne_zero.mpr hneq)]

/-- Periodic scalar time-limiter (Eq. (4.4)) at cell `j : Fin N`, defined via the
guarded monotonicity ratio `periodicGradRatio`. -/
noncomputable def periodicScalarTimeLimiter {N : ℕ} [NeZero N]
    (uPrev uCurr : Fin N → ℝ) (j : Fin N) : ℝ :=
  minmod (periodicGradRatio uPrev uCurr j) 1
/-- Definitional unfolding of `periodicScalarTimeLimiter`. -/
lemma periodicScalarTimeLimiter_def {N : ℕ} [NeZero N] (uPrev uCurr : Fin N → ℝ) :
    periodicScalarTimeLimiter uPrev uCurr = fun j ↦
      minmod (periodicGradRatio uPrev uCurr j) 1 := by rfl
/-- Pointwise evaluation of `periodicScalarTimeLimiter`. -/
@[simp, grind =] lemma periodicScalarTimeLimiter_apply {N : ℕ} [NeZero N]
    (uPrev uCurr : Fin N → ℝ) (j : Fin N) :
    periodicScalarTimeLimiter uPrev uCurr j = minmod (periodicGradRatio uPrev uCurr j) 1 := by rfl

/-- Exact agreement between the guarded `periodicScalarTimeLimiter` and the raw quotient formula
`minmod ((uCurr_{j+1} - uCurr_{j-1}) / (uPrev_{j+1} - uPrev_{j-1})) 1` (`minmod 0 1 = 0`). -/
theorem periodicScalarTimeLimiter_eq_minmod_div {N : ℕ} [NeZero N]
    (uPrev uCurr : Fin N → ℝ) (j : Fin N) :
    periodicScalarTimeLimiter uPrev uCurr j =
      minmod ((uCurr (periodicNext j) - uCurr (periodicPrev j)) /
        (uPrev (periodicNext j) - uPrev (periodicPrev j))) 1 := by
  rw [periodicScalarTimeLimiter_apply, periodicGradRatio_apply]
  split_ifs with h0
  · rw [h0, div_zero]
  · rfl

/-- Explicit nondegenerate evaluation of `periodicScalarTimeLimiter` when
`uPrev (periodicNext j) ≠ uPrev (periodicPrev j)`. -/
theorem periodicScalarTimeLimiter_of_ne {N : ℕ} [NeZero N] {uPrev uCurr : Fin N → ℝ} {j : Fin N}
    (hneq : uPrev (periodicNext j) ≠ uPrev (periodicPrev j)) :
    periodicScalarTimeLimiter uPrev uCurr j =
      minmod ((uCurr (periodicNext j) - uCurr (periodicPrev j)) /
        (uPrev (periodicNext j) - uPrev (periodicPrev j))) 1 := by
  rw [periodicScalarTimeLimiter_apply, periodicGradRatio_of_ne hneq]

/-- `periodicScalarTimeLimiter` always lies in `[0, 1]`. -/
theorem periodicScalarTimeLimiter_mem_Icc {N : ℕ} [NeZero N]
    (uPrev uCurr : Fin N → ℝ) (j : Fin N) :
    periodicScalarTimeLimiter uPrev uCurr j ∈ Set.Icc 0 1 := by
  rw [periodicScalarTimeLimiter_apply, minmod_comm]
  exact ⟨minmod_nonneg_of_nonneg zero_le_one, minmod_le_left_of_nonneg zero_le_one⟩

/-- When central differences reverse or lose strict sign (`main.tex:256`),
`periodicScalarTimeLimiter` clips to `0`. -/
theorem periodicScalarTimeLimiter_zero_of_mul_nonpos {N : ℕ} [NeZero N]
    {uPrev uCurr : Fin N → ℝ} {j : Fin N}
    (h : (uCurr (periodicNext j) - uCurr (periodicPrev j)) *
        (uPrev (periodicNext j) - uPrev (periodicPrev j)) ≤ 0) :
    periodicScalarTimeLimiter uPrev uCurr j = 0 := by
  rw [periodicScalarTimeLimiter_eq_minmod_div]
  exact minmod_div_one_eq_zero_of_mul_nonpos h

/-- On affine profiles `uCurr = a * uPrev + b` with `1 ≤ a` and nonzero central difference,
`periodicScalarTimeLimiter` equals `1` (recovering unlimited DIRK3). -/
theorem periodicScalarTimeLimiter_eq_one_of_affine {N : ℕ} [NeZero N]
    {uPrev uCurr : Fin N → ℝ} {a b : ℝ} {j : Fin N} (ha : 1 ≤ a)
    (hneq : uPrev (periodicNext j) ≠ uPrev (periodicPrev j))
    (hu : ∀ k, uCurr k = a * uPrev k + b) :
    periodicScalarTimeLimiter uPrev uCurr j = 1 := by
  have hden : uPrev (periodicNext j) - uPrev (periodicPrev j) ≠ 0 := sub_ne_zero.mpr hneq
  rw [periodicScalarTimeLimiter_of_ne hneq, hu _, hu _,
    show (a * uPrev (periodicNext j) + b - (a * uPrev (periodicPrev j) + b)) /
        (uPrev (periodicNext j) - uPrev (periodicPrev j)) = a by field_simp [hden]; ring,
    minmod_def]
  split_ifs with hp
  · exact min_eq_right ha
  · exfalso; exact hp ⟨by linarith, zero_lt_one⟩
  · exfalso; exact hp ⟨by linarith, zero_lt_one⟩

/-- Scale invariance of `periodicScalarTimeLimiter` under nonzero rescaling `c ≠ 0`. -/
theorem periodicScalarTimeLimiter_scale {N : ℕ} [NeZero N] {c : ℝ} (hc : c ≠ 0)
    (uPrev uCurr : Fin N → ℝ) (j : Fin N) :
    periodicScalarTimeLimiter (fun k ↦ c * uPrev k) (fun k ↦ c * uCurr k) j =
      periodicScalarTimeLimiter uPrev uCurr j := by
  rw [periodicScalarTimeLimiter_apply, periodicScalarTimeLimiter_apply,
    periodicGradRatio_apply, periodicGradRatio_apply]
  have hzero : c * uPrev (periodicNext j) - c * uPrev (periodicPrev j) = 0 ↔
      uPrev (periodicNext j) - uPrev (periodicPrev j) = 0 := by
    rw [← mul_sub, mul_eq_zero]; exact ⟨fun h ↦ h.resolve_left hc, fun h ↦ Or.inr h⟩
  by_cases h0 : uPrev (periodicNext j) - uPrev (periodicPrev j) = 0
  · rw [ite_eq_left (hzero.mpr h0), ite_eq_left h0]
  · rw [ite_eq_right (mt hzero.mp h0), ite_eq_right h0]
    congr 1; field_simp [hc, h0]

/-- Integer-grid scalar time-limiter (Eq. (4.4)) at cell `j : ℤ`, defined via the
guarded monotonicity ratio `intGradRatio`. -/
noncomputable def intScalarTimeLimiter (uPrev uCurr : ℤ → ℝ) (j : ℤ) : ℝ :=
  minmod (intGradRatio uPrev uCurr j) 1
/-- Definitional unfolding of `intScalarTimeLimiter`. -/
lemma intScalarTimeLimiter_def (uPrev uCurr : ℤ → ℝ) :
    intScalarTimeLimiter uPrev uCurr = fun j ↦ minmod (intGradRatio uPrev uCurr j) 1 := by rfl
/-- Pointwise evaluation of `intScalarTimeLimiter`. -/
@[simp, grind =] lemma intScalarTimeLimiter_apply (uPrev uCurr : ℤ → ℝ) (j : ℤ) :
    intScalarTimeLimiter uPrev uCurr j = minmod (intGradRatio uPrev uCurr j) 1 := by rfl

/-- Exact agreement between `intScalarTimeLimiter` and the raw quotient `minmod` formula. -/
theorem intScalarTimeLimiter_eq_minmod_div (uPrev uCurr : ℤ → ℝ) (j : ℤ) :
    intScalarTimeLimiter uPrev uCurr j =
      minmod ((uCurr (j + 1) - uCurr (j - 1)) / (uPrev (j + 1) - uPrev (j - 1))) 1 := by
  rw [intScalarTimeLimiter_apply, intGradRatio_apply]
  split_ifs with h0
  · rw [h0, div_zero]
  · rfl

/-- `intScalarTimeLimiter` always lies in `[0, 1]`. -/
theorem intScalarTimeLimiter_mem_Icc (uPrev uCurr : ℤ → ℝ) (j : ℤ) :
    intScalarTimeLimiter uPrev uCurr j ∈ Set.Icc 0 1 := by
  rw [intScalarTimeLimiter_apply, minmod_comm]
  exact ⟨minmod_nonneg_of_nonneg zero_le_one, minmod_le_left_of_nonneg zero_le_one⟩

/-- Sign-reversal clipping of `intScalarTimeLimiter` to `0`. -/
theorem intScalarTimeLimiter_zero_of_mul_nonpos {uPrev uCurr : ℤ → ℝ} {j : ℤ}
    (h : (uCurr (j + 1) - uCurr (j - 1)) * (uPrev (j + 1) - uPrev (j - 1)) ≤ 0) :
    intScalarTimeLimiter uPrev uCurr j = 0 := by
  rw [intScalarTimeLimiter_eq_minmod_div]
  exact minmod_div_one_eq_zero_of_mul_nonpos h

/-- Observable-based periodic time-limiter for conservation-law systems (`main.tex:258–265`). -/
noncomputable def periodicObservableTimeLimiter {N : ℕ} [NeZero N] {State : Type*}
    (q : State → ℝ) (UPrev UCurr : Fin N → State) (j : Fin N) : ℝ :=
  periodicScalarTimeLimiter (fun k ↦ q (UPrev k)) (fun k ↦ q (UCurr k)) j
/-- Definitional unfolding of `periodicObservableTimeLimiter`. -/
lemma periodicObservableTimeLimiter_def {N : ℕ} [NeZero N] {State : Type*}
    (q : State → ℝ) (UPrev UCurr : Fin N → State) :
    periodicObservableTimeLimiter q UPrev UCurr = fun j ↦
      periodicScalarTimeLimiter (fun k ↦ q (UPrev k)) (fun k ↦ q (UCurr k)) j := by rfl
/-- Pointwise evaluation of `periodicObservableTimeLimiter`. -/
@[simp, grind =] lemma periodicObservableTimeLimiter_apply {N : ℕ} [NeZero N] {State : Type*}
    (q : State → ℝ) (UPrev UCurr : Fin N → State) (j : Fin N) :
    periodicObservableTimeLimiter q UPrev UCurr j =
      periodicScalarTimeLimiter (fun k ↦ q (UPrev k)) (fun k ↦ q (UCurr k)) j := by rfl

/-- Observable-based integer-grid time-limiter for conservation-law systems. -/
noncomputable def intObservableTimeLimiter {State : Type*} (q : State → ℝ)
    (UPrev UCurr : ℤ → State) (j : ℤ) : ℝ :=
  intScalarTimeLimiter (fun k ↦ q (UPrev k)) (fun k ↦ q (UCurr k)) j
/-- Definitional unfolding of `intObservableTimeLimiter`. -/
lemma intObservableTimeLimiter_def {State : Type*} (q : State → ℝ)
    (UPrev UCurr : ℤ → State) :
    intObservableTimeLimiter q UPrev UCurr = fun j ↦
      intScalarTimeLimiter (fun k ↦ q (UPrev k)) (fun k ↦ q (UCurr k)) j := by rfl
/-- Pointwise evaluation of `intObservableTimeLimiter`. -/
@[simp, grind =] lemma intObservableTimeLimiter_apply {State : Type*} (q : State → ℝ)
    (UPrev UCurr : ℤ → State) (j : ℤ) :
    intObservableTimeLimiter q UPrev UCurr j =
      intScalarTimeLimiter (fun k ↦ q (UPrev k)) (fun k ↦ q (UCurr k)) j := by rfl

/-- `periodicObservableTimeLimiter` takes values in `[0, 1]`. -/
theorem periodicObservableTimeLimiter_mem_Icc {N : ℕ} [NeZero N] {State : Type*}
    (q : State → ℝ) (UPrev UCurr : Fin N → State) (j : Fin N) :
    periodicObservableTimeLimiter q UPrev UCurr j ∈ Set.Icc 0 1 :=
  periodicScalarTimeLimiter_mem_Icc _ _ j

/-- `intObservableTimeLimiter` takes values in `[0, 1]`. -/
theorem intObservableTimeLimiter_mem_Icc {State : Type*} (q : State → ℝ)
    (UPrev UCurr : ℤ → State) (j : ℤ) :
    intObservableTimeLimiter q UPrev UCurr j ∈ Set.Icc 0 1 := intScalarTimeLimiter_mem_Icc _ _ j

/-- Density-based periodic 1D compressible Euler time-limiter (`main.tex:260`). -/
noncomputable def periodicEulerDensityLimiter {N : ℕ} [NeZero N]
    (UPrev UCurr : Fin N → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : Fin N) : ℝ :=
  periodicObservableTimeLimiter (fun U ↦ U.1) UPrev UCurr j
/-- Definitional unfolding of `periodicEulerDensityLimiter`. -/
lemma periodicEulerDensityLimiter_def {N : ℕ} [NeZero N]
    (UPrev UCurr : Fin N → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    periodicEulerDensityLimiter UPrev UCurr = fun j ↦
      periodicObservableTimeLimiter (fun U ↦ U.1) UPrev UCurr j := by rfl
/-- Pointwise evaluation of `periodicEulerDensityLimiter`. -/
@[simp, grind =] lemma periodicEulerDensityLimiter_apply {N : ℕ} [NeZero N]
    (UPrev UCurr : Fin N → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : Fin N) :
    periodicEulerDensityLimiter UPrev UCurr j =
      periodicObservableTimeLimiter (fun U ↦ U.1) UPrev UCurr j := by rfl

/-- Pressure-based periodic 1D compressible Euler time-limiter (`main.tex:264`). -/
noncomputable def periodicEulerPressureLimiter {N : ℕ} [NeZero N] (γ : ℝ)
    (UPrev UCurr : Fin N → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : Fin N) : ℝ :=
  periodicObservableTimeLimiter (CompressibleEuler.eulerPressureOfCons γ) UPrev UCurr j
/-- Definitional unfolding of `periodicEulerPressureLimiter`. -/
lemma periodicEulerPressureLimiter_def {N : ℕ} [NeZero N] (γ : ℝ)
    (UPrev UCurr : Fin N → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    periodicEulerPressureLimiter γ UPrev UCurr = fun j ↦
      periodicObservableTimeLimiter (CompressibleEuler.eulerPressureOfCons γ) UPrev UCurr j := by
  rfl
/-- Pointwise evaluation of `periodicEulerPressureLimiter`. -/
@[simp, grind =] lemma periodicEulerPressureLimiter_apply {N : ℕ} [NeZero N] (γ : ℝ)
    (UPrev UCurr : Fin N → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : Fin N) :
    periodicEulerPressureLimiter γ UPrev UCurr j =
      periodicObservableTimeLimiter (CompressibleEuler.eulerPressureOfCons γ) UPrev UCurr j := by
  rfl

/-- Density-based integer-grid 1D compressible Euler time-limiter on conservative states. -/
noncomputable def intEulerDensityLimiter
    (UPrev UCurr : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) : ℝ :=
  intObservableTimeLimiter (fun U ↦ U.1) UPrev UCurr j
/-- Definitional unfolding of `intEulerDensityLimiter`. -/
lemma intEulerDensityLimiter_def
    (UPrev UCurr : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    intEulerDensityLimiter UPrev UCurr = fun j ↦
      intObservableTimeLimiter (fun U ↦ U.1) UPrev UCurr j := by rfl
/-- Pointwise evaluation of `intEulerDensityLimiter`. -/
@[simp, grind =] lemma intEulerDensityLimiter_apply
    (UPrev UCurr : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    intEulerDensityLimiter UPrev UCurr j =
      intObservableTimeLimiter (fun U ↦ U.1) UPrev UCurr j := by rfl

/-- Pressure-based integer-grid 1D compressible Euler time-limiter on conservative states. -/
noncomputable def intEulerPressureLimiter (γ : ℝ)
    (UPrev UCurr : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) : ℝ :=
  intObservableTimeLimiter (CompressibleEuler.eulerPressureOfCons γ) UPrev UCurr j
/-- Definitional unfolding of `intEulerPressureLimiter`. -/
lemma intEulerPressureLimiter_def (γ : ℝ)
    (UPrev UCurr : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    intEulerPressureLimiter γ UPrev UCurr = fun j ↦
      intObservableTimeLimiter (CompressibleEuler.eulerPressureOfCons γ) UPrev UCurr j := by rfl
/-- Pointwise evaluation of `intEulerPressureLimiter`. -/
@[simp, grind =] lemma intEulerPressureLimiter_apply (γ : ℝ)
    (UPrev UCurr : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    intEulerPressureLimiter γ UPrev UCurr j =
      intObservableTimeLimiter (CompressibleEuler.eulerPressureOfCons γ) UPrev UCurr j := by rfl

/-- `periodicEulerDensityLimiter` takes values in `[0, 1]`. -/
theorem periodicEulerDensityLimiter_mem_Icc {N : ℕ} [NeZero N]
    (UPrev UCurr : Fin N → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : Fin N) :
    periodicEulerDensityLimiter UPrev UCurr j ∈ Set.Icc 0 1 :=
  periodicObservableTimeLimiter_mem_Icc _ _ _ j

/-- `periodicEulerPressureLimiter` takes values in `[0, 1]`. -/
theorem periodicEulerPressureLimiter_mem_Icc {N : ℕ} [NeZero N] (γ : ℝ)
    (UPrev UCurr : Fin N → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : Fin N) :
    periodicEulerPressureLimiter γ UPrev UCurr j ∈ Set.Icc 0 1 :=
  periodicObservableTimeLimiter_mem_Icc _ _ _ j

/-- **1D Sod-Shock Admissible Benchmark Witness (`γ = 7 / 5`)**. -/
theorem euler_gamma75_admissible_witness :
    let uL : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := ((1 : ℝ), 0, (2.5 : ℝ))
    let uR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := ((0.125 : ℝ), 0, (0.25 : ℝ))
    let uM : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := ((0.5 : ℝ), 0, (1.2 : ℝ))
    uL ∈ CompressibleEuler.eulerAdmissibleSet 1 ∧
      uR ∈ CompressibleEuler.eulerAdmissibleSet 1 ∧
      CompressibleEuler.eulerPressureOfCons (7 / 5) uL = 1 ∧
      CompressibleEuler.eulerPressureOfCons (7 / 5) uR = 0.1 ∧
      periodicEulerDensityLimiter ![uL, uM, uR] ![uL, uM, uR] 1 = 1 ∧
      periodicEulerPressureLimiter (7 / 5) ![uL, uM, uR] ![uR, uM, uL] 1 = 0 := by
  intro uL uR uM
  refine ⟨by simp only [CompressibleEuler.mem_eulerAdmissibleSet_iff, uL, norm_zero]; norm_num,
    by simp only [CompressibleEuler.mem_eulerAdmissibleSet_iff, uR, norm_zero]; norm_num,
    by simp only [CompressibleEuler.eulerPressureOfCons_def, uL, norm_zero]; norm_num,
    by simp only [CompressibleEuler.eulerPressureOfCons_def, uR, norm_zero]; norm_num, ?_, ?_⟩
  · rw [periodicEulerDensityLimiter_apply, periodicObservableTimeLimiter_apply]
    exact periodicScalarTimeLimiter_eq_one_of_affine (a := 1) (b := 0) le_rfl
      (by simp only [pNext (1 : Fin 3) 2, pPrev (1 : Fin 3) 0, Matrix.cons_val_two,
        Matrix.cons_val_zero, uL, uR]; norm_num) (fun k ↦ by fin_cases k <;> simp)
  · rw [periodicEulerPressureLimiter_apply, periodicObservableTimeLimiter_apply]
    apply periodicScalarTimeLimiter_zero_of_mul_nonpos
    simp only [pNext (1 : Fin 3) 2, pPrev (1 : Fin 3) 0, Matrix.cons_val_two,
      Matrix.cons_val_zero, CompressibleEuler.eulerPressureOfCons_def, uL, uR, norm_zero]; norm_num

/-- Alternative conservative minimum cell-interface limiter `θ_{j+1/2} = min (θ_j, θ_{j+1})`
discussed in Section 5.6 (`main.tex:823`). -/
def periodicMinFaceLimiter {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  min (θ j) (θ (periodicNext j))
/-- Definitional unfolding of `periodicMinFaceLimiter`. -/
lemma periodicMinFaceLimiter_def {N : ℕ} [NeZero N] (θ : Fin N → ℝ) :
    periodicMinFaceLimiter θ = fun j ↦ min (θ j) (θ (periodicNext j)) := by rfl
/-- Pointwise evaluation of `periodicMinFaceLimiter`. -/
@[simp, grind =] lemma periodicMinFaceLimiter_apply {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (j : Fin N) :
    periodicMinFaceLimiter θ j = min (θ j) (θ (periodicNext j)) := by rfl

/-- `periodicMinFaceLimiter` preserves `[0, 1]`. -/
theorem periodicMinFaceLimiter_mem_Icc {N : ℕ} [NeZero N] {θ : Fin N → ℝ}
    (hθ : ∀ k : Fin N, θ k ∈ Set.Icc 0 1) (j : Fin N) :
    periodicMinFaceLimiter θ j ∈ Set.Icc 0 1 := by
  rw [periodicMinFaceLimiter_apply]
  exact ⟨le_min (hθ j).1 (hθ (periodicNext j)).1, (min_le_left _ _).trans (hθ j).2⟩

/-- Pointwise dominance: `periodicMinFaceLimiter θ j ≤ periodicFaceLimiter θ j`. -/
theorem periodicMinFaceLimiter_le_periodicFaceLimiter {N : ℕ} [NeZero N]
    (θ : Fin N → ℝ) (j : Fin N) :
    periodicMinFaceLimiter θ j ≤ periodicFaceLimiter θ j := by
  rw [periodicMinFaceLimiter_apply, periodicFaceLimiter_apply]
  linarith [min_le_left (θ j) (θ (periodicNext j)), min_le_right (θ j) (θ (periodicNext j))]

/-- Exact zero-clipping at adjacent extrema/shocks: for `[0, 1]` cell limiters,
`periodicMinFaceLimiter θ j = 0` iff either `θ j = 0` or `θ (periodicNext j) = 0`. -/
theorem periodicMinFaceLimiter_eq_zero_iff {N : ℕ} [NeZero N] {θ : Fin N → ℝ}
    (hθ : ∀ k : Fin N, θ k ∈ Set.Icc 0 1) (j : Fin N) :
    periodicMinFaceLimiter θ j = 0 ↔ θ j = 0 ∨ θ (periodicNext j) = 0 := by
  rw [periodicMinFaceLimiter_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases min_choice (θ j) (θ (periodicNext j)) with hmin | hmin <;> rw [hmin] at h
    · exact Or.inl h
    · exact Or.inr h
  · rcases h with hj | hj1
    · rw [hj]; exact min_eq_left (hθ (periodicNext j)).1
    · rw [hj1]; exact min_eq_right (hθ j).1

end ScalarAndSystemLimiters

/-! ## 2. Convection–Diffusion Modified Fluxes and Benchmark Models (Sections 4.1 & 5.4) -/

section ConvectionDiffusion

/-- Modified convection–diffusion flux `\tilde{f}(u, u_x) = f(u) - Q(u, u_x)`
(`main.tex:273`). -/
def modifiedConvDiffFlux (f : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (u s : ℝ) : ℝ := f u - q u s
/-- Definitional unfolding of `modifiedConvDiffFlux`. -/
lemma modifiedConvDiffFlux_def (f : ℝ → ℝ) (q : ℝ → ℝ → ℝ) :
    modifiedConvDiffFlux f q = fun u s ↦ f u - q u s := by rfl
/-- Pointwise evaluation of `modifiedConvDiffFlux`. -/
@[simp, grind =] lemma modifiedConvDiffFlux_apply (f : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (u s : ℝ) :
    modifiedConvDiffFlux f q u s = f u - q u s := by rfl

/-- Parabolicity condition on the dissipation flux `Q(u, s)` (`main.tex:271`). -/
def IsParabolicDiffusiveFlux (q : ℝ → ℝ → ℝ) : Prop := ∀ u s₁ s₂ : ℝ, s₁ ≤ s₂ → q u s₁ ≤ q u s₂
/-- Definitional unfolding of `IsParabolicDiffusiveFlux`. -/
lemma isParabolicDiffusiveFlux_def (q : ℝ → ℝ → ℝ) :
    IsParabolicDiffusiveFlux q = (∀ u s₁ s₂ : ℝ, s₁ ≤ s₂ → q u s₁ ≤ q u s₂) := by rfl
/-- Equivalence characterization of `IsParabolicDiffusiveFlux`. -/
@[grind =] lemma isParabolicDiffusiveFlux_iff {q : ℝ → ℝ → ℝ} :
    IsParabolicDiffusiveFlux q ↔ ∀ u s₁ s₂ : ℝ, s₁ ≤ s₂ → q u s₁ ≤ q u s₂ := by rfl

/-- **Derivative Criterion for `IsParabolicDiffusiveFlux` (`main.tex:271`)**:
if `∂_s Q(u, s) ≥ 0` holds everywhere via `HasDerivAt (q u) (q' u s) s` with `0 ≤ q' u s`,
then `IsParabolicDiffusiveFlux q` holds. -/
theorem isParabolicDiffusiveFlux_of_hasDerivAt_nonneg {q q' : ℝ → ℝ → ℝ}
    (hderiv : ∀ u s : ℝ, HasDerivAt (q u) (q' u s) s)
    (hnonneg : ∀ u s : ℝ, 0 ≤ q' u s) : IsParabolicDiffusiveFlux q :=
  fun u _ _ hs ↦ monotone_of_hasDerivAt_nonneg (hderiv u) (hnonneg u) hs

/-- Viscous Burgers / porous-media diffusive flux `Q(u, s) = ε ν(u) s` (`main.tex:620, 644`). -/
def viscousBurgersDiffFlux (ε : ℝ) (ν : ℝ → ℝ) (u s : ℝ) : ℝ := ε * ν u * s
/-- Definitional unfolding of `viscousBurgersDiffFlux`. -/
lemma viscousBurgersDiffFlux_def (ε : ℝ) (ν : ℝ → ℝ) :
    viscousBurgersDiffFlux ε ν = fun u s ↦ ε * ν u * s := by rfl
/-- Pointwise evaluation of `viscousBurgersDiffFlux`. -/
@[simp, grind =] lemma viscousBurgersDiffFlux_apply (ε : ℝ) (ν : ℝ → ℝ) (u s : ℝ) :
    viscousBurgersDiffFlux ε ν u s = ε * ν u * s := by rfl
/-- `viscousBurgersDiffFlux ε ν` is parabolic whenever `0 ≤ ε` and `∀ u, 0 ≤ ν u`. -/
theorem isParabolicDiffusiveFlux_viscousBurgers {ε : ℝ} (hε : 0 ≤ ε)
    {ν : ℝ → ℝ} (hν : ∀ u, 0 ≤ ν u) : IsParabolicDiffusiveFlux (viscousBurgersDiffFlux ε ν) :=
  isParabolicDiffusiveFlux_of_hasDerivAt_nonneg
    (fun u s ↦ ((hasDerivAt_id s).const_mul (ε * ν u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ viscousBurgersDiffFlux_apply ε ν u _))
    (fun u _ ↦ by simpa using mul_nonneg hε (hν u))

/-- Discontinuous degenerate diffusion switch `1_{|u| ≥ c}`
(Eq. (5.2)). -/
noncomputable def discontinuousDiffCoeff (c u : ℝ) : ℝ := if c ≤ |u| then 1 else 0
/-- Definitional unfolding of `discontinuousDiffCoeff`. -/
lemma discontinuousDiffCoeff_def (c : ℝ) :
    discontinuousDiffCoeff c = fun u ↦ if c ≤ |u| then 1 else 0 := by rfl
/-- Pointwise evaluation of `discontinuousDiffCoeff`. -/
@[simp, grind =] lemma discontinuousDiffCoeff_apply (c u : ℝ) :
    discontinuousDiffCoeff c u = if c ≤ |u| then 1 else 0 := by rfl
/-- `discontinuousDiffCoeff c u ∈ [0, 1]`. -/
theorem discontinuousDiffCoeff_mem_Icc (c u : ℝ) : discontinuousDiffCoeff c u ∈ Set.Icc 0 1 := by
  rw [discontinuousDiffCoeff_apply]; split_ifs <;> norm_num

/-- Smooth hyperbolic-tangent degenerate diffusion switch `(1 + tanh((|u| - c) / ε₁)) / 2`
(`main.tex:637, 648`). -/
noncomputable def tanhDiffCoeff (c ε₁ u : ℝ) : ℝ := (1 + Real.tanh ((|u| - c) / ε₁)) / 2
/-- Definitional unfolding of `tanhDiffCoeff`. -/
lemma tanhDiffCoeff_def (c ε₁ : ℝ) :
    tanhDiffCoeff c ε₁ = fun u ↦ (1 + Real.tanh ((|u| - c) / ε₁)) / 2 := by rfl
/-- Pointwise evaluation of `tanhDiffCoeff`. -/
@[simp, grind =] lemma tanhDiffCoeff_apply (c ε₁ u : ℝ) :
    tanhDiffCoeff c ε₁ u = (1 + Real.tanh ((|u| - c) / ε₁)) / 2 := by rfl
/-- `tanhDiffCoeff c ε₁ u ∈ (0, 1)` for every `c, ε₁, u : ℝ` (`0 < ε₁` in physical smoothing). -/
theorem tanhDiffCoeff_mem_Ioo (c ε₁ u : ℝ) : tanhDiffCoeff c ε₁ u ∈ Set.Ioo 0 1 :=
  ⟨by rw [tanhDiffCoeff_apply]; linarith [Real.neg_one_lt_tanh ((|u| - c) / ε₁)],
   by rw [tanhDiffCoeff_apply]; linarith [Real.tanh_lt_one ((|u| - c) / ε₁)]⟩

/-- Buckley–Leverett two-phase flow flux `f(u) = u^2 / (u^2 + (1 - u)^2)` (`main.tex:644`). -/
noncomputable def buckleyLeverettFlux (u : ℝ) : ℝ := u ^ 2 / (u ^ 2 + (1 - u) ^ 2)
/-- Definitional unfolding of `buckleyLeverettFlux`. -/
lemma buckleyLeverettFlux_def :
    buckleyLeverettFlux = fun u ↦ u ^ 2 / (u ^ 2 + (1 - u) ^ 2) := by rfl
/-- Pointwise evaluation of `buckleyLeverettFlux`. -/
@[simp, grind =] lemma buckleyLeverettFlux_apply (u : ℝ) :
    buckleyLeverettFlux u = u ^ 2 / (u ^ 2 + (1 - u) ^ 2) := by rfl

/-- `buckleyLeverettFlux u ∈ [0, 1]` for all `u : ℝ` (with denominator `≥ 1/2`). -/
theorem buckleyLeverettFlux_mem_Icc (u : ℝ) : buckleyLeverettFlux u ∈ Set.Icc 0 1 := by
  rw [buckleyLeverettFlux_apply]
  have hd : 0 < u ^ 2 + (1 - u) ^ 2 := by
    nlinarith [sq_nonneg (u - 1 / 2),
      show u ^ 2 + (1 - u) ^ 2 = 2 * (u - 1 / 2) ^ 2 + 1 / 2 by ring]
  exact ⟨div_nonneg (sq_nonneg u) hd.le, (div_le_one hd).mpr (by linarith [sq_nonneg (1 - u)])⟩

/-- Global sharp Lipschitz bound `|f(v) - f(u)| ≤ 2 |v - u|` for `buckleyLeverettFlux` on `ℝ`. -/
theorem buckleyLeverettFlux_lipschitz (u v : ℝ) :
    |buckleyLeverettFlux v - buckleyLeverettFlux u| ≤ 2 * |v - u| := by
  set du := u ^ 2 + (1 - u) ^ 2; set dv := v ^ 2 + (1 - v) ^ 2
  have hdu : 0 < du := by
    nlinarith [sq_nonneg (u - 1 / 2), show du = 2 * (u - 1 / 2) ^ 2 + 1 / 2 by dsimp [du]; ring]
  have hdv : 0 < dv := by
    nlinarith [sq_nonneg (v - 1 / 2), show dv = 2 * (v - 1 / 2) ^ 2 + 1 / 2 by dsimp [dv]; ring]
  set a := 2 * u - 1; set b := 2 * v - 1
  have hnum : |u + v - 2 * u * v| ≤ 2 * (du * dv) := by
    have h4 : (1 + |a| * |b|) ^ 2 ≤ 4 * du * dv := by
      have hid : 4 * du * dv - (1 + |a| * |b|) ^ 2 = (|a| - |b|) ^ 2 := by
        rw [add_sq, sub_sq, mul_pow, sq_abs, sq_abs]; dsimp [du, dv, a, b]; ring
      nlinarith [sq_nonneg (|a| - |b|)]
    have h1 : 1 + |a| * |b| ≤ (1 + |a| * |b|) ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
    have hab : |1 - a * b| ≤ 1 + |a| * |b| := by simpa [abs_mul] using abs_sub (1 : ℝ) (a * b)
    have hmid : u + v - 2 * u * v = (1 - a * b) / 2 := by dsimp [a, b]; ring
    rw [hmid, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hdiff : buckleyLeverettFlux v - buckleyLeverettFlux u =
      (v - u) * (u + v - 2 * u * v) / (du * dv) := by
    rw [buckleyLeverettFlux_apply, buckleyLeverettFlux_apply]
    change v ^ 2 / dv - u ^ 2 / du = _; field_simp [hdu.ne', hdv.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hdu hdv), div_le_iff₀ (mul_pos hdu hdv)]
  nlinarith [abs_nonneg (v - u)]

/-- Combined periodic convection–diffusion numerical interface flux `fHat v j - gHat v j`. -/
def convDiffInterfaceFlux {N : ℕ} (fHat gHat : (Fin N → ℝ) → Fin N → ℝ)
    (v : Fin N → ℝ) (j : Fin N) : ℝ := fHat v j - gHat v j
/-- Definitional unfolding of `convDiffInterfaceFlux`. -/
lemma convDiffInterfaceFlux_def {N : ℕ} (fHat gHat : (Fin N → ℝ) → Fin N → ℝ) (v : Fin N → ℝ) :
    convDiffInterfaceFlux fHat gHat v = fun j ↦ fHat v j - gHat v j := by rfl
/-- Pointwise evaluation of `convDiffInterfaceFlux`. -/
@[simp, grind =] lemma convDiffInterfaceFlux_apply {N : ℕ}
    (fHat gHat : (Fin N → ℝ) → Fin N → ℝ) (v : Fin N → ℝ) (j : Fin N) :
    convDiffInterfaceFlux fHat gHat v j = fHat v j - gHat v j := by rfl

/-- **Unconditional Periodic TVD & Maximum Principle for Implicit Rusanov Convection–Diffusion**. -/
theorem isPeriodicImplicitConvDiff_rusanov_tvd_and_bounds {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {aMax α dx dt : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hdx : 0 < dx) (hdt : 0 ≤ dt) {d u0 uPlus : Fin N → ℝ}
    (hd : ∀ j : Fin N, 0 ≤ d j)
    (hstep : uPlus = u0 + dt • periodicConservativeRhs dx
      (convDiffInterfaceFlux (twoPointPeriodicFlux (rusanovFlux f α))
        (fun v j ↦ d j * (v (periodicNext j) - v j) / dx)) uPlus) :
    periodicTotalVariation uPlus ≤ periodicTotalVariation u0 ∧
      ∀ {m M : ℝ}, (∀ k : Fin N, m ≤ u0 k ∧ u0 k ≤ M) → ∀ j : Fin N,
        m ≤ uPlus j ∧ uPlus j ≤ M := by
  let lam := dt / dx
  let s : Fin N → ℝ := fun j ↦ if uPlus (periodicNext j) = uPlus j then 0 else
    (f (uPlus (periodicNext j)) - f (uPlus j)) / (2 * (uPlus (periodicNext j) - uPlus j))
  let Ctilde : Fin N → ℝ := fun j ↦ lam * (α / 2 - s j + d j / dx)
  let Dtilde : Fin N → ℝ := fun j ↦ lam * (α / 2 + s j + d j / dx)
  have hlam : 0 ≤ lam := div_nonneg hdt hdx.le
  have haMax : 0 ≤ aMax := by have h := hf 0 1; norm_num at h; exact le_trans (abs_nonneg _) h
  have hs_le : ∀ j : Fin N, |s j| ≤ α / 2 := fun j ↦ by
    dsimp [s]; split_ifs with heq
    · rw [abs_zero]; linarith
    · have hne : uPlus (periodicNext j) - uPlus j ≠ 0 := sub_ne_zero.mpr heq
      rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
        div_le_iff₀ (mul_pos two_pos (abs_pos.mpr hne))]
      have hlip := hf (uPlus j) (uPlus (periodicNext j))
      nlinarith [abs_nonneg (uPlus (periodicNext j) - uPlus j)]
  have hC : ∀ j, 0 ≤ Ctilde j := fun j ↦
    mul_nonneg hlam (by linarith [(abs_le.mp (hs_le j)).2, div_nonneg (hd j) hdx.le])
  have hD : ∀ j, 0 ≤ Dtilde j := fun j ↦
    mul_nonneg hlam (by linarith [(abs_le.mp (hs_le j)).1, div_nonneg (hd j) hdx.le])
  have h_inc : ∀ j : Fin N,
      uPlus j - Ctilde j * (uPlus (periodicNext j) - uPlus j) +
          Dtilde (periodicPrev j) * (uPlus j - uPlus (periodicPrev j)) =
        u0 j + (0 : ℝ) * (u0 (periodicNext j) - u0 j) -
          (0 : ℝ) * (u0 j - u0 (periodicPrev j)) := fun j ↦ by
    have hj := congrFun hstep j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodicConservativeRhs_apply] at hj
    have hface : ∀ k : Fin N,
        s k * (uPlus (periodicNext k) - uPlus k) =
          (f (uPlus (periodicNext k)) - f (uPlus k)) / 2 := fun k ↦ by
      dsimp [s]; split_ifs with heq
      · simp [heq]
      · have hne : uPlus (periodicNext k) - uPlus k ≠ 0 := sub_ne_zero.mpr heq; field_simp [hne]
    have hfj := hface j; have hfp := hface (periodicPrev j); rw [periodicNext_periodicPrev] at hfp
    simp only [convDiffInterfaceFlux_apply, twoPointPeriodicFlux_apply, rusanovFlux_def,
      periodicNext_periodicPrev] at hj
    have hid1 : Ctilde j * (uPlus (periodicNext j) - uPlus j) =
        lam * ((α / 2 + d j / dx) * (uPlus (periodicNext j) - uPlus j) -
          (f (uPlus (periodicNext j)) - f (uPlus j)) / 2) := by
      dsimp only [Ctilde]; linear_combination -lam * hfj
    have hid2 : Dtilde (periodicPrev j) * (uPlus j - uPlus (periodicPrev j)) =
        lam * ((α / 2 + d (periodicPrev j) / dx) * (uPlus j - uPlus (periodicPrev j)) +
          (f (uPlus j) - f (uPlus (periodicPrev j))) / 2) := by
      dsimp only [Dtilde]; linear_combination lam * hfp
    have hj0 := sub_eq_iff_eq_add'.mpr (by simpa [add_comm] using hj)
    have hsum : (uPlus j - u0 j) - Ctilde j * (uPlus (periodicNext j) - uPlus j) +
        Dtilde (periodicPrev j) * (uPlus j - uPlus (periodicPrev j)) = 0 := by
      rw [hj0, hid1, hid2]; have hx := hdx.ne'; dsimp only [lam]; field_simp [hx]; ring
    linarith
  exact ⟨periodicTotalVariation_le_of_hartenImplicitIncremental
      (fun j ↦ by simpa using h_inc j) hC hD (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ by norm_num),
    fun hbdd j ↦ mem_Icc_of_periodicHartenImplicitIncremental h_inc hC hD
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) hbdd j⟩

end ConvectionDiffusion

/-! ## 3. Legacy Duraisamy–Baeder Time-Limiter and Huynh Parabolic Monotonicity (Section 4.3) -/

section LegacyDuraisamyAndHuynh

/-- Legacy Duraisamy–Baeder parabolic time-limiter (Eq. (4.8))
(`main.tex:354`). -/
noncomputable def duraisamyTimeLimiter {N : ℕ}
    (u0 u1 L0 L1 : Fin N → ℝ) (dt eps : ℝ) (j : Fin N) : ℝ :=
  let s := (u1 j - u0 j) / dt; minmod3 (2 * s / (L0 j + eps)) (2 * s / (L1 j + eps)) 1
/-- Definitional unfolding of `duraisamyTimeLimiter`. -/
lemma duraisamyTimeLimiter_def {N : ℕ}
    (u0 u1 L0 L1 : Fin N → ℝ) (dt eps : ℝ) :
    duraisamyTimeLimiter u0 u1 L0 L1 dt eps = fun j ↦
      let s := (u1 j - u0 j) / dt
      minmod3 (2 * s / (L0 j + eps)) (2 * s / (L1 j + eps)) 1 := by rfl
/-- Pointwise evaluation of `duraisamyTimeLimiter`. -/
@[simp, grind =] lemma duraisamyTimeLimiter_apply {N : ℕ}
    (u0 u1 L0 L1 : Fin N → ℝ) (dt eps : ℝ) (j : Fin N) :
    duraisamyTimeLimiter u0 u1 L0 L1 dt eps j =
      let s := (u1 j - u0 j) / dt
      minmod3 (2 * s / (L0 j + eps)) (2 * s / (L1 j + eps)) 1 := by rfl

/-- `duraisamyTimeLimiter` takes values in `[0, 1]`. -/
theorem duraisamyTimeLimiter_mem_Icc {N : ℕ}
    (u0 u1 L0 L1 : Fin N → ℝ) (dt eps : ℝ) (j : Fin N) :
    duraisamyTimeLimiter u0 u1 L0 L1 dt eps j ∈ Set.Icc 0 1 := by
  rw [duraisamyTimeLimiter_apply]; refine ⟨?_, minmod3_le_right_of_nonneg zero_le_one⟩
  rw [minmod3_comm_right, minmod3_comm_left]; exact minmod3_nonneg_of_nonneg zero_le_one

/-- Parabolic Hermite interpolant on `[0, 1]` matching `(u0, u1)` and initial slope `d0`. -/
def parabolicInterp0 (u0 u1 d0 t : ℝ) : ℝ := u0 + d0 * t + (u1 - u0 - d0) * t ^ 2
/-- Definitional unfolding of `parabolicInterp0`. -/
lemma parabolicInterp0_def (u0 u1 d0 : ℝ) :
    parabolicInterp0 u0 u1 d0 = fun t ↦ u0 + d0 * t + (u1 - u0 - d0) * t ^ 2 := by rfl
/-- Pointwise evaluation of `parabolicInterp0`. -/
@[simp, grind =] lemma parabolicInterp0_apply (u0 u1 d0 t : ℝ) :
    parabolicInterp0 u0 u1 d0 t = u0 + d0 * t + (u1 - u0 - d0) * t ^ 2 := by rfl

/-- Parabolic Hermite interpolant on `[0, 1]` matching `(u0, u1)` and terminal slope `d1`. -/
def parabolicInterp1 (u0 u1 d1 t : ℝ) : ℝ :=
  u0 + (2 * (u1 - u0) - d1) * t + (d1 - (u1 - u0)) * t ^ 2
/-- Definitional unfolding of `parabolicInterp1`. -/
lemma parabolicInterp1_def (u0 u1 d1 : ℝ) :
    parabolicInterp1 u0 u1 d1 =
      fun t ↦ u0 + (2 * (u1 - u0) - d1) * t + (d1 - (u1 - u0)) * t ^ 2 := by rfl
/-- Pointwise evaluation of `parabolicInterp1`. -/
@[simp, grind =] lemma parabolicInterp1_apply (u0 u1 d1 t : ℝ) :
    parabolicInterp1 u0 u1 d1 t =
      u0 + (2 * (u1 - u0) - d1) * t + (d1 - (u1 - u0)) * t ^ 2 := by rfl

/-- Endpoint values and exact derivative of `parabolicInterp0`. -/
theorem parabolicInterp0_endpoints_and_deriv (u0 u1 d0 t : ℝ) :
    parabolicInterp0 u0 u1 d0 0 = u0 ∧ parabolicInterp0 u0 u1 d0 1 = u1 ∧
      HasDerivAt (parabolicInterp0 u0 u1 d0) (d0 + 2 * (u1 - u0 - d0) * t) t := by
  refine ⟨by simp, by rw [parabolicInterp0_apply]; ring, ?_⟩
  have h1 : HasDerivAt (fun τ : ℝ ↦ u0 + d0 * τ) d0 t := by
    simpa using (hasDerivAt_id t |>.const_mul d0).const_add u0
  have h2 : HasDerivAt (fun τ : ℝ ↦ (u1 - u0 - d0) * τ ^ 2) ((u1 - u0 - d0) * (2 * t)) t := by
    simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (u1 - u0 - d0)
  exact ((h1.add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ parabolicInterp0_apply u0 u1 d0 τ)).congr_deriv (by ring)

/-- Under the Trapezoidal compatibility relation `u1 - u0 = (d0 + d1) / 2`, the initial-slope and
terminal-slope parabolic Hermite interpolants coincide identically. -/
theorem parabolicInterp0_eq_parabolicInterp1_of_trapezoidal {u0 u1 d0 d1 : ℝ}
    (htrap : u1 - u0 = (d0 + d1) / 2) :
    parabolicInterp0 u0 u1 d0 = parabolicInterp1 u0 u1 d1 := by
  ext t; rw [parabolicInterp0_apply, parabolicInterp1_apply]
  linear_combination -(2 * t - 2 * t ^ 2) * htrap

/-- **Huynh Parabolic Monotonicity Characterization** for `parabolicInterp0` on `[0, 1]`. -/
theorem parabolicInterp0_monotoneOn_Icc_iff {u0 u1 d0 : ℝ} :
    MonotoneOn (parabolicInterp0 u0 u1 d0) (Set.Icc 0 1) ↔ 0 ≤ d0 ∧ d0 ≤ 2 * (u1 - u0) := by
  have hdiv_bd : ∀ a b : ℝ, 0 ≤ a → 0 < b → a * (b / (2 * (a + 1))) ≤ b / 2 := fun a b ha hb ↦ by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  constructor
  · intro hmon; refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt; set t := min 1 ((-d0) / (2 * (|u1 - u0 - d0| + 1)))
      have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by positivity))
      have hle := hmon ⟨le_rfl, zero_le_one⟩ ⟨ht0.le, min_le_left _ _⟩ ht0.le
      have hbd : |(u1 - u0 - d0) * t| ≤ (-d0) / 2 := by
        rw [abs_mul, abs_of_pos ht0]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans
          (hdiv_bd _ _ (abs_nonneg _) (by linarith))
      rw [parabolicInterp0_apply, parabolicInterp0_apply] at hle
      nlinarith [(abs_le.mp hbd).2, show u0 + d0 * t + (u1 - u0 - d0) * t ^ 2 -
        (u0 + d0 * 0 + (u1 - u0 - d0) * 0 ^ 2) = t * (d0 + (u1 - u0 - d0) * t) by ring]
    · by_contra hlt; push Not at hlt
      set δ := min (1 / 2) ((d0 - 2 * (u1 - u0)) / (2 * (|u1 - u0 - d0| + 1)))
      have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
      have hle := hmon ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩ (by linarith : 1 - δ ≤ 1)
      have hbd : |(u1 - u0 - d0) * δ| ≤ (d0 - 2 * (u1 - u0)) / 2 := by
        rw [abs_mul, abs_of_pos hδ0]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans
          (hdiv_bd _ _ (abs_nonneg _) (by linarith))
      rw [parabolicInterp0_apply, parabolicInterp0_apply] at hle
      nlinarith [(abs_le.mp hbd).1, show u0 + d0 * 1 + (u1 - u0 - d0) * 1 ^ 2 -
          (u0 + d0 * (1 - δ) + (u1 - u0 - d0) * (1 - δ) ^ 2) =
        δ * ((2 * (u1 - u0) - d0) - (u1 - u0 - d0) * δ) by ring]
  · rintro ⟨hd0, hd1⟩ a ha b hb hab
    rw [← sub_nonneg,
      show parabolicInterp0 u0 u1 d0 b - parabolicInterp0 u0 u1 d0 a =
        (b - a) * ((1 - (a + b) / 2) * d0 + ((a + b) / 2) * (2 * (u1 - u0) - d0)) by
        rw [parabolicInterp0_apply, parabolicInterp0_apply]; ring]
    exact mul_nonneg (sub_nonneg.mpr hab) (add_nonneg
      (mul_nonneg (by linarith [ha.2, hb.2]) hd0)
      (mul_nonneg (by linarith [ha.1, hb.1]) (by linarith)))

/-- **Huynh Parabolic Antitonicity Characterization** for `parabolicInterp0` on `[0, 1]`. -/
theorem parabolicInterp0_antitoneOn_Icc_iff {u0 u1 d0 : ℝ} :
    AntitoneOn (parabolicInterp0 u0 u1 d0) (Set.Icc 0 1) ↔ 2 * (u1 - u0) ≤ d0 ∧ d0 ≤ 0 := by
  have hneg : AntitoneOn (parabolicInterp0 u0 u1 d0) (Set.Icc 0 1) ↔
      MonotoneOn (parabolicInterp0 (-u0) (-u1) (-d0)) (Set.Icc 0 1) := by
    have heq : ∀ t, parabolicInterp0 (-u0) (-u1) (-d0) t = -parabolicInterp0 u0 u1 d0 t :=
      fun t ↦ by rw [parabolicInterp0_apply, parabolicInterp0_apply]; ring
    exact ⟨fun h a ha b hb hab ↦ by rw [heq, heq, neg_le_neg_iff]; exact h ha hb hab,
      fun h a ha b hb hab ↦ by
        have h1 := h ha hb hab; rw [heq, heq, neg_le_neg_iff] at h1; exact h1⟩
  rw [hneg, parabolicInterp0_monotoneOn_Icc_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Huynh Parabolic Monotonicity Characterization** for `parabolicInterp1` on `[0, 1]`. -/
theorem parabolicInterp1_monotoneOn_Icc_iff {u0 u1 d1 : ℝ} :
    MonotoneOn (parabolicInterp1 u0 u1 d1) (Set.Icc 0 1) ↔ 0 ≤ d1 ∧ d1 ≤ 2 * (u1 - u0) := by
  have heq : ∀ t, parabolicInterp1 u0 u1 d1 t = -(parabolicInterp0 (-u1) (-u0) d1 (1 - t)) :=
    fun t ↦ by rw [parabolicInterp1_apply, parabolicInterp0_apply]; ring
  have hm : MonotoneOn (parabolicInterp1 u0 u1 d1) (Set.Icc 0 1) ↔
      MonotoneOn (parabolicInterp0 (-u1) (-u0) d1) (Set.Icc 0 1) :=
    ⟨fun h a ha b hb hab ↦ by
        have h1 := @h (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
          (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
        rw [heq, heq, sub_sub_cancel, sub_sub_cancel, neg_le_neg_iff] at h1; exact h1,
      fun h a ha b hb hab ↦ by
        rw [heq, heq, neg_le_neg_iff]
        exact @h (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
          (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)⟩
  rw [hm, parabolicInterp0_monotoneOn_Icc_iff, show (-u0 : ℝ) - -u1 = u1 - u0 by ring]

/-- **Huynh Parabolic Antitonicity Characterization** for `parabolicInterp1` on `[0, 1]`. -/
theorem parabolicInterp1_antitoneOn_Icc_iff {u0 u1 d1 : ℝ} :
    AntitoneOn (parabolicInterp1 u0 u1 d1) (Set.Icc 0 1) ↔ 2 * (u1 - u0) ≤ d1 ∧ d1 ≤ 0 := by
  have hneg : AntitoneOn (parabolicInterp1 u0 u1 d1) (Set.Icc 0 1) ↔
      MonotoneOn (parabolicInterp1 (-u0) (-u1) (-d1)) (Set.Icc 0 1) := by
    have heq : ∀ t, parabolicInterp1 (-u0) (-u1) (-d1) t = -parabolicInterp1 u0 u1 d1 t :=
      fun t ↦ by rw [parabolicInterp1_apply, parabolicInterp1_apply]; ring
    exact ⟨fun h a ha b hb hab ↦ by rw [heq, heq, neg_le_neg_iff]; exact h ha hb hab,
      fun h a ha b hb hab ↦ by
        have h1 := h ha hb hab; rw [heq, heq, neg_le_neg_iff] at h1; exact h1⟩
  rw [hneg, parabolicInterp1_monotoneOn_Icc_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma one_le_div_of_neg {a b : ℝ} (hb : b < 0) : 1 ≤ a / b ↔ a ≤ b := by
  have hpos : 0 < -b := neg_pos.mpr hb
  have heq : a / b = (-a) / (-b) := by rw [neg_div_neg_eq]
  rw [heq, one_le_div hpos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact positivity characterization of `duraisamyTimeLimiter`: for `eps = 0`, the limiter is
strictly positive iff both slope-ratio arguments are strictly positive. -/
theorem duraisamyTimeLimiter_pos_iff {N : ℕ}
    (u0 u1 L0 L1 : Fin N → ℝ) (dt : ℝ) (j : Fin N) :
    0 < duraisamyTimeLimiter u0 u1 L0 L1 dt 0 j ↔
      0 < 2 * ((u1 j - u0 j) / dt) / L0 j ∧ 0 < 2 * ((u1 j - u0 j) / dt) / L1 j := by
  rw [duraisamyTimeLimiter_apply]
  simp only [add_zero, minmod3_eq_ite]
  split_ifs with hp hn
  · exact ⟨fun _ ↦ ⟨hp.1, hp.2.1⟩, fun _ ↦ lt_min hp.1 (lt_min hp.2.1 zero_lt_one)⟩
  · exact ⟨fun h ↦ by linarith [hn.2.2], fun h ↦ absurd ⟨h.1, h.2, zero_lt_one⟩ hp⟩
  · exact ⟨fun h ↦ by linarith, fun h ↦ absurd ⟨h.1, h.2, zero_lt_one⟩ hp⟩

/-- **Trapezoidal Huynh Bridge (`main.tex:360`, Duraisamy–Baeder–Liu [4])**:
for a Trapezoidal step `u1 j - u0 j = (dt / 2) * (L0 j + L1 j)` (`0 < dt`, `eps = 0`,
`L0 j ≠ 0`, `L1 j ≠ 0`), positivity of the two ratios in Eq. (4.8)
(equivalently `0 < duraisamyTimeLimiter u0 u1 L0 L1 dt 0 j`) implies that the two parabolic
Hermite interpolants on `[0, 1]` agree (`parabolicInterp0 = parabolicInterp1`), the common
parabolic trajectory is monotone on `[0, 1]` (`MonotoneOn` or `AntitoneOn`), and in fact
`duraisamyTimeLimiter u0 u1 L0 L1 dt 0 j = 1`. -/
theorem duraisamyTimeLimiter_pos_trapezoidal_monotone {N : ℕ}
    {u0 u1 L0 L1 : Fin N → ℝ} {dt : ℝ} {j : Fin N} (hdt : 0 < dt)
    (hL0 : L0 j ≠ 0) (hL1 : L1 j ≠ 0)
    (htrap : u1 j - u0 j = (dt / 2) * (L0 j + L1 j))
    (hpos : 0 < duraisamyTimeLimiter u0 u1 L0 L1 dt 0 j) :
    parabolicInterp0 (u0 j) (u1 j) (dt * L0 j) = parabolicInterp1 (u0 j) (u1 j) (dt * L1 j) ∧
      (MonotoneOn (parabolicInterp0 (u0 j) (u1 j) (dt * L0 j)) (Set.Icc 0 1) ∨
        AntitoneOn (parabolicInterp0 (u0 j) (u1 j) (dt * L0 j)) (Set.Icc 0 1)) ∧
      duraisamyTimeLimiter u0 u1 L0 L1 dt 0 j = 1 := by
  have hd_trap : u1 j - u0 j = (dt * L0 j + dt * L1 j) / 2 := by rw [htrap]; ring
  have heq := parabolicInterp0_eq_parabolicInterp1_of_trapezoidal hd_trap
  set s := (u1 j - u0 j) / dt
  have h2s : 2 * s = L0 j + L1 j := by
    dsimp [s]; have hdt_ne := hdt.ne'; rw [htrap]; field_simp [hdt_ne]
  rw [duraisamyTimeLimiter_apply] at hpos ⊢
  simp only [add_zero] at hpos ⊢
  change 0 < minmod3 (2 * s / L0 j) (2 * s / L1 j) 1 at hpos
  change _ ∧ _ ∧ minmod3 (2 * s / L0 j) (2 * s / L1 j) 1 = 1
  rw [minmod3_eq_ite] at hpos ⊢
  have hr_pos : 0 < 2 * s / L0 j ∧ 0 < 2 * s / L1 j := by
    split_ifs at hpos with hp hn
    · exact ⟨hp.1, hp.2.1⟩
    · linarith [hn.2.2]
    · linarith
  have hs_ne : 2 * s ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hr_pos; exact lt_irrefl 0 hr_pos.1
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · have hL0_neg : L0 j < 0 := by
      by_contra hge; push Not at hge
      have hgt : 0 < L0 j := lt_of_le_of_ne hge hL0.symm
      linarith [div_neg_of_neg_of_pos hs_neg hgt, hr_pos.1]
    have hL1_neg : L1 j < 0 := by
      by_contra hge; push Not at hge
      have hgt : 0 < L1 j := lt_of_le_of_ne hge hL1.symm
      linarith [div_neg_of_neg_of_pos hs_neg hgt, hr_pos.2]
    have hr0_gt1 : 1 ≤ 2 * s / L0 j := (one_le_div_of_neg hL0_neg).mpr (by linarith [h2s])
    have hr1_gt1 : 1 ≤ 2 * s / L1 j := (one_le_div_of_neg hL1_neg).mpr (by linarith [h2s])
    have hanti : AntitoneOn (parabolicInterp0 (u0 j) (u1 j) (dt * L0 j)) (Set.Icc 0 1) := by
      rw [parabolicInterp0_antitoneOn_Icc_iff]
      exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hdt.le hL0_neg.le⟩
    refine ⟨heq, Or.inr hanti, ?_⟩
    rw [ite_eq_left ⟨hr_pos.1, hr_pos.2, zero_lt_one⟩, min_eq_right hr1_gt1, min_eq_right hr0_gt1]
  · have hL0_pos : 0 < L0 j := by
      by_contra hle; push Not at hle
      have hlt : L0 j < 0 := lt_of_le_of_ne hle hL0
      linarith [div_neg_of_pos_of_neg hs_pos hlt, hr_pos.1]
    have hL1_pos : 0 < L1 j := by
      by_contra hle; push Not at hle
      have hlt : L1 j < 0 := lt_of_le_of_ne hle hL1
      linarith [div_neg_of_pos_of_neg hs_pos hlt, hr_pos.2]
    have hr0_gt1 : 1 ≤ 2 * s / L0 j := (one_le_div hL0_pos).mpr (by linarith [h2s])
    have hr1_gt1 : 1 ≤ 2 * s / L1 j := (one_le_div hL1_pos).mpr (by linarith [h2s])
    have hmono : MonotoneOn (parabolicInterp0 (u0 j) (u1 j) (dt * L0 j)) (Set.Icc 0 1) := by
      rw [parabolicInterp0_monotoneOn_Icc_iff]
      exact ⟨mul_nonneg hdt.le hL0_pos.le, by nlinarith⟩
    refine ⟨heq, Or.inl hmono, ?_⟩
    rw [ite_eq_left ⟨hr_pos.1, hr_pos.2, zero_lt_one⟩, min_eq_right hr1_gt1, min_eq_right hr0_gt1]

/-- **General Non-Trapezoidal Unlimited Criterion**: for arbitrary endpoint slopes `L0, L1`
(`0 < dt`, `eps = 0`, `L0 j ≠ 0`, `L1 j ≠ 0`), `duraisamyTimeLimiter u0 u1 L0 L1 dt 0 j = 1`
implies that both `parabolicInterp0` and `parabolicInterp1` are monotone (simultaneously
`MonotoneOn` or simultaneously `AntitoneOn`) on `[0, 1]`. -/
theorem duraisamyTimeLimiter_eq_one_implies_parabolic_monotone {N : ℕ}
    {u0 u1 L0 L1 : Fin N → ℝ} {dt : ℝ} {j : Fin N} (hdt : 0 < dt)
    (hL0 : L0 j ≠ 0) (hL1 : L1 j ≠ 0)
    (hone : duraisamyTimeLimiter u0 u1 L0 L1 dt 0 j = 1) :
    (MonotoneOn (parabolicInterp0 (u0 j) (u1 j) (dt * L0 j)) (Set.Icc 0 1) ∧
        MonotoneOn (parabolicInterp1 (u0 j) (u1 j) (dt * L1 j)) (Set.Icc 0 1)) ∨
      (AntitoneOn (parabolicInterp0 (u0 j) (u1 j) (dt * L0 j)) (Set.Icc 0 1) ∧
        AntitoneOn (parabolicInterp1 (u0 j) (u1 j) (dt * L1 j)) (Set.Icc 0 1)) := by
  set s := (u1 j - u0 j) / dt
  have hs_mul : dt * s = u1 j - u0 j := mul_div_cancel₀ _ hdt.ne'
  rw [duraisamyTimeLimiter_apply] at hone
  simp only [add_zero] at hone
  change minmod3 (2 * s / L0 j) (2 * s / L1 j) 1 = 1 at hone
  rw [minmod3_eq_ite] at hone
  have hge : 1 ≤ 2 * s / L0 j ∧ 1 ≤ 2 * s / L1 j := by
    split_ifs at hone with hp hn
    · exact ⟨by linarith [min_le_left (2 * s / L0 j) (min (2 * s / L1 j) 1)],
        by linarith [min_le_right (2 * s / L0 j) (min (2 * s / L1 j) 1),
          min_le_left (2 * s / L1 j) 1]⟩
    · linarith [max_lt hn.1 (max_lt hn.2.1 hn.2.2)]
    · norm_num at hone
  rcases lt_or_gt_of_ne hL0 with hL0_neg | hL0_pos
  · have hb0 : 2 * s ≤ L0 j := (one_le_div_of_neg hL0_neg).mp hge.1
    have h2s_neg : 2 * s < 0 := lt_of_le_of_lt hb0 hL0_neg
    have hL1_neg : L1 j < 0 := by
      by_contra hge1; push Not at hge1
      have hgt1 : 0 < L1 j := lt_of_le_of_ne hge1 hL1.symm
      linarith [div_neg_of_neg_of_pos h2s_neg hgt1, hge.2]
    have hb1 : 2 * s ≤ L1 j := (one_le_div_of_neg hL1_neg).mp hge.2
    refine Or.inr ⟨?_, ?_⟩
    · rw [parabolicInterp0_antitoneOn_Icc_iff]
      exact ⟨by nlinarith [hs_mul], mul_nonpos_of_nonneg_of_nonpos hdt.le hL0_neg.le⟩
    · rw [parabolicInterp1_antitoneOn_Icc_iff]
      exact ⟨by nlinarith [hs_mul], mul_nonpos_of_nonneg_of_nonpos hdt.le hL1_neg.le⟩
  · have hb0 : L0 j ≤ 2 * s := (one_le_div hL0_pos).mp hge.1
    have h2s_pos : 0 < 2 * s := lt_of_lt_of_le hL0_pos hb0
    have hL1_pos : 0 < L1 j := by
      by_contra hle1; push Not at hle1
      have hlt1 : L1 j < 0 := lt_of_le_of_ne hle1 hL1
      linarith [div_neg_of_pos_of_neg h2s_pos hlt1, hge.2]
    have hb1 : L1 j ≤ 2 * s := (one_le_div hL1_pos).mp hge.2
    refine Or.inl ⟨?_, ?_⟩
    · rw [parabolicInterp0_monotoneOn_Icc_iff]
      exact ⟨mul_nonneg hdt.le hL0_pos.le, by nlinarith [hs_mul]⟩
    · rw [parabolicInterp1_monotoneOn_Icc_iff]
      exact ⟨mul_nonneg hdt.le hL1_pos.le, by nlinarith [hs_mul]⟩

/-- **Separation Witness between `periodicScalarTimeLimiter` and `duraisamyTimeLimiter`**. -/
theorem duraisamy_vs_periodicScalar_separation_witness :
    let u0 : Fin 3 → ℝ := ![0, 1, 2]; let u1 : Fin 3 → ℝ := ![1, 2, 3]
    let L0 : Fin 3 → ℝ := ![1, 1, 1]; let L1 : Fin 3 → ℝ := ![1, -1, 1]
    periodicScalarTimeLimiter u0 u1 1 = 1 ∧ duraisamyTimeLimiter u0 u1 L0 L1 1 0 1 = 0 := by
  intro u0 u1 L0 L1; refine ⟨?_, ?_⟩
  · exact periodicScalarTimeLimiter_eq_one_of_affine (a := 1) (b := 1) le_rfl
      (by simp only [pNext (1 : Fin 3) 2, pPrev (1 : Fin 3) 0]; norm_num [u0])
      (fun k ↦ by fin_cases k <;> norm_num [u0, u1])
  · rw [duraisamyTimeLimiter_apply]; norm_num [u0, u1, L0, L1, minmod3_eq_ite]

end LegacyDuraisamyAndHuynh

/-! ## 4. TVD Global Time Limiting: Unconditional TVD, $A$-Stability, and Order Reduction -/

section GlobalTimeLimiting

/-- Periodic global TVD sensor `s_g(u^*)` (`main.tex:368–371`): returns `1` if
`periodicTotalVariation uCurr ≤ periodicTotalVariation uTent`, and `0` otherwise. -/
noncomputable def globalTvSensor {N : ℕ} [NeZero N] (uCurr uTent : Fin N → ℝ) : ℝ :=
  if periodicTotalVariation uCurr ≤ periodicTotalVariation uTent then 1 else 0
/-- Definitional unfolding of `globalTvSensor`. -/
lemma globalTvSensor_def {N : ℕ} [NeZero N] (uCurr uTent : Fin N → ℝ) :
    globalTvSensor uCurr uTent =
      if periodicTotalVariation uCurr ≤ periodicTotalVariation uTent then 1 else 0 := by rfl
/-- Pointwise evaluation of `globalTvSensor`. -/
@[simp, grind =] lemma globalTvSensor_apply {N : ℕ} [NeZero N] (uCurr uTent : Fin N → ℝ) :
    globalTvSensor uCurr uTent =
      if periodicTotalVariation uCurr ≤ periodicTotalVariation uTent then 1 else 0 := by rfl
/-- Characterization `globalTvSensor uCurr uTent = 1 ↔ TV(uCurr) ≤ TV(uTent)`. -/
theorem globalTvSensor_eq_one_iff {N : ℕ} [NeZero N] (uCurr uTent : Fin N → ℝ) :
    globalTvSensor uCurr uTent = 1 ↔
      periodicTotalVariation uCurr ≤ periodicTotalVariation uTent := by
  rw [globalTvSensor_apply]; split_ifs with h <;> simp [h]
/-- Characterization `globalTvSensor uCurr uTent = 0 ↔ TV(uTent) < TV(uCurr)`. -/
theorem globalTvSensor_eq_zero_iff {N : ℕ} [NeZero N] (uCurr uTent : Fin N → ℝ) :
    globalTvSensor uCurr uTent = 0 ↔
      periodicTotalVariation uTent < periodicTotalVariation uCurr := by
  rw [globalTvSensor_apply]; split_ifs with h
  · simp [not_lt_of_ge h]
  · simp [lt_of_not_ge h]

/-- Integer-grid global TVD sensor `s_g(u^*)` on `ℤ → ℝ`. -/
noncomputable def intGlobalTvSensor (uCurr uTent : ℤ → ℝ) : ℝ :=
  if discreteTotalVariation uCurr ≤ discreteTotalVariation uTent then 1 else 0
/-- Definitional unfolding of `intGlobalTvSensor`. -/
lemma intGlobalTvSensor_def (uCurr uTent : ℤ → ℝ) :
    intGlobalTvSensor uCurr uTent =
      if discreteTotalVariation uCurr ≤ discreteTotalVariation uTent then 1 else 0 := by rfl
/-- Pointwise evaluation of `intGlobalTvSensor`. -/
@[simp, grind =] lemma intGlobalTvSensor_apply (uCurr uTent : ℤ → ℝ) :
    intGlobalTvSensor uCurr uTent =
      if discreteTotalVariation uCurr ≤ discreteTotalVariation uTent then 1 else 0 := by rfl
/-- Characterization `intGlobalTvSensor uCurr uTent = 1 ↔ TV(uCurr) ≤ TV(uTent)`. -/
theorem intGlobalTvSensor_eq_one_iff (uCurr uTent : ℤ → ℝ) :
    intGlobalTvSensor uCurr uTent = 1 ↔
      discreteTotalVariation uCurr ≤ discreteTotalVariation uTent := by
  rw [intGlobalTvSensor_apply]; split_ifs with h <;> simp [h]
/-- Characterization `intGlobalTvSensor uCurr uTent = 0 ↔ TV(uTent) < TV(uCurr)`. -/
theorem intGlobalTvSensor_eq_zero_iff (uCurr uTent : ℤ → ℝ) :
    intGlobalTvSensor uCurr uTent = 0 ↔
      discreteTotalVariation uTent < discreteTotalVariation uCurr := by
  rw [intGlobalTvSensor_apply]; split_ifs with h
  · simp [not_lt_of_ge h]
  · simp [lt_of_not_ge h]

/-- Periodic global time-limited update (`main.tex:373`): accepts the tentative unlimited `DIRK3`
step `uDirk3` (`θ = 1`) when `globalTvSensor uCurr uDirk3 = 0`, and otherwise restarts with the
unconditionally TVD `IE-IE-IE` (`θ = 0`) step `uIE3` when `globalTvSensor uCurr uDirk3 = 1`. -/
noncomputable def globalTimeLimitedUpdate {N : ℕ} [NeZero N]
    (uCurr uDirk3 uIE3 : Fin N → ℝ) : Fin N → ℝ :=
  if globalTvSensor uCurr uDirk3 = 0 then uDirk3 else uIE3
/-- Definitional unfolding of `globalTimeLimitedUpdate`. -/
lemma globalTimeLimitedUpdate_def {N : ℕ} [NeZero N] (uCurr uDirk3 uIE3 : Fin N → ℝ) :
    globalTimeLimitedUpdate uCurr uDirk3 uIE3 =
      if globalTvSensor uCurr uDirk3 = 0 then uDirk3 else uIE3 := by rfl
/-- Cellwise evaluation of `globalTimeLimitedUpdate`. -/
@[simp, grind =] lemma globalTimeLimitedUpdate_apply {N : ℕ} [NeZero N]
    (uCurr uDirk3 uIE3 : Fin N → ℝ) (j : Fin N) :
    globalTimeLimitedUpdate uCurr uDirk3 uIE3 j =
      (if globalTvSensor uCurr uDirk3 = 0 then uDirk3 else uIE3) j := by rfl

/-- Integer-grid global time-limited update on `ℤ → ℝ`. -/
noncomputable def intGlobalTimeLimitedUpdate (uCurr uDirk3 uIE3 : ℤ → ℝ) : ℤ → ℝ :=
  if intGlobalTvSensor uCurr uDirk3 = 0 then uDirk3 else uIE3
/-- Definitional unfolding of `intGlobalTimeLimitedUpdate`. -/
lemma intGlobalTimeLimitedUpdate_def (uCurr uDirk3 uIE3 : ℤ → ℝ) :
    intGlobalTimeLimitedUpdate uCurr uDirk3 uIE3 =
      if intGlobalTvSensor uCurr uDirk3 = 0 then uDirk3 else uIE3 := by rfl
/-- Cellwise evaluation of `intGlobalTimeLimitedUpdate`. -/
@[simp, grind =] lemma intGlobalTimeLimitedUpdate_apply (uCurr uDirk3 uIE3 : ℤ → ℝ) (j : ℤ) :
    intGlobalTimeLimitedUpdate uCurr uDirk3 uIE3 j =
      (if intGlobalTvSensor uCurr uDirk3 = 0 then uDirk3 else uIE3) j := by rfl

/-- **Section 4.4 Unconditional Periodic TVD Theorem for Global Time Limiting**
(`main.tex:373–374`): for any tentative `uDirk3` whatsoever, whenever `uIE3` is the
`ieThreeTableau` (`θ = 0`) step of a periodic Rusanov discretization (`hf`, `aMax ≤ α`,
`0 < dx`, `0 ≤ dt`), the globally time-limited update `globalTimeLimitedUpdate uCurr uDirk3 uIE3`
satisfies `periodicTotalVariation (globalTimeLimitedUpdate uCurr uDirk3 uIE3) ≤
periodicTotalVariation uCurr` with no CFL restriction. -/
theorem globalTimeLimitedUpdate_periodicTotalVariation_le {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {aMax α dx dt : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (uCurr uDirk3 : Fin N → ℝ) {U : Fin 3 → Fin N → ℝ}
    (hU : ieThreeTableau.IsStageSolution
      (periodicConservativeRhs dx (twoPointPeriodicFlux (rusanovFlux f α))) dt uCurr U) :
    let uIE3 := ieThreeTableau.stageOut
      (periodicConservativeRhs dx (twoPointPeriodicFlux (rusanovFlux f α))) dt uCurr U
    periodicTotalVariation (globalTimeLimitedUpdate uCurr uDirk3 uIE3) ≤
      periodicTotalVariation uCurr := by
  intro uIE3
  rw [globalTimeLimitedUpdate_def]
  split_ifs with hs0
  · exact ((globalTvSensor_eq_zero_iff uCurr uDirk3).mp hs0).le
  · exact (ieThreeTableau_periodic_rusanov_tvd_and_bounds hf hα hdx hdt hU).1

/-- **Section 4.4 Unconditional Integer-Grid TVD Theorem for Global Time Limiting**. -/
theorem intGlobalTimeLimitedUpdate_discreteTotalVariation_le
    {f : ℝ → ℝ} {aMax α dx dt : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (uCurr uDirk3 : ℤ → ℝ) {U : Fin 3 → ℤ → ℝ} (hu2 : HasBoundedDiscreteTV (U 2))
    (hU : ieThreeTableau.IsStageSolution
      (intConservativeRhs dx (twoPointIntFlux (rusanovFlux f α))) dt uCurr U) :
    let uIE3 := ieThreeTableau.stageOut
      (intConservativeRhs dx (twoPointIntFlux (rusanovFlux f α))) dt uCurr U
    discreteTotalVariation (intGlobalTimeLimitedUpdate uCurr uDirk3 uIE3) ≤
      discreteTotalVariation uCurr := by
  intro uIE3
  rw [intGlobalTimeLimitedUpdate_def]
  split_ifs with hs0
  · exact ((intGlobalTvSensor_eq_zero_iff uCurr uDirk3).mp hs0).le
  · exact (ieThreeTableau_int_rusanov_tvd_and_bounds hf hα hdx hdt hu2 hU).1

/-- **Exact Discrete Mass Conservation of Global Time Limiting**: when both the tentative `DIRK3`
step (`θ = 1`) and the fallback `IE-IE-IE` step (`θ = 0`) conserve discrete mass, so does
`globalTimeLimitedUpdate`. -/
theorem sum_globalTimeLimitedUpdate {N : ℕ} [NeZero N] {uCurr uDirk3 uIE3 : Fin N → ℝ}
    (hDirk3 : ∑ j : Fin N, uDirk3 j = ∑ j : Fin N, uCurr j)
    (hIE3 : ∑ j : Fin N, uIE3 j = ∑ j : Fin N, uCurr j) :
    ∑ j : Fin N, globalTimeLimitedUpdate uCurr uDirk3 uIE3 j = ∑ j : Fin N, uCurr j := by
  rw [globalTimeLimitedUpdate_def]; split_ifs <;> assumption

/-- **Linear $A$-Stability Inheritance (`main.tex:373–374`)**: for every `z : ℂ` in the closed
left half-plane `z.re ≤ 0`, any global switching rule choosing between `dirk3Tableau` (`θ = 1`)
and `ieThreeTableau` (`θ = 0`) linear Dahlquist updates has nonsingular stage pencils and
contracts `‖y_{n+1}‖ ≤ ‖y₀‖`. -/
theorem globalTimeLimited_linear_aStability {z y₀ : ℂ} (hz : z.re ≤ 0) (σ : ℝ) :
    (dirk3Tableau.stabilityPencil z).det ≠ 0 ∧
      (ieThreeTableau.stabilityPencil z).det ≠ 0 ∧
      ‖(if σ = 0 then dirk3Tableau.stabilityFunction z * y₀
        else ieThreeTableau.stabilityFunction z * y₀)‖ ≤ ‖y₀‖ := by
  have hD := dirk3Tableau_isAStable z hz
  have hI := ieThreeTableau_isAStable z hz
  refine ⟨hD.1, hI.1, ?_⟩
  split_ifs
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg y₀) hD.2
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg y₀) hI.2


private lemma globalTimeLimited_restart_branch_fin20 :
    ∃ (uRef : Fin 20 → ℝ) (U_D U_IE : Fin 3 → Fin 20 → ℝ),
      let L := periodicConservativeRhs (N := 20) 1 (twoPointPeriodicFlux (rusanovFlux id 1))
      let uOsc := dirk3Tableau.stageOut L 4 uRef U_D
      let uIE3 := ieThreeTableau.stageOut L 4 uRef U_IE
      dirk3Tableau.IsStageSolution L 4 uRef U_D ∧
      ieThreeTableau.IsStageSolution L 4 uRef U_IE ∧
      periodicTotalVariation uRef < periodicTotalVariation uOsc ∧
      globalTvSensor uRef uOsc = 1 ∧
      (∀ v : Fin 20 → ℝ, globalTimeLimitedUpdate uRef uOsc v = v) ∧
      periodicTotalVariation (globalTimeLimitedUpdate uRef uOsc uIE3) ≤
        periodicTotalVariation uRef := by
  have hnu_lo : (0.4358665 : ℝ) < dirk3Nu := lt_trans (by norm_num) dirk3Nu_gt
  have hnu_hi : dirk3Nu < (0.4358666 : ℝ) := lt_trans dirk3Nu_lt (by norm_num)
  have hc_lo : (1743 : ℝ) / 1000 ≤ dirk3Nu * 4 := by linarith
  have hc_hi : dirk3Nu * 4 ≤ 1744 / 1000 := by linarith
  have hc_nn : 0 ≤ dirk3Nu * 4 := (mul_pos dirk3Nu_pos (by norm_num : (0 : ℝ) < 4)).le
  obtain ⟨hc1_bd, hc2_bd, hc3_bd⟩ := dirk3_stage3_coeffs_bounds
  let uRef : Fin 20 → ℝ := fun j ↦ if j.1 < 10 then 1 else 0
  let L := periodicConservativeRhs (N := 20) 1 (twoPointPeriodicFlux (rusanovFlux id 1))
  let c := dirk3Nu * 4
  let B1 := beNInv c uRef
  let B2 := beNInv c B1
  let B3 := beNInv c B2
  let U0 := beNInv c uRef
  let rhs1 := uRef + ((dirk3Tau2 - dirk3Nu) * 4) • L U0
  let U1 := beNInv c rhs1
  let rhs2 := uRef + (dirk3Beta1 * 4) • L U0 + (dirk3Beta2 * 4) • L U1
  let U2 := beNInv c rhs2
  let U_D : Fin 3 → Fin 20 → ℝ := ![U0, U1, U2]
  let V0 := beNInv (dirk3Nu * 4) uRef
  let V1 := beNInv (((1 - dirk3Nu) / 2) * 4) V0
  let V2 := beNInv (((1 - dirk3Nu) / 2) * 4) V1
  let U_IE : Fin 3 → Fin 20 → ℝ := ![V0, V1, V2]
  obtain ⟨hD_stage, hD_out⟩ := dirk3_finN_stage_solution (by norm_num : (0 : ℝ) < 4) uRef
  obtain ⟨hIE_stage, _⟩ := ieThree_finN_stage_solution (by norm_num : (0 : ℝ) < 4) uRef
  have hU2_comb := dirk3_finN_stage3_linear_comb (by norm_num : (0 : ℝ) < 4) uRef
  have hu_nn : ∀ j : Fin 20, 0 ≤ uRef j := fun j ↦ by dsimp [uRef]; split_ifs <;> norm_num
  have hB1_nn : ∀ j : Fin 20, 0 ≤ B1 j := beNInv_nonneg hc_nn hu_nn
  have hB2_nn : ∀ j : Fin 20, 0 ≤ B2 j := beNInv_nonneg hc_nn hB1_nn
  let u_nat : Fin 20 → ℕ := fun j ↦ if j.1 < 10 then 1000 else 0
  have hu_lo : ∀ j : Fin 20, (u_nat j : ℝ) / 1000 ≤ uRef j := fun j ↦ by
    dsimp [u_nat, uRef]; split_ifs <;> norm_num
  have hu_hi : ∀ j : Fin 20, uRef j ≤ (u_nat j : ℝ) / 1000 := fun j ↦ by
    dsimp [u_nat, uRef]; split_ifs <;> norm_num
  let b1_lo : Fin 20 → ℕ :=
    ![368, 596, 740, 832, 890, 928, 951, 966, 976, 982,
      624, 396, 252, 160, 101, 64, 41, 26, 16, 10]
  let b1_hi : Fin 20 → ℕ :=
    ![374, 605, 752, 845, 904, 942, 966, 981, 991, 997,
      634, 403, 256, 163, 104, 66, 42, 27, 17, 11]
  let b2_lo : Fin 20 → ℕ :=
    ![163, 319, 470, 600, 703, 782, 841, 884, 915, 936,
      821, 665, 513, 384, 280, 201, 142, 100, 69, 47]
  let b2_hi : Fin 20 → ℕ :=
    ![170, 330, 486, 619, 726, 807, 868, 912, 944, 966,
      847, 686, 530, 397, 291, 209, 149, 105, 73, 51]
  let b3_lo : Fin 20 → ℕ :=
    ![135, 201, 298, 406, 512, 608, 691, 759, 813, 855,
      840, 775, 678, 569, 463, 367, 284, 217, 162, 120]
  have hB1_lo : ∀ j : Fin 20, (b1_lo j : ℝ) / 1000 ≤ B1 j :=
    beNInv_lower_of_nat hc_lo hc_hi hu_lo (fun j ↦ by fin_cases j <;> decide)
  have hB1_hi : ∀ j : Fin 20, B1 j ≤ (b1_hi j : ℝ) / 1000 :=
    beNInv_upper_of_nat hc_lo hc_hi hu_nn hu_hi (fun j ↦ by fin_cases j <;> decide)
  have hB2_lo : ∀ j : Fin 20, (b2_lo j : ℝ) / 1000 ≤ B2 j :=
    beNInv_lower_of_nat hc_lo hc_hi hB1_lo (fun j ↦ by fin_cases j <;> decide)
  have hB2_hi : ∀ j : Fin 20, B2 j ≤ (b2_hi j : ℝ) / 1000 :=
    beNInv_upper_of_nat hc_lo hc_hi hB1_nn hB1_hi (fun j ↦ by fin_cases j <;> decide)
  have hB3_lo : ∀ j : Fin 20, (b3_lo j : ℝ) / 1000 ≤ B3 j :=
    beNInv_lower_of_nat hc_lo hc_hi hB2_lo (fun j ↦ by fin_cases j <;> decide)
  have hB1_0 : (368 : ℝ) / 1000 ≤ B1 0 := by simpa [b1_lo] using hB1_lo 0
  have hB2_0 : B2 0 ≤ (170 : ℝ) / 1000 := by simpa [b2_hi] using hB2_hi 0
  have hB3_0 : (135 : ℝ) / 1000 ≤ B3 0 := by simpa [b3_lo] using hB3_lo 0
  have hU2_0_neg : U2 0 < 0 := by
    have h0 : U2 0 =
        (1 - dirk3Beta1 / dirk3Nu +
          (dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu - 1)) * B1 0 +
        (dirk3Beta1 / dirk3Nu +
          (dirk3Beta2 / dirk3Nu) * (1 - 2 * ((dirk3Tau2 - dirk3Nu) / dirk3Nu))) * B2 0 +
        ((dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu)) * B3 0 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hU2_comb 0
    rw [h0]
    nlinarith [hc1_bd.2, hc2_bd.2, hc3_bd.2, hB1_0, hB2_0, hB3_0]
  have hu_anti : ∀ j : Fin 20, uRef (j + 10) = 1 - uRef j := fun j ↦ by
    dsimp [uRef]
    have h10 : ((j + 10 : Fin 20).1 < 10) ↔ ¬ (j.1 < 10) := by
      rw [Fin.val_add]; change (j.1 + 10) % 20 < 10 ↔ ¬ j.1 < 10; omega
    split_ifs with h1 h2 <;> simp_all
  have hB1_anti : ∀ j : Fin 20, B1 (j + 10) = 1 - B1 j := beNInv_anti20 hc_nn hu_anti
  have hB2_anti : ∀ j : Fin 20, B2 (j + 10) = 1 - B2 j := beNInv_anti20 hc_nn hB1_anti
  have hB3_anti : ∀ j : Fin 20, B3 (j + 10) = 1 - B3 j := beNInv_anti20 hc_nn hB2_anti
  have hc_sum :
      (1 - dirk3Beta1 / dirk3Nu +
        (dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu - 1)) +
      (dirk3Beta1 / dirk3Nu +
        (dirk3Beta2 / dirk3Nu) * (1 - 2 * ((dirk3Tau2 - dirk3Nu) / dirk3Nu))) +
      ((dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu)) = 1 := by ring
  have hU2_10 : U2 10 = 1 - U2 0 := by
    have h10 := congrFun hU2_comb 10
    have h0 := congrFun hU2_comb 0
    change U2 10 = _ at h10; change U2 0 = _ at h0
    dsimp only [B1, B2, B3, c] at hB1_anti hB2_anti hB3_anti
    have h10_eq : (0 : Fin 20) + 10 = 10 := by decide
    have hb1 := hB1_anti 0; rw [h10_eq] at hb1
    have hb2 := hB2_anti 0; rw [h10_eq] at hb2
    have hb3 := hB3_anti 0; rw [h10_eq] at hb3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h10 h0
    rw [hb1, hb2, hb3] at h10
    linear_combination h10 + h0 + hc_sum
  have htv_u : periodicTotalVariation uRef = 2 := by
    rw [periodicTotalVariation_def]
    have hsum : (∑ j : Fin 20, |uRef (periodicNext j) - uRef j|) =
        ((∑ j : Fin 20, if j.1 = 9 ∨ j.1 = 19 then 1 else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      fin_cases j <;> simp [uRef, periodicNext_val]
    rw [hsum, show (∑ j : Fin 20, if j.1 = 9 ∨ j.1 = 19 then 1 else 0) = 2 by decide]
    norm_num
  have htv_lt : periodicTotalVariation uRef <
      periodicTotalVariation (dirk3Tableau.stageOut L 4 uRef U_D) := by
    rw [hD_out, htv_u]
    have hge := periodicTotalVariation_ge_two_sub_fin20 U2
    rw [hU2_10] at hge
    linarith
  have hs1 : globalTvSensor uRef (dirk3Tableau.stageOut L 4 uRef U_D) = 1 :=
    (globalTvSensor_eq_one_iff _ _).mpr htv_lt.le
  have hupd : ∀ v : Fin 20 → ℝ,
      globalTimeLimitedUpdate uRef (dirk3Tableau.stageOut L 4 uRef U_D) v = v := fun v ↦ by
    rw [globalTimeLimitedUpdate_def, hs1]; norm_num
  have htv_ie : periodicTotalVariation
      (globalTimeLimitedUpdate uRef (dirk3Tableau.stageOut L 4 uRef U_D)
        (ieThreeTableau.stageOut L 4 uRef U_IE)) ≤ periodicTotalVariation uRef := by
    rw [hupd]
    exact (ieThreeTableau_periodic_rusanov_tvd_and_bounds
      (f := id) (aMax := 1) (α := 1) (dx := 1) (dt := 4)
      (fun a b ↦ by simp) le_rfl one_pos (by norm_num) hIE_stage).1
  exact ⟨uRef, U_D, U_IE, hD_stage, hIE_stage, htv_lt, hs1, hupd, htv_ie⟩

private lemma globalTimeLimited_accept_branch_fin4 :
    let uCurr : Fin 4 → ℝ := ![1, 0, 0, 0]
    let L := periodicConservativeRhs (N := 4) 1 (twoPointPeriodicFlux (rusanovFlux id 1))
    ∃ U : Fin 3 → Fin 4 → ℝ,
      let uDirk3 := dirk3Tableau.stageOut L 4 uCurr U
      dirk3Tableau.IsStageSolution L 4 uCurr U ∧
      periodicTotalVariation uDirk3 < periodicTotalVariation uCurr ∧
      globalTvSensor uCurr uDirk3 = 0 ∧
      ∀ uIE3 : Fin 4 → ℝ, globalTimeLimitedUpdate uCurr uDirk3 uIE3 = uDirk3 := by
  intro uCurr L
  have hnu_lo : (0.4358665 : ℝ) < dirk3Nu := lt_trans (by norm_num) dirk3Nu_gt
  have hnu_hi : dirk3Nu < (0.4358666 : ℝ) := lt_trans dirk3Nu_lt (by norm_num)
  have hc_lo : (1743 : ℝ) / 1000 ≤ dirk3Nu * 4 := by linarith
  have hc_hi : dirk3Nu * 4 ≤ 1744 / 1000 := by linarith
  have hc_nn : 0 ≤ dirk3Nu * 4 := (mul_pos dirk3Nu_pos (by norm_num : (0 : ℝ) < 4)).le
  obtain ⟨hc1_bd, hc2_bd, hc3_bd⟩ := dirk3_stage3_coeffs_bounds
  let c := dirk3Nu * 4
  let B1 := beNInv c uCurr
  let B2 := beNInv c B1
  let B3 := beNInv c B2
  let U0 := beNInv c uCurr
  let rhs1 := uCurr + ((dirk3Tau2 - dirk3Nu) * 4) • L U0
  let U1 := beNInv c rhs1
  let rhs2 := uCurr + (dirk3Beta1 * 4) • L U0 + (dirk3Beta2 * 4) • L U1
  let U2 := beNInv c rhs2
  let U : Fin 3 → Fin 4 → ℝ := ![U0, U1, U2]
  obtain ⟨hstage, hout⟩ := dirk3_finN_stage_solution (by norm_num : (0 : ℝ) < 4) uCurr
  have hU2_comb := dirk3_finN_stage3_linear_comb (by norm_num : (0 : ℝ) < 4) uCurr
  have hu_nn : ∀ j : Fin 4, 0 ≤ uCurr j := fun j ↦ by fin_cases j <;> norm_num [uCurr]
  have hB1_nn : ∀ j : Fin 4, 0 ≤ B1 j := beNInv_nonneg hc_nn hu_nn
  have hB2_nn : ∀ j : Fin 4, 0 ≤ B2 j := beNInv_nonneg hc_nn hB1_nn
  let u_nat : Fin 4 → ℕ := ![1000, 0, 0, 0]
  have hu_lo : ∀ j : Fin 4, (u_nat j : ℝ) / 1000 ≤ uCurr j := fun j ↦ by
    fin_cases j <;> norm_num [u_nat, uCurr]
  have hu_hi : ∀ j : Fin 4, uCurr j ≤ (u_nat j : ℝ) / 1000 := fun j ↦ by
    fin_cases j <;> norm_num [u_nat, uCurr]
  let b1_lo : Fin 4 → ℕ := ![435, 276, 175, 111]
  let b1_hi : Fin 4 → ℕ := ![437, 278, 177, 112]
  let b2_lo : Fin 4 → ℕ := ![281, 279, 241, 193]
  let b2_hi : Fin 4 → ℕ := ![284, 282, 244, 196]
  let b3_lo : Fin 4 → ℕ := ![249, 259, 252, 230]
  let b3_hi : Fin 4 → ℕ := ![253, 264, 257, 235]
  have hB1_lo : ∀ j : Fin 4, (b1_lo j : ℝ) / 1000 ≤ B1 j :=
    beNInv_lower_of_nat hc_lo hc_hi hu_lo (by decide)
  have hB1_hi : ∀ j : Fin 4, B1 j ≤ (b1_hi j : ℝ) / 1000 :=
    beNInv_upper_of_nat hc_lo hc_hi hu_nn hu_hi (by decide)
  have hB2_lo : ∀ j : Fin 4, (b2_lo j : ℝ) / 1000 ≤ B2 j :=
    beNInv_lower_of_nat hc_lo hc_hi hB1_lo (by decide)
  have hB2_hi : ∀ j : Fin 4, B2 j ≤ (b2_hi j : ℝ) / 1000 :=
    beNInv_upper_of_nat hc_lo hc_hi hB1_nn hB1_hi (by decide)
  have hB3_lo : ∀ j : Fin 4, (b3_lo j : ℝ) / 1000 ≤ B3 j :=
    beNInv_lower_of_nat hc_lo hc_hi hB2_lo (by decide)
  have hB3_hi : ∀ j : Fin 4, B3 j ≤ (b3_hi j : ℝ) / 1000 :=
    beNInv_upper_of_nat hc_lo hc_hi hB2_nn hB2_hi (by decide)
  have hU2_bdd : ∀ j : Fin 4, U2 j ∈ Set.Icc (0 : ℝ) 0.4 := fun j ↦ by
    have hj := congrFun hU2_comb j
    change U2 j = _ at hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    have hb1l := hB1_lo j; have hb1h := hB1_hi j
    have hb2l := hB2_lo j; have hb2h := hB2_hi j
    have hb3l := hB3_lo j; have hb3h := hB3_hi j
    dsimp only [B1, B2, B3, c] at hb1l hb1h hb2l hb2h hb3l hb3h
    set c1 := 1 - dirk3Beta1 / dirk3Nu +
      (dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu - 1)
    set c2 := dirk3Beta1 / dirk3Nu +
      (dirk3Beta2 / dirk3Nu) * (1 - 2 * ((dirk3Tau2 - dirk3Nu) / dirk3Nu))
    set c3 := (dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu)
    have hc1' : c1 ∈ Set.Icc (-1.26 : ℝ) (-1.25) := hc1_bd
    have hc2' : c2 ∈ Set.Icc (3.20 : ℝ) 3.21 := hc2_bd
    have hc3' : c3 ∈ Set.Icc (-0.96 : ℝ) (-0.95) := hc3_bd
    set x1 := beNInv (dirk3Nu * 4) uCurr j
    set x2 := beNInv (dirk3Nu * 4) (beNInv (dirk3Nu * 4) uCurr) j
    set x3 := beNInv (dirk3Nu * 4) (beNInv (dirk3Nu * 4) (beNInv (dirk3Nu * 4) uCurr)) j
    change (b1_lo j : ℝ) / 1000 ≤ x1 at hb1l
    change x1 ≤ (b1_hi j : ℝ) / 1000 at hb1h
    change (b2_lo j : ℝ) / 1000 ≤ x2 at hb2l
    change x2 ≤ (b2_hi j : ℝ) / 1000 at hb2h
    change (b3_lo j : ℝ) / 1000 ≤ x3 at hb3l
    change x3 ≤ (b3_hi j : ℝ) / 1000 at hb3h
    rw [hj]
    change c1 * x1 + c2 * x2 + c3 * x3 ∈ Set.Icc (0 : ℝ) 0.4
    fin_cases j <;>
      (norm_num [b1_lo, b1_hi, b2_lo, b2_hi, b3_lo, b3_hi] at hb1l hb1h hb2l hb2h hb3l hb3h;
       constructor <;> nlinarith [hc1'.1, hc1'.2, hc2'.1, hc2'.2, hc3'.1, hc3'.2])
  have htv_u : periodicTotalVariation uCurr = 2 := by
    rw [periodicTotalVariation_def, Fin.sum_univ_four, pNext (0 : Fin 4) 1, pNext (1 : Fin 4) 2,
      pNext (2 : Fin 4) 3, pNext (3 : Fin 4) 0]
    norm_num [uCurr]
  have htv_fn : ∀ w : Fin 4 → ℝ, (∀ j : Fin 4, w j ∈ Set.Icc (0 : ℝ) 0.4) →
      periodicTotalVariation w ≤ 1.6 := fun w hw ↦ by
    have h0 := hw 0; have h1 := hw 1; have h2 := hw 2; have h3 := hw 3
    rw [periodicTotalVariation_def, Fin.sum_univ_four, pNext (0 : Fin 4) 1, pNext (1 : Fin 4) 2,
      pNext (2 : Fin 4) 3, pNext (3 : Fin 4) 0]
    have h01 : |w 1 - w 0| ≤ 0.4 :=
      abs_sub_le_iff.mpr ⟨by linarith [h1.2, h0.1], by linarith [h0.2, h1.1]⟩
    have h12 : |w 2 - w 1| ≤ 0.4 :=
      abs_sub_le_iff.mpr ⟨by linarith [h2.2, h1.1], by linarith [h1.2, h2.1]⟩
    have h23 : |w 3 - w 2| ≤ 0.4 :=
      abs_sub_le_iff.mpr ⟨by linarith [h3.2, h2.1], by linarith [h2.2, h3.1]⟩
    have h30 : |w 0 - w 3| ≤ 0.4 :=
      abs_sub_le_iff.mpr ⟨by linarith [h0.2, h3.1], by linarith [h3.2, h0.1]⟩
    linarith
  have htv_U2 : periodicTotalVariation (dirk3Tableau.stageOut L 4 uCurr U) ≤ 1.6 := by
    rw [hout]; exact htv_fn U2 hU2_bdd
  have htv_lt : periodicTotalVariation (dirk3Tableau.stageOut L 4 uCurr U) <
      periodicTotalVariation uCurr := by linarith
  have hs0 : globalTvSensor uCurr (dirk3Tableau.stageOut L 4 uCurr U) = 0 :=
    (globalTvSensor_eq_zero_iff _ _).mpr htv_lt
  exact ⟨U, hstage, htv_lt, hs0, fun uIE3 ↦ by rw [globalTimeLimitedUpdate_def, hs0]; simp⟩

/-- **Section 4.4 Restart & Order-Reduction Witness (`main.tex:375`)**:
1. `ieThreeTableau` (`θ = 0`) is order 1 (`IsOrderOne`) and strictly fails order 2 (`¬ IsOrderTwo`),
   whereas `dirk3Tableau` (`θ = 1`) is order 3 (`IsOrderThree`).
2. **Restart branch (TV blowup on a full `dirk3Tableau` step)**: on `Fin 20` with unit-speed upwind
   Rusanov operator `L₂₀ := periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))`
   and `dt = 4`, there exist initial data `uRef : Fin 20 → ℝ` and stage solutions `U_D`, `U_IE`
   for `dirk3Tableau` and `ieThreeTableau` such that the full `dirk3Tableau` update
   `uOsc := dirk3Tableau.stageOut L₂₀ 4 uRef U_D` strictly increases periodic total variation
   (`periodicTotalVariation uRef < periodicTotalVariation uOsc`), forcing
   `globalTvSensor uRef uOsc = 1` and triggering the `IE-IE-IE` fallback
   `globalTimeLimitedUpdate uRef uOsc uIE3 = uIE3` (which restores TVD at the cost of first-order
   reduction).
3. **Acceptance branch**: on `Fin 4` with `uCurr = ![1, 0, 0, 0]`, `L₄`, and `dt = 4`, the full
   `dirk3Tableau` step `uDirk3 := dirk3Tableau.stageOut L₄ 4 uCurr U` strictly reduces total
   variation (`periodicTotalVariation uDirk3 < periodicTotalVariation uCurr`), so
   `globalTvSensor uCurr uDirk3 = 0` and `globalTimeLimitedUpdate uCurr uDirk3 uIE3 = uDirk3`. -/
theorem globalTimeLimited_restart_and_order_reduction_witness :
    ieThreeTableau.IsOrderOne ∧ ¬ ieThreeTableau.IsOrderTwo ∧ dirk3Tableau.IsOrderThree ∧
      (∃ (uRef : Fin 20 → ℝ) (U_D U_IE : Fin 3 → Fin 20 → ℝ),
        let L := periodicConservativeRhs (N := 20) 1 (twoPointPeriodicFlux (rusanovFlux id 1))
        let uOsc := dirk3Tableau.stageOut L 4 uRef U_D
        let uIE3 := ieThreeTableau.stageOut L 4 uRef U_IE
        dirk3Tableau.IsStageSolution L 4 uRef U_D ∧
        ieThreeTableau.IsStageSolution L 4 uRef U_IE ∧
        periodicTotalVariation uRef < periodicTotalVariation uOsc ∧
        globalTvSensor uRef uOsc = 1 ∧
        (∀ v : Fin 20 → ℝ, globalTimeLimitedUpdate uRef uOsc v = v) ∧
        periodicTotalVariation (globalTimeLimitedUpdate uRef uOsc uIE3) ≤
          periodicTotalVariation uRef) ∧
      (let uCurr : Fin 4 → ℝ := ![1, 0, 0, 0]
       let L := periodicConservativeRhs (N := 4) 1 (twoPointPeriodicFlux (rusanovFlux id 1))
       ∃ U : Fin 3 → Fin 4 → ℝ,
         let uDirk3 := dirk3Tableau.stageOut L 4 uCurr U
         dirk3Tableau.IsStageSolution L 4 uCurr U ∧
         periodicTotalVariation uDirk3 < periodicTotalVariation uCurr ∧
         globalTvSensor uCurr uDirk3 = 0 ∧
         ∀ uIE3 : Fin 4 → ℝ, globalTimeLimitedUpdate uCurr uDirk3 uIE3 = uDirk3) := by
  have hO1 : ieThreeTableau.IsOrderOne :=
    uniformThetaTableau_zero ▸ uniformThetaTableau_isOrderOne 0
  have hnotO2 : ¬ ieThreeTableau.IsOrderTwo := by
    rw [← uniformThetaTableau_zero, uniformThetaTableau_isOrderTwo_iff]; norm_num
  exact ⟨hO1, hnotO2, dirk3Tableau_isOrderThree,
    globalTimeLimited_restart_branch_fin20, globalTimeLimited_accept_branch_fin4⟩

end GlobalTimeLimiting

end Papers.arxiv_2210_14075
