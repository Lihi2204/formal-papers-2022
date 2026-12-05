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

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Mobile-Immobile Fractional PDE and Discrete Grid Operators

Formalization of the uniform space-time discretization, the continuous time-variable fractional
mobile-immobile advection-dispersion initial-boundary value problem, and the discrete finite
difference operators, inner products, and norms from Sections 1 and 2 of Eric Ngondiep
(`arXiv:2205.05077v1`).

## Main declarations

- **Grid & continuous PDE**: `gridStepX`, `gridStepT`, `gridNodeX`, `gridNodeHalfT`,
  `gridNodeTShift`, `continuousAdvDiffOp`, `IsBoundedContDiff63On`, `IsMobileImmobilePdeSolOn`.
- **Discrete difference operators**: `valAt`, `sampleGrid`, `halfStepTimeDiff`, `initAlphaTimeDiff`,
  `spaceForwardDiff`, `spaceBackwardDiff`, `centralSecondDiff`, `fourthOrderSecondDiff`,
  `fourthOrderFirstDiff`, `discreteAdvDiffOp`, `HasHomogeneousTwoLayerBC`, and stencil bridges to
  `NumericalAnalysis.evenCenteredDiff` and `NumericalAnalysis.centeredAdvectionDiff4`.
- **Discrete inner products & norms**: `gridInner`, `gridNormSq`, `gridNorm`, `gridGradInner`,
  `gridGradNormSq`, `gridGradNorm`, `gridMaxNorm`, Cauchy–Schwarz inequalities, triangle and reverse
  triangle inequalities, and `gridGradInner_eq_backward_sum`.

## Source correspondence

- `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex`:
  - Section 1 (`\label{1}`–`\label{4}`): `continuousAdvDiffOp`, `IsMobileImmobilePdeSolOn`
    (expressed via `MeasureTheory.caputoDeriv`).
  - Section 2 (`\label{2a}`, `\label{dn}`, `\label{sp}`, `\label{16a}`, `\label{23a}`–`\label{24a}`,
    `\label{44}`): `gridStepX`, `gridStepT`, `gridNodeX`, `gridNodeHalfT`, `gridNodeTShift`,
    `IsBoundedContDiff63On`, `halfStepTimeDiff`, `initAlphaTimeDiff`, `spaceForwardDiff`,
    `spaceBackwardDiff`, `centralSecondDiff`, `fourthOrderSecondDiff`, `fourthOrderFirstDiff`,
    `discreteAdvDiffOp`, `gridInner`, `gridNorm`, `gridGradInner`, `gridGradNorm`, `gridMaxNorm`,
    `gridGradInner_eq_backward_sum`.

## Formalization notes

Equation `\label{4}` prints `\Gamma(1 - \lambda)` in the prefactor of `cD_{0t}^{\beta(x, t)} u`, a
notational holdover for `\Gamma(1 - \beta(x, t))` (as used in Section 2); `IsMobileImmobilePdeSolOn`
uses `MeasureTheory.caputoDeriv (\beta x t) 0`.
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped ContDiff Topology

/-! ### 1. Uniform Space-Time Grid & Continuous Fractional PDE -/

section GridAndContinuousPde

/-- Uniform spatial step size `h = (L - L₀) / M` on `[L₀, L]` with `M` subintervals. -/
def gridStepX (L₀ L : ℝ) (M : ℕ) : ℝ := (L - L₀) / M

lemma gridStepX_def (L₀ L : ℝ) (M : ℕ) : gridStepX L₀ L M = (L - L₀) / M := by rfl

lemma gridStepX_pos {L₀ L : ℝ} {M : ℕ} (hL : L₀ < L) (hM : 0 < M) : 0 < gridStepX L₀ L M :=
  div_pos (sub_pos.mpr hL) (Nat.cast_pos.mpr hM)

lemma gridStepX_nonneg {L₀ L : ℝ} {M : ℕ} (hL : L₀ ≤ L) : 0 ≤ gridStepX L₀ L M :=
  div_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg M)

lemma mul_gridStepX {L₀ L : ℝ} {M : ℕ} (hM : 0 < M) :
    (M : ℝ) * gridStepX L₀ L M = L - L₀ := by
  rw [gridStepX_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

/-- Uniform temporal step size `k = T / N` on `[0, T]` with `N` time steps. -/
def gridStepT (T : ℝ) (N : ℕ) : ℝ := T / N

lemma gridStepT_def (T : ℝ) (N : ℕ) : gridStepT T N = T / N := by rfl

lemma gridStepT_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : 0 < gridStepT T N :=
  div_pos hT (Nat.cast_pos.mpr hN)

lemma gridStepT_nonneg {T : ℝ} {N : ℕ} (hT : 0 ≤ T) : 0 ≤ gridStepT T N :=
  div_nonneg hT (Nat.cast_nonneg N)

lemma mul_gridStepT {T : ℝ} {N : ℕ} (hN : 0 < N) : (N : ℝ) * gridStepT T N = T := by
  rw [gridStepT_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Spatial grid node `x_j = L₀ + j * h`. -/
def gridNodeX (L₀ h : ℝ) (j : ℕ) : ℝ := L₀ + (j : ℝ) * h

lemma gridNodeX_def (L₀ h : ℝ) (j : ℕ) : gridNodeX L₀ h j = L₀ + (j : ℝ) * h := by rfl

@[simp, grind =] lemma gridNodeX_zero (L₀ h : ℝ) : gridNodeX L₀ h 0 = L₀ := by
  simp [gridNodeX_def]

lemma gridNodeX_last {L₀ L : ℝ} {M : ℕ} (hM : 0 < M) :
    gridNodeX L₀ (gridStepX L₀ L M) M = L := by
  rw [gridNodeX_def, mul_gridStepX hM]; ring

lemma gridNodeX_succ (L₀ h : ℝ) (j : ℕ) : gridNodeX L₀ h (j + 1) = gridNodeX L₀ h j + h := by
  simp only [gridNodeX_def, Nat.cast_add, Nat.cast_one]; ring

lemma gridNodeX_mem_Icc {L₀ L : ℝ} {M j : ℕ} (hL : L₀ ≤ L) (hM : 0 < M) (hj : j ≤ M) :
    gridNodeX L₀ (gridStepX L₀ L M) j ∈ Set.Icc L₀ L := by
  rw [Set.mem_Icc, gridNodeX_def, gridStepX_def]
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hstep : 0 ≤ (L - L₀) / M := div_nonneg (sub_nonneg.mpr hL) hM'.le
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hstep), ?_⟩
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hstep,
    mul_div_cancel₀ (L - L₀) hM'.ne']

lemma gridNodeX_mem_Ioo {L₀ L : ℝ} {M j : ℕ} (hL : L₀ < L) (hj0 : 0 < j) (hjM : j < M) :
    gridNodeX L₀ (gridStepX L₀ L M) j ∈ Set.Ioo L₀ L := by
  rw [Set.mem_Ioo, gridNodeX_def, gridStepX_def]
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_trans hj0 hjM)
  have hstep : 0 < (L - L₀) / M := div_pos (sub_pos.mpr hL) hM'
  refine ⟨lt_add_of_pos_right L₀ (mul_pos (Nat.cast_pos.mpr hj0) hstep), ?_⟩
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjM) hstep,
    mul_div_cancel₀ (L - L₀) hM'.ne']

/-- Five-point spatial stencil coordinate identities around `gridNodeX L₀ h j` for `2 ≤ j`. -/
lemma gridNodeX_stencil_shifts {L₀ h : ℝ} {j : ℕ} (hj2 : 2 ≤ j) :
    gridNodeX L₀ h (j + 1) = gridNodeX L₀ h j + h ∧
    gridNodeX L₀ h (j + 2) = gridNodeX L₀ h j + 2 * h ∧
    gridNodeX L₀ h (j - 1) = gridNodeX L₀ h j - h ∧
    gridNodeX L₀ h (j - 2) = gridNodeX L₀ h j - 2 * h :=
  ⟨gridNodeX_succ L₀ h j,
    by rw [gridNodeX_def, gridNodeX_def, Nat.cast_add, Nat.cast_ofNat]; ring,
    by rw [gridNodeX_def, gridNodeX_def, Nat.cast_sub (by omega)]; push_cast; ring,
    by rw [gridNodeX_def, gridNodeX_def, Nat.cast_sub hj2]; push_cast; ring⟩

/-- Half-step temporal grid node `t_{m/2} = (m / 2) * k`. -/
def gridNodeHalfT (k : ℝ) (m : ℕ) : ℝ := (m : ℝ) / 2 * k

lemma gridNodeHalfT_def (k : ℝ) (m : ℕ) : gridNodeHalfT k m = (m : ℝ) / 2 * k := by rfl

@[simp, grind =] lemma gridNodeHalfT_zero (k : ℝ) : gridNodeHalfT k 0 = 0 := by
  simp [gridNodeHalfT_def]

lemma gridNodeHalfT_succ (k : ℝ) (m : ℕ) : gridNodeHalfT k (m + 1) = gridNodeHalfT k m + k / 2 := by
  rw [gridNodeHalfT_def, gridNodeHalfT_def, Nat.cast_add, Nat.cast_one]; ring

lemma gridNodeHalfT_two_mul (k : ℝ) (n : ℕ) : gridNodeHalfT k (2 * n) = (n : ℝ) * k := by
  rw [gridNodeHalfT_def, Nat.cast_mul, Nat.cast_ofNat]; ring

lemma gridNodeHalfT_mem_Icc {T : ℝ} {N m : ℕ} (hT : 0 ≤ T) (hN : 0 < N) (hm : m ≤ 2 * N) :
    gridNodeHalfT (gridStepT T N) m ∈ Set.Icc 0 T := by
  rw [Set.mem_Icc, gridNodeHalfT_def, gridStepT_def]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk : 0 ≤ T / N := div_nonneg hT hN'.le
  have hm' : (m : ℝ) / 2 ≤ N := by
    have hc : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm
    linarith
  refine ⟨mul_nonneg (by positivity) hk, ?_⟩
  calc (m : ℝ) / 2 * (T / N) ≤ N * (T / N) := mul_le_mul_of_nonneg_right hm' hk
    _ = T := mul_div_cancel₀ _ hN'.ne'

/-- Shifted temporal grid node `t_{m/2 + α} = (m / 2 + α) * k`. -/
def gridNodeTShift (k α : ℝ) (m : ℕ) : ℝ := ((m : ℝ) / 2 + α) * k

lemma gridNodeTShift_def (k α : ℝ) (m : ℕ) : gridNodeTShift k α m = ((m : ℝ) / 2 + α) * k := by rfl

@[simp, grind =] lemma gridNodeTShift_zero (k α : ℝ) : gridNodeTShift k α 0 = α * k := by
  simp [gridNodeTShift_def]

lemma gridNodeTShift_eq_add (k α : ℝ) (m : ℕ) :
    gridNodeTShift k α m = gridNodeHalfT k m + α * k := by
  rw [gridNodeTShift_def, gridNodeHalfT_def]; ring

lemma gridNodeTShift_succ (k α : ℝ) (m : ℕ) :
    gridNodeTShift k α (m + 1) = gridNodeTShift k α m + k / 2 := by
  rw [gridNodeTShift_def, gridNodeTShift_def, Nat.cast_add, Nat.cast_one]; ring

lemma gridNodeTShift_mem_Ioc {T T_ext α : ℝ} {N m : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hα : 0 < α) (hm : m ≤ 2 * N) (hExt : T + α * gridStepT T N ≤ T_ext) :
    gridNodeTShift (gridStepT T N) α m ∈ Set.Ioc 0 T_ext := by
  refine ⟨by rw [gridNodeTShift_def]; have := gridStepT_pos hT hN; positivity, ?_⟩
  rw [gridNodeTShift_eq_add]; linarith [(gridNodeHalfT_mem_Icc hT.le hN hm).2]

/-- Continuous spatial advection-dispersion differential operator
`L u(x, t) = u_{xx}(x, t) - u_x(x, t)`. -/
def continuousAdvDiffOp (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (deriv (fun y ↦ u y t)) x - deriv (fun y ↦ u y t) x

lemma continuousAdvDiffOp_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    continuousAdvDiffOp u x t = deriv (deriv (fun y ↦ u y t)) x - deriv (fun y ↦ u y t) x := by rfl

lemma continuousAdvDiffOp_eq_iteratedDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    continuousAdvDiffOp u x t =
      iteratedDeriv 2 (fun y ↦ u y t) x - iteratedDeriv 1 (fun y ↦ u y t) x := by
  rw [continuousAdvDiffOp_def, iteratedDeriv_succ, iteratedDeriv_one]

/-- Uniformly bounded `C^{6,3}` space-time regularity predicate on `[L₀, L] × [0, T_ext]` with
derivative bound `B ≥ 0`. -/
def IsBoundedContDiff63On (L₀ L T_ext : ℝ) (u : ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ (∀ t ∈ Set.Icc 0 T_ext, ContDiffOn ℝ 6 (fun y ↦ u y t) (Set.Icc L₀ L)) ∧
  (∀ t ∈ Set.Icc 0 T_ext, ∀ x ∈ Set.Icc L₀ L, ∀ r ≤ 6, |iteratedDeriv r (fun y ↦ u y t) x| ≤ B) ∧
  (∀ x ∈ Set.Icc L₀ L, ContDiffOn ℝ 3 (fun t' ↦ u x t') (Set.Icc 0 T_ext)) ∧
  (∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, ∀ s ≤ 3, |iteratedDeriv s (fun t' ↦ u x t') t| ≤ B) ∧
  (∀ r ≤ 2, ∀ x ∈ Set.Icc L₀ L,
    ContDiffOn ℝ 2 (fun t' ↦ iteratedDeriv r (fun y ↦ u y t') x) (Set.Icc 0 T_ext)) ∧
  (∀ r ≤ 2, ∀ s ≤ 2, ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext,
    |iteratedDeriv s (fun t' ↦ iteratedDeriv r (fun y ↦ u y t') x) t| ≤ B)

@[simp, grind =] lemma isBoundedContDiff63On_iff (L₀ L T_ext : ℝ) (u : ℝ → ℝ → ℝ) (B : ℝ) :
    IsBoundedContDiff63On L₀ L T_ext u B ↔
      0 ≤ B ∧ (∀ t ∈ Set.Icc 0 T_ext, ContDiffOn ℝ 6 (fun y ↦ u y t) (Set.Icc L₀ L)) ∧
      (∀ t ∈ Set.Icc 0 T_ext, ∀ x ∈ Set.Icc L₀ L, ∀ r ≤ 6,
        |iteratedDeriv r (fun y ↦ u y t) x| ≤ B) ∧
      (∀ x ∈ Set.Icc L₀ L, ContDiffOn ℝ 3 (fun t' ↦ u x t') (Set.Icc 0 T_ext)) ∧
      (∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, ∀ s ≤ 3,
        |iteratedDeriv s (fun t' ↦ u x t') t| ≤ B) ∧
      (∀ r ≤ 2, ∀ x ∈ Set.Icc L₀ L,
        ContDiffOn ℝ 2 (fun t' ↦ iteratedDeriv r (fun y ↦ u y t') x) (Set.Icc 0 T_ext)) ∧
      (∀ r ≤ 2, ∀ s ≤ 2, ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext,
        |iteratedDeriv s (fun t' ↦ iteratedDeriv r (fun y ↦ u y t') x) t| ≤ B) := by rfl

section
variable {L₀ L T_ext : ℝ} {u : ℝ → ℝ → ℝ} {B : ℝ}

lemma IsBoundedContDiff63On.nonneg (hu : IsBoundedContDiff63On L₀ L T_ext u B) : 0 ≤ B := hu.1

lemma IsBoundedContDiff63On.spatial_contDiffOn (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T_ext) :
    ContDiffOn ℝ 6 (fun y ↦ u y t) (Set.Icc L₀ L) := hu.2.1 t ht

lemma IsBoundedContDiff63On.abs_spatial_le (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T_ext) {x : ℝ} (hx : x ∈ Set.Icc L₀ L) {r : ℕ} (hr : r ≤ 6) :
    |iteratedDeriv r (fun y ↦ u y t) x| ≤ B := hu.2.2.1 t ht x hx r hr

lemma IsBoundedContDiff63On.temporal_contDiffOn (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    {x : ℝ} (hx : x ∈ Set.Icc L₀ L) : ContDiffOn ℝ 3 (fun t' ↦ u x t') (Set.Icc 0 T_ext) :=
  hu.2.2.2.1 x hx

lemma IsBoundedContDiff63On.abs_temporal_le (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    {x : ℝ} (hx : x ∈ Set.Icc L₀ L) {t : ℝ} (ht : t ∈ Set.Icc 0 T_ext) {s : ℕ} (hs : s ≤ 3) :
    |iteratedDeriv s (fun t' ↦ u x t') t| ≤ B := hu.2.2.2.2.1 x hx t ht s hs

lemma IsBoundedContDiff63On.mixed_contDiffOn (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    {r : ℕ} (hr : r ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc L₀ L) :
    ContDiffOn ℝ 2 (fun t' ↦ iteratedDeriv r (fun y ↦ u y t') x) (Set.Icc 0 T_ext) :=
  hu.2.2.2.2.2.1 r hr x hx

lemma IsBoundedContDiff63On.abs_mixed_le (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    {r s : ℕ} (hr : r ≤ 2) (hs : s ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc L₀ L) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T_ext) :
    |iteratedDeriv s (fun t' ↦ iteratedDeriv r (fun y ↦ u y t') x) t| ≤ B :=
  hu.2.2.2.2.2.2 r hr s hs x hx t ht
end

/-- Classical solution predicate for the time-variable fractional mobile-immobile
advection-dispersion initial-boundary value problem on `[L₀, L] × [0, T_ext]`. -/
def IsMobileImmobilePdeSolOn (L₀ L T_ext : ℝ) (β f : ℝ → ℝ → ℝ)
    (u₀ g₁ g₂ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo L₀ L, ∀ t ∈ Set.Ioc 0 T_ext, 0 < β x t ∧ β x t < 1 ∧
    deriv (fun s ↦ u x s) t =
      -caputoDeriv (β x t) 0 (fun s ↦ u x s) t + continuousAdvDiffOp u x t + f x t) ∧
  (∀ x ∈ Set.Icc L₀ L, u x 0 = u₀ x) ∧ (∀ t ∈ Set.Icc 0 T_ext, u L₀ t = g₁ t ∧ u L t = g₂ t)

@[simp, grind =] lemma isMobileImmobilePdeSolOn_iff (L₀ L T_ext : ℝ) (β f : ℝ → ℝ → ℝ)
    (u₀ g₁ g₂ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u ↔
      (∀ x ∈ Set.Ioo L₀ L, ∀ t ∈ Set.Ioc 0 T_ext, 0 < β x t ∧ β x t < 1 ∧
        deriv (fun s ↦ u x s) t =
          -caputoDeriv (β x t) 0 (fun s ↦ u x s) t + continuousAdvDiffOp u x t + f x t) ∧
      (∀ x ∈ Set.Icc L₀ L, u x 0 = u₀ x) ∧
      (∀ t ∈ Set.Icc 0 T_ext, u L₀ t = g₁ t ∧ u L t = g₂ t) := by rfl

section
variable {L₀ L T_ext : ℝ} {β f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

lemma IsMobileImmobilePdeSolOn.pde_eq (h : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u)
    {x : ℝ} (hx : x ∈ Set.Ioo L₀ L) {t : ℝ} (ht : t ∈ Set.Ioc 0 T_ext) : 0 < β x t ∧ β x t < 1 ∧
    deriv (fun s ↦ u x s) t =
      -caputoDeriv (β x t) 0 (fun s ↦ u x s) t + continuousAdvDiffOp u x t + f x t :=
  h.1 x hx t ht

lemma IsMobileImmobilePdeSolOn.ic_eq (h : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u)
    {x : ℝ} (hx : x ∈ Set.Icc L₀ L) : u x 0 = u₀ x := h.2.1 x hx

lemma IsMobileImmobilePdeSolOn.bc_eq (h : IsMobileImmobilePdeSolOn L₀ L T_ext β f u₀ g₁ g₂ u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T_ext) : u L₀ t = g₁ t ∧ u L t = g₂ t := h.2.2 t ht
end

end GridAndContinuousPde

/-! ### 2. Discrete Difference Operators, Inner Products, and Grid Norms -/

section DiscreteOpsAndNorms

/-- Totalized nodal evaluation of `v : Fin (M + 1) → ℝ` at index `j : ℕ`, returning `0`
when `j > M`. -/
def valAt {M : ℕ} (v : Fin (M + 1) → ℝ) (j : ℕ) : ℝ := if hj : j < M + 1 then v ⟨j, hj⟩ else 0

lemma valAt_def {M : ℕ} (v : Fin (M + 1) → ℝ) (j : ℕ) :
    valAt v j = if hj : j < M + 1 then v ⟨j, hj⟩ else 0 := by rfl

lemma valAt_of_le {M : ℕ} (v : Fin (M + 1) → ℝ) {j : ℕ} (hj : j ≤ M) :
    valAt v j = v ⟨j, Nat.lt_succ_of_le hj⟩ := by rw [valAt_def]; split_ifs <;> [rfl; omega]

@[simp, grind =] lemma valAt_fin {M : ℕ} (v : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    valAt v j.1 = v j := valAt_of_le v (Nat.le_of_lt_succ j.isLt)

@[simp] lemma valAt_zero (M j : ℕ) : valAt (0 : Fin (M + 1) → ℝ) j = 0 := by
  rw [valAt_def]; split_ifs <;> rfl

@[simp] lemma valAt_add {M : ℕ} (u v : Fin (M + 1) → ℝ) (j : ℕ) :
    valAt (u + v) j = valAt u j + valAt v j := by
  rw [valAt_def, valAt_def, valAt_def]; split_ifs <;> [rfl; ring]

@[simp] lemma valAt_sub {M : ℕ} (u v : Fin (M + 1) → ℝ) (j : ℕ) :
    valAt (u - v) j = valAt u j - valAt v j := by
  rw [valAt_def, valAt_def, valAt_def]; split_ifs <;> [rfl; ring]

@[simp] lemma valAt_smul {M : ℕ} (c : ℝ) (u : Fin (M + 1) → ℝ) (j : ℕ) :
    valAt (c • u) j = c * valAt u j := by rw [valAt_def, valAt_def]; split_ifs <;> [rfl; ring]

@[simp] lemma valAt_neg {M : ℕ} (u : Fin (M + 1) → ℝ) (j : ℕ) :
    valAt (-u) j = -valAt u j := by rw [valAt_def, valAt_def]; split_ifs <;> [rfl; ring]

lemma valAt_of_gt {M : ℕ} (v : Fin (M + 1) → ℝ) {j : ℕ} (hj : M < j) :
    valAt v j = 0 := by rw [valAt_def, dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Homogeneous two-layer Dirichlet boundary predicate `v_0 = v_1 = v_{M-1} = v_M = 0` for the
five-point spatial difference operators on `{2, ..., M - 2}`. -/
def HasHomogeneousTwoLayerBC {M : ℕ} (v : Fin (M + 1) → ℝ) : Prop :=
  valAt v 0 = 0 ∧ valAt v 1 = 0 ∧ valAt v (M - 1) = 0 ∧ valAt v M = 0

@[simp, grind =] lemma hasHomogeneousTwoLayerBC_iff {M : ℕ} (v : Fin (M + 1) → ℝ) :
    HasHomogeneousTwoLayerBC v ↔
      valAt v 0 = 0 ∧ valAt v 1 = 0 ∧ valAt v (M - 1) = 0 ∧ valAt v M = 0 := by rfl

/-- Nodal sampling of `u : ℝ → ℝ` on the uniform spatial grid `x_j = L₀ + j * h`. -/
def sampleGrid (L₀ h : ℝ) (M : ℕ) (u : ℝ → ℝ) : Fin (M + 1) → ℝ := fun j ↦ u (gridNodeX L₀ h j.1)

@[simp, grind =] lemma sampleGrid_apply (L₀ h : ℝ) (M : ℕ) (u : ℝ → ℝ) (j : Fin (M + 1)) :
    sampleGrid L₀ h M u j = u (gridNodeX L₀ h j.1) := by rfl

lemma valAt_sampleGrid {L₀ h : ℝ} {M j : ℕ} (u : ℝ → ℝ) (hj : j ≤ M) :
    valAt (sampleGrid L₀ h M u) j = u (gridNodeX L₀ h j) := by
  rw [valAt_of_le _ hj, sampleGrid_apply]

/-- Half-step temporal difference operator `δ_t u = (u₁ - u₀) / (k / 2)`. -/
def halfStepTimeDiff {M : ℕ} (k : ℝ) (u₀ u₁ : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ (u₁ j - u₀ j) / (k / 2)

@[simp, grind =] lemma halfStepTimeDiff_apply {M : ℕ} (k : ℝ) (u₀ u₁ : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) : halfStepTimeDiff k u₀ u₁ j = (u₁ j - u₀ j) / (k / 2) := by rfl

lemma valAt_halfStepTimeDiff {M j : ℕ} (k : ℝ) (u₀ u₁ : Fin (M + 1) → ℝ) (hj : j ≤ M) :
    valAt (halfStepTimeDiff k u₀ u₁) j = (valAt u₁ j - valAt u₀ j) / (k / 2) := by
  rw [valAt_of_le _ hj, valAt_of_le _ hj, valAt_of_le _ hj, halfStepTimeDiff_apply]

/-- Shifted initial temporal difference operator `δ_t^α u^0 = (2 / k) * (u^α - u^0)`. -/
def initAlphaTimeDiff (k u₀ uα : ℝ) : ℝ := (2 / k) * (uα - u₀)

@[simp, grind =] lemma initAlphaTimeDiff_apply (k u₀ uα : ℝ) :
    initAlphaTimeDiff k u₀ uα = (2 / k) * (uα - u₀) := by rfl

/-- Forward spatial difference `(δ_x v)_{j+1/2} = (v_{j+1} - v_j) / h`. -/
def spaceForwardDiff {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ (valAt v (j.1 + 1) - v j) / h

@[simp, grind =] lemma spaceForwardDiff_apply {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) : spaceForwardDiff h v j = (valAt v (j.1 + 1) - v j) / h := by rfl

lemma valAt_spaceForwardDiff {M j : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) (hj : j ≤ M) :
    valAt (spaceForwardDiff h v) j = (valAt v (j + 1) - valAt v j) / h := by
  rw [valAt_of_le _ hj, valAt_of_le _ hj, spaceForwardDiff_apply]

@[simp] lemma spaceForwardDiff_zero {M : ℕ} (h : ℝ) :
    spaceForwardDiff h (0 : Fin (M + 1) → ℝ) = 0 := by
  ext j; simp [spaceForwardDiff_apply]

lemma spaceForwardDiff_add {M : ℕ} (h : ℝ) (u v : Fin (M + 1) → ℝ) :
    spaceForwardDiff h (u + v) = spaceForwardDiff h u + spaceForwardDiff h v := by
  ext j; simp [spaceForwardDiff_apply]; ring

/-- Backward spatial difference `(δ_x v)_{j-1/2} = (v_j - v_{j-1}) / h`. -/
def spaceBackwardDiff {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ (v j - valAt v (j.1 - 1)) / h

@[simp, grind =] lemma spaceBackwardDiff_apply {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) : spaceBackwardDiff h v j = (v j - valAt v (j.1 - 1)) / h := by rfl

lemma valAt_spaceBackwardDiff {M j : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) (hjM : j ≤ M) :
    valAt (spaceBackwardDiff h v) j = (valAt v j - valAt v (j - 1)) / h := by
  rw [valAt_of_le _ hjM, valAt_of_le _ hjM, spaceBackwardDiff_apply]

/-- Central second spatial difference `δ_x^2 v_j = (v_{j+1} - 2 v_j + v_{j-1}) / h^2`. -/
def centralSecondDiff {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ (valAt v (j.1 + 1) - 2 * v j + valAt v (j.1 - 1)) / h ^ 2

@[simp, grind =] lemma centralSecondDiff_apply {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) :
    centralSecondDiff h v j = (valAt v (j.1 + 1) - 2 * v j + valAt v (j.1 - 1)) / h ^ 2 := by rfl

lemma valAt_centralSecondDiff {M j : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) (hj : j ≤ M) :
    valAt (centralSecondDiff h v) j =
      (valAt v (j + 1) - 2 * valAt v j + valAt v (j - 1)) / h ^ 2 := by
  rw [valAt_of_le _ hj, valAt_of_le _ hj, centralSecondDiff_apply]

/-- Fourth-order five-point centered second spatial difference operator
`δ_{2x}^4 v_j = (-v_{j+2} + 16 v_{j+1} - 30 v_j + 16 v_{j-1} - v_{j-2}) / (12 h^2)`. -/
def fourthOrderSecondDiff {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ (-valAt v (j.1 + 2) + 16 * valAt v (j.1 + 1) - 30 * v j + 16 * valAt v (j.1 - 1) -
    valAt v (j.1 - 2)) / (12 * h ^ 2)

@[simp, grind =] lemma fourthOrderSecondDiff_apply {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) : fourthOrderSecondDiff h v j = (-valAt v (j.1 + 2) +
      16 * valAt v (j.1 + 1) - 30 * v j + 16 * valAt v (j.1 - 1) - valAt v (j.1 - 2)) /
      (12 * h ^ 2) := by rfl

lemma valAt_fourthOrderSecondDiff {M j : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) (hj : j ≤ M) :
    valAt (fourthOrderSecondDiff h v) j = (-valAt v (j + 2) + 16 * valAt v (j + 1) -
      30 * valAt v j + 16 * valAt v (j - 1) - valAt v (j - 2)) / (12 * h ^ 2) := by
  rw [valAt_of_le _ hj, valAt_of_le _ hj, fourthOrderSecondDiff_apply]

lemma fourthOrderSecondDiff_add {M : ℕ} (h : ℝ) (u v : Fin (M + 1) → ℝ) :
    fourthOrderSecondDiff h (u + v) = fourthOrderSecondDiff h u + fourthOrderSecondDiff h v := by
  ext j; simp [fourthOrderSecondDiff_apply]; ring

lemma fourthOrderSecondDiff_smul {M : ℕ} (h c : ℝ) (u : Fin (M + 1) → ℝ) :
    fourthOrderSecondDiff h (c • u) = c • fourthOrderSecondDiff h u := by
  ext j; simp [fourthOrderSecondDiff_apply]; ring

lemma fourthOrderSecondDiff_sub {M : ℕ} (h : ℝ) (u v : Fin (M + 1) → ℝ) :
    fourthOrderSecondDiff h (u - v) = fourthOrderSecondDiff h u - fourthOrderSecondDiff h v := by
  ext j; simp [fourthOrderSecondDiff_apply]; ring

/-- Representation of `fourthOrderSecondDiff` on `sampleGrid` via `evenCenteredDiff 1` and
`evenCenteredDiff 2`. -/
theorem valAt_fourthOrderSecondDiff_sampleGrid_eq_evenCenteredDiff {L₀ h : ℝ} {M j : ℕ}
    (u : ℝ → ℝ) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M) :
    valAt (fourthOrderSecondDiff h (sampleGrid L₀ h M u)) j =
      (evenCenteredDiff 1 h u (gridNodeX L₀ h j) -
        (1 / 12 : ℝ) * evenCenteredDiff 2 h u (gridNodeX L₀ h j)) / h ^ 2 := by
  obtain ⟨hx1, hx2, hxm1, hxm2⟩ := gridNodeX_stencil_shifts (L₀ := L₀) (h := h) hj2
  rw [valAt_fourthOrderSecondDiff _ _ (by omega), valAt_sampleGrid _ hjM,
    valAt_sampleGrid _ (by omega), valAt_sampleGrid _ (by omega),
    valAt_sampleGrid _ (by omega), valAt_sampleGrid _ (by omega),
    evenCenteredDiff_one, evenCenteredDiff_two, hx2, hx1, hxm1, hxm2]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, zsmul_eq_mul, Int.cast_ofNat]; ring

/-- Fourth-order centered first spatial difference operator
`δ_x^4 v_j = (-v_{j+2} + 8 v_{j+1} - 8 v_{j-1} + v_{j-2}) / (12 h)`. -/
def fourthOrderFirstDiff {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ (-valAt v (j.1 + 2) + 8 * valAt v (j.1 + 1) - 8 * valAt v (j.1 - 1) +
    valAt v (j.1 - 2)) / (12 * h)

@[simp, grind =] lemma fourthOrderFirstDiff_apply {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) : fourthOrderFirstDiff h v j = (-valAt v (j.1 + 2) +
      8 * valAt v (j.1 + 1) - 8 * valAt v (j.1 - 1) + valAt v (j.1 - 2)) / (12 * h) := by rfl

lemma valAt_fourthOrderFirstDiff {M j : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) (hj : j ≤ M) :
    valAt (fourthOrderFirstDiff h v) j = (-valAt v (j + 2) + 8 * valAt v (j + 1) -
      8 * valAt v (j - 1) + valAt v (j - 2)) / (12 * h) := by
  rw [valAt_of_le _ hj, fourthOrderFirstDiff_apply]

lemma fourthOrderFirstDiff_add {M : ℕ} (h : ℝ) (u v : Fin (M + 1) → ℝ) :
    fourthOrderFirstDiff h (u + v) = fourthOrderFirstDiff h u + fourthOrderFirstDiff h v := by
  ext j; simp [fourthOrderFirstDiff_apply]; ring

lemma fourthOrderFirstDiff_smul {M : ℕ} (h c : ℝ) (u : Fin (M + 1) → ℝ) :
    fourthOrderFirstDiff h (c • u) = c • fourthOrderFirstDiff h u := by
  ext j; simp [fourthOrderFirstDiff_apply]; ring

lemma fourthOrderFirstDiff_sub {M : ℕ} (h : ℝ) (u v : Fin (M + 1) → ℝ) :
    fourthOrderFirstDiff h (u - v) = fourthOrderFirstDiff h u - fourthOrderFirstDiff h v := by
  ext j; simp [fourthOrderFirstDiff_apply]; ring

/-- Representation of `fourthOrderFirstDiff` on `sampleGrid` via `centeredAdvectionDiff4`. -/
theorem valAt_fourthOrderFirstDiff_sampleGrid_eq_centeredAdvectionDiff4 {L₀ h : ℝ} {M j : ℕ}
    (u : ℝ → ℝ) (hj2 : 2 ≤ j) (hjM : j + 2 ≤ M) :
    valAt (fourthOrderFirstDiff h (sampleGrid L₀ h M u)) j =
      centeredAdvectionDiff4 h u (gridNodeX L₀ h j) := by
  obtain ⟨hx1, hx2, hxm1, hxm2⟩ := gridNodeX_stencil_shifts (L₀ := L₀) (h := h) hj2
  rw [valAt_fourthOrderFirstDiff _ _ (by omega), valAt_sampleGrid _ hjM,
    valAt_sampleGrid _ (by omega), valAt_sampleGrid _ (by omega),
    valAt_sampleGrid _ (by omega), centeredAdvectionDiff4_apply, hx2, hx1, hxm1, hxm2]

/-- Discrete fourth-order spatial advection-dispersion operator `L_h = δ_{2x}^4 - δ_x^4`. -/
def discreteAdvDiffOp {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fourthOrderSecondDiff h v - fourthOrderFirstDiff h v

@[simp, grind =] lemma discreteAdvDiffOp_apply {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) :
    discreteAdvDiffOp h v j = fourthOrderSecondDiff h v j - fourthOrderFirstDiff h v j := by rfl

lemma valAt_discreteAdvDiffOp {M j : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) (hj : j ≤ M) :
    valAt (discreteAdvDiffOp h v) j =
      valAt (fourthOrderSecondDiff h v) j - valAt (fourthOrderFirstDiff h v) j := by
  rw [valAt_of_le _ hj, valAt_of_le _ hj, valAt_of_le _ hj, discreteAdvDiffOp_apply]

lemma discreteAdvDiffOp_add {M : ℕ} (h : ℝ) (u v : Fin (M + 1) → ℝ) :
    discreteAdvDiffOp h (u + v) = discreteAdvDiffOp h u + discreteAdvDiffOp h v := by
  ext j; simp only [discreteAdvDiffOp_apply, fourthOrderSecondDiff_apply,
    fourthOrderFirstDiff_apply, Pi.add_apply, valAt_add]; ring

lemma discreteAdvDiffOp_sub {M : ℕ} (h : ℝ) (u v : Fin (M + 1) → ℝ) :
    discreteAdvDiffOp h (u - v) = discreteAdvDiffOp h u - discreteAdvDiffOp h v := by
  ext j; simp only [discreteAdvDiffOp_apply, fourthOrderSecondDiff_apply,
    fourthOrderFirstDiff_apply, Pi.sub_apply, valAt_sub]; ring

lemma discreteAdvDiffOp_smul {M : ℕ} (h c : ℝ) (u : Fin (M + 1) → ℝ) :
    discreteAdvDiffOp h (c • u) = c • discreteAdvDiffOp h u := by
  ext j; simp only [discreteAdvDiffOp_apply, fourthOrderSecondDiff_apply,
    fourthOrderFirstDiff_apply, Pi.smul_apply, smul_eq_mul, valAt_smul]; ring

lemma discreteAdvDiffOp_neg {M : ℕ} (h : ℝ) (u : Fin (M + 1) → ℝ) :
    discreteAdvDiffOp h (-u) = -discreteAdvDiffOp h u := by
  simpa using discreteAdvDiffOp_smul h (-1) u

@[simp] lemma discreteAdvDiffOp_zero {M : ℕ} (h : ℝ) :
    discreteAdvDiffOp h (0 : Fin (M + 1) → ℝ) = 0 := by
  ext j; simp [discreteAdvDiffOp_apply]

/-- Discrete `L^2` inner product `(u, v) = h ∑_{j=2}^{M-2} u_j v_j` on interior grid nodes. -/
def gridInner (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) : ℝ :=
  h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt u j * valAt v j

lemma gridInner_def (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridInner h u v = h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt u j * valAt v j := by rfl

/-- Squared discrete `L^2` grid norm `‖u‖_2^2 = (u, u)`. -/
def gridNormSq (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) : ℝ := gridInner h u u

lemma gridNormSq_def (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    gridNormSq h u = gridInner h u u := by rfl

/-- Discrete `L^2` grid norm `‖u‖_2 = √(gridNormSq h u)`. -/
def gridNorm (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) : ℝ := Real.sqrt (gridNormSq h u)

lemma gridNorm_def (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    gridNorm h u = Real.sqrt (gridNormSq h u) := by rfl

/-- Discrete gradient inner product
`(δ_x u, δ_x v) = h ∑_{j=1}^{M-2} (δ_x u)_{j+1/2} (δ_x v)_{j+1/2}`. -/
def gridGradInner (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) : ℝ :=
  h * ∑ j ∈ Finset.Icc 1 (M - 2), valAt (spaceForwardDiff h u) j * valAt (spaceForwardDiff h v) j

lemma gridGradInner_def (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridGradInner h u v = h * ∑ j ∈ Finset.Icc 1 (M - 2),
      valAt (spaceForwardDiff h u) j * valAt (spaceForwardDiff h v) j := by rfl

/-- Squared discrete gradient `H^1` seminorm `‖δ_x u‖_2^2`. -/
def gridGradNormSq (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) : ℝ := gridGradInner h u u

lemma gridGradNormSq_def (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    gridGradNormSq h u = gridGradInner h u u := by rfl

/-- Discrete gradient `H^1` seminorm `‖δ_x u‖_2 = √(gridGradNormSq h u)`. -/
def gridGradNorm (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) : ℝ := Real.sqrt (gridGradNormSq h u)

lemma gridGradNorm_def (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    gridGradNorm h u = Real.sqrt (gridGradNormSq h u) := by rfl

/-- Discrete `L^∞(0, T; L^2)` maximum norm `max_{0 ≤ m ≤ K} ‖U^m‖_2`. -/
def gridMaxNorm (h : ℝ) (K : ℕ) {M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) : ℝ :=
  (Finset.Icc 0 K).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le K)⟩ fun m ↦ gridNorm h (U m)

lemma gridMaxNorm_def (h : ℝ) (K : ℕ) {M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) :
    gridMaxNorm h K U = (Finset.Icc 0 K).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le K)⟩
      fun m ↦ gridNorm h (U m) := by rfl

private lemma weighted_sum_mul_le_sqrt {ι : Type*} (s : Finset ι) {h : ℝ} (hh : 0 ≤ h)
    (a b : ι → ℝ) : |h * ∑ j ∈ s, a j * b j| ≤
      Real.sqrt (h * ∑ j ∈ s, a j * a j) * Real.sqrt (h * ∑ j ∈ s, b j * b j) := by
  have ha : 0 ≤ h * ∑ j ∈ s, a j * a j :=
    mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hb : 0 ≤ h * ∑ j ∈ s, b j * b j :=
    mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hsq : (h * ∑ j ∈ s, a j * b j) ^ 2 ≤
      (Real.sqrt (h * ∑ j ∈ s, a j * a j) * Real.sqrt (h * ∑ j ∈ s, b j * b j)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hcs : (∑ j ∈ s, a j * b j) ^ 2 ≤ (∑ j ∈ s, a j * a j) * (∑ j ∈ s, b j * b j) := by
      simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq s a b
    calc h ^ 2 * (∑ j ∈ s, a j * b j) ^ 2 ≤ h ^ 2 * ((∑ j ∈ s, a j * a j) * (∑ j ∈ s, b j * b j)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg h)
      _ = (h * ∑ j ∈ s, a j * a j) * (h * ∑ j ∈ s, b j * b j) := by ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma weighted_sum_add_le_sqrt {ι : Type*} (s : Finset ι) {h : ℝ} (hh : 0 ≤ h)
    (a b : ι → ℝ) : Real.sqrt (h * ∑ j ∈ s, (a j + b j) * (a j + b j)) ≤
      Real.sqrt (h * ∑ j ∈ s, a j * a j) + Real.sqrt (h * ∑ j ∈ s, b j * b j) := by
  have hcs := (le_abs_self _).trans (weighted_sum_mul_le_sqrt s hh a b)
  have ha : 0 ≤ h * ∑ j ∈ s, a j * a j :=
    mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hb : 0 ≤ h * ∑ j ∈ s, b j * b j :=
    mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hexp : h * ∑ j ∈ s, (a j + b j) * (a j + b j) =
      h * ∑ j ∈ s, a j * a j + 2 * (h * ∑ j ∈ s, a j * b j) + h * ∑ j ∈ s, b j * b j := by
    rw [Finset.sum_congr rfl fun j _ ↦ (by ring : (a j + b j) * (a j + b j) =
      a j * a j + 2 * (a j * b j) + b j * b j), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]; ring
  have hsq : h * ∑ j ∈ s, (a j + b j) * (a j + b j) ≤
      (Real.sqrt (h * ∑ j ∈ s, a j * a j) + Real.sqrt (h * ∑ j ∈ s, b j * b j)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

lemma gridInner_comm (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridInner h u v = gridInner h v u := by simp only [gridInner_def, mul_comm (valAt u _)]

lemma gridInner_self (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    gridInner h u u = gridNormSq h u := by rfl

@[simp] lemma gridInner_zero_left (h : ℝ) {M : ℕ} (v : Fin (M + 1) → ℝ) :
    gridInner h (0 : Fin (M + 1) → ℝ) v = 0 := by simp [gridInner_def]

@[simp] lemma gridInner_zero_right (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    gridInner h u (0 : Fin (M + 1) → ℝ) = 0 := by rw [gridInner_comm, gridInner_zero_left]

lemma gridInner_smul_left (h c : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridInner h (c • u) v = c * gridInner h u v := by
  simp only [gridInner_def, valAt_smul, mul_assoc, ← Finset.mul_sum]; ring

lemma gridInner_smul_right (h c : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridInner h u (c • v) = c * gridInner h u v := by
  rw [gridInner_comm, gridInner_smul_left, gridInner_comm]

lemma gridInner_neg_left (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridInner h (-u) v = -gridInner h u v := by simpa using gridInner_smul_left h (-1) u v

lemma gridInner_neg_right (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridInner h u (-v) = -gridInner h u v := by
  rw [gridInner_comm, gridInner_neg_left, gridInner_comm]

lemma gridInner_add_left (h : ℝ) {M : ℕ} (u₁ u₂ v : Fin (M + 1) → ℝ) :
    gridInner h (u₁ + u₂) v = gridInner h u₁ v + gridInner h u₂ v := by
  simp only [gridInner_def, valAt_add, add_mul, Finset.sum_add_distrib, mul_add]

lemma gridInner_add_right (h : ℝ) {M : ℕ} (u v₁ v₂ : Fin (M + 1) → ℝ) :
    gridInner h u (v₁ + v₂) = gridInner h u v₁ + gridInner h u v₂ := by
  rw [gridInner_comm, gridInner_add_left, gridInner_comm h v₁, gridInner_comm h v₂]

lemma gridInner_sub_left (h : ℝ) {M : ℕ} (u₁ u₂ v : Fin (M + 1) → ℝ) :
    gridInner h (u₁ - u₂) v = gridInner h u₁ v - gridInner h u₂ v := by
  rw [sub_eq_add_neg, gridInner_add_left, gridInner_neg_left, sub_eq_add_neg]

lemma gridInner_sub_right (h : ℝ) {M : ℕ} (u v₁ v₂ : Fin (M + 1) → ℝ) :
    gridInner h u (v₁ - v₂) = gridInner h u v₁ - gridInner h u v₂ := by
  rw [gridInner_comm, gridInner_sub_left, gridInner_comm h v₁, gridInner_comm h v₂]

@[simp] lemma gridNormSq_zero (h : ℝ) (M : ℕ) : gridNormSq h (0 : Fin (M + 1) → ℝ) = 0 := by
  simp [gridNormSq_def]

@[simp] lemma gridNorm_zero (h : ℝ) (M : ℕ) : gridNorm h (0 : Fin (M + 1) → ℝ) = 0 := by
  simp [gridNorm_def]

lemma gridNormSq_nonneg {h : ℝ} (hh : 0 ≤ h) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    0 ≤ gridNormSq h u := mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

lemma gridNorm_nonneg (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) : 0 ≤ gridNorm h u :=
  Real.sqrt_nonneg _

lemma sq_gridNorm {h : ℝ} (hh : 0 ≤ h) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    gridNorm h u ^ 2 = gridNormSq h u := Real.sq_sqrt (gridNormSq_nonneg hh u)

lemma gridNorm_smul (h c : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    gridNorm h (c • u) = |c| * gridNorm h u := by
  rw [gridNorm_def, gridNormSq_def, gridInner_smul_left, gridInner_smul_right, ← mul_assoc,
    ← sq, ← gridNormSq_def, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← gridNorm_def]

lemma gridNorm_neg (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) : gridNorm h (-u) = gridNorm h u := by
  rw [← neg_one_smul ℝ u, gridNorm_smul, abs_neg, abs_one, one_mul]

lemma gridNormSq_sub_self (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridInner h (u - v) u = (gridNormSq h u + gridNormSq h (u - v) - gridNormSq h v) / 2 := by
  have h1 : gridInner h (u - v) u = gridNormSq h u - gridInner h v u := by
    rw [gridInner_sub_left, gridNormSq_def]
  have h2 : gridNormSq h (u - v) = gridNormSq h u - 2 * gridInner h v u + gridNormSq h v := by
    rw [gridNormSq_def, gridInner_sub_left, gridInner_sub_right, gridInner_sub_right,
      gridInner_comm h u v, ← gridNormSq_def, ← gridNormSq_def]; ring
  linarith

lemma gridGradInner_comm (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridGradInner h u v = gridGradInner h v u := by simp only [gridGradInner_def, mul_comm]

@[simp] lemma gridGradNormSq_zero (h : ℝ) (M : ℕ) :
    gridGradNormSq h (0 : Fin (M + 1) → ℝ) = 0 := by
  simp [gridGradNormSq_def, gridGradInner_def]

@[simp] lemma gridGradNorm_zero (h : ℝ) (M : ℕ) :
    gridGradNorm h (0 : Fin (M + 1) → ℝ) = 0 := by
  simp [gridGradNorm_def]

lemma gridGradNormSq_nonneg {h : ℝ} (hh : 0 ≤ h) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    0 ≤ gridGradNormSq h u := mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

lemma gridGradNorm_nonneg (h : ℝ) {M : ℕ} (u : Fin (M + 1) → ℝ) : 0 ≤ gridGradNorm h u :=
  Real.sqrt_nonneg _

lemma sq_gridGradNorm {h : ℝ} (hh : 0 ≤ h) {M : ℕ} (u : Fin (M + 1) → ℝ) :
    gridGradNorm h u ^ 2 = gridGradNormSq h u := Real.sq_sqrt (gridGradNormSq_nonneg hh u)

/-- Discrete Cauchy–Schwarz inequality `|(u, v)| ≤ ‖u‖_2 ‖v‖_2`. -/
theorem abs_gridInner_le_mul_gridNorm {h : ℝ} (hh : 0 ≤ h) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    |gridInner h u v| ≤ gridNorm h u * gridNorm h v :=
  weighted_sum_mul_le_sqrt (Finset.Icc 2 (M - 2)) hh (valAt u) (valAt v)

/-- Discrete Cauchy–Schwarz upper bound `(u, v) ≤ ‖u‖_2 ‖v‖_2`. -/
theorem gridInner_le_mul_gridNorm {h : ℝ} (hh : 0 ≤ h) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridInner h u v ≤ gridNorm h u * gridNorm h v :=
  (le_abs_self _).trans (abs_gridInner_le_mul_gridNorm hh u v)

/-- Triangle inequality `‖u + v‖_2 ≤ ‖u‖_2 + ‖v‖_2` for `gridNorm`. -/
theorem gridNorm_add_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridNorm h (u + v) ≤ gridNorm h u + gridNorm h v := by
  simpa only [gridNorm_def, gridNormSq_def, gridInner_def, valAt_add] using
    weighted_sum_add_le_sqrt (Finset.Icc 2 (M - 2)) hh (valAt u) (valAt v)

/-- Reverse triangle inequality `|‖u‖_2 - ‖v‖_2| ≤ ‖u - v‖_2` for `gridNorm`. -/
theorem abs_gridNorm_sub_gridNorm_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    |gridNorm h u - gridNorm h v| ≤ gridNorm h (u - v) := by
  have h1 : gridNorm h u ≤ gridNorm h (u - v) + gridNorm h v :=
    (congrArg (gridNorm h) (sub_add_cancel u v).symm).trans_le (gridNorm_add_le hh (u - v) v)
  have h2 : gridNorm h v ≤ gridNorm h (u - v) + gridNorm h u := by
    calc gridNorm h v ≤ gridNorm h (v - u) + gridNorm h u :=
          (congrArg (gridNorm h) (sub_add_cancel v u).symm).trans_le (gridNorm_add_le hh (v - u) u)
      _ = gridNorm h (u - v) + gridNorm h u := by rw [← neg_sub u v, gridNorm_neg]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Discrete Cauchy–Schwarz inequality `|(δ_x u, δ_x v)| ≤ ‖δ_x u‖_2 ‖δ_x v‖_2`. -/
theorem abs_gridGradInner_le_mul_gridGradNorm {h : ℝ} (hh : 0 ≤ h) {M : ℕ}
    (u v : Fin (M + 1) → ℝ) : |gridGradInner h u v| ≤ gridGradNorm h u * gridGradNorm h v :=
  weighted_sum_mul_le_sqrt (Finset.Icc 1 (M - 2)) hh
    (valAt (spaceForwardDiff h u)) (valAt (spaceForwardDiff h v))

/-- Discrete gradient triangle inequality `‖δ_x (u + v)‖_2 ≤ ‖δ_x u‖_2 + ‖δ_x v‖_2`. -/
theorem gridGradNorm_add_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridGradNorm h (u + v) ≤ gridGradNorm h u + gridGradNorm h v := by
  simpa only [gridGradNorm_def, gridGradNormSq_def, gridGradInner_def, spaceForwardDiff_add,
    valAt_add] using weighted_sum_add_le_sqrt (Finset.Icc 1 (M - 2)) hh
      (valAt (spaceForwardDiff h u)) (valAt (spaceForwardDiff h v))

/-- Equivalence of the forward- and backward-difference forms of `(δ_x u, δ_x v)`. -/
theorem gridGradInner_eq_backward_sum (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridGradInner h u v = h * ∑ j ∈ Finset.Icc 2 (M - 1),
      valAt (spaceBackwardDiff h u) j * valAt (spaceBackwardDiff h v) j := by
  rw [gridGradInner_def]; congr 1
  by_cases hM : M ≤ 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, Finset.sum_empty]
  · refine Finset.sum_nbij (· + 1)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ hab ↦ by dsimp at hab; omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr
        (by simp only [Finset.mem_coe, Finset.mem_Icc] at hj; omega),
        by simp only [Finset.mem_coe, Finset.mem_Icc] at hj; dsimp; omega⟩) fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [valAt_spaceForwardDiff _ _ (by omega), valAt_spaceForwardDiff _ _ (by omega),
      valAt_spaceBackwardDiff _ _ (by omega), valAt_spaceBackwardDiff _ _ (by omega),
      Nat.add_sub_cancel]

lemma gridMaxNorm_le_iff {h C : ℝ} {K : ℕ} {M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) :
    gridMaxNorm h K U ≤ C ↔ ∀ m ≤ K, gridNorm h (U m) ≤ C := by
  rw [gridMaxNorm_def]
  exact ⟨fun hle m hm ↦ (Finset.le_sup' (fun r ↦ gridNorm h (U r))
      (Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩)).trans hle,
    fun hle ↦ Finset.sup'_le _ _ fun m hm ↦ hle m (Finset.mem_Icc.mp hm).2⟩

lemma le_gridMaxNorm {h : ℝ} {K m M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) (hm : m ≤ K) :
    gridNorm h (U m) ≤ gridMaxNorm h K U := (gridMaxNorm_le_iff U).mp le_rfl m hm

lemma gridMaxNorm_nonneg (h : ℝ) (K : ℕ) {M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) :
    0 ≤ gridMaxNorm h K U :=
  (gridNorm_nonneg h (U 0)).trans (le_gridMaxNorm U (Nat.zero_le K))

end DiscreteOpsAndNorms

end

end Papers.arxiv_2205_05077
