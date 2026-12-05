module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Johannes Diwold, Conrad
   Gstöttner, Markus Schöberl, "Discrete-time Flatness and Linearization along Trajectories",
   arXiv:2210.09247 (v1), https://arxiv.org/abs/2210.09247, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.1405. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09247.DiscreteSystems
public import Papers.arxiv_2210_09247.ShiftLinearization
public import Papers.arxiv_2210_09247.LtvSystems
public import Papers.arxiv_2210_09247.NonlinearFlatness
public import Papers.arxiv_2210_09247.TwoSidedFlatness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Linearization of Flat Discrete-Time Systems Along Trajectories

This module proves the main theorem of `arXiv:2210.09247v1` (`IFAC_2023.tex`, Section 3):
the linearization of a locally flat nonlinear time-varying discrete-time system along a reference
trajectory is globally linearly flat and hence uniformly linearly reachable, with linearized flat
output `L_{v_{lin}}(\varphi)` and linearized parameterization `(D F_x, D F_u)`.

1. **Linearized flat outputs and parameterizations**: `linFlatOutput`, `linParamState`,
   `linParamInput`, coordinate partial-derivative coefficients (`partialFlatState`,
   `partialFlatInput`), and explicit Einstein/matrix sum expansions (`eq:flat_output_linear`,
   `eq:flat_parameterization_linear`).
2. **Un-evaluated chain-rule identity and shift commutation along trajectories**: `linDeriv` of
   `identity_state` and `identity_input` (`eq:param_lin_initial`, `eq:delta_y_initial`), and
   evaluation of `iterForwardShiftLinCoord` and `linDeriv (iterShiftOp f g \alpha \varphi)` along
   any linearized trajectory (`eq:commutation_property_flat`).
3. **Linearized parameterization difference-equation identity**: differentiation of
   `param_identity` (`eq:identity_param_nonlinear`) yielding the per-component partial-derivative
   identities (lines 597–610) and the summed linearized identity (repaired lines 614–625).
4. **Main linearization theorem and necessary flatness condition**:
   `IsLocallyFlatOutputAlong.isLinearFlatOutput`, `.isLinearFlat`, `.isUniformlyLinearReachable`,
   `.isLinearReachable`, two-sided variants, and `not_isLocallyFlatAlong_of_mul_succ_eq_zero`.

## Main declarations

* `Papers.arxiv_2210_09247.linFlatOutput`, `Papers.arxiv_2210_09247.linParamState`,
  `Papers.arxiv_2210_09247.linParamInput`, `Papers.arxiv_2210_09247.partialFlatState`,
  `Papers.arxiv_2210_09247.partialFlatInput`.
* `Papers.arxiv_2210_09247.fderiv_shiftFlatOutputState_eq`,
  `Papers.arxiv_2210_09247.fderiv_shiftFlatOutputJet_eq`,
  `Papers.arxiv_2210_09247.linParamState_linShiftFlatOutputState`,
  `Papers.arxiv_2210_09247.linParamInput_linShiftFlatOutputJet`.
* `Papers.arxiv_2210_09247.iterForwardShiftLinCoord_trajJet`,
  `Papers.arxiv_2210_09247.linDeriv_iterShiftOp_trajJet`.
* `Papers.arxiv_2210_09247.shiftFlatStateOp`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.shiftFlatStateOp_paramState_eventuallyEq`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.linParam_diff_eq`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.partialFlatState_succ_eq_zero`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.partialFlatState_succ_eq_succ`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.linParam_diff_eq_sum`.
* `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.isLinearFlatOutput`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.isLinearFlat`,
  `Papers.arxiv_2210_09247.IsLocallyFlatAlong.isLinearFlat`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.isUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.IsLocallyFlatAlong.isUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.isLinearReachable`,
  `Papers.arxiv_2210_09247.IsLocallyFlatAlong.isLinearReachable`,
  `Papers.arxiv_2210_09247.IsTwoSidedFlatOutputAlong.isLinearFlat`,
  `Papers.arxiv_2210_09247.IsTwoSidedFlatOutputAlong.isUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.IsTwoSidedFlatOutputAlong.isLinearReachable`,
  `Papers.arxiv_2210_09247.not_isLocallyFlatAlong_of_mul_succ_eq_zero`,
  `Papers.arxiv_2210_09247.not_isLocallyFlatAroundEquilibrium_of_mul_succ_eq_zero`.

## Source correspondence

`arXiv:2210.09247v1` (`IFAC_2023.tex`):
* Section 3 (, ,
  , ,
  , lines 410–627): linearized flat output, chain-rule
  identities, shift commutation along linearized trajectories, linearized difference equation
  identities, global linear flatness, uniform reachability, and non-flatness criterion.

## Formalization Notes

In `arXiv:2210.09247v1` (`IFAC_2023.tex`, line 623), the summed linearized difference-equation
identity prints `F_{x,j}^{i,\alpha^j}(k)` inside the `A_s^i(k)` term instead of
`F_{x,j}^{s,\alpha^j}(k)`.
`Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.linParam_diff_eq_sum` formalizes the exact
contraction matching line 615.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2210_09247

/-! ### 1. Linearized flat outputs, parameterizations, and partial derivatives -/

section LinearizedMaps

variable {n m q₁ q₂ : ℕ}

/-- Linearized flat output `Δy = L_{v_{lin}}(φ)` along a reference trajectory `(x, u)` with
extension `g`. -/
def linFlatOutput (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ) :
    ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) :=
  fderiv ℝ (φ k) (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k)

theorem linFlatOutput_def (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ) :
    linFlatOutput g x u φ k = fderiv ℝ (φ k) (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k) := rfl

@[simp, grind =]
theorem linFlatOutput_apply (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (Δp : ShiftCoord n m q₁ q₂) :
    linFlatOutput g x u φ k Δp =
      fderiv ℝ (φ k) (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k) Δp := rfl

theorem linFlatOutput_eq_linDeriv (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (Δp : ShiftCoord n m q₁ q₂) :
    linFlatOutput g x u φ k Δp =
      linDeriv φ k (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k) Δp := rfl

/-- Explicit coordinate expansion of `linFlatOutput`. -/
theorem linFlatOutput_eq_sum (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (Δz : Fin q₁ → Fin m → ℝ) (Δx : Fin n → ℝ) (Δu : Fin (q₂ + 1) → Fin m → ℝ) (j : Fin m) :
    let p₀ := trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k
    linFlatOutput g x u φ k (Δz, Δx, Δu) j =
      (∑ l : Fin m, ∑ β : Fin q₁, partialZeta φ k p₀ β l j * Δz β l) +
      (∑ i : Fin n, partialX φ k p₀ i j * Δx i) +
      (∑ l : Fin m, ∑ α : Fin (q₂ + 1), partialU φ k p₀ α l j * Δu α l) := by
  dsimp only
  rw [linFlatOutput_eq_linDeriv, linDeriv_eq_sum]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- Linearized state parameterization `D F_x(k)` along the reference flat-output trajectory jet. -/
def linParamState (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)) (k : ℤ) :
    FlatStateJet m r →L[ℝ] (Fin n → ℝ) :=
  fderiv ℝ (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k)

theorem linParamState_def (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)) (k : ℤ) :
    linParamState g x u r φ F_x k =
      fderiv ℝ (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k) := rfl

@[simp, grind =]
theorem linParamState_apply (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)) (k : ℤ) (Δz : FlatStateJet m r) :
    linParamState g x u r φ F_x k Δz =
      fderiv ℝ (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k) Δz := rfl

/-- Linearized input parameterization `D F_u(k)` along the reference flat-output trajectory jet. -/
def linParamInput (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_u : ℤ → FlatJet m r → (Fin m → ℝ)) (k : ℤ) :
    FlatJet m r →L[ℝ] (Fin m → ℝ) :=
  fderiv ℝ (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k)

theorem linParamInput_def (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_u : ℤ → FlatJet m r → (Fin m → ℝ)) (k : ℤ) :
    linParamInput g x u r φ F_u k =
      fderiv ℝ (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k) := rfl

@[simp, grind =]
theorem linParamInput_apply (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_u : ℤ → FlatJet m r → (Fin m → ℝ)) (k : ℤ) (Δy : FlatJet m r) :
    linParamInput g x u r φ F_u k Δy =
      fderiv ℝ (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k) Δy := rfl

/-- Partial derivative `\partial_{y^l_{[\alpha]}} F^i` of a state parameterization
`F : FlatStateJet m r → (Fin n → ℝ)` at `z`. -/
def partialFlatState {r : Fin m → ℕ} (F : FlatStateJet m r → (Fin n → ℝ))
    (z : FlatStateJet m r) (i : Fin n) (l : Fin m) (α : Fin (r l)) : ℝ :=
  fderiv ℝ F z (Pi.single (M := fun j ↦ Fin (r j) → ℝ) l (Pi.single α (1 : ℝ))) i

theorem partialFlatState_def {r : Fin m → ℕ} (F : FlatStateJet m r → (Fin n → ℝ))
    (z : FlatStateJet m r) (i : Fin n) (l : Fin m) (α : Fin (r l)) :
    partialFlatState F z i l α =
      fderiv ℝ F z (Pi.single (M := fun j ↦ Fin (r j) → ℝ) l (Pi.single α (1 : ℝ))) i := rfl

/-- Partial derivative `\partial_{y^l_{[\alpha]}} F^j` of an input parameterization
`F : FlatJet m r → (Fin m → ℝ)` at `y`. -/
def partialFlatInput {r : Fin m → ℕ} (F : FlatJet m r → (Fin m → ℝ))
    (y : FlatJet m r) (j l : Fin m) (α : Fin (r l + 1)) : ℝ :=
  fderiv ℝ F y (Pi.single (M := fun s ↦ Fin (r s + 1) → ℝ) l (Pi.single α (1 : ℝ))) j

theorem partialFlatInput_def {r : Fin m → ℕ} (F : FlatJet m r → (Fin m → ℝ))
    (y : FlatJet m r) (j l : Fin m) (α : Fin (r l + 1)) :
    partialFlatInput F y j l α =
      fderiv ℝ F y (Pi.single (M := fun s ↦ Fin (r s + 1) → ℝ) l (Pi.single α (1 : ℝ))) j := rfl

/-- Coefficient sum expansion of `fderiv ℝ F z Δz` in terms of `partialFlatState`. -/
theorem fderiv_flatStateJet_eq_sum {r : Fin m → ℕ} (F : FlatStateJet m r → (Fin n → ℝ))
    (z Δz : FlatStateJet m r) (i : Fin n) :
    fderiv ℝ F z Δz i = ∑ l : Fin m, ∑ α : Fin (r l), partialFlatState F z i l α * Δz l α := by
  obtain ⟨coeff, hcoeff, _⟩ := flatStateJetLinearMap_eq_sum (fderiv ℝ F z)
  have h1 := hcoeff Δz i
  have hcf : coeff = partialFlatState F z := by
    funext i' l' α'
    have hpt := hcoeff (Pi.single (M := fun s ↦ Fin (r s) → ℝ) l' (Pi.single α' (1 : ℝ))) i'
    rw [Finset.sum_eq_single l'
      (fun l _ hne ↦ Finset.sum_eq_zero fun α _ ↦ by simp [Pi.single_eq_of_ne hne])
      (fun h ↦ absurd (Finset.mem_univ l') h),
      Finset.sum_eq_single α' (fun α _ hne ↦ by simp [Pi.single_eq_of_ne hne])
      (fun h ↦ absurd (Finset.mem_univ α') h),
      Pi.single_eq_same, Pi.single_eq_same, mul_one] at hpt
    exact hpt.symm
  simpa [hcf] using h1

/-- Coefficient sum expansion of `fderiv ℝ F y Δy` in terms of `partialFlatInput`. -/
theorem fderiv_flatJet_eq_sum {r : Fin m → ℕ} (F : FlatJet m r → (Fin m → ℝ))
    (y Δy : FlatJet m r) (j : Fin m) :
    fderiv ℝ F y Δy j = ∑ l : Fin m, ∑ α : Fin (r l + 1), partialFlatInput F y j l α * Δy l α := by
  obtain ⟨coeff, hcoeff, _⟩ := flatJetLinearMap_eq_sum (fderiv ℝ F y)
  have h1 := hcoeff Δy j
  have hcf : coeff = partialFlatInput F y := by
    funext j' l' α'
    have hpt := hcoeff (Pi.single (M := fun s ↦ Fin (r s + 1) → ℝ) l' (Pi.single α' (1 : ℝ))) j'
    rw [Finset.sum_eq_single l'
      (fun l _ hne ↦ Finset.sum_eq_zero fun α _ ↦ by simp [Pi.single_eq_of_ne hne])
      (fun h ↦ absurd (Finset.mem_univ l') h),
      Finset.sum_eq_single α' (fun α _ hne ↦ by simp [Pi.single_eq_of_ne hne])
      (fun h ↦ absurd (Finset.mem_univ α') h),
      Pi.single_eq_same, Pi.single_eq_same, mul_one] at hpt
    exact hpt.symm
  simpa [hcf] using h1

/-- Coefficient sum expansion of `linParamState`. -/
theorem linParamState_eq_sum (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)) (k : ℤ)
    (Δz : FlatStateJet m r) (i : Fin n) :
    linParamState g x u r φ F_x k Δz i =
      ∑ l : Fin m, ∑ α : Fin (r l),
        partialFlatState (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k) i l α *
          Δz l α :=
  fderiv_flatStateJet_eq_sum (F_x k) _ Δz i

/-- Coefficient sum expansion of `linParamInput`. -/
theorem linParamInput_eq_sum (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (r : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_u : ℤ → FlatJet m r → (Fin m → ℝ)) (k : ℤ)
    (Δy : FlatJet m r) (j : Fin m) :
    linParamInput g x u r φ F_u k Δy j =
      ∑ l : Fin m, ∑ α : Fin (r l + 1),
        partialFlatInput (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k) j l α * Δy l α :=
  fderiv_flatJet_eq_sum (F_u k) _ Δy j

end LinearizedMaps

/-! ### 2. Un-evaluated chain rule (`eq:param_lin_initial`, `eq:delta_y_initial`) and shift
commutation along linearized trajectories -/

section ChainRuleAndTrajectories

variable {n m q₁ q₂ : ℕ}

/-- Linearization of the state-parameterizing shift map. -/
def linShiftFlatOutputState (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (p Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) : FlatStateJet m r :=
  fun j a ↦
    let h₁ : q₁ - a.1 ≤ q₁ := Nat.sub_le q₁ a.1
    let h₂ : q₂ + a.1 ≤ q₂ + Finset.univ.sup r :=
      Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt a.2) (Finset.le_sup (Finset.mem_univ j))) q₂
    linDeriv (iterShiftOp f g a.1 φ) k (truncateShift h₁ h₂ p) (truncateShift h₁ h₂ Δp) j

theorem linShiftFlatOutputState_def (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (p Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) (j : Fin m) (a : Fin (r j)) :
    linShiftFlatOutputState f g r φ k p Δp j a =
      linDeriv (iterShiftOp f g a.1 φ) k
        (truncateShift (Nat.sub_le q₁ a.1)
          (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt a.2)
            (Finset.le_sup (Finset.mem_univ j))) q₂) p)
        (truncateShift (Nat.sub_le q₁ a.1)
          (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt a.2)
            (Finset.le_sup (Finset.mem_univ j))) q₂) Δp) j := rfl

/-- Linearization of the full parameterization shift map. -/
def linShiftFlatOutputJet (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (p Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) : FlatJet m r :=
  fun j a ↦
    let h₁ : q₁ - a.1 ≤ q₁ := Nat.sub_le q₁ a.1
    let h₂ : q₂ + a.1 ≤ q₂ + Finset.univ.sup r :=
      Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_lt_succ a.2) (Finset.le_sup (Finset.mem_univ j))) q₂
    linDeriv (iterShiftOp f g a.1 φ) k (truncateShift h₁ h₂ p) (truncateShift h₁ h₂ Δp) j

theorem linShiftFlatOutputJet_def (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (p Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) (j : Fin m) (a : Fin (r j + 1)) :
    linShiftFlatOutputJet f g r φ k p Δp j a =
      linDeriv (iterShiftOp f g a.1 φ) k
        (truncateShift (Nat.sub_le q₁ a.1)
          (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt_succ a.2)
            (Finset.le_sup (Finset.mem_univ j))) q₂) p)
        (truncateShift (Nat.sub_le q₁ a.1)
          (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt_succ a.2)
            (Finset.le_sup (Finset.mem_univ j))) q₂) Δp) j := rfl

@[simp, grind =]
theorem flatJetToStateJet_linShiftFlatOutputJet
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (p Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) :
    flatJetToStateJet (linShiftFlatOutputJet f g r φ k p Δp) =
      linShiftFlatOutputState f g r φ k p Δp := rfl

private lemma differentiableAt_iterShiftOp_trajJet
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (hfg : IsSystemExtensionAlong f g x u)
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    (hφ : ∀ t : ℤ, ContDiffAt ℝ ⊤ (φ t) (trajJet (fun s ↦ g s (x s, u s)) x u q₁ q₂ t))
    (k : ℤ) (α : ℕ) :
    DifferentiableAt ℝ (iterShiftOp f g α φ k)
      (trajJet (fun t ↦ g t (x t, u t)) x u (q₁ - α) (q₂ + α) k) := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let q₀ := trajJet ζ x u (q₁ - α) (q₂ + α) k
  have hcoord : ContDiffAt ℝ ⊤ (iterForwardShiftCoord f g k q₁ q₂ α) q₀ := by
    refine contDiffAt_iterForwardShiftCoord α (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    · rw [iterForwardState_trajJet hx (q₁ - α) (q₂ + α) k s (by omega), trajJet_snd_snd]
      exact (hfg (k + s)).1
    · rw [iterForwardState_trajJet hx (q₁ - α) (q₂ + α) k s (by omega), trajJet_snd_snd]
      exact (hfg (k + s)).2.1
  have hφ' : ContDiffAt ℝ ⊤ (φ (k + α)) (iterForwardShiftCoord f g k q₁ q₂ α q₀) := by
    rw [iterForwardShiftCoord_trajJet hx (fun _ ↦ rfl) q₁ q₂ α k]
    exact hφ (k + α)
  exact (hφ'.comp q₀ hcoord).differentiableAt (by simp)

/-- Fréchet derivative of `shiftFlatOutputJet f g r φ k` at the reference trajectory jet equals
`linShiftFlatOutputJet`. -/
theorem fderiv_shiftFlatOutputJet_eq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (hfg : IsSystemExtensionAlong f g x u)
    (r : Fin m → ℕ) {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    (hφ : ∀ t : ℤ, ContDiffAt ℝ ⊤ (φ t) (trajJet (fun s ↦ g s (x s, u s)) x u q₁ q₂ t))
    (k : ℤ) (Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) :
    let p₀ := trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k
    fderiv ℝ (shiftFlatOutputJet f g r φ k) p₀ Δp = linShiftFlatOutputJet f g r φ k p₀ Δp := by
  dsimp only
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u q₁ (q₂ + Finset.univ.sup r) k
  have hcomp_diff : ∀ (j : Fin m) (a : Fin (r j + 1)),
      HasFDerivAt (fun p ↦ shiftFlatOutputJet f g r φ k p j a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
          ((fderiv ℝ (iterShiftOp f g a.1 φ k) (truncateShift (Nat.sub_le q₁ a.1)
            (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt_succ a.2)
              (Finset.le_sup (Finset.mem_univ j))) q₂) p₀)).comp
            (truncateShift (Nat.sub_le q₁ a.1) (Nat.add_le_add_left
              (Nat.le_trans (Nat.le_of_lt_succ a.2) (Finset.le_sup (Finset.mem_univ j))) q₂))))
        p₀ := by
    intro j a
    let h₁ := Nat.sub_le q₁ a.1
    let h₂ := Nat.add_le_add_left
      (Nat.le_trans (Nat.le_of_lt_succ a.2) (Finset.le_sup (Finset.mem_univ j))) q₂
    have hdiff : DifferentiableAt ℝ (iterShiftOp f g a.1 φ k) (truncateShift h₁ h₂ p₀) := by
      rw [truncateShift_trajJet]
      exact differentiableAt_iterShiftOp_trajJet hx hfg hφ k a.1
    have h1 := hdiff.hasFDerivAt.comp p₀ (truncateShift h₁ h₂).hasFDerivAt
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.comp p₀ h1
  have hpi : HasFDerivAt (shiftFlatOutputJet f g r φ k)
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun a ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
          ((fderiv ℝ (iterShiftOp f g a.1 φ k) (truncateShift (Nat.sub_le q₁ a.1)
            (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt_succ a.2)
              (Finset.le_sup (Finset.mem_univ j))) q₂) p₀)).comp
            (truncateShift (Nat.sub_le q₁ a.1) (Nat.add_le_add_left
              (Nat.le_trans (Nat.le_of_lt_succ a.2) (Finset.le_sup (Finset.mem_univ j))) q₂))))
      p₀ :=
    hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_pi.2 fun a ↦ hcomp_diff j a
  change fderiv ℝ (shiftFlatOutputJet f g r φ k) p₀ Δp = _
  rw [hpi.fderiv]
  rfl

/-- Fréchet derivative of `shiftFlatOutputState f g r φ k` at the reference trajectory jet equals
`linShiftFlatOutputState`. -/
theorem fderiv_shiftFlatOutputState_eq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (hfg : IsSystemExtensionAlong f g x u)
    (r : Fin m → ℕ) {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    (hφ : ∀ t : ℤ, ContDiffAt ℝ ⊤ (φ t) (trajJet (fun s ↦ g s (x s, u s)) x u q₁ q₂ t))
    (k : ℤ) (Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) :
    let p₀ := trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k
    fderiv ℝ (shiftFlatOutputState f g r φ k) p₀ Δp =
      linShiftFlatOutputState f g r φ k p₀ Δp := by
  dsimp only
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u q₁ (q₂ + Finset.univ.sup r) k
  have hjet : DifferentiableAt ℝ (shiftFlatOutputJet f g r φ k) p₀ :=
    (contDiffAt_shiftFlatOutputJet hx hfg r hφ k).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun p ↦ flatJetToStateJet (shiftFlatOutputJet f g r φ k p))
      (flatJetToStateJet.comp (fderiv ℝ (shiftFlatOutputJet f g r φ k) p₀)) p₀ :=
    HasFDerivAt.comp p₀ flatJetToStateJet.hasFDerivAt hjet.hasFDerivAt
  have heq : (fun p ↦ flatJetToStateJet (shiftFlatOutputJet f g r φ k p)) =
      shiftFlatOutputState f g r φ k := rfl
  change fderiv ℝ (shiftFlatOutputState f g r φ k) p₀ Δp = _
  rw [← heq, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_shiftFlatOutputJet_eq hx hfg r hφ k Δp, flatJetToStateJet_linShiftFlatOutputJet]

/-- Un-evaluated linearized state parameterization identity:
`D F_x(k)(L_{v_{lin}} \varphi_{[0, R-1]}) = \Delta x`. -/
theorem IsLocallyFlatOutputAlong.linParamState_linShiftFlatOutputState
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ)
    (Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) :
    let p₀ := trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k
    linParamState g x u r φ F_x k (linShiftFlatOutputState f g r φ k p₀ Δp) = Δp.2.1 := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u q₁ (q₂ + Finset.univ.sup r) k
  let S := shiftFlatOutputState f g r φ k
  have hS_pt : S p₀ = flatStateJetTraj r (flatOutputTraj g x u φ) k :=
    shiftFlatOutputState_trajJet h.is_trajectory r φ k
  have hS_diff : DifferentiableAt ℝ S p₀ :=
    (contDiffAt_shiftFlatOutputState
      h.is_trajectory h.is_extension r h.phi_smooth k).differentiableAt (by simp)
  have hFx_diff : DifferentiableAt ℝ (F_x k) (S p₀) := by
    rw [hS_pt]; exact (h.fx_smooth k).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun p ↦ F_x k (S p))
      ((fderiv ℝ (F_x k) (S p₀)).comp (fderiv ℝ S p₀)) p₀ :=
    hFx_diff.hasFDerivAt.comp p₀ hS_diff.hasFDerivAt
  let L : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hev : (fun p ↦ F_x k (S p)) =ᶠ[𝓝 p₀] L := h.identity_state k
  have hfderiv : (fderiv ℝ (F_x k) (S p₀)).comp (fderiv ℝ S p₀) = L :=
    hcomp.fderiv.symm.trans (L.hasFDerivAt.congr_of_eventuallyEq hev).fderiv
  have happly := congrArg (fun M ↦ M Δp) hfderiv
  rw [ContinuousLinearMap.comp_apply, hS_pt,
    fderiv_shiftFlatOutputState_eq h.is_trajectory h.is_extension r h.phi_smooth k Δp] at happly
  exact happly

/-- Coordinate sum form of `linParamState_linShiftFlatOutputState`. -/
theorem IsLocallyFlatOutputAlong.linParamState_linShiftFlatOutputState_eq_sum
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ)
    (Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) (i : Fin n) :
    let p₀ := trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k
    ∑ l : Fin m, ∑ α : Fin (r l),
      partialFlatState (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k) i l α *
        linShiftFlatOutputState f g r φ k p₀ Δp l α = Δp.2.1 i := by
  dsimp only
  rw [← linParamState_eq_sum g x u r φ F_x k]
  exact congr_fun (h.linParamState_linShiftFlatOutputState k Δp) i

/-- Un-evaluated linearized input parameterization identity:
`D F_u(k)(L_{v_{lin}} \varphi_{[0, R]}) = \Delta u`. -/
theorem IsLocallyFlatOutputAlong.linParamInput_linShiftFlatOutputJet
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ)
    (Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) :
    let p₀ := trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k
    linParamInput g x u r φ F_u k (linShiftFlatOutputJet f g r φ k p₀ Δp) = Δp.2.2 0 := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u q₁ (q₂ + Finset.univ.sup r) k
  let S := shiftFlatOutputJet f g r φ k
  have hS_pt : S p₀ = flatJetTraj r (flatOutputTraj g x u φ) k :=
    shiftFlatOutputJet_trajJet h.is_trajectory r φ k
  have hS_diff : DifferentiableAt ℝ S p₀ :=
    (contDiffAt_shiftFlatOutputJet h.is_trajectory h.is_extension r h.phi_smooth k).differentiableAt
      (by simp)
  have hFu_diff : DifferentiableAt ℝ (F_u k) (S p₀) := by
    rw [hS_pt]; exact (h.fu_smooth k).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun p ↦ F_u k (S p))
      ((fderiv ℝ (F_u k) (S p₀)).comp (fderiv ℝ S p₀)) p₀ :=
    hFu_diff.hasFDerivAt.comp p₀ hS_diff.hasFDerivAt
  let L : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r) →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((q₂ + Finset.univ.sup r) + 1) ↦
      Fin m → ℝ) 0).comp
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hev : (fun p ↦ F_u k (S p)) =ᶠ[𝓝 p₀] L := h.identity_input k
  have hfderiv : (fderiv ℝ (F_u k) (S p₀)).comp (fderiv ℝ S p₀) = L :=
    hcomp.fderiv.symm.trans (L.hasFDerivAt.congr_of_eventuallyEq hev).fderiv
  have happly := congrArg (fun M ↦ M Δp) hfderiv
  rw [ContinuousLinearMap.comp_apply, hS_pt,
    fderiv_shiftFlatOutputJet_eq h.is_trajectory h.is_extension r h.phi_smooth k Δp] at happly
  exact happly

/-- Coordinate sum form of `linParamInput_linShiftFlatOutputJet`. -/
theorem IsLocallyFlatOutputAlong.linParamInput_linShiftFlatOutputJet_eq_sum
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ)
    (Δp : ShiftCoord n m q₁ (q₂ + Finset.univ.sup r)) (j : Fin m) :
    let p₀ := trajJet (fun t ↦ g t (x t, u t)) x u q₁ (q₂ + Finset.univ.sup r) k
    ∑ l : Fin m, ∑ α : Fin (r l + 1),
      partialFlatInput (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k) j l α *
        linShiftFlatOutputJet f g r φ k p₀ Δp l α = Δp.2.2 0 j := by
  dsimp only
  rw [← linParamInput_eq_sum g x u r φ F_u k]
  exact congr_fun (h.linParamInput_linShiftFlatOutputJet k Δp) j

private lemma trajJet_succ_eq_forwardShiftLinCoord
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {Δx : ℤ → Fin n → ℝ} {Δu : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u)
    (hΔx : IsLinearTrajectory (linStateMat f x u) (linInputMat f x u) Δx Δu)
    (l₁ l₂ : ℕ) (k : ℤ) :
    let ζ := fun t ↦ g t (x t, u t)
    let Δζ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
    (trajJet ζ x u l₁ l₂ (k + 1), trajJet Δζ Δx Δu l₁ l₂ (k + 1)) =
      forwardShiftLinCoord f g k l₁ l₂
        (trajJet ζ x u (l₁ - 1) (l₂ + 1) k, trajJet Δζ Δx Δu (l₁ - 1) (l₂ + 1) k) := by
  let ζ := fun t ↦ g t (x t, u t)
  let Δζ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
  refine Prod.ext (trajJet_succ_eq_forwardShiftCoord hx (fun _ ↦ rfl) l₁ l₂ k) ?_
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · by_cases hb : b.1 = 0
    · simp only [trajJet_fst, forwardShiftLinCoord_snd, forwardShiftLinMap_def, hb, ↓reduceDIte,
        trajJet_snd_fst, trajJet_snd_snd, Fin.val_zero, CharP.cast_eq_zero, add_zero]
      have hk : k + 1 - (0 + 1 : ℤ) = k := by ring
      rw [hk, fderiv_ext_eq_extStateMat_add_extInputMat]
    · have hb_lt := b.2
      obtain ⟨b', hb'⟩ : ∃ b' : Fin (l₁ - 1), b = ⟨b'.1 + 1, by omega⟩ :=
        ⟨⟨b.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      have hfst : (forwardShiftLinCoord f g k l₁ l₂
          (trajJet ζ x u (l₁ - 1) (l₂ + 1) k,
            trajJet Δζ Δx Δu (l₁ - 1) (l₂ + 1) k)).2.1 b = Δζ (k - (b'.1 + 1 : ℤ)) := by
        rw [hb', forwardShiftLinCoord_snd, forwardShiftLinMap_fst_succ, trajJet_fst]
      rw [hfst, trajJet_fst]
      exact congrArg Δζ (by rw [hb']; dsimp; ring)
  · simp only [trajJet_snd_fst, forwardShiftLinCoord_snd, forwardShiftLinMap_snd_fst,
      trajJet_snd_snd, Fin.val_zero, CharP.cast_eq_zero, add_zero]
    rw [hΔx k, fderiv_eq_linStateMat_add_linInputMat]
  · simp only [trajJet_snd_snd, forwardShiftLinCoord_snd, forwardShiftLinMap_snd_snd, Fin.val_succ]
    congr 1; omega

/-- Along a nonlinear trajectory `(x, u)` and any trajectory `(Δx, Δu)` of its linearization,
`iterForwardShiftLinCoord` advances the pair of trajectory jets `(trajJet ζ x u, trajJet Δζ Δx Δu)`
by `α` time steps. -/
theorem iterForwardShiftLinCoord_trajJet
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {Δx : ℤ → Fin n → ℝ} {Δu : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u)
    (hΔx : IsLinearTrajectory (linStateMat f x u) (linInputMat f x u) Δx Δu)
    (l₁ l₂ α : ℕ) (k : ℤ) :
    let ζ := fun t ↦ g t (x t, u t)
    let Δζ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
    iterForwardShiftLinCoord f g k l₁ l₂ α
        (trajJet ζ x u (l₁ - α) (l₂ + α) k, trajJet Δζ Δx Δu (l₁ - α) (l₂ + α) k) =
      (trajJet ζ x u l₁ l₂ (k + α), trajJet Δζ Δx Δu l₁ l₂ (k + α)) := by
  dsimp only
  let ζ := fun t ↦ g t (x t, u t)
  let Δζ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
  induction α generalizing k with
  | zero => simp
  | succ α ih =>
    have hstep := trajJet_succ_eq_forwardShiftLinCoord (g := g) hx hΔx (l₁ - α) (l₂ + α) k
    rw [iterForwardShiftLinCoord_succ]
    change iterForwardShiftLinCoord f g (k + 1) l₁ l₂ α
      (forwardShiftLinCoord f g k (l₁ - α) (l₂ + α)
        (trajJet ζ x u ((l₁ - α) - 1) ((l₂ + α) + 1) k,
          trajJet Δζ Δx Δu ((l₁ - α) - 1) ((l₂ + α) + 1) k)) =
      (trajJet ζ x u l₁ l₂ (k + ↑(α + 1)), trajJet Δζ Δx Δu l₁ l₂ (k + ↑(α + 1)))
    rw [← hstep, ih (k + 1), show (k + 1) + (α : ℤ) = k + ↑(α + 1) by omega]

/-- Along any trajectory `(Δx, Δu)` of the linearized system, `L_{v_{lin}}(δ^α φ)` equals
the `α`-th time shift of the linearized flat output `linFlatOutput g x u φ`. -/
theorem linDeriv_iterShiftOp_trajJet
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {Δx : ℤ → Fin n → ℝ} {Δu : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (hfg : IsSystemExtensionAlong f g x u)
    (hΔx : IsLinearTrajectory (linStateMat f x u) (linInputMat f x u) Δx Δu)
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    (hφ : ∀ t : ℤ, ContDiffAt ℝ ⊤ (φ t) (trajJet (fun s ↦ g s (x s, u s)) x u q₁ q₂ t))
    (α : ℕ) (k : ℤ) :
    let ζ := fun t ↦ g t (x t, u t)
    let Δζ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
    linDeriv (iterShiftOp f g α φ) k
        (trajJet ζ x u (q₁ - α) (q₂ + α) k)
        (trajJet Δζ Δx Δu (q₁ - α) (q₂ + α) k) =
      linFlatOutput g x u φ (k + α) (trajJet Δζ Δx Δu q₁ q₂ (k + α)) := by
  dsimp only
  let ζ := fun t ↦ g t (x t, u t)
  let Δζ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
  have hh : ContDiffAt ℝ ⊤ (φ (k + α))
      (iterForwardShiftCoord f g k q₁ q₂ α (trajJet ζ x u (q₁ - α) (q₂ + α) k)) := by
    rw [iterForwardShiftCoord_trajJet hx (fun _ ↦ rfl) q₁ q₂ α k]
    exact hφ (k + α)
  have hf : ∀ (j : ℕ) (_ : j < α), ContDiffAt ℝ ⊤ (f (k + j))
      (iterForwardState f k (trajJet ζ x u (q₁ - α) (q₂ + α) k) j,
        (trajJet ζ x u (q₁ - α) (q₂ + α) k).2.2 ⟨j, by omega⟩) := by
    intro j hj
    rw [iterForwardState_trajJet hx (q₁ - α) (q₂ + α) k j (by omega), trajJet_snd_snd]
    exact (hfg (k + j)).1
  have hg : ∀ (j : ℕ) (_ : j < α), ContDiffAt ℝ ⊤ (g (k + j))
      (iterForwardState f k (trajJet ζ x u (q₁ - α) (q₂ + α) k) j,
        (trajJet ζ x u (q₁ - α) (q₂ + α) k).2.2 ⟨j, by omega⟩) := by
    intro j hj
    rw [iterForwardState_trajJet hx (q₁ - α) (q₂ + α) k j (by omega), trajJet_snd_snd]
    exact (hfg (k + j)).2.1
  change linDeriv (iterShiftOp f g α φ) k (trajJet ζ x u (q₁ - α) (q₂ + α) k)
    (trajJet Δζ Δx Δu (q₁ - α) (q₂ + α) k) = _
  rw [linDeriv_iterShiftOp_eq_iterShiftLinOp α _ hh hf hg, iterShiftLinOp_apply,
    iterForwardShiftCoord_trajJet hx (fun _ ↦ rfl) q₁ q₂ α k]
  have hlin := iterForwardShiftLinCoord_trajJet (g := g) hx hΔx q₁ q₂ α k
  have h2 := congrArg Prod.snd hlin
  dsimp only [ζ, Δζ] at h2 ⊢
  rw [h2]
  rfl

end ChainRuleAndTrajectories

/-! ### 3. Linearized difference-equation identities (`eq:identity_param_nonlinear`) -/

section LinearizedParamDiffEq

variable {n m q₁ q₂ : ℕ}

/-- Forward-shift operator `δ_y` in flat-output coordinates sending a state-jet map
`G : ℤ → FlatStateJet m r → E` to `(k, y) ↦ G (k + 1) (shiftFlatStateJet y)`. -/
def shiftFlatStateOp {E : Type*} {r : Fin m → ℕ} (G : ℤ → FlatStateJet m r → E)
    (k : ℤ) (y : FlatJet m r) : E :=
  G (k + 1) (shiftFlatStateJet y)

theorem shiftFlatStateOp_def {E : Type*} {r : Fin m → ℕ} (G : ℤ → FlatStateJet m r → E)
    (k : ℤ) (y : FlatJet m r) :
    shiftFlatStateOp G k y = G (k + 1) (shiftFlatStateJet y) := rfl

@[simp, grind =]
theorem shiftFlatStateOp_apply {E : Type*} {r : Fin m → ℕ} (G : ℤ → FlatStateJet m r → E)
    (k : ℤ) (y : FlatJet m r) :
    shiftFlatStateOp G k y = G (k + 1) (shiftFlatStateJet y) := rfl

/-- Operator form `δ_y(F_x)(k, y) = f(k, F_x(k, y_{[0..R-1]}), F_u(k, y_{[0..R]}))` of
`param_identity`. -/
theorem IsLocallyFlatOutputAlong.shiftFlatStateOp_paramState_eventuallyEq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) :
    ∀ᶠ y in 𝓝 (flatJetTraj r (flatOutputTraj g x u φ) k),
      shiftFlatStateOp F_x k y = f k (F_x k (flatJetToStateJet y), F_u k y) :=
  h.param_identity k

/-- Linearization of `param_identity`:
`D F_x(k + 1)(y_{[1..R]}) = A(k) D F_x(k)(y_{[0..R-1]}) + B(k) D F_u(k)(y_{[0..R]})`. -/
theorem IsLocallyFlatOutputAlong.linParam_diff_eq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ) (Δy : FlatJet m r) :
    linParamState g x u r φ F_x (k + 1) (shiftFlatStateJet Δy) =
      linStateMat f x u k *ᵥ linParamState g x u r φ F_x k (flatJetToStateJet Δy) +
        linInputMat f x u k *ᵥ linParamInput g x u r φ F_u k Δy := by
  let y₀ := flatJetTraj r (flatOutputTraj g x u φ) k
  let z₀ := flatStateJetTraj r (flatOutputTraj g x u φ) k
  let z₁ := flatStateJetTraj r (flatOutputTraj g x u φ) (k + 1)
  have hlhs_diff : HasFDerivAt (fun y : FlatJet m r ↦ F_x (k + 1) (shiftFlatStateJet y))
      ((fderiv ℝ (F_x (k + 1)) z₁).comp shiftFlatStateJet) y₀ := by
    have hdiff : DifferentiableAt ℝ (F_x (k + 1)) (shiftFlatStateJet y₀) := by
      rw [shiftFlatStateJet_flatJetTraj]; exact (h.fx_smooth (k + 1)).differentiableAt (by simp)
    have hc := hdiff.hasFDerivAt.comp y₀ shiftFlatStateJet.hasFDerivAt
    rwa [shiftFlatStateJet_flatJetTraj] at hc
  have hfx_diff : HasFDerivAt (fun y : FlatJet m r ↦ F_x k (flatJetToStateJet y))
      ((fderiv ℝ (F_x k) z₀).comp flatJetToStateJet) y₀ := by
    have hdiff : DifferentiableAt ℝ (F_x k) (flatJetToStateJet y₀) := by
      rw [flatJetToStateJet_flatJetTraj]; exact (h.fx_smooth k).differentiableAt (by simp)
    have hc := hdiff.hasFDerivAt.comp y₀ flatJetToStateJet.hasFDerivAt
    rwa [flatJetToStateJet_flatJetTraj] at hc
  have hfu_diff : HasFDerivAt (F_u k) (fderiv ℝ (F_u k) y₀) y₀ :=
    ((h.fu_smooth k).differentiableAt (by simp)).hasFDerivAt
  have hf_diff : DifferentiableAt ℝ (f k) (F_x k (flatJetToStateJet y₀), F_u k y₀) := by
    rw [flatJetToStateJet_flatJetTraj, h.paramState_trajJet k, h.paramInput_trajJet k]
    exact (h.is_extension k).1.differentiableAt (by simp)
  have hrhs_diff : HasFDerivAt (fun y : FlatJet m r ↦ f k (F_x k (flatJetToStateJet y), F_u k y))
      ((fderiv ℝ (f k) (x k, u k)).comp
        (((fderiv ℝ (F_x k) z₀).comp flatJetToStateJet).prod (fderiv ℝ (F_u k) y₀))) y₀ := by
    have hp := hf_diff.hasFDerivAt.comp y₀ (hfx_diff.prodMk hfu_diff)
    rwa [flatJetToStateJet_flatJetTraj, h.paramState_trajJet k, h.paramInput_trajJet k] at hp
  have hfeq :=
    (hlhs_diff.congr_of_eventuallyEq
      ((h.param_identity k).mono fun _ hy ↦ hy.symm)).fderiv.symm.trans hrhs_diff.fderiv
  have happly := congrArg (fun M ↦ M Δy) hfeq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at happly
  rw [fderiv_eq_linStateMat_add_linInputMat] at happly
  exact happly

/-- Zeroth-shift (`\alpha^j = 0`) partial-derivative identity from differentiating
`param_identity`. -/
theorem IsLocallyFlatOutputAlong.partialFlatState_succ_eq_zero
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ)
    (i : Fin n) (j : Fin m) :
    (0 : ℝ) =
      (∑ s : Fin n, linStateMat f x u k i s *
        (if h0 : 0 < r j then
          partialFlatState (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k) s j ⟨0, h0⟩
        else 0)) +
      (∑ l : Fin m, linInputMat f x u k i l *
        partialFlatInput (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k) l j 0) := by
  let Δy : FlatJet m r := Pi.single (M := fun s ↦ Fin (r s + 1) → ℝ) j (Pi.single 0 (1 : ℝ))
  have hsh : shiftFlatStateJet Δy = 0 := by
    ext l β
    by_cases hlj : l = j
    · subst hlj
      simp [Δy, Fin.ext_iff]
    · simp [Δy, Pi.single_eq_of_ne hlj]
  have htr : flatJetToStateJet Δy =
      if h0 : 0 < r j then
        Pi.single (M := fun s ↦ Fin (r s) → ℝ) j (Pi.single ⟨0, h0⟩ (1 : ℝ))
      else 0 := by
    split_ifs with h0
    · ext l β
      by_cases hlj : l = j
      · subst hlj
        simp [Δy, Pi.single_apply, Fin.ext_iff]
      · simp [Δy, Pi.single_eq_of_ne hlj]
    · ext l β
      by_cases hlj : l = j
      · subst hlj
        exact absurd (lt_of_le_of_lt (Nat.zero_le _) β.2) h0
      · simp [Δy, Pi.single_eq_of_ne hlj]
  have hdiff := congr_fun (h.linParam_diff_eq k Δy) i
  rw [hsh, ContinuousLinearMap.map_zero, Pi.zero_apply] at hdiff
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hdiff
  conv_lhs => rw [hdiff]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_) rfl
  split_ifs with h0
  · rw [htr, dite_eq_left h0]; rfl
  · rw [htr, dite_eq_right h0, ContinuousLinearMap.map_zero, Pi.zero_apply]

/-- Positive-shift (`1 \le \alpha^j \le r^j`) partial-derivative identity from differentiating
`param_identity`. -/
theorem IsLocallyFlatOutputAlong.partialFlatState_succ_eq_succ
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ)
    (i : Fin n) (j : Fin m) (α : Fin (r j)) :
    partialFlatState (F_x (k + 1)) (flatStateJetTraj r (flatOutputTraj g x u φ) (k + 1)) i j α =
      (∑ s : Fin n, linStateMat f x u k i s *
        (if hα : α.1 + 1 < r j then
          partialFlatState (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k)
            s j ⟨α.1 + 1, hα⟩
        else 0)) +
      (∑ l : Fin m, linInputMat f x u k i l *
        partialFlatInput (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k) l j α.succ) := by
  let Δy : FlatJet m r :=
    Pi.single (M := fun s ↦ Fin (r s + 1) → ℝ) j (Pi.single α.succ (1 : ℝ))
  have hsh : shiftFlatStateJet Δy =
      Pi.single (M := fun s ↦ Fin (r s) → ℝ) j (Pi.single α (1 : ℝ)) := by
    ext l β
    by_cases hlj : l = j
    · subst hlj
      simp [Δy, Pi.single_apply, Fin.ext_iff]
    · simp [Δy, Pi.single_eq_of_ne hlj]
  have htr : flatJetToStateJet Δy =
      if hα : α.1 + 1 < r j then
        Pi.single (M := fun s ↦ Fin (r s) → ℝ) j (Pi.single ⟨α.1 + 1, hα⟩ (1 : ℝ))
      else 0 := by
    split_ifs with hα
    · ext l β
      by_cases hlj : l = j
      · subst hlj
        simp [Δy, Pi.single_apply, Fin.ext_iff]
      · simp [Δy, Pi.single_eq_of_ne hlj]
    · ext l β
      by_cases hlj : l = j
      · subst hlj
        have hne : β.1 ≠ α.1 + 1 := by have := β.2; omega
        simp [Δy, Fin.ext_iff, hne]
      · simp [Δy, Pi.single_eq_of_ne hlj]
  have hdiff := congr_fun (h.linParam_diff_eq k Δy) i
  rw [hsh] at hdiff
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hdiff
  change (linParamState g x u r φ F_x (k + 1))
      (Pi.single (M := fun s ↦ Fin (r s) → ℝ) j (Pi.single α (1 : ℝ))) i = _
  rw [hdiff]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_) rfl
  split_ifs with hα
  · rw [htr, dite_eq_left hα]; rfl
  · rw [htr, dite_eq_right hα, ContinuousLinearMap.map_zero, Pi.zero_apply]

/-- Summed linearized parameterization difference-equation identity. -/
theorem IsLocallyFlatOutputAlong.linParam_diff_eq_sum
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ)
    (Δy : FlatJet m r) (i : Fin n) :
    (∑ j : Fin m, ∑ α : Fin (r j),
      partialFlatState (F_x (k + 1)) (flatStateJetTraj r (flatOutputTraj g x u φ) (k + 1)) i j α *
        Δy j α.succ) =
      (∑ s : Fin n, linStateMat f x u k i s *
        ∑ j : Fin m, ∑ α : Fin (r j),
          partialFlatState (F_x k) (flatStateJetTraj r (flatOutputTraj g x u φ) k) s j α *
            Δy j α.castSucc) +
      (∑ l : Fin m, linInputMat f x u k i l *
        ∑ j : Fin m, ∑ α : Fin (r j + 1),
          partialFlatInput (F_u k) (flatJetTraj r (flatOutputTraj g x u φ) k) l j α *
            Δy j α) := by
  have hdiff := congr_fun (h.linParam_diff_eq k Δy) i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hdiff
  rw [linParamState_eq_sum] at hdiff
  simp only [shiftFlatStateJet_apply] at hdiff
  rw [hdiff]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    rw [linParamState_eq_sum]
    rfl
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    exact linParamInput_eq_sum g x u r φ F_u k Δy l

end LinearizedParamDiffEq

/-! ### 4. Inverse trajectory identity and main linearization theorem -/

section MainTheorem

variable {n m q₁ q₂ : ℕ}

private lemma paramShiftCoord_diff_eq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) (k : ℤ)
    (Δy : ℤ → Fin m → ℝ) :
    let y₀ := flatOutputTraj g x u φ
    let w₀ := flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y₀ k
    let Δw := flatWindowTraj q₁ (q₂ + Finset.univ.sup r) Δy k
    let Δx : ℤ → Fin n → ℝ := fun t ↦ linParamState g x u r φ F_x t (flatStateJetTraj r Δy t)
    let Δu : ℤ → Fin m → ℝ := fun t ↦ linParamInput g x u r φ F_u t (flatJetTraj r Δy t)
    let Δζ : ℤ → Fin m → ℝ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
    HasFDerivAt (paramShiftCoord g r F_x F_u k)
      (fderiv ℝ (paramShiftCoord g r F_x F_u k) w₀) w₀ ∧
      fderiv ℝ (paramShiftCoord g r F_x F_u k) w₀ Δw = trajJet Δζ Δx Δu q₁ q₂ k := by
  let y₀ := flatOutputTraj g x u φ
  let rMax := Finset.univ.sup r
  let w₀ := flatWindowTraj q₁ (q₂ + rMax) y₀ k
  let Δw := flatWindowTraj q₁ (q₂ + rMax) Δy k
  let Δx : ℤ → Fin n → ℝ := fun t ↦ linParamState g x u r φ F_x t (flatStateJetTraj r Δy t)
  let Δu : ℤ → Fin m → ℝ := fun t ↦ linParamInput g x u r φ F_u t (flatJetTraj r Δy t)
  let Δζ : ℤ → Fin m → ℝ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
  have h1 : ∀ b : Fin q₁, ∃ L_b : FlatWindow m q₁ (q₂ + rMax) →L[ℝ] (Fin m → ℝ),
      HasFDerivAt (fun w ↦ (paramShiftCoord g r F_x F_u k w).1 b) L_b w₀ ∧
        L_b Δw = Δζ (k - (b.1 + 1 : ℤ)) := by
    intro b
    let t := k - (b.1 + 1 : ℤ)
    let LX := flatWindowToStateJet (m := m) q₁ (q₂ + rMax) r (q₁ - (b.1 + 1)) (by omega)
    let LU := flatWindowToJet (m := m) q₁ (q₂ + rMax) r (q₁ - (b.1 + 1)) (by omega)
    have htb : k - (q₁ : ℤ) + ((q₁ - (b.1 + 1) : ℕ) : ℤ) = t := by
      have := b.2; omega
    have hX_pt : LX w₀ = flatStateJetTraj r y₀ t := by
      simp only [LX, w₀, flatWindowToStateJet_flatWindowTraj, htb]
    have hU_pt : LU w₀ = flatJetTraj r y₀ t := by
      simp only [LU, w₀, flatWindowToJet_flatWindowTraj, htb]
    have hX_Δ : LX Δw = flatStateJetTraj r Δy t := by
      simp only [LX, Δw, flatWindowToStateJet_flatWindowTraj, htb]
    have hU_Δ : LU Δw = flatJetTraj r Δy t := by
      simp only [LU, Δw, flatWindowToJet_flatWindowTraj, htb]
    have hFx_diff : HasFDerivAt (fun w ↦ F_x t (LX w))
        ((linParamState g x u r φ F_x t).comp LX) w₀ := by
      have hd : DifferentiableAt ℝ (F_x t) (LX w₀) := by
        rw [hX_pt]; exact (h.fx_smooth t).differentiableAt (by simp)
      simpa [linParamState_def, hX_pt] using hd.hasFDerivAt.comp w₀ LX.hasFDerivAt
    have hFu_diff : HasFDerivAt (fun w ↦ F_u t (LU w))
        ((linParamInput g x u r φ F_u t).comp LU) w₀ := by
      have hd : DifferentiableAt ℝ (F_u t) (LU w₀) := by
        rw [hU_pt]; exact (h.fu_smooth t).differentiableAt (by simp)
      simpa [linParamInput_def, hU_pt] using hd.hasFDerivAt.comp w₀ LU.hasFDerivAt
    have hg_diff : DifferentiableAt ℝ (g t) (F_x t (LX w₀), F_u t (LU w₀)) := by
      rw [hX_pt, hU_pt, h.paramState_trajJet t, h.paramInput_trajJet t]
      exact (h.is_extension t).2.1.differentiableAt (by simp)
    let L_b : FlatWindow m q₁ (q₂ + rMax) →L[ℝ] (Fin m → ℝ) :=
      (fderiv ℝ (g t) (x t, u t)).comp
        (((linParamState g x u r φ F_x t).comp LX).prod ((linParamInput g x u r φ F_u t).comp LU))
    refine ⟨L_b, ?_, ?_⟩
    · have hc := hg_diff.hasFDerivAt.comp w₀ (hFx_diff.prodMk hFu_diff)
      rwa [hX_pt, hU_pt, h.paramState_trajJet t, h.paramInput_trajJet t] at hc
    · simp only [L_b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hX_Δ, hU_Δ]
      exact fderiv_ext_eq_extStateMat_add_extInputMat g x u t _ _
  choose L1 hL1_diff hL1_val using h1
  let LX0 := flatWindowToStateJet (m := m) q₁ (q₂ + rMax) r q₁ (by omega)
  have hX0_pt : LX0 w₀ = flatStateJetTraj r y₀ k := by simp [LX0, w₀]
  have hX0_Δ : LX0 Δw = flatStateJetTraj r Δy k := by simp [LX0, Δw]
  let L2 := (linParamState g x u r φ F_x k).comp LX0
  have hL2_diff : HasFDerivAt (fun w ↦ (paramShiftCoord g r F_x F_u k w).2.1) L2 w₀ := by
    have hd : DifferentiableAt ℝ (F_x k) (LX0 w₀) := by
      rw [hX0_pt]; exact (h.fx_smooth k).differentiableAt (by simp)
    simpa [L2, linParamState_def, hX0_pt, paramShiftCoord_def] using
      hd.hasFDerivAt.comp w₀ LX0.hasFDerivAt
  have hL2_val : L2 Δw = Δx k := by simp [L2, hX0_Δ, Δx]
  have h3 : ∀ c : Fin (q₂ + 1), ∃ L_c : FlatWindow m q₁ (q₂ + rMax) →L[ℝ] (Fin m → ℝ),
      HasFDerivAt (fun w ↦ (paramShiftCoord g r F_x F_u k w).2.2 c) L_c w₀ ∧
        L_c Δw = Δu (k + (c.1 : ℤ)) := by
    intro c
    let t := k + (c.1 : ℤ)
    let LU := flatWindowToJet (m := m) q₁ (q₂ + rMax) r (q₁ + c.1) (by omega)
    have htc : k - (q₁ : ℤ) + ((q₁ + c.1 : ℕ) : ℤ) = t := by
      dsimp only [t]; push_cast; ring
    have hU_pt : LU w₀ = flatJetTraj r y₀ t := by
      simp only [LU, w₀, flatWindowToJet_flatWindowTraj, htc]
    have hU_Δ : LU Δw = flatJetTraj r Δy t := by
      simp only [LU, Δw, flatWindowToJet_flatWindowTraj, htc]
    let L_c := (linParamInput g x u r φ F_u t).comp LU
    refine ⟨L_c, ?_, ?_⟩
    · have hd : DifferentiableAt ℝ (F_u t) (LU w₀) := by
        rw [hU_pt]; exact (h.fu_smooth t).differentiableAt (by simp)
      simpa [L_c, linParamInput_def, hU_pt, paramShiftCoord_def] using
        hd.hasFDerivAt.comp w₀ LU.hasFDerivAt
    · simp only [L_c, ContinuousLinearMap.comp_apply, hU_Δ, Δu]; rfl
  choose L3 hL3_diff hL3_val using h3
  have hfull : HasFDerivAt (paramShiftCoord g r F_x F_u k)
      ((ContinuousLinearMap.pi L1).prod (L2.prod (ContinuousLinearMap.pi L3))) w₀ :=
    (hasFDerivAt_pi.2 hL1_diff).prodMk (hL2_diff.prodMk (hasFDerivAt_pi.2 hL3_diff))
  refine ⟨hfull.differentiableAt.hasFDerivAt, ?_⟩
  rw [hfull.fderiv]
  refine Prod.ext (funext fun b ↦ hL1_val b) (Prod.ext hL2_val (funext fun c ↦ hL3_val c))

/-- Linearization of `inverse_identity`: every trajectory `Δy` produces linearized variables
`(Δx, Δu)` via `(linParamState, linParamInput)` that evaluate back to `Δy` under `linFlatOutput`. -/
theorem IsLocallyFlatOutputAlong.linParam_inverse_trajectory
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u)
    (Δy : ℤ → Fin m → ℝ) (k : ℤ) :
    let Δx : ℤ → Fin n → ℝ := fun t ↦ linParamState g x u r φ F_x t (flatStateJetTraj r Δy t)
    let Δu : ℤ → Fin m → ℝ := fun t ↦ linParamInput g x u r φ F_u t (flatJetTraj r Δy t)
    let Δζ : ℤ → Fin m → ℝ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
    linFlatOutput g x u φ k (trajJet Δζ Δx Δu q₁ q₂ k) = Δy k := by
  let y₀ := flatOutputTraj g x u φ
  let w₀ := flatWindowTraj q₁ (q₂ + Finset.univ.sup r) y₀ k
  let Δw := flatWindowTraj q₁ (q₂ + Finset.univ.sup r) Δy k
  obtain ⟨hps_diff, hps_val⟩ := paramShiftCoord_diff_eq h k Δy
  have hps_pt : paramShiftCoord g r F_x F_u k w₀ =
      trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k :=
    paramShiftCoord_flatWindowTraj h.paramState_trajJet h.paramInput_trajJet k
  have hφ_diff : DifferentiableAt ℝ (φ k) (paramShiftCoord g r F_x F_u k w₀) := by
    rw [hps_pt]; exact (h.phi_smooth k).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun w ↦ φ k (paramShiftCoord g r F_x F_u k w))
      ((fderiv ℝ (φ k) (paramShiftCoord g r F_x F_u k w₀)).comp
        (fderiv ℝ (paramShiftCoord g r F_x F_u k) w₀)) w₀ :=
    hφ_diff.hasFDerivAt.comp w₀ hps_diff
  let C := flatWindowCenter (m := m) q₁ (q₂ + Finset.univ.sup r)
  have hfderiv : (fderiv ℝ (φ k) (paramShiftCoord g r F_x F_u k w₀)).comp
      (fderiv ℝ (paramShiftCoord g r F_x F_u k) w₀) = C :=
    hcomp.fderiv.symm.trans (C.hasFDerivAt.congr_of_eventuallyEq (h.inverse_identity k)).fderiv
  have happly := congrArg (fun M ↦ M Δw) hfderiv
  rw [ContinuousLinearMap.comp_apply, hps_pt, hps_val] at happly
  dsimp only [C, Δw] at happly
  rw [flatWindowCenter_flatWindowTraj] at happly
  exact happly

/-- if `(g, φ, F_x, F_u)` witnesses
local flatness of the nonlinear discrete-time system `f` along trajectory `(x, u)`, then
`(linFlatOutput g x u φ, linParamState g x u r φ F_x, linParamInput g x u r φ F_u)` witnesses
global linear flatness `IsLinearFlatOutput` of the linearized LTV system `(A, B)` along `(x, u)`. -/
theorem IsLocallyFlatOutputAlong.isLinearFlatOutput
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) :
    IsLinearFlatOutput (linStateMat f x u) (linInputMat f x u)
      (extStateMat g x u) (extInputMat g x u) q₁ q₂ r
      (linFlatOutput g x u φ)
      (linParamState g x u r φ F_x)
      (linParamInput g x u r φ F_u) := by
  refine ⟨extMat_det_ne_zero h.is_extension, ?_, h.linParam_diff_eq, ?_⟩
  · intro Δx Δu hΔx
    dsimp only
    intro k
    let ζ := fun t ↦ g t (x t, u t)
    let Δζ := fun t ↦ extStateMat g x u t *ᵥ Δx t + extInputMat g x u t *ᵥ Δu t
    let Δy := fun t ↦ linFlatOutput g x u φ t (trajJet Δζ Δx Δu q₁ q₂ t)
    let p₀ := trajJet ζ x u q₁ (q₂ + Finset.univ.sup r) k
    let Δp₀ := trajJet Δζ Δx Δu q₁ (q₂ + Finset.univ.sup r) k
    have hst : linShiftFlatOutputState f g r φ k p₀ Δp₀ = flatStateJetTraj r Δy k := by
      ext j a
      rw [linShiftFlatOutputState_def, truncateShift_trajJet, truncateShift_trajJet,
        linDeriv_iterShiftOp_trajJet h.is_trajectory h.is_extension hΔx h.phi_smooth a.1 k,
        flatStateJetTraj_apply]
    have hin : linShiftFlatOutputJet f g r φ k p₀ Δp₀ = flatJetTraj r Δy k := by
      ext j a
      rw [linShiftFlatOutputJet_def, truncateShift_trajJet, truncateShift_trajJet,
        linDeriv_iterShiftOp_trajJet h.is_trajectory h.is_extension hΔx h.phi_smooth a.1 k,
        flatJetTraj_apply]
    refine ⟨?_, ?_⟩
    · have hst' := (h.linParamState_linShiftFlatOutputState k Δp₀).symm
      dsimp only [p₀, Δp₀] at hst hst'
      rw [hst] at hst'
      dsimp only [Δy, Δζ] at hst'
      exact hst'
    · have hin' := (h.linParamInput_linShiftFlatOutputJet k Δp₀).symm
      dsimp only [p₀, Δp₀] at hin hin'
      rw [hin, trajJet_snd_snd] at hin'
      simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero] at hin'
      exact hin'
  · intro Δy
    exact h.linParam_inverse_trajectory Δy

/-- A locally flat output along `(x, u)` makes the linearized LTV system globally linearly flat. -/
theorem IsLocallyFlatOutputAlong.isLinearFlat
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) :
    IsLinearFlat (linStateMat f x u) (linInputMat f x u) :=
  ⟨extStateMat g x u, extInputMat g x u, q₁, q₂, r,
    linFlatOutput g x u φ, linParamState g x u r φ F_x, linParamInput g x u r φ F_u,
    h.isLinearFlatOutput⟩

/-- Local flatness along `(x, u)` implies global linear flatness of the linearization along
`(x, u)`. -/
theorem IsLocallyFlatAlong.isLinearFlat
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (h : IsLocallyFlatAlong f x u) :
    IsLinearFlat (linStateMat f x u) (linInputMat f x u) := by
  obtain ⟨_, _, _, _, _, _, _, hflat⟩ := h
  exact hflat.isLinearFlat

/-- A locally flat output along `(x, u)` implies uniform linear reachability of `(A, B)`. -/
theorem IsLocallyFlatOutputAlong.isUniformlyLinearReachable
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) :
    IsUniformlyLinearReachable (linStateMat f x u) (linInputMat f x u) :=
  h.isLinearFlatOutput.isUniformlyLinearReachable

/-- Local flatness along `(x, u)` implies uniform linear reachability of `(A, B)`. -/
theorem IsLocallyFlatAlong.isUniformlyLinearReachable
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (h : IsLocallyFlatAlong f x u) :
    IsUniformlyLinearReachable (linStateMat f x u) (linInputMat f x u) :=
  h.isLinearFlat.isUniformlyLinearReachable

/-- A locally flat output along `(x, u)` implies linear reachability of `(A, B)`. -/
theorem IsLocallyFlatOutputAlong.isLinearReachable
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatStateJet m r → (Fin n → ℝ)} {F_u : ℤ → FlatJet m r → (Fin m → ℝ)}
    (h : IsLocallyFlatOutputAlong f g x u q₁ q₂ r φ F_x F_u) :
    IsLinearReachable (linStateMat f x u) (linInputMat f x u) :=
  h.isLinearFlat.isLinearReachable

/-- Local flatness along `(x, u)` implies linear reachability of `(A, B)`. -/
theorem IsLocallyFlatAlong.isLinearReachable
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (h : IsLocallyFlatAlong f x u) :
    IsLinearReachable (linStateMat f x u) (linInputMat f x u) :=
  h.isLinearFlat.isLinearReachable

/-- Two-sided local flatness along `(x, u)` implies global linear flatness of the linearization
along `(x, u)`. -/
theorem IsTwoSidedFlatOutputAlong.isLinearFlat
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r₁ r₂ : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatTwoSidedStateJet m r₁ r₂ → (Fin n → ℝ)}
    {F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)}
    (h : IsTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ φ F_x F_u) :
    IsLinearFlat (linStateMat f x u) (linInputMat f x u) :=
  h.toForward.isLinearFlat

/-- Two-sided local flatness along `(x, u)` implies uniform linear reachability of `(A, B)`. -/
theorem IsTwoSidedFlatOutputAlong.isUniformlyLinearReachable
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r₁ r₂ : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatTwoSidedStateJet m r₁ r₂ → (Fin n → ℝ)}
    {F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)}
    (h : IsTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ φ F_x F_u) :
    IsUniformlyLinearReachable (linStateMat f x u) (linInputMat f x u) :=
  h.toForward.isUniformlyLinearReachable

/-- Two-sided local flatness along `(x, u)` implies linear reachability of `(A, B)`. -/
theorem IsTwoSidedFlatOutputAlong.isLinearReachable
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r₁ r₂ : Fin m → ℕ} {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatTwoSidedStateJet m r₁ r₂ → (Fin n → ℝ)}
    {F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)}
    (h : IsTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ φ F_x F_u) :
    IsLinearReachable (linStateMat f x u) (linInputMat f x u) :=
  h.toForward.isLinearReachable

/-- Necessary condition for flatness: if `m < n` and the
linearization along `(x, u)` satisfies `A(k + 1) B(k) = 0` for all `k`, then the nonlinear
system is not locally flat along `(x, u)`. -/
theorem not_isLocallyFlatAlong_of_mul_succ_eq_zero
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hmn : m < n)
    (hAB : ∀ k : ℤ, linStateMat f x u (k + 1) * linInputMat f x u k = 0) :
    ¬ IsLocallyFlatAlong f x u :=
  fun hf ↦ not_isLinearFlat_of_mul_succ_eq_zero hmn hAB hf.isLinearFlat

/-- Equilibrium specialization of `not_isLocallyFlatAlong_of_mul_succ_eq_zero`. -/
theorem not_isLocallyFlatAroundEquilibrium_of_mul_succ_eq_zero
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    (hmn : m < n)
    (hAB : ∀ k : ℤ,
      linStateMat f (fun _ ↦ x₀) (fun _ ↦ u₀) (k + 1) *
        linInputMat f (fun _ ↦ x₀) (fun _ ↦ u₀) k = 0) :
    ¬ IsLocallyFlatAroundEquilibrium f x₀ u₀ :=
  fun hf ↦ not_isLocallyFlatAlong_of_mul_succ_eq_zero hmn hAB hf.2

end MainTheorem

end Papers.arxiv_2210_09247

end
