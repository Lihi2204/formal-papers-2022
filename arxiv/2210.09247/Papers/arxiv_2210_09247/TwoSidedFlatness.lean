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
public import Papers.arxiv_2210_09247.LtvSystems
public import Papers.arxiv_2210_09247.NonlinearFlatness
public import Papers.arxiv_2210_09247.BackwardShifts

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Two-Sided Trajectory Flatness and Elimination of Backward Flat-Output Shifts

This module formalizes two-sided flat-output jet spaces and two-sided local flatness along a
trajectory, proving that replacing each flat-output component by its highest occurring backward
shift reduces any two-sided flat output to a forward-shift flat output.

## Main declarations

* `Papers.arxiv_2210_09247.FlatTwoSidedJet`, `Papers.arxiv_2210_09247.FlatTwoSidedStateJet`,
  `Papers.arxiv_2210_09247.flatTwoSidedJetToStateJet`,
  `Papers.arxiv_2210_09247.shiftFlatTwoSidedStateJet`,
  `Papers.arxiv_2210_09247.flatTwoSidedJetTraj`,
  `Papers.arxiv_2210_09247.flatTwoSidedStateJetTraj`,
  `Papers.arxiv_2210_09247.flatTwoSidedJetEquiv`,
  `Papers.arxiv_2210_09247.flatTwoSidedStateJetEquiv`,
  `Papers.arxiv_2210_09247.shiftTwoSidedFlatOutputJet`,
  `Papers.arxiv_2210_09247.shiftTwoSidedFlatOutputState`,
  `Papers.arxiv_2210_09247.twoSidedParamShiftCoord`,
  `Papers.arxiv_2210_09247.shiftFlatOutputBackward`.
* `Papers.arxiv_2210_09247.IsTwoSidedFlatOutputAlong`,
  `Papers.arxiv_2210_09247.IsTwoSidedFlatOutputAlong.toForward`.

## Source correspondence

Formalizes Section 2 of `arXiv:2210.09247v1` (`IFAC_2023.tex`,
, , ,
lines 154–188 and 322–328).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2210_09247

/-! ### 1. Two-sided flat-output jet spaces and evaluators -/

section TwoSidedFlatness

variable {n m : ℕ}

/-- Full two-sided flat-output jet space `(j : Fin m) → Fin (r₁ j + r₂ j + 1) → ℝ`
containing shifts `-r₁ j, ..., r₂ j` of component `j`. -/
abbrev FlatTwoSidedJet (m : ℕ) (r₁ r₂ : Fin m → ℕ) : Type :=
  (j : Fin m) → Fin (r₁ j + r₂ j + 1) → ℝ

/-- State-parameterizing two-sided flat-output jet space
`(j : Fin m) → Fin (r₁ j + r₂ j) → ℝ` containing shifts `-r₁ j, ..., r₂ j - 1`. -/
abbrev FlatTwoSidedStateJet (m : ℕ) (r₁ r₂ : Fin m → ℕ) : Type :=
  (j : Fin m) → Fin (r₁ j + r₂ j) → ℝ

/-- Continuous linear truncation `FlatTwoSidedJet m r₁ r₂ →L[ℝ] FlatTwoSidedStateJet m r₁ r₂`
retaining shifts `-r₁ j, ..., r₂ j - 1`. -/
def flatTwoSidedJetToStateJet {r₁ r₂ : Fin m → ℕ} :
    FlatTwoSidedJet m r₁ r₂ →L[ℝ] FlatTwoSidedStateJet m r₁ r₂ where
  toFun y j a := y j a.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a.castSucc).comp (continuous_apply j)

theorem flatTwoSidedJetToStateJet_def {r₁ r₂ : Fin m → ℕ} :
    (flatTwoSidedJetToStateJet : FlatTwoSidedJet m r₁ r₂ → FlatTwoSidedStateJet m r₁ r₂) =
      fun y j a ↦ y j a.castSucc := rfl

@[simp, grind =]
theorem flatTwoSidedJetToStateJet_apply {r₁ r₂ : Fin m → ℕ} (y : FlatTwoSidedJet m r₁ r₂)
    (j : Fin m) (a : Fin (r₁ j + r₂ j)) :
    flatTwoSidedJetToStateJet y j a = y j a.castSucc := rfl

/-- Continuous linear forward shift `FlatTwoSidedJet m r₁ r₂ →L[ℝ] FlatTwoSidedStateJet m r₁ r₂`
retaining shifts `-r₁ j + 1, ..., r₂ j`. -/
def shiftFlatTwoSidedStateJet {r₁ r₂ : Fin m → ℕ} :
    FlatTwoSidedJet m r₁ r₂ →L[ℝ] FlatTwoSidedStateJet m r₁ r₂ where
  toFun y j a := y j a.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a.succ).comp (continuous_apply j)

theorem shiftFlatTwoSidedStateJet_def {r₁ r₂ : Fin m → ℕ} :
    (shiftFlatTwoSidedStateJet : FlatTwoSidedJet m r₁ r₂ → FlatTwoSidedStateJet m r₁ r₂) =
      fun y j a ↦ y j a.succ := rfl

@[simp, grind =]
theorem shiftFlatTwoSidedStateJet_apply {r₁ r₂ : Fin m → ℕ} (y : FlatTwoSidedJet m r₁ r₂)
    (j : Fin m) (a : Fin (r₁ j + r₂ j)) :
    shiftFlatTwoSidedStateJet y j a = y j a.succ := rfl

/-- Evaluation of a flat-output trajectory `y` on `FlatTwoSidedJet m r₁ r₂` at time `k`. -/
def flatTwoSidedJetTraj (r₁ r₂ : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    FlatTwoSidedJet m r₁ r₂ :=
  fun j a ↦ y (k - (r₁ j : ℤ) + (a.1 : ℤ)) j

theorem flatTwoSidedJetTraj_def (r₁ r₂ : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatTwoSidedJetTraj r₁ r₂ y k = fun j a ↦ y (k - (r₁ j : ℤ) + (a.1 : ℤ)) j := rfl

@[simp, grind =]
theorem flatTwoSidedJetTraj_apply (r₁ r₂ : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ)
    (j : Fin m) (a : Fin (r₁ j + r₂ j + 1)) :
    flatTwoSidedJetTraj r₁ r₂ y k j a = y (k - (r₁ j : ℤ) + (a.1 : ℤ)) j := rfl

/-- Evaluation of a flat-output trajectory `y` on `FlatTwoSidedStateJet m r₁ r₂` at time `k`. -/
def flatTwoSidedStateJetTraj (r₁ r₂ : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    FlatTwoSidedStateJet m r₁ r₂ :=
  fun j a ↦ y (k - (r₁ j : ℤ) + (a.1 : ℤ)) j

theorem flatTwoSidedStateJetTraj_def (r₁ r₂ : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatTwoSidedStateJetTraj r₁ r₂ y k = fun j a ↦ y (k - (r₁ j : ℤ) + (a.1 : ℤ)) j := rfl

@[simp, grind =]
theorem flatTwoSidedStateJetTraj_apply (r₁ r₂ : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ)
    (j : Fin m) (a : Fin (r₁ j + r₂ j)) :
    flatTwoSidedStateJetTraj r₁ r₂ y k j a = y (k - (r₁ j : ℤ) + (a.1 : ℤ)) j := rfl

@[simp]
theorem flatTwoSidedJetToStateJet_traj (r₁ r₂ : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatTwoSidedJetToStateJet (flatTwoSidedJetTraj r₁ r₂ y k) =
      flatTwoSidedStateJetTraj r₁ r₂ y k := by
  ext j a
  simp [Fin.val_castSucc]

@[simp]
theorem shiftFlatTwoSidedStateJet_traj (r₁ r₂ : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    shiftFlatTwoSidedStateJet (flatTwoSidedJetTraj r₁ r₂ y k) =
      flatTwoSidedStateJetTraj r₁ r₂ y (k + 1) := by
  ext j a
  simp only [shiftFlatTwoSidedStateJet_apply, flatTwoSidedJetTraj_apply,
    flatTwoSidedStateJetTraj_apply, Fin.val_succ]
  congr 1; push_cast; ring

/-- Equivalence identifying `FlatTwoSidedJet m r₁ r₂` with `FlatJet m (r₁ + r₂)`. -/
def flatTwoSidedJetEquiv (m : ℕ) (r₁ r₂ : Fin m → ℕ) :
    FlatTwoSidedJet m r₁ r₂ ≃L[ℝ] FlatJet m (r₁ + r₂) where
  toFun y j a := y j a
  invFun y j a := y j a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a).comp (continuous_apply j)
  continuous_invFun := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a).comp (continuous_apply j)

@[simp, grind =]
theorem flatTwoSidedJetEquiv_apply (m : ℕ) (r₁ r₂ : Fin m → ℕ)
    (y : FlatTwoSidedJet m r₁ r₂) (j : Fin m) (a : Fin ((r₁ + r₂) j + 1)) :
    flatTwoSidedJetEquiv m r₁ r₂ y j a = y j a := rfl

@[simp, grind =]
theorem flatTwoSidedJetEquiv_symm_apply (m : ℕ) (r₁ r₂ : Fin m → ℕ)
    (y : FlatJet m (r₁ + r₂)) (j : Fin m) (a : Fin (r₁ j + r₂ j + 1)) :
    (flatTwoSidedJetEquiv m r₁ r₂).symm y j a = y j a := rfl

/-- Equivalence identifying `FlatTwoSidedStateJet m r₁ r₂` with `FlatStateJet m (r₁ + r₂)`. -/
def flatTwoSidedStateJetEquiv (m : ℕ) (r₁ r₂ : Fin m → ℕ) :
    FlatTwoSidedStateJet m r₁ r₂ ≃L[ℝ] FlatStateJet m (r₁ + r₂) where
  toFun y j a := y j a
  invFun y j a := y j a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a).comp (continuous_apply j)
  continuous_invFun := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a).comp (continuous_apply j)

@[simp, grind =]
theorem flatTwoSidedStateJetEquiv_apply (m : ℕ) (r₁ r₂ : Fin m → ℕ)
    (y : FlatTwoSidedStateJet m r₁ r₂) (j : Fin m) (a : Fin ((r₁ + r₂) j)) :
    flatTwoSidedStateJetEquiv m r₁ r₂ y j a = y j a := rfl

@[simp, grind =]
theorem flatTwoSidedStateJetEquiv_symm_apply (m : ℕ) (r₁ r₂ : Fin m → ℕ)
    (y : FlatStateJet m (r₁ + r₂)) (j : Fin m) (a : Fin (r₁ j + r₂ j)) :
    (flatTwoSidedStateJetEquiv m r₁ r₂).symm y j a = y j a := rfl

/-- Evaluation of the two-sided shifts `δ⁻ʳ¹ ... δʳ² φ` on a common two-sided shift coordinate
space `ShiftCoord n m (q₁ + sup r₁) (q₂ + sup r₂)`. -/
def shiftTwoSidedFlatOutputJet {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (r₁ r₂ : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ)
    (p : ShiftCoord n m (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂)) :
    FlatTwoSidedJet m r₁ r₂ :=
  fun j a ↦
    if ha : a.1 < r₁ j then
      iterBackwardShiftOp ψ (r₁ j - a.1) φ k
        (truncateShift (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _)
          (Finset.le_sup (f := r₁) (Finset.mem_univ j))) q₁)
          (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)) p) j
    else
      iterShiftOp f g (a.1 - r₁ j) φ k
        (truncateShift (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
          (Nat.add_le_add_left (Nat.le_trans (by have := a.2; omega)
            (Finset.le_sup (f := r₂) (Finset.mem_univ j))) q₂) p) j

theorem shiftTwoSidedFlatOutputJet_def {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (r₁ r₂ : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (p : ShiftCoord n m (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂))
    (j : Fin m) (a : Fin (r₁ j + r₂ j + 1)) :
    shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p j a =
      if ha : a.1 < r₁ j then
        iterBackwardShiftOp ψ (r₁ j - a.1) φ k
          (truncateShift (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _)
            (Finset.le_sup (f := r₁) (Finset.mem_univ j))) q₁)
            (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)) p) j
      else
        iterShiftOp f g (a.1 - r₁ j) φ k
          (truncateShift (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
            (Nat.add_le_add_left (Nat.le_trans (by have := a.2; omega)
              (Finset.le_sup (f := r₂) (Finset.mem_univ j))) q₂) p) j := rfl

/-- State-truncation of `shiftTwoSidedFlatOutputJet`. -/
def shiftTwoSidedFlatOutputState {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (r₁ r₂ : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ)
    (p : ShiftCoord n m (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂)) :
    FlatTwoSidedStateJet m r₁ r₂ :=
  flatTwoSidedJetToStateJet (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p)

theorem shiftTwoSidedFlatOutputState_def {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (r₁ r₂ : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ)
    (p : ShiftCoord n m (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂)) :
    shiftTwoSidedFlatOutputState f g ψ r₁ r₂ φ k p =
      flatTwoSidedJetToStateJet (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p) := rfl

theorem shiftTwoSidedFlatOutputJet_trajJet {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u)
    (hψ : ∀ t : ℤ, (x (t - 1), u (t - 1)) = ψ (t - 1) (x t, g (t - 1) (x (t - 1), u (t - 1))))
    (r₁ r₂ : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ) :
    shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k
        (trajJet (fun t ↦ g t (x t, u t)) x u (q₁ + Finset.univ.sup r₁)
          (q₂ + Finset.univ.sup r₂) k) =
      flatTwoSidedJetTraj r₁ r₂ (flatOutputTraj g x u φ) k := by
  ext j a
  rw [shiftTwoSidedFlatOutputJet_def, flatTwoSidedJetTraj_apply, flatOutputTraj_def]
  by_cases ha : a.1 < r₁ j
  · rw [dite_eq_left ha, truncateShift_trajJet, iterBackwardShiftOp_trajJet hψ]
    rw [show k - ((r₁ j - a.1 : ℕ) : ℤ) = k - (r₁ j : ℤ) + (a.1 : ℤ) by omega]
  · rw [dite_eq_right ha, truncateShift_trajJet, iterShiftOp_trajJet hx (fun _ ↦ rfl)]
    rw [show k + ((a.1 - r₁ j : ℕ) : ℤ) = k - (r₁ j : ℤ) + (a.1 : ℤ) by omega]

private lemma twoSidedStateJetEquiv_traj {m : ℕ} (r₁ r₂ : Fin m → ℕ) (y₀ : ℤ → Fin m → ℝ)
    (t : ℤ) :
    (flatTwoSidedStateJetEquiv m r₁ r₂).symm
        (flatStateJetTraj (r₁ + r₂) (fun s l ↦ y₀ (s - (r₁ l : ℤ)) l) t) =
      flatTwoSidedStateJetTraj r₁ r₂ y₀ t := by
  ext l a
  simp only [flatTwoSidedStateJetEquiv_symm_apply, flatStateJetTraj_apply,
    flatTwoSidedStateJetTraj_apply]
  congr 1; ring

private lemma twoSidedJetEquiv_traj {m : ℕ} (r₁ r₂ : Fin m → ℕ) (y₀ : ℤ → Fin m → ℝ) (t : ℤ) :
    (flatTwoSidedJetEquiv m r₁ r₂).symm
        (flatJetTraj (r₁ + r₂) (fun s l ↦ y₀ (s - (r₁ l : ℤ)) l) t) =
      flatTwoSidedJetTraj r₁ r₂ y₀ t := by
  ext l a
  simp only [flatTwoSidedJetEquiv_symm_apply, flatJetTraj_apply, flatTwoSidedJetTraj_apply]
  congr 1; ring

/-- Map substituting a two-sided flat-output parameterization `(F_x, F_u)` and `g` into
`ShiftCoord n m q₁ q₂` at time `k`. -/
def twoSidedParamShiftCoord {q₁ q₂ : ℕ}
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r₁ r₂ : Fin m → ℕ)
    (F_x : ℤ → FlatTwoSidedStateJet m r₁ r₂ → (Fin n → ℝ))
    (F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ))
    (k : ℤ)
    (w : FlatWindow m (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂)) :
    ShiftCoord n m q₁ q₂ :=
  (fun b ↦ g (k - (b.1 + 1 : ℤ))
      (F_x (k - (b.1 + 1 : ℤ))
          (fun j a ↦ w ⟨q₁ + Finset.univ.sup r₁ - (b.1 + 1) - r₁ j + a.1, by
            have := Finset.le_sup (f := r₁) (Finset.mem_univ j)
            have := Finset.le_sup (f := r₂) (Finset.mem_univ j); omega⟩ j),
        F_u (k - (b.1 + 1 : ℤ))
          (fun j a ↦ w ⟨q₁ + Finset.univ.sup r₁ - (b.1 + 1) - r₁ j + a.1, by
            have := Finset.le_sup (f := r₁) (Finset.mem_univ j)
            have := Finset.le_sup (f := r₂) (Finset.mem_univ j); omega⟩ j)),
    F_x k (fun j a ↦ w ⟨q₁ + Finset.univ.sup r₁ - r₁ j + a.1, by
      have := Finset.le_sup (f := r₁) (Finset.mem_univ j)
      have := Finset.le_sup (f := r₂) (Finset.mem_univ j); omega⟩ j),
    fun c ↦ F_u (k + (c.1 : ℤ))
      (fun j a ↦ w ⟨q₁ + Finset.univ.sup r₁ + c.1 - r₁ j + a.1, by
        have := Finset.le_sup (f := r₁) (Finset.mem_univ j)
        have := Finset.le_sup (f := r₂) (Finset.mem_univ j); have := c.2; omega⟩ j))

theorem twoSidedParamShiftCoord_def {q₁ q₂ : ℕ}
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (r₁ r₂ : Fin m → ℕ)
    (F_x : ℤ → FlatTwoSidedStateJet m r₁ r₂ → (Fin n → ℝ))
    (F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ))
    (k : ℤ)
    (w : FlatWindow m (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂)) :
    twoSidedParamShiftCoord g r₁ r₂ F_x F_u k w =
      (fun b ↦ g (k - (b.1 + 1 : ℤ))
          (F_x (k - (b.1 + 1 : ℤ))
              (fun j a ↦ w ⟨q₁ + Finset.univ.sup r₁ - (b.1 + 1) - r₁ j + a.1, by
                have := Finset.le_sup (f := r₁) (Finset.mem_univ j)
                have := Finset.le_sup (f := r₂) (Finset.mem_univ j); omega⟩ j),
            F_u (k - (b.1 + 1 : ℤ))
              (fun j a ↦ w ⟨q₁ + Finset.univ.sup r₁ - (b.1 + 1) - r₁ j + a.1, by
                have := Finset.le_sup (f := r₁) (Finset.mem_univ j)
                have := Finset.le_sup (f := r₂) (Finset.mem_univ j); omega⟩ j)),
        F_x k (fun j a ↦ w ⟨q₁ + Finset.univ.sup r₁ - r₁ j + a.1, by
          have := Finset.le_sup (f := r₁) (Finset.mem_univ j)
          have := Finset.le_sup (f := r₂) (Finset.mem_univ j); omega⟩ j),
        fun c ↦ F_u (k + (c.1 : ℤ))
          (fun j a ↦ w ⟨q₁ + Finset.univ.sup r₁ + c.1 - r₁ j + a.1, by
            have := Finset.le_sup (f := r₁) (Finset.mem_univ j)
            have := Finset.le_sup (f := r₂) (Finset.mem_univ j); have := c.2; omega⟩ j)) := rfl

/-- Certificate that `(g, ψ, φ, F_x, F_u)` witnesses local two-sided discrete-time flatness of
`f` along `(x, u)`. -/
structure IsTwoSidedFlatOutputAlong
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (q₁ q₂ : ℕ) (r₁ r₂ : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_x : ℤ → FlatTwoSidedStateJet m r₁ r₂ → (Fin n → ℝ))
    (F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)) : Prop where
  /-- `(x, u)` is a trajectory of `f`. -/
  is_trajectory : IsDiscreteTrajectory f x u
  /-- `g` forms a smooth regular system extension of `f` along `(x, u)`. -/
  is_extension : IsSystemExtensionAlong f g x u
  /-- `ψ k` is a smooth local inverse of `(f k, g k)` along `(x, u)`. -/
  psi_smooth : ∀ k : ℤ, ContDiffAt ℝ ⊤ (ψ k) (x (k + 1), g k (x k, u k))
  /-- Trajectory agreement `(x (t - 1), u (t - 1)) = ψ (t - 1) (x t, g (t - 1) ...)`. -/
  psi_traj : ∀ t : ℤ,
    (x (t - 1), u (t - 1)) = ψ (t - 1) (x t, g (t - 1) (x (t - 1), u (t - 1)))
  /-- Local left-inverse property `ψ t (f t q, g t q) = q` around `(x t, u t)`. -/
  psi_left_inv : ∀ t : ℤ, ∀ᶠ q in 𝓝 (x t, u t), ψ t (f t q, g t q) = q
  /-- Local right-inverse property `(f t (ψ t y), g t (ψ t y)) = y` around `(x (t + 1), ζ t)`. -/
  psi_right_inv : ∀ t : ℤ,
    ∀ᶠ y in 𝓝 (x (t + 1), g t (x t, u t)), (f t (ψ t y), g t (ψ t y)) = y
  /-- `φ k` is smooth at `trajJet` for every `k`. -/
  phi_smooth : ∀ k : ℤ, ContDiffAt ℝ ⊤ (φ k) (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k)
  /-- `F_x k` is smooth at `flatTwoSidedStateJetTraj` for every `k`. -/
  fx_smooth : ∀ k : ℤ,
    ContDiffAt ℝ ⊤ (F_x k) (flatTwoSidedStateJetTraj r₁ r₂ (flatOutputTraj g x u φ) k)
  /-- `F_u k` is smooth at `flatTwoSidedJetTraj` for every `k`. -/
  fu_smooth : ∀ k : ℤ,
    ContDiffAt ℝ ⊤ (F_u k) (flatTwoSidedJetTraj r₁ r₂ (flatOutputTraj g x u φ) k)
  /-- Local state recovery via two-sided shifts of `φ`. -/
  identity_state : ∀ k : ℤ,
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u
        (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) k),
      F_x k (shiftTwoSidedFlatOutputState f g ψ r₁ r₂ φ k p) = p.2.1
  /-- Local input recovery via two-sided shifts of `φ`. -/
  identity_input : ∀ k : ℤ,
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u
        (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) k),
      F_u k (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p) = p.2.2 0
  /-- Local difference equation identity for `(F_x, F_u)`. -/
  param_identity : ∀ k : ℤ,
    ∀ᶠ y in 𝓝 (flatTwoSidedJetTraj r₁ r₂ (flatOutputTraj g x u φ) k),
      F_x (k + 1) (shiftFlatTwoSidedStateJet y) = f k (F_x k (flatTwoSidedJetToStateJet y), F_u k y)
  /-- Local flat-output recovery from `(F_x, F_u)`. -/
  inverse_identity : ∀ k : ℤ,
    ∀ᶠ w in 𝓝 (flatWindowTraj (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂)
        (flatOutputTraj g x u φ) k),
      φ k (twoSidedParamShiftCoord g r₁ r₂ F_x F_u k w) =
        flatWindowCenter (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) w

/-- Backward-shifted flat output `φ̃ʲ = δ⁻ʳ¹ʲ(φʲ)` eliminating backward shifts of `y` from the
two-sided parameterization. -/
def shiftFlatOutputBackward {q₁ q₂ : ℕ}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (r₁ : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ) (p : ShiftCoord n m (q₁ + Finset.univ.sup r₁) q₂) : Fin m → ℝ :=
  fun j ↦ iterBackwardShiftOp ψ (r₁ j) φ k
    (truncateShift (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) q₁)
      (Nat.sub_le q₂ (r₁ j)) p) j

theorem shiftFlatOutputBackward_def {q₁ q₂ : ℕ}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (r₁ : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ) (p : ShiftCoord n m (q₁ + Finset.univ.sup r₁) q₂) (j : Fin m) :
    shiftFlatOutputBackward ψ r₁ φ k p j =
      iterBackwardShiftOp ψ (r₁ j) φ k
        (truncateShift (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) q₁)
          (Nat.sub_le q₂ (r₁ j)) p) j := rfl

theorem flatOutputTraj_shiftFlatOutputBackward {q₁ q₂ : ℕ}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hψ : ∀ t : ℤ, (x (t - 1), u (t - 1)) = ψ (t - 1) (x t, g (t - 1) (x (t - 1), u (t - 1))))
    (r₁ : Fin m → ℕ) (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ) :
    flatOutputTraj g x u (shiftFlatOutputBackward ψ r₁ φ) k =
      fun j ↦ flatOutputTraj g x u φ (k - (r₁ j : ℤ)) j := by
  ext j
  rw [flatOutputTraj_def, shiftFlatOutputBackward_def, truncateShift_trajJet,
    iterBackwardShiftOp_trajJet hψ, flatOutputTraj_def]

private lemma iterBackwardShiftCoord_eq_zero {n m : ℕ}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) {q₁ q₂ l₁ l₂ : ℕ} {d : ℕ} (hd : d = 0)
    (h₁ : q₁ + d ≤ l₁) (h₂ : q₂ - d ≤ l₂) (h₁' : q₁ ≤ l₁) (h₂' : q₂ ≤ l₂)
    (p : ShiftCoord n m l₁ l₂) :
    iterBackwardShiftCoord ψ k q₁ q₂ d (truncateShift h₁ h₂ p) = truncateShift h₁' h₂' p := by
  subst hd; rfl

private lemma iterForwardShiftCoord_eq_zero {n m : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (k : ℤ) {q₁ q₂ l₁ l₂ : ℕ} {d : ℕ} (hd : d = 0)
    (h₁ : q₁ - d ≤ l₁) (h₂ : q₂ + d ≤ l₂) (h₁' : q₁ ≤ l₁) (h₂' : q₂ ≤ l₂)
    (p : ShiftCoord n m l₁ l₂) :
    iterForwardShiftCoord f g k q₁ q₂ d (truncateShift h₁ h₂ p) = truncateShift h₁' h₂' p := by
  subst hd; rfl

private lemma flatTwoSided_of_shifted {q₁ q₂ : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (hfg : IsSystemExtensionAlong f g x u)
    (hinv : ∀ t : ℤ, ∀ᶠ q in 𝓝 (x t, u t), ψ t (f t q, g t q) = q)
    (r₁ r₂ : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)) (k : ℤ) :
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u
        (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup (r₁ + r₂)) k),
      (flatTwoSidedJetEquiv m r₁ r₂).symm
        (shiftFlatOutputJet f g (r₁ + r₂) (shiftFlatOutputBackward ψ r₁ φ) k p) =
      shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k
        (truncateShift le_rfl (Nat.add_le_add_left (Finset.sup_le fun j _ ↦
          le_trans (Nat.le_add_left (r₂ j) (r₁ j))
            (Finset.le_sup (f := r₁ + r₂) (Finset.mem_univ j))) q₂) p) := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let q1Shift := q₁ + Finset.univ.sup r₁
  let p₀ := trajJet ζ x u q1Shift (q₂ + Finset.univ.sup (r₁ + r₂)) k
  have hsup_le : Finset.univ.sup r₂ ≤ Finset.univ.sup (r₁ + r₂) :=
    Finset.sup_le fun i _ ↦
      le_trans (Nat.le_add_left (r₂ i) (r₁ i)) (Finset.le_sup (f := r₁ + r₂) (Finset.mem_univ i))
  have hev : ∀ j : Fin m, ∀ a : Fin (r₁ j + r₂ j + 1), ∀ᶠ p in 𝓝 p₀,
      ((flatTwoSidedJetEquiv m r₁ r₂).symm
        (shiftFlatOutputJet f g (r₁ + r₂) (shiftFlatOutputBackward ψ r₁ φ) k p)) j a =
      shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k
        (truncateShift le_rfl (Nat.add_le_add_left hsup_le q₂) p) j a := by
    intro j a
    have ha_le : a.1 ≤ Finset.univ.sup (r₁ + r₂) :=
      Nat.le_trans (Nat.le_of_lt_succ a.2) (Finset.le_sup (f := r₁ + r₂) (Finset.mem_univ j))
    have htr_cont : ContinuousAt
        (truncateShift (n := n) (m := m) (Nat.sub_le q1Shift a.1)
          (Nat.add_le_add_left ha_le q₂)) p₀ :=
      (truncateShift _ _).continuous.continuousAt
    have hcancel := iterBackwardShiftCoord_iterForwardShiftCoord_eventuallyEq
      (f := f) (g := g) (ψ := ψ) hx hfg hinv (q₁ := q₁) (q₂ := q₂) (l₁ := q1Shift) (l₂ := q₂)
      a.1 (r₁ j) (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) q₁) le_rfl k
    have hev_a := htr_cont.eventually (by rw [truncateShift_trajJet]; exact hcancel)
    filter_upwards [hev_a] with p hp
    simp only [flatTwoSidedJetEquiv_symm_apply, shiftFlatOutputJet_def, iterShiftOp_apply,
      shiftFlatOutputBackward_def, iterBackwardShiftOp_apply, shiftTwoSidedFlatOutputJet_def]
    change iterBackwardShiftCoord ψ (k + (a.1 : ℤ)) q₁ q₂ (r₁ j)
        (truncateShift _ _ (iterForwardShiftCoord f g k q1Shift q₂ a.1
          (truncateShift (Nat.sub_le q1Shift a.1) (Nat.add_le_add_left ha_le q₂) p))) = _ at hp
    have hval := congrArg (fun q ↦ φ (k + (a.1 : ℤ) - (r₁ j : ℤ)) q j) hp
    rcases lt_trichotomy a.1 (r₁ j) with hlt | heq | hgt
    · rw [dite_eq_left hlt]
      rw [dite_eq_left (Nat.le_of_lt hlt)] at hval
      have ht : k + (a.1 : ℤ) - (r₁ j : ℤ) = k - ((r₁ j - a.1 : ℕ) : ℤ) := by omega
      rw [truncateShift_comp] at hval ⊢
      exact hval.trans (by rw [ht])
    · have hnotlt : ¬ a.1 < r₁ j := by omega
      rw [dite_eq_right hnotlt]
      rw [dite_eq_left (le_of_eq heq)] at hval
      rw [truncateShift_comp] at hval ⊢
      rw [iterBackwardShiftCoord_eq_zero (hd := by omega)
        (h₁' := Nat.le_add_right q₁ _) (h₂' := Nat.le_add_right q₂ _)] at hval
      rw [iterForwardShiftCoord_eq_zero (hd := by omega)
        (h₁' := Nat.le_add_right q₁ _) (h₂' := Nat.le_add_right q₂ _)]
      rw [show k + ((a.1 - r₁ j : ℕ) : ℤ) = k + (a.1 : ℤ) - (r₁ j : ℤ) by omega]
      exact hval
    · have hnotlt : ¬ a.1 < r₁ j := by omega
      have hnotle : ¬ a.1 ≤ r₁ j := by omega
      rw [dite_eq_right hnotlt]
      rw [dite_eq_right hnotle] at hval
      have ht : k + (a.1 : ℤ) - (r₁ j : ℤ) = k + ((a.1 - r₁ j : ℕ) : ℤ) := by omega
      rw [truncateShift_comp] at hval ⊢
      exact hval.trans (by rw [ht])
  have hev_all : ∀ᶠ p in 𝓝 p₀, ∀ j : Fin m, ∀ a : Fin (r₁ j + r₂ j + 1),
      ((flatTwoSidedJetEquiv m r₁ r₂).symm
        (shiftFlatOutputJet f g (r₁ + r₂) (shiftFlatOutputBackward ψ r₁ φ) k p)) j a =
      shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k
        (truncateShift le_rfl (Nat.add_le_add_left hsup_le q₂) p) j a :=
    ((Filter.eventually_all_finset Finset.univ).2 fun j _ ↦
      (Filter.eventually_all_finset Finset.univ).2 fun a _ ↦ hev j a).mono fun p hp j a ↦
        hp j (Finset.mem_univ j) a (Finset.mem_univ a)
  filter_upwards [hev_all] with p hp
  ext j a
  exact hp j a

private def liftTwoSidedWindow {m : ℕ} (r₁ r₂ : Fin m → ℕ) (q₁ q₂ : ℕ)
    (y₀ : ℤ → Fin m → ℝ) (k : ℤ) (j : Fin m)
    (w : FlatWindow m (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup (r₁ + r₂))) :
    FlatWindow m (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) :=
  fun s l ↦
    if hs : r₁ j ≤ s.1 + r₁ l ∧
        s.1 + r₁ l - r₁ j ≤ q₁ + Finset.univ.sup r₁ + q₂ + Finset.univ.sup (r₁ + r₂)
    then w ⟨s.1 + r₁ l - r₁ j, by omega⟩ l
    else y₀ ((k - (r₁ j : ℤ)) - ((q₁ + Finset.univ.sup r₁ : ℕ) : ℤ) + (s.1 : ℤ)) l

private lemma continuous_liftTwoSidedWindow {m : ℕ} (r₁ r₂ : Fin m → ℕ) (q₁ q₂ : ℕ)
    (y₀ : ℤ → Fin m → ℝ) (k : ℤ) (j : Fin m) :
    Continuous (liftTwoSidedWindow r₁ r₂ q₁ q₂ y₀ k j) := by
  refine continuous_pi fun s ↦ continuous_pi fun l ↦ ?_
  dsimp only [liftTwoSidedWindow]
  split_ifs
  · exact (continuous_apply l).comp (continuous_apply _)
  · exact continuous_const

private lemma liftTwoSidedWindow_traj {m : ℕ} (r₁ r₂ : Fin m → ℕ) (q₁ q₂ : ℕ)
    (y₀ : ℤ → Fin m → ℝ) (k : ℤ) (j : Fin m) :
    liftTwoSidedWindow r₁ r₂ q₁ q₂ y₀ k j
        (flatWindowTraj (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup (r₁ + r₂))
          (fun t l ↦ y₀ (t - (r₁ l : ℤ)) l) k) =
      flatWindowTraj (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) y₀ (k - (r₁ j : ℤ)) := by
  ext s l
  dsimp only [liftTwoSidedWindow, flatWindowTraj_apply]
  split_ifs with hs
  · refine congrArg (fun t ↦ y₀ t l) ?_
    have : r₁ j ≤ s.1 + r₁ l := hs.1
    push_cast [this]; omega
  · rfl

private lemma liftTwoSidedWindow_center {m : ℕ} (r₁ r₂ : Fin m → ℕ) (q₁ q₂ : ℕ)
    (y₀ : ℤ → Fin m → ℝ) (k : ℤ) (j : Fin m)
    (w : FlatWindow m (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup (r₁ + r₂))) :
    flatWindowCenter (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂)
        (liftTwoSidedWindow r₁ r₂ q₁ q₂ y₀ k j w) j =
      flatWindowCenter (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup (r₁ + r₂)) w j := by
  have hs : r₁ j ≤ (q₁ + Finset.univ.sup r₁) + r₁ j ∧
      (q₁ + Finset.univ.sup r₁) + r₁ j - r₁ j ≤
        q₁ + Finset.univ.sup r₁ + q₂ + Finset.univ.sup (r₁ + r₂) := by omega
  simp only [flatWindowCenter_apply, liftTwoSidedWindow, dite_eq_left hs]
  exact congrArg (fun idx ↦ w idx j) (Fin.ext (by dsimp; omega))

private lemma backward_paramShiftCoord_eventuallyEq {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r₁ r₂ : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatTwoSidedStateJet m r₁ r₂ → (Fin n → ℝ)}
    {F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)}
    (h : IsTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ φ F_x F_u)
    (k : ℤ) (j : Fin m) :
    ∀ᶠ w in 𝓝 (flatWindowTraj (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup (r₁ + r₂))
        (fun t l ↦ flatOutputTraj g x u φ (t - (r₁ l : ℤ)) l) k),
      iterBackwardShiftCoord ψ k q₁ q₂ (r₁ j)
        (truncateShift (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) q₁)
          (Nat.sub_le q₂ (r₁ j))
          (paramShiftCoord g (r₁ + r₂)
            (fun t z ↦ F_x t ((flatTwoSidedStateJetEquiv m r₁ r₂).symm z))
            (fun t z ↦ F_u t ((flatTwoSidedJetEquiv m r₁ r₂).symm z)) k w)) =
      twoSidedParamShiftCoord g r₁ r₂ F_x F_u (k - (r₁ j : ℤ))
        (liftTwoSidedWindow r₁ r₂ q₁ q₂ (flatOutputTraj g x u φ) k j w) := by
  let y₀ := flatOutputTraj g x u φ
  let y0Shift : ℤ → Fin m → ℝ := fun t l ↦ y₀ (t - (r₁ l : ℤ)) l
  let rSum := r₁ + r₂
  let q1Shift := q₁ + Finset.univ.sup r₁
  let q2Shift := q₂ + Finset.univ.sup rSum
  let F_x' : ℤ → FlatStateJet m rSum → (Fin n → ℝ) :=
    fun t z ↦ F_x t ((flatTwoSidedStateJetEquiv m r₁ r₂).symm z)
  let F_u' : ℤ → FlatJet m rSum → (Fin m → ℝ) :=
    fun t z ↦ F_u t ((flatTwoSidedJetEquiv m r₁ r₂).symm z)
  let w₀ := flatWindowTraj q1Shift q2Shift y0Shift k
  have hFx_pt : ∀ t : ℤ, F_x' t (flatStateJetTraj rSum y0Shift t) = x t := fun t ↦ by
    have hpt := (h.identity_state t).self_of_nhds
    rw [shiftTwoSidedFlatOutputState_def,
      shiftTwoSidedFlatOutputJet_trajJet h.is_trajectory h.psi_traj] at hpt
    dsimp only [F_x']
    rw [twoSidedStateJetEquiv_traj]
    exact hpt
  have hFu_pt : ∀ t : ℤ, F_u' t (flatJetTraj rSum y0Shift t) = u t := fun t ↦ by
    have hpt := (h.identity_input t).self_of_nhds
    rw [shiftTwoSidedFlatOutputJet_trajJet h.is_trajectory h.psi_traj] at hpt
    dsimp only [F_u']
    rw [twoSidedJetEquiv_traj]
    simpa using hpt
  have hFx_sm : ∀ t : ℤ, ContDiffAt ℝ ⊤ (F_x' t) (flatStateJetTraj rSum y0Shift t) := fun t ↦
    ((twoSidedStateJetEquiv_traj r₁ r₂ y₀ t).symm ▸ h.fx_smooth t).comp _
      (flatTwoSidedStateJetEquiv m r₁ r₂).symm.contDiff.contDiffAt
  have hFu_sm : ∀ t : ℤ, ContDiffAt ℝ ⊤ (F_u' t) (flatJetTraj rSum y0Shift t) := fun t ↦
    ((twoSidedJetEquiv_traj r₁ r₂ y₀ t).symm ▸ h.fu_smooth t).comp _
      (flatTwoSidedJetEquiv m r₁ r₂).symm.contDiff.contDiffAt
  have hdyn_all : ∀ᶠ w in 𝓝 w₀, ∀ d : ℕ, d < r₁ j →
      let t := k - (d + 1 : ℤ)
      let xNext := F_x' (t + 1)
        (flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - d) (by omega) w)
      let xCur := F_x' t
        (flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - (d + 1)) (by omega) w)
      let uCur := F_u' t
        (flatWindowToJet q1Shift q2Shift rSum (q1Shift - (d + 1)) (by omega) w)
      (xCur, uCur) = ψ t (xNext, g t (xCur, uCur)) := by
    refine ((Filter.eventually_all_finset (Finset.range (r₁ j))).2 fun d hd ↦ ?_).mono
      fun w hw d hd ↦ hw d (Finset.mem_range.2 hd)
    have hdlt : d < r₁ j := Finset.mem_range.1 hd
    have hdr : d + 1 ≤ Finset.univ.sup r₁ :=
      Nat.le_trans hdlt (Finset.le_sup (f := r₁) (Finset.mem_univ j))
    let t := k - (d + 1 : ℤ)
    let Ljet := flatWindowToJet (m := m) q1Shift q2Shift rSum (q1Shift - (d + 1)) (by omega)
    have hL_pt : Ljet w₀ = flatJetTraj rSum y0Shift t := by
      simp only [Ljet, w₀, flatWindowToJet_flatWindowTraj]; congr 1; omega
    have hpar_t : ∀ᶠ y in 𝓝 (flatJetTraj rSum y0Shift t),
        F_x' (t + 1) (shiftFlatStateJet y) = f t (F_x' t (flatJetToStateJet y), F_u' t y) := by
      have hev := (flatTwoSidedJetEquiv m r₁ r₂).symm.continuous.continuousAt.eventually
        (by rw [twoSidedJetEquiv_traj]; exact h.param_identity t)
      filter_upwards [hev] with z hz
      exact hz
    have hpar_w := Ljet.continuous.continuousAt.eventually (by rw [hL_pt]; exact hpar_t)
    have hfx_pt_eq : flatJetToStateJet (Ljet w₀) = flatStateJetTraj rSum y0Shift t := by
      rw [hL_pt, flatJetToStateJet_flatJetTraj]
    have hxu_cont : ContinuousAt (fun w ↦
        (F_x' t (flatJetToStateJet (Ljet w)), F_u' t (Ljet w))) w₀ :=
      ((hFx_sm t).continuousAt.comp_of_eq (flatJetToStateJet.continuous.continuousAt.comp
        Ljet.continuous.continuousAt) hfx_pt_eq).prodMk
        ((hFu_sm t).continuousAt.comp_of_eq Ljet.continuous.continuousAt hL_pt)
    have hxu_pt : (F_x' t (flatJetToStateJet (Ljet w₀)), F_u' t (Ljet w₀)) = (x t, u t) := by
      rw [hL_pt, flatJetToStateJet_flatJetTraj, hFx_pt, hFu_pt]
    have hinv_w := hxu_cont.eventually (by dsimp only; rw [hxu_pt]; exact h.psi_left_inv t)
    filter_upwards [hpar_w, hinv_w] with w hpw hinvw
    have hshift_eq : shiftFlatStateJet (Ljet w) =
        flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - d) (by omega) w := by
      ext l a
      simp only [shiftFlatStateJet_apply, Ljet, flatWindowToJet_apply, flatWindowToStateJet_apply,
        Fin.val_succ]
      congr 1; ext; dsimp; omega
    have hto_eq : flatJetToStateJet (Ljet w) =
        flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - (d + 1)) (by omega) w := rfl
    rw [hshift_eq, hto_eq] at hpw
    rw [hto_eq] at hinvw
    have hpw' : F_x' (t + 1)
        (flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - d) (by omega) w) =
        f t (F_x' t (flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - (d + 1))
          (by omega) w), F_u' t (Ljet w)) := hpw
    rw [← hpw'] at hinvw
    exact hinvw.symm
  filter_upwards [hdyn_all] with w hw
  have hstep_ind : ∀ d (hd : d ≤ r₁ j),
      iterBackwardShiftCoord ψ k (q₁ + (r₁ j - d)) (q₂ - (r₁ j - d)) d
        (shiftCoordCast (by omega : q₁ + r₁ j = q₁ + (r₁ j - d) + d)
          (by omega : q₂ - r₁ j = q₂ - (r₁ j - d) - d)
          (truncateShift (Nat.add_le_add_left (Finset.le_sup (f := r₁) (Finset.mem_univ j)) q₁)
            (Nat.sub_le q₂ (r₁ j))
            (paramShiftCoord g rSum F_x' F_u' k w))) =
      (fun b : Fin (q₁ + (r₁ j - d)) ↦ g (k - (d : ℤ) - (b.1 + 1 : ℤ))
          (F_x' (k - (d : ℤ) - (b.1 + 1 : ℤ))
              (flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - d - (b.1 + 1)) (by
                have h1 := Finset.le_sup (f := r₁) (Finset.mem_univ j)
                have h2 : Finset.univ.sup rSum ≤ q₂ + Finset.univ.sup rSum := Nat.le_add_left _ _
                omega) w),
            F_u' (k - (d : ℤ) - (b.1 + 1 : ℤ))
              (flatWindowToJet q1Shift q2Shift rSum (q1Shift - d - (b.1 + 1)) (by
                have h1 := Finset.le_sup (f := r₁) (Finset.mem_univ j)
                have h2 : Finset.univ.sup rSum ≤ q₂ + Finset.univ.sup rSum := Nat.le_add_left _ _
                omega) w)),
        F_x' (k - (d : ℤ))
          (flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - d) (by
            have h2 : Finset.univ.sup rSum ≤ q₂ + Finset.univ.sup rSum := Nat.le_add_left _ _
            omega) w),
        fun c : Fin ((q₂ - (r₁ j - d)) + 1) ↦
          F_u' (k - (d : ℤ) + (c.1 : ℤ))
            (flatWindowToJet q1Shift q2Shift rSum (q1Shift - d + c.1) (by
              have hc := c.2
              have h1 := Finset.le_sup (f := r₁) (Finset.mem_univ j)
              omega) w)) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, iterBackwardShiftCoord_zero, shiftCoordCast_rfl, Nat.cast_zero,
        sub_zero]
      refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun c ↦ ?_))
      · simp only [truncateShift_def, paramShiftCoord_def]; rfl
      · simp only [truncateShift_def, paramShiftCoord_def]; rfl
      · simp only [truncateShift_def, paramShiftCoord_def]; rfl
    | succ d ih =>
      have hdlt : d < r₁ j := hd
      have hdr : d + 1 ≤ Finset.univ.sup r₁ :=
        Nat.le_trans hdlt (Finset.le_sup (f := r₁) (Finset.mem_univ j))
      rw [iterBackwardShiftCoord_succ_right]
      let trP := truncateShift (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) q₁)
        (Nat.sub_le q₂ (r₁ j)) (paramShiftCoord g rSum F_x' F_u' k w)
      have hl1 : q₁ + (r₁ j - d) = q₁ + (r₁ j - (d + 1)) + 1 := by omega
      have hl2 : q₂ - (r₁ j - d) = (q₂ - (r₁ j - (d + 1))) - 1 := by omega
      have hcast_eq :
          shiftCoordCast (by omega : q₁ + (r₁ j - (d + 1)) + (d + 1) =
              q₁ + (r₁ j - (d + 1)) + 1 + d)
            (by omega : q₂ - (r₁ j - (d + 1)) - (d + 1) = (q₂ - (r₁ j - (d + 1)) - 1) - d)
            (shiftCoordCast (by omega : q₁ + r₁ j = q₁ + (r₁ j - (d + 1)) + (d + 1))
              (by omega : q₂ - r₁ j = q₂ - (r₁ j - (d + 1)) - (d + 1)) trP) =
          shiftCoordCast (congrArg (· + d) hl1) (congrArg (· - d) hl2)
            (shiftCoordCast (by omega : q₁ + r₁ j = q₁ + (r₁ j - d) + d)
              (by omega : q₂ - r₁ j = q₂ - (r₁ j - d) - d) trP) := rfl
      have hrec :
          iterBackwardShiftCoord ψ k (q₁ + (r₁ j - (d + 1)) + 1) ((q₂ - (r₁ j - (d + 1))) - 1) d
            (shiftCoordCast (by omega) (by omega)
              (shiftCoordCast (by omega : q₁ + r₁ j = q₁ + (r₁ j - (d + 1)) + (d + 1))
                (by omega : q₂ - r₁ j = q₂ - (r₁ j - (d + 1)) - (d + 1)) trP)) =
          shiftCoordCast hl1 hl2
            (iterBackwardShiftCoord ψ k (q₁ + (r₁ j - d)) (q₂ - (r₁ j - d)) d
              (shiftCoordCast (by omega : q₁ + r₁ j = q₁ + (r₁ j - d) + d)
                (by omega : q₂ - r₁ j = q₂ - (r₁ j - d) - d) trP)) := by
        rw [hcast_eq, ← iterBackwardShiftCoord_cast ψ k hl1 hl2]
      have hrec' := ih (Nat.le_of_lt hd)
      have hin := hrec.trans (congrArg (shiftCoordCast hl1 hl2) hrec')
      change backwardShiftCoord ψ (k - (d : ℤ)) (q₁ + (r₁ j - (d + 1))) (q₂ - (r₁ j - (d + 1)))
        (iterBackwardShiftCoord ψ k (q₁ + (r₁ j - (d + 1)) + 1) ((q₂ - (r₁ j - (d + 1))) - 1) d
          (shiftCoordCast _ _ (shiftCoordCast _ _ trP))) = _
      rw [hin]
      have hdyn := hw d hdlt
      dsimp only at hdyn
      have hsub1 : k - (d : ℤ) - 1 = k - ((d : ℤ) + 1) := by ring
      have hadd1 : k - ((d : ℤ) + 1) + 1 = k - (d : ℤ) := by ring
      have hX1 : ∀ p₁ p₂,
          flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - d - 1) p₁ w =
          flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - (d + 1)) p₂ w := by
        intro p₁ p₂; ext l a; simp only [flatWindowToStateJet_apply]
        exact congrArg (fun idx ↦ w idx l) (Fin.ext (by dsimp; omega))
      have hU1 : ∀ p₁ p₂,
          flatWindowToJet q1Shift q2Shift rSum (q1Shift - d - 1) p₁ w =
          flatWindowToJet q1Shift q2Shift rSum (q1Shift - (d + 1)) p₂ w := by
        intro p₁ p₂; ext l a; simp only [flatWindowToJet_apply]
        exact congrArg (fun idx ↦ w idx l) (Fin.ext (by dsimp; omega))
      refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun c ↦ ?_))
      · rw [backwardShiftCoord_fst, shiftCoordCast_apply_fst]
        simp only [Fin.val_cast, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have htime : k - (d : ℤ) - ((b.1 : ℤ) + 1 + 1) =
            k - ((d : ℤ) + 1) - ((b.1 : ℤ) + 1) := by ring
        have hXb : ∀ p₁ p₂,
            flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - d - (b.1 + 1 + 1)) p₁ w =
            flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - (d + 1) - (b.1 + 1)) p₂ w := by
          intro p₁ p₂; ext l a; simp only [flatWindowToStateJet_apply]
          exact congrArg (fun idx ↦ w idx l) (Fin.ext (by dsimp; omega))
        have hUb : ∀ p₁ p₂,
            flatWindowToJet q1Shift q2Shift rSum (q1Shift - d - (b.1 + 1 + 1)) p₁ w =
            flatWindowToJet q1Shift q2Shift rSum (q1Shift - (d + 1) - (b.1 + 1)) p₂ w := by
          intro p₁ p₂; ext l a; simp only [flatWindowToJet_apply]
          exact congrArg (fun idx ↦ w idx l) (Fin.ext (by dsimp; omega))
        rw [htime, hXb _ _, hUb _ _]
      · rw [backwardShiftCoord_snd_fst, shiftCoordCast_apply_snd_fst, shiftCoordCast_apply_fst]
        simp only [Fin.val_cast, Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
        have hstep := congrArg Prod.fst hdyn.symm
        dsimp only at hstep
        rw [hadd1] at hstep
        rw [hsub1, hX1 _ _, hU1 _ _]
        exact hstep
      · by_cases hc : c.1 = 0
        · obtain rfl : c = 0 := Fin.ext hc
          rw [backwardShiftCoord_snd_snd_zero, shiftCoordCast_apply_snd_fst,
            shiftCoordCast_apply_fst]
          simp only [Fin.val_cast, Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_add,
            Nat.cast_one]
          have hstep := congrArg Prod.snd hdyn.symm
          dsimp only at hstep
          rw [hadd1] at hstep
          rw [hsub1, hX1 _ _, hU1 _ _]
          simpa using hstep
        · rw [backwardShiftCoord_def]
          dsimp only
          rw [dite_eq_right hc, shiftCoordCast_apply_snd_snd]
          simp only [Fin.val_cast, Nat.cast_add, Nat.cast_one]
          have htime : k - (d : ℤ) + ((c.1 - 1 : ℕ) : ℤ) =
              k - ((d : ℤ) + 1) + (c.1 : ℤ) := by omega
          have hUc : ∀ p₁ p₂,
              flatWindowToJet q1Shift q2Shift rSum (q1Shift - d + (c.1 - 1)) p₁ w =
              flatWindowToJet q1Shift q2Shift rSum (q1Shift - (d + 1) + c.1) p₂ w := by
            intro p₁ p₂; ext l a; simp only [flatWindowToJet_apply]
            exact congrArg (fun idx ↦ w idx l) (Fin.ext (by dsimp; omega))
          rw [htime, hUc _ _]
  have hfinal := hstep_ind (r₁ j) le_rfl
  have hl1 : q₁ + (r₁ j - r₁ j) = q₁ := by omega
  have hl2 : q₂ - (r₁ j - r₁ j) = q₂ := by omega
  have hfinal_cast := congrArg (shiftCoordCast hl1 hl2) hfinal
  rw [iterBackwardShiftCoord_cast, shiftCoordCast_comp, shiftCoordCast_rfl] at hfinal_cast
  have hfinal' : iterBackwardShiftCoord ψ k q₁ q₂ (r₁ j)
      (truncateShift (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) q₁)
        (Nat.sub_le q₂ (r₁ j)) (paramShiftCoord g rSum F_x' F_u' k w)) =
      (fun b : Fin q₁ ↦ g (k - (r₁ j : ℤ) - (b.1 + 1 : ℤ))
          (F_x' (k - (r₁ j : ℤ) - (b.1 + 1 : ℤ))
              (flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - r₁ j - (b.1 + 1)) (by
                have h1 := Finset.le_sup (f := r₁) (Finset.mem_univ j)
                have h2 : Finset.univ.sup rSum ≤ q₂ + Finset.univ.sup rSum := Nat.le_add_left _ _
                omega) w),
            F_u' (k - (r₁ j : ℤ) - (b.1 + 1 : ℤ))
              (flatWindowToJet q1Shift q2Shift rSum (q1Shift - r₁ j - (b.1 + 1)) (by
                have h1 := Finset.le_sup (f := r₁) (Finset.mem_univ j)
                have h2 : Finset.univ.sup rSum ≤ q₂ + Finset.univ.sup rSum := Nat.le_add_left _ _
                omega) w)),
        F_x' (k - (r₁ j : ℤ)) (flatWindowToStateJet q1Shift q2Shift rSum (q1Shift - r₁ j) (by
          have h2 : Finset.univ.sup rSum ≤ q₂ + Finset.univ.sup rSum := Nat.le_add_left _ _
          omega) w),
        fun c : Fin (q₂ + 1) ↦ F_u' (k - (r₁ j : ℤ) + (c.1 : ℤ))
          (flatWindowToJet q1Shift q2Shift rSum (q1Shift - r₁ j + c.1) (by
            have hc := c.2; have h1 := Finset.le_sup (f := r₁) (Finset.mem_univ j); omega) w)) :=
    hfinal_cast.trans (Prod.ext (funext fun _ ↦ rfl) (Prod.ext rfl (funext fun _ ↦ rfl)))
  have hliftS : ∀ (d d' : ℕ) (_ : Finset.univ.sup r₁ ≤ d) (_ : d' + r₁ j = d)
      (hd2 : d' + Finset.univ.sup rSum ≤ q1Shift + q2Shift)
      (hL : ∀ (l : Fin m) (a : Fin (r₁ l + r₂ l)),
        d - r₁ l + a.1 < (q₁ + Finset.univ.sup r₁) + (q₂ + Finset.univ.sup r₂) + 1),
      (flatTwoSidedStateJetEquiv m r₁ r₂).symm
          (flatWindowToStateJet q1Shift q2Shift rSum d' hd2 w) =
        fun l a ↦ liftTwoSidedWindow r₁ r₂ q₁ q₂ y₀ k j w ⟨d - r₁ l + a.1, hL l a⟩ l := by
    intro d d' hd0 heq hd2 hL; ext l a
    dsimp only [flatTwoSidedStateJetEquiv_symm_apply, flatWindowToStateJet_apply,
      liftTwoSidedWindow]
    have h1 := Finset.le_sup (f := r₁) (Finset.mem_univ l)
    have h12 : r₁ l + r₂ l ≤ Finset.univ.sup (r₁ + r₂) :=
      Finset.le_sup (f := r₁ + r₂) (Finset.mem_univ l)
    have ha := a.2
    have hs : r₁ j ≤ d - r₁ l + a.1 + r₁ l ∧
        d - r₁ l + a.1 + r₁ l - r₁ j ≤
          q₁ + Finset.univ.sup r₁ + q₂ + Finset.univ.sup (r₁ + r₂) := by
      dsimp only [q1Shift, q2Shift, rSum] at hd2; omega
    rw [dite_eq_left hs]; exact congrArg (fun idx ↦ w idx l) (Fin.ext (by dsimp; omega))
  have hliftJ : ∀ (d d' : ℕ) (_ : Finset.univ.sup r₁ ≤ d) (_ : d' + r₁ j = d)
      (hd2 : d' + Finset.univ.sup rSum ≤ q1Shift + q2Shift)
      (hL : ∀ (l : Fin m) (a : Fin (r₁ l + r₂ l + 1)),
        d - r₁ l + a.1 < (q₁ + Finset.univ.sup r₁) + (q₂ + Finset.univ.sup r₂) + 1),
      (flatTwoSidedJetEquiv m r₁ r₂).symm (flatWindowToJet q1Shift q2Shift rSum d' hd2 w) =
        fun l a ↦ liftTwoSidedWindow r₁ r₂ q₁ q₂ y₀ k j w ⟨d - r₁ l + a.1, hL l a⟩ l := by
    intro d d' hd0 heq hd2 hL; ext l a
    dsimp only [flatTwoSidedJetEquiv_symm_apply, flatWindowToJet_apply, liftTwoSidedWindow]
    have h1 := Finset.le_sup (f := r₁) (Finset.mem_univ l)
    have h12 : r₁ l + r₂ l ≤ Finset.univ.sup (r₁ + r₂) :=
      Finset.le_sup (f := r₁ + r₂) (Finset.mem_univ l)
    have ha := a.2
    have hs : r₁ j ≤ d - r₁ l + a.1 + r₁ l ∧
        d - r₁ l + a.1 + r₁ l - r₁ j ≤
          q₁ + Finset.univ.sup r₁ + q₂ + Finset.univ.sup (r₁ + r₂) := by
      dsimp only [q1Shift, q2Shift, rSum] at hd2; omega
    rw [dite_eq_left hs]; exact congrArg (fun idx ↦ w idx l) (Fin.ext (by dsimp; omega))
  have hj1 := Finset.le_sup (f := r₁) (Finset.mem_univ j)
  rw [hfinal']
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun c ↦ ?_))
  · simp only [twoSidedParamShiftCoord_def, F_x', F_u']; have hb := b.2
    rw [hliftS (q1Shift - (b.1 + 1)) (q1Shift - r₁ j - (b.1 + 1)) (by dsimp [q1Shift]; omega)
        (by dsimp [q1Shift] at *; omega) _ _,
      hliftJ (q1Shift - (b.1 + 1)) (q1Shift - r₁ j - (b.1 + 1)) (by dsimp [q1Shift]; omega)
        (by dsimp [q1Shift] at *; omega) _ _]
  · simp only [twoSidedParamShiftCoord_def, F_x']
    rw [hliftS q1Shift (q1Shift - r₁ j) (Nat.le_add_left _ _) (by dsimp [q1Shift] at *; omega) _ _]
  · simp only [twoSidedParamShiftCoord_def, F_u']
    rw [hliftJ (q1Shift + c.1) (q1Shift - r₁ j + c.1) (by dsimp [q1Shift]; omega)
      (by dsimp [q1Shift] at *; omega) _ _]

/-- Reduction theorem: any two-sided flat output reduces via the
shifted flat output `shiftFlatOutputBackward ψ r₁ φ` to a forward-shift flat output
`IsLocallyFlatOutputAlong` with orders `(q₁ + sup r₁, q₂)` and `r₁ + r₂`. -/
theorem IsTwoSidedFlatOutputAlong.toForward {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r₁ r₂ : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatTwoSidedStateJet m r₁ r₂ → (Fin n → ℝ)}
    {F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)}
    (h : IsTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ φ F_x F_u) :
    IsLocallyFlatOutputAlong f g x u (q₁ + Finset.univ.sup r₁) q₂ (r₁ + r₂)
      (shiftFlatOutputBackward ψ r₁ φ)
      (fun t z ↦ F_x t ((flatTwoSidedStateJetEquiv m r₁ r₂).symm z))
      (fun t z ↦ F_u t ((flatTwoSidedJetEquiv m r₁ r₂).symm z)) := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let y₀ := flatOutputTraj g x u φ
  let y0Shift : ℤ → Fin m → ℝ := fun t l ↦ y₀ (t - (r₁ l : ℤ)) l
  let rSum := r₁ + r₂
  let q1Shift := q₁ + Finset.univ.sup r₁
  have hy_eq : flatOutputTraj g x u (shiftFlatOutputBackward ψ r₁ φ) = y0Shift := by
    ext t j
    exact congr_fun (flatOutputTraj_shiftFlatOutputBackward h.psi_traj r₁ φ t) j
  have hsup_le : Finset.univ.sup r₂ ≤ Finset.univ.sup rSum :=
    Finset.sup_le fun j _ ↦
      le_trans (Nat.le_add_left (r₂ j) (r₁ j)) (Finset.le_sup (f := rSum) (Finset.mem_univ j))
  refine ⟨h.is_trajectory, h.is_extension, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine contDiffAt_pi.2 fun j ↦ ?_
    have htr : ContDiffAt ℝ ⊤
        (truncateShift (n := n) (m := m)
          (Nat.add_le_add_left (Finset.le_sup (f := r₁) (Finset.mem_univ j)) q₁)
          (Nat.sub_le q₂ (r₁ j)))
        (trajJet ζ x u q1Shift q₂ k) :=
      (truncateShift _ _).contDiff.contDiffAt
    have hbw : ContDiffAt ℝ ⊤ (iterBackwardShiftCoord ψ k q₁ q₂ (r₁ j))
        (trajJet ζ x u (q₁ + r₁ j) (q₂ - r₁ j) k) :=
      contDiffAt_iterBackwardShiftCoord h.psi_traj (r₁ j) fun s _ ↦ by
        have hsm := h.psi_smooth (k - (s : ℤ) - 1)
        simpa [ζ, sub_add_cancel] using hsm
    have hbw_pt :
        iterBackwardShiftCoord ψ k q₁ q₂ (r₁ j) (trajJet ζ x u (q₁ + r₁ j) (q₂ - r₁ j) k) =
          trajJet ζ x u q₁ q₂ (k - (r₁ j : ℤ)) :=
      iterBackwardShiftCoord_trajJet h.psi_traj q₁ q₂ (r₁ j) k
    have hφ : ContDiffAt ℝ ⊤ (fun v : Fin m → ℝ ↦ v j)
        (φ (k - (r₁ j : ℤ)) (trajJet ζ x u q₁ q₂ (k - (r₁ j : ℤ)))) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff.contDiffAt
    have hcomp₁ :
        ContDiffAt ℝ ⊤ (fun q ↦ φ (k - (r₁ j : ℤ)) q j)
          (trajJet ζ x u q₁ q₂ (k - (r₁ j : ℤ))) :=
      hφ.comp _ (h.phi_smooth (k - (r₁ j : ℤ)))
    have hcomp₂ :
        ContDiffAt ℝ ⊤
          (fun q ↦ φ (k - (r₁ j : ℤ)) (iterBackwardShiftCoord ψ k q₁ q₂ (r₁ j) q) j)
          (trajJet ζ x u (q₁ + r₁ j) (q₂ - r₁ j) k) :=
      (hbw_pt.symm ▸ hcomp₁).comp _ hbw
    exact hcomp₂.comp (trajJet ζ x u q1Shift q₂ k) htr
  · intro k
    rw [hy_eq]
    exact ((twoSidedStateJetEquiv_traj r₁ r₂ y₀ k).symm ▸ h.fx_smooth k).comp _
      (flatTwoSidedStateJetEquiv m r₁ r₂).symm.contDiff.contDiffAt
  · intro k
    rw [hy_eq]
    exact ((twoSidedJetEquiv_traj r₁ r₂ y₀ k).symm ▸ h.fu_smooth k).comp _
      (flatTwoSidedJetEquiv m r₁ r₂).symm.contDiff.contDiffAt
  · intro k
    have hsh := flatTwoSided_of_shifted f g ψ h.is_trajectory h.is_extension h.psi_left_inv
      r₁ r₂ φ k
    let tr := truncateShift (n := n) (m := m) (l₁' := q1Shift) (l₂' := q₂ + Finset.univ.sup rSum)
      le_rfl (Nat.add_le_add_left hsup_le q₂)
    have htr_id : ∀ᶠ p in 𝓝 (trajJet ζ x u q1Shift (q₂ + Finset.univ.sup rSum) k),
        F_x k (shiftTwoSidedFlatOutputState f g ψ r₁ r₂ φ k (tr p)) = (tr p).2.1 :=
      tr.continuous.continuousAt.eventually
        (by rw [truncateShift_trajJet]; exact h.identity_state k)
    filter_upwards [hsh, htr_id] with p hp1 hp2
    change F_x k ((flatTwoSidedStateJetEquiv m r₁ r₂).symm
      (flatJetToStateJet (shiftFlatOutputJet f g rSum (shiftFlatOutputBackward ψ r₁ φ) k p))) =
      p.2.1
    have heq : (flatTwoSidedStateJetEquiv m r₁ r₂).symm
        (flatJetToStateJet (shiftFlatOutputJet f g rSum (shiftFlatOutputBackward ψ r₁ φ) k p)) =
        flatTwoSidedJetToStateJet ((flatTwoSidedJetEquiv m r₁ r₂).symm
          (shiftFlatOutputJet f g rSum (shiftFlatOutputBackward ψ r₁ φ) k p)) := rfl
    rw [heq, hp1]
    exact hp2
  · intro k
    have hsh := flatTwoSided_of_shifted f g ψ h.is_trajectory h.is_extension h.psi_left_inv
      r₁ r₂ φ k
    let tr := truncateShift (n := n) (m := m) (l₁' := q1Shift) (l₂' := q₂ + Finset.univ.sup rSum)
      le_rfl (Nat.add_le_add_left hsup_le q₂)
    have htr_id : ∀ᶠ p in 𝓝 (trajJet ζ x u q1Shift (q₂ + Finset.univ.sup rSum) k),
        F_u k (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k (tr p)) = (tr p).2.2 0 :=
      tr.continuous.continuousAt.eventually
        (by rw [truncateShift_trajJet]; exact h.identity_input k)
    filter_upwards [hsh, htr_id] with p hp1 hp2
    rw [hp1]
    exact hp2
  · intro k
    rw [hy_eq]
    have hev := (flatTwoSidedJetEquiv m r₁ r₂).symm.continuous.continuousAt.eventually
      (by rw [twoSidedJetEquiv_traj]; exact h.param_identity k)
    filter_upwards [hev] with y hy
    exact hy
  · intro k
    rw [hy_eq]
    have hfin : ∀ j : Fin m, ∀ᶠ w in 𝓝 (flatWindowTraj q1Shift (q₂ + Finset.univ.sup rSum)
        y0Shift k),
        shiftFlatOutputBackward ψ r₁ φ k
          (paramShiftCoord g rSum
            (fun t z ↦ F_x t ((flatTwoSidedStateJetEquiv m r₁ r₂).symm z))
            (fun t z ↦ F_u t ((flatTwoSidedJetEquiv m r₁ r₂).symm z)) k w) j =
        flatWindowCenter q1Shift (q₂ + Finset.univ.sup rSum) w j := by
      intro j
      have hbw := backward_paramShiftCoord_eventuallyEq h k j
      have hinv := (continuous_liftTwoSidedWindow r₁ r₂ q₁ q₂ y₀ k j).continuousAt.eventually
        (by rw [liftTwoSidedWindow_traj]; exact h.inverse_identity (k - (r₁ j : ℤ)))
      filter_upwards [hbw, hinv] with w hbw_w hinv_w
      rw [shiftFlatOutputBackward_def, iterBackwardShiftOp_apply, hbw_w]
      have hj := congr_fun hinv_w j
      simpa [liftTwoSidedWindow_center] using hj
    exact (Filter.eventually_all_finset Finset.univ).2 (fun j _ ↦ hfin j) |>.mono fun w hw ↦
      funext fun j ↦ hw j (Finset.mem_univ j)

end TwoSidedFlatness

end Papers.arxiv_2210_09247

end
