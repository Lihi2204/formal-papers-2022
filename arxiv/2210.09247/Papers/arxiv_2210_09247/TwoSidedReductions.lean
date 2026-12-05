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

public import Papers.arxiv_2210_09247.TwoSidedFlatness

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Independence of State Parameterization from Highest Shifts and Window Flat-Output Lifts

This module proves that in a general two-sided flat parameterization where the state map is a
priori permitted to depend on the highest forward shift `y_[R₂]`, the difference-equation identity
forces local independence of `F_x` from `y_[R₂]`, reducing general two-sided flatness to
`IsTwoSidedFlatOutputAlong` and `IsLocallyFlatOutputAlong`, and lifts `(x, u)`-window flat outputs
to shift coordinates.

## Main declarations

* `Papers.arxiv_2210_09247.flatTwoSidedJetSuccToJet`,
  `Papers.arxiv_2210_09247.shiftFlatTwoSidedJetSucc`.
* `Papers.arxiv_2210_09247.IsGeneralTwoSidedFlatOutputAlong`,
  `Papers.arxiv_2210_09247.IsGeneralTwoSidedFlatOutputAlong.fx_indep_top_shift_eventuallyEq`,
  `Papers.arxiv_2210_09247.IsGeneralTwoSidedFlatOutputAlong.toTwoSided`,
  `Papers.arxiv_2210_09247.IsGeneralTwoSidedFlatOutputAlong.toForward`.
* `Papers.arxiv_2210_09247.IsTwoSidedFlatOutputAlong.ofXU`.

## Source correspondence

Formalizes Section 2 of `arXiv:2210.09247v1` (`IFAC_2023.tex`,
, , lines 166–180 and
328–338).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2210_09247

section TwoSidedReductions

variable {n m : ℕ}

/-- Truncation `FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1) →L[ℝ] FlatTwoSidedJet m r₁ r₂`
retaining shifts `-r₁ j, ..., r₂ j`. -/
def flatTwoSidedJetSuccToJet {r₁ r₂ : Fin m → ℕ} :
    FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1) →L[ℝ] FlatTwoSidedJet m r₁ r₂ where
  toFun y j a := y j a.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a.castSucc).comp (continuous_apply j)

theorem flatTwoSidedJetSuccToJet_def {r₁ r₂ : Fin m → ℕ} :
    (flatTwoSidedJetSuccToJet :
      FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1) → FlatTwoSidedJet m r₁ r₂) =
      fun y j a ↦ y j a.castSucc := rfl

@[simp, grind =]
theorem flatTwoSidedJetSuccToJet_apply {r₁ r₂ : Fin m → ℕ}
    (y : FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1)) (j : Fin m) (a : Fin (r₁ j + r₂ j + 1)) :
    flatTwoSidedJetSuccToJet y j a = y j a.castSucc := rfl

/-- Forward shift `FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1) →L[ℝ] FlatTwoSidedJet m r₁ r₂`
retaining shifts `-r₁ j + 1, ..., r₂ j + 1`. -/
def shiftFlatTwoSidedJetSucc {r₁ r₂ : Fin m → ℕ} :
    FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1) →L[ℝ] FlatTwoSidedJet m r₁ r₂ where
  toFun y j a := y j a.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a.succ).comp (continuous_apply j)

theorem shiftFlatTwoSidedJetSucc_def {r₁ r₂ : Fin m → ℕ} :
    (shiftFlatTwoSidedJetSucc :
      FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1) → FlatTwoSidedJet m r₁ r₂) =
      fun y j a ↦ y j a.succ := rfl

@[simp, grind =]
theorem shiftFlatTwoSidedJetSucc_apply {r₁ r₂ : Fin m → ℕ}
    (y : FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1)) (j : Fin m) (a : Fin (r₁ j + r₂ j + 1)) :
    shiftFlatTwoSidedJetSucc y j a = y j a.succ := rfl

@[simp]
theorem flatTwoSidedJetSuccToJet_traj {r₁ r₂ : Fin m → ℕ} (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatTwoSidedJetSuccToJet (flatTwoSidedJetTraj r₁ (fun j ↦ r₂ j + 1) y k) =
      flatTwoSidedJetTraj r₁ r₂ y k := by
  ext j a; simp [Fin.val_castSucc]

@[simp]
theorem shiftFlatTwoSidedJetSucc_traj {r₁ r₂ : Fin m → ℕ} (y : ℤ → Fin m → ℝ) (k : ℤ) :
    shiftFlatTwoSidedJetSucc (flatTwoSidedJetTraj r₁ (fun j ↦ r₂ j + 1) y k) =
      flatTwoSidedJetTraj r₁ r₂ y (k + 1) := by
  ext j a
  simp only [shiftFlatTwoSidedJetSucc_apply, flatTwoSidedJetTraj_apply, Fin.val_succ]
  congr 1; push_cast; ring

/-- General two-sided flat-output certificate in which `F_x` is a priori
allowed to depend on `FlatTwoSidedJet m r₁ r₂` (including shifts `y_{[R₂]}`). -/
structure IsGeneralTwoSidedFlatOutputAlong
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (q₁ q₂ : ℕ) (r₁ r₂ : Fin m → ℕ)
    (φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ))
    (F_x : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin n → ℝ))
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
  /-- `F_x k` is smooth at `flatTwoSidedJetTraj` for every `k`. -/
  fx_smooth : ∀ k : ℤ,
    ContDiffAt ℝ ⊤ (F_x k) (flatTwoSidedJetTraj r₁ r₂ (flatOutputTraj g x u φ) k)
  /-- `F_u k` is smooth at `flatTwoSidedJetTraj` for every `k`. -/
  fu_smooth : ∀ k : ℤ,
    ContDiffAt ℝ ⊤ (F_u k) (flatTwoSidedJetTraj r₁ r₂ (flatOutputTraj g x u φ) k)
  /-- Local state recovery via two-sided shifts of `φ`. -/
  identity_state : ∀ k : ℤ,
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u
        (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) k),
      F_x k (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p) = p.2.1
  /-- Local input recovery via two-sided shifts of `φ`. -/
  identity_input : ∀ k : ℤ,
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u
        (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) k),
      F_u k (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p) = p.2.2 0
  /-- Local difference equation identity for `(F_x, F_u)`. -/
  param_identity : ∀ k : ℤ,
    ∀ᶠ y in 𝓝 (flatTwoSidedJetTraj r₁ (fun j ↦ r₂ j + 1) (flatOutputTraj g x u φ) k),
      F_x (k + 1) (shiftFlatTwoSidedJetSucc y) =
        f k (F_x k (flatTwoSidedJetSuccToJet y), F_u k (flatTwoSidedJetSuccToJet y))
  /-- Local flat-output recovery from `(F_x, F_u)`. -/
  inverse_identity : ∀ k : ℤ,
    ∀ᶠ w in 𝓝 (flatWindowTraj (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂)
        (flatOutputTraj g x u φ) k),
      φ k (twoSidedParamShiftCoord g r₁ r₂
        (fun t s ↦ F_x t (fun j a ↦ if ha : a.1 < r₁ j + r₂ j then s j ⟨a.1, ha⟩
          else flatOutputTraj g x u φ (t + (r₂ j : ℤ)) j))
        F_u k w) = flatWindowCenter (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) w

/-- Local independence of `F_x` from the highest shift `y_{[R₂]}`. -/
theorem IsGeneralTwoSidedFlatOutputAlong.fx_indep_top_shift_eventuallyEq {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r₁ r₂ : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin n → ℝ)}
    {F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)}
    (h : IsGeneralTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ φ F_x F_u) (k : ℤ) :
    ∀ᶠ z in 𝓝 (flatTwoSidedJetTraj r₁ r₂ (flatOutputTraj g x u φ) k),
      F_x k z = F_x k (fun j a ↦
        if a.1 < r₁ j + r₂ j then z j a else flatOutputTraj g x u φ (k + (r₂ j : ℤ)) j) := by
  let y₀ := flatOutputTraj g x u φ
  let lift : FlatTwoSidedJet m r₁ r₂ → FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1) :=
    fun z j a ↦
      if ha : a.1 = 0 then y₀ (k - 1 - (r₁ j : ℤ)) j
      else z j ⟨a.1 - 1, by have hlt : a.1 < r₁ j + r₂ j + 2 := a.2; omega⟩
  let cutTop : FlatTwoSidedJet m r₁ r₂ → FlatTwoSidedJet m r₁ r₂ :=
    fun z j a ↦ if a.1 < r₁ j + r₂ j then z j a else y₀ (k + (r₂ j : ℤ)) j
  have hcont_lift : Continuous lift := continuous_pi fun j ↦ continuous_pi fun a ↦ by
    dsimp only [lift]; split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp (continuous_apply j)
  have hcont_cut : Continuous cutTop := continuous_pi fun j ↦ continuous_pi fun a ↦ by
    dsimp only [cutTop]; split_ifs
    · exact (continuous_apply a).comp (continuous_apply j)
    · exact continuous_const
  have hbase_lift : lift (flatTwoSidedJetTraj r₁ r₂ y₀ k) =
      flatTwoSidedJetTraj r₁ (fun j ↦ r₂ j + 1) y₀ (k - 1) := by
    ext j a; dsimp only [lift, flatTwoSidedJetTraj_apply]; split_ifs with ha
    · simp [ha]
    · congr 1; omega
  have hbase_cut : cutTop (flatTwoSidedJetTraj r₁ r₂ y₀ k) = flatTwoSidedJetTraj r₁ r₂ y₀ k := by
    ext j a; dsimp only [cutTop, flatTwoSidedJetTraj_apply]; split_ifs
    · rfl
    · have : a.1 = r₁ j + r₂ j := by have := a.2; omega
      congr 1; omega
  have hbase_cut_lift :
      lift (cutTop (flatTwoSidedJetTraj r₁ r₂ y₀ k)) =
        flatTwoSidedJetTraj r₁ (fun j ↦ r₂ j + 1) y₀ (k - 1) := by
    rw [hbase_cut, hbase_lift]
  have hpar1 := hcont_lift.continuousAt.eventually
    (by rw [hbase_lift]; exact h.param_identity (k - 1))
  have hpar2 := (hcont_lift.comp hcont_cut).continuousAt.eventually
    (by dsimp only [Function.comp_def]; rw [hbase_cut_lift]; exact h.param_identity (k - 1))
  filter_upwards [hpar1, hpar2] with z hz1 hz2
  have hsh : ∀ w : FlatTwoSidedJet m r₁ r₂, shiftFlatTwoSidedJetSucc (lift w) = w := by
    intro w; ext j a
    simp [shiftFlatTwoSidedJetSucc, lift]
  have hcut_eq :
      flatTwoSidedJetSuccToJet (lift z) = flatTwoSidedJetSuccToJet (lift (cutTop z)) := by
    ext j a
    simp only [flatTwoSidedJetSuccToJet_apply, lift, cutTop, Fin.val_castSucc]
    by_cases ha : a.1 = 0
    · simp [ha]
    · have ha_lt : a.1 - 1 < r₁ j + r₂ j := by have hlt := a.2; omega
      simp [ha, ha_lt]
  have hz1' : F_x k z = f (k - 1) (F_x (k - 1) (flatTwoSidedJetSuccToJet (lift z)),
      F_u (k - 1) (flatTwoSidedJetSuccToJet (lift z))) := by
    simpa [sub_add_cancel, hsh z] using hz1
  have hz2' : F_x k (cutTop z) = f (k - 1)
      (F_x (k - 1) (flatTwoSidedJetSuccToJet (lift (cutTop z))),
        F_u (k - 1) (flatTwoSidedJetSuccToJet (lift (cutTop z)))) := by
    simpa [sub_add_cancel, hsh (cutTop z)] using hz2
  exact hz1'.trans (by rw [hcut_eq]; exact hz2'.symm)

/-- Reduction of `IsGeneralTwoSidedFlatOutputAlong` to `IsTwoSidedFlatOutputAlong` by dropping
the redundant highest shift from `F_x`. -/
theorem IsGeneralTwoSidedFlatOutputAlong.toTwoSided {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r₁ r₂ : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin n → ℝ)}
    {F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)}
    (h : IsGeneralTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ φ F_x F_u) :
    IsTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ φ
      (fun t s ↦ F_x t (fun j a ↦ if ha : a.1 < r₁ j + r₂ j then s j ⟨a.1, ha⟩
        else flatOutputTraj g x u φ (t + (r₂ j : ℤ)) j))
      F_u := by
  let y₀ := flatOutputTraj g x u φ
  let ins : ℤ → FlatTwoSidedStateJet m r₁ r₂ → FlatTwoSidedJet m r₁ r₂ :=
    fun t s j a ↦ if ha : a.1 < r₁ j + r₂ j then s j ⟨a.1, ha⟩ else y₀ (t + (r₂ j : ℤ)) j
  have hins_cd : ∀ t : ℤ, ContDiffAt ℝ ⊤ (ins t) (flatTwoSidedStateJetTraj r₁ r₂ y₀ t) := by
    intro t
    refine contDiffAt_pi.2 fun j ↦ contDiffAt_pi.2 fun a ↦ ?_
    dsimp only [ins]
    split_ifs with ha
    · exact (contDiffAt_apply ℝ _ ⟨a.1, ha⟩ _).comp _
        ((contDiffAt_apply ℝ (fun j ↦ Fin (r₁ j + r₂ j) → ℝ) j _).comp _ contDiffAt_id)
    · exact contDiffAt_const
  have hins_base : ∀ t : ℤ,
      ins t (flatTwoSidedStateJetTraj r₁ r₂ y₀ t) = flatTwoSidedJetTraj r₁ r₂ y₀ t := by
    intro t; ext j a
    dsimp only [ins, flatTwoSidedStateJetTraj_apply, flatTwoSidedJetTraj_apply]
    split_ifs with ha
    · rfl
    · have : a.1 = r₁ j + r₂ j := by have := a.2; omega
      congr 1; omega
  refine ⟨h.is_trajectory, h.is_extension, h.psi_smooth, h.psi_traj, h.psi_left_inv,
    h.psi_right_inv, h.phi_smooth, fun k ↦ ?_, h.fu_smooth, fun k ↦ ?_, h.identity_input,
    fun k ↦ ?_, h.inverse_identity⟩
  · exact (hins_base k ▸ h.fx_smooth k).comp _ (hins_cd k)
  · let p₀ := trajJet (fun t ↦ g t (x t, u t)) x u
      (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) k
    have hsh_pt : shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p₀ =
        flatTwoSidedJetTraj r₁ r₂ y₀ k :=
      shiftTwoSidedFlatOutputJet_trajJet h.is_trajectory h.psi_traj r₁ r₂ φ k
    have hsh_cont : ContinuousAt (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k) p₀ := by
      refine continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun a ↦ ?_
      by_cases ha : a.1 < r₁ j
      · have hfun :
            (fun y ↦ shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k y j a) =
            fun y ↦ iterBackwardShiftOp ψ (r₁ j - a.1) φ k
              (truncateShift (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _)
                (Finset.le_sup (f := r₁) (Finset.mem_univ j))) q₁)
                (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)) y) j :=
          funext fun y ↦ by rw [shiftTwoSidedFlatOutputJet_def, dite_eq_left ha]
        rw [hfun]
        have hbw : ContDiffAt ℝ ⊤ (iterBackwardShiftCoord ψ k q₁ q₂ (r₁ j - a.1))
            (trajJet (fun t ↦ g t (x t, u t)) x u (q₁ + (r₁ j - a.1)) (q₂ - (r₁ j - a.1)) k) :=
          contDiffAt_iterBackwardShiftCoord h.psi_traj (r₁ j - a.1) fun s _ ↦ by
            simpa [sub_add_cancel] using h.psi_smooth (k - (s : ℤ) - 1)
        have htr := (truncateShift (n := n) (m := m)
          (l₁ := q₁ + (r₁ j - a.1)) (l₂ := q₂ - (r₁ j - a.1))
          (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le (r₁ j) a.1)
            (Finset.le_sup (f := r₁) (Finset.mem_univ j))) q₁)
          (Nat.le_trans (Nat.sub_le q₂ (r₁ j - a.1))
            (Nat.le_add_right q₂ (Finset.univ.sup r₂)))).continuous.continuousAt (x := p₀)
        have hφ := (h.phi_smooth (k - ((r₁ j - a.1 : ℕ) : ℤ))).continuousAt
        have hbw_pt :
            iterBackwardShiftCoord ψ k q₁ q₂ (r₁ j - a.1)
              (trajJet (fun t ↦ g t (x t, u t)) x u (q₁ + (r₁ j - a.1)) (q₂ - (r₁ j - a.1)) k) =
            trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ (k - ((r₁ j - a.1 : ℕ) : ℤ)) :=
          iterBackwardShiftCoord_trajJet h.psi_traj q₁ q₂ (r₁ j - a.1) k
        have hcomp₁ := ((continuous_apply j).continuousAt.comp
          (hφ.comp_of_eq hbw.continuousAt hbw_pt))
        exact hcomp₁.comp_of_eq htr (truncateShift_trajJet _ _ _ _ _ _)
      · have hfun :
            (fun y ↦ shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k y j a) =
            fun y ↦ iterShiftOp f g (a.1 - r₁ j) φ k
              (truncateShift (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
                (Nat.add_le_add_left (Nat.le_trans (by have := a.2; omega)
                  (Finset.le_sup (f := r₂) (Finset.mem_univ j))) q₂) y) j :=
          funext fun y ↦ by rw [shiftTwoSidedFlatOutputJet_def, dite_eq_right ha]
        rw [hfun]
        have hf_at : ∀ s (hs : s < a.1 - r₁ j), ContDiffAt ℝ ⊤ (f (k + s))
            (iterForwardState f k (trajJet (fun t ↦ g t (x t, u t)) x u
              (q₁ - (a.1 - r₁ j)) (q₂ + (a.1 - r₁ j)) k) s,
              (trajJet (fun t ↦ g t (x t, u t)) x u
                (q₁ - (a.1 - r₁ j)) (q₂ + (a.1 - r₁ j)) k).2.2 ⟨s, by omega⟩) := by
          intro s hs
          rw [iterForwardState_trajJet h.is_trajectory _ _ k s (by omega), trajJet_snd_snd]
          exact (h.is_extension (k + s)).1
        have hg_at : ∀ s (hs : s < a.1 - r₁ j), ContDiffAt ℝ ⊤ (g (k + s))
            (iterForwardState f k (trajJet (fun t ↦ g t (x t, u t)) x u
              (q₁ - (a.1 - r₁ j)) (q₂ + (a.1 - r₁ j)) k) s,
              (trajJet (fun t ↦ g t (x t, u t)) x u
                (q₁ - (a.1 - r₁ j)) (q₂ + (a.1 - r₁ j)) k).2.2 ⟨s, by omega⟩) := by
          intro s hs
          rw [iterForwardState_trajJet h.is_trajectory _ _ k s (by omega), trajJet_snd_snd]
          exact (h.is_extension (k + s)).2.1
        have hfw := contDiffAt_iterForwardShiftCoord (a.1 - r₁ j) hf_at hg_at
        have htr := (truncateShift (n := n) (m := m)
          (l₁ := q₁ - (a.1 - r₁ j)) (l₂ := q₂ + (a.1 - r₁ j))
          (Nat.le_trans (Nat.sub_le q₁ (a.1 - r₁ j))
            (Nat.le_add_right q₁ (Finset.univ.sup r₁)))
          (Nat.add_le_add_left (Nat.le_trans (by have hlt := a.2; omega)
            (Finset.le_sup (f := r₂) (Finset.mem_univ j))) q₂)).continuous.continuousAt
          (x := p₀)
        have hφ := (h.phi_smooth (k + ((a.1 - r₁ j : ℕ) : ℤ))).continuousAt
        have hfw_pt :
            iterForwardShiftCoord f g k q₁ q₂ (a.1 - r₁ j)
              (trajJet (fun t ↦ g t (x t, u t)) x u (q₁ - (a.1 - r₁ j)) (q₂ + (a.1 - r₁ j)) k) =
            trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ (k + ((a.1 - r₁ j : ℕ) : ℤ)) :=
          iterForwardShiftCoord_trajJet h.is_trajectory (fun _ ↦ rfl) q₁ q₂ (a.1 - r₁ j) k
        have hcomp₁ := ((continuous_apply j).continuousAt.comp
          (hφ.comp_of_eq hfw.continuousAt hfw_pt))
        exact hcomp₁.comp_of_eq htr (truncateShift_trajJet _ _ _ _ _ _)
    have hind := hsh_cont.eventually (by rw [hsh_pt]; exact h.fx_indep_top_shift_eventuallyEq k)
    filter_upwards [hind, h.identity_state k] with p hp_ind hp_id
    have hins_eq :
        ins k (flatTwoSidedJetToStateJet (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p)) =
        fun j a ↦ if a.1 < r₁ j + r₂ j then shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p j a
          else flatOutputTraj g x u φ (k + (r₂ j : ℤ)) j := by
      ext j a; dsimp only [ins]; split_ifs
      · exact congrArg (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p j) (Fin.ext rfl)
      · rfl
    change F_x k
      (ins k (flatTwoSidedJetToStateJet (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ φ k p))) = p.2.1
    rw [hins_eq, ← hp_ind, hp_id]
  · let liftY : FlatTwoSidedJet m r₁ r₂ → FlatTwoSidedJet m r₁ (fun j ↦ r₂ j + 1) :=
      fun y j a ↦ if ha : a.1 < r₁ j + r₂ j + 1 then y j ⟨a.1, ha⟩
        else y₀ (k + 1 + (r₂ j : ℤ)) j
    have hcont_liftY : Continuous liftY := by
      refine continuous_pi fun j ↦ continuous_pi fun a ↦ ?_
      dsimp only [liftY]; split_ifs
      · exact (continuous_apply _).comp (continuous_apply j)
      · exact continuous_const
    have hbase_liftY : liftY (flatTwoSidedJetTraj r₁ r₂ y₀ k) =
        flatTwoSidedJetTraj r₁ (fun j ↦ r₂ j + 1) y₀ k := by
      ext j a; dsimp only [liftY, flatTwoSidedJetTraj_apply]
      split_ifs with ha
      · rfl
      · have hlt := a.2; dsimp only at hlt
        have : a.1 = r₁ j + r₂ j + 1 := by omega
        congr 1; omega
    have hpar := hcont_liftY.continuousAt.eventually
      (by rw [hbase_liftY]; exact h.param_identity k)
    have hind_k := h.fx_indep_top_shift_eventuallyEq k
    filter_upwards [hpar, hind_k] with y hpy hky
    have hcut : flatTwoSidedJetSuccToJet (liftY y) = y := by
      ext j a
      rw [flatTwoSidedJetSuccToJet_apply]
      dsimp only [liftY]
      rw [Fin.val_castSucc, dite_eq_left a.2]
    have hsh :
        shiftFlatTwoSidedJetSucc (liftY y) = ins (k + 1) (shiftFlatTwoSidedStateJet y) := by
      ext j a
      rw [shiftFlatTwoSidedJetSucc_apply]
      dsimp only [liftY, ins, shiftFlatTwoSidedStateJet_apply]
      rw [Fin.val_succ]
      by_cases ha : a.1 < r₁ j + r₂ j
      · have ha' : a.1 + 1 < r₁ j + r₂ j + 1 := by omega
        rw [dite_eq_left ha', dite_eq_left ha]
        rfl
      · have ha' : ¬ a.1 + 1 < r₁ j + r₂ j + 1 := by omega
        rw [dite_eq_right ha', dite_eq_right ha, add_assoc]
    have hins_y :
        ins k (flatTwoSidedJetToStateJet y) =
        fun j a ↦ if a.1 < r₁ j + r₂ j then y j a
          else flatOutputTraj g x u φ (k + (r₂ j : ℤ)) j := by
      ext j a; dsimp only [ins]; split_ifs
      · exact congrArg (y j) (Fin.ext rfl)
      · rfl
    rw [hcut, hsh] at hpy
    change F_x (k + 1) (ins (k + 1) (shiftFlatTwoSidedStateJet y)) =
      f k (F_x k (ins k (flatTwoSidedJetToStateJet y)), F_u k y)
    rw [hpy, hins_y, ← hky]

/-- Reduction of `IsGeneralTwoSidedFlatOutputAlong` to forward-shift flatness
`IsLocallyFlatOutputAlong`. -/
theorem IsGeneralTwoSidedFlatOutputAlong.toForward {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r₁ r₂ : Fin m → ℕ}
    {φ : ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin n → ℝ)}
    {F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)}
    (h : IsGeneralTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ φ F_x F_u) :
    IsLocallyFlatOutputAlong f g x u (q₁ + Finset.univ.sup r₁) q₂ (r₁ + r₂)
      (shiftFlatOutputBackward ψ r₁ φ)
      (fun t z ↦ F_x t (fun j a ↦
        if ha : a.1 < r₁ j + r₂ j then ((flatTwoSidedStateJetEquiv m r₁ r₂).symm z) j ⟨a.1, ha⟩
        else flatOutputTraj g x u φ (t + (r₂ j : ℤ)) j))
      (fun t z ↦ F_u t ((flatTwoSidedJetEquiv m r₁ r₂).symm z)) :=
  h.toTwoSided.toForward

/-- Lift of a trajectory-window flat output `Φ : ℤ → StateInputWindow n m q₁ q₂ → (Fin m → ℝ)`
and two-sided parameterization `(F_x, F_u)` to `IsTwoSidedFlatOutputAlong`. -/
theorem IsTwoSidedFlatOutputAlong.ofXU {q₁ q₂ : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {r₁ r₂ : Fin m → ℕ}
    {Φ : ℤ → StateInputWindow n m q₁ q₂ → (Fin m → ℝ)}
    {F_x : ℤ → FlatTwoSidedStateJet m r₁ r₂ → (Fin n → ℝ)}
    {F_u : ℤ → FlatTwoSidedJet m r₁ r₂ → (Fin m → ℝ)}
    (hx : IsDiscreteTrajectory f x u)
    (hfg : IsSystemExtensionAlong f g x u)
    (hψsm : ∀ k : ℤ, ContDiffAt ℝ ⊤ (ψ k) (x (k + 1), g k (x k, u k)))
    (hψtr : ∀ t : ℤ,
      (x (t - 1), u (t - 1)) = ψ (t - 1) (x t, g (t - 1) (x (t - 1), u (t - 1))))
    (hψL : ∀ t : ℤ, ∀ᶠ q in 𝓝 (x t, u t), ψ t (f t q, g t q) = q)
    (hψR : ∀ t : ℤ, ∀ᶠ y in 𝓝 (x (t + 1), g t (x t, u t)), (f t (ψ t y), g t (ψ t y)) = y)
    (hΦ : ∀ k : ℤ, ContDiffAt ℝ ⊤ (Φ k) (stateInputWindowTraj q₁ q₂ x u k))
    (hFx : ∀ k : ℤ, ContDiffAt ℝ ⊤ (F_x k)
      (flatTwoSidedStateJetTraj r₁ r₂ (fun t ↦ Φ t (stateInputWindowTraj q₁ q₂ x u t)) k))
    (hFu : ∀ k : ℤ, ContDiffAt ℝ ⊤ (F_u k)
      (flatTwoSidedJetTraj r₁ r₂ (fun t ↦ Φ t (stateInputWindowTraj q₁ q₂ x u t)) k))
    (hid_x : ∀ k : ℤ, ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u
        (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) k),
      F_x k (shiftTwoSidedFlatOutputState f g ψ r₁ r₂ (flatOutputOfXU f ψ Φ) k p) = p.2.1)
    (hid_u : ∀ k : ℤ, ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u
        (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) k),
      F_u k (shiftTwoSidedFlatOutputJet f g ψ r₁ r₂ (flatOutputOfXU f ψ Φ) k p) = p.2.2 0)
    (hpar : ∀ k : ℤ, ∀ᶠ y in 𝓝 (flatTwoSidedJetTraj r₁ r₂
        (fun t ↦ Φ t (stateInputWindowTraj q₁ q₂ x u t)) k),
      F_x (k + 1) (shiftFlatTwoSidedStateJet y) =
        f k (F_x k (flatTwoSidedJetToStateJet y), F_u k y))
    (hinv : ∀ k : ℤ, ∀ᶠ w in 𝓝 (flatWindowTraj (q₁ + Finset.univ.sup r₁)
        (q₂ + Finset.univ.sup r₂) (fun t ↦ Φ t (stateInputWindowTraj q₁ q₂ x u t)) k),
      Φ k (shiftCoordToStateInputWindow f ψ k q₁ q₂
        (twoSidedParamShiftCoord g r₁ r₂ F_x F_u k w)) =
        flatWindowCenter (q₁ + Finset.univ.sup r₁) (q₂ + Finset.univ.sup r₂) w) :
    IsTwoSidedFlatOutputAlong f g ψ x u q₁ q₂ r₁ r₂ (flatOutputOfXU f ψ Φ) F_x F_u := by
  have hy_eq : flatOutputTraj g x u (flatOutputOfXU f ψ Φ) =
      fun t ↦ Φ t (stateInputWindowTraj q₁ q₂ x u t) := by
    ext t j
    have hψ_t : ∀ β : ℕ, β < q₁ →
        (x (t - (β + 1 : ℤ)), u (t - (β + 1 : ℤ))) = ψ (t - (β + 1 : ℤ))
          (x (t - (β : ℤ)), g (t - (β + 1 : ℤ)) (x (t - (β + 1 : ℤ)), u (t - (β + 1 : ℤ)))) :=
      fun β _ ↦ by simpa [sub_sub, add_comm (1 : ℤ)] using hψtr (t - (β : ℤ))
    exact congr_fun (flatOutputTraj_flatOutputOfXU t hx hψ_t Φ) j
  refine ⟨hx, hfg, hψsm, hψtr, hψL, hψR, fun k ↦ ?_, ?_, ?_, hid_x, hid_u, ?_, ?_⟩
  · have hψ_k : ∀ β : ℕ, β < q₁ →
        (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ))) = ψ (k - (β + 1 : ℤ))
          (x (k - (β : ℤ)), g (k - (β + 1 : ℤ)) (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ)))) :=
      fun β _ ↦ by simpa [sub_sub, add_comm (1 : ℤ)] using hψtr (k - (β : ℤ))
    have hsc : ContDiffAt ℝ ⊤ (shiftCoordToStateInputWindow f ψ k q₁ q₂)
        (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k) :=
      contDiffAt_shiftCoordToStateInputWindow hx hψ_k (fun α _ ↦ (hfg (k + (α : ℤ))).1)
        (fun β _ ↦ by
          have hpt : k - (β + 1 : ℤ) + 1 = k - (β : ℤ) := by ring
          simpa [hpt] using hψsm (k - (β + 1 : ℤ)))
    exact (shiftCoordToStateInputWindow_trajJet hx hψ_k ▸ hΦ k).comp _ hsc
  · intro k; rw [hy_eq]; exact hFx k
  · intro k; rw [hy_eq]; exact hFu k
  · intro k; rw [hy_eq]; exact hpar k
  · intro k; rw [hy_eq]; exact hinv k

end TwoSidedReductions

end Papers.arxiv_2210_09247

end
