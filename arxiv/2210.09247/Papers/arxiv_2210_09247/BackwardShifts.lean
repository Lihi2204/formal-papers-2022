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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Trajectory Windows and Iterated Backward Shift Operators

This module develops two-sided state-input trajectory windows `(x(k - q₁), u(k - q₁), ...,
x(k + q₂), u(k + q₂))` and iterated backward-shift operators `δ⁻ᵝ` for discrete-time nonlinear
systems (`IFAC_2023.tex`, Section 2):

1. **Two-sided `(x, u)` trajectory windows (`eq:flat_output_traj_xu`)**: `StateInputWindow`,
   `stateInputWindowTraj`, bidirectional conversions `stateInputWindowToShiftCoord` and
   `shiftCoordToStateInputWindow` using iterated forward maps `f` and backward inverse maps `ψ`,
   smoothness and local left-inverse agreement around trajectory jets, and lifting `(x, u)`-window
   flat outputs `Φ` to shift-coordinate flat outputs `flatOutputOfXU`.
2. **Iterated backward shift operators**: `iterBackwardShiftCoord` and `iterBackwardShiftOp`
   extending `δ⁻¹` to `δ⁻ᵝ`, trajectory evaluation, smoothness, and local cancellation of
   composed forward and backward shifts around trajectory jets.

## Main declarations

* `Papers.arxiv_2210_09247.StateInputWindow`, `Papers.arxiv_2210_09247.stateInputWindowTraj`,
  `Papers.arxiv_2210_09247.stateInputWindowToShiftCoord`, `Papers.arxiv_2210_09247.pastZetaSeq`,
  `Papers.arxiv_2210_09247.shiftCoordToStateInputWindow`,
  `Papers.arxiv_2210_09247.flatOutputOfXU`,
  `Papers.arxiv_2210_09247.flatOutputTraj_flatOutputOfXU`.
* `Papers.arxiv_2210_09247.iterBackwardShiftCoord`,
  `Papers.arxiv_2210_09247.iterBackwardShiftOp`,
  `Papers.arxiv_2210_09247.iterBackwardShiftCoord_trajJet`,
  `Papers.arxiv_2210_09247.iterBackwardShiftOp_trajJet`,
  `Papers.arxiv_2210_09247.contDiffAt_backwardShiftCoord`,
  `Papers.arxiv_2210_09247.contDiffAt_iterBackwardShiftCoord`,
  `Papers.arxiv_2210_09247.iterBackwardShiftCoord_iterForwardShiftCoord_eventuallyEq`.

## Source correspondence

`arXiv:2210.09247v1` (`IFAC_2023.tex`):
* Section 2 (, ,
  , , lines 163–281): equivalence
  between `(x, u)` trajectory windows and `(ζ, x, u)` shift coordinates, iterated backward
  shifts `δ⁻ᵝ`, and local cancellation of `δ⁻ᵇ ∘ δᵃ`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2210_09247

/-! ### 1. Two-sided `(x, u)` trajectory windows and `(ζ, x, u)` equivalence -/

section TrajectoryWindows

variable {n m : ℕ}

/-- Finite two-sided state-input trajectory window
`((x(k - q₁), u(k - q₁)), ..., (x(k + q₂), u(k + q₂)))`. -/
abbrev StateInputWindow (n m q₁ q₂ : ℕ) : Type :=
  Fin (q₁ + q₂ + 1) → (Fin n → ℝ) × (Fin m → ℝ)

/-- Evaluation of a system trajectory `(x, u)` on the two-sided window `[k - q₁, k + q₂]`. -/
def stateInputWindowTraj (q₁ q₂ : ℕ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    StateInputWindow n m q₁ q₂ :=
  fun s ↦ (x (k - (q₁ : ℤ) + (s.1 : ℤ)), u (k - (q₁ : ℤ) + (s.1 : ℤ)))

theorem stateInputWindowTraj_def (q₁ q₂ : ℕ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    stateInputWindowTraj q₁ q₂ x u k =
      fun s ↦ (x (k - (q₁ : ℤ) + (s.1 : ℤ)), u (k - (q₁ : ℤ) + (s.1 : ℤ))) := rfl

@[simp, grind =]
theorem stateInputWindowTraj_apply (q₁ q₂ : ℕ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (k : ℤ) (s : Fin (q₁ + q₂ + 1)) :
    stateInputWindowTraj q₁ q₂ x u k s =
      (x (k - (q₁ : ℤ) + (s.1 : ℤ)), u (k - (q₁ : ℤ) + (s.1 : ℤ))) := rfl

/-- Map from a state-input window `StateInputWindow n m q₁ q₂` to shift coordinates
`ShiftCoord n m q₁ q₂` via the extension map `g`. -/
def stateInputWindowToShiftCoord (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (q₁ q₂ : ℕ) (k : ℤ) (w : StateInputWindow n m q₁ q₂) : ShiftCoord n m q₁ q₂ :=
  (fun b ↦ g (k - (b.1 + 1 : ℤ)) (w ⟨q₁ - (b.1 + 1), by omega⟩),
    (w ⟨q₁, by omega⟩).1,
    fun a ↦ (w ⟨q₁ + a.1, by omega⟩).2)

theorem stateInputWindowToShiftCoord_def (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (q₁ q₂ : ℕ) (k : ℤ) (w : StateInputWindow n m q₁ q₂) :
    stateInputWindowToShiftCoord g q₁ q₂ k w =
      (fun b ↦ g (k - (b.1 + 1 : ℤ)) (w ⟨q₁ - (b.1 + 1), by omega⟩),
        (w ⟨q₁, by omega⟩).1,
        fun a ↦ (w ⟨q₁ + a.1, by omega⟩).2) := rfl

/-- Evaluating `stateInputWindowToShiftCoord` on `stateInputWindowTraj` yields `trajJet`. -/
theorem stateInputWindowToShiftCoord_traj (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (q₁ q₂ : ℕ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    stateInputWindowToShiftCoord g q₁ q₂ k (stateInputWindowTraj q₁ q₂ x u k) =
      trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k := by
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · have htb : k - (q₁ : ℤ) + ((q₁ - (b.1 + 1) : ℕ) : ℤ) = k - (b.1 + 1 : ℤ) := by
      have := b.2; omega
    simp only [stateInputWindowToShiftCoord_def, stateInputWindowTraj_apply, trajJet_fst]
    rw [htb]
  · simp [stateInputWindowToShiftCoord_def]
  · have hta : k - (q₁ : ℤ) + ((q₁ + a.1 : ℕ) : ℤ) = k + (a.1 : ℤ) := by
      push_cast; ring
    rw [stateInputWindowToShiftCoord_def]
    dsimp only
    rw [stateInputWindowTraj_apply, hta]
    rfl

/-- Smoothness of `stateInputWindowToShiftCoord` at `stateInputWindowTraj q₁ q₂ x u k`. -/
theorem contDiffAt_stateInputWindowToShiftCoord
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {q₁ q₂ : ℕ} {k : ℤ}
    (hg : ∀ b : Fin q₁, ContDiffAt ℝ ⊤ (g (k - (b.1 + 1 : ℤ)))
      (x (k - (b.1 + 1 : ℤ)), u (k - (b.1 + 1 : ℤ)))) :
    ContDiffAt ℝ ⊤ (stateInputWindowToShiftCoord g q₁ q₂ k)
      (stateInputWindowTraj q₁ q₂ x u k) := by
  let w₀ := stateInputWindowTraj q₁ q₂ x u k
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun b ↦ ?_)
    (ContDiffAt.prodMk ?_ (contDiffAt_pi.2 fun a ↦ ?_))
  · let L := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (q₁ + q₂ + 1) ↦ (Fin n → ℝ) × (Fin m → ℝ)) ⟨q₁ - (b.1 + 1), by omega⟩
    have hpt : L w₀ = (x (k - (b.1 + 1 : ℤ)), u (k - (b.1 + 1 : ℤ))) := by
      have htb : k - (q₁ : ℤ) + ((q₁ - (b.1 + 1) : ℕ) : ℤ) = k - (b.1 + 1 : ℤ) := by
        have := b.2; omega
      change w₀ ⟨q₁ - (b.1 + 1), by omega⟩ = _
      simp only [w₀, stateInputWindowTraj_apply]
      rw [htb]
    exact (hpt.symm ▸ hg b).comp w₀ L.contDiff.contDiffAt
  · exact ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (q₁ + q₂ + 1) ↦ (Fin n → ℝ) × (Fin m → ℝ))
        ⟨q₁, by omega⟩)).contDiff.contDiffAt
  · exact ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (q₁ + q₂ + 1) ↦ (Fin n → ℝ) × (Fin m → ℝ))
        ⟨q₁ + a.1, by omega⟩)).contDiff.contDiffAt

/-- Past extension sequence `ℤ → Fin m → ℝ` extracted from shift coordinates `p` at time `k`. -/
def pastZetaSeq {q₁ q₂ : ℕ} (k : ℤ) (p : ShiftCoord n m q₁ q₂) (t : ℤ) : Fin m → ℝ :=
  if ht : 1 ≤ k - t ∧ k - t ≤ (q₁ : ℤ) then p.1 ⟨(k - t - 1).toNat, by omega⟩ else 0

theorem pastZetaSeq_def {q₁ q₂ : ℕ} (k : ℤ) (p : ShiftCoord n m q₁ q₂) (t : ℤ) :
    pastZetaSeq k p t =
      if ht : 1 ≤ k - t ∧ k - t ≤ (q₁ : ℤ) then p.1 ⟨(k - t - 1).toNat, by omega⟩ else 0 :=
  rfl

private lemma pastZetaSeq_apply_sub {n m q₁ q₂ : ℕ} (k : ℤ) (p : ShiftCoord n m q₁ q₂)
    {β : ℕ} (hβ : β < q₁) :
    pastZetaSeq k p (k - (β + 1 : ℤ)) = p.1 ⟨β, hβ⟩ := by
  have hcond : 1 ≤ k - (k - (β + 1 : ℤ)) ∧ k - (k - (β + 1 : ℤ)) ≤ (q₁ : ℤ) := by omega
  rw [pastZetaSeq_def, dite_eq_left hcond]
  exact congrArg p.1 (Fin.ext (by dsimp; omega))

private lemma iterBackwardState_eq_within {n m : ℕ}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {ζ ζ' : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    {k : ℤ} {q₁ : ℕ}
    (hψ : ∀ β : ℕ, β < q₁ →
      (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ))) =
        ψ (k - (β + 1 : ℤ)) (x (k - (β : ℤ)), ζ (k - (β + 1 : ℤ))))
    (hζ : ∀ β : ℕ, β < q₁ → ζ' (k - (β + 1 : ℤ)) = ζ (k - (β + 1 : ℤ))) :
    ∀ β ≤ q₁, iterBackwardState ψ ζ' k (x k) β = x (k - (β : ℤ)) ∧
      (β < q₁ → iterBackwardControl ψ ζ' k (x k) β = u (k - (β + 1 : ℤ))) := by
  intro β hβ
  induction β with
  | zero =>
    refine ⟨by simp, fun h0 ↦ ?_⟩
    rw [iterBackwardControl_def, iterBackwardState_zero, hζ 0 h0]
    simpa using (congrArg Prod.snd (hψ 0 h0)).symm
  | succ β ih =>
    obtain ⟨ihx, _⟩ := ih (Nat.le_of_lt hβ)
    have hx' : iterBackwardState ψ ζ' k (x k) (β + 1) = x (k - ((β + 1 : ℕ) : ℤ)) := by
      rw [iterBackwardState_succ, ihx, hζ β hβ]
      simpa [Nat.cast_add, Nat.cast_one] using (congrArg Prod.fst (hψ β hβ)).symm
    refine ⟨hx', fun hlt ↦ ?_⟩
    rw [iterBackwardControl_def, hx', hζ (β + 1) hlt]
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using (congrArg Prod.snd (hψ (β + 1) hlt)).symm

private lemma contDiffAt_iterBackwardState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x₀ : E → Fin n → ℝ} {z : E → ℤ → Fin m → ℝ} {k : ℤ} {p₀ : E} {B : ℕ}
    (hx₀ : ContDiffAt ℝ ⊤ x₀ p₀)
    (hz : ∀ β, β < B → ContDiffAt ℝ ⊤ (fun p ↦ z p (k - (β + 1 : ℤ))) p₀)
    (hψ : ∀ β, β < B → ContDiffAt ℝ ⊤ (ψ (k - (β + 1 : ℤ)))
      (iterBackwardState ψ (z p₀) k (x₀ p₀) β, z p₀ (k - (β + 1 : ℤ)))) :
    ∀ β ≤ B, ContDiffAt ℝ ⊤ (fun p ↦ iterBackwardState ψ (z p) k (x₀ p) β) p₀ ∧
      (β < B → ContDiffAt ℝ ⊤ (fun p ↦ iterBackwardControl ψ (z p) k (x₀ p) β) p₀) := by
  intro β hβ
  induction β with
  | zero =>
    refine ⟨hx₀, fun h0 ↦ ?_⟩
    have hcomp := (hψ 0 h0).comp p₀ (hx₀.prodMk (hz 0 h0))
    exact contDiffAt_snd.comp _ hcomp
  | succ β ih =>
    obtain ⟨ihx, _⟩ := ih (Nat.le_of_lt hβ)
    have hstep : ContDiffAt ℝ ⊤ (fun p ↦
        ψ (k - (β + 1 : ℤ)) (iterBackwardState ψ (z p) k (x₀ p) β, z p (k - (β + 1 : ℤ)))) p₀ :=
      (hψ β hβ).comp p₀ (ihx.prodMk (hz β hβ))
    have hx' : ContDiffAt ℝ ⊤ (fun p ↦ iterBackwardState ψ (z p) k (x₀ p) (β + 1)) p₀ :=
      contDiffAt_fst.comp _ hstep
    refine ⟨hx', fun hlt ↦ ?_⟩
    have hc : ContDiffAt ℝ ⊤ (fun p ↦
        ψ (k - ((β + 1 : ℕ) + 1 : ℤ))
          (iterBackwardState ψ (z p) k (x₀ p) (β + 1), z p (k - ((β + 1 : ℕ) + 1 : ℤ)))) p₀ := by
      have hψ' := hψ (β + 1) hlt
      have hz' := hz (β + 1) hlt
      push_cast at hψ' hz' ⊢
      exact hψ'.comp p₀ (hx'.prodMk hz')
    exact contDiffAt_snd.comp _ hc

private lemma contDiffAt_iterForwardState {n m : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {k : ℤ} {q₁ q₂ : ℕ} {p₀ : ShiftCoord n m q₁ q₂} {A : ℕ} (hAq : A ≤ q₂)
    (hf : ∀ α (hα : α < A), ContDiffAt ℝ ⊤ (f (k + (α : ℤ)))
      (iterForwardState f k p₀ α, p₀.2.2 ⟨α, by omega⟩)) :
    ∀ α ≤ A, ContDiffAt ℝ ⊤ (fun p : ShiftCoord n m q₁ q₂ ↦ iterForwardState f k p α) p₀ := by
  intro α hα
  induction α with
  | zero => exact contDiffAt_snd.fst.comp p₀ contDiffAt_id
  | succ α ih =>
    have ih' := ih (Nat.le_of_lt hα)
    have hlt : α < q₂ + 1 := by omega
    have hu : ContDiffAt ℝ ⊤ (fun p : ShiftCoord n m q₁ q₂ ↦ p.2.2 ⟨α, hlt⟩) p₀ :=
      (contDiffAt_apply ℝ (fun _ : Fin (q₂ + 1) ↦ Fin m → ℝ) ⟨α, hlt⟩ p₀.2.2).comp p₀
        (contDiffAt_snd.comp p₀ (contDiffAt_snd.comp p₀ contDiffAt_id))
    have heq : (fun p : ShiftCoord n m q₁ q₂ ↦ iterForwardState f k p (α + 1)) =
        fun p ↦ f (k + (α : ℤ)) (iterForwardState f k p α, p.2.2 ⟨α, hlt⟩) := by
      funext p
      exact iterForwardState_succ f k p hlt
    rw [heq]
    exact (hf α hα).comp p₀ (ih'.prodMk hu)

/-- Reconstruction of the state-input window `StateInputWindow n m q₁ q₂` from shift coordinates
`ShiftCoord n m q₁ q₂` via forward iteration of `f` and backward iteration of `ψ`. -/
def shiftCoordToStateInputWindow
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) (q₁ q₂ : ℕ) (p : ShiftCoord n m q₁ q₂) : StateInputWindow n m q₁ q₂ :=
  fun s ↦
    if hs1 : s.1 < q₁ then
      (iterBackwardState ψ (pastZetaSeq k p) k p.2.1 (q₁ - s.1),
        iterBackwardControl ψ (pastZetaSeq k p) k p.2.1 (q₁ - s.1 - 1))
    else if s.1 = q₁ then
      (p.2.1, p.2.2 0)
    else
      (iterForwardState f k p (s.1 - q₁), p.2.2 ⟨s.1 - q₁, by omega⟩)

theorem shiftCoordToStateInputWindow_def
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) (q₁ q₂ : ℕ) (p : ShiftCoord n m q₁ q₂) (s : Fin (q₁ + q₂ + 1)) :
    shiftCoordToStateInputWindow f ψ k q₁ q₂ p s =
      if s.1 < q₁ then
        (iterBackwardState ψ (pastZetaSeq k p) k p.2.1 (q₁ - s.1),
          iterBackwardControl ψ (pastZetaSeq k p) k p.2.1 (q₁ - s.1 - 1))
      else if s.1 = q₁ then
        (p.2.1, p.2.2 0)
      else
        (iterForwardState f k p (s.1 - q₁), p.2.2 ⟨s.1 - q₁, by omega⟩) := rfl

/-- Along any trajectory satisfying forward dynamics `f` and backward inverse `ψ`,
`shiftCoordToStateInputWindow` sends `trajJet` to `stateInputWindowTraj`. -/
theorem shiftCoordToStateInputWindow_trajJet
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {q₁ q₂ : ℕ} {k : ℤ}
    (hx : IsDiscreteTrajectory f x u)
    (hψ : ∀ β : ℕ, β < q₁ →
      (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ))) =
        ψ (k - (β + 1 : ℤ)) (x (k - (β : ℤ)), g (k - (β + 1 : ℤ))
          (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ))))) :
    shiftCoordToStateInputWindow f ψ k q₁ q₂
        (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k) =
      stateInputWindowTraj q₁ q₂ x u k := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u q₁ q₂ k
  refine funext fun s ↦ Prod.ext ?_ ?_
  · rw [shiftCoordToStateInputWindow_def, stateInputWindowTraj_apply]
    by_cases hs1 : s.1 < q₁
    · rw [ite_eq_left hs1]
      have hbw := iterBackwardState_eq_within (ζ := ζ) (ζ' := pastZetaSeq k p₀) hψ
        (fun β hβ ↦ by rw [pastZetaSeq_apply_sub k p₀ hβ]; rfl) (q₁ - s.1) (by omega)
      change (iterBackwardState ψ (pastZetaSeq k p₀) k p₀.2.1 (q₁ - s.1)) = _
      rw [trajJet_snd_fst, hbw.1]
      exact congrArg x (by omega)
    · by_cases hs2 : s.1 = q₁
      · rw [ite_eq_right hs1, ite_eq_left hs2]
        exact congrArg x (by omega)
      · rw [ite_eq_right hs1, ite_eq_right hs2]
        change iterForwardState f k p₀ (s.1 - q₁) = _
        rw [iterForwardState_trajJet hx q₁ q₂ k (s.1 - q₁) (by omega)]
        exact congrArg x (by omega)
  · rw [shiftCoordToStateInputWindow_def, stateInputWindowTraj_apply]
    by_cases hs1 : s.1 < q₁
    · rw [ite_eq_left hs1]
      have hbw := iterBackwardState_eq_within (ζ := ζ) (ζ' := pastZetaSeq k p₀) hψ
        (fun β hβ ↦ by rw [pastZetaSeq_apply_sub k p₀ hβ]; rfl) (q₁ - s.1 - 1) (by omega)
      change (iterBackwardControl ψ (pastZetaSeq k p₀) k p₀.2.1 (q₁ - s.1 - 1)) = _
      rw [trajJet_snd_fst, hbw.2 (by omega)]
      exact congrArg u (by omega)
    · by_cases hs2 : s.1 = q₁
      · rw [ite_eq_right hs1, ite_eq_left hs2]
        change p₀.2.2 0 = _
        simp only [p₀, trajJet_snd_snd, Fin.val_zero, CharP.cast_eq_zero, add_zero]
        exact congrArg u (by omega)
      · rw [ite_eq_right hs1, ite_eq_right hs2]
        change p₀.2.2 ⟨s.1 - q₁, by omega⟩ = _
        simp only [p₀, trajJet_snd_snd]
        exact congrArg u (by omega)

/-- Smoothness of `shiftCoordToStateInputWindow` at `trajJet` along `(x, u)`. -/
theorem contDiffAt_shiftCoordToStateInputWindow
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {q₁ q₂ : ℕ} {k : ℤ}
    (hx : IsDiscreteTrajectory f x u)
    (hψeq : ∀ β : ℕ, β < q₁ →
      (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ))) =
        ψ (k - (β + 1 : ℤ)) (x (k - (β : ℤ)), g (k - (β + 1 : ℤ))
          (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ)))))
    (hf : ∀ α : ℕ, α < q₂ → ContDiffAt ℝ ⊤ (f (k + (α : ℤ))) (x (k + (α : ℤ)), u (k + (α : ℤ))))
    (hψ : ∀ β : ℕ, β < q₁ → ContDiffAt ℝ ⊤ (ψ (k - (β + 1 : ℤ)))
      (x (k - (β : ℤ)), g (k - (β + 1 : ℤ)) (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ))))) :
    ContDiffAt ℝ ⊤ (shiftCoordToStateInputWindow f ψ k q₁ q₂)
      (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k) := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u q₁ q₂ k
  refine contDiffAt_pi.2 fun s ↦ ?_
  by_cases hs1 : s.1 < q₁
  · have hfun : (fun p ↦ shiftCoordToStateInputWindow f ψ k q₁ q₂ p s) =
        fun p ↦ (iterBackwardState ψ (pastZetaSeq k p) k p.2.1 (q₁ - s.1),
          iterBackwardControl ψ (pastZetaSeq k p) k p.2.1 (q₁ - s.1 - 1)) :=
      funext fun p ↦ by simp [shiftCoordToStateInputWindow_def, hs1]
    rw [hfun]
    have hx₀ : ContDiffAt ℝ ⊤ (fun p : ShiftCoord n m q₁ q₂ ↦ p.2.1) p₀ :=
      contDiffAt_snd.fst.comp p₀ contDiffAt_id
    have hz : ∀ β, β < q₁ → ContDiffAt ℝ ⊤
        (fun p : ShiftCoord n m q₁ q₂ ↦ pastZetaSeq k p (k - (β + 1 : ℤ))) p₀ := by
      intro β hβ
      have hzeq : (fun p : ShiftCoord n m q₁ q₂ ↦ pastZetaSeq k p (k - (β + 1 : ℤ))) =
          fun p ↦ p.1 ⟨β, hβ⟩ := funext fun p ↦ pastZetaSeq_apply_sub k p hβ
      rw [hzeq]
      exact (contDiffAt_apply ℝ (fun _ : Fin q₁ ↦ Fin m → ℝ) ⟨β, hβ⟩ p₀.1).comp p₀
        contDiffAt_fst
    have hbw_eq := iterBackwardState_eq_within (ζ := ζ) (ζ' := pastZetaSeq k p₀) hψeq
      (fun β hβ ↦ by rw [pastZetaSeq_apply_sub k p₀ hβ]; rfl)
    have hψ_at : ∀ β, β < q₁ → ContDiffAt ℝ ⊤ (ψ (k - (β + 1 : ℤ)))
        (iterBackwardState ψ (pastZetaSeq k p₀) k p₀.2.1 β,
          pastZetaSeq k p₀ (k - (β + 1 : ℤ))) := by
      intro β hβ
      rw [trajJet_snd_fst, (hbw_eq β (Nat.le_of_lt hβ)).1, pastZetaSeq_apply_sub k p₀ hβ]
      exact hψ β hβ
    have hcd := contDiffAt_iterBackwardState hx₀ hz hψ_at
    exact (hcd (q₁ - s.1) (by omega)).1.prodMk ((hcd (q₁ - s.1 - 1) (by omega)).2 (by omega))
  · by_cases hs2 : s.1 = q₁
    · have hfun : (fun p ↦ shiftCoordToStateInputWindow f ψ k q₁ q₂ p s) =
          fun p ↦ (p.2.1, p.2.2 0) :=
        funext fun p ↦ by simp [shiftCoordToStateInputWindow_def, hs2]
      rw [hfun]
      exact (contDiffAt_snd.fst.comp p₀ contDiffAt_id).prodMk
        ((contDiffAt_apply ℝ (fun _ : Fin (q₂ + 1) ↦ Fin m → ℝ) 0 p₀.2.2).comp p₀
          (contDiffAt_snd.comp p₀ (contDiffAt_snd.comp p₀ contDiffAt_id)))
    · have hfun : (fun p ↦ shiftCoordToStateInputWindow f ψ k q₁ q₂ p s) =
          fun p ↦ (iterForwardState f k p (s.1 - q₁), p.2.2 ⟨s.1 - q₁, by omega⟩) :=
        funext fun p ↦ by simp [shiftCoordToStateInputWindow_def, hs1, hs2]
      rw [hfun]
      have hf_at : ∀ α (hα : α < q₂), ContDiffAt ℝ ⊤ (f (k + (α : ℤ)))
          (iterForwardState f k p₀ α, p₀.2.2 ⟨α, by omega⟩) := by
        intro α hα
        rw [iterForwardState_trajJet hx q₁ q₂ k α (Nat.le_of_lt hα)]
        exact hf α hα
      have hxcd := contDiffAt_iterForwardState le_rfl hf_at (s.1 - q₁) (by omega)
      have hucd : ContDiffAt ℝ ⊤
          (fun p : ShiftCoord n m q₁ q₂ ↦ p.2.2 ⟨s.1 - q₁, by omega⟩) p₀ :=
        (contDiffAt_apply ℝ (fun _ : Fin (q₂ + 1) ↦ Fin m → ℝ) ⟨s.1 - q₁, by omega⟩
          p₀.2.2).comp p₀ (contDiffAt_snd.comp p₀ (contDiffAt_snd.comp p₀ contDiffAt_id))
      exact hxcd.prodMk hucd

/-- Local left-inverse identity `stateInputWindowToShiftCoord ∘ shiftCoordToStateInputWindow = id`
around `trajJet` along `(x, u)`. -/
theorem stateInputWindowToShiftCoord_shiftCoordToStateInputWindow_eventuallyEq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {q₁ q₂ : ℕ} {k : ℤ}
    (hψeq : ∀ β : ℕ, β < q₁ →
      (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ))) =
        ψ (k - (β + 1 : ℤ)) (x (k - (β : ℤ)), g (k - (β + 1 : ℤ))
          (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ)))))
    (hψ : ∀ β : ℕ, β < q₁ → ContDiffAt ℝ ⊤ (ψ (k - (β + 1 : ℤ)))
      (x (k - (β : ℤ)), g (k - (β + 1 : ℤ)) (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ)))))
    (hfg_inv : ∀ β : ℕ, β < q₁ → ∀ᶠ y in 𝓝 (x (k - (β : ℤ)), g (k - (β + 1 : ℤ))
      (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ)))),
      (f (k - (β + 1 : ℤ)) (ψ (k - (β + 1 : ℤ)) y),
        g (k - (β + 1 : ℤ)) (ψ (k - (β + 1 : ℤ)) y)) = y) :
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u q₁ q₂ k),
      stateInputWindowToShiftCoord g q₁ q₂ k
        (shiftCoordToStateInputWindow f ψ k q₁ q₂ p) = p := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u q₁ q₂ k
  have hx₀ : ContDiffAt ℝ ⊤ (fun p : ShiftCoord n m q₁ q₂ ↦ p.2.1) p₀ :=
    contDiffAt_snd.fst.comp p₀ contDiffAt_id
  have hz : ∀ β, β < q₁ → ContDiffAt ℝ ⊤
      (fun p : ShiftCoord n m q₁ q₂ ↦ pastZetaSeq k p (k - (β + 1 : ℤ))) p₀ := by
    intro β hβ
    have hzeq : (fun p : ShiftCoord n m q₁ q₂ ↦ pastZetaSeq k p (k - (β + 1 : ℤ))) =
        fun p ↦ p.1 ⟨β, hβ⟩ := funext fun p ↦ pastZetaSeq_apply_sub k p hβ
    rw [hzeq]
    exact (contDiffAt_apply ℝ (fun _ : Fin q₁ ↦ Fin m → ℝ) ⟨β, hβ⟩ p₀.1).comp p₀ contDiffAt_fst
  have hbw_eq := iterBackwardState_eq_within (ζ := ζ) (ζ' := pastZetaSeq k p₀) hψeq
    (fun β hβ ↦ by rw [pastZetaSeq_apply_sub k p₀ hβ]; rfl)
  have hψ_at : ∀ β, β < q₁ → ContDiffAt ℝ ⊤ (ψ (k - (β + 1 : ℤ)))
      (iterBackwardState ψ (pastZetaSeq k p₀) k p₀.2.1 β,
        pastZetaSeq k p₀ (k - (β + 1 : ℤ))) := by
    intro β hβ
    rw [trajJet_snd_fst, (hbw_eq β (Nat.le_of_lt hβ)).1, pastZetaSeq_apply_sub k p₀ hβ]
    exact hψ β hβ
  have hcd := contDiffAt_iterBackwardState hx₀ hz hψ_at
  have hev_all : ∀ᶠ p in 𝓝 p₀, ∀ β : ℕ, (hβ : β < q₁) →
      g (k - (β + 1 : ℤ))
        (ψ (k - (β + 1 : ℤ))
          (iterBackwardState ψ (pastZetaSeq k p) k p.2.1 β, p.1 ⟨β, hβ⟩)) = p.1 ⟨β, hβ⟩ := by
    have hfin : ∀ b : Fin q₁, ∀ᶠ p in 𝓝 p₀,
        g (k - (b.1 + 1 : ℤ))
          (ψ (k - (b.1 + 1 : ℤ))
            (iterBackwardState ψ (pastZetaSeq k p) k p.2.1 b.1, p.1 b)) = p.1 b := by
      intro b
      have harg_cont : ContinuousAt (fun p : ShiftCoord n m q₁ q₂ ↦
          (iterBackwardState ψ (pastZetaSeq k p) k p.2.1 b.1, p.1 b)) p₀ :=
        ((hcd b.1 (Nat.le_of_lt b.2)).1.continuousAt).prodMk
          (((continuous_apply b).comp continuous_fst).continuousAt)
      have harg_pt : (iterBackwardState ψ (pastZetaSeq k p₀) k p₀.2.1 b.1, p₀.1 b) =
          (x (k - (b.1 : ℤ)),
            g (k - (b.1 + 1 : ℤ)) (x (k - (b.1 + 1 : ℤ)), u (k - (b.1 + 1 : ℤ)))) := by
        rw [trajJet_snd_fst, (hbw_eq b.1 (Nat.le_of_lt b.2)).1]
        rfl
      have hev := harg_cont.eventually (harg_pt ▸ hfg_inv b.1 b.2)
      filter_upwards [hev] with p hp
      exact congrArg Prod.snd hp
    exact ((Filter.eventually_all_finset Finset.univ).2 fun b _ ↦ hfin b).mono
      fun p hp β hβ ↦ hp ⟨β, hβ⟩ (Finset.mem_univ _)
  filter_upwards [hev_all] with p hp
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · have hlt : q₁ - (b.1 + 1) < q₁ := by omega
    have hsub : q₁ - (q₁ - (b.1 + 1)) - 1 = b.1 := by omega
    have hb_eq : shiftCoordToStateInputWindow f ψ k q₁ q₂ p ⟨q₁ - (b.1 + 1), by omega⟩ =
        ψ (k - (b.1 + 1 : ℤ))
          (iterBackwardState ψ (pastZetaSeq k p) k p.2.1 b.1, p.1 b) := by
      rw [shiftCoordToStateInputWindow_def]
      simp only [hlt, ↓reduceIte]
      have h1 : iterBackwardState ψ (pastZetaSeq k p) k p.2.1 (q₁ - (q₁ - (b.1 + 1))) =
          (ψ (k - (b.1 + 1 : ℤ))
            (iterBackwardState ψ (pastZetaSeq k p) k p.2.1 b.1, p.1 b)).1 := by
        rw [show q₁ - (q₁ - (b.1 + 1)) = b.1 + 1 by omega, iterBackwardState_succ,
          pastZetaSeq_apply_sub k p b.2]
      have h2 : iterBackwardControl ψ (pastZetaSeq k p) k p.2.1 (q₁ - (q₁ - (b.1 + 1)) - 1) =
          (ψ (k - (b.1 + 1 : ℤ))
            (iterBackwardState ψ (pastZetaSeq k p) k p.2.1 b.1, p.1 b)).2 := by
        rw [hsub, iterBackwardControl_def, pastZetaSeq_apply_sub k p b.2]
      exact Prod.ext h1 h2
    rw [stateInputWindowToShiftCoord_def]
    dsimp only
    rw [hb_eq]
    exact hp b.1 b.2
  · rw [stateInputWindowToShiftCoord_def]
    dsimp only
    rw [shiftCoordToStateInputWindow_def]
    simp
  · rw [stateInputWindowToShiftCoord_def]
    dsimp only
    rw [shiftCoordToStateInputWindow_def]
    by_cases ha : a.1 = 0
    · obtain rfl : a = 0 := Fin.ext ha
      simp
    · have hnot1 : ¬ q₁ + a.1 < q₁ := by omega
      have hnot2 : q₁ + a.1 ≠ q₁ := by omega
      simp only [hnot1, ↓reduceIte, hnot2]
      exact congrArg p.2.2 (Fin.ext (by dsimp; omega))

/-- Flat output on shift coordinates induced by a two-sided trajectory-window flat output
`Φ : ℤ → StateInputWindow n m q₁ q₂ → (Fin m → ℝ)`. -/
def flatOutputOfXU
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    {q₁ q₂ : ℕ} (Φ : ℤ → StateInputWindow n m q₁ q₂ → (Fin m → ℝ)) :
    ℤ → ShiftCoord n m q₁ q₂ → (Fin m → ℝ) :=
  fun k p ↦ Φ k (shiftCoordToStateInputWindow f ψ k q₁ q₂ p)

theorem flatOutputOfXU_def
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    {q₁ q₂ : ℕ} (Φ : ℤ → StateInputWindow n m q₁ q₂ → (Fin m → ℝ))
    (k : ℤ) (p : ShiftCoord n m q₁ q₂) :
    flatOutputOfXU f ψ Φ k p = Φ k (shiftCoordToStateInputWindow f ψ k q₁ q₂ p) := rfl

/-- Along a trajectory `(x, u)`, `flatOutputTraj` of `flatOutputOfXU f ψ Φ` equals `Φ` evaluated
on `stateInputWindowTraj`. -/
theorem flatOutputTraj_flatOutputOfXU
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {q₁ q₂ : ℕ} (k : ℤ)
    (hx : IsDiscreteTrajectory f x u)
    (hψ : ∀ β : ℕ, β < q₁ →
      (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ))) =
        ψ (k - (β + 1 : ℤ)) (x (k - (β : ℤ)), g (k - (β + 1 : ℤ))
          (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ)))))
    (Φ : ℤ → StateInputWindow n m q₁ q₂ → (Fin m → ℝ)) :
    flatOutputTraj g x u (flatOutputOfXU f ψ Φ) k = Φ k (stateInputWindowTraj q₁ q₂ x u k) := by
  rw [flatOutputTraj_def, flatOutputOfXU_def, shiftCoordToStateInputWindow_trajJet hx hψ]

end TrajectoryWindows

/-! ### 2. Iterated backward shift operators `δ⁻ᵝ` and local forward-backward cancellation -/

section IterBackwardShift

variable {n m : ℕ}

/-- Iterated `β`-fold coordinate backward-shift map at time `k` from
`ShiftCoord n m (l₁ + β) (l₂ - β)` to `ShiftCoord n m l₁ l₂`. -/
def iterBackwardShiftCoord
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) (l₁ l₂ : ℕ) :
    (β : ℕ) → ShiftCoord n m (l₁ + β) (l₂ - β) → ShiftCoord n m l₁ l₂
  | 0, q => q
  | β + 1, q =>
      iterBackwardShiftCoord ψ (k - 1) l₁ l₂ β (backwardShiftCoord ψ k (l₁ + β) (l₂ - β) q)

@[simp, grind =]
theorem iterBackwardShiftCoord_zero
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) (l₁ l₂ : ℕ) (q : ShiftCoord n m l₁ l₂) :
    iterBackwardShiftCoord ψ k l₁ l₂ 0 q = q := rfl

theorem iterBackwardShiftCoord_succ
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) (l₁ l₂ β : ℕ) (q : ShiftCoord n m (l₁ + (β + 1)) (l₂ - (β + 1))) :
    iterBackwardShiftCoord ψ k l₁ l₂ (β + 1) q =
      iterBackwardShiftCoord ψ (k - 1) l₁ l₂ β (backwardShiftCoord ψ k (l₁ + β) (l₂ - β) q) :=
  rfl

private lemma backwardShiftCoord_cast {n m l₁ l₁' l₂ l₂' : ℕ}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) (h₁ : l₁ = l₁') (h₂ : l₂ = l₂') (q : ShiftCoord n m (l₁ + 1) (l₂ - 1)) :
    shiftCoordCast h₁ h₂ (backwardShiftCoord ψ k l₁ l₂ q) =
      backwardShiftCoord ψ k l₁' l₂'
        (shiftCoordCast (congrArg (· + 1) h₁) (congrArg (· - 1) h₂) q) := by
  subst h₁ h₂; rfl

/-- Re-indexing `iterBackwardShiftCoord` under equalities of target shift-window lengths. -/
theorem iterBackwardShiftCoord_cast {l₁ l₁' l₂ l₂' β : ℕ}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) (h₁ : l₁ = l₁') (h₂ : l₂ = l₂') (q : ShiftCoord n m (l₁ + β) (l₂ - β)) :
    shiftCoordCast h₁ h₂ (iterBackwardShiftCoord ψ k l₁ l₂ β q) =
      iterBackwardShiftCoord ψ k l₁' l₂' β
        (shiftCoordCast (congrArg (· + β) h₁) (congrArg (· - β) h₂) q) := by
  subst h₁ h₂; rfl

theorem iterBackwardShiftCoord_succ_right
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) (l₁ l₂ β : ℕ) (q : ShiftCoord n m (l₁ + (β + 1)) (l₂ - (β + 1))) :
    iterBackwardShiftCoord ψ k l₁ l₂ (β + 1) q =
      backwardShiftCoord ψ (k - (β : ℤ)) l₁ l₂
        (iterBackwardShiftCoord ψ k (l₁ + 1) (l₂ - 1) β
          (shiftCoordCast (by omega) (by omega) q)) := by
  induction β generalizing k l₁ l₂ with
  | zero => simp [iterBackwardShiftCoord_succ]
  | succ β ih =>
    have h₁' : l₁ + (β + 1) = l₁ + 1 + β := by omega
    have h₂' : l₂ - (β + 1) = l₂ - 1 - β := by omega
    have hcast := backwardShiftCoord_cast ψ k h₁' h₂' q
    rw [iterBackwardShiftCoord_succ,
      ih (k - 1) l₁ l₂ (backwardShiftCoord ψ k (l₁ + (β + 1)) (l₂ - (β + 1)) q),
      hcast, show (k - 1) - (β : ℤ) = k - ((β + 1 : ℕ) : ℤ) by push_cast; ring]
    rfl

/-- Iterated `β`-fold backward-shift operator `δ⁻ᵝ` acting on time-dependent functions of shift
coordinates. -/
def iterBackwardShiftOp {E : Type*}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (β : ℕ) {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    ℤ → ShiftCoord n m (l₁ + β) (l₂ - β) → E :=
  fun k q ↦ h (k - (β : ℤ)) (iterBackwardShiftCoord ψ k l₁ l₂ β q)

theorem iterBackwardShiftOp_def {E : Type*}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (β : ℕ) {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    iterBackwardShiftOp ψ β h =
      fun k q ↦ h (k - (β : ℤ)) (iterBackwardShiftCoord ψ k l₁ l₂ β q) := rfl

theorem iterBackwardShiftOp_apply {E : Type*}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (β : ℕ) {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E)
    (k : ℤ) (q : ShiftCoord n m (l₁ + β) (l₂ - β)) :
    iterBackwardShiftOp ψ β h k q = h (k - (β : ℤ)) (iterBackwardShiftCoord ψ k l₁ l₂ β q) := rfl

@[simp, grind =]
theorem iterBackwardShiftOp_zero {E : Type*}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    iterBackwardShiftOp ψ 0 h = h := by
  ext k q
  simp [iterBackwardShiftOp_apply]

/-- Along any trajectory satisfying `(x (t - 1), u (t - 1)) = ψ (t - 1) (x t, ζ (t - 1))`,
`iterBackwardShiftCoord` backs `trajJet` up by `β` steps. -/
theorem iterBackwardShiftCoord_trajJet
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hψ : ∀ t : ℤ, (x (t - 1), u (t - 1)) = ψ (t - 1) (x t, ζ (t - 1)))
    (l₁ l₂ β : ℕ) (k : ℤ) :
    iterBackwardShiftCoord ψ k l₁ l₂ β (trajJet ζ x u (l₁ + β) (l₂ - β) k) =
      trajJet ζ x u l₁ l₂ (k - (β : ℤ)) := by
  induction β generalizing k with
  | zero => simp
  | succ β ih =>
    have hstep := trajJet_pred_eq_backwardShiftCoord hψ (l₁ + β) (l₂ - β) k
    rw [iterBackwardShiftCoord_succ]
    change iterBackwardShiftCoord ψ (k - 1) l₁ l₂ β
      (backwardShiftCoord ψ k (l₁ + β) (l₂ - β)
        (trajJet ζ x u ((l₁ + β) + 1) ((l₂ - β) - 1) k)) =
      trajJet ζ x u l₁ l₂ (k - ((β + 1 : ℕ) : ℤ))
    rw [← hstep, ih (k - 1), show (k - 1) - (β : ℤ) = k - ((β + 1 : ℕ) : ℤ) by push_cast; ring]

/-- Evaluating `iterBackwardShiftOp ψ β h` on `trajJet` at `k` equals `h` on `trajJet` at
`k - β`. -/
theorem iterBackwardShiftOp_trajJet {E : Type*}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hψ : ∀ t : ℤ, (x (t - 1), u (t - 1)) = ψ (t - 1) (x t, ζ (t - 1)))
    (β : ℕ) {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ) :
    iterBackwardShiftOp ψ β h k (trajJet ζ x u (l₁ + β) (l₂ - β) k) =
      h (k - (β : ℤ)) (trajJet ζ x u l₁ l₂ (k - (β : ℤ))) := by
  rw [iterBackwardShiftOp_apply, iterBackwardShiftCoord_trajJet hψ]

/-- Smoothness of `backwardShiftCoord ψ k l₁ l₂` at `q` from smoothness of `ψ (k - 1)`. -/
theorem contDiffAt_backwardShiftCoord
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {k : ℤ} {l₁ l₂ : ℕ} {q : ShiftCoord n m (l₁ + 1) (l₂ - 1)}
    (hψ : ContDiffAt ℝ ⊤ (ψ (k - 1)) (q.2.1, q.1 0)) :
    ContDiffAt ℝ ⊤ (backwardShiftCoord ψ k l₁ l₂) q := by
  have hL : ContDiffAt ℝ ⊤ (fun q : ShiftCoord n m (l₁ + 1) (l₂ - 1) ↦ (q.2.1, q.1 0)) q :=
    (contDiffAt_snd.fst.comp q contDiffAt_id).prodMk
      ((contDiffAt_apply ℝ (fun _ : Fin (l₁ + 1) ↦ Fin m → ℝ) 0 q.1).comp q contDiffAt_fst)
  have hcomp : ContDiffAt ℝ ⊤ (fun q ↦ ψ (k - 1) (q.2.1, q.1 0)) q := hψ.fun_comp q hL
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun b ↦ ?_)
    (ContDiffAt.prodMk (contDiffAt_fst.comp q hcomp) (contDiffAt_pi.2 fun a ↦ ?_))
  · simpa [backwardShiftCoord_def] using
      (contDiffAt_apply ℝ (fun _ : Fin (l₁ + 1) ↦ Fin m → ℝ) b.succ q.1).fun_comp q contDiffAt_fst
  · by_cases ha : a.1 = 0
    · simpa [backwardShiftCoord_def, ha] using contDiffAt_snd.fun_comp q hcomp
    · simpa [backwardShiftCoord_def, ha] using
        (contDiffAt_apply ℝ (fun _ : Fin ((l₂ - 1) + 1) ↦ Fin m → ℝ)
          ⟨a.1 - 1, by omega⟩ q.2.2).fun_comp q
          (contDiffAt_snd.fun_comp q (contDiffAt_snd.fun_comp q contDiffAt_id))

/-- Smoothness of `iterBackwardShiftCoord ψ k l₁ l₂ β` along a trajectory `trajJet`. -/
theorem contDiffAt_iterBackwardShiftCoord
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hψeq : ∀ t : ℤ, (x (t - 1), u (t - 1)) = ψ (t - 1) (x t, ζ (t - 1)))
    {k : ℤ} {l₁ l₂ : ℕ} (β : ℕ)
    (hψ : ∀ (j : ℕ), j < β →
      ContDiffAt ℝ ⊤ (ψ (k - (j : ℤ) - 1)) (x (k - (j : ℤ)), ζ (k - (j : ℤ) - 1))) :
    ContDiffAt ℝ ⊤ (iterBackwardShiftCoord ψ k l₁ l₂ β)
      (trajJet ζ x u (l₁ + β) (l₂ - β) k) := by
  induction β generalizing k with
  | zero => exact contDiffAt_id
  | succ β ih =>
    have h0 : ContDiffAt ℝ ⊤ (backwardShiftCoord ψ k (l₁ + β) (l₂ - β))
        (trajJet ζ x u (l₁ + (β + 1)) (l₂ - (β + 1)) k) :=
      contDiffAt_backwardShiftCoord (by simpa using hψ 0 (Nat.zero_lt_succ β))
    have hstep := trajJet_pred_eq_backwardShiftCoord hψeq (l₁ + β) (l₂ - β) k
    have h1 : ContDiffAt ℝ ⊤ (iterBackwardShiftCoord ψ (k - 1) l₁ l₂ β)
        (backwardShiftCoord ψ k (l₁ + β) (l₂ - β)
          (trajJet ζ x u (l₁ + (β + 1)) (l₂ - (β + 1)) k)) := by
      change ContDiffAt ℝ ⊤ (iterBackwardShiftCoord ψ (k - 1) l₁ l₂ β)
        (backwardShiftCoord ψ k (l₁ + β) (l₂ - β)
          (trajJet ζ x u ((l₁ + β) + 1) ((l₂ - β) - 1) k))
      rw [← hstep]
      refine ih (fun j hj ↦ ?_)
      have hψj := hψ (j + 1) (Nat.succ_lt_succ hj)
      simpa [show (k - 1) - (j : ℤ) = k - ((j + 1 : ℕ) : ℤ) by push_cast; ring] using hψj
    exact h1.comp _ h0

private lemma truncateShift_forwardShiftCoord {n m l₁ l₁' l₂ l₂' : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (k : ℤ) (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂')
    (p : ShiftCoord n m (l₁' - 1) (l₂' + 1)) :
    truncateShift h₁ h₂ (forwardShiftCoord f g k l₁' l₂' p) =
      forwardShiftCoord f g k l₁ l₂
        (truncateShift (Nat.sub_le_sub_right h₁ 1) (Nat.add_le_add_right h₂ 1) p) := by
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · by_cases hb : b.1 = 0
    · simp [truncateShift_def, forwardShiftCoord_def, hb]
    · simp [truncateShift_def, forwardShiftCoord_def, hb]
  · simp [truncateShift_def, forwardShiftCoord_def]
  · simp [truncateShift_def, forwardShiftCoord_def]

private lemma truncateShift_iterForwardShiftCoord {n m l₁ l₁' l₂ l₂' : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (k : ℤ) (α : ℕ) (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂')
    (p : ShiftCoord n m (l₁' - α) (l₂' + α)) :
    truncateShift h₁ h₂ (iterForwardShiftCoord f g k l₁' l₂' α p) =
      iterForwardShiftCoord f g k l₁ l₂ α
        (truncateShift (Nat.sub_le_sub_right h₁ α) (Nat.add_le_add_right h₂ α) p) := by
  induction α generalizing k l₁ l₁' l₂ l₂' with
  | zero => simp [truncateShift_def]
  | succ α ih =>
    rw [iterForwardShiftCoord_succ, iterForwardShiftCoord_succ, ih (k + 1) h₁ h₂]
    have htr := truncateShift_forwardShiftCoord f g k
      (Nat.sub_le_sub_right h₁ α) (Nat.add_le_add_right h₂ α) p
    simpa [Nat.sub_sub] using congrArg (iterForwardShiftCoord f g (k + 1) l₁ l₂ α) htr

private lemma backwardShiftCoord_truncate_forwardShiftCoord_eventuallyEq {n m : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    (l₁ l₂ l₂' : ℕ) (hl₂ : l₂ - 1 ≤ l₂') (k : ℤ)
    {p₀ : ShiftCoord n m l₁ (l₂' + 1)}
    (hinv : ∀ᶠ q in 𝓝 (p₀.2.1, p₀.2.2 0), ψ k (f k q, g k q) = q) :
    ∀ᶠ p in 𝓝 p₀,
      backwardShiftCoord ψ (k + 1) l₁ l₂
        (truncateShift le_rfl hl₂ (forwardShiftCoord f g k (l₁ + 1) l₂' p)) =
      truncateShift le_rfl (by omega : l₂ ≤ l₂' + 1) p := by
  have hcont : Continuous (fun p : ShiftCoord n m l₁ (l₂' + 1) ↦ (p.2.1, p.2.2 0)) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))
  filter_upwards [hcont.continuousAt.eventually hinv] with p hp
  have hp1 : (ψ k (f k (p.2.1, p.2.2 0), g k (p.2.1, p.2.2 0))).1 = p.2.1 :=
    congrArg Prod.fst hp
  have hp2 : (ψ k (f k (p.2.1, p.2.2 0), g k (p.2.1, p.2.2 0))).2 = p.2.2 0 :=
    congrArg Prod.snd hp
  have hf0 : (truncateShift le_rfl hl₂ (forwardShiftCoord f g k (l₁ + 1) l₂' p)).1 0 =
      g k (p.2.1, p.2.2 0) := by
    simp [truncateShift_def, forwardShiftCoord_def]
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · simp [backwardShiftCoord_def, truncateShift_def, forwardShiftCoord_def]
  · rw [backwardShiftCoord_snd_fst, truncateShift_apply_snd_fst, forwardShiftCoord_snd_fst, hf0]
    simpa [add_sub_cancel_right] using hp1
  · by_cases ha : a.1 = 0
    · obtain rfl : a = 0 := Fin.ext ha
      rw [backwardShiftCoord_snd_snd_zero, truncateShift_apply_snd_fst,
        forwardShiftCoord_snd_fst, hf0]
      simpa [add_sub_cancel_right] using hp2
    · simp only [backwardShiftCoord_def, ha, ↓reduceDIte, truncateShift_apply_snd_snd,
        forwardShiftCoord_snd_snd]
      exact congrArg p.2.2 (Fin.ext (by dsimp; omega))

private lemma onePair_cancel_eventuallyEq {n m : ℕ}
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u)
    (hfg : IsSystemExtensionAlong f g x u)
    (hinv : ∀ t : ℤ, ∀ᶠ q in 𝓝 (x t, u t), ψ t (f t q, g t q) = q)
    {q₁ q₂ b' l₁ l₂ a' : ℕ} (h₁ : q₁ + (b' + 1) ≤ l₁) (h₂ : q₂ - b' - 1 ≤ l₂) (k : ℤ) :
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u (l₁ - (a' + 1)) (l₂ + (a' + 1)) k),
      backwardShiftCoord ψ (k + (a' + 1 : ℤ)) (q₁ + b') (q₂ - b')
        (truncateShift h₁ h₂ (iterForwardShiftCoord f g k l₁ l₂ (a' + 1) p)) =
      truncateShift (Nat.sub_le_sub_right h₁ 1) (by omega : q₂ - b' ≤ l₂ + 1)
        (iterForwardShiftCoord f g k (l₁ - 1) (l₂ + 1) a'
          (shiftCoordCast (Nat.sub_right_comm l₁ 1 a').symm (by omega) p)) := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  let p₀ := trajJet ζ x u (l₁ - (a' + 1)) (l₂ + (a' + 1)) k
  let F : ShiftCoord n m (l₁ - (a' + 1)) (l₂ + (a' + 1)) →
      ShiftCoord n m (q₁ + b') ((q₂ - b' - 1) + 1) :=
    fun p ↦ truncateShift (Nat.sub_le_sub_right h₁ 1) (Nat.add_le_add_right h₂ 1)
      (iterForwardShiftCoord f g k (l₁ - 1) (l₂ + 1) a'
        (shiftCoordCast (Nat.sub_right_comm l₁ 1 a').symm (by omega) p))
  have hF_pt : F p₀ = trajJet ζ x u (q₁ + b') ((q₂ - b' - 1) + 1) (k + (a' : ℤ)) := by
    dsimp only [F, p₀]
    change truncateShift (Nat.sub_le_sub_right h₁ 1) (Nat.add_le_add_right h₂ 1)
      (iterForwardShiftCoord f g k (l₁ - 1) (l₂ + 1) a'
        (trajJet ζ x u ((l₁ - 1) - a') ((l₂ + 1) + a') k)) = _
    rw [iterForwardShiftCoord_trajJet hx (fun _ ↦ rfl), truncateShift_trajJet]
    rfl
  have hF_cont : ContinuousAt F p₀ := by
    have hiter : ContDiffAt ℝ ⊤ (iterForwardShiftCoord f g k (l₁ - 1) (l₂ + 1) a')
        (shiftCoordCast (Nat.sub_right_comm l₁ 1 a').symm (by omega) p₀) := by
      rw [show shiftCoordCast (Nat.sub_right_comm l₁ 1 a').symm (by omega) p₀ =
          trajJet ζ x u ((l₁ - 1) - a') ((l₂ + 1) + a') k from rfl]
      refine contDiffAt_iterForwardShiftCoord a' (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [iterForwardState_trajJet hx ((l₁ - 1) - a') ((l₂ + 1) + a') k s (by omega),
          trajJet_snd_snd]
        exact (hfg (k + s)).1
      · rw [iterForwardState_trajJet hx ((l₁ - 1) - a') ((l₂ + 1) + a') k s (by omega),
          trajJet_snd_snd]
        exact (hfg (k + s)).2.1
    exact (((truncateShift _ _).contDiff.contDiffAt.comp _ hiter).comp p₀
      (shiftCoordCast _ _).contDiff.contDiffAt).continuousAt
  have hcancel := backwardShiftCoord_truncate_forwardShiftCoord_eventuallyEq
    (f := f) (g := g) (ψ := ψ) (q₁ + b') (q₂ - b') (q₂ - b' - 1) le_rfl (k + (a' : ℤ))
    (p₀ := trajJet ζ x u (q₁ + b') ((q₂ - b' - 1) + 1) (k + (a' : ℤ)))
    (by simpa using hinv (k + (a' : ℤ)))
  have hev := hF_cont.eventually (hF_pt ▸ hcancel)
  filter_upwards [hev] with p hp
  have hleft : backwardShiftCoord ψ (k + (a' + 1 : ℤ)) (q₁ + b') (q₂ - b')
      (truncateShift h₁ h₂ (iterForwardShiftCoord f g k l₁ l₂ (a' + 1) p)) =
      backwardShiftCoord ψ ((k + (a' : ℤ)) + 1) (q₁ + b') (q₂ - b')
        (truncateShift le_rfl le_rfl
          (forwardShiftCoord f g (k + (a' : ℤ)) (q₁ + b' + 1) (q₂ - b' - 1) (F p))) := by
    rw [iterForwardShiftCoord_succ_right, truncateShift_forwardShiftCoord f g (k + (a' : ℤ)) h₁ h₂,
      add_assoc (k : ℤ)]
    exact congrArg (backwardShiftCoord ψ (k + ((a' : ℤ) + 1)) (q₁ + b') (q₂ - b'))
      (congrArg (forwardShiftCoord f g (k + (a' : ℤ)) (q₁ + b' + 1) (q₂ - b' - 1)) rfl)
  rw [hleft, hp]
  rfl

private lemma iterBackwardShiftCoord_truncateShift_congr {n m : ℕ}
    (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (k : ℤ) (q₁ q₂ l₁ l₂ : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h₁₁ : q₁ + d₁ ≤ l₁) (h₂₁ : q₂ - d₁ ≤ l₂)
    (h₁₂ : q₁ + d₂ ≤ l₁) (h₂₂ : q₂ - d₂ ≤ l₂) (p : ShiftCoord n m l₁ l₂) :
    iterBackwardShiftCoord ψ k q₁ q₂ d₁ (truncateShift h₁₁ h₂₁ p) =
      iterBackwardShiftCoord ψ k q₁ q₂ d₂ (truncateShift h₁₂ h₂₂ p) := by
  subst hd; rfl

private lemma iterForwardShiftCoord_truncateShift_congr {n m : ℕ}
    (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (k : ℤ) (q₁ q₂ l₁ l₂ : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h₁₁ : q₁ - d₁ ≤ l₁) (h₂₁ : q₂ + d₁ ≤ l₂)
    (h₁₂ : q₁ - d₂ ≤ l₁) (h₂₂ : q₂ + d₂ ≤ l₂) (p : ShiftCoord n m l₁ l₂) :
    iterForwardShiftCoord f g k q₁ q₂ d₁ (truncateShift h₁₁ h₂₁ p) =
      iterForwardShiftCoord f g k q₁ q₂ d₂ (truncateShift h₁₂ h₂₂ p) := by
  subst hd; rfl

private lemma truncateShift_shiftCoordCast {n m l₁ l₁' l₁'' l₂ l₂' l₂'' : ℕ}
    (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂') (h₁' : l₁'' = l₁') (h₂' : l₂'' = l₂')
    (p : ShiftCoord n m l₁'' l₂'') :
    truncateShift h₁ h₂ (shiftCoordCast h₁' h₂' p) =
      truncateShift (h₁'.symm ▸ h₁) (h₂'.symm ▸ h₂) p := by
  subst h₁' h₂'; rfl

/-- Local cancellation between `a` forward shifts and `b` backward shifts around `trajJet`:
reduces to `b - a` backward shifts when `a ≤ b` and to `a - b` forward shifts when `b ≤ a`. -/
theorem iterBackwardShiftCoord_iterForwardShiftCoord_eventuallyEq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (hfg : IsSystemExtensionAlong f g x u)
    (hinv : ∀ t : ℤ, ∀ᶠ q in 𝓝 (x t, u t), ψ t (f t q, g t q) = q)
    {q₁ q₂ l₁ l₂ : ℕ} (a b : ℕ) (h₁ : q₁ + b ≤ l₁) (h₂ : q₂ ≤ l₂) (k : ℤ) :
    ∀ᶠ p in 𝓝 (trajJet (fun t ↦ g t (x t, u t)) x u (l₁ - a) (l₂ + a) k),
      iterBackwardShiftCoord ψ (k + (a : ℤ)) q₁ q₂ b
        (truncateShift h₁ (Nat.le_trans (Nat.sub_le q₂ b) h₂)
          (iterForwardShiftCoord f g k l₁ l₂ a p)) =
      if hab : a ≤ b then
        iterBackwardShiftCoord ψ k q₁ q₂ (b - a)
          (truncateShift (by omega : q₁ + (b - a) ≤ l₁ - a)
            (by omega : q₂ - (b - a) ≤ l₂ + a) p)
      else
        iterForwardShiftCoord f g k q₁ q₂ (a - b)
          (truncateShift (by omega : q₁ - (a - b) ≤ l₁ - a)
            (by omega : q₂ + (a - b) ≤ l₂ + a) p) := by
  let ζ : ℤ → Fin m → ℝ := fun t ↦ g t (x t, u t)
  induction a generalizing b l₁ l₂ with
  | zero =>
    filter_upwards with p
    rw [dite_eq_left (Nat.zero_le b)]
    simp
  | succ a ih =>
    cases b with
    | zero =>
      filter_upwards with p
      have hnot : ¬ a + 1 ≤ 0 := Nat.not_succ_le_zero a
      rw [dite_eq_right hnot, iterBackwardShiftCoord_zero]
      exact truncateShift_iterForwardShiftCoord f g k (a + 1) h₁ h₂ p
    | succ b =>
      have hone := onePair_cancel_eventuallyEq (f := f) (g := g) (ψ := ψ) hx hfg hinv
        (q₁ := q₁) (q₂ := q₂) (b' := b) (l₁ := l₁) (l₂ := l₂) (a' := a) h₁
        (Nat.le_trans (Nat.sub_le q₂ (b + 1)) h₂) k
      have ih' := ih (b := b) (l₁ := l₁ - 1) (l₂ := l₂ + 1) (by omega) (by omega)
      have hcast_cont : ContinuousAt
          (shiftCoordCast (n := n) (m := m) (Nat.sub_right_comm l₁ 1 a).symm
            (by omega : l₂ + (a + 1) = (l₂ + 1) + a))
          (trajJet ζ x u (l₁ - (a + 1)) (l₂ + (a + 1)) k) :=
        (shiftCoordCast _ _).continuous.continuousAt
      have hev_ih := hcast_cont.eventually (by
        change ∀ᶠ q in 𝓝 (trajJet ζ x u (l₁ - 1 - a) (l₂ + 1 + a) k), _
        exact ih')
      filter_upwards [hone, hev_ih] with p hp1 hp2
      rw [show k + ((a + 1 : ℕ) : ℤ) = k + (a : ℤ) + 1 by push_cast; ring,
        iterBackwardShiftCoord_succ, show k + (a : ℤ) + 1 - 1 = k + (a : ℤ) by ring]
      have htr_eq : backwardShiftCoord ψ (k + (a : ℤ) + 1) (q₁ + b) (q₂ - b)
          (truncateShift h₁ (Nat.le_trans (Nat.sub_le q₂ (b + 1)) h₂)
            (iterForwardShiftCoord f g k l₁ l₂ (a + 1) p)) =
          truncateShift (by omega : q₁ + b ≤ l₁ - 1)
            (Nat.le_trans (Nat.sub_le q₂ b) (by omega : q₂ ≤ l₂ + 1))
            (iterForwardShiftCoord f g k (l₁ - 1) (l₂ + 1) a
              (shiftCoordCast (Nat.sub_right_comm l₁ 1 a).symm (by omega) p)) := by
        simpa [add_assoc] using hp1
      rw [htr_eq, hp2]
      by_cases hab : a ≤ b
      · have hab1 : a + 1 ≤ b + 1 := Nat.succ_le_succ hab
        rw [dite_eq_left hab, dite_eq_left hab1, truncateShift_shiftCoordCast]
        simpa only [Nat.succ_sub_succ_eq_sub] using
          iterBackwardShiftCoord_truncateShift_congr ψ k q₁ q₂ (l₁ - (a + 1)) (l₂ + (a + 1))
            (by omega : b - a = (b + 1) - (a + 1)) _ _ _ _ p
      · have hab1 : ¬ a + 1 ≤ b + 1 := fun h ↦ hab (Nat.le_of_succ_le_succ h)
        rw [dite_eq_right hab, dite_eq_right hab1, truncateShift_shiftCoordCast]
        simpa only [Nat.succ_sub_succ_eq_sub] using
          iterForwardShiftCoord_truncateShift_congr f g k q₁ q₂ (l₁ - (a + 1)) (l₂ + (a + 1))
            (by omega : a - b = (a + 1) - (b + 1)) _ _ _ _ p

end IterBackwardShift

end Papers.arxiv_2210_09247

end
