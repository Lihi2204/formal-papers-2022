module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer,
   Christian Ebenbauer, "Robust Differential Dynamic Programming", arXiv:2205.12632,
   https://arxiv.org/abs/2205.12632. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Data.Fintype.BigOperators

/-!
# Robust DDP: Generalized Plant, Minimax Dynamic Programming, and Conic Multiplier Relaxations

This module formalizes the problem statement and setup of *Robust Differential Dynamic Programming*
(`arXiv:2205.12632`, Sections 2 and 3):

1. **Generalized plant and well-posedness**: `admissibleUncertainties`, `IsInterconnectionPair`,
   `IsWellPosed`, and `solvedDisturbance`.
2. **Closed-loop rollout, minimax cost, and Bellman recursion**: `closedLoopState`,
   `closedLoopCost`, `tailCost`, `EReal`-valued `policyValue`, `optimalValue`, and `bellmanQValue`,
   with causality, time-shift, non-`⊥`, and dynamic programming optimality theorems.
3. **Quadratic approximations, affine feedback, and multiplier cone**: `QIdx`, `augStateVec`,
   `augQVec`, `quadVApprox`, `quadQApprox`, `affineGainMatrix`, `affinePolicy`,
   `conicMultiplierCone`, and `IsMultiplierRelaxation`.

All results hold under standard Lean axioms. In `EReal`, `optimalValue` can hit `⊥` when stage or
terminal costs are unbounded below in the control input, so `optimalValue_ne_bot` assumes global
lower bounds on `f₀` and `V_T`, and `optimalValue_eq_iInf_policyValue` assumes non-`⊥` values.
-/

@[expose] public section

namespace Papers.arxiv_2205_12632

noncomputable section

open Matrix
open scoped BigOperators

/-! ## Part 1: Generalized Plant, Uncertainty Set, and Well-Posedness -/

section WellPosedness

variable {X U W Z : Type*}

/-- Admissible uncertainty set `\overline{Δ} = {Δ : (Z → ℝ) → (W → ℝ) | ∀ z, Δ z ∈ C z}`. -/
def admissibleUncertainties (C : (Z → ℝ) → Set (W → ℝ)) : Set ((Z → ℝ) → (W → ℝ)) :=
  {Δ | ∀ z, Δ z ∈ C z}

/-- Definitional expansion of `admissibleUncertainties`. -/
theorem admissibleUncertainties_def (C : (Z → ℝ) → Set (W → ℝ)) :
    admissibleUncertainties C = {Δ | ∀ z, Δ z ∈ C z} := rfl

/-- Membership characterization for `admissibleUncertainties`. -/
@[simp, grind =] theorem mem_admissibleUncertainties_iff
    (C : (Z → ℝ) → Set (W → ℝ)) (Δ : (Z → ℝ) → (W → ℝ)) :
    Δ ∈ admissibleUncertainties C ↔ ∀ z, Δ z ∈ C z := Iff.rfl

/-- The zero policy belongs to `admissibleUncertainties C` when `0 ∈ C z` for all `z`. -/
theorem zero_mem_admissibleUncertainties {C : (Z → ℝ) → Set (W → ℝ)}
    (hC0 : ∀ z, (0 : W → ℝ) ∈ C z) : (0 : (Z → ℝ) → (W → ℝ)) ∈ admissibleUncertainties C :=
  fun z ↦ hC0 z

/-- Under `∀ z, 0 ∈ C z`, `admissibleUncertainties C` is nonempty. -/
theorem nonempty_admissibleUncertainties {C : (Z → ℝ) → Set (W → ℝ)}
    (hC0 : ∀ z, (0 : W → ℝ) ∈ C z) : (admissibleUncertainties C).Nonempty :=
  ⟨0, zero_mem_admissibleUncertainties hC0⟩

section Interconnection

variable (g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ))

/-- Feedback interconnection relation `z = g x u w` and `w = Δ z` for `p = (w, z)`. -/
def IsInterconnectionPair (x : X → ℝ) (u : U → ℝ) (Δ : (Z → ℝ) → (W → ℝ))
    (p : (W → ℝ) × (Z → ℝ)) : Prop := p.2 = g x u p.1 ∧ p.1 = Δ p.2

/-- Definitional expansion of `IsInterconnectionPair`. -/
theorem isInterconnectionPair_def (x : X → ℝ) (u : U → ℝ) (Δ : (Z → ℝ) → (W → ℝ))
    (p : (W → ℝ) × (Z → ℝ)) :
    IsInterconnectionPair g x u Δ p ↔ p.2 = g x u p.1 ∧ p.1 = Δ p.2 := Iff.rfl

/-- Pointwise characterization of `IsInterconnectionPair`. -/
@[simp, grind =] theorem isInterconnectionPair_iff
    (x : X → ℝ) (u : U → ℝ) (Δ : (Z → ℝ) → (W → ℝ)) (p : (W → ℝ) × (Z → ℝ)) :
    IsInterconnectionPair g x u Δ p ↔ p.2 = g x u p.1 ∧ p.1 = Δ p.2 := Iff.rfl

/-- Well-posedness of `(g, C)`: unique `(w, z)` solving `z = g x u w` and `w = Δ z`. -/
def IsWellPosed (C : (Z → ℝ) → Set (W → ℝ)) : Prop :=
  ∀ (x : X → ℝ) (u : U → ℝ) (Δ : (Z → ℝ) → (W → ℝ)),
    Δ ∈ admissibleUncertainties C → ∃! p : (W → ℝ) × (Z → ℝ), IsInterconnectionPair g x u Δ p

/-- Definitional expansion of `IsWellPosed`. -/
theorem isWellPosed_def (C : (Z → ℝ) → Set (W → ℝ)) :
    IsWellPosed g C ↔ ∀ (x : X → ℝ) (u : U → ℝ) (Δ : (Z → ℝ) → (W → ℝ)),
      Δ ∈ admissibleUncertainties C →
        ∃! p : (W → ℝ) × (Z → ℝ), p.2 = g x u p.1 ∧ p.1 = Δ p.2 := Iff.rfl

/-- Well-posedness of `(g, C)` is equivalent to existence and uniqueness of `w = Δ (g x u w)`. -/
theorem isWellPosed_iff_existsUnique_disturbance (C : (Z → ℝ) → Set (W → ℝ)) :
    IsWellPosed g C ↔ ∀ (x : X → ℝ) (u : U → ℝ) (Δ : (Z → ℝ) → (W → ℝ)),
      Δ ∈ admissibleUncertainties C → ∃! w : W → ℝ, w = Δ (g x u w) := by
  refine forall₄_congr fun x u Δ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨w, z⟩, ⟨hz, hw⟩, huniq⟩
    exact ⟨w, by simpa [← hz] using hw, fun w' hw' ↦ congrArg Prod.fst (huniq (_, _) ⟨rfl, hw'⟩)⟩
  · rintro ⟨w, hw, huniq⟩
    refine ⟨(w, g x u w), ⟨rfl, hw⟩, fun ⟨w', z'⟩ ⟨hz', hw'⟩ ↦ ?_⟩
    have hw_eq : w' = w := huniq w' (by simpa [← hz'] using hw')
    exact Prod.ext hw_eq (hz'.trans (congrArg (g x u) hw_eq))

/-- The unique disturbance `w : W → ℝ` solving `z = g x u w`, `w = Δ.1 z`. -/
def solvedDisturbance (C : (Z → ℝ) → Set (W → ℝ)) (hwp : IsWellPosed g C)
    (x : X → ℝ) (u : U → ℝ) (Δ : admissibleUncertainties C) : W → ℝ :=
  (hwp x u Δ.1 Δ.2).exists.choose.1

end Interconnection

section SolvedDisturbanceAPI

variable {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {C : (Z → ℝ) → Set (W → ℝ)}
  (hwp : IsWellPosed g C)

/-- Fixed-point equation `w = Δ.1 (g x u w)` satisfied by `solvedDisturbance`. -/
theorem solvedDisturbance_eq (x : X → ℝ) (u : U → ℝ) (Δ : admissibleUncertainties C) :
    solvedDisturbance g C hwp x u Δ = Δ.1 (g x u (solvedDisturbance g C hwp x u Δ)) := by
  have hspec := (hwp x u Δ.1 Δ.2).exists.choose_spec
  change (hwp x u Δ.1 Δ.2).exists.choose.1 = Δ.1 (g x u (hwp x u Δ.1 Δ.2).exists.choose.1)
  rw [← hspec.1]; exact hspec.2

/-- The disturbance produced by `solvedDisturbance` lies in `C (g x u w)`. -/
theorem solvedDisturbance_mem (x : X → ℝ) (u : U → ℝ) (Δ : admissibleUncertainties C) :
    solvedDisturbance g C hwp x u Δ ∈ C (g x u (solvedDisturbance g C hwp x u Δ)) := by
  have hmem := Δ.2 (g x u (solvedDisturbance g C hwp x u Δ))
  rwa [← solvedDisturbance_eq hwp x u Δ] at hmem

/-- Uniqueness of `solvedDisturbance` as the solution of `w = Δ.1 (g x u w)`. -/
theorem solvedDisturbance_unique (x : X → ℝ) (u : U → ℝ) (Δ : admissibleUncertainties C)
    {w : W → ℝ} (hw : w = Δ.1 (g x u w)) : solvedDisturbance g C hwp x u Δ = w := by
  have huniq : (hwp x u Δ.1 Δ.2).exists.choose = (w, g x u w) :=
    (hwp x u Δ.1 Δ.2).unique (hwp x u Δ.1 Δ.2).exists.choose_spec ⟨rfl, hw⟩
  exact congrArg Prod.fst huniq

/-- For `Δ.1 = 0`, the unique solved disturbance is `0`. -/
theorem solvedDisturbance_zero (x : X → ℝ) (u : U → ℝ) (Δ : admissibleUncertainties C)
    (hΔ : Δ.1 = 0) : solvedDisturbance g C hwp x u Δ = 0 :=
  solvedDisturbance_unique hwp x u Δ (by simp [hΔ])

/-- Congruence of `solvedDisturbance` with respect to equality of underlying uncertainty maps. -/
theorem solvedDisturbance_congr_uncertainty (x : X → ℝ) (u : U → ℝ)
    {Δ₁ Δ₂ : admissibleUncertainties C} (hΔ : Δ₁.1 = Δ₂.1) :
    solvedDisturbance g C hwp x u Δ₁ = solvedDisturbance g C hwp x u Δ₂ :=
  solvedDisturbance_unique hwp x u Δ₁ (by rw [hΔ]; exact solvedDisturbance_eq hwp x u Δ₂)

end SolvedDisturbanceAPI

end WellPosedness

/-! ## Part 2: Closed-Loop Rollout, Minimax Cost, and Bellman Recursion -/

section MinimaxControl

section DefsAndBasic

variable {X U W Z : Type*} (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
  (g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ))
  (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (V_T : (X → ℝ) → ℝ) (C : (Z → ℝ) → Set (W → ℝ))
  (hwp : IsWellPosed g C) (π : ℕ → (X → ℝ) → (U → ℝ)) (Δ : ℕ → admissibleUncertainties C)

/-- Closed-loop state trajectory `x_t` from `x₀` under policy `π` and disturbances `Δ`. -/
def closedLoopState (x₀ : X → ℝ) : ℕ → (X → ℝ)
  | 0 => x₀
  | t + 1 =>
    let x := closedLoopState x₀ t
    f x (π t x) (solvedDisturbance g C hwp x (π t x) (Δ t))

/-- Initial state of `closedLoopState` at `t = 0`. -/
@[simp, grind =] theorem closedLoopState_zero (x₀ : X → ℝ) :
    closedLoopState f g C hwp π Δ x₀ 0 = x₀ := rfl

/-- One-step transition of `closedLoopState` at `t + 1`. -/
@[simp, grind =] theorem closedLoopState_succ (x₀ : X → ℝ) (t : ℕ) :
    closedLoopState f g C hwp π Δ x₀ (t + 1) =
      f (closedLoopState f g C hwp π Δ x₀ t) (π t (closedLoopState f g C hwp π Δ x₀ t))
        (solvedDisturbance g C hwp (closedLoopState f g C hwp π Δ x₀ t)
          (π t (closedLoopState f g C hwp π Δ x₀ t)) (Δ t)) := rfl

/-- Time-shift property of `closedLoopState`. -/
theorem closedLoopState_add (x₀ : X → ℝ) (m n : ℕ) :
    closedLoopState f g C hwp π Δ x₀ (m + n) =
      closedLoopState f g C hwp (fun k ↦ π (m + k)) (fun k ↦ Δ (m + k))
        (closedLoopState f g C hwp π Δ x₀ m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, closedLoopState_succ, closedLoopState_succ, ih]

/-- Finite-horizon closed-loop cost `∑ t = 0..T-1, f₀ (x_t, π_t(x_t)) + V_T(x_T)`. -/
def closedLoopCost (T : ℕ) (x₀ : X → ℝ) : ℝ :=
  (∑ t ∈ Finset.range T,
      f₀ (closedLoopState f g C hwp π Δ x₀ t) (π t (closedLoopState f g C hwp π Δ x₀ t))) +
    V_T (closedLoopState f g C hwp π Δ x₀ T)

/-- Definitional expansion of `closedLoopCost`. -/
theorem closedLoopCost_def (T : ℕ) (x₀ : X → ℝ) :
    closedLoopCost f g f₀ V_T C hwp π Δ T x₀ =
      (∑ t ∈ Finset.range T,
          f₀ (closedLoopState f g C hwp π Δ x₀ t) (π t (closedLoopState f g C hwp π Δ x₀ t))) +
        V_T (closedLoopState f g C hwp π Δ x₀ T) := rfl

/-- Zero-horizon evaluation of `closedLoopCost`. -/
@[simp, grind =] theorem closedLoopCost_zero (x₀ : X → ℝ) :
    closedLoopCost f g f₀ V_T C hwp π Δ 0 x₀ = V_T x₀ := by simp [closedLoopCost]

/-- One-step peeling of `closedLoopCost` at horizon `T + 1`. -/
theorem closedLoopCost_succ (T : ℕ) (x₀ : X → ℝ) :
    closedLoopCost f g f₀ V_T C hwp π Δ (T + 1) x₀ =
      f₀ x₀ (π 0 x₀) +
        closedLoopCost f g f₀ V_T C hwp (fun k ↦ π (k + 1)) (fun k ↦ Δ (k + 1)) T
          (f x₀ (π 0 x₀) (solvedDisturbance g C hwp x₀ (π 0 x₀) (Δ 0))) := by
  have hπ : (fun k ↦ π (1 + k)) = fun k ↦ π (k + 1) := funext fun k ↦ by rw [Nat.add_comm]
  have hΔ : (fun k ↦ Δ (1 + k)) = fun k ↦ Δ (k + 1) := funext fun k ↦ by rw [Nat.add_comm]
  have hshift : ∀ k : ℕ, closedLoopState f g C hwp π Δ x₀ (k + 1) =
      closedLoopState f g C hwp (fun j ↦ π (j + 1)) (fun j ↦ Δ (j + 1))
        (f x₀ (π 0 x₀) (solvedDisturbance g C hwp x₀ (π 0 x₀) (Δ 0))) k := by
    intro k
    simpa [Nat.add_comm, hπ, hΔ, closedLoopState_succ] using
      closedLoopState_add f g C hwp π Δ x₀ 1 k
  rw [closedLoopCost_def, closedLoopCost_def, Finset.sum_range_succ', hshift T,
    Finset.sum_congr rfl fun t _ ↦ by rw [hshift t], closedLoopState_zero]
  ring

/-- Cost-to-go along `π` and `Δ` starting at step `t` with `N` remaining steps from `x`. -/
def tailCost : ℕ → ℕ → (X → ℝ) → ℝ
  | _, 0, x => V_T x
  | t, N + 1, x =>
    f₀ x (π t x) + tailCost (t + 1) N (f x (π t x) (solvedDisturbance g C hwp x (π t x) (Δ t)))

/-- Terminal evaluation (`N = 0`) of `tailCost`. -/
@[simp, grind =] theorem tailCost_zero (t : ℕ) (x : X → ℝ) :
    tailCost f g f₀ V_T C hwp π Δ t 0 x = V_T x := rfl

/-- One-step recursion (`N + 1`) of `tailCost`. -/
@[simp, grind =] theorem tailCost_succ (t N : ℕ) (x : X → ℝ) :
    tailCost f g f₀ V_T C hwp π Δ t (N + 1) x =
      f₀ x (π t x) + tailCost f g f₀ V_T C hwp π Δ (t + 1) N
        (f x (π t x) (solvedDisturbance g C hwp x (π t x) (Δ t))) := rfl

/-- Shifted-horizon identity equating `tailCost ... t N x` to `closedLoopCost`. -/
theorem tailCost_eq_closedLoopCost_shift (t N : ℕ) (x : X → ℝ) :
    tailCost f g f₀ V_T C hwp π Δ t N x =
      closedLoopCost f g f₀ V_T C hwp (fun k ↦ π (t + k)) (fun k ↦ Δ (t + k)) N x := by
  induction N generalizing t x with
  | zero => simp
  | succ N ih =>
    rw [tailCost_succ, closedLoopCost_succ, ih (t + 1)]; simp [Nat.add_assoc, Nat.add_comm 1]

/-- Starting at `t = 0` with `N = T`, `tailCost` recovers `closedLoopCost`. -/
theorem tailCost_zero_eq_closedLoopCost (T : ℕ) (x₀ : X → ℝ) :
    tailCost f g f₀ V_T C hwp π Δ 0 T x₀ = closedLoopCost f g f₀ V_T C hwp π Δ T x₀ := by
  simpa using tailCost_eq_closedLoopCost_shift f g f₀ V_T C hwp π Δ 0 T x₀

/-- `EReal`-valued policy value function `V_{t, π}(x)` for `N = T - t` remaining steps. -/
def policyValue : ℕ → ℕ → (X → ℝ) → EReal
  | _, 0, x => (V_T x : EReal)
  | t, N + 1, x =>
    (f₀ x (π t x) : EReal) +
      ⨆ δ : admissibleUncertainties C,
        policyValue (t + 1) N (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ))

/-- Terminal evaluation (`N = 0`) of `policyValue`. -/
@[simp, grind =] theorem policyValue_zero (t : ℕ) (x : X → ℝ) :
    policyValue f g f₀ V_T C hwp π t 0 x = (V_T x : EReal) := rfl

/-- One-step backward recursion (`N + 1`) of `policyValue`. -/
@[simp, grind =] theorem policyValue_succ (t N : ℕ) (x : X → ℝ) :
    policyValue f g f₀ V_T C hwp π t (N + 1) x =
      (f₀ x (π t x) : EReal) +
        ⨆ δ : admissibleUncertainties C,
          policyValue f g f₀ V_T C hwp π (t + 1) N
            (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ)) := rfl

/-- `EReal`-valued optimal value function `V_t(x)` for `N = T - t` remaining steps. -/
def optimalValue : ℕ → (X → ℝ) → EReal
  | 0, x => (V_T x : EReal)
  | N + 1, x =>
    ⨅ u : U → ℝ, (f₀ x u : EReal) +
      ⨆ δ : admissibleUncertainties C, optimalValue N (f x u (solvedDisturbance g C hwp x u δ))

/-- Terminal evaluation (`N = 0`) of `optimalValue`. -/
@[simp, grind =] theorem optimalValue_zero (x : X → ℝ) :
    optimalValue f g f₀ V_T C hwp 0 x = (V_T x : EReal) := rfl

/-- One-step Bellman recursion (`N + 1`) of `optimalValue`. -/
@[simp, grind =] theorem optimalValue_succ (N : ℕ) (x : X → ℝ) :
    optimalValue f g f₀ V_T C hwp (N + 1) x =
      ⨅ u : U → ℝ, (f₀ x u : EReal) +
        ⨆ δ : admissibleUncertainties C,
          optimalValue f g f₀ V_T C hwp N (f x u (solvedDisturbance g C hwp x u δ)) := rfl

/-- Exact Bellman `Q`-function `Q_t(x, u, w) = f₀(x, u) + V_{t+1}(f(x, u, w))`. -/
def bellmanQValue (N : ℕ) (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) : EReal :=
  (f₀ x u : EReal) + optimalValue f g f₀ V_T C hwp N (f x u w)

/-- Definitional expansion of `bellmanQValue`. -/
theorem bellmanQValue_def (N : ℕ) (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    bellmanQValue f g f₀ V_T C hwp N x u w =
      (f₀ x u : EReal) + optimalValue f g f₀ V_T C hwp N (f x u w) := rfl

/-- Weak Bellman optimality: `optimalValue ... N x ≤ policyValue ... π t N x`. -/
theorem optimalValue_le_policyValue (t N : ℕ) (x : X → ℝ) :
    optimalValue f g f₀ V_T C hwp N x ≤ policyValue f g f₀ V_T C hwp π t N x := by
  induction N generalizing t x with
  | zero => rfl
  | succ N ih =>
    rw [optimalValue_succ, policyValue_succ]
    refine iInf_le_of_le (π t x) ?_; gcongr with δ; exact ih (t + 1) _

end DefsAndBasic

section ERealHelpers

private def addRealOrderIso (a : ℝ) : EReal ≃o EReal where
  toFun y := (a : EReal) + y
  invFun y := ((-a : ℝ) : EReal) + y
  left_inv y := by
    change ((-a : ℝ) : EReal) + ((a : EReal) + y) = y
    rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  right_inv y := by
    change (a : EReal) + (((-a : ℝ) : EReal) + y) = y
    rw [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_right h (a : EReal)⟩
    change (a : EReal) + x ≤ (a : EReal) + y at h
    have h' := add_le_add_right h ((-a : ℝ) : EReal)
    change ((-a : ℝ) : EReal) + ((a : EReal) + x) ≤ ((-a : ℝ) : EReal) + ((a : EReal) + y) at h'
    rwa [← add_assoc, ← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
      zero_add, zero_add] at h'

private lemma coe_real_add_iSup {ι : Type*} (a : ℝ) (g : ι → EReal) :
    (a : EReal) + ⨆ i, g i = ⨆ i, ((a : EReal) + g i) := (addRealOrderIso a).map_iSup g

private lemma le_coe_of_forall_pos_le_add {a : EReal} {v : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((v + ε : ℝ) : EReal)) : a ≤ (v : EReal) := by
  induction a with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))
  | top => exact absurd (h 1 one_pos) (not_le_of_gt (EReal.coe_lt_top _))

end ERealHelpers

section Theorems

variable {X U W Z : Type*}
  {f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)} {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)}
  {f₀ : (X → ℝ) → (U → ℝ) → ℝ} {V_T : (X → ℝ) → ℝ} {C : (Z → ℝ) → Set (W → ℝ)}
  (hwp : IsWellPosed g C)

/-- Bellman recursion expressed in terms of `bellmanQValue`. -/
theorem optimalValue_succ_eq_iInf_iSup_bellmanQValue (N : ℕ) (x : X → ℝ) :
    optimalValue f g f₀ V_T C hwp (N + 1) x =
      ⨅ u : U → ℝ, ⨆ δ : admissibleUncertainties C,
        bellmanQValue f g f₀ V_T C hwp N x u (solvedDisturbance g C hwp x u δ) := by
  rw [optimalValue_succ]; refine iInf_congr fun u ↦ ?_; rw [coe_real_add_iSup]; rfl

/-- Strict causality of `closedLoopState`: dependence only on `π k` and `(Δ k).1` for `k < t`. -/
theorem closedLoopState_congr {π₁ π₂ : ℕ → (X → ℝ) → (U → ℝ)}
    {Δ₁ Δ₂ : ℕ → admissibleUncertainties C} (x₀ : X → ℝ) {t : ℕ}
    (hπ : ∀ k < t, π₁ k = π₂ k) (hΔ : ∀ k < t, (Δ₁ k).1 = (Δ₂ k).1) :
    closedLoopState f g C hwp π₁ Δ₁ x₀ t = closedLoopState f g C hwp π₂ Δ₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hxt := ih (fun k hk ↦ hπ k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hΔ k (Nat.lt_succ_of_lt hk))
    rw [closedLoopState_succ, closedLoopState_succ, hxt, hπ t (Nat.lt_succ_self t),
      solvedDisturbance_congr_uncertainty hwp _ _ (hΔ t (Nat.lt_succ_self t))]

/-- Window causality of `tailCost`: dependence only on `π k` and `(Δ k).1` for `t ≤ k < t + N`. -/
theorem tailCost_congr {π₁ π₂ : ℕ → (X → ℝ) → (U → ℝ)}
    {Δ₁ Δ₂ : ℕ → admissibleUncertainties C} {t N : ℕ} (x : X → ℝ)
    (hπ : ∀ k, t ≤ k → k < t + N → π₁ k = π₂ k)
    (hΔ : ∀ k, t ≤ k → k < t + N → (Δ₁ k).1 = (Δ₂ k).1) :
    tailCost f g f₀ V_T C hwp π₁ Δ₁ t N x = tailCost f g f₀ V_T C hwp π₂ Δ₂ t N x := by
  induction N generalizing t x with
  | zero => rfl
  | succ N ih =>
    have ht_lt : t < t + (N + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos N)
    rw [tailCost_succ, tailCost_succ, hπ t le_rfl ht_lt,
      solvedDisturbance_congr_uncertainty hwp x (π₂ t x) (hΔ t le_rfl ht_lt)]
    congr 1
    exact ih _ (fun k hk1 _ ↦ hπ k (Nat.le_of_succ_le hk1) (by omega))
      (fun k hk1 _ ↦ hΔ k (Nat.le_of_succ_le hk1) (by omega))

/-- Window causality of `policyValue`: dependence only on `π k` for `t ≤ k < t + N`. -/
theorem policyValue_congr {π₁ π₂ : ℕ → (X → ℝ) → (U → ℝ)} {t N : ℕ} (x : X → ℝ)
    (hπ : ∀ k, t ≤ k → k < t + N → π₁ k = π₂ k) :
    policyValue f g f₀ V_T C hwp π₁ t N x = policyValue f g f₀ V_T C hwp π₂ t N x := by
  induction N generalizing t x with
  | zero => rfl
  | succ N ih =>
    have ht_lt : t < t + (N + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos N)
    rw [policyValue_succ, policyValue_succ, hπ t le_rfl ht_lt]
    congr 2; ext δ; exact ih _ (fun k hk1 _ ↦ hπ k (Nat.le_of_succ_le hk1) (by omega))

/-- Under `∀ z, 0 ∈ C z`, `policyValue` is never `⊥`. -/
theorem policyValue_ne_bot (hC0 : ∀ z, (0 : W → ℝ) ∈ C z)
    (π : ℕ → (X → ℝ) → (U → ℝ)) (t N : ℕ) (x : X → ℝ) :
    policyValue f g f₀ V_T C hwp π t N x ≠ ⊥ := by
  let δ₀ : admissibleUncertainties C := ⟨0, zero_mem_admissibleUncertainties hC0⟩
  induction N generalizing t x with
  | zero => exact EReal.coe_ne_bot _
  | succ N ih =>
    rw [policyValue_succ, EReal.add_ne_bot_iff]
    refine ⟨EReal.coe_ne_bot _, ne_bot_of_le_ne_bot
      (ih (t + 1) (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ₀))) ?_⟩
    exact le_iSup (fun δ ↦ policyValue f g f₀ V_T C hwp π (t + 1) N
      (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ))) δ₀

/-- Explicit `EReal` lower bound on `optimalValue` from `0 ∈ C z` and lower bounds `c₀, cV`. -/
theorem optimalValue_ge_of_lowerBounds (hC0 : ∀ z, (0 : W → ℝ) ∈ C z)
    {c₀ cV : ℝ} (hf₀ : ∀ x u, c₀ ≤ f₀ x u) (hV : ∀ x, cV ≤ V_T x) (N : ℕ) (x : X → ℝ) :
    (((N : ℝ) * c₀ + cV : ℝ) : EReal) ≤ optimalValue f g f₀ V_T C hwp N x := by
  let δ₀ : admissibleUncertainties C := ⟨0, zero_mem_admissibleUncertainties hC0⟩
  induction N generalizing x with
  | zero => simpa [optimalValue_zero] using EReal.coe_le_coe_iff.mpr (hV x)
  | succ N ih =>
    rw [optimalValue_succ]; refine le_iInf fun u ↦ ?_
    refine le_trans ?_ (add_le_add (EReal.coe_le_coe_iff.mpr (hf₀ x u)) (le_iSup_of_le δ₀ (ih _)))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; push_cast; linarith

/-- Under `∀ z, 0 ∈ C z` and global lower bounds on `f₀` and `V_T`, `optimalValue` is never `⊥`. -/
theorem optimalValue_ne_bot (hC0 : ∀ z, (0 : W → ℝ) ∈ C z)
    (hf₀ : ∃ c₀ : ℝ, ∀ x u, c₀ ≤ f₀ x u) (hV : ∃ cV : ℝ, ∀ x, cV ≤ V_T x)
    (N : ℕ) (x : X → ℝ) : optimalValue f g f₀ V_T C hwp N x ≠ ⊥ := by
  obtain ⟨c₀, hc₀⟩ := hf₀; obtain ⟨cV, hcV⟩ := hV
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
    (optimalValue_ge_of_lowerBounds hwp hC0 hc₀ hcV N x)

/-- Under `∀ z, 0 ∈ C z`, `policyValue` equals the `⨆` over uncertainty sequences of `tailCost`. -/
theorem policyValue_eq_iSup_tailCost (hC0 : ∀ z, (0 : W → ℝ) ∈ C z)
    (π : ℕ → (X → ℝ) → (U → ℝ)) (t N : ℕ) (x : X → ℝ) :
    policyValue f g f₀ V_T C hwp π t N x =
      ⨆ Δ : ℕ → admissibleUncertainties C, (tailCost f g f₀ V_T C hwp π Δ t N x : EReal) := by
  let δ₀ : admissibleUncertainties C := ⟨0, zero_mem_admissibleUncertainties hC0⟩
  induction N generalizing t x with
  | zero =>
    exact le_antisymm
      (le_iSup (fun _ : ℕ → admissibleUncertainties C ↦ (V_T x : EReal)) (fun _ ↦ δ₀))
      (iSup_le fun _ ↦ le_rfl)
  | succ N ih =>
    rw [policyValue_succ, coe_real_add_iSup]
    have hstep :
        (⨆ δ : admissibleUncertainties C, (f₀ x (π t x) : EReal) +
            policyValue f g f₀ V_T C hwp π (t + 1) N
              (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ))) =
          ⨆ δ : admissibleUncertainties C, ⨆ Δ' : ℕ → admissibleUncertainties C,
            ((f₀ x (π t x) + tailCost f g f₀ V_T C hwp π Δ' (t + 1) N
              (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ)) : ℝ) : EReal) := by
      refine iSup_congr fun δ ↦ ?_
      rw [ih (t + 1), coe_real_add_iSup]
      exact iSup_congr fun Δ' ↦ (EReal.coe_add _ _).symm
    rw [hstep]; refine le_antisymm (iSup₂_le fun δ Δ' ↦ ?_) (iSup_le fun Δ ↦ ?_)
    · let Δ : ℕ → admissibleUncertainties C := fun k ↦ if k = t then δ else Δ' k
      refine le_iSup_of_le Δ ?_
      have hΔt : Δ t = δ := by simp [Δ]
      have htail :
          tailCost f g f₀ V_T C hwp π Δ' (t + 1) N
              (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ)) =
            tailCost f g f₀ V_T C hwp π Δ (t + 1) N
              (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ)) :=
        tailCost_congr hwp _ (fun _ _ _ ↦ rfl) fun k _ _ ↦ by
          have hne : k ≠ t := by omega
          exact congrArg Subtype.val (ite_eq_right_iff.mpr fun h ↦ absurd h hne).symm
      rw [tailCost_succ, hΔt, htail]
    · rw [tailCost_succ]; exact le_iSup_of_le (Δ t) (le_iSup_of_le Δ le_rfl)

/-- Weak minimax bound: `optimalValue ... T x₀ ≤ ⨆ Δ, (closedLoopCost ... π Δ T x₀ : EReal)`. -/
theorem optimalValue_le_iSup_closedLoopCost (hC0 : ∀ z, (0 : W → ℝ) ∈ C z)
    (π : ℕ → (X → ℝ) → (U → ℝ)) (T : ℕ) (x₀ : X → ℝ) :
    optimalValue f g f₀ V_T C hwp T x₀ ≤
      ⨆ Δ : ℕ → admissibleUncertainties C,
        (closedLoopCost f g f₀ V_T C hwp π Δ T x₀ : EReal) := by
  have heq : policyValue f g f₀ V_T C hwp π 0 T x₀ =
      ⨆ Δ : ℕ → admissibleUncertainties C, (closedLoopCost f g f₀ V_T C hwp π Δ T x₀ : EReal) := by
    rw [policyValue_eq_iSup_tailCost hwp hC0]
    exact iSup_congr fun Δ ↦ congrArg Real.toEReal (tailCost_zero_eq_closedLoopCost ..)
  rw [← heq]; exact optimalValue_le_policyValue f g f₀ V_T C hwp π 0 T x₀

private lemma exists_policy_le_optimalValue_add
    (N : ℕ) (hbot : ∀ k ≤ N, ∀ y, optimalValue f g f₀ V_T C hwp k y ≠ ⊥)
    (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : ℕ → (X → ℝ) → (U → ℝ), ∀ x : X → ℝ,
      policyValue f g f₀ V_T C hwp π t N x ≤ optimalValue f g f₀ V_T C hwp N x + (ε : EReal) := by
  induction N generalizing t ε with
  | zero =>
    refine ⟨fun _ _ _ ↦ 0, fun x ↦ ?_⟩
    rw [policyValue_zero, optimalValue_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  | succ N ih =>
    obtain ⟨π_tail, hπ_tail⟩ :=
      ih (fun k hk y ↦ hbot k (Nat.le_succ_of_le hk) y) (t + 1) (half_pos hε)
    have hstep_u : ∀ x : X → ℝ, ∃ u : U → ℝ,
        ((f₀ x u : EReal) + ⨆ δ : admissibleUncertainties C,
            optimalValue f g f₀ V_T C hwp N (f x u (solvedDisturbance g C hwp x u δ))) ≤
          optimalValue f g f₀ V_T C hwp (N + 1) x + ((ε / 2 : ℝ) : EReal) := by
      intro x
      by_cases htop : optimalValue f g f₀ V_T C hwp (N + 1) x = ⊤
      · exact ⟨0, by rw [htop, EReal.top_add_coe]; exact le_top⟩
      · let v : ℝ := (optimalValue f g f₀ V_T C hwp (N + 1) x).toReal
        have hv : (v : EReal) = optimalValue f g f₀ V_T C hwp (N + 1) x :=
          EReal.coe_toReal htop (hbot (N + 1) le_rfl x)
        have hlt : optimalValue f g f₀ V_T C hwp (N + 1) x < ((v + ε / 2 : ℝ) : EReal) := by
          rw [← hv, EReal.coe_lt_coe_iff]; linarith [half_pos hε]
        rw [optimalValue_succ, iInf_lt_iff] at hlt
        obtain ⟨u, hu⟩ := hlt
        exact ⟨u, le_trans hu.le (by rw [← hv, EReal.coe_add])⟩
    choose uChoice huChoice using hstep_u
    let π : ℕ → (X → ℝ) → (U → ℝ) := fun k ↦ if k = t then uChoice else π_tail k
    refine ⟨π, fun x ↦ ?_⟩
    have hπt : π t = uChoice := by simp [π]
    have htail_eq :
        (fun δ : admissibleUncertainties C ↦ policyValue f g f₀ V_T C hwp π (t + 1) N
            (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ))) =
        fun δ : admissibleUncertainties C ↦ policyValue f g f₀ V_T C hwp π_tail (t + 1) N
            (f x (uChoice x) (solvedDisturbance g C hwp x (uChoice x) δ)) := by
      funext δ; rw [hπt]
      exact policyValue_congr hwp _ fun k hk _ ↦ by
        have hne : k ≠ t := by omega
        dsimp [π]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [policyValue_succ, htail_eq, hπt]
    have hsup :
        ⨆ δ : admissibleUncertainties C, policyValue f g f₀ V_T C hwp π_tail (t + 1) N
              (f x (uChoice x) (solvedDisturbance g C hwp x (uChoice x) δ)) ≤
          (⨆ δ : admissibleUncertainties C, optimalValue f g f₀ V_T C hwp N
                (f x (uChoice x) (solvedDisturbance g C hwp x (uChoice x) δ))) +
            ((ε / 2 : ℝ) : EReal) := by
      refine le_trans (iSup_mono fun δ ↦ hπ_tail _) ?_
      simp_rw [add_comm _ ((ε / 2 : ℝ) : EReal)]; rw [← coe_real_add_iSup, add_comm]
    have hadd := add_le_add_right hsup (f₀ x (uChoice x) : EReal)
    rw [← add_assoc] at hadd
    refine le_trans hadd (le_trans (add_le_add_left (huChoice x) ((ε / 2 : ℝ) : EReal)) ?_)
    rw [add_assoc, ← EReal.coe_add, add_halves]

/-- Dynamic programming optimality equivalence: when `optimalValue ... k y ≠ ⊥` for all `k ≤ N`,
`optimalValue ... N x = ⨅ π, policyValue ... π t N x`. -/
theorem optimalValue_eq_iInf_policyValue {N : ℕ}
    (hbot : ∀ k ≤ N, ∀ y, optimalValue f g f₀ V_T C hwp k y ≠ ⊥) (t : ℕ) (x : X → ℝ) :
    optimalValue f g f₀ V_T C hwp N x =
      ⨅ π : ℕ → (X → ℝ) → (U → ℝ), policyValue f g f₀ V_T C hwp π t N x := by
  refine le_antisymm (le_iInf fun π ↦ optimalValue_le_policyValue f g f₀ V_T C hwp π t N x) ?_
  by_cases htop : optimalValue f g f₀ V_T C hwp N x = ⊤
  · rw [htop]; exact le_top
  · let v : ℝ := (optimalValue f g f₀ V_T C hwp N x).toReal
    have hv : (v : EReal) = optimalValue f g f₀ V_T C hwp N x :=
      EReal.coe_toReal htop (hbot N le_rfl x)
    rw [← hv]; refine le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨π, hπ⟩ := exists_policy_le_optimalValue_add hwp N hbot t hε
    exact iInf_le_of_le π (by simpa [hv, EReal.coe_add] using hπ x)

/-- Minimax closed-loop equivalence for the finite-horizon problem under `∀ z, 0 ∈ C z` and global
lower bounds on `f₀` and `V_T`. -/
theorem optimalValue_zero_eq_iInf_iSup_closedLoopCost (hC0 : ∀ z, (0 : W → ℝ) ∈ C z)
    (hf₀ : ∃ c₀ : ℝ, ∀ x u, c₀ ≤ f₀ x u) (hV : ∃ cV : ℝ, ∀ x, cV ≤ V_T x)
    (T : ℕ) (x₀ : X → ℝ) :
    optimalValue f g f₀ V_T C hwp T x₀ =
      ⨅ π : ℕ → (X → ℝ) → (U → ℝ), ⨆ Δ : ℕ → admissibleUncertainties C,
        (closedLoopCost f g f₀ V_T C hwp π Δ T x₀ : EReal) := by
  rw [optimalValue_eq_iInf_policyValue hwp
    (fun k _ y ↦ optimalValue_ne_bot hwp hC0 hf₀ hV k y) 0 x₀]
  refine iInf_congr fun π ↦ ?_
  rw [policyValue_eq_iSup_tailCost hwp hC0]
  exact iSup_congr fun Δ ↦ congrArg Real.toEReal (tailCost_zero_eq_closedLoopCost ..)

/-- A feedback policy `π` satisfies the exact Bellman optimality equation on horizon `T`
(`main.tex:173-180`). -/
def IsBellmanOptimalPolicy (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (V_T : (X → ℝ) → ℝ) (C : (Z → ℝ) → Set (W → ℝ))
    (hwp : IsWellPosed g C) (T : ℕ) (π : ℕ → (X → ℝ) → (U → ℝ)) : Prop :=
  ∀ t < T, ∀ x : X → ℝ,
    (⨆ δ : admissibleUncertainties C,
      bellmanQValue f g f₀ V_T C hwp (T - (t + 1)) x (π t x)
        (solvedDisturbance g C hwp x (π t x) δ)) =
    optimalValue f g f₀ V_T C hwp (T - t) x

/-- Definitional expansion of `IsBellmanOptimalPolicy`. -/
theorem isBellmanOptimalPolicy_def (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (V_T : (X → ℝ) → ℝ) (C : (Z → ℝ) → Set (W → ℝ))
    (hwp : IsWellPosed g C) (T : ℕ) (π : ℕ → (X → ℝ) → (U → ℝ)) :
    IsBellmanOptimalPolicy f g f₀ V_T C hwp T π ↔
      ∀ t < T, ∀ x : X → ℝ,
        (⨆ δ : admissibleUncertainties C,
          bellmanQValue f g f₀ V_T C hwp (T - (t + 1)) x (π t x)
            (solvedDisturbance g C hwp x (π t x) δ)) =
        optimalValue f g f₀ V_T C hwp (T - t) x := Iff.rfl

/-- Equivalent `argmin` characterization of `IsBellmanOptimalPolicy` (`main.tex:176-180`):
`π t x` minimizes `u ↦ ⨆ δ, bellmanQValue ... x u (solvedDisturbance ... x u δ)`. -/
theorem isBellmanOptimalPolicy_iff_forall_le
    {f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)} {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)}
    {f₀ : (X → ℝ) → (U → ℝ) → ℝ} {V_T : (X → ℝ) → ℝ} {C : (Z → ℝ) → Set (W → ℝ)}
    (hwp : IsWellPosed g C) {T : ℕ} {π : ℕ → (X → ℝ) → (U → ℝ)} :
    IsBellmanOptimalPolicy f g f₀ V_T C hwp T π ↔
      ∀ t < T, ∀ (x : X → ℝ) (u : U → ℝ),
        (⨆ δ : admissibleUncertainties C,
          bellmanQValue f g f₀ V_T C hwp (T - (t + 1)) x (π t x)
            (solvedDisturbance g C hwp x (π t x) δ)) ≤
        (⨆ δ : admissibleUncertainties C,
          bellmanQValue f g f₀ V_T C hwp (T - (t + 1)) x u
            (solvedDisturbance g C hwp x u δ)) := by
  refine ⟨fun h t ht x u ↦ ?_, fun h t ht x ↦ ?_⟩
  · rw [h t ht x, show T - t = (T - (t + 1)) + 1 by omega,
      optimalValue_succ_eq_iInf_iSup_bellmanQValue]
    exact iInf_le _ u
  · rw [show T - t = (T - (t + 1)) + 1 by omega, optimalValue_succ_eq_iInf_iSup_bellmanQValue]
    exact le_antisymm (le_iInf (h t ht x)) (iInf_le _ (π t x))

/-- Backward induction along a Bellman-optimal policy equates `policyValue` and `optimalValue`. -/
theorem policyValue_eq_optimalValue_of_isBellmanOptimalPolicy
    {T : ℕ} {π : ℕ → (X → ℝ) → (U → ℝ)}
    (hπ : IsBellmanOptimalPolicy f g f₀ V_T C hwp T π)
    {t : ℕ} (ht : t ≤ T) (x : X → ℝ) :
    policyValue f g f₀ V_T C hwp π t (T - t) x = optimalValue f g f₀ V_T C hwp (T - t) x := by
  have hback : ∀ k ≤ T, ∀ y : X → ℝ,
      policyValue f g f₀ V_T C hwp π (T - k) k y = optimalValue f g f₀ V_T C hwp k y := by
    intro k hk; induction k with
    | zero => intro y; rw [policyValue_zero, optimalValue_zero]
    | succ k ih =>
      intro y
      have hsucc : T - (k + 1) + 1 = T - k := by omega
      have hsub1 : T - (T - (k + 1) + 1) = k := by omega
      have hsub2 : T - (T - (k + 1)) = k + 1 := by omega
      rw [policyValue_succ, coe_real_add_iSup]
      have hcongr :
          (⨆ δ : admissibleUncertainties C, (f₀ y (π (T - (k + 1)) y) : EReal) +
            policyValue f g f₀ V_T C hwp π (T - (k + 1) + 1) k (f y (π (T - (k + 1)) y)
              (solvedDisturbance g C hwp y (π (T - (k + 1)) y) δ))) =
          ⨆ δ : admissibleUncertainties C, bellmanQValue f g f₀ V_T C hwp k y
            (π (T - (k + 1)) y) (solvedDisturbance g C hwp y (π (T - (k + 1)) y) δ) :=
        iSup_congr fun δ ↦ by rw [hsucc, ih (Nat.le_of_succ_le hk) _, bellmanQValue_def]
      rw [hcongr]
      simpa only [hsub1, hsub2] using hπ (T - (k + 1)) (by omega) y
  simpa only [show T - (T - t) = t by omega] using hback (T - t) (Nat.sub_le T t) x

/-- Bellman verification theorem (`main.tex:173-180`): any policy solving the Bellman equation
achieves the minimax optimal closed-loop value. -/
theorem iSup_closedLoopCost_eq_optimalValue_of_isBellmanOptimalPolicy
    (hC0 : ∀ z, (0 : W → ℝ) ∈ C z) {T : ℕ} {π : ℕ → (X → ℝ) → (U → ℝ)}
    (hπ : IsBellmanOptimalPolicy f g f₀ V_T C hwp T π) (x₀ : X → ℝ) :
    (⨆ Δ : ℕ → admissibleUncertainties C,
      (closedLoopCost f g f₀ V_T C hwp π Δ T x₀ : EReal)) =
      optimalValue f g f₀ V_T C hwp T x₀ := by
  have heq : (⨆ Δ : ℕ → admissibleUncertainties C,
      (closedLoopCost f g f₀ V_T C hwp π Δ T x₀ : EReal)) =
      policyValue f g f₀ V_T C hwp π 0 T x₀ := by
    rw [policyValue_eq_iSup_tailCost hwp hC0]
    exact iSup_congr fun Δ ↦ congrArg Real.toEReal (tailCost_zero_eq_closedLoopCost ..).symm
  rw [heq]
  simpa only [Nat.sub_zero] using
    policyValue_eq_optimalValue_of_isBellmanOptimalPolicy hwp hπ (Nat.zero_le T) x₀

end Theorems

end MinimaxControl

/-! ## Part 3: Quadratic Approximations, Affine Policy, and Conic Multiplier Cone -/

section QuadraticAndCone

variable {X U W Z : Type*}

/-- Augmented block index `(Unit ⊕ X) ⊕ (U ⊕ W)` matching `(1, δx, δu, δw)ᵀ`. -/
abbrev QIdx (X U W : Type*) := (Unit ⊕ X) ⊕ (U ⊕ W)

/-- Augmented state deviation vector `(1, δx) : Unit ⊕ X → ℝ`. -/
def augStateVec (dx : X → ℝ) : Unit ⊕ X → ℝ := Sum.elim (fun _ ↦ 1) dx

/-- Definitional expansion of `augStateVec`. -/
theorem augStateVec_def (dx : X → ℝ) : augStateVec dx = Sum.elim (fun _ ↦ 1) dx := rfl

/-- Constant entry of `augStateVec` on `Sum.inl`. -/
@[simp, grind =] theorem augStateVec_inl (dx : X → ℝ) (u : Unit) :
    augStateVec dx (Sum.inl u) = 1 := rfl

/-- State-deviation entry of `augStateVec` on `Sum.inr`. -/
@[simp, grind =] theorem augStateVec_inr (dx : X → ℝ) (i : X) :
    augStateVec dx (Sum.inr i) = dx i := rfl

/-- Augmented Q-deviation vector `(1, δx, δu, δw) : QIdx X U W → ℝ`. -/
def augQVec (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) : QIdx X U W → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ 1) dx) (Sum.elim du dw)

/-- Definitional expansion of `augQVec`. -/
theorem augQVec_def (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) :
    augQVec dx du dw = Sum.elim (Sum.elim (fun _ ↦ 1) dx) (Sum.elim du dw) := rfl

/-- Constant entry of `augQVec` on `Sum.inl (Sum.inl u)`. -/
@[simp, grind =] theorem augQVec_inl_inl (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) (u : Unit) :
    augQVec dx du dw (Sum.inl (Sum.inl u)) = 1 := rfl

/-- State-deviation entry of `augQVec` on `Sum.inl (Sum.inr i)`. -/
@[simp, grind =] theorem augQVec_inl_inr (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) (i : X) :
    augQVec dx du dw (Sum.inl (Sum.inr i)) = dx i := rfl

/-- Control-deviation entry of `augQVec` on `Sum.inr (Sum.inl j)`. -/
@[simp, grind =] theorem augQVec_inr_inl (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) (j : U) :
    augQVec dx du dw (Sum.inr (Sum.inl j)) = du j := rfl

/-- Disturbance-deviation entry of `augQVec` on `Sum.inr (Sum.inr k)`. -/
@[simp, grind =] theorem augQVec_inr_inr (dx : X → ℝ) (du : U → ℝ) (dw : W → ℝ) (k : W) :
    augQVec dx du dw (Sum.inr (Sum.inr k)) = dw k := rfl

section QuadApprox

variable [Fintype X]

/-- Quadratic value approximation `\widetilde{V}_t(x) = (1, δx)ᵀ P (1, δx)` around `x_ref`. -/
def quadVApprox (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (x_ref x : X → ℝ) : ℝ :=
  augStateVec (x - x_ref) ⬝ᵥ P *ᵥ augStateVec (x - x_ref)

/-- Definitional expansion of `quadVApprox`. -/
theorem quadVApprox_def (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (x_ref x : X → ℝ) :
    quadVApprox P x_ref x = augStateVec (x - x_ref) ⬝ᵥ P *ᵥ augStateVec (x - x_ref) := rfl

/-- Zero-matrix simplification for `quadVApprox`. -/
@[simp, grind =] theorem quadVApprox_zero (x_ref x : X → ℝ) :
    quadVApprox (0 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) x_ref x = 0 := by simp [quadVApprox_def]

variable [Fintype U] [Fintype W]

/-- Quadratic Q-approximation `\widetilde{Q}_t(x, u, w) = (1, δx, δu, δw)ᵀ Q (...)`. -/
def quadQApprox (Q : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ) (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) : ℝ :=
  augQVec (x - x_ref) (u - u_ref) (w - w_ref) ⬝ᵥ Q *ᵥ augQVec (x - x_ref) (u - u_ref) (w - w_ref)

/-- Definitional expansion of `quadQApprox`. -/
theorem quadQApprox_def (Q : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ) (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    quadQApprox Q x_ref u_ref w_ref x u w =
      augQVec (x - x_ref) (u - u_ref) (w - w_ref) ⬝ᵥ
        Q *ᵥ augQVec (x - x_ref) (u - u_ref) (w - w_ref) := rfl

/-- Zero-matrix simplification for `quadQApprox`. -/
@[simp, grind =] theorem quadQApprox_zero (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) :
    quadQApprox (0 : Matrix (QIdx X U W) (QIdx X U W) ℝ) x_ref u_ref w_ref x u w = 0 := by
  simp [quadQApprox_def]

end QuadApprox

section AffineFeedback

/-- Augmented gain matrix `[k₁  K₂]` acting on `(1, δx) : Unit ⊕ X → ℝ`. -/
def affineGainMatrix (k₁ : U → ℝ) (K₂ : Matrix U X ℝ) : Matrix U (Unit ⊕ X) ℝ :=
  fromCols (replicateCol Unit k₁) K₂

/-- Definitional expansion of `affineGainMatrix`. -/
theorem affineGainMatrix_def (k₁ : U → ℝ) (K₂ : Matrix U X ℝ) :
    affineGainMatrix k₁ K₂ = fromCols (replicateCol Unit k₁) K₂ := rfl

/-- Feedforward column evaluation of `affineGainMatrix`. -/
@[simp, grind =] theorem affineGainMatrix_inl (k₁ : U → ℝ) (K₂ : Matrix U X ℝ) (i : U) (u : Unit) :
    affineGainMatrix k₁ K₂ i (Sum.inl u) = k₁ i := rfl

/-- Feedback block evaluation of `affineGainMatrix`. -/
@[simp, grind =] theorem affineGainMatrix_inr (k₁ : U → ℝ) (K₂ : Matrix U X ℝ) (i : U) (j : X) :
    affineGainMatrix k₁ K₂ i (Sum.inr j) = K₂ i j := rfl

variable [Fintype X]

/-- Affine linear feedback policy `\tilde{π}_t(x) = u_ref + K (1, x - x_ref)`. -/
def affinePolicy (u_ref : U → ℝ) (x_ref : X → ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (x : X → ℝ) : U → ℝ := u_ref + K *ᵥ augStateVec (x - x_ref)

/-- Definitional expansion of `affinePolicy`. -/
theorem affinePolicy_def (u_ref : U → ℝ) (x_ref : X → ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (x : X → ℝ) : affinePolicy u_ref x_ref K x = u_ref + K *ᵥ augStateVec (x - x_ref) := rfl

/-- Zero-gain simplification for `affinePolicy`. -/
@[simp, grind =] theorem affinePolicy_zero (u_ref : U → ℝ) (x_ref x : X → ℝ) :
    affinePolicy u_ref x_ref 0 x = u_ref := by simp [affinePolicy_def]

/-- Control deviation `affinePolicy u_ref x_ref K x - u_ref = K *ᵥ augStateVec (x - x_ref)`. -/
theorem affinePolicy_sub_ref (u_ref : U → ℝ) (x_ref : X → ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (x : X → ℝ) : affinePolicy u_ref x_ref K x - u_ref = K *ᵥ augStateVec (x - x_ref) := by
  rw [affinePolicy_def, add_sub_cancel_left]

/-- Evaluation of `affinePolicy` on `affineGainMatrix k₁ K₂` gives `u_ref + k₁ + K₂ *ᵥ (x - x_ref)`.
-/
theorem affinePolicy_affineGainMatrix (u_ref : U → ℝ) (x_ref : X → ℝ) (k₁ : U → ℝ)
    (K₂ : Matrix U X ℝ) (x : X → ℝ) :
    affinePolicy u_ref x_ref (affineGainMatrix k₁ K₂) x = u_ref + k₁ + K₂ *ᵥ (x - x_ref) := by
  rw [affinePolicy_def, affineGainMatrix_def, augStateVec_def, fromCols_mulVec_sumElim]
  have hcol : replicateCol Unit k₁ *ᵥ (fun _ : Unit ↦ (1 : ℝ)) = k₁ := by
    ext i; simp [mulVec, dotProduct]
  rw [hcol, add_assoc]

end AffineFeedback

section MultiplierCone

section ConeOps

variable {ι : Type*} (s : Finset ι) (M_gen : ι → Matrix (QIdx X U W) (QIdx X U W) ℝ)

/-- Conic multiplier cone `\mathcal{M} = {∑ i ∈ s, μ_i M^{(i)} | ∀ i ∈ s, 0 ≤ μ_i}`. -/
def conicMultiplierCone : Set (Matrix (QIdx X U W) (QIdx X U W) ℝ) :=
  {M | ∃ μ : ι → ℝ, (∀ i ∈ s, 0 ≤ μ i) ∧ M = ∑ i ∈ s, μ i • M_gen i}

/-- Definitional expansion of `conicMultiplierCone`. -/
theorem conicMultiplierCone_def :
    conicMultiplierCone s M_gen =
      {M | ∃ μ : ι → ℝ, (∀ i ∈ s, 0 ≤ μ i) ∧ M = ∑ i ∈ s, μ i • M_gen i} := rfl

/-- Membership characterization for `conicMultiplierCone`. -/
@[simp, grind =] theorem mem_conicMultiplierCone_iff (M : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    M ∈ conicMultiplierCone s M_gen ↔
      ∃ μ : ι → ℝ, (∀ i ∈ s, 0 ≤ μ i) ∧ M = ∑ i ∈ s, μ i • M_gen i := Iff.rfl

/-- The zero matrix belongs to `conicMultiplierCone s M_gen`. -/
theorem zero_mem_conicMultiplierCone :
    (0 : Matrix (QIdx X U W) (QIdx X U W) ℝ) ∈ conicMultiplierCone s M_gen :=
  ⟨0, fun _ _ ↦ le_rfl, by simp⟩

/-- `conicMultiplierCone s M_gen` is a convex cone of matrices. -/
theorem convex_conicMultiplierCone : Convex ℝ (conicMultiplierCone s M_gen) := by
  rintro _ ⟨μ₁, h₁, rfl⟩ _ ⟨μ₂, h₂, rfl⟩ a b ha hb _
  refine ⟨fun i ↦ a * μ₁ i + b * μ₂ i,
    fun i hi ↦ add_nonneg (mul_nonneg ha (h₁ i hi)) (mul_nonneg hb (h₂ i hi)), ?_⟩
  simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

/-- Symmetry inheritance for elements of `conicMultiplierCone s M_gen`. -/
theorem isSymm_of_mem_conicMultiplierCone (hgen : ∀ i ∈ s, (M_gen i).IsSymm)
    {M : Matrix (QIdx X U W) (QIdx X U W) ℝ} (hM : M ∈ conicMultiplierCone s M_gen) :
    M.IsSymm := by
  obtain ⟨μ, -, rfl⟩ := hM
  rw [Matrix.IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [transpose_smul, (hgen i hi).eq]

end ConeOps

variable [Fintype X] [Fintype U] [Fintype W]

/-- A symmetric matrix `M` is a multiplier relaxation for `(g, C)` around `(x_ref, u_ref, w_ref)`
if `(1, δx, δu, δw)ᵀ M (1, δx, δu, δw) ≥ 0` whenever `w = Δ (g x u w)` and
`Δ ∈ admissibleUncertainties C`. -/
def IsMultiplierRelaxation (g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ))
    (C : (Z → ℝ) → Set (W → ℝ)) (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (M : Matrix (QIdx X U W) (QIdx X U W) ℝ) : Prop :=
  M.IsSymm ∧ ∀ (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) (Δ : (Z → ℝ) → (W → ℝ)),
    Δ ∈ admissibleUncertainties C → w = Δ (g x u w) →
      0 ≤ augQVec (x - x_ref) (u - u_ref) (w - w_ref) ⬝ᵥ
        M *ᵥ augQVec (x - x_ref) (u - u_ref) (w - w_ref)

/-- Definitional expansion of `IsMultiplierRelaxation`. -/
theorem isMultiplierRelaxation_def (g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ))
    (C : (Z → ℝ) → Set (W → ℝ)) (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (M : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    IsMultiplierRelaxation g C x_ref u_ref w_ref M ↔
      M.IsSymm ∧ ∀ (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) (Δ : (Z → ℝ) → (W → ℝ)),
        Δ ∈ admissibleUncertainties C → w = Δ (g x u w) →
          0 ≤ augQVec (x - x_ref) (u - u_ref) (w - w_ref) ⬝ᵥ
            M *ᵥ augQVec (x - x_ref) (u - u_ref) (w - w_ref) := Iff.rfl

/-- Characterization of `IsMultiplierRelaxation` via `quadQApprox`. -/
theorem isMultiplierRelaxation_iff_quadQApprox (g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ))
    (C : (Z → ℝ) → Set (W → ℝ)) (x_ref : X → ℝ) (u_ref : U → ℝ) (w_ref : W → ℝ)
    (M : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    IsMultiplierRelaxation g C x_ref u_ref w_ref M ↔
      M.IsSymm ∧ ∀ (x : X → ℝ) (u : U → ℝ) (w : W → ℝ) (Δ : (Z → ℝ) → (W → ℝ)),
        Δ ∈ admissibleUncertainties C → w = Δ (g x u w) →
          0 ≤ quadQApprox M x_ref u_ref w_ref x u w := Iff.rfl

/-- Symmetry projection of `IsMultiplierRelaxation`. -/
theorem IsMultiplierRelaxation.isSymm {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)}
    {C : (Z → ℝ) → Set (W → ℝ)} {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    {M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hM : IsMultiplierRelaxation g C x_ref u_ref w_ref M) : M.IsSymm := hM.1

/-- Along a well-posed plant `(g, C)`, `IsMultiplierRelaxation` gives nonnegativity at
`w = solvedDisturbance g C hwp x u δ`. -/
theorem IsMultiplierRelaxation.solvedDisturbance_nonneg
    {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {C : (Z → ℝ) → Set (W → ℝ)}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ} {M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hM : IsMultiplierRelaxation g C x_ref u_ref w_ref M) (hwp : IsWellPosed g C)
    (x : X → ℝ) (u : U → ℝ) (δ : admissibleUncertainties C) :
    0 ≤ quadQApprox M x_ref u_ref w_ref x u (solvedDisturbance g C hwp x u δ) :=
  hM.2 x u _ δ.1 δ.2 (solvedDisturbance_eq hwp x u δ)

/-- Every generator-cone combination `M ∈ conicMultiplierCone s M_gen` of multiplier relaxations
is itself a valid symmetric multiplier relaxation. -/
theorem isMultiplierRelaxation_of_mem_conicMultiplierCone {ι : Type*}
    {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {C : (Z → ℝ) → Set (W → ℝ)}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    {s : Finset ι} {M_gen : ι → Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hgen : ∀ i ∈ s, IsMultiplierRelaxation g C x_ref u_ref w_ref (M_gen i))
    {M : Matrix (QIdx X U W) (QIdx X U W) ℝ} (hM : M ∈ conicMultiplierCone s M_gen) :
    IsMultiplierRelaxation g C x_ref u_ref w_ref M := by
  have hsymm := isSymm_of_mem_conicMultiplierCone s M_gen (fun i hi ↦ (hgen i hi).isSymm) hM
  obtain ⟨μ, hμ, rfl⟩ := hM
  refine ⟨hsymm, fun x u w Δ hΔ hw ↦ ?_⟩
  let q := augQVec (x - x_ref) (u - u_ref) (w - w_ref)
  have hexpand : q ⬝ᵥ (∑ i ∈ s, μ i • M_gen i) *ᵥ q = ∑ i ∈ s, μ i * (q ⬝ᵥ M_gen i *ᵥ q) := by
    simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hexpand]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hμ i hi) ((hgen i hi).2 x u w Δ hΔ hw)

omit [Fintype X] [Fintype U] [Fintype W] in
/-- Every generator `M_gen i` with `i ∈ s` belongs to `conicMultiplierCone s M_gen`. -/
theorem mem_conicMultiplierCone_self {ι : Type*} (s : Finset ι)
    (M_gen : ι → Matrix (QIdx X U W) (QIdx X U W) ℝ) {i : ι} (hi : i ∈ s) :
    M_gen i ∈ conicMultiplierCone s M_gen := by
  classical
  refine ⟨Pi.single i (1 : ℝ), fun j _ ↦ ?_, ?_⟩
  · rw [Pi.single_apply]; split_ifs <;> norm_num
  · simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hi h).symm

/-- `IsMultiplierRelaxation` holds on `conicMultiplierCone s M_gen` if and only if it holds on
every generator `M_gen i` for `i ∈ s` (`main.tex:266`). -/
theorem isMultiplierRelaxation_iff_generators {ι : Type*}
    {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {C : (Z → ℝ) → Set (W → ℝ)}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    {s : Finset ι} {M_gen : ι → Matrix (QIdx X U W) (QIdx X U W) ℝ} :
    (∀ M ∈ conicMultiplierCone s M_gen, IsMultiplierRelaxation g C x_ref u_ref w_ref M) ↔
      ∀ i ∈ s, IsMultiplierRelaxation g C x_ref u_ref w_ref (M_gen i) :=
  ⟨fun h i hi ↦ h (M_gen i) (mem_conicMultiplierCone_self s M_gen hi),
    fun h _ hM ↦ isMultiplierRelaxation_of_mem_conicMultiplierCone h hM⟩

end MultiplierCone

end QuadraticAndCone

/-! ## Part 4: Standing-Hypothesis Non-Vacuity Witness on `Fin 1` -/

section Witness

private def wF (x u w : Fin 1 → ℝ) : Fin 1 → ℝ := x + u + w
private def wG (x u _w : Fin 1 → ℝ) : Fin 1 → ℝ := x + u
private def wF0 (x u : Fin 1 → ℝ) : ℝ := (x 0) ^ 2 + (u 0) ^ 2
private def wVT (x : Fin 1 → ℝ) : ℝ := (x 0) ^ 2
private def wC (z : Fin 1 → ℝ) : Set (Fin 1 → ℝ) := {w | (w 0) ^ 2 ≤ (1 / 4 : ℝ) * (z 0) ^ 2}
private def wPi (_ : ℕ) (x : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ -(9 / 13 : ℝ) * x 0

private lemma w_isWellPosed : IsWellPosed wG wC := fun x u Δ _ ↦
  ⟨(Δ (x + u), x + u), ⟨rfl, rfl⟩,
    fun ⟨_, _⟩ ⟨hz', hw'⟩ ↦ Prod.ext (hw'.trans (congrArg Δ hz')) hz'⟩

private lemma w_iSup_bellmanQValue (x u : Fin 1 → ℝ) :
    (⨆ δ : admissibleUncertainties wC, bellmanQValue wF wG wF0 wVT wC w_isWellPosed 0 x u
      (solvedDisturbance wG wC w_isWellPosed x u δ)) =
      (((x 0) ^ 2 + (u 0) ^ 2 + (9 / 4 : ℝ) * (x 0 + u 0) ^ 2 : ℝ) : EReal) := by
  let hsd := fun δ ↦ solvedDisturbance_unique w_isWellPosed x u δ (w := δ.1 (x + u)) rfl
  refine le_antisymm (iSup_le fun δ ↦ ?_) (le_iSup_of_le ⟨fun z _ ↦ (1 / 2 : ℝ) * z 0,
    fun z ↦ by change ((1 / 2 : ℝ) * z 0) ^ 2 ≤ (1 / 4 : ℝ) * (z 0) ^ 2; nlinarith⟩ ?_)
  · rw [bellmanQValue_def, optimalValue_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [wF0, wVT, wF, hsd δ, Pi.add_apply]
    nlinarith [show (δ.1 (x + u) 0) ^ 2 ≤ (1 / 4 : ℝ) * (x 0 + u 0) ^ 2 from δ.2 (x + u),
      sq_nonneg ((1 / 2 : ℝ) * (x 0 + u 0) - δ.1 (x + u) 0)]
  · rw [bellmanQValue_def, optimalValue_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [wF0, wVT, wF, hsd _, Pi.add_apply]; nlinarith [sq_nonneg (x 0 + u 0)]

private lemma w_optimalValue_one (x : Fin 1 → ℝ) :
    optimalValue wF wG wF0 wVT wC w_isWellPosed 1 x =
      (((22 / 13 : ℝ) * (x 0) ^ 2 : ℝ) : EReal) := by
  rw [optimalValue_succ_eq_iInf_iSup_bellmanQValue w_isWellPosed 0 x]
  simp_rw [w_iSup_bellmanQValue]
  refine le_antisymm (iInf_le_of_le (wPi 0 x) (EReal.coe_le_coe_iff.mpr ?_))
    (le_iInf fun u ↦ EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg (u 0 + (9 / 13 : ℝ) * x 0)]))
  simp [wPi]; nlinarith [sq_nonneg (x 0)]

private lemma w_isBellmanOptimalPolicy :
    IsBellmanOptimalPolicy wF wG wF0 wVT wC w_isWellPosed 1 wPi := fun t ht x ↦ by
  obtain rfl : t = 0 := by omega
  rw [w_iSup_bellmanQValue, w_optimalValue_one, EReal.coe_eq_coe_iff]; simp [wPi]; ring

/-- Non-vacuity witness on `Fin 1` (`T = 1`, `π ≠ 0`) satisfying `IsWellPosed`, all standing
hypotheses and conclusion of `optimalValue_zero_eq_iInf_iSup_closedLoopCost`,
`IsBellmanOptimalPolicy`, and `iSup_closedLoopCost_eq_optimalValue_of_isBellmanOptimalPolicy`. -/
theorem exists_wellPosed_bellman_minimax_witness_fin_one :
    ∃ (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (V_T : (Fin 1 → ℝ) → ℝ)
      (C : (Fin 1 → ℝ) → Set (Fin 1 → ℝ)) (hwp : IsWellPosed g C)
      (π : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      (∀ z, (0 : Fin 1 → ℝ) ∈ C z) ∧ (∃ c₀ : ℝ, ∀ x u, c₀ ≤ f₀ x u) ∧
      (∃ cV : ℝ, ∀ x, cV ≤ V_T x) ∧ π ≠ 0 ∧
      (∀ T : ℕ, ∀ x₀ : Fin 1 → ℝ, optimalValue f g f₀ V_T C hwp T x₀ =
        ⨅ π' : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ), ⨆ Δ : ℕ → admissibleUncertainties C,
          (closedLoopCost f g f₀ V_T C hwp π' Δ T x₀ : EReal)) ∧
      IsBellmanOptimalPolicy f g f₀ V_T C hwp 1 π ∧
      (∀ x₀ : Fin 1 → ℝ, (⨆ Δ : ℕ → admissibleUncertainties C,
        (closedLoopCost f g f₀ V_T C hwp π Δ 1 x₀ : EReal)) =
        optimalValue f g f₀ V_T C hwp 1 x₀) := by
  have hC0 : ∀ z : Fin 1 → ℝ, (0 : Fin 1 → ℝ) ∈ wC z := fun z ↦ by
    change (0 : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (z 0) ^ 2; nlinarith [sq_nonneg (z 0)]
  let hf₀ : ∃ c₀ : ℝ, ∀ x u : Fin 1 → ℝ, c₀ ≤ wF0 x u :=
    ⟨0, fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  let hV : ∃ cV : ℝ, ∀ x : Fin 1 → ℝ, cV ≤ wVT x := ⟨0, fun _ ↦ sq_nonneg _⟩
  exact ⟨wF, wG, wF0, wVT, wC, w_isWellPosed, wPi, hC0, hf₀, hV,
    fun h0 ↦ by have h := congrFun (congrFun (congrFun h0 0) (fun _ ↦ 1)) 0; simp [wPi] at h,
    fun T x₀ ↦ optimalValue_zero_eq_iInf_iSup_closedLoopCost w_isWellPosed hC0 hf₀ hV T x₀,
    w_isBellmanOptimalPolicy,
    fun x₀ ↦ iSup_closedLoopCost_eq_optimalValue_of_isBellmanOptimalPolicy
      w_isWellPosed hC0 w_isBellmanOptimalPolicy x₀⟩

end Witness

end

end Papers.arxiv_2205_12632
