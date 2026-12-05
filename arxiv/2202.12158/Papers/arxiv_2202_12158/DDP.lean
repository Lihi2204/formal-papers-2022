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

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Dynamic Programming and Bellman Optimality

This module formalizes the discrete-time dynamic programming value function, cost-to-go rollout,
and Bellman verification and optimality principles from Ozaki, Campagnola, and Funase
(`arXiv:2202.12158v1`):

* `Papers.arxiv_2202_12158.bellmanTailCost`: finite-horizon cost-to-go over
  `Dynamics.stateRollout`.
* `Papers.arxiv_2202_12158.bellmanValue`, `Papers.arxiv_2202_12158.bellmanValue_step_of_lt`:
  backward-recursive optimal value function via `sInf` and the Bellman optimality equation.
* `Papers.arxiv_2202_12158.bellmanPolicyTrajectory`,
  `Papers.arxiv_2202_12158.bellmanPolicyControl`: closed-loop policy rollout and realized
  controls.
* `Papers.arxiv_2202_12158.bellmanValue_verification`,
  `Papers.arxiv_2202_12158.bellmanPolicy_optimal`,
  `Papers.arxiv_2202_12158.bellmanValue_eq_sInf_bellmanTailCost`,
  `Papers.arxiv_2202_12158.bellmanValue_eq_of_policy`: Bellman verification, optimality,
  infimum characterization, and value-function uniqueness.

## Source correspondence

Anchored to `arXiv:2202.12158v1`, `contents/1_introduction.tex` (Section 1, Bellman equation) and
`contents/2_socp.tex` (,
–).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

open PaperLib

/-! ### Section 1: Discrete-Time Dynamic Programming and Bellman Optimality -/

section BellmanDynamicProgramming

variable {X U : Type*}

/-- Finite-horizon cost-to-go from stage `k` to terminal stage `N`, starting from state `x : X`
under control sequence `u : ℕ → U`, transition law `F`, stage cost `L`, and terminal cost `Φ`:
`∑_{t = k}^{N - 1} L(t, x_t, u_t) + Φ(x_N)`, where states evolve by `Dynamics.stateRollout`. -/
def bellmanTailCost (N : ℕ) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ) (Φ : X → ℝ)
    (k : ℕ) (x : X) (u : ℕ → U) : ℝ :=
  (∑ t ∈ Finset.range (N - k),
    L (k + t) (Dynamics.stateRollout (fun s ↦ F (k + s)) x (fun s ↦ u (k + s)) t)
      (u (k + t))) +
    Φ (Dynamics.stateRollout (fun s ↦ F (k + s)) x (fun s ↦ u (k + s)) (N - k))

/-- Definitional formula for `bellmanTailCost`. -/
theorem bellmanTailCost_def (N : ℕ) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ) (Φ : X → ℝ)
    (k : ℕ) (x : X) (u : ℕ → U) :
    bellmanTailCost N F L Φ k x u =
      (∑ t ∈ Finset.range (N - k),
        L (k + t) (Dynamics.stateRollout (fun s ↦ F (k + s)) x (fun s ↦ u (k + s)) t)
          (u (k + t))) +
        Φ (Dynamics.stateRollout (fun s ↦ F (k + s)) x (fun s ↦ u (k + s)) (N - k)) :=
  rfl

/-- At the terminal stage `N`, `bellmanTailCost` equals the terminal cost `Φ x`. -/
@[simp, grind =]
lemma bellmanTailCost_terminal (N : ℕ) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ) (Φ : X → ℝ)
    (x : X) (u : ℕ → U) :
    bellmanTailCost N F L Φ N x u = Φ x := by
  simp [bellmanTailCost_def]

/-- For `N ≤ k`, `bellmanTailCost` reduces to the terminal cost `Φ x`. -/
theorem bellmanTailCost_of_le {N k : ℕ} (hk : N ≤ k) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ)
    (Φ : X → ℝ) (x : X) (u : ℕ → U) :
    bellmanTailCost N F L Φ k x u = Φ x := by
  simp [bellmanTailCost_def, Nat.sub_eq_zero_of_le hk]

/-- At initial stage `0`, `bellmanTailCost` equals the full `N`-stage sum over
`Dynamics.stateRollout F x u` plus the terminal cost at step `N`. -/
theorem bellmanTailCost_zero (N : ℕ) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ) (Φ : X → ℝ)
    (x : X) (u : ℕ → U) :
    bellmanTailCost N F L Φ 0 x u =
      (∑ t ∈ Finset.range N, L t (Dynamics.stateRollout F x u t) (u t)) +
        Φ (Dynamics.stateRollout F x u N) := by
  simp [bellmanTailCost_def]

/-- One-step Bellman decomposition of `bellmanTailCost` at any stage `k < N`:
`bellmanTailCost N F L Φ k x u = L k x (u k) + bellmanTailCost N F L Φ (k + 1) (F k x (u k)) u`. -/
theorem bellmanTailCost_step_of_lt {N k : ℕ} (hk : k < N) (F : ℕ → X → U → X)
    (L : ℕ → X → U → ℝ) (Φ : X → ℝ) (x : X) (u : ℕ → U) :
    bellmanTailCost N F L Φ k x u =
      L k x (u k) + bellmanTailCost N F L Φ (k + 1) (F k x (u k)) u := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hshift : ∀ t : ℕ,
      Dynamics.stateRollout (fun s ↦ F (k + s)) x (fun s ↦ u (k + s)) (t + 1) =
        Dynamics.stateRollout (fun s ↦ F (k + 1 + s)) (F k x (u k))
          (fun s ↦ u (k + 1 + s)) t := fun t ↦ by
    have hadd := Dynamics.stateRollout_add (fun s ↦ F (k + s)) x (fun s ↦ u (k + s)) 1 t
    rw [Nat.add_comm 1 t] at hadd
    rw [hadd]
    have hx1 : Dynamics.stateRollout (fun s ↦ F (k + s)) x (fun s ↦ u (k + s)) 1 =
        F k x (u k) := by
      simp [Dynamics.stateRollout_succ]
    have hf1 : (fun s ↦ F (k + (1 + s))) = fun s ↦ F (k + 1 + s) := by
      funext s; rw [Nat.add_assoc]
    have hu1 : (fun s ↦ u (k + (1 + s))) = fun s ↦ u (k + 1 + s) := by
      funext s; rw [Nat.add_assoc]
    rw [hx1, hf1, hu1]
  rw [bellmanTailCost_def, bellmanTailCost_def, hsub, Finset.sum_range_succ', hshift (N - (k + 1))]
  have hsum :
      ∑ t ∈ Finset.range (N - (k + 1)),
        L (k + (t + 1))
          (Dynamics.stateRollout (fun s ↦ F (k + s)) x (fun s ↦ u (k + s)) (t + 1))
          (u (k + (t + 1))) =
        ∑ t ∈ Finset.range (N - (k + 1)),
          L (k + 1 + t)
            (Dynamics.stateRollout (fun s ↦ F (k + 1 + s)) (F k x (u k))
              (fun s ↦ u (k + 1 + s)) t)
            (u (k + 1 + t)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hshift t, show k + (t + 1) = k + 1 + t by omega]
  rw [hsum, add_zero, Dynamics.stateRollout_zero]
  ring

/-- Causal congruence of `bellmanTailCost`: controls agreeing on `{t | k ≤ t ∧ t < N}` produce
identical cost-to-go from `(k, x)`. -/
theorem bellmanTailCost_congr {N k : ℕ} (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ) (Φ : X → ℝ)
    (x : X) {u₁ u₂ : ℕ → U} (hu : ∀ t, k ≤ t → t < N → u₁ t = u₂ t) :
    bellmanTailCost N F L Φ k x u₁ = bellmanTailCost N F L Φ k x u₂ := by
  have htraj : ∀ t ≤ N - k,
      Dynamics.stateRollout (fun s ↦ F (k + s)) x (fun s ↦ u₁ (k + s)) t =
        Dynamics.stateRollout (fun s ↦ F (k + s)) x (fun s ↦ u₂ (k + s)) t :=
    fun t ht ↦ Dynamics.stateRollout_congr_control fun s hs ↦
      hu (k + s) (Nat.le_add_right k s) (by omega)
  rw [bellmanTailCost_def, bellmanTailCost_def, htraj (N - k) le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t < N - k := Finset.mem_range.mp ht
  rw [htraj t ht'.le, hu (k + t) (Nat.le_add_right k t) (by omega)]

/-- Optimal finite-horizon Bellman value function `V_k(x)` defined by backward dynamic programming
recursion from terminal stage `N` (where `V_N(x) = Φ(x)`) down to stage `k` via `sInf` over the
admissible control set `Uad k`. -/
noncomputable def bellmanValue (N : ℕ) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ) (Φ : X → ℝ)
    (k : ℕ) (x : X) (Uad : ℕ → Set U) : ℝ :=
  (@Nat.rec (fun _ ↦ X → ℝ) Φ
    (fun r Vnext z ↦
      sInf ((fun u ↦ L (N - (r + 1)) z u + Vnext (F (N - (r + 1)) z u)) '' Uad (N - (r + 1))))
    (N - k)) x

/-- Definitional backward-recursion characterization of `bellmanValue`. -/
theorem bellmanValue_def (N : ℕ) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ) (Φ : X → ℝ)
    (k : ℕ) (x : X) (Uad : ℕ → Set U) :
    bellmanValue N F L Φ k x Uad =
      (@Nat.rec (fun _ ↦ X → ℝ) Φ
        (fun r Vnext z ↦
          sInf ((fun u ↦ L (N - (r + 1)) z u + Vnext (F (N - (r + 1)) z u)) ''
            Uad (N - (r + 1))))
        (N - k)) x :=
  rfl

/-- At the terminal stage `N`, `bellmanValue` equals `Φ x`. -/
@[simp, grind =]
lemma bellmanValue_terminal (N : ℕ) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ) (Φ : X → ℝ)
    (x : X) (Uad : ℕ → Set U) :
    bellmanValue N F L Φ N x Uad = Φ x := by
  simp [bellmanValue_def]

/-- For `N ≤ k`, `bellmanValue` equals `Φ x`. -/
theorem bellmanValue_of_le {N k : ℕ} (hk : N ≤ k) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ)
    (Φ : X → ℝ) (x : X) (Uad : ℕ → Set U) :
    bellmanValue N F L Φ k x Uad = Φ x := by
  simp [bellmanValue_def, Nat.sub_eq_zero_of_le hk]

/-- **Bellman optimality equation** for `bellmanValue` at every stage `k < N`:
`V_k(x) = inf_{u ∈ Uad k} (L_k(x, u) + V_{k + 1}(F_k(x, u)))`. -/
theorem bellmanValue_step_of_lt (N : ℕ) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ) (Φ : X → ℝ)
    {k : ℕ} (hk : k < N) (x : X) (Uad : ℕ → Set U) :
    bellmanValue N F L Φ k x Uad =
      sInf ((fun u ↦ L k x u + bellmanValue N F L Φ (k + 1) (F k x u) Uad) '' Uad k) := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hidx : N - (N - (k + 1) + 1) = k := by omega
  rw [bellmanValue_def, hsub]
  dsimp only
  simp only [hidx]
  rfl

/-- Uniform lower bound on `bellmanValue` whenever admissible control sets are nonempty and `L`, `Φ`
are uniformly bounded below. -/
theorem bellmanValue_lower_bound {N : ℕ} {F : ℕ → X → U → X} {L : ℕ → X → U → ℝ} {Φ : X → ℝ}
    {Uad : ℕ → Set U} (hUad : ∀ t < N, (Uad t).Nonempty)
    {cL cΦ : ℝ} (hL : ∀ t < N, ∀ z, ∀ v ∈ Uad t, cL ≤ L t z v) (hΦ : ∀ z, cΦ ≤ Φ z) :
    ∀ k ≤ N, ∀ x, cΦ + ((N - k : ℕ) : ℝ) * cL ≤ bellmanValue N F L Φ k x Uad := by
  intro k hk
  suffices h : ∀ r : ℕ, ∀ k' ≤ N, N - k' = r → ∀ x,
      cΦ + (r : ℝ) * cL ≤ bellmanValue N F L Φ k' x Uad from
    h (N - k) k hk rfl
  intro r
  induction r with
  | zero =>
    intro k' hk' hr x
    have hkN : k' = N := by omega
    subst hkN
    simpa using hΦ x
  | succ r ih =>
    intro k' hk' hr x
    have hk_lt : k' < N := by omega
    rw [bellmanValue_step_of_lt N F L Φ hk_lt x Uad]
    obtain ⟨u₀, hu₀⟩ := hUad k' hk_lt
    refine le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ ?_
    rintro y ⟨u, hu, rfl⟩
    have ihk := ih (k' + 1) hk_lt (by omega) (F k' x u)
    have hLu := hL k' hk_lt x u hu
    push_cast
    linarith

/-- Under nonempty admissible control sets and uniform lower bounds on `L` and `Φ`, every one-step
Bellman image is bounded below. -/
theorem bddBelow_bellmanStep {N : ℕ} {F : ℕ → X → U → X} {L : ℕ → X → U → ℝ} {Φ : X → ℝ}
    {Uad : ℕ → Set U} (hUad : ∀ t < N, (Uad t).Nonempty)
    {cL cΦ : ℝ} (hL : ∀ t < N, ∀ z, ∀ v ∈ Uad t, cL ≤ L t z v) (hΦ : ∀ z, cΦ ≤ Φ z)
    {k : ℕ} (hk : k < N) (x : X) :
    BddBelow ((fun u ↦ L k x u + bellmanValue N F L Φ (k + 1) (F k x u) Uad) '' Uad k) := by
  refine ⟨cΦ + ((N - k : ℕ) : ℝ) * cL, ?_⟩
  rintro y ⟨u, hu, rfl⟩
  have h1 := hL k hk x u hu
  have h2 := bellmanValue_lower_bound (F := F) hUad hL hΦ (k + 1) hk (F k x u)
  have hcast : ((N - k : ℕ) : ℝ) = ((N - (k + 1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show N - k = (N - (k + 1)) + 1 by omega)
  rw [hcast]
  linarith

/-- One-step Bellman inequality for `bellmanValue`: `V_k(x) ≤ L_k(x, u) + V_{k + 1}(F_k(x, u))`
for every `u ∈ Uad k` whenever the Bellman image is bounded below. -/
theorem bellmanValue_le_step {N k : ℕ} (hk : k < N) (F : ℕ → X → U → X) (L : ℕ → X → U → ℝ)
    (Φ : X → ℝ) (x : X) (Uad : ℕ → Set U)
    (hbdd : BddBelow
      ((fun u ↦ L k x u + bellmanValue N F L Φ (k + 1) (F k x u) Uad) '' Uad k))
    {u : U} (hu : u ∈ Uad k) :
    bellmanValue N F L Φ k x Uad ≤
      L k x u + bellmanValue N F L Φ (k + 1) (F k x u) Uad := by
  rw [bellmanValue_step_of_lt N F L Φ hk x Uad]
  exact csInf_le hbdd ⟨u, hu, rfl⟩

/-- Closed-loop state trajectory generated from `(k, x)` under feedback policy `π : ℕ → X → U`,
defined via `Dynamics.stateRollout`. -/
def bellmanPolicyTrajectory (F : ℕ → X → U → X) (π : ℕ → X → U)
    (k : ℕ) (x : X) : ℕ → X :=
  Dynamics.stateRollout (fun t s (_ : Unit) ↦ F (k + t) s (π (k + t) s)) x (fun _ ↦ ())

/-- Definitional characterization of `bellmanPolicyTrajectory`. -/
theorem bellmanPolicyTrajectory_def (F : ℕ → X → U → X) (π : ℕ → X → U) (k : ℕ) (x : X) :
    bellmanPolicyTrajectory F π k x =
      Dynamics.stateRollout (fun t s (_ : Unit) ↦ F (k + t) s (π (k + t) s)) x (fun _ ↦ ()) :=
  rfl

/-- At offset `0`, `bellmanPolicyTrajectory` starts at `x`. -/
@[simp, grind =]
lemma bellmanPolicyTrajectory_zero (F : ℕ → X → U → X) (π : ℕ → X → U) (k : ℕ) (x : X) :
    bellmanPolicyTrajectory F π k x 0 = x :=
  rfl

/-- One-step closed-loop transition of `bellmanPolicyTrajectory`. -/
@[simp, grind =]
lemma bellmanPolicyTrajectory_succ (F : ℕ → X → U → X) (π : ℕ → X → U) (k : ℕ) (x : X)
    (t : ℕ) :
    bellmanPolicyTrajectory F π k x (t + 1) =
      F (k + t) (bellmanPolicyTrajectory F π k x t)
        (π (k + t) (bellmanPolicyTrajectory F π k x t)) :=
  rfl

/-- Open-loop control sequence realized along the closed-loop trajectory of policy `π` starting
from `(k, x)`. -/
def bellmanPolicyControl (F : ℕ → X → U → X) (π : ℕ → X → U)
    (k : ℕ) (x : X) (t : ℕ) : U :=
  if k ≤ t then π t (bellmanPolicyTrajectory F π k x (t - k)) else π t x

/-- Definitional formula for `bellmanPolicyControl`. -/
theorem bellmanPolicyControl_def (F : ℕ → X → U → X) (π : ℕ → X → U)
    (k : ℕ) (x : X) (t : ℕ) :
    bellmanPolicyControl F π k x t =
      if k ≤ t then π t (bellmanPolicyTrajectory F π k x (t - k)) else π t x :=
  rfl

/-- Evaluation of `bellmanPolicyControl` at stage `k + s` (`s : ℕ`). -/
@[simp, grind =]
lemma bellmanPolicyControl_add (F : ℕ → X → U → X) (π : ℕ → X → U) (k : ℕ) (x : X) (s : ℕ) :
    bellmanPolicyControl F π k x (k + s) =
      π (k + s) (bellmanPolicyTrajectory F π k x s) := by
  simp [bellmanPolicyControl_def]

/-- Whenever `π` takes values in `Uad`, the realized control sequence `bellmanPolicyControl` is
admissible at every stage `t`. -/
theorem bellmanPolicyControl_mem (F : ℕ → X → U → X) {π : ℕ → X → U} {Uad : ℕ → Set U}
    {N : ℕ} (hπ : ∀ t < N, ∀ z, π t z ∈ Uad t) (k : ℕ) (x : X) {t : ℕ} (ht : t < N) :
    bellmanPolicyControl F π k x t ∈ Uad t := by
  rw [bellmanPolicyControl_def]
  split_ifs <;> exact hπ t ht _

private lemma bellmanPolicyTrajectory_shift (F : ℕ → X → U → X) (π : ℕ → X → U)
    (k : ℕ) (x : X) (r : ℕ) :
    bellmanPolicyTrajectory F π k x (r + 1) =
      bellmanPolicyTrajectory F π (k + 1) (F k x (π k x)) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [bellmanPolicyTrajectory_succ, ih, bellmanPolicyTrajectory_succ,
      show k + (r + 1) = k + 1 + r by omega]

/-- **Dynamic Programming Verification / Sufficiency Principle**: any value-function sub-solution
`V : ℕ → X → ℝ` satisfying `V N z ≤ Φ z` and `V t z ≤ L t z v + V (t + 1) (F t z v)` for all
`t < N` and `v ∈ Uad t` lower-bounds `bellmanTailCost N F L Φ k x u` for every admissible control
sequence `u`. -/
theorem bellmanValue_verification {N : ℕ} {F : ℕ → X → U → X} {L : ℕ → X → U → ℝ} {Φ : X → ℝ}
    {Uad : ℕ → Set U} {V : ℕ → X → ℝ}
    (hTerm : ∀ z, V N z ≤ Φ z)
    (hBellman : ∀ t < N, ∀ z, ∀ v ∈ Uad t, V t z ≤ L t z v + V (t + 1) (F t z v))
    {k : ℕ} (hk : k ≤ N) (x : X) {u : ℕ → U} (hu : ∀ t, k ≤ t → t < N → u t ∈ Uad t) :
    V k x ≤ bellmanTailCost N F L Φ k x u := by
  suffices h : ∀ r : ℕ, ∀ k' ≤ N, N - k' = r → ∀ z,
      (∀ t, k' ≤ t → t < N → u t ∈ Uad t) →
      V k' z ≤ bellmanTailCost N F L Φ k' z u from
    h (N - k) k hk rfl x hu
  intro r
  induction r with
  | zero =>
    intro k' hk' hr z _
    have hkN : k' = N := by omega
    subst hkN
    rw [bellmanTailCost_terminal]
    exact hTerm z
  | succ r ih =>
    intro k' hk' hr z huz
    have hk_lt : k' < N := by omega
    rw [bellmanTailCost_step_of_lt hk_lt]
    have hstep := hBellman k' hk_lt z (u k') (huz k' le_rfl hk_lt)
    have htail := ih (k' + 1) hk_lt (by omega) (F k' z (u k')) fun t ht1 ht2 ↦
      huz t (by omega) ht2
    linarith

/-- Exact cost-to-go evaluation along the closed-loop policy rollout when `V` satisfies the
Bellman equality for `π`. -/
theorem bellmanTailCost_bellmanPolicyControl {N : ℕ} {F : ℕ → X → U → X}
    {L : ℕ → X → U → ℝ} {Φ : X → ℝ} {V : ℕ → X → ℝ} {π : ℕ → X → U}
    (hTerm : ∀ z, V N z = Φ z)
    (hEq : ∀ t < N, ∀ z, V t z = L t z (π t z) + V (t + 1) (F t z (π t z)))
    {k : ℕ} (hk : k ≤ N) (x : X) :
    bellmanTailCost N F L Φ k x (bellmanPolicyControl F π k x) = V k x := by
  suffices h : ∀ r : ℕ, ∀ k' ≤ N, N - k' = r → ∀ z,
      bellmanTailCost N F L Φ k' z (bellmanPolicyControl F π k' z) = V k' z from
    h (N - k) k hk rfl x
  intro r
  induction r with
  | zero =>
    intro k' hk' hr z
    have hkN : k' = N := by omega
    subst hkN
    rw [bellmanTailCost_terminal, hTerm]
  | succ r ih =>
    intro k' hk' hr z
    have hk_lt : k' < N := by omega
    rw [bellmanTailCost_step_of_lt hk_lt]
    have hu0 : bellmanPolicyControl F π k' z k' = π k' z := by
      simpa using bellmanPolicyControl_add F π k' z 0
    have hcongr :
        bellmanTailCost N F L Φ (k' + 1) (F k' z (bellmanPolicyControl F π k' z k'))
            (bellmanPolicyControl F π k' z) =
          bellmanTailCost N F L Φ (k' + 1) (F k' z (π k' z))
            (bellmanPolicyControl F π (k' + 1) (F k' z (π k' z))) := by
      rw [hu0]
      refine bellmanTailCost_congr F L Φ (F k' z (π k' z)) fun t ht1 _ ↦ ?_
      have ht_add : t = k' + (t - k') := by omega
      have ht_add1 : t = (k' + 1) + (t - (k' + 1)) := by omega
      have hsub : t - k' = (t - (k' + 1)) + 1 := by omega
      conv_lhs => rw [ht_add, bellmanPolicyControl_add, hsub, bellmanPolicyTrajectory_shift]
      conv_rhs => rw [ht_add1, bellmanPolicyControl_add]
      rw [← hsub, ← ht_add, ← ht_add1]
    rw [hcongr, ih (k' + 1) hk_lt (by omega) (F k' z (π k' z)), hu0, ← hEq k' hk_lt z]

/-- **Dynamic Programming Optimality Principle**: if `V` is a Bellman sub-solution and feedback
policy `π` is admissible and attains equality in the Bellman equation at every stage `t < N`, then
the closed-loop rollout `bellmanPolicyControl F π k x` achieves value `V k x` and minimizes
`bellmanTailCost` over all admissible open-loop control sequences. -/
theorem bellmanPolicy_optimal {N : ℕ} {F : ℕ → X → U → X} {L : ℕ → X → U → ℝ} {Φ : X → ℝ}
    {Uad : ℕ → Set U} {V : ℕ → X → ℝ} {π : ℕ → X → U}
    (hTerm : ∀ z, V N z = Φ z)
    (hBellman : ∀ t < N, ∀ z, ∀ v ∈ Uad t, V t z ≤ L t z v + V (t + 1) (F t z v))
    (hPol : ∀ t < N, ∀ z, π t z ∈ Uad t ∧ V t z = L t z (π t z) + V (t + 1) (F t z (π t z)))
    {k : ℕ} (hk : k ≤ N) (x : X) {u : ℕ → U} (hu : ∀ t, k ≤ t → t < N → u t ∈ Uad t) :
    bellmanTailCost N F L Φ k x (bellmanPolicyControl F π k x) = V k x ∧
      bellmanTailCost N F L Φ k x (bellmanPolicyControl F π k x) ≤
        bellmanTailCost N F L Φ k x u := by
  have heval : bellmanTailCost N F L Φ k x (bellmanPolicyControl F π k x) = V k x :=
    bellmanTailCost_bellmanPolicyControl hTerm (fun t ht z ↦ (hPol t ht z).2) hk x
  refine ⟨heval, ?_⟩
  rw [heval]
  exact bellmanValue_verification (fun z ↦ (hTerm z).le) hBellman hk x hu

/-- Lower bound linking `bellmanValue` to every admissible `bellmanTailCost` under nonempty control
sets and uniform lower bounds on stage and terminal costs. -/
theorem bellmanValue_le_bellmanTailCost {N : ℕ} {F : ℕ → X → U → X} {L : ℕ → X → U → ℝ}
    {Φ : X → ℝ} {Uad : ℕ → Set U} (hUad : ∀ t < N, (Uad t).Nonempty)
    {cL cΦ : ℝ} (hL : ∀ t < N, ∀ z, ∀ v ∈ Uad t, cL ≤ L t z v) (hΦ : ∀ z, cΦ ≤ Φ z)
    {k : ℕ} (hk : k ≤ N) (x : X) {u : ℕ → U} (hu : ∀ t, k ≤ t → t < N → u t ∈ Uad t) :
    bellmanValue N F L Φ k x Uad ≤ bellmanTailCost N F L Φ k x u :=
  bellmanValue_verification
    (fun z ↦ by rw [bellmanValue_terminal])
    (fun t ht z _ hv ↦
      bellmanValue_le_step ht F L Φ z Uad (bddBelow_bellmanStep hUad hL hΦ ht z) hv)
    hk x hu

/-- **Exact Dynamic Programming Principle**: under nonempty control space `U`, nonempty admissible
control sets `Uad t`, and uniform lower bounds on `L` and `Φ`, the backward-recursive `bellmanValue`
equals the global infimum of `bellmanTailCost` over all admissible open-loop control sequences. -/
theorem bellmanValue_eq_sInf_bellmanTailCost [Nonempty U] {N : ℕ} {F : ℕ → X → U → X}
    {L : ℕ → X → U → ℝ} {Φ : X → ℝ} {Uad : ℕ → Set U} (hUad : ∀ t < N, (Uad t).Nonempty)
    {cL cΦ : ℝ} (hL : ∀ t < N, ∀ z, ∀ v ∈ Uad t, cL ≤ L t z v) (hΦ : ∀ z, cΦ ≤ Φ z)
    {k : ℕ} (hk : k ≤ N) (x : X) :
    bellmanValue N F L Φ k x Uad =
      sInf (bellmanTailCost N F L Φ k x ''
        {u : ℕ → U | ∀ t, k ≤ t → t < N → u t ∈ Uad t}) := by
  classical
  let S : ℕ → Set (ℕ → U) := fun m ↦ {u : ℕ → U | ∀ t, m ≤ t → t < N → u t ∈ Uad t}
  let uDef : ℕ → U := fun t ↦ if ht : t < N then (hUad t ht).some else Classical.arbitrary U
  have huDef : ∀ m, uDef ∈ S m := fun m t _ ht ↦ by
    simp only [uDef, ht, ↓reduceDIte]
    exact (hUad t ht).some_mem
  have hle : bellmanValue N F L Φ k x Uad ≤ sInf (bellmanTailCost N F L Φ k x '' S k) := by
    refine le_csInf ⟨_, ⟨uDef, huDef k, rfl⟩⟩ ?_
    rintro y ⟨u, hu, rfl⟩
    exact bellmanValue_le_bellmanTailCost hUad hL hΦ hk x hu
  have hge : sInf (bellmanTailCost N F L Φ k x '' S k) ≤ bellmanValue N F L Φ k x Uad := by
    have happrox : ∀ r : ℕ, ∀ m ≤ N, N - m = r → ∀ z : X, ∀ ε : ℝ, 0 < ε →
        ∃ u ∈ S m, bellmanTailCost N F L Φ m z u < bellmanValue N F L Φ m z Uad + ε := by
      intro r
      induction r with
      | zero =>
        intro m hm hr z ε hε
        have hmN : m = N := by omega
        subst m
        refine ⟨uDef, huDef N, ?_⟩
        rw [bellmanTailCost_terminal, bellmanValue_terminal]
        linarith
      | succ r ih =>
        intro m hm hr z ε hε
        have hm_lt : m < N := by omega
        let f : U → ℝ := fun v ↦ L m z v + bellmanValue N F L Φ (m + 1) (F m z v) Uad
        have hstep_eq : bellmanValue N F L Φ m z Uad = sInf (f '' Uad m) :=
          bellmanValue_step_of_lt N F L Φ hm_lt z Uad
        obtain ⟨v₀, hv₀⟩ := hUad m hm_lt
        have hne : (f '' Uad m).Nonempty := ⟨f v₀, v₀, hv₀, rfl⟩
        have hlt : sInf (f '' Uad m) < bellmanValue N F L Φ m z Uad + ε / 2 := by
          rw [hstep_eq]
          linarith
        obtain ⟨_, ⟨v, hv, rfl⟩, hfv⟩ := exists_lt_of_csInf_lt hne hlt
        obtain ⟨u₁, hu₁, htail⟩ := ih (m + 1) hm_lt (by omega) (F m z v) (ε / 2) (by linarith)
        let u : ℕ → U := fun t ↦ if t = m then v else u₁ t
        refine ⟨u, ?_, ?_⟩
        · intro t htm htN
          by_cases htm_eq : t = m
          · subst htm_eq; simpa [u] using hv
          · simp only [u, htm_eq, ↓reduceIte]
            exact hu₁ t (by omega) htN
        · have hcongr :
              bellmanTailCost N F L Φ (m + 1) (F m z v) u =
                bellmanTailCost N F L Φ (m + 1) (F m z v) u₁ := by
            refine bellmanTailCost_congr F L Φ (F m z v) fun t ht1 _ ↦ ?_
            have hne_m : t ≠ m := by omega
            simp [u, hne_m]
          rw [bellmanTailCost_step_of_lt hm_lt]
          have hum : u m = v := by simp [u]
          rw [hum, hcongr]
          dsimp only [f] at hfv
          linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u, hu, hcost⟩ := happrox (N - k) k hk rfl x ε hε
    have hbdd : BddBelow (bellmanTailCost N F L Φ k x '' S k) :=
      ⟨bellmanValue N F L Φ k x Uad, fun y hy ↦ by
        obtain ⟨u', hu', rfl⟩ := hy
        exact bellmanValue_le_bellmanTailCost hUad hL hΦ hk x hu'⟩
    exact (csInf_le hbdd ⟨u, hu, rfl⟩).trans hcost.le
  exact le_antisymm hle hge

/-- Uniqueness identification: any value function `V` attained by an admissible Bellman-optimal
feedback policy `π` coincides with `bellmanValue` under uniform lower bounds on `L` and `Φ`. -/
theorem bellmanValue_eq_of_policy {N : ℕ} {F : ℕ → X → U → X} {L : ℕ → X → U → ℝ} {Φ : X → ℝ}
    {Uad : ℕ → Set U} (hUad : ∀ t < N, (Uad t).Nonempty)
    {cL cΦ : ℝ} (hL : ∀ t < N, ∀ z, ∀ v ∈ Uad t, cL ≤ L t z v) (hΦ : ∀ z, cΦ ≤ Φ z)
    {V : ℕ → X → ℝ} {π : ℕ → X → U}
    (hTerm : ∀ z, V N z = Φ z)
    (hBellman : ∀ t < N, ∀ z, ∀ v ∈ Uad t, V t z ≤ L t z v + V (t + 1) (F t z v))
    (hPol : ∀ t < N, ∀ z, π t z ∈ Uad t ∧ V t z = L t z (π t z) + V (t + 1) (F t z (π t z)))
    {k : ℕ} (hk : k ≤ N) (x : X) :
    V k x = bellmanValue N F L Φ k x Uad := by
  have h1 : bellmanValue N F L Φ k x Uad ≤ V k x := by
    have hmem : ∀ t, k ≤ t → t < N → bellmanPolicyControl F π k x t ∈ Uad t :=
      fun t _ ht ↦ bellmanPolicyControl_mem F (fun s hs z ↦ (hPol s hs z).1) k x ht
    have hev := (bellmanPolicy_optimal hTerm hBellman hPol hk x hmem).1
    rw [← hev]
    exact bellmanValue_le_bellmanTailCost hUad hL hΦ hk x hmem
  have h2 : V k x ≤ bellmanValue N F L Φ k x Uad := by
    suffices h : ∀ r : ℕ, ∀ m ≤ N, N - m = r → ∀ z,
        V m z ≤ bellmanValue N F L Φ m z Uad from
      h (N - k) k hk rfl x
    intro r
    induction r with
    | zero =>
      intro m hm hr z
      have hmN : m = N := by omega
      subst hmN
      rw [hTerm, bellmanValue_terminal]
    | succ r ih =>
      intro m hm hr z
      have hm_lt : m < N := by omega
      rw [bellmanValue_step_of_lt N F L Φ hm_lt z Uad]
      obtain ⟨v₀, hv₀⟩ := hUad m hm_lt
      refine le_csInf ⟨_, ⟨v₀, hv₀, rfl⟩⟩ ?_
      rintro y ⟨v, hv, rfl⟩
      exact (hBellman m hm_lt z v hv).trans (add_le_add_right (ih (m + 1) hm_lt (by omega) _) _)
  exact le_antisymm h2 h1

end BellmanDynamicProgramming


end Papers.arxiv_2202_12158
