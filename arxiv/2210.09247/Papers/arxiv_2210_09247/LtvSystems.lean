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

public import PaperLib.Optimization.Control.Controllability.DiscreteTimeVarying
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Linear Time-Varying Discrete-Time Systems, Global Linear Flatness, and Reachability

This module develops the discrete-time theory of linear time-varying (LTV) systems over
$\mathbb{Z}$, global linear flatness, uniform reachability, and a repaired non-reachability
criterion:

1. **LTV discrete-time systems over $\mathbb{Z}$**: instantiates the canonical discrete-time LTV
   rollout `Matrix.discreteTimeVaryingRollout`, state-transition matrix
   `Matrix.discreteTimeVaryingTransition`, variation of constants, trajectory predicate
   `Matrix.IsDiscreteLinearTrajectory`, and reachability predicates
   (`Matrix.IsDiscreteLinearSteerableBetween`, `Matrix.IsUniformlyDiscreteLinearReachable`,
   `Matrix.IsDiscreteLinearReachable`) from
   `PaperLib.Optimization.Control.Controllability.DiscreteTimeVarying`.
2. **Flat-output jet spaces and global linear flatness**: `FlatJet`, `FlatStateJet`, shift
   projections `flatJetToStateJet` and `shiftFlatStateJet`, trajectory jet evaluators
   `flatJetTraj` and `flatStateJetTraj`, global linear flatness `IsLinearFlatOutput` and
   `IsLinearFlat`, unique coefficient decompositions (`linearMap_shiftCoord_eq_sum`,
   `flatStateJetLinearMap_eq_sum`, `flatJetLinearMap_eq_sum`), state-parameterization
   surjectivity (`IsLinearFlatOutput.surjective_paramState`) via forward/backward extension
   inversion, and uniform finite-horizon reachability
   (`IsLinearFlatOutput.isUniformlyLinearReachable`, `IsLinearFlat.isUniformlyLinearReachable`,
   `IsLinearFlat.isLinearReachable`).
3. **Repaired non-reachability criterion and time-varying counterexample**: recalls the
   adjacent-step annihilation obstruction $A(k+1) B(k) = 0$ from
   `PaperLib.Optimization.Control.Controllability.DiscreteTimeVarying`, proves non-flatness
   `not_isLinearFlat_of_mul_succ_eq_zero`, and constructs an explicit $2$-state $1$-input
   $2$-periodic LTV witness satisfying $A(k) B(k) = 0$ for all $k \in \mathbb{Z}$ that is
   nonetheless submersive of rank $2$, $2$-step uniformly reachable, and globally linearly flat
   (`exists_submersive_reachable_flat_ltv_with_A_mul_B_eq_zero`).

## Main declarations

- `Papers.arxiv_2210_09247.ltvStep`, `Papers.arxiv_2210_09247.ltvRollout`,
  `Papers.arxiv_2210_09247.ltvStateTransition`,
  `Papers.arxiv_2210_09247.ltvRollout_eq_stateTransition_add_sum`,
  `Papers.arxiv_2210_09247.IsLinearTrajectory`,
  `Papers.arxiv_2210_09247.IsLinearSteerableBetween`,
  `Papers.arxiv_2210_09247.IsUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.IsLinearReachable`,
  `Papers.arxiv_2210_09247.IsUniformlyLinearReachable.isLinearReachable`.
- `Papers.arxiv_2210_09247.FlatJet`, `Papers.arxiv_2210_09247.FlatStateJet`,
  `Papers.arxiv_2210_09247.flatJetToStateJet`, `Papers.arxiv_2210_09247.shiftFlatStateJet`,
  `Papers.arxiv_2210_09247.flatJetTraj`, `Papers.arxiv_2210_09247.flatStateJetTraj`,
  `Papers.arxiv_2210_09247.IsLinearFlatOutput`, `Papers.arxiv_2210_09247.IsLinearFlat`,
  `Papers.arxiv_2210_09247.IsLinearFlatOutput.surjective_paramState`,
  `Papers.arxiv_2210_09247.IsLinearFlatOutput.trajectoryEquiv`,
  `Papers.arxiv_2210_09247.IsLinearFlatOutput.isUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.IsLinearFlat.isUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.IsLinearFlat.isLinearReachable`,
  `Papers.arxiv_2210_09247.linearMap_shiftCoord_eq_sum`,
  `Papers.arxiv_2210_09247.flatStateJetLinearMap_eq_sum`,
  `Papers.arxiv_2210_09247.flatJetLinearMap_eq_sum`.
- `Papers.arxiv_2210_09247.ltvRollout_zero_of_mul_succ_eq_zero`,
  `Papers.arxiv_2210_09247.not_isLinearSteerableBetween_of_mul_succ_eq_zero`,
  `Papers.arxiv_2210_09247.not_isUniformlyLinearReachable_of_mul_succ_eq_zero`,
  `Papers.arxiv_2210_09247.not_isLinearFlat_of_mul_succ_eq_zero`,
  `Papers.arxiv_2210_09247.exists_submersive_reachable_flat_ltv_with_A_mul_B_eq_zero`.

## Source correspondence

Formalizes the linear time-varying discrete-time theory from `arXiv:2210.09247v1` (`IFAC_2023.tex`):
- `eq:sys_lin_traj`, `eq:Delta_zeta` (lines 364–408): `Papers.arxiv_2210_09247.ltvStep`,
  `Papers.arxiv_2210_09247.ltvRollout`, `Papers.arxiv_2210_09247.ltvStateTransition`,
  `Papers.arxiv_2210_09247.ltvRollout_eq_stateTransition_add_sum`,
  `Papers.arxiv_2210_09247.IsLinearTrajectory`,
  `Papers.arxiv_2210_09247.IsLinearSteerableBetween`,
  `Papers.arxiv_2210_09247.IsUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.IsLinearReachable`,
  `Papers.arxiv_2210_09247.IsUniformlyLinearReachable.isLinearReachable`.
- `eq:flat_output_linear`, `eq:flat_parameterization_linear` (lines 375–420, 754–757):
  `Papers.arxiv_2210_09247.FlatJet`, `Papers.arxiv_2210_09247.FlatStateJet`,
  `Papers.arxiv_2210_09247.flatJetToStateJet`, `Papers.arxiv_2210_09247.shiftFlatStateJet`,
  `Papers.arxiv_2210_09247.flatJetTraj`, `Papers.arxiv_2210_09247.flatStateJetTraj`,
  `Papers.arxiv_2210_09247.IsLinearFlatOutput`, `Papers.arxiv_2210_09247.IsLinearFlat`,
  `Papers.arxiv_2210_09247.IsLinearFlatOutput.surjective_paramState`,
  `Papers.arxiv_2210_09247.IsLinearFlatOutput.isUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.IsLinearFlat.isUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.IsLinearFlat.isLinearReachable`,
  `Papers.arxiv_2210_09247.linearMap_shiftCoord_eq_sum`,
  `Papers.arxiv_2210_09247.flatStateJetLinearMap_eq_sum`,
  `Papers.arxiv_2210_09247.flatJetLinearMap_eq_sum`.
- Non-reachability criterion and time-varying example (lines 739–747):
  `Papers.arxiv_2210_09247.ltvRollout_zero_of_mul_succ_eq_zero`,
  `Papers.arxiv_2210_09247.not_isLinearSteerableBetween_of_mul_succ_eq_zero`,
  `Papers.arxiv_2210_09247.not_isUniformlyLinearReachable_of_mul_succ_eq_zero`,
  `Papers.arxiv_2210_09247.not_isLinearFlat_of_mul_succ_eq_zero`,
  `Papers.arxiv_2210_09247.exists_submersive_reachable_flat_ltv_with_A_mul_B_eq_zero`.

## Formalization Notes

In `arXiv:2210.09247v1` (`IFAC_2023.tex`, lines 740–743), the non-reachability of the linearized
time-varying system is deduced from the same-step identity $A(k) B(k) = 0$ for all $k$. For
general linear time-varying systems over $\mathbb{Z}$, $A(k) B(k) = 0$ alone does not imply
non-reachability or non-flatness
(`Papers.arxiv_2210_09247.exists_submersive_reachable_flat_ltv_with_A_mul_B_eq_zero`). The
sufficient annihilation condition collapsing zero-state rollouts to $\mathrm{im}(B(k_0 + N - 1))$
is the adjacent-step identity $A(k + 1) B(k) = 0$
(`Papers.arxiv_2210_09247.ltvRollout_zero_of_mul_succ_eq_zero`,
`Papers.arxiv_2210_09247.not_isLinearSteerableBetween_of_mul_succ_eq_zero`), which also holds for
the linearized system in lines 731–739.
-/

@[expose] public section

namespace Papers.arxiv_2210_09247

open scoped Matrix

/-! ### 1. Linear Time-Varying (LTV) discrete-time systems over `ℤ` -/

section LtvSystems

/-- One-step update map $x(k + 1) = A(k) x(k) + B(k) u(k)$ for a linear time-varying
discrete-time system over $\mathbb{Z}$. -/
abbrev ltvStep {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (k : ℤ) (x : Fin n → ℝ)
    (u : ℤ → Fin m → ℝ) : Fin n → ℝ :=
  Matrix.discreteTimeVaryingStep A B k x u

/-- Function-level definitional identity for `ltvStep`. -/
theorem ltvStep_def {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) :
    ltvStep A B = fun k x u ↦ A k *ᵥ x + B k *ᵥ u k :=
  Matrix.discreteTimeVaryingStep_def A B

/-- Pointwise evaluation of `ltvStep`. -/
theorem ltvStep_apply {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (k : ℤ) (x : Fin n → ℝ)
    (u : ℤ → Fin m → ℝ) :
    ltvStep A B k x u = A k *ᵥ x + B k *ᵥ u k :=
  Matrix.discreteTimeVaryingStep_apply A B k x u

/-- Forward rollout $x(k_0 + d)$ starting at time $k_0 \in \mathbb{Z}$ from state $x_0$
under input sequence $u : \mathbb{Z} \to \mathbb{R}^m$. -/
abbrev ltvRollout {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (k₀ : ℤ) (x₀ : Fin n → ℝ)
    (u : ℤ → Fin m → ℝ) : ℕ → Fin n → ℝ :=
  Matrix.discreteTimeVaryingRollout A B k₀ x₀ u

/-- Structural recursion characterization of `ltvRollout`. -/
theorem ltvRollout_def {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (k₀ : ℤ) (x₀ : Fin n → ℝ)
    (u : ℤ → Fin m → ℝ) :
    ltvRollout A B k₀ x₀ u = Nat.rec x₀ (fun d xd ↦ ltvStep A B (k₀ + d) xd u) :=
  Matrix.discreteTimeVaryingRollout_def A B k₀ x₀ u

/-- At step `0`, `ltvRollout` equals the initial state `x₀`. -/
theorem ltvRollout_zero {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (k₀ : ℤ) (x₀ : Fin n → ℝ)
    (u : ℤ → Fin m → ℝ) :
    ltvRollout A B k₀ x₀ u 0 = x₀ :=
  Matrix.discreteTimeVaryingRollout_zero A B k₀ x₀ u

/-- One-step recurrence for `ltvRollout`:
$x(k_0 + d + 1) = A(k_0 + d) x(k_0 + d) + B(k_0 + d) u(k_0 + d)$. -/
theorem ltvRollout_succ {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (k₀ : ℤ) (x₀ : Fin n → ℝ)
    (u : ℤ → Fin m → ℝ) (d : ℕ) :
    ltvRollout A B k₀ x₀ u (d + 1) =
      A (k₀ + d) *ᵥ ltvRollout A B k₀ x₀ u d + B (k₀ + d) *ᵥ u (k₀ + d) :=
  Matrix.discreteTimeVaryingRollout_succ A B k₀ x₀ u d

/-- State-transition matrix $\Phi(k_0 + d, k_0) = A(k_0 + d - 1) \cdots A(k_0)$ for
`A : ℤ → Matrix (Fin n) (Fin n) ℝ`, defined recursively by $\Phi(k_0, k_0) = I$ and
$\Phi(k_0 + d + 1, k_0) = A(k_0 + d) \Phi(k_0 + d, k_0)$. -/
abbrev ltvStateTransition {n : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (k₀ : ℤ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ :=
  Matrix.discreteTimeVaryingTransition A k₀

/-- Structural recursion characterization of `ltvStateTransition`. -/
theorem ltvStateTransition_def {n : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (k₀ : ℤ) :
    ltvStateTransition A k₀ = Nat.rec 1 (fun d Φd ↦ A (k₀ + d) * Φd) :=
  Matrix.discreteTimeVaryingTransition_def A k₀

/-- At duration `0`, `ltvStateTransition` equals the identity matrix `1`. -/
theorem ltvStateTransition_zero {n : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (k₀ : ℤ) :
    ltvStateTransition A k₀ 0 = 1 :=
  Matrix.discreteTimeVaryingTransition_zero A k₀

/-- One-step left-multiplication recurrence for `ltvStateTransition`. -/
theorem ltvStateTransition_succ {n : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (k₀ : ℤ) (d : ℕ) :
    ltvStateTransition A k₀ (d + 1) = A (k₀ + d) * ltvStateTransition A k₀ d :=
  Matrix.discreteTimeVaryingTransition_succ A k₀ d

/-- Right-factor recurrence for `ltvStateTransition`:
$\Phi(k_0 + d + 1, k_0) = \Phi(k_0 + d + 1, k_0 + 1) A(k_0)$. -/
theorem ltvStateTransition_succ_right {n : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (k₀ : ℤ) (d : ℕ) :
    ltvStateTransition A k₀ (d + 1) = ltvStateTransition A (k₀ + 1) d * A k₀ :=
  Matrix.discreteTimeVaryingTransition_succ_right A k₀ d

/-- Cocycle (semigroup) composition law for `ltvStateTransition`:
$\Phi(k_0 + p + q, k_0 + p) \Phi(k_0 + p, k_0) = \Phi(k_0 + p + q, k_0)$. -/
theorem ltvStateTransition_add {n : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (k₀ : ℤ) (p q : ℕ) :
    ltvStateTransition A (k₀ + p) q * ltvStateTransition A k₀ p =
      ltvStateTransition A k₀ (p + q) :=
  Matrix.discreteTimeVaryingTransition_add A k₀ p q

/-- From zero initial state and zero control, `ltvRollout` stays zero. -/
theorem ltvRollout_zero_init_zero_control {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (k₀ : ℤ) (d : ℕ) :
    ltvRollout A B k₀ 0 0 d = 0 :=
  Matrix.discreteTimeVaryingRollout_zero_init_zero_control A B k₀ d

/-- Joint additivity of `ltvRollout` in initial state and control sequence. -/
theorem ltvRollout_add {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (k₀ : ℤ) (x₀ y₀ : Fin n → ℝ) (u v : ℤ → Fin m → ℝ) (d : ℕ) :
    ltvRollout A B k₀ (x₀ + y₀) (u + v) d =
      ltvRollout A B k₀ x₀ u d + ltvRollout A B k₀ y₀ v d :=
  Matrix.discreteTimeVaryingRollout_add A B k₀ x₀ y₀ u v d

/-- Joint scalar homogeneity of `ltvRollout` in initial state and control. -/
theorem ltvRollout_smul {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (k₀ : ℤ) (c : ℝ) (x₀ : Fin n → ℝ) (u : ℤ → Fin m → ℝ) (d : ℕ) :
    ltvRollout A B k₀ (c • x₀) (c • u) d = c • ltvRollout A B k₀ x₀ u d :=
  Matrix.discreteTimeVaryingRollout_smul A B k₀ c x₀ u d

/-- Joint negation of `ltvRollout` in initial state and control sequence. -/
theorem ltvRollout_neg {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (k₀ : ℤ) (x₀ : Fin n → ℝ) (u : ℤ → Fin m → ℝ) (d : ℕ) :
    ltvRollout A B k₀ (-x₀) (-u) d = -ltvRollout A B k₀ x₀ u d :=
  Matrix.discreteTimeVaryingRollout_neg A B k₀ x₀ u d

/-- Joint subtraction of `ltvRollout` in initial state and control sequence. -/
theorem ltvRollout_sub {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (k₀ : ℤ) (x₀ y₀ : Fin n → ℝ) (u v : ℤ → Fin m → ℝ) (d : ℕ) :
    ltvRollout A B k₀ (x₀ - y₀) (u - v) d =
      ltvRollout A B k₀ x₀ u d - ltvRollout A B k₀ y₀ v d :=
  Matrix.discreteTimeVaryingRollout_sub A B k₀ x₀ y₀ u v d

/-- Superposition decomposition of `ltvRollout` into unforced response plus
zero-initial-state forced response. -/
theorem ltvRollout_eq_zero_control_add_zero_init {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (k₀ : ℤ) (x₀ : Fin n → ℝ) (u : ℤ → Fin m → ℝ) (d : ℕ) :
    ltvRollout A B k₀ x₀ u d =
      ltvRollout A B k₀ x₀ 0 d + ltvRollout A B k₀ 0 u d :=
  Matrix.discreteTimeVaryingRollout_eq_zero_control_add_zero_init A B k₀ x₀ u d

/-- Causality of `ltvRollout`: step `N` depends only on `u (k₀ + d)` for
`d < N`. -/
theorem ltvRollout_congr {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {k₀ : ℤ} {x₀ : Fin n → ℝ} {u v : ℤ → Fin m → ℝ} {N : ℕ}
    (huv : ∀ d < N, u (k₀ + d) = v (k₀ + d)) :
    ltvRollout A B k₀ x₀ u N = ltvRollout A B k₀ x₀ v N :=
  Matrix.discreteTimeVaryingRollout_congr huv

/-- Time-shift semigroup law for `ltvRollout`. -/
theorem ltvRollout_add_time {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (k₀ : ℤ) (x₀ : Fin n → ℝ) (u : ℤ → Fin m → ℝ) (p q : ℕ) :
    ltvRollout A B k₀ x₀ u (p + q) =
      ltvRollout A B (k₀ + p) (ltvRollout A B k₀ x₀ u p) u q :=
  Matrix.discreteTimeVaryingRollout_add_time A B k₀ x₀ u p q

/-- Unforced rollout equals the state-transition matrix applied to `x₀`. -/
theorem ltvRollout_zero_control {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (k₀ : ℤ) (x₀ : Fin n → ℝ) (d : ℕ) :
    ltvRollout A B k₀ x₀ 0 d = ltvStateTransition A k₀ d *ᵥ x₀ :=
  Matrix.discreteTimeVaryingRollout_zero_control A B k₀ x₀ d

/-- Discrete-time LTV variation-of-constants formula:
`ltvRollout A B k₀ x₀ u N =`
`Φ(k₀ + N, k₀) x₀ + ∑ d < N, Φ(k₀ + N, k₀ + d + 1) B(k₀ + d) u(k₀ + d)`. -/
theorem ltvRollout_eq_stateTransition_add_sum {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (k₀ : ℤ) (x₀ : Fin n → ℝ) (u : ℤ → Fin m → ℝ) (N : ℕ) :
    ltvRollout A B k₀ x₀ u N =
      ltvStateTransition A k₀ N *ᵥ x₀ +
        ∑ d ∈ Finset.range N,
          (ltvStateTransition A (k₀ + d + 1) (N - 1 - d) * B (k₀ + d)) *ᵥ u (k₀ + d) :=
  Matrix.discreteTimeVaryingRollout_eq_transition_add_sum A B k₀ x₀ u N

/-- Full-line trajectory predicate on $\mathbb{Z}$ for the LTV system
$x(k + 1) = A(k) x(k) + B(k) u(k)$. -/
abbrev IsLinearTrajectory {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (x : ℤ → Fin n → ℝ)
    (u : ℤ → Fin m → ℝ) : Prop :=
  Matrix.IsDiscreteLinearTrajectory A B x u

/-- Definitional identity for `IsLinearTrajectory`. -/
theorem isLinearTrajectory_def {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (x : ℤ → Fin n → ℝ)
    (u : ℤ → Fin m → ℝ) :
    IsLinearTrajectory A B x u = (∀ k : ℤ, x (k + 1) = A k *ᵥ x k + B k *ᵥ u k) :=
  Matrix.isDiscreteLinearTrajectory_def A B x u

/-- Characterization of `IsLinearTrajectory`. -/
theorem isLinearTrajectory_iff {n m : ℕ} {A : ℤ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℤ → Matrix (Fin n) (Fin m) ℝ} {x : ℤ → Fin n → ℝ}
    {u : ℤ → Fin m → ℝ} :
    IsLinearTrajectory A B x u ↔ ∀ k : ℤ, x (k + 1) = A k *ᵥ x k + B k *ᵥ u k :=
  Matrix.isDiscreteLinearTrajectory_iff

/-- Every `IsLinearTrajectory` agrees with `ltvRollout`
at all future times $k_0 + d$ ($d \in \mathbb{N}$). -/
theorem IsLinearTrajectory.eq_ltvRollout {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (h : IsLinearTrajectory A B x u) (k₀ : ℤ) (d : ℕ) :
    x (k₀ + d) = ltvRollout A B k₀ (x k₀) u d :=
  Matrix.IsDiscreteLinearTrajectory.eq_discreteTimeVaryingRollout h k₀ d

/-- Equivalence between `IsLinearTrajectory` and forward rollout agreement
from every base time $k_0 \in \mathbb{Z}$. -/
theorem isLinearTrajectory_iff_forall_ltvRollout {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} :
    IsLinearTrajectory A B x u ↔
      ∀ (k₀ : ℤ) (d : ℕ), x (k₀ + d) = ltvRollout A B k₀ (x k₀) u d :=
  Matrix.isDiscreteLinearTrajectory_iff_forall_rollout

/-- Exact state-to-state steerability between times `k_i` and `k_f` ($k_i \le k_f$) for `(A, B)`. -/
abbrev IsLinearSteerableBetween {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (k_i k_f : ℤ) : Prop :=
  Matrix.IsDiscreteLinearSteerableBetween A B k_i k_f

/-- Definitional identity for `IsLinearSteerableBetween`. -/
theorem isLinearSteerableBetween_def {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (k_i k_f : ℤ) :
    IsLinearSteerableBetween A B k_i k_f =
      (k_i ≤ k_f ∧ ∀ x_i x_f : Fin n → ℝ, ∃ u : ℤ → Fin m → ℝ,
        ltvRollout A B k_i x_i u (k_f - k_i).toNat = x_f) :=
  Matrix.isDiscreteLinearSteerableBetween_def A B k_i k_f

/-- Characterization of `IsLinearSteerableBetween`. -/
theorem isLinearSteerableBetween_iff {n m : ℕ} {A : ℤ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℤ → Matrix (Fin n) (Fin m) ℝ} {k_i k_f : ℤ} :
    IsLinearSteerableBetween A B k_i k_f ↔
      k_i ≤ k_f ∧ ∀ x_i x_f : Fin n → ℝ, ∃ u : ℤ → Fin m → ℝ,
        ltvRollout A B k_i x_i u (k_f - k_i).toNat = x_f :=
  Matrix.isDiscreteLinearSteerableBetween_iff

/-- Uniform finite-horizon reachability: there exists $r \in \mathbb{N}$ such that `(A, B)` is
steerable between any $k_i, k_f \in \mathbb{Z}$ with $k_i + r \le k_f$. -/
abbrev IsUniformlyLinearReachable {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Matrix.IsUniformlyDiscreteLinearReachable A B

/-- Definitional identity for `IsUniformlyLinearReachable`. -/
theorem isUniformlyLinearReachable_def {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) :
    IsUniformlyLinearReachable A B =
      (∃ r : ℕ, ∀ k_i k_f : ℤ, k_i + (r : ℤ) ≤ k_f →
        IsLinearSteerableBetween A B k_i k_f) :=
  Matrix.isUniformlyDiscreteLinearReachable_def A B

/-- Characterization of `IsUniformlyLinearReachable`. -/
theorem isUniformlyLinearReachable_iff {n m : ℕ} {A : ℤ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℤ → Matrix (Fin n) (Fin m) ℝ} :
    IsUniformlyLinearReachable A B ↔
      ∃ r : ℕ, ∀ k_i k_f : ℤ, k_i + (r : ℤ) ≤ k_f →
        IsLinearSteerableBetween A B k_i k_f :=
  Matrix.isUniformlyDiscreteLinearReachable_iff

/-- Pointwise reachability from every initial time $k_i \in \mathbb{Z}$ in some finite number
of steps $N \in \mathbb{N}$. -/
abbrev IsLinearReachable {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Matrix.IsDiscreteLinearReachable A B

/-- Definitional identity for `IsLinearReachable`. -/
theorem isLinearReachable_def {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) :
    IsLinearReachable A B =
      (∀ k_i : ℤ, ∀ x_i x_f : Fin n → ℝ, ∃ N : ℕ, ∃ u : ℤ → Fin m → ℝ,
        ltvRollout A B k_i x_i u N = x_f) :=
  Matrix.isDiscreteLinearReachable_def A B

/-- Characterization of `IsLinearReachable`. -/
theorem isLinearReachable_iff {n m : ℕ} {A : ℤ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℤ → Matrix (Fin n) (Fin m) ℝ} :
    IsLinearReachable A B ↔
      ∀ k_i : ℤ, ∀ x_i x_f : Fin n → ℝ, ∃ N : ℕ, ∃ u : ℤ → Fin m → ℝ,
        ltvRollout A B k_i x_i u N = x_f :=
  Matrix.isDiscreteLinearReachable_iff

/-- Uniform finite-horizon linear reachability implies linear reachability. -/
theorem IsUniformlyLinearReachable.isLinearReachable {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (h : IsUniformlyLinearReachable A B) : IsLinearReachable A B :=
  Matrix.IsUniformlyDiscreteLinearReachable.isDiscreteLinearReachable h

end LtvSystems

/-! ### 2. Flat-output jet spaces and global linear flatness -/

section LinearFlatness

/-- Full flat-output jet space `(j : Fin m) → Fin (r j + 1) → ℝ` containing shifts
`0, ..., r j` of each flat-output component `j`. -/
abbrev FlatJet (m : ℕ) (r : Fin m → ℕ) : Type := (j : Fin m) → Fin (r j + 1) → ℝ

/-- Truncated flat-output jet space `(j : Fin m) → Fin (r j) → ℝ` containing shifts
`0, ..., r j - 1` of each flat-output component `j` used to parameterize states. -/
abbrev FlatStateJet (m : ℕ) (r : Fin m → ℕ) : Type := (j : Fin m) → Fin (r j) → ℝ

/-- Continuous linear truncation `FlatJet m r →L[ℝ] FlatStateJet m r` retaining shifts
`0, ..., r j - 1`. -/
def flatJetToStateJet {m : ℕ} {r : Fin m → ℕ} : FlatJet m r →L[ℝ] FlatStateJet m r where
  toFun y j a := y j a.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a.castSucc).comp (continuous_apply j)

/-- Function-level definitional identity for `flatJetToStateJet`. -/
theorem flatJetToStateJet_def {m : ℕ} {r : Fin m → ℕ} :
    (flatJetToStateJet : FlatJet m r → FlatStateJet m r) =
      fun y j a ↦ y j a.castSucc := rfl

/-- Pointwise evaluation of `flatJetToStateJet`. -/
@[simp, grind =]
lemma flatJetToStateJet_apply {m : ℕ} {r : Fin m → ℕ} (y : FlatJet m r)
    (j : Fin m) (a : Fin (r j)) :
    flatJetToStateJet y j a = y j a.castSucc := rfl

/-- Continuous linear forward shift `FlatJet m r →L[ℝ] FlatStateJet m r` retaining shifts
`1, ..., r j`. -/
def shiftFlatStateJet {m : ℕ} {r : Fin m → ℕ} : FlatJet m r →L[ℝ] FlatStateJet m r where
  toFun y j a := y j a.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply a.succ).comp (continuous_apply j)

/-- Function-level definitional identity for `shiftFlatStateJet`. -/
theorem shiftFlatStateJet_def {m : ℕ} {r : Fin m → ℕ} :
    (shiftFlatStateJet : FlatJet m r → FlatStateJet m r) =
      fun y j a ↦ y j a.succ := rfl

/-- Pointwise evaluation of `shiftFlatStateJet`. -/
@[simp, grind =]
lemma shiftFlatStateJet_apply {m : ℕ} {r : Fin m → ℕ} (y : FlatJet m r)
    (j : Fin m) (a : Fin (r j)) :
    shiftFlatStateJet y j a = y j a.succ := rfl

/-- Full flat-output jet evaluation along a trajectory `y : ℤ → Fin m → ℝ` at time `k`. -/
def flatJetTraj {m : ℕ} (r : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) : FlatJet m r :=
  fun j a ↦ y (k + (a.1 : ℤ)) j

/-- Function-level definitional identity for `flatJetTraj`. -/
theorem flatJetTraj_def {m : ℕ} (r : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatJetTraj r y k = fun j a ↦ y (k + (a.1 : ℤ)) j := rfl

/-- Pointwise evaluation of `flatJetTraj`. -/
@[simp, grind =]
lemma flatJetTraj_apply {m : ℕ} (r : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ)
    (j : Fin m) (a : Fin (r j + 1)) :
    flatJetTraj r y k j a = y (k + (a.1 : ℤ)) j := rfl

/-- Truncated flat-output state-jet evaluation along a trajectory `y : ℤ → Fin m → ℝ`
at time `k`. -/
def flatStateJetTraj {m : ℕ} (r : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    FlatStateJet m r :=
  fun j a ↦ y (k + (a.1 : ℤ)) j

/-- Function-level definitional identity for `flatStateJetTraj`. -/
theorem flatStateJetTraj_def {m : ℕ} (r : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatStateJetTraj r y k = fun j a ↦ y (k + (a.1 : ℤ)) j := rfl

/-- Pointwise evaluation of `flatStateJetTraj`. -/
@[simp, grind =]
lemma flatStateJetTraj_apply {m : ℕ} (r : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ)
    (j : Fin m) (a : Fin (r j)) :
    flatStateJetTraj r y k j a = y (k + (a.1 : ℤ)) j := rfl

/-- Truncating `flatJetTraj r y k` gives `flatStateJetTraj r y k`. -/
@[simp, grind =]
lemma flatJetToStateJet_flatJetTraj {m : ℕ} (r : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    flatJetToStateJet (flatJetTraj r y k) = flatStateJetTraj r y k := by
  ext j a
  simp [Fin.val_castSucc]

/-- Shifting `flatJetTraj r y k` gives `flatStateJetTraj r y (k + 1)`. -/
@[simp, grind =]
lemma shiftFlatStateJet_flatJetTraj {m : ℕ} (r : Fin m → ℕ) (y : ℤ → Fin m → ℝ) (k : ℤ) :
    shiftFlatStateJet (flatJetTraj r y k) = flatStateJetTraj r y (k + 1) := by
  ext j a
  simp only [shiftFlatStateJet_apply, flatJetTraj_apply, Fin.val_succ,
    flatStateJetTraj_apply]
  congr 1
  push_cast
  ring

/-- Global linear flat-output certificate for the LTV system `(A, B)` with regular extension
`(C_g, D_g)`, backward/forward orders `(q₁, q₂)`, multi-index `r`, flat-output map `φ_lin`,
and parameterizations `(F_x_lin, F_u_lin)`. -/
structure IsLinearFlatOutput {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (C_g : ℤ → Matrix (Fin m) (Fin n) ℝ)
    (D_g : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (q₁ q₂ : ℕ)
    (r : Fin m → ℕ)
    (φ_lin : ℤ →
      ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
        (Fin m → ℝ))
    (F_x_lin : ℤ → FlatStateJet m r →L[ℝ] (Fin n → ℝ))
    (F_u_lin : ℤ → FlatJet m r →L[ℝ] (Fin m → ℝ)) : Prop where
  /-- Regularity of the extended block matrix `[A(k) B(k); C_g(k) D_g(k)]` for all `k`. -/
  regular_extension : ∀ k : ℤ, (Matrix.fromBlocks (A k) (B k) (C_g k) (D_g k)).det ≠ 0
  /-- Every trajectory of `(A, B)` is recovered by `(F_x_lin, F_u_lin)` from its `φ_lin`
  flat-output trajectory. -/
  trajectory_param :
    ∀ (Δx : ℤ → Fin n → ℝ) (Δu : ℤ → Fin m → ℝ),
      IsLinearTrajectory A B Δx Δu →
      let Δζ : ℤ → Fin m → ℝ := fun k ↦ C_g k *ᵥ Δx k + D_g k *ᵥ Δu k
      let Δy : ℤ → Fin m → ℝ := fun k ↦
        φ_lin k (fun b ↦ Δζ (k - (b.1 + 1 : ℤ)), Δx k, fun a ↦ Δu (k + (a.1 : ℤ)))
      ∀ k : ℤ,
        Δx k = F_x_lin k (flatStateJetTraj r Δy k) ∧
        Δu k = F_u_lin k (flatJetTraj r Δy k)
  /-- Difference equation identity for the linear parameterization `(F_x_lin, F_u_lin)`. -/
  param_diff_eq :
    ∀ (k : ℤ) (y : FlatJet m r),
      F_x_lin (k + 1) (shiftFlatStateJet y) =
        A k *ᵥ F_x_lin k (flatJetToStateJet y) + B k *ᵥ F_u_lin k y
  /-- Every free flat-output trajectory produces system variables mapping back to itself via
  `φ_lin`. -/
  inverse_trajectory :
    ∀ Δy : ℤ → Fin m → ℝ,
      let Δx : ℤ → Fin n → ℝ := fun k ↦ F_x_lin k (flatStateJetTraj r Δy k)
      let Δu : ℤ → Fin m → ℝ := fun k ↦ F_u_lin k (flatJetTraj r Δy k)
      let Δζ : ℤ → Fin m → ℝ := fun k ↦ C_g k *ᵥ Δx k + D_g k *ᵥ Δu k
      ∀ k : ℤ,
        φ_lin k (fun b ↦ Δζ (k - (b.1 + 1 : ℤ)), Δx k, fun a ↦ Δu (k + (a.1 : ℤ))) = Δy k

/-- Characterization of `IsLinearFlatOutput`. -/
theorem isLinearFlatOutput_iff {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {C_g : ℤ → Matrix (Fin m) (Fin n) ℝ} {D_g : ℤ → Matrix (Fin m) (Fin m) ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ_lin : ℤ →
      ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
        (Fin m → ℝ)}
    {F_x_lin : ℤ → FlatStateJet m r →L[ℝ] (Fin n → ℝ)}
    {F_u_lin : ℤ → FlatJet m r →L[ℝ] (Fin m → ℝ)} :
    IsLinearFlatOutput A B C_g D_g q₁ q₂ r φ_lin F_x_lin F_u_lin ↔
      (∀ k : ℤ, (Matrix.fromBlocks (A k) (B k) (C_g k) (D_g k)).det ≠ 0) ∧
      (∀ (Δx : ℤ → Fin n → ℝ) (Δu : ℤ → Fin m → ℝ),
        IsLinearTrajectory A B Δx Δu →
        let Δζ : ℤ → Fin m → ℝ := fun k ↦ C_g k *ᵥ Δx k + D_g k *ᵥ Δu k
        let Δy : ℤ → Fin m → ℝ := fun k ↦
          φ_lin k (fun b ↦ Δζ (k - (b.1 + 1 : ℤ)), Δx k, fun a ↦ Δu (k + (a.1 : ℤ)))
        ∀ k : ℤ,
          Δx k = F_x_lin k (flatStateJetTraj r Δy k) ∧
          Δu k = F_u_lin k (flatJetTraj r Δy k)) ∧
      (∀ (k : ℤ) (y : FlatJet m r),
        F_x_lin (k + 1) (shiftFlatStateJet y) =
          A k *ᵥ F_x_lin k (flatJetToStateJet y) + B k *ᵥ F_u_lin k y) ∧
      (∀ Δy : ℤ → Fin m → ℝ,
        let Δx : ℤ → Fin n → ℝ := fun k ↦ F_x_lin k (flatStateJetTraj r Δy k)
        let Δu : ℤ → Fin m → ℝ := fun k ↦ F_u_lin k (flatJetTraj r Δy k)
        let Δζ : ℤ → Fin m → ℝ := fun k ↦ C_g k *ᵥ Δx k + D_g k *ᵥ Δu k
        ∀ k : ℤ,
          φ_lin k (fun b ↦ Δζ (k - (b.1 + 1 : ℤ)), Δx k, fun a ↦ Δu (k + (a.1 : ℤ))) =
            Δy k) :=
  ⟨fun h ↦ ⟨h.regular_extension, h.trajectory_param, h.param_diff_eq, h.inverse_trajectory⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Global linear flatness of the LTV system `(A, B)`. -/
def IsLinearFlat {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ (C_g : ℤ → Matrix (Fin m) (Fin n) ℝ) (D_g : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (q₁ q₂ : ℕ) (r : Fin m → ℕ)
    (φ_lin : ℤ →
      ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
        (Fin m → ℝ))
    (F_x_lin : ℤ → FlatStateJet m r →L[ℝ] (Fin n → ℝ))
    (F_u_lin : ℤ → FlatJet m r →L[ℝ] (Fin m → ℝ)),
    IsLinearFlatOutput A B C_g D_g q₁ q₂ r φ_lin F_x_lin F_u_lin

/-- Definitional identity for `IsLinearFlat`. -/
theorem isLinearFlat_def {n m : ℕ} (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) :
    IsLinearFlat A B =
      (∃ (C_g : ℤ → Matrix (Fin m) (Fin n) ℝ) (D_g : ℤ → Matrix (Fin m) (Fin m) ℝ)
        (q₁ q₂ : ℕ) (r : Fin m → ℕ)
        (φ_lin : ℤ →
          ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
            (Fin m → ℝ))
        (F_x_lin : ℤ → FlatStateJet m r →L[ℝ] (Fin n → ℝ))
        (F_u_lin : ℤ → FlatJet m r →L[ℝ] (Fin m → ℝ)),
        IsLinearFlatOutput A B C_g D_g q₁ q₂ r φ_lin F_x_lin F_u_lin) := rfl

/-- Characterization of `IsLinearFlat`. -/
lemma isLinearFlat_iff {n m : ℕ} {A : ℤ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℤ → Matrix (Fin n) (Fin m) ℝ} :
    IsLinearFlat A B ↔
      ∃ (C_g : ℤ → Matrix (Fin m) (Fin n) ℝ) (D_g : ℤ → Matrix (Fin m) (Fin m) ℝ)
        (q₁ q₂ : ℕ) (r : Fin m → ℕ)
        (φ_lin : ℤ →
          ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
            (Fin m → ℝ))
        (F_x_lin : ℤ → FlatStateJet m r →L[ℝ] (Fin n → ℝ))
        (F_u_lin : ℤ → FlatJet m r →L[ℝ] (Fin m → ℝ)),
        IsLinearFlatOutput A B C_g D_g q₁ q₂ r φ_lin F_x_lin F_u_lin := Iff.rfl

private noncomputable def backwardPairStep {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (C_g : ℤ → Matrix (Fin m) (Fin n) ℝ) (D_g : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (k : ℤ) (xNext : Fin n → ℝ) : (Fin n → ℝ) × (Fin m → ℝ) :=
  let w := (Matrix.fromBlocks (A k) (B k) (C_g k) (D_g k))⁻¹ *ᵥ Sum.elim xNext 0
  (fun i ↦ w (Sum.inl i), fun j ↦ w (Sum.inr j))

private lemma backwardPairStep_eq {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {C_g : ℤ → Matrix (Fin m) (Fin n) ℝ} {D_g : ℤ → Matrix (Fin m) (Fin m) ℝ}
    {k : ℤ} (hdet : (Matrix.fromBlocks (A k) (B k) (C_g k) (D_g k)).det ≠ 0)
    (xNext : Fin n → ℝ) :
    A k *ᵥ (backwardPairStep A B C_g D_g k xNext).1 +
      B k *ᵥ (backwardPairStep A B C_g D_g k xNext).2 = xNext := by
  let M := Matrix.fromBlocks (A k) (B k) (C_g k) (D_g k)
  let w : Fin n ⊕ Fin m → ℝ := M⁻¹ *ᵥ Sum.elim xNext 0
  have hmul : M *ᵥ w = Sum.elim xNext 0 := by
    change M *ᵥ (M⁻¹ *ᵥ Sum.elim xNext 0) = Sum.elim xNext 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (Ne.isUnit hdet), Matrix.one_mulVec]
  have hblock := Matrix.fromBlocks_mulVec (A k) (B k) (C_g k) (D_g k) w
  have heq : Sum.elim (A k *ᵥ (w ∘ Sum.inl) + B k *ᵥ (w ∘ Sum.inr))
      (C_g k *ᵥ (w ∘ Sum.inl) + D_g k *ᵥ (w ∘ Sum.inr)) = Sum.elim xNext 0 :=
    hblock.symm.trans hmul
  ext i
  exact congr_fun heq (Sum.inl i)

private noncomputable def backwardStateSeq {n m : ℕ}
    (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (C_g : ℤ → Matrix (Fin m) (Fin n) ℝ) (D_g : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (k₀ : ℤ) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | d + 1 => (backwardPairStep A B C_g D_g (k₀ - (d + 1 : ℤ))
      (backwardStateSeq A B C_g D_g k₀ x₀ d)).1

private lemma exists_trajectory_at {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {C_g : ℤ → Matrix (Fin m) (Fin n) ℝ} {D_g : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hdet : ∀ k : ℤ, (Matrix.fromBlocks (A k) (B k) (C_g k) (D_g k)).det ≠ 0)
    (k₀ : ℤ) (x₀ : Fin n → ℝ) :
    ∃ (Δx : ℤ → Fin n → ℝ) (Δu : ℤ → Fin m → ℝ),
      IsLinearTrajectory A B Δx Δu ∧ Δx k₀ = x₀ := by
  let bState := backwardStateSeq A B C_g D_g k₀ x₀
  let Δx : ℤ → Fin n → ℝ := fun k ↦
    if k₀ ≤ k then ltvRollout A B k₀ x₀ 0 (k - k₀).toNat else bState (k₀ - k).toNat
  let Δu : ℤ → Fin m → ℝ := fun k ↦
    if k₀ ≤ k then 0 else (backwardPairStep A B C_g D_g k (bState (k₀ - 1 - k).toNat)).2
  refine ⟨Δx, Δu, ?_, ?_⟩
  · intro k
    by_cases hk : k₀ ≤ k
    · have hk1 : k₀ ≤ k + 1 := by omega
      have hto : (k + 1 - k₀).toNat = (k - k₀).toNat + 1 := by omega
      have hcast : k₀ + ((k - k₀).toNat : ℤ) = k := by omega
      simp only [Δx, Δu, hk, hk1, ↓reduceIte, hto, ltvRollout_succ, hcast, Pi.zero_apply]
    · by_cases hk1 : k₀ ≤ k + 1
      · have hkeq : k = k₀ - 1 := by omega
        subst hkeq
        have h1 : (k₀ - (k₀ - 1)).toNat = 1 := by omega
        have h2 : (k₀ - 1 - (k₀ - 1)).toNat = 0 := by omega
        have hle : k₀ ≤ k₀ - 1 + 1 := by omega
        have hnot : ¬ k₀ ≤ k₀ - 1 := by omega
        have h0 : (k₀ - 1 + 1 - k₀).toNat = 0 := by omega
        simp only [Δx, Δu, hle, hnot, ↓reduceIte, h0, h1, h2, ltvRollout_zero,
          backwardStateSeq, bState]
        simpa [sub_eq_add_neg] using
          (backwardPairStep_eq (hdet (k₀ - 1)) x₀).symm
      · have hnot : ¬ k₀ ≤ k := hk
        have hd1 : (k₀ - k).toNat = (k₀ - 1 - k).toNat + 1 := by omega
        have hd2 : (k₀ - (k + 1)).toNat = (k₀ - 1 - k).toNat := by omega
        have hksub : k₀ - (((k₀ - 1 - k).toNat : ℤ) + 1) = k := by omega
        simp only [Δx, Δu, bState, hnot, hk1, ↓reduceIte, hd1, backwardStateSeq, hksub]
        rw [hd2]
        exact (backwardPairStep_eq (hdet k) (bState (k₀ - 1 - k).toNat)).symm
  · simp [Δx]

/-- Every state parameterization map `F_x_lin k` of a global linear flat output is surjective
onto `Fin n → ℝ`. -/
theorem IsLinearFlatOutput.surjective_paramState {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {C_g : ℤ → Matrix (Fin m) (Fin n) ℝ} {D_g : ℤ → Matrix (Fin m) (Fin m) ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ_lin : ℤ →
      ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
        (Fin m → ℝ)}
    {F_x_lin : ℤ → FlatStateJet m r →L[ℝ] (Fin n → ℝ)}
    {F_u_lin : ℤ → FlatJet m r →L[ℝ] (Fin m → ℝ)}
    (h : IsLinearFlatOutput A B C_g D_g q₁ q₂ r φ_lin F_x_lin F_u_lin) :
    ∀ k : ℤ, Function.Surjective (F_x_lin k) := by
  intro k x₀
  obtain ⟨Δx, Δu, htraj, hxk⟩ := exists_trajectory_at h.regular_extension k x₀
  let Δζ : ℤ → Fin m → ℝ := fun t ↦ C_g t *ᵥ Δx t + D_g t *ᵥ Δu t
  let Δy : ℤ → Fin m → ℝ := fun t ↦
    φ_lin t (fun b ↦ Δζ (t - (b.1 + 1 : ℤ)), Δx t, fun a ↦ Δu (t + (a.1 : ℤ)))
  refine ⟨flatStateJetTraj r Δy k, ?_⟩
  exact ((h.trajectory_param Δx Δu htraj k).1.symm.trans hxk)

/-- Global one-to-one correspondence between trajectories of a linearly flat LTV system `(A, B)`
and unconstrained trajectories `ℤ → Fin m → ℝ` of the trivial system. -/
def IsLinearFlatOutput.trajectoryEquiv {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {C_g : ℤ → Matrix (Fin m) (Fin n) ℝ} {D_g : ℤ → Matrix (Fin m) (Fin m) ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ_lin : ℤ →
      ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
        (Fin m → ℝ)}
    {F_x_lin : ℤ → FlatStateJet m r →L[ℝ] (Fin n → ℝ)}
    {F_u_lin : ℤ → FlatJet m r →L[ℝ] (Fin m → ℝ)}
    (h : IsLinearFlatOutput A B C_g D_g q₁ q₂ r φ_lin F_x_lin F_u_lin) :
    {p : (ℤ → Fin n → ℝ) × (ℤ → Fin m → ℝ) // IsLinearTrajectory A B p.1 p.2} ≃
      (ℤ → Fin m → ℝ) where
  toFun p k :=
    let Δζ : ℤ → Fin m → ℝ := fun t ↦ C_g t *ᵥ p.1.1 t + D_g t *ᵥ p.1.2 t
    φ_lin k (fun b ↦ Δζ (k - (b.1 + 1 : ℤ)), p.1.1 k, fun a ↦ p.1.2 (k + (a.1 : ℤ)))
  invFun Δy :=
    ⟨(fun k ↦ F_x_lin k (flatStateJetTraj r Δy k), fun k ↦ F_u_lin k (flatJetTraj r Δy k)),
      fun k ↦ by simpa using h.param_diff_eq k (flatJetTraj r Δy k)⟩
  left_inv p := Subtype.ext <| Prod.ext
    (funext fun k ↦ ((h.trajectory_param p.1.1 p.1.2 p.2 k).1).symm)
    (funext fun k ↦ ((h.trajectory_param p.1.1 p.1.2 p.2 k).2).symm)
  right_inv Δy := funext (h.inverse_trajectory Δy)

/-- Explicit finite-horizon steerability for a global linear flat output at horizon
`rMax := Finset.univ.sup r`. -/
theorem IsLinearFlatOutput.isLinearSteerableBetween {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {C_g : ℤ → Matrix (Fin m) (Fin n) ℝ} {D_g : ℤ → Matrix (Fin m) (Fin m) ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ_lin : ℤ →
      ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
        (Fin m → ℝ)}
    {F_x_lin : ℤ → FlatStateJet m r →L[ℝ] (Fin n → ℝ)}
    {F_u_lin : ℤ → FlatJet m r →L[ℝ] (Fin m → ℝ)}
    (h : IsLinearFlatOutput A B C_g D_g q₁ q₂ r φ_lin F_x_lin F_u_lin) :
    ∀ k_i k_f : ℤ, k_i + (↑(Finset.univ.sup r) : ℤ) ≤ k_f →
      IsLinearSteerableBetween A B k_i k_f := by
  intro k_i k_f hkf
  have hle : k_i ≤ k_f := by omega
  refine ⟨hle, fun x_i x_f ↦ ?_⟩
  obtain ⟨z_i, hzi⟩ := h.surjective_paramState k_i x_i
  obtain ⟨z_f, hzf⟩ := h.surjective_paramState k_f x_f
  let Δy : ℤ → Fin m → ℝ := fun t j ↦
    if h1 : k_i ≤ t ∧ t - k_i < (r j : ℤ) then
      z_i j ⟨(t - k_i).toNat, by omega⟩
    else if h2 : k_f ≤ t ∧ t - k_f < (r j : ℤ) then
      z_f j ⟨(t - k_f).toNat, by omega⟩
    else 0
  have hjet_i : flatStateJetTraj r Δy k_i = z_i := by
    ext j a
    have h1 : k_i ≤ k_i + (a.1 : ℤ) ∧ (k_i + (a.1 : ℤ)) - k_i < (r j : ℤ) := by
      have ha : a.1 < r j := a.2
      omega
    simp only [flatStateJetTraj_apply, Δy]
    split_ifs
    exact congrArg (z_i j) (Fin.ext (by dsimp; omega))
  have hjet_f : flatStateJetTraj r Δy k_f = z_f := by
    ext j a
    have hrj : r j ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ j)
    have h1 : ¬ (k_i ≤ k_f + (a.1 : ℤ) ∧ (k_f + (a.1 : ℤ)) - k_i < (r j : ℤ)) := by
      have ha : a.1 < r j := a.2
      omega
    have h2 : k_f ≤ k_f + (a.1 : ℤ) ∧ (k_f + (a.1 : ℤ)) - k_f < (r j : ℤ) := by
      have ha : a.1 < r j := a.2
      omega
    simp only [flatStateJetTraj_apply, Δy]
    split_ifs
    exact congrArg (z_f j) (Fin.ext (by dsimp; omega))
  let Δx : ℤ → Fin n → ℝ := fun k ↦ F_x_lin k (flatStateJetTraj r Δy k)
  let Δu : ℤ → Fin m → ℝ := fun k ↦ F_u_lin k (flatJetTraj r Δy k)
  have htraj : IsLinearTrajectory A B Δx Δu := by
    intro k
    have hid := h.param_diff_eq k (flatJetTraj r Δy k)
    simpa [Δx, Δu] using hid
  refine ⟨Δu, ?_⟩
  have hxi : Δx k_i = x_i := by simp [Δx, hjet_i, hzi]
  have hxf : Δx k_f = x_f := by simp [Δx, hjet_f, hzf]
  have hroll := htraj.eq_ltvRollout k_i (k_f - k_i).toNat
  have hkf_eq : k_i + ((k_f - k_i).toNat : ℤ) = k_f := by omega
  rw [hkf_eq, hxi, hxf] at hroll
  exact hroll.symm

/-- Every global linear flat output yields uniform finite-horizon linear reachability at
horizon `Finset.univ.sup r`. -/
theorem IsLinearFlatOutput.isUniformlyLinearReachable {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    {C_g : ℤ → Matrix (Fin m) (Fin n) ℝ} {D_g : ℤ → Matrix (Fin m) (Fin m) ℝ}
    {q₁ q₂ : ℕ} {r : Fin m → ℕ}
    {φ_lin : ℤ →
      ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
        (Fin m → ℝ)}
    {F_x_lin : ℤ → FlatStateJet m r →L[ℝ] (Fin n → ℝ)}
    {F_u_lin : ℤ → FlatJet m r →L[ℝ] (Fin m → ℝ)}
    (h : IsLinearFlatOutput A B C_g D_g q₁ q₂ r φ_lin F_x_lin F_u_lin) :
    IsUniformlyLinearReachable A B :=
  ⟨Finset.univ.sup r, h.isLinearSteerableBetween⟩

/-- Global linear flatness implies uniform finite-horizon linear reachability. -/
theorem IsLinearFlat.isUniformlyLinearReachable {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (h : IsLinearFlat A B) : IsUniformlyLinearReachable A B := by
  obtain ⟨C_g, D_g, q₁, q₂, r, φ_lin, F_x_lin, F_u_lin, hflat⟩ := h
  exact hflat.isUniformlyLinearReachable

/-- Global linear flatness implies linear reachability. -/
theorem IsLinearFlat.isLinearReachable {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (h : IsLinearFlat A B) : IsLinearReachable A B :=
  h.isUniformlyLinearReachable.isLinearReachable

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma pi_pi_eq_sum_single {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    {k : ι₁ → Type*} [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
    (y : (i : ι₁) → k i → ℝ) :
    y = ∑ i : ι₁, ∑ a : k i, y i a • Pi.single (M := fun j ↦ k j → ℝ) i (Pi.single a (1 : ℝ)) := by
  ext j b
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_apply]
  · intro i _ hij
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private lemma sum_coeff_mul_pi_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → Type*} [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
    (f : (l : ι) → k l → ℝ) (l₀ : ι) (α₀ : k l₀) :
    (∑ l : ι, ∑ α : k l,
      f l α * Pi.single (M := fun j ↦ k j → ℝ) l₀ (Pi.single α₀ (1 : ℝ)) l α) =
      f l₀ α₀ := by
  rw [Finset.sum_eq_single l₀]
  · rw [Finset.sum_eq_single α₀]
    · simp
    · intro α _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro hα
      exact (hα (Finset.mem_univ α₀)).elim
  · intro l _ hne
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp [Pi.single_eq_of_ne hne]
  · intro hl
    exact (hl (Finset.mem_univ l₀)).elim

/-- Unique coefficient expansion of any continuous linear map on shifted flat-output coordinates
`(Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ) →L[ℝ] (Fin m → ℝ)` into
matrix/coefficient sums `(a, b, c)`. -/
theorem linearMap_shiftCoord_eq_sum {n m q₁ q₂ : ℕ}
    (L : ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
      (Fin m → ℝ)) :
    ∃! coeff : (Fin q₁ → Matrix (Fin m) (Fin m) ℝ) × Matrix (Fin m) (Fin n) ℝ ×
        (Fin (q₂ + 1) → Matrix (Fin m) (Fin m) ℝ),
      ∀ (z : Fin q₁ → Fin m → ℝ) (x : Fin n → ℝ) (u : Fin (q₂ + 1) → Fin m → ℝ)
        (j : Fin m),
        L (z, x, u) j =
          (∑ l : Fin m, ∑ β : Fin q₁, coeff.1 β j l * z β l) +
          (∑ i : Fin n, coeff.2.1 j i * x i) +
          (∑ l : Fin m, ∑ α : Fin (q₂ + 1), coeff.2.2 α j l * u α l) := by
  let a : Fin q₁ → Matrix (Fin m) (Fin m) ℝ := fun β ↦
    Matrix.of fun j l ↦ L (Pi.single β (Pi.single l (1 : ℝ)), 0, 0) j
  let b : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun j i ↦ L (0, Pi.single i (1 : ℝ), 0) j
  let c : Fin (q₂ + 1) → Matrix (Fin m) (Fin m) ℝ := fun α ↦
    Matrix.of fun j l ↦ L (0, 0, Pi.single α (Pi.single l (1 : ℝ))) j
  refine ⟨(a, b, c), ?_, ?_⟩
  · intro z x u j
    have hsplit : (z, x, u) = (z, 0, 0) + (0, x, 0) + (0, 0, u) := by
      ext <;> simp
    have hz : (z, (0 : Fin n → ℝ), (0 : Fin (q₂ + 1) → Fin m → ℝ)) =
        ∑ β : Fin q₁, ∑ l : Fin m,
          z β l • (Pi.single β (Pi.single l (1 : ℝ)), (0 : Fin n → ℝ),
            (0 : Fin (q₂ + 1) → Fin m → ℝ)) := by
      have hz0 := pi_pi_eq_sum_single (k := fun _ : Fin q₁ ↦ Fin m) z
      apply Prod.ext
      · calc z = ∑ β : Fin q₁, ∑ l : Fin m,
              z β l • Pi.single β (Pi.single l (1 : ℝ)) := hz0
          _ = (∑ β : Fin q₁, ∑ l : Fin m,
              z β l • (Pi.single β (Pi.single l (1 : ℝ)), (0 : Fin n → ℝ),
                (0 : Fin (q₂ + 1) → Fin m → ℝ))).1 := by
              simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    have hx : ((0 : Fin q₁ → Fin m → ℝ), x, (0 : Fin (q₂ + 1) → Fin m → ℝ)) =
        ∑ i : Fin n,
          x i • ((0 : Fin q₁ → Fin m → ℝ), Pi.single i (1 : ℝ),
            (0 : Fin (q₂ + 1) → Fin m → ℝ)) := by
      have hx0 := pi_eq_sum_single x
      apply Prod.ext
      · simp [Prod.fst_sum]
      · apply Prod.ext
        · calc x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := hx0
            _ = (∑ i : Fin n, x i • ((0 : Fin q₁ → Fin m → ℝ), Pi.single i (1 : ℝ),
                (0 : Fin (q₂ + 1) → Fin m → ℝ))).2.1 := by
                simp [Prod.fst_sum, Prod.snd_sum]
        · simp [Prod.snd_sum]
    have hu : ((0 : Fin q₁ → Fin m → ℝ), (0 : Fin n → ℝ), u) =
        ∑ α : Fin (q₂ + 1), ∑ l : Fin m,
          u α l • ((0 : Fin q₁ → Fin m → ℝ), (0 : Fin n → ℝ),
            Pi.single α (Pi.single l (1 : ℝ))) := by
      have hu0 := pi_pi_eq_sum_single (k := fun _ : Fin (q₂ + 1) ↦ Fin m) u
      apply Prod.ext
      · simp [Prod.fst_sum]
      · apply Prod.ext
        · simp [Prod.fst_sum, Prod.snd_sum]
        · calc u = ∑ α : Fin (q₂ + 1), ∑ l : Fin m,
                u α l • Pi.single α (Pi.single l (1 : ℝ)) := hu0
            _ = (∑ α : Fin (q₂ + 1), ∑ l : Fin m,
                u α l • ((0 : Fin q₁ → Fin m → ℝ), (0 : Fin n → ℝ),
                  Pi.single α (Pi.single l (1 : ℝ)))).2.2 := by
                simp [Prod.snd_sum]
    have hLz : L (z, 0, 0) j = ∑ l : Fin m, ∑ β : Fin q₁, a β j l * z β l := by
      conv_lhs => rw [hz]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a,
        Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
    have hLx : L (0, x, 0) j = ∑ i : Fin n, b j i * x i := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hLu : L (0, 0, u) j = ∑ l : Fin m, ∑ α : Fin (q₂ + 1), c α j l * u α l := by
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c,
        Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    calc L (z, x, u) j
        = (L (z, 0, 0) + L (0, x, 0) + L (0, 0, u)) j := by
          rw [← map_add, ← map_add, ← hsplit]
      _ = L (z, 0, 0) j + L (0, x, 0) j + L (0, 0, u) j := rfl
      _ = (∑ l : Fin m, ∑ β : Fin q₁, a β j l * z β l) +
          (∑ i : Fin n, b j i * x i) +
          (∑ l : Fin m, ∑ α : Fin (q₂ + 1), c α j l * u α l) := by
          rw [hLz, hLx, hLu]
  · rintro ⟨a', b', c'⟩ h'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext β
      ext j l
      have hval := h' (Pi.single β (Pi.single l (1 : ℝ))) 0 0 j
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hval
      rw [Finset.sum_comm] at hval
      have hsum := sum_coeff_mul_pi_single (fun β' l' ↦ a' β' j l') β l
      simpa [a, hsum] using hval.symm
    · ext j i
      have hval := h' 0 (Pi.single i (1 : ℝ)) 0 j
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero] at hval
      rw [Finset.sum_eq_single i] at hval
      · simpa [b] using hval.symm
      · intro i' _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · funext α
      ext j l
      have hval := h' 0 0 (Pi.single α (Pi.single l (1 : ℝ))) j
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hval
      rw [Finset.sum_comm] at hval
      have hsum := sum_coeff_mul_pi_single (fun α' l' ↦ c' α' j l') α l
      simpa [c, hsum] using hval.symm

/-- Matrix-vector sum form of `linearMap_shiftCoord_eq_sum`. -/
theorem linearMap_shiftCoord_eq_mulVec_sum {n m q₁ q₂ : ℕ}
    (L : ((Fin q₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (q₂ + 1) → Fin m → ℝ)) →L[ℝ]
      (Fin m → ℝ)) :
    ∃! coeff : (Fin q₁ → Matrix (Fin m) (Fin m) ℝ) × Matrix (Fin m) (Fin n) ℝ ×
        (Fin (q₂ + 1) → Matrix (Fin m) (Fin m) ℝ),
      ∀ (z : Fin q₁ → Fin m → ℝ) (x : Fin n → ℝ) (u : Fin (q₂ + 1) → Fin m → ℝ),
        L (z, x, u) =
          (∑ β : Fin q₁, coeff.1 β *ᵥ z β) + coeff.2.1 *ᵥ x +
            ∑ α : Fin (q₂ + 1), coeff.2.2 α *ᵥ u α := by
  obtain ⟨coeff, hcoeff, huniq⟩ := linearMap_shiftCoord_eq_sum L
  refine ⟨coeff, ?_, ?_⟩
  · intro z x u
    ext j
    rw [hcoeff z x u j]
    simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  · intro coeff' h'
    refine huniq coeff' fun z x u j ↦ ?_
    have hj := congr_fun (h' z x u) j
    rw [hj]
    simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]

/-- Unique coefficient expansion of any continuous linear state parameterization
`L : FlatStateJet m r →L[ℝ] (Fin n → ℝ)`. -/
theorem flatStateJetLinearMap_eq_sum {n m : ℕ} {r : Fin m → ℕ}
    (L : FlatStateJet m r →L[ℝ] (Fin n → ℝ)) :
    ∃! coeff : Fin n → (l : Fin m) → Fin (r l) → ℝ,
      ∀ (y : FlatStateJet m r) (i : Fin n),
        L y i = ∑ l : Fin m, ∑ α : Fin (r l), coeff i l α * y l α := by
  let coeff : Fin n → (l : Fin m) → Fin (r l) → ℝ := fun i l α ↦
    L (Pi.single (M := fun j ↦ Fin (r j) → ℝ) l (Pi.single α (1 : ℝ))) i
  refine ⟨coeff, ?_, ?_⟩
  · intro y i
    have hy := pi_pi_eq_sum_single (k := fun j : Fin m ↦ Fin (r j)) y
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  · intro coeff' h'
    funext i l α
    have hval := h' (Pi.single (M := fun j ↦ Fin (r j) → ℝ) l (Pi.single α (1 : ℝ))) i
    have hsum := sum_coeff_mul_pi_single (coeff' i) l α
    simpa [coeff, hsum] using hval.symm

/-- Unique coefficient expansion of any continuous linear input parameterization
`L : FlatJet m r →L[ℝ] (Fin m → ℝ)`. -/
theorem flatJetLinearMap_eq_sum {m : ℕ} {r : Fin m → ℕ}
    (L : FlatJet m r →L[ℝ] (Fin m → ℝ)) :
    ∃! coeff : Fin m → (l : Fin m) → Fin (r l + 1) → ℝ,
      ∀ (y : FlatJet m r) (j : Fin m),
        L y j = ∑ l : Fin m, ∑ α : Fin (r l + 1), coeff j l α * y l α := by
  let coeff : Fin m → (l : Fin m) → Fin (r l + 1) → ℝ := fun j l α ↦
    L (Pi.single (M := fun i ↦ Fin (r i + 1) → ℝ) l (Pi.single α (1 : ℝ))) j
  refine ⟨coeff, ?_, ?_⟩
  · intro y j
    have hy := pi_pi_eq_sum_single (k := fun i : Fin m ↦ Fin (r i + 1)) y
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  · intro coeff' h'
    funext j l α
    have hval := h' (Pi.single (M := fun i ↦ Fin (r i + 1) → ℝ) l (Pi.single α (1 : ℝ))) j
    have hsum := sum_coeff_mul_pi_single (coeff' j) l α
    simpa [coeff, hsum] using hval.symm

end LinearFlatness

/-! ### 3. Repaired non-reachability criterion and time-varying counterexample -/

section NonReachabilityAndWitness

/-- Under the adjacent-step annihilation condition `∀ k : ℤ, A (k + 1) * B k = 0`, every
zero-initial-state rollout of length `1 ≤ N` collapses to `B (k₀ + N - 1) *ᵥ u (k₀ + N - 1)`. -/
theorem ltvRollout_zero_of_mul_succ_eq_zero {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (hAB : ∀ k : ℤ, A (k + 1) * B k = 0)
    (k₀ : ℤ) (u : ℤ → Fin m → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ltvRollout A B k₀ 0 u N = B (k₀ + (N : ℤ) - 1) *ᵥ u (k₀ + (N : ℤ) - 1) :=
  Matrix.discreteTimeVaryingRollout_zero_of_mul_succ_eq_zero hAB k₀ u hN

/-- Repaired non-reachability criterion: if `m < n` and `∀ k : ℤ, A (k + 1) * B k = 0`, then
no time pair `(k_i, k_f)` admits state-to-state steering. -/
theorem not_isLinearSteerableBetween_of_mul_succ_eq_zero {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (hmn : m < n) (hAB : ∀ k : ℤ, A (k + 1) * B k = 0)
    {k_i k_f : ℤ} :
    ¬ IsLinearSteerableBetween A B k_i k_f :=
  Matrix.not_isDiscreteLinearSteerableBetween_of_mul_succ_eq_zero (by simpa using hmn) hAB

/-- Under `m < n` and `∀ k : ℤ, A (k + 1) * B k = 0`, `(A, B)` is not uniformly linearly
reachable. -/
theorem not_isUniformlyLinearReachable_of_mul_succ_eq_zero {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (hmn : m < n) (hAB : ∀ k : ℤ, A (k + 1) * B k = 0) :
    ¬ IsUniformlyLinearReachable A B :=
  Matrix.not_isUniformlyDiscreteLinearReachable_of_mul_succ_eq_zero (by simpa using hmn) hAB

/-- Under `m < n` and `∀ k : ℤ, A (k + 1) * B k = 0`, `(A, B)` is not linearly flat. -/
theorem not_isLinearFlat_of_mul_succ_eq_zero {n m : ℕ}
    {A : ℤ → Matrix (Fin n) (Fin n) ℝ} {B : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (hmn : m < n) (hAB : ∀ k : ℤ, A (k + 1) * B k = 0) :
    ¬ IsLinearFlat A B :=
  fun h ↦ not_isUniformlyLinearReachable_of_mul_succ_eq_zero hmn hAB
    h.isUniformlyLinearReachable

private def altA (k : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k % 2 = 0 then
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  else
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

private def altB (k : ℤ) : Matrix (Fin 2) (Fin 1) ℝ :=
  if k % 2 = 0 then
    Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  else
    Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def altCg (k : ℤ) : Matrix (Fin 1) (Fin 2) ℝ :=
  if k % 2 = 0 then
    Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  else
    Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private def altPhiLin (k : ℤ) :
    ((Fin 0 → Fin 1 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → Fin 1 → ℝ)) →L[ℝ] (Fin 1 → ℝ) where
  toFun p _ := if k % 2 = 0 then p.2.1 1 else p.2.1 0
  map_add' _ _ := by ext _; split_ifs <;> simp
  map_smul' _ _ := by ext _; split_ifs <;> simp
  cont := continuous_pi fun _ ↦ by
    split_ifs <;> exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)

private def altFxLin (k : ℤ) : FlatStateJet 1 (fun _ ↦ 2) →L[ℝ] (Fin 2 → ℝ) where
  toFun y i := if k % 2 = 0 then (if i = 0 then y 0 1 else y 0 0) else y 0 i
  map_add' x y := by
    ext i
    by_cases hk : k % 2 = 0 <;> by_cases hi : i = 0 <;> simp [hk, hi]
  map_smul' c x := by
    ext i
    by_cases hk : k % 2 = 0 <;> by_cases hi : i = 0 <;> simp [hk, hi]
  cont := continuous_pi fun i ↦ by
    split_ifs <;> exact (continuous_apply _).comp (continuous_apply 0)

private def altFuLin : ℤ → FlatJet 1 (fun _ ↦ 2) →L[ℝ] (Fin 1 → ℝ) := fun _ ↦
  { toFun := fun y _ ↦ y 0 2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_pi fun _ ↦ (continuous_apply 2).comp (continuous_apply 0) }

private lemma altA_mul_altB (k : ℤ) : altA k * altB k = 0 := by
  ext i j
  fin_cases i
  · fin_cases j
    by_cases hk : k % 2 = 0 <;> simp [altA, altB, hk, Matrix.mul_apply]
  · fin_cases j
    by_cases hk : k % 2 = 0 <;> simp [altA, altB, hk, Matrix.mul_apply]

private lemma altStep_even {k : ℤ} (hk : k % 2 = 0) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (altA k *ᵥ x + altB k *ᵥ u) 0 = x 0 ∧ (altA k *ᵥ x + altB k *ᵥ u) 1 = u 0 := by
  simp [altA, altB, hk, Matrix.mulVec, dotProduct]

private lemma altStep_odd {k : ℤ} (hk : k % 2 ≠ 0) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (altA k *ᵥ x + altB k *ᵥ u) 0 = u 0 ∧ (altA k *ᵥ x + altB k *ᵥ u) 1 = x 1 := by
  simp [altA, altB, hk, Matrix.mulVec, dotProduct]

private lemma altPhiLin_even {k : ℤ} (hk : k % 2 = 0) (z : Fin 0 → Fin 1 → ℝ)
    (x : Fin 2 → ℝ) (u : Fin 1 → Fin 1 → ℝ) :
    altPhiLin k (z, x, u) 0 = x 1 := by
  simp [altPhiLin, hk]

private lemma altPhiLin_odd {k : ℤ} (hk : k % 2 ≠ 0) (z : Fin 0 → Fin 1 → ℝ)
    (x : Fin 2 → ℝ) (u : Fin 1 → Fin 1 → ℝ) :
    altPhiLin k (z, x, u) 0 = x 0 := by
  simp [altPhiLin, hk]

private lemma altFxLin_even {k : ℤ} (hk : k % 2 = 0) (y : FlatStateJet 1 (fun _ ↦ 2)) :
    altFxLin k y 0 = y 0 1 ∧ altFxLin k y 1 = y 0 0 := by
  simp [altFxLin, hk]

private lemma altFxLin_odd {k : ℤ} (hk : k % 2 ≠ 0) (y : FlatStateJet 1 (fun _ ↦ 2)) :
    altFxLin k y 0 = y 0 0 ∧ altFxLin k y 1 = y 0 1 := by
  simp [altFxLin, hk]

private lemma alt_surjective (k : ℤ) :
    Function.Surjective (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ altA k *ᵥ p.1 + altB k *ᵥ p.2) := by
  intro y
  by_cases hk : k % 2 = 0
  · refine ⟨(fun i ↦ if i = 0 then y 0 else 0, fun _ ↦ y 1), ?_⟩
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa using (altStep_even hk (fun i ↦ if i = 0 then y 0 else 0) (fun _ ↦ y 1)).1
    · simpa using (altStep_even hk (fun i ↦ if i = 0 then y 0 else 0) (fun _ ↦ y 1)).2
  · refine ⟨(fun i ↦ if i = 1 then y 1 else 0, fun _ ↦ y 0), ?_⟩
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa using (altStep_odd hk (fun i ↦ if i = 1 then y 1 else 0) (fun _ ↦ y 0)).1
    · simpa using (altStep_odd hk (fun i ↦ if i = 1 then y 1 else 0) (fun _ ↦ y 0)).2

private lemma alt_fromCols_rank (k : ℤ) :
    (Matrix.fromCols (altA k) (altB k)).rank = 2 := by
  have hsurj : Function.Surjective (Matrix.fromCols (altA k) (altB k)).mulVecLin := by
    intro y
    obtain ⟨⟨x, u⟩, hxu⟩ := alt_surjective k y
    refine ⟨Sum.elim x u, ?_⟩
    simpa [Matrix.fromCols_mulVec_sumElim] using hxu
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

private lemma alt_det_ne_zero (k : ℤ) :
    (Matrix.fromBlocks (altA k) (altB k) (altCg k) 0).det ≠ 0 := by
  let M := Matrix.fromBlocks (altA k) (altB k) (altCg k) 0
  have hsq_mat : M * M = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> by_cases hk : k % 2 = 0 <;>
        simp [M, altA, altB, altCg, hk, Matrix.mul_apply, Fintype.sum_sum_type]
  have hdet_sq : M.det * M.det = 1 := by
    rw [← Matrix.det_mul, hsq_mat, Matrix.det_one]
  intro h0
  rw [h0, zero_mul] at hdet_sq
  exact zero_ne_one hdet_sq

private lemma alt_isLinearFlatOutput :
    IsLinearFlatOutput altA altB altCg (fun _ ↦ 0) 0 0 (fun _ ↦ 2)
      altPhiLin altFxLin altFuLin := by
  refine ⟨alt_det_ne_zero, ?_, ?_, ?_⟩
  · intro Δx Δu htraj
    dsimp only
    intro k
    have hstep0 := congr_fun (htraj k) 0
    have hstep1 := congr_fun (htraj k) 1
    have hstep2_0 := congr_fun (htraj (k + 1)) 0
    have hstep2_1 := congr_fun (htraj (k + 1)) 1
    refine ⟨?_, ?_⟩
    · ext i
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          rw [(altFxLin_even hk _).1, flatStateJetTraj_apply,
            show ((1 : Fin 2).1 : ℤ) = 1 from rfl, altPhiLin_odd hk1]
          exact ((altStep_even hk (Δx k) (Δu k)).1.symm.trans hstep0.symm)
        · rw [(altFxLin_odd hk _).1, flatStateJetTraj_apply,
            show ((0 : Fin 2).1 : ℤ) = 0 from rfl, add_zero, altPhiLin_odd hk]
      · by_cases hk : k % 2 = 0
        · rw [(altFxLin_even hk _).2, flatStateJetTraj_apply,
            show ((0 : Fin 2).1 : ℤ) = 0 from rfl, add_zero, altPhiLin_even hk]
        · have hk1 : (k + 1) % 2 = 0 := by omega
          rw [(altFxLin_odd hk _).2, flatStateJetTraj_apply,
            show ((1 : Fin 2).1 : ℤ) = 1 from rfl, altPhiLin_even hk1]
          exact ((altStep_odd hk (Δx k) (Δu k)).2.symm.trans hstep1.symm)
    · ext j
      obtain rfl := Fin.eq_zero j
      change Δu k 0 = (altPhiLin (k + 2) _) 0
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        have hk2 : (k + 2) % 2 = 0 := by omega
        rw [altPhiLin_even hk2]
        change Δu k 0 = Δx (k + 2) 1
        have h1 : Δx (k + 1) 1 = Δu k 0 := hstep1.trans (altStep_even hk (Δx k) (Δu k)).2
        have h2 : Δx (k + 2) 1 = Δx (k + 1) 1 := by
          rw [show k + 2 = k + 1 + 1 by ring, hstep2_1]
          exact (altStep_odd hk1 (Δx (k + 1)) (Δu (k + 1))).2
        rw [h2, h1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have hk2 : (k + 2) % 2 ≠ 0 := by omega
        rw [altPhiLin_odd hk2]
        change Δu k 0 = Δx (k + 2) 0
        have h1 : Δx (k + 1) 0 = Δu k 0 := hstep0.trans (altStep_odd hk (Δx k) (Δu k)).1
        have h2 : Δx (k + 2) 0 = Δx (k + 1) 0 := by
          rw [show k + 2 = k + 1 + 1 by ring, hstep2_0]
          exact (altStep_even hk1 (Δx (k + 1)) (Δu (k + 1))).1
        rw [h2, h1]
  · intro k y
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        rw [(altFxLin_odd hk1 _).1, (altStep_even hk _ _).1, (altFxLin_even hk _).1]
        rfl
      · have hk1 : (k + 1) % 2 = 0 := by omega
        rw [(altFxLin_even hk1 _).1, (altStep_odd hk _ _).1]
        rfl
    · by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        rw [(altFxLin_odd hk1 _).2, (altStep_even hk _ _).2]
        rfl
      · have hk1 : (k + 1) % 2 = 0 := by omega
        rw [(altFxLin_even hk1 _).2, (altStep_odd hk _ _).2, (altFxLin_odd hk _).2]
        rfl
  · intro Δy
    dsimp only
    intro k
    ext j
    obtain rfl := Fin.eq_zero j
    by_cases hk : k % 2 = 0
    · rw [altPhiLin_even hk, (altFxLin_even hk _).2, flatStateJetTraj_apply]
      simp
    · rw [altPhiLin_odd hk, (altFxLin_odd hk _).1, flatStateJetTraj_apply]
      simp

/-- Separating time-varying counterexample showing that the same-step condition
`∀ k : ℤ, A k * B k = 0` does not preclude submersivity (of rank `2`), `2`-step uniform
reachability, or global linear flatness. -/
theorem exists_submersive_reachable_flat_ltv_with_A_mul_B_eq_zero :
    ∃ (A : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (B : ℤ → Matrix (Fin 2) (Fin 1) ℝ),
      (∀ k : ℤ, A k * B k = 0) ∧
      (∀ k : ℤ, Function.Surjective (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        A k *ᵥ p.1 + B k *ᵥ p.2)) ∧
      (∀ k : ℤ, (Matrix.fromCols (A k) (B k)).rank = 2) ∧
      (∀ k_i k_f : ℤ, k_i + 2 ≤ k_f → IsLinearSteerableBetween A B k_i k_f) ∧
      IsUniformlyLinearReachable A B ∧
      IsLinearFlat A B := by
  refine ⟨altA, altB, altA_mul_altB, alt_surjective, alt_fromCols_rank, ?_,
    alt_isLinearFlatOutput.isUniformlyLinearReachable,
    ⟨altCg, fun _ ↦ 0, 0, 0, fun _ ↦ 2, altPhiLin, altFxLin, altFuLin, alt_isLinearFlatOutput⟩⟩
  intro k_i k_f hkf
  refine alt_isLinearFlatOutput.isLinearSteerableBetween k_i k_f ?_
  simpa using hkf

end NonReachabilityAndWitness

end Papers.arxiv_2210_09247
