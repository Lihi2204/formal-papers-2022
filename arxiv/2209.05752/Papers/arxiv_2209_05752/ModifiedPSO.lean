module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luobin Lin, Fuquan Chen, Xianhai Huang, "On
   solution of conformal mapping for a lower half plane containing a symmetrical noncircular
   cavity", arXiv:2209.05752, https://arxiv.org/abs/2209.05752v1. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2209_05752.SwarmProjection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified Particle Swarm Optimization for Conformal Mapping

Formalizes the single-step updates, full trajectory dynamics, dynamical invariants, antitone
descent, infimum convergence, finite termination, and elliptical-cavity benchmark witness of the
Modified Particle Swarm Optimization (PSO) solver of Lin, Chen, and Huang (`arXiv:2209.05752`) in
Lean with standard Lean axioms.

## Main declarations

* `cVelStep`, `standardThetaVelStep`, `literalAlg5ThetaVelStep`, `literalAlg5_cogTerm_eq_zero`,
  `mpsoStep`, `mpsoTrajectory`, `mpsoBestVal`, `SwarmConfig`, `StopStatus`,
  `toHorizonState_mpsoStep_eq_swarmStep`: Clamped coefficient and angle velocity updates (including
  both the standard cognitive-social update and the literal printed update), single-step state
  transition, full iteration trajectory, and bridge to `ParticleSwarm.swarmStep`.
* `mpsoTrajectory_c_mem_box`, `mpsoTrajectory_alpha_mem_Ioc`, `mpsoTrajectory_alpha_mem_Ioo`,
  `mpsoTrajectory_alpha_mem_Ioo_of_const_mid`, `mpsoTrajectory_theta_sorted`,
  `mpsoTrajectory_theta_endpoints`, `mpsoTrajectory_vel_bounded`, `mpsoBestVal_antitone`,
  `mpsoTrajectory_pbest_antitone`, `mpsoTrajectory_dominance`, `mpsoBestVal_tendsto_iInf`:
  Trajectory box invariance, inner-radius bounds, angle monotonicity and endpoint persistence,
  scheduled velocity bounds, antitone descent of personal and global bests, dominance hierarchy,
  and infimum convergence.
* `mpsoShouldContinue`, `mpsoShouldContinue_iff`, `StopStatus.shouldContinue`,
  `StopStatus.shouldContinue_iff`, `isTerminated_of_not_mpsoShouldContinue`,
  `StopStatus.isTerminated_of_not_shouldContinue`, `not_mpsoShouldContinue_of_stagnation`,
  `mpsoTrajectory_terminates`: Loop continuation criteria, bridges to
  `ParticleSwarm.IsTerminated`, and finite termination for bounded-below trajectories.
* `benchmarkSwarmTrajectory`, `benchmarkSwarmBestVal`, `benchmarkSwarm_joint_invariants`,
  `benchmarkSwarm_box_and_dominance`: Joint intended-domain witness on the benchmark elliptical
  cavity (`A = 3, B = 2, H = 5, n = 10, m = 90, S = 1020, N_max = 3000, Ω = 10^10`) verifying
  `0 < R_min < H_mid`, `α ∈ (0, 1)`, sorted angles with endpoints `(0, π)`, antitone descent,
  infimum convergence, box containment, dominance hierarchy, and finite termination.

## Source correspondence

* Section 4.1 & Algorithm 2: `mpsoStep`, `mpsoTrajectory`, `mpsoBestVal`,
  `mpsoBestVal_antitone`, `mpsoTrajectory_pbest_antitone`, `mpsoTrajectory_dominance`,
  `mpsoBestVal_tendsto_iInf`, `mpsoShouldContinue`, `mpsoShouldContinue_iff`,
  `StopStatus.shouldContinue`, `StopStatus.shouldContinue_iff`,
  `isTerminated_of_not_mpsoShouldContinue`, `StopStatus.isTerminated_of_not_shouldContinue`,
  `not_mpsoShouldContinue_of_stagnation`, `mpsoTrajectory_terminates`.
* Section 4.1 & Algorithm 4: Scheduled inertia, learning weights, and velocity
  bounds in `mpsoStep` and `mpsoTrajectory_vel_bounded`.
* Section 4.1 & Algorithm 5: `cVelStep`, `standardThetaVelStep`,
  `literalAlg5ThetaVelStep`, `literalAlg5_cogTerm_eq_zero`, `mpsoTrajectory_c_mem_box`,
  `mpsoTrajectory_theta_sorted`, `mpsoTrajectory_theta_endpoints`.
* Section 4.2–4.3, `\label{eq.14}`–`\label{eq.20}`, Figure 2, & Figure 3:
  `benchmarkSwarmConfig`, `benchmarkSwarmTrajectory`, `benchmarkSwarmBestVal`,
  `benchmarkSwarm_joint_invariants`, `benchmarkSwarm_box_and_dominance`.

## Source formalization notes

* In `arXiv:2209.05752`, Algorithm 2, Line 19 (`manu.tex:549`) writes `F_2` in
  place of `F_{N+1}` when updating `F_{N+1}(C_gbest, θ_gbest) ← F(C_ibest[:,j], θ_ibest[:,j])`.
* In `arXiv:2209.05752`, Algorithm 3, Lines 22–31 initialize `C_gbest[i] ← Ω`,
  `θ_gbest[i] ← Ω`, and `F(C[:,j], θ[:,j]) ← Ω` using the penalty factor `Ω` as an out-of-domain
  sentinel (`alg3_sentinel_out_of_domain`) prior to the first iteration.
* In `arXiv:2209.05752`, Algorithm 5, Line 18 (`manu.tex:652–655`) prints the
  angle velocity update as `θ_v[i,j] ← w · θ_v[i,j] + d_1 · r_1 · (θ_ibest[i,j] - θ_ibest[i,j]) +
  d_2 · r_2 · (θ_gbest[i] - θ_ibest[i,j])`, writing `θ_ibest[i,j]` instead of `θ[i,j]` in both
  difference terms and causing the cognitive term `d_1 · r_1 · (θ_ibest[i,j] - θ_ibest[i,j])` to
  vanish identically. Both the standard PSO angle velocity update (`standardThetaVelStep`) and the
  literal printed formula (`literalAlg5ThetaVelStep`, with `literalAlg5_cogTerm_eq_zero` and
  `literalAlg5_ne_standardThetaVelStep`) are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2209_05752

open PaperLib

/-! ### 1. Single-Step Modified PSO Update and Trajectory -/

section DynamicsAndTrajectory

/-- Single-step velocity update for mapping coefficients `C`, clamped to `[cVelMin, cVelMax]`. -/
def cVelStep (w d₁ d₂ cVelMin cVelMax r₁ r₂ : ℝ) {d : ℕ}
    (C Cv Cibest Cgbest : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ clampVal cVelMin cVelMax
    (w * Cv i + d₁ * r₁ * (Cibest i - C i) + d₂ * r₂ * (Cgbest i - C i))

lemma cVelStep_def (w d₁ d₂ cVelMin cVelMax r₁ r₂ : ℝ) {d : ℕ} (C Cv Cibest Cgbest : Fin d → ℝ) :
    cVelStep w d₁ d₂ cVelMin cVelMax r₁ r₂ C Cv Cibest Cgbest = fun i ↦ clampVal cVelMin cVelMax
      (w * Cv i + d₁ * r₁ * (Cibest i - C i) + d₂ * r₂ * (Cgbest i - C i)) := rfl

@[simp, grind =] theorem cVelStep_apply (w d₁ d₂ cVelMin cVelMax r₁ r₂ : ℝ) {d : ℕ}
    (C Cv Cibest Cgbest : Fin d → ℝ) (i : Fin d) :
    cVelStep w d₁ d₂ cVelMin cVelMax r₁ r₂ C Cv Cibest Cgbest i = clampVal cVelMin cVelMax
      (w * Cv i + d₁ * r₁ * (Cibest i - C i) + d₂ * r₂ * (Cgbest i - C i)) := rfl

/-- Standard PSO velocity update for polar angles `θ`, clamped to `[θVelMin, θVelMax]`. -/
def standardThetaVelStep (w d₁ d₂ θVelMin θVelMax r₁ r₂ : ℝ) {m : ℕ}
    (θ θv θibest θgbest : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ clampVal θVelMin θVelMax
    (w * θv i + d₁ * r₁ * (θibest i - θ i) + d₂ * r₂ * (θgbest i - θ i))

lemma standardThetaVelStep_def (w d₁ d₂ θVelMin θVelMax r₁ r₂ : ℝ) {m : ℕ}
    (θ θv θibest θgbest : Fin m → ℝ) :
    standardThetaVelStep w d₁ d₂ θVelMin θVelMax r₁ r₂ θ θv θibest θgbest =
      fun i ↦ clampVal θVelMin θVelMax
        (w * θv i + d₁ * r₁ * (θibest i - θ i) + d₂ * r₂ * (θgbest i - θ i)) := rfl

@[simp, grind =] theorem standardThetaVelStep_apply (w d₁ d₂ θVelMin θVelMax r₁ r₂ : ℝ) {m : ℕ}
    (θ θv θibest θgbest : Fin m → ℝ) (i : Fin m) :
    standardThetaVelStep w d₁ d₂ θVelMin θVelMax r₁ r₂ θ θv θibest θgbest i =
      clampVal θVelMin θVelMax
        (w * θv i + d₁ * r₁ * (θibest i - θ i) + d₂ * r₂ * (θgbest i - θ i)) := rfl

/-- Literal printed angle velocity update where both cognitive and social difference terms subtract
`θibest i` instead of `θ i`. -/
def literalAlg5ThetaVelStep (w d₁ d₂ θVelMin θVelMax r₁ r₂ : ℝ) {m : ℕ}
    (θv θibest θgbest : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ clampVal θVelMin θVelMax
    (w * θv i + d₁ * r₁ * (θibest i - θibest i) + d₂ * r₂ * (θgbest i - θibest i))

lemma literalAlg5ThetaVelStep_def (w d₁ d₂ θVelMin θVelMax r₁ r₂ : ℝ) {m : ℕ}
    (θv θibest θgbest : Fin m → ℝ) :
    literalAlg5ThetaVelStep w d₁ d₂ θVelMin θVelMax r₁ r₂ θv θibest θgbest =
      fun i ↦ clampVal θVelMin θVelMax
        (w * θv i + d₁ * r₁ * (θibest i - θibest i) + d₂ * r₂ * (θgbest i - θibest i)) := rfl

@[simp, grind =] theorem literalAlg5ThetaVelStep_apply (w d₁ d₂ θVelMin θVelMax r₁ r₂ : ℝ) {m : ℕ}
    (θv θibest θgbest : Fin m → ℝ) (i : Fin m) :
    literalAlg5ThetaVelStep w d₁ d₂ θVelMin θVelMax r₁ r₂ θv θibest θgbest i =
      clampVal θVelMin θVelMax
        (w * θv i + d₁ * r₁ * (θibest i - θibest i) + d₂ * r₂ * (θgbest i - θibest i)) := rfl

/-- The cognitive term `d₁ * r₁ * (θibest j i - θibest j i)` in `literalAlg5ThetaVelStep` vanishes
identically. -/
theorem literalAlg5_cogTerm_eq_zero (d₁ r₁ : ℝ) {m S : ℕ}
    (θibest : Fin S → Fin m → ℝ) (j : Fin S) (i : Fin m) :
    d₁ * r₁ * (θibest j i - θibest j i) = 0 := by ring

/-- Simplified form of `literalAlg5ThetaVelStep` without the vanishing cognitive term. -/
theorem literalAlg5ThetaVelStep_eq (w d₁ d₂ θVelMin θVelMax r₁ r₂ : ℝ) {m : ℕ}
    (θv θibest θgbest : Fin m → ℝ) (i : Fin m) :
    literalAlg5ThetaVelStep w d₁ d₂ θVelMin θVelMax r₁ r₂ θv θibest θgbest i =
      clampVal θVelMin θVelMax (w * θv i + d₂ * r₂ * (θgbest i - θibest i)) := by
  rw [literalAlg5ThetaVelStep_apply, sub_self, mul_zero, add_zero]

/-- Concrete counterexample showing that `literalAlg5ThetaVelStep` differs from
`standardThetaVelStep` on benchmark schedule parameters when `θ_ibest ≠ θ`. -/
theorem literalAlg5_ne_standardThetaVelStep :
    let w := inertiaSched 0 defaultNmax; let d₁ := cogSched 0 defaultNmax
    let d₂ := socSched 0 defaultNmax; let θvMin := thetaVelMinSched 0 defaultNmax
    let θvMax := thetaVelMaxSched 0 defaultNmax
    let θ : Fin 1 → ℝ := fun _ ↦ 0; let θv : Fin 1 → ℝ := fun _ ↦ 0
    let θibest : Fin 1 → ℝ := fun _ ↦ 1 / 500; let θgbest : Fin 1 → ℝ := fun _ ↦ 0
    literalAlg5ThetaVelStep w d₁ d₂ θvMin θvMax (1 / 2) 0 θv θibest θgbest 0 ≠
      standardThetaVelStep w d₁ d₂ θvMin θvMax (1 / 2) 0 θ θv θibest θgbest 0 := by
  simp only [literalAlg5ThetaVelStep_apply, standardThetaVelStep_apply, inertiaSched_def,
    cogSched_def, socSched_def, thetaVelMinSched_def, thetaVelMaxSched_def, linSched_zero,
    clampVal_def]
  change min (0.01 : ℝ) (max (-0.01) (0.7 * 0 + 2.5 * (1 / 2) * (1 / 500 - 1 / 500) +
    0.9 * 0 * (0 - 1 / 500))) ≠
    min (0.01 : ℝ) (max (-0.01) (0.7 * 0 + 2.5 * (1 / 2) * (1 / 500 - 0) +
      0.9 * 0 * (0 - 0)))
  norm_num

/-- Single iteration step of the Modified PSO algorithm at step index `N` (clamping schedule index
at `min N Nmax`). -/
noncomputable def mpsoStep {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) (e : SwarmEnsemble n m S) : SwarmEnsemble n m S :=
  let k := min N Nmax
  let w := inertiaSched k Nmax
  let d₁ := cogSched k Nmax
  let d₂ := socSched k Nmax
  let cvMin := cVelMinSched k Nmax
  let cvMax := cVelMaxSched k Nmax
  let θvMin := thetaVelMinSched k Nmax
  let θvMax := thetaVelMaxSched k Nmax
  let Cv' : Fin S → Fin (n + 2) → ℝ := fun j ↦
    cVelStep w d₁ d₂ cvMin cvMax (r₁C j) (r₂C j) (e.C j) (e.Cv j) (e.Cibest j) e.Cgbest
  let θv' : Fin S → Fin m → ℝ := fun j ↦
    standardThetaVelStep w d₁ d₂ θvMin θvMax (r₁θ j) (r₂θ j)
      (e.θ j) (e.θv j) (e.θibest j) e.θgbest
  let C' : Fin S → Fin (n + 2) → ℝ := fun j ↦ clampVec cMinVec cMaxVec (e.C j + Cv' j)
  let θ' : Fin S → Fin m → ℝ := fun j ↦
    if useSort then projectAngles (e.θ j + θv' j) else clampAngles (e.θ j + θv' j)
  let pbest' : Fin S → (Fin (n + 2) → ℝ) × (Fin m → ℝ) := fun j ↦
    ParticleSwarm.nextPBest (mpsoObj Ω x₀ y₀) (C' j, θ' j) (e.Cibest j, e.θibest j)
  let gbest' : (Fin (n + 2) → ℝ) × (Fin m → ℝ) :=
    if hS : 0 < S then
      let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
      ParticleSwarm.nextGBest (mpsoObj Ω x₀ y₀) pbest' (e.Cgbest, e.θgbest)
    else (e.Cgbest, e.θgbest)
  { C := C', θ := θ', Cv := Cv', θv := θv',
    Cibest := fun j ↦ (pbest' j).1, θibest := fun j ↦ (pbest' j).2,
    Cgbest := gbest'.1, θgbest := gbest'.2 }

lemma mpsoStep_pbest_eq {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) (e : SwarmEnsemble n m S) (j : Fin S) :
    let e' := mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e
    (e'.Cibest j, e'.θibest j) =
      ParticleSwarm.nextPBest (mpsoObj Ω x₀ y₀) (e'.C j, e'.θ j) (e.Cibest j, e.θibest j) := by
  intro e'; dsimp only [e', mpsoStep]

lemma mpsoStep_gbest_eq_of_pos {n m S : ℕ} (hS : 0 < S) (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) (e : SwarmEnsemble n m S) :
    let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    let e' := mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e
    (e'.Cgbest, e'.θgbest) =
      ParticleSwarm.nextGBest (mpsoObj Ω x₀ y₀)
        (fun j ↦ (e'.Cibest j, e'.θibest j)) (e.Cgbest, e.θgbest) := by
  intro _ e'; dsimp only [e', mpsoStep]
  by_cases h : 0 < S
  · simp only [h, ↓reduceDIte]
  · exact absurd hS h

lemma mpsoStep_gbest_eq_of_not_pos {n m S : ℕ} (hS : ¬ 0 < S) (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) (e : SwarmEnsemble n m S) :
    let e' := mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e
    (e'.Cgbest, e'.θgbest) = (e.Cgbest, e.θgbest) := by
  intro e'; dsimp only [e', mpsoStep]
  by_cases h : 0 < S <;> [exact absurd h hS; simp only [h, ↓reduceDIte]]

/-- Full trajectory `N ↦ SwarmEnsemble n m S` of the Modified PSO algorithm initialized by
`initSwarm` and iterated by `mpsoStep`. -/
noncomputable def mpsoTrajectory {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) : ℕ → SwarmEnsemble n m S
  | 0 => initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀
  | N + 1 => mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ (r₁C N) (r₂C N) (r₁θ N) (r₂θ N) N
      (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N)

@[simp, grind =] theorem mpsoTrajectory_zero {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) :
    mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ 0 =
      initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀ := rfl

@[simp, grind =] theorem mpsoTrajectory_succ {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) :
    mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ (N + 1) =
      mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ (r₁C N) (r₂C N) (r₁θ N) (r₂θ N) N
        (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N) := rfl

/-- Sequence of global-best penalty values `F(C_gbest, θ_gbest)` along `mpsoTrajectory`. -/
noncomputable def mpsoBestVal {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) : ℝ :=
  let s := mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N
  penaltyFn Ω x₀ y₀ s.Cgbest s.θgbest

lemma mpsoBestVal_def {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) :
    mpsoBestVal useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N =
      let s := mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N
      penaltyFn Ω x₀ y₀ s.Cgbest s.θgbest := rfl

/-- Configuration parameters for a Modified PSO run over `S` particles, `n + 2` mapping
coefficients, and `m` boundary sample points. -/
@[ext] structure SwarmConfig (n m S : ℕ) where
  /-- Whether to apply ascending angle sorting after angle clamping. -/
  useSort : Bool
  /-- Maximum iteration count `N_max` for linear schedules and stopping checks. -/
  Nmax : ℕ
  /-- Improvement threshold `VTR` for the stopping condition. -/
  VTR : ℝ
  /-- Lower search-box bounds `C_min` on mapping coefficients. -/
  cMinVec : Fin (n + 2) → ℝ
  /-- Upper search-box bounds `C_max` on mapping coefficients. -/
  cMaxVec : Fin (n + 2) → ℝ
  /-- Exterior penalty weight `Ω`. -/
  Ω : ℝ
  /-- Horizontal target coordinates `x_i^0` of the boundary sample points. -/
  x₀ : Fin m → ℝ
  /-- Vertical target coordinates `y_i^0` of the boundary sample points. -/
  y₀ : Fin m → ℝ

/-- Trajectory induced by a `SwarmConfig`. -/
noncomputable def SwarmConfig.trajectory {n m S : ℕ} (cfg : SwarmConfig n m S)
    (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) : ℕ → SwarmEnsemble n m S :=
  mpsoTrajectory cfg.useSort cfg.Nmax cfg.cMinVec cfg.cMaxVec rC θInit cfg.Ω cfg.x₀ cfg.y₀
    r₁C r₂C r₁θ r₂θ

/-- Global-best penalty sequence induced by a `SwarmConfig`. -/
noncomputable def SwarmConfig.bestVal {n m S : ℕ} (cfg : SwarmConfig n m S)
    (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) : ℝ :=
  mpsoBestVal cfg.useSort cfg.Nmax cfg.cMinVec cfg.cMaxVec rC θInit cfg.Ω cfg.x₀ cfg.y₀
    r₁C r₂C r₁θ r₂θ N

/-- Stopping-criterion state storing previous and current global-best penalty values and the
iteration counter. -/
@[ext] structure StopStatus where
  /-- Preceding global-best penalty value `F_N(C_gbest, θ_gbest)`. -/
  fPrev : ℝ
  /-- Current global-best penalty value `F_{N+1}(C_gbest, θ_gbest)`. -/
  fCurr : ℝ
  /-- Iteration counter `N`. -/
  iter : ℕ

/-- When `0 < S` and velocity clamping is inactive at step `N` under matching `SwarmCoeffs`,
`(mpsoStep ... e).toHorizonState` agrees with `ParticleSwarm.swarmStep`. -/
theorem toHorizonState_mpsoStep_eq_swarmStep {n m S : ℕ} (hS : 0 < S) (useSort : Bool)
    (Nmax : ℕ) (cMinVec cMaxVec : Fin (n + 2) → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) (e : SwarmEnsemble n m S)
    (c : ParticleSwarm.SwarmCoeffs (Fin S))
    (hw : c.inertia N = inertiaSched (min N Nmax) Nmax)
    (hcogC : ∀ j, c.cognitive * c.cogRand N j = cogSched (min N Nmax) Nmax * r₁C j)
    (hsocC : ∀ j, c.social * c.socRand N j = socSched (min N Nmax) Nmax * r₂C j)
    (hcogθ : ∀ j, c.cognitive * c.cogRand N j = cogSched (min N Nmax) Nmax * r₁θ j)
    (hsocθ : ∀ j, c.social * c.socRand N j = socSched (min N Nmax) Nmax * r₂θ j)
    (hClampC : ∀ j i,
      inertiaSched (min N Nmax) Nmax * e.Cv j i +
        cogSched (min N Nmax) Nmax * r₁C j * (e.Cibest j i - e.C j i) +
        socSched (min N Nmax) Nmax * r₂C j * (e.Cgbest i - e.C j i) ∈
      Set.Icc (cVelMinSched (min N Nmax) Nmax) (cVelMaxSched (min N Nmax) Nmax))
    (hClampθ : ∀ j i,
      inertiaSched (min N Nmax) Nmax * e.θv j i +
        cogSched (min N Nmax) Nmax * r₁θ j * (e.θibest j i - e.θ j i) +
        socSched (min N Nmax) Nmax * r₂θ j * (e.θgbest i - e.θ j i) ∈
      Set.Icc (thetaVelMinSched (min N Nmax) Nmax) (thetaVelMaxSched (min N Nmax) Nmax)) :
    let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    let projS : (Fin (n + 2) → ℝ) × (Fin m → ℝ) → (Fin (n + 2) → ℝ) × (Fin m → ℝ) :=
      fun p ↦ (clampVec cMinVec cMaxVec p.1,
        if useSort then projectAngles p.2 else clampAngles p.2)
    (mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e).toHorizonState =
      ParticleSwarm.swarmStep (mpsoObj Ω x₀ y₀) projS c N e.toHorizonState := by
  intro _ projS
  have hvel : ∀ j,
      (cVelStep (inertiaSched (min N Nmax) Nmax) (cogSched (min N Nmax) Nmax)
          (socSched (min N Nmax) Nmax) (cVelMinSched (min N Nmax) Nmax)
          (cVelMaxSched (min N Nmax) Nmax) (r₁C j) (r₂C j) (e.C j) (e.Cv j) (e.Cibest j) e.Cgbest,
        standardThetaVelStep (inertiaSched (min N Nmax) Nmax) (cogSched (min N Nmax) Nmax)
          (socSched (min N Nmax) Nmax) (thetaVelMinSched (min N Nmax) Nmax)
          (thetaVelMaxSched (min N Nmax) Nmax) (r₁θ j) (r₂θ j)
          (e.θ j) (e.θv j) (e.θibest j) e.θgbest) =
      ParticleSwarm.nextVel c N e.toHorizonState j := by
    intro j; rw [ParticleSwarm.nextVel_apply]; ext i <;> dsimp only
    · rw [cVelStep_apply, clampVal_eq_self (hClampC j i)]
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, toHorizonState_vel,
        toHorizonState_pbest, toHorizonState_pos, toHorizonState_gbest, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hw, hcogC j, hsocC j]
    · rw [standardThetaVelStep_apply, clampVal_eq_self (hClampθ j i)]
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, toHorizonState_vel,
        toHorizonState_pbest, toHorizonState_pos, toHorizonState_gbest, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hw, hcogθ j, hsocθ j]
  refine ParticleSwarm.SwarmState.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) (funext fun j ↦ ?_) ?_
  · simp only [toHorizonState_pos, ParticleSwarm.swarmStep_pos,
      ParticleSwarm.nextPos_def, ← hvel j]; rfl
  · simp only [toHorizonState_vel, ParticleSwarm.swarmStep_vel, ← hvel j]; rfl
  · rw [toHorizonState_pbest, mpsoStep_pbest_eq, ParticleSwarm.swarmStep_pbest,
      ParticleSwarm.nextPos_def, ← hvel j]; rfl
  · rw [toHorizonState_gbest, ParticleSwarm.swarmStep_gbest, mpsoStep_gbest_eq_of_pos hS]
    congr 1; funext k; rw [mpsoStep_pbest_eq, ParticleSwarm.nextPos_def, ← hvel k]; rfl

end DynamicsAndTrajectory

/-! ### 4. Dynamical Invariants, Antitone Descent, and Convergence -/

section DynamicalInvariants

private def boxSet {d : ℕ} (lo hi : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (lo i) (hi i)}

private lemma box_mem_initSwarm {n m S : ℕ} (useSort : Bool)
    {cMinVec cMaxVec : Fin (n + 2) → ℝ} (hbox : ∀ i, cMinVec i ≤ cMaxVec i)
    {rC : Fin S → Fin (n + 2) → ℝ} (hrC : ∀ j i, rC j i ∈ Set.Icc 0 1)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) :
    let e := initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀
    (∀ j, e.C j ∈ boxSet cMinVec cMaxVec) ∧ (∀ j, e.Cibest j ∈ boxSet cMinVec cMaxVec) ∧
      (e.Cgbest ∈ boxSet cMinVec cMaxVec) := by
  intro e
  have hC : ∀ j, e.C j ∈ boxSet cMinVec cMaxVec := fun j i ↦ by
    obtain ⟨h0, h1⟩ := hrC j i; have hi := hbox i
    dsimp only [e]; rw [initSwarm_C]
    refine ⟨?_, ?_⟩ <;> nlinarith
  refine ⟨hC, hC, fun i ↦ ?_⟩
  by_cases hS : 0 < S
  · let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    rw [initSwarm_Cgbest_eq_of_pos hS]; exact hC _ i
  · rw [initSwarm_Cgbest_eq_of_not_pos hS]; have hi := hbox i; exact ⟨by linarith, by linarith⟩

private lemma box_mem_mpsoStep {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    {cMinVec cMaxVec : Fin (n + 2) → ℝ} (hbox : ∀ i, cMinVec i ≤ cMaxVec i)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) {e : SwarmEnsemble n m S}
    (hIb : ∀ j, e.Cibest j ∈ boxSet cMinVec cMaxVec) (hGb : e.Cgbest ∈ boxSet cMinVec cMaxVec) :
    let e' := mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e
    (∀ j, e'.C j ∈ boxSet cMinVec cMaxVec) ∧ (∀ j, e'.Cibest j ∈ boxSet cMinVec cMaxVec) ∧
      (e'.Cgbest ∈ boxSet cMinVec cMaxVec) := by
  intro e'
  let K : Set ((Fin (n + 2) → ℝ) × (Fin m → ℝ)) := {p | p.1 ∈ boxSet cMinVec cMaxVec}
  have hC' : ∀ j, (e'.C j, e'.θ j) ∈ K := fun j i ↦ clampVec_mem hbox _ i
  have hIb' : ∀ j, (e'.Cibest j, e'.θibest j) ∈ K := fun j ↦ by
    rw [mpsoStep_pbest_eq]; exact ParticleSwarm.nextPBest_mem (mpsoObj Ω x₀ y₀) (hC' j) (hIb j)
  have hGb' : (e'.Cgbest, e'.θgbest) ∈ K := by
    by_cases hS : 0 < S
    · let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
      rw [mpsoStep_gbest_eq_of_pos hS]
      exact ParticleSwarm.nextGBest_mem (mpsoObj Ω x₀ y₀) hIb' hGb
    · rw [mpsoStep_gbest_eq_of_not_pos hS]; exact hGb
  exact ⟨hC', hIb', hGb'⟩

private lemma box_mem_mpsoTrajectory {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    {cMinVec cMaxVec : Fin (n + 2) → ℝ} (hbox : ∀ i, cMinVec i ≤ cMaxVec i)
    {rC : Fin S → Fin (n + 2) → ℝ} (hrC : ∀ j i, rC j i ∈ Set.Icc 0 1) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) :
    let e := mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N
    (∀ j, e.C j ∈ boxSet cMinVec cMaxVec) ∧ (∀ j, e.Cibest j ∈ boxSet cMinVec cMaxVec) ∧
      (e.Cgbest ∈ boxSet cMinVec cMaxVec) := by
  induction N with
  | zero => exact box_mem_initSwarm useSort hbox hrC θInit Ω x₀ y₀
  | succ N ih =>
    exact box_mem_mpsoStep useSort Nmax hbox Ω x₀ y₀ (r₁C N) (r₂C N) (r₁θ N) (r₂θ N) N
      ih.2.1 ih.2.2

/-- Box invariance of particle positions `C` along `mpsoTrajectory`. -/
theorem mpsoTrajectory_c_mem_box {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    {cMinVec cMaxVec : Fin (n + 2) → ℝ} (hbox : ∀ i, cMinVec i ≤ cMaxVec i)
    {rC : Fin S → Fin (n + 2) → ℝ} (hrC : ∀ j i, rC j i ∈ Set.Icc 0 1) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S)
    (i : Fin (n + 2)) :
    (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N).C j i ∈
      Set.Icc (cMinVec i) (cMaxVec i) :=
  (box_mem_mpsoTrajectory useSort Nmax hbox hrC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N).1 j i

/-- Box invariance of personal-best positions `Cibest` along `mpsoTrajectory`. -/
theorem mpsoTrajectory_cibest_mem_box {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    {cMinVec cMaxVec : Fin (n + 2) → ℝ} (hbox : ∀ i, cMinVec i ≤ cMaxVec i)
    {rC : Fin S → Fin (n + 2) → ℝ} (hrC : ∀ j i, rC j i ∈ Set.Icc 0 1) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S)
    (i : Fin (n + 2)) :
    (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).Cibest j i ∈ Set.Icc (cMinVec i) (cMaxVec i) :=
  (box_mem_mpsoTrajectory useSort Nmax hbox hrC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N).2.1 j i

/-- Box invariance of global-best position `Cgbest` along `mpsoTrajectory`. -/
theorem mpsoTrajectory_cgbest_mem_box {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    {cMinVec cMaxVec : Fin (n + 2) → ℝ} (hbox : ∀ i, cMinVec i ≤ cMaxVec i)
    {rC : Fin S → Fin (n + 2) → ℝ} (hrC : ∀ j i, rC j i ∈ Set.Icc 0 1) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (i : Fin (n + 2)) :
    (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).Cgbest i ∈ Set.Icc (cMinVec i) (cMaxVec i) :=
  (box_mem_mpsoTrajectory useSort Nmax hbox hrC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N).2.2 i

/-- With `0 < Rmin ≤ Hmid` and search box `[cMin n Rmin Hmid, cMax n]`, the inner radius
`alphaOf ((traj N).C j)` remains in `Set.Ioc 0 1` (`0 < α ≤ 1`) across all iterations. -/
theorem mpsoTrajectory_alpha_mem_Ioc {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    {Rmin Hmid : ℝ} (hR : 0 < Rmin) (hRH : Rmin ≤ Hmid) {rC : Fin S → Fin (n + 2) → ℝ}
    (hrC : ∀ j i, rC j i ∈ Set.Icc 0 1) (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    alphaOf ((mpsoTrajectory useSort Nmax (cMin n Rmin Hmid) (cMax n) rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).C j) ∈ Set.Ioc 0 1 := by
  have hmem := mpsoTrajectory_c_mem_box useSort Nmax (cMin_le_cMax n hR hRH) hrC
    θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N j 0
  have ha0 : 0 < cMinAlpha Rmin Hmid := (cMinAlpha_mem_Ioc hR hRH).1
  rw [alphaOf_def]; rw [cMin_zero] at hmem; rw [cMax_zero] at hmem
  exact ⟨ha0.trans_le hmem.1, hmem.2⟩

/-- Whenever `0 < cMinVec 0` and `cMaxVec 0 < 1` (with `cMinVec ≤ cMaxVec`),
`alphaOf ((traj N).C j)` stays strictly inside `Set.Ioo 0 1` across all iterations. -/
theorem mpsoTrajectory_alpha_mem_Ioo {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    {cMinVec cMaxVec : Fin (n + 2) → ℝ} (hbox : ∀ i, cMinVec i ≤ cMaxVec i)
    (hα0 : 0 < cMinVec 0) (hα1 : cMaxVec 0 < 1) {rC : Fin S → Fin (n + 2) → ℝ}
    (hrC : ∀ j i, rC j i ∈ Set.Icc 0 1) (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    alphaOf ((mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).C j) ∈ Set.Ioo 0 1 := by
  have hmem := mpsoTrajectory_c_mem_box useSort Nmax hbox hrC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N j 0
  rw [alphaOf_def]; exact ⟨hα0.trans_le hmem.1, hmem.2.trans_lt hα1⟩

private lemma mpsoStep_alpha_mid_step {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    {Rmin Hmid αMid : ℝ} (hMidMem : αMid ∈ Set.Icc (cMinAlpha Rmin Hmid) 1)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (k : ℕ)
    {e : SwarmEnsemble n m S} (ihC : ∀ p, e.C p 0 = αMid) (ihCv : ∀ p, e.Cv p 0 = 0)
    (ihIb : ∀ p, e.Cibest p 0 = αMid) (ihGb : e.Cgbest 0 = αMid) :
    let e' := mpsoStep useSort Nmax (cMin n Rmin Hmid) (cMax n) Ω x₀ y₀ r₁C r₂C r₁θ r₂θ k e
    (∀ p, e'.C p 0 = αMid) ∧ (∀ p, e'.Cv p 0 = 0) ∧
      (∀ p, e'.Cibest p 0 = αMid) ∧ (e'.Cgbest 0 = αMid) := by
  intro e'
  have hkLe : min k Nmax ≤ Nmax := Nat.min_le_right k Nmax
  have hCv' : ∀ p, e'.Cv p 0 = 0 := by
    intro p; dsimp only [e', mpsoStep]; rw [cVelStep_apply, ihCv p, ihIb p, ihGb, ihC p]
    have hzero : inertiaSched (min k Nmax) Nmax * 0 +
        cogSched (min k Nmax) Nmax * r₁C p * (αMid - αMid) +
        socSched (min k Nmax) Nmax * r₂C p * (αMid - αMid) = 0 := by ring
    rw [hzero]; exact clampVal_eq_self ⟨(cVelMinSched_neg hkLe).le, (cVelMaxSched_pos hkLe).le⟩
  have hC' : ∀ p, e'.C p 0 = αMid := by
    intro p; have hcv := hCv' p; dsimp only [e', mpsoStep] at hcv ⊢
    rw [clampVec_apply, Pi.add_apply, ihC p, hcv, add_zero, cMin_zero, cMax_zero]
    exact clampVal_eq_self hMidMem
  let Sα : Set ((Fin (n + 2) → ℝ) × (Fin m → ℝ)) := {q | q.1 0 = αMid}
  have hIb' : ∀ p, e'.Cibest p 0 = αMid := fun p ↦ by
    change (e'.Cibest p, e'.θibest p) ∈ Sα; rw [mpsoStep_pbest_eq]
    exact ParticleSwarm.nextPBest_mem (S := Sα) (mpsoObj Ω x₀ y₀) (hC' p) (ihIb p)
  have hGb' : e'.Cgbest 0 = αMid := by
    change (e'.Cgbest, e'.θgbest) ∈ Sα
    by_cases hS : 0 < S
    · let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
      rw [mpsoStep_gbest_eq_of_pos hS]
      exact ParticleSwarm.nextGBest_mem (S := Sα) (mpsoObj Ω x₀ y₀) hIb' ihGb
    · rw [mpsoStep_gbest_eq_of_not_pos hS]; exact ihGb
  exact ⟨hC', hCv', hIb', hGb'⟩

/-- With `0 < Rmin < Hmid` and search box `[cMin n Rmin Hmid, cMax n]`, if the initial radius
coordinate starts at the box midpoint (`rC j 0 = 1 / 2`), then `alphaOf ((traj N).C j)` remains
strictly inside `Set.Ioo 0 1` along the entire trajectory. -/
theorem mpsoTrajectory_alpha_mem_Ioo_of_const_mid {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    {Rmin Hmid : ℝ} (hR : 0 < Rmin) (hRH : Rmin < Hmid) {rC : Fin S → Fin (n + 2) → ℝ}
    (hrC0 : ∀ j, rC j 0 = 1 / 2) (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    alphaOf ((mpsoTrajectory useSort Nmax (cMin n Rmin Hmid) (cMax n) rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).C j) ∈ Set.Ioo 0 1 := by
  obtain ⟨ha0, ha1⟩ := cMinAlpha_mem_Ioo hR hRH
  let αMid : ℝ := (cMinAlpha Rmin Hmid + 1) / 2
  have hMidMem : αMid ∈ Set.Icc (cMinAlpha Rmin Hmid) 1 := by
    dsimp only [αMid]; exact ⟨by linarith, by linarith⟩
  have hinv : ∀ k : ℕ,
      let e := mpsoTrajectory useSort Nmax (cMin n Rmin Hmid) (cMax n) rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ k
      (∀ p, e.C p 0 = αMid) ∧ (∀ p, e.Cv p 0 = 0) ∧
        (∀ p, e.Cibest p 0 = αMid) ∧ (e.Cgbest 0 = αMid) := by
    intro k; induction k with
    | zero =>
      have hC0 : ∀ p, (initSwarm useSort (cMin n Rmin Hmid) (cMax n)
          rC θInit Ω x₀ y₀).C p 0 = αMid := by
        intro p; rw [initSwarm_C, cMin_zero, cMax_zero, hrC0 p]; dsimp only [αMid]; ring
      refine ⟨hC0, fun _ ↦ rfl, hC0, ?_⟩
      by_cases hS : 0 < S
      · let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
        rw [mpsoTrajectory_zero, initSwarm_Cgbest_eq_of_pos hS]; exact hC0 _
      · rw [mpsoTrajectory_zero, initSwarm_Cgbest_eq_of_not_pos hS, cMin_zero, cMax_zero]
    | succ k ih =>
      exact mpsoStep_alpha_mid_step useSort Nmax hMidMem Ω x₀ y₀
        (r₁C k) (r₂C k) (r₁θ k) (r₂θ k) k ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  rw [alphaOf_def, (hinv N).1 j]; dsimp only [αMid]; exact ⟨by linarith, by linarith⟩

private def angleInvariantSet (useSort : Bool) (m : ℕ) : Set (Fin m → ℝ) := {θ |
  (useSort = true → Monotone θ) ∧
  (∀ i, θ i ∈ Set.Icc 0 Real.pi) ∧
  (∀ hm : 2 ≤ m, θ ⟨0, by omega⟩ = 0 ∧ θ ⟨m - 1, by omega⟩ = Real.pi)}

private lemma theta_invariants_initSwarm {n m S : ℕ} (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) :
    let e := initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀
    (∀ j, e.θ j ∈ angleInvariantSet useSort m) ∧
      (∀ j, e.θibest j ∈ angleInvariantSet useSort m) ∧
      (e.θgbest ∈ angleInvariantSet useSort m) := by
  intro e
  have hgen : ∀ φ : Fin m → ℝ,
      (if useSort then projectAngles φ else clampAngles φ) ∈ angleInvariantSet useSort m := by
    intro φ; cases useSort
    · exact ⟨fun h ↦ (by cases h), clampAngles_mem_Icc φ, fun hm ↦ clampAngles_endpoints hm φ⟩
    · exact ⟨fun _ ↦ projectAngles_monotone φ, projectAngles_mem_Icc φ,
        fun hm ↦ projectAngles_endpoints hm φ⟩
  have hθ : ∀ j, e.θ j ∈ angleInvariantSet useSort m := fun j ↦ hgen (θInit j)
  refine ⟨hθ, hθ, ?_⟩
  by_cases hS : 0 < S
  · let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    rw [initSwarm_θgbest_eq_of_pos hS]; exact hθ _
  · rw [initSwarm_θgbest_eq_of_not_pos hS]; exact hgen 0

private lemma theta_invariants_mpsoStep {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) {e : SwarmEnsemble n m S}
    (hIb : ∀ j, e.θibest j ∈ angleInvariantSet useSort m)
    (hGb : e.θgbest ∈ angleInvariantSet useSort m) :
    let e' := mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e
    (∀ j, e'.θ j ∈ angleInvariantSet useSort m) ∧
      (∀ j, e'.θibest j ∈ angleInvariantSet useSort m) ∧
      (e'.θgbest ∈ angleInvariantSet useSort m) := by
  intro e'
  let K : Set ((Fin (n + 2) → ℝ) × (Fin m → ℝ)) := {p | p.2 ∈ angleInvariantSet useSort m}
  have hθ' : ∀ j, (e'.C j, e'.θ j) ∈ K := by
    intro j; dsimp only [K, angleInvariantSet, e', mpsoStep]; cases useSort
    · exact ⟨fun h ↦ (by cases h), clampAngles_mem_Icc _, fun hm ↦ clampAngles_endpoints hm _⟩
    · exact ⟨fun _ ↦ projectAngles_monotone _, projectAngles_mem_Icc _,
        fun hm ↦ projectAngles_endpoints hm _⟩
  have hIb' : ∀ j, (e'.Cibest j, e'.θibest j) ∈ K := fun j ↦ by
    rw [mpsoStep_pbest_eq]; exact ParticleSwarm.nextPBest_mem (mpsoObj Ω x₀ y₀) (hθ' j) (hIb j)
  have hGb' : (e'.Cgbest, e'.θgbest) ∈ K := by
    by_cases hS : 0 < S
    · let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
      rw [mpsoStep_gbest_eq_of_pos hS]
      exact ParticleSwarm.nextGBest_mem (mpsoObj Ω x₀ y₀) hIb' hGb
    · rw [mpsoStep_gbest_eq_of_not_pos hS]; exact hGb
  exact ⟨hθ', hIb', hGb'⟩

private lemma theta_invariants_mpsoTrajectory {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) :
    let e := mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N
    (∀ j, e.θ j ∈ angleInvariantSet useSort m) ∧
      (∀ j, e.θibest j ∈ angleInvariantSet useSort m) ∧
      (e.θgbest ∈ angleInvariantSet useSort m) := by
  induction N with
  | zero => exact theta_invariants_initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀
  | succ N ih =>
    rcases ih with ⟨_, ihIb, ihGb⟩
    exact theta_invariants_mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀
      (r₁C N) (r₂C N) (r₁θ N) (r₂θ N) N ihIb ihGb

/-- When `useSort = true`, every particle's polar angle vector `(traj N).θ j` is monotone
nondecreasing at every iteration `N`. -/
theorem mpsoTrajectory_theta_sorted {n m S : ℕ} (Nmax : ℕ) (cMinVec cMaxVec : Fin (n + 2) → ℝ)
    (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    Monotone ((mpsoTrajectory true Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
      r₁C r₂C r₁θ r₂θ N).θ j) :=
  (theta_invariants_mpsoTrajectory true Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
    r₁C r₂C r₁θ r₂θ N).1 j |>.1 rfl

/-- Every particle's polar angle `(traj N).θ j i` lies in `[0, π]` at every iteration `N`. -/
theorem mpsoTrajectory_theta_mem_Icc {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) (i : Fin m) :
    (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N).θ j i ∈
      Set.Icc 0 Real.pi :=
  (theta_invariants_mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
    r₁C r₂C r₁θ r₂θ N).1 j |>.2.1 i

/-- For `2 ≤ m`, every particle's polar angle vector `(traj N).θ j` satisfies the pinned endpoint
conditions `θ_0 = 0` and `θ_{m - 1} = π` at every iteration `N`. -/
theorem mpsoTrajectory_theta_endpoints {n m S : ℕ} (useSort : Bool) (hm : 2 ≤ m) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).θ j ⟨0, by omega⟩ = 0 ∧
      (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).θ j ⟨m - 1, by omega⟩ = Real.pi :=
  (theta_invariants_mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
    r₁C r₂C r₁θ r₂θ N).1 j |>.2.2 hm

/-- When `useSort = true`, every personal-best angle vector `(traj N).θibest j` is monotone
nondecreasing at every iteration `N`. -/
theorem mpsoTrajectory_theta_ibest_sorted {n m S : ℕ} (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    Monotone ((mpsoTrajectory true Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
      r₁C r₂C r₁θ r₂θ N).θibest j) :=
  (theta_invariants_mpsoTrajectory true Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
    r₁C r₂C r₁θ r₂θ N).2.1 j |>.1 rfl

/-- When `useSort = true`, the global-best angle vector `(traj N).θgbest` is monotone
nondecreasing at every iteration `N`. -/
theorem mpsoTrajectory_theta_gbest_sorted {n m S : ℕ} (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) :
    Monotone ((mpsoTrajectory true Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
      r₁C r₂C r₁θ r₂θ N).θgbest) :=
  (theta_invariants_mpsoTrajectory true Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
    r₁C r₂C r₁θ r₂θ N).2.2.1 rfl

/-- For `2 ≤ m`, every personal-best angle vector `(traj N).θibest j` preserves endpoints
`0` and `π`. -/
theorem mpsoTrajectory_theta_ibest_endpoints {n m S : ℕ} (useSort : Bool) (hm : 2 ≤ m) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).θibest j ⟨0, by omega⟩ = 0 ∧
      (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).θibest j ⟨m - 1, by omega⟩ = Real.pi :=
  (theta_invariants_mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
    r₁C r₂C r₁θ r₂θ N).2.1 j |>.2.2 hm

/-- For `2 ≤ m`, the global-best angle vector `(traj N).θgbest` preserves endpoints `0` and `π`. -/
theorem mpsoTrajectory_theta_gbest_endpoints {n m S : ℕ} (useSort : Bool) (hm : 2 ≤ m) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) :
    (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).θgbest ⟨0, by omega⟩ = 0 ∧
      (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N).θgbest ⟨m - 1, by omega⟩ = Real.pi :=
  (theta_invariants_mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
    r₁C r₂C r₁θ r₂θ N).2.2.2.2 hm

/-- When `useSort = true`, the exterior angle penalty vanishes on every particle across all
iterations. -/
theorem mpsoTrajectory_anglePenalty_eq_zero {n m S : ℕ} (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    anglePenalty ((mpsoTrajectory true Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
      r₁C r₂C r₁θ r₂θ N).θ j) = 0 :=
  (anglePenalty_eq_zero_iff _).mpr
    (mpsoTrajectory_theta_sorted Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N j)

/-- Under `useSort = true`, `0 < cMinVec 0`, `cMaxVec 0 < 1`, and `cMinVec ≤ cMaxVec`, every
particle configuration `((traj N).C j, (traj N).θ j)` belongs to `sortedAnnulusDomain n m`. -/
theorem mpsoTrajectory_mem_sortedAnnulusDomain {n m S : ℕ} (Nmax : ℕ)
    {cMinVec cMaxVec : Fin (n + 2) → ℝ} (hbox : ∀ i, cMinVec i ≤ cMaxVec i)
    (hα0 : 0 < cMinVec 0) (hα1 : cMaxVec 0 < 1) {rC : Fin S → Fin (n + 2) → ℝ}
    (hrC : ∀ j i, rC j i ∈ Set.Icc 0 1) (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    let e := mpsoTrajectory true Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N
    (e.C j, e.θ j) ∈ sortedAnnulusDomain n m := by
  rw [mem_sortedAnnulusDomain_iff]
  exact ⟨mpsoTrajectory_alpha_mem_Ioo true Nmax hbox hα0 hα1 hrC θInit Ω x₀ y₀
      r₁C r₂C r₁θ r₂θ N j,
    mpsoTrajectory_theta_sorted Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N j,
    mpsoTrajectory_theta_mem_Icc true Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N j,
    fun hm ↦ mpsoTrajectory_theta_endpoints true hm Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
      r₁C r₂C r₁θ r₂θ N j⟩

/-- At every step `N + 1`, the updated velocities `Cv` and `θv` stay inside the scheduled bounds
`[cVelMinSched (min N Nmax) Nmax, cVelMaxSched (min N Nmax) Nmax]` and
`[thetaVelMinSched (min N Nmax) Nmax, thetaVelMaxSched (min N Nmax) Nmax]`. -/
theorem mpsoTrajectory_vel_bounded {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    let e := mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ (N + 1)
    (∀ i : Fin (n + 2),
      e.Cv j i ∈ Set.Icc (cVelMinSched (min N Nmax) Nmax) (cVelMaxSched (min N Nmax) Nmax)) ∧
    (∀ i : Fin m, e.θv j i ∈
      Set.Icc (thetaVelMinSched (min N Nmax) Nmax) (thetaVelMaxSched (min N Nmax) Nmax)) :=
  ⟨fun _ ↦ clampVal_mem_Icc (cVelMinSched_le_cVelMaxSched (Nat.min_le_right N Nmax)) _,
   fun _ ↦ clampVal_mem_Icc (thetaVelMinSched_le_thetaVelMaxSched (Nat.min_le_right N Nmax)) _⟩

private lemma mpsoStep_pbest_val_le {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) (e : SwarmEnsemble n m S) (j : Fin S) :
    let e' := mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e
    penaltyFn Ω x₀ y₀ (e'.Cibest j) (e'.θibest j) ≤
      penaltyFn Ω x₀ y₀ (e.Cibest j) (e.θibest j) := by
  intro e'
  change mpsoObj Ω x₀ y₀ (e'.Cibest j, e'.θibest j) ≤ mpsoObj Ω x₀ y₀ (e.Cibest j, e.θibest j)
  rw [mpsoStep_pbest_eq]
  exact ParticleSwarm.f_nextPBest_le_curr (mpsoObj Ω x₀ y₀) (e'.C j, e'.θ j)
    (e.Cibest j, e.θibest j)

private lemma mpsoStep_gbest_val_le {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) (e : SwarmEnsemble n m S) :
    let e' := mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e
    penaltyFn Ω x₀ y₀ e'.Cgbest e'.θgbest ≤ penaltyFn Ω x₀ y₀ e.Cgbest e.θgbest := by
  intro e'
  change mpsoObj Ω x₀ y₀ (e'.Cgbest, e'.θgbest) ≤ mpsoObj Ω x₀ y₀ (e.Cgbest, e.θgbest)
  by_cases hS : 0 < S
  · let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    rw [mpsoStep_gbest_eq_of_pos hS]
    exact ParticleSwarm.f_nextGBest_le_curr (mpsoObj Ω x₀ y₀)
      (fun j ↦ (e'.Cibest j, e'.θibest j)) (e.Cgbest, e.θgbest)
  · rw [mpsoStep_gbest_eq_of_not_pos hS]

/-- Personal-best penalty value is monotonically non-increasing across all iterations for every
particle `j : Fin S`. -/
theorem mpsoTrajectory_pbest_antitone {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (j : Fin S) :
    Antitone (fun N ↦
      let e := mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N
      penaltyFn Ω x₀ y₀ (e.Cibest j) (e.θibest j)) :=
  antitone_nat_of_succ_le fun N ↦ mpsoStep_pbest_val_le useSort Nmax cMinVec cMaxVec Ω x₀ y₀
    (r₁C N) (r₂C N) (r₁θ N) (r₂θ N) N _ j

/-- Global-best penalty value `mpsoBestVal` is monotonically non-increasing across all
iterations. -/
theorem mpsoBestVal_antitone {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) :
    Antitone (mpsoBestVal useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ) :=
  antitone_nat_of_succ_le fun N ↦ mpsoStep_gbest_val_le useSort Nmax cMinVec cMaxVec Ω x₀ y₀
    (r₁C N) (r₂C N) (r₁θ N) (r₂θ N) N _

private lemma mpsoStep_dominance {n m S : ℕ} (hS : 0 < S) (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : Fin S → ℝ) (N : ℕ) (e : SwarmEnsemble n m S) (j : Fin S) :
    let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    let e' := mpsoStep useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e
    mpsoObj Ω x₀ y₀ (e'.Cgbest, e'.θgbest) ≤ mpsoObj Ω x₀ y₀ (e'.Cibest j, e'.θibest j) ∧
      mpsoObj Ω x₀ y₀ (e'.Cibest j, e'.θibest j) ≤ mpsoObj Ω x₀ y₀ (e'.C j, e'.θ j) := by
  intro _ e'
  let f : (Fin (n + 2) → ℝ) × (Fin m → ℝ) → ℝ := mpsoObj Ω x₀ y₀
  let P : Fin S → (Fin (n + 2) → ℝ) × (Fin m → ℝ) := fun k ↦ (e'.Cibest k, e'.θibest k)
  have hp : P j = ParticleSwarm.nextPBest f (e'.C j, e'.θ j) (e.Cibest j, e.θibest j) :=
    mpsoStep_pbest_eq useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e j
  have hg : (e'.Cgbest, e'.θgbest) = ParticleSwarm.nextGBest f P (e.Cgbest, e.θgbest) :=
    mpsoStep_gbest_eq_of_pos hS useSort Nmax cMinVec cMaxVec Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N e
  refine ⟨?_, ?_⟩
  · rw [hg]; exact ParticleSwarm.f_nextGBest_le_pbest f P (e.Cgbest, e.θgbest) j
  · change f (P j) ≤ f (e'.C j, e'.θ j)
    rw [hp]; exact ParticleSwarm.f_nextPBest_le_cand f (e'.C j, e'.θ j) (e.Cibest j, e.θibest j)

/-- Dominance hierarchy at every iteration `N` and particle `j`:
`F(C_gbest, θ_gbest) ≤ F(C_ibest[:, j], θ_ibest[:, j]) ≤ F(C[:, j], θ[:, j])`. -/
theorem mpsoTrajectory_dominance {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (N : ℕ) (j : Fin S) :
    let e := mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N
    mpsoBestVal useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N ≤
        penaltyFn Ω x₀ y₀ (e.Cibest j) (e.θibest j) ∧
      penaltyFn Ω x₀ y₀ (e.Cibest j) (e.θibest j) ≤ penaltyFn Ω x₀ y₀ (e.C j) (e.θ j) := by
  have hS : 0 < S := Fin.pos j
  let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  cases N with
  | zero =>
    let e₀ := initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀
    let P₀ : Fin S → (Fin (n + 2) → ℝ) × (Fin m → ℝ) := fun k ↦ (e₀.Cibest k, e₀.θibest k)
    have hg₀ := initSwarm_gbest_eq_of_pos hS useSort cMinVec cMaxVec rC θInit Ω x₀ y₀
    refine ⟨?_, le_rfl⟩
    change mpsoObj Ω x₀ y₀ (e₀.Cgbest, e₀.θgbest) ≤ mpsoObj Ω x₀ y₀ (P₀ j)
    rw [hg₀]; exact ParticleSwarm.f_bestParticleIdx_le (mpsoObj Ω x₀ y₀) P₀ j
  | succ N =>
    exact mpsoStep_dominance hS useSort Nmax cMinVec cMaxVec Ω x₀ y₀
      (r₁C N) (r₂C N) (r₁θ N) (r₂θ N) N
      (mpsoTrajectory useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ N) j

/-- Whenever `0 ≤ Ω`, `mpsoBestVal` is antitone and bounded below by `0`, hence converges to its
greatest lower bound `⨅ N, mpsoBestVal ... N`. -/
theorem mpsoBestVal_tendsto_iInf {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    {Ω : ℝ} (hΩ : 0 ≤ Ω) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) :
    Filter.Tendsto
      (mpsoBestVal useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ)
      Filter.atTop
      (nhds (⨅ N, mpsoBestVal useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀
        r₁C r₂C r₁θ r₂θ N)) := by
  let g := mpsoBestVal useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ
  have hg_bdd : BddBelow (Set.range g) :=
    ⟨0, by rintro _ ⟨N, rfl⟩; exact penaltyFn_nonneg hΩ x₀ y₀ _ _⟩
  exact tendsto_atTop_ciInf
    (mpsoBestVal_antitone useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ) hg_bdd

/-- Loop continuation predicate `VTR ≤ fPrev - fCurr ∨ N ≤ Nmax`. -/
def mpsoShouldContinue (VTR : ℝ) (Nmax : ℕ) (fPrev fCurr : ℝ) (N : ℕ) : Prop :=
  VTR ≤ fPrev - fCurr ∨ N ≤ Nmax

lemma mpsoShouldContinue_def (VTR : ℝ) (Nmax : ℕ) (fPrev fCurr : ℝ) (N : ℕ) :
    mpsoShouldContinue VTR Nmax fPrev fCurr N = (VTR ≤ fPrev - fCurr ∨ N ≤ Nmax) := rfl

@[simp, grind =] theorem mpsoShouldContinue_iff (VTR : ℝ) (Nmax : ℕ) (fPrev fCurr : ℝ) (N : ℕ) :
    mpsoShouldContinue VTR Nmax fPrev fCurr N ↔ VTR ≤ fPrev - fCurr ∨ N ≤ Nmax := Iff.rfl

/-- Equivalent characterization of loop exit `¬ mpsoShouldContinue VTR Nmax fPrev fCurr N`. -/
theorem not_mpsoShouldContinue_iff (VTR : ℝ) (Nmax : ℕ) (fPrev fCurr : ℝ) (N : ℕ) :
    ¬ mpsoShouldContinue VTR Nmax fPrev fCurr N ↔ fPrev - fCurr < VTR ∧ Nmax + 1 ≤ N := by
  rw [mpsoShouldContinue_iff, not_or, not_le, Nat.not_le, Nat.lt_iff_add_one_le]

/-- Loop exit implies `ParticleSwarm.IsTerminated` for any stagnation window `M`. -/
theorem isTerminated_of_not_mpsoShouldContinue (VTR : ℝ) (M Nmax : ℕ) (g : ℕ → ℝ) (N : ℕ)
    (hstop : ¬ mpsoShouldContinue VTR Nmax (g (N - 1)) (g N) N) :
    ParticleSwarm.IsTerminated M (Nmax + 1) g N := by
  rw [ParticleSwarm.isTerminated_iff]
  exact Or.inl ((not_mpsoShouldContinue_iff VTR Nmax (g (N - 1)) (g N) N).mp hstop).2

/-- Loop continuation predicate on `StopStatus`, delegating to `mpsoShouldContinue`. -/
def StopStatus.shouldContinue (s : StopStatus) (VTR : ℝ) (Nmax : ℕ) : Prop :=
  mpsoShouldContinue VTR Nmax s.fPrev s.fCurr s.iter

lemma StopStatus.shouldContinue_def (s : StopStatus) (VTR : ℝ) (Nmax : ℕ) :
    s.shouldContinue VTR Nmax = mpsoShouldContinue VTR Nmax s.fPrev s.fCurr s.iter := rfl

@[simp, grind =] theorem StopStatus.shouldContinue_iff (s : StopStatus) (VTR : ℝ) (Nmax : ℕ) :
    s.shouldContinue VTR Nmax ↔ VTR ≤ s.fPrev - s.fCurr ∨ s.iter ≤ Nmax := Iff.rfl

/-- Loop exit on `StopStatus` implies `ParticleSwarm.IsTerminated` for any stagnation
window `M`. -/
theorem StopStatus.isTerminated_of_not_shouldContinue (VTR : ℝ) (M Nmax : ℕ) (g : ℕ → ℝ) (N : ℕ)
    (hstop : ¬ StopStatus.shouldContinue ⟨g (N - 1), g N, N⟩ VTR Nmax) :
    ParticleSwarm.IsTerminated M (Nmax + 1) g N :=
  isTerminated_of_not_mpsoShouldContinue VTR M Nmax g N hstop

/-- Window stagnation `g N = g (N - M)` (for `1 ≤ M ≤ N` and antitone `g`) beyond `Nmax` with
`0 < VTR` implies loop exit `¬ mpsoShouldContinue VTR Nmax (g (N - 1)) (g N) N`. -/
theorem not_mpsoShouldContinue_of_stagnation {VTR : ℝ} (hVTR : 0 < VTR) {M Nmax N : ℕ}
    (hM : 1 ≤ M) {g : ℕ → ℝ} (hg : Antitone g) (hN : Nmax + 1 ≤ N)
    (hstag : M ≤ N ∧ g N = g (N - M)) :
    ¬ mpsoShouldContinue VTR Nmax (g (N - 1)) (g N) N := by
  have heq : g (N - 1) = g N :=
    (ParticleSwarm.eq_of_le_iff_forall_mem_Icc_of_antitone hg (Nat.sub_le N M)).mp
      hstag.2 (N - 1) ⟨Nat.sub_le_sub_left hM N, Nat.sub_le N 1⟩
  rw [not_mpsoShouldContinue_iff, heq, sub_self]; exact ⟨hVTR, hN⟩

/-- Sliding-window termination equivalence for `mpsoBestVal` via
`ParticleSwarm.isTerminated_iff_of_antitone`. -/
theorem isTerminated_mpsoBestVal_iff {n m S : ℕ} (useSort : Bool) (Nmax : ℕ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ) (θInit : Fin S → Fin m → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) (M Kmax k : ℕ) :
    let g := mpsoBestVal useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ
    ParticleSwarm.IsTerminated M Kmax g k ↔
      Kmax ≤ k ∨ (M ≤ k ∧ ∀ j ∈ Set.Icc (k - M) k, g j = g k) :=
  ParticleSwarm.isTerminated_iff_of_antitone
    (mpsoBestVal_antitone useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ)
    M Kmax k

/-- Finite termination theorem: for any `0 ≤ Ω` and `0 < VTR`, the Modified PSO loop reaches an
iteration `N ≥ Nmax + 1` where `mpsoShouldContinue` becomes false and `ParticleSwarm.IsTerminated`
holds. -/
theorem mpsoTrajectory_terminates {n m S : ℕ} (useSort : Bool) (Nmax : ℕ) {VTR : ℝ}
    (hVTR : 0 < VTR) (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) {Ω : ℝ} (hΩ : 0 ≤ Ω) (x₀ y₀ : Fin m → ℝ)
    (r₁C r₂C r₁θ r₂θ : ℕ → Fin S → ℝ) :
    let g := mpsoBestVal useSort Nmax cMinVec cMaxVec rC θInit Ω x₀ y₀ r₁C r₂C r₁θ r₂θ
    ∃ N : ℕ, Nmax + 1 ≤ N ∧ ¬ mpsoShouldContinue VTR Nmax (g (N - 1)) (g N) N ∧
      ParticleSwarm.IsTerminated 1 (Nmax + 1) g N := by
  intro g; by_contra hno; push Not at hno
  have hstep : ∀ N : ℕ, Nmax + 1 ≤ N → mpsoShouldContinue VTR Nmax (g (N - 1)) (g N) N := by
    intro N hN; by_contra hcont
    exact hno N hN hcont (isTerminated_of_not_mpsoShouldContinue VTR 1 Nmax g N hcont)
  have hdec : ∀ k : ℕ, g (Nmax + k) ≤ g Nmax - (k : ℝ) * VTR := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rcases (mpsoShouldContinue_iff _ _ _ _ _).mp (hstep (Nmax + (k + 1)) (by omega)) with
        hdiff | hle
      · have hsub : Nmax + (k + 1) - 1 = Nmax + k := by omega
        rw [hsub] at hdiff; have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]; linarith
      · omega
  obtain ⟨k, hk⟩ := exists_nat_gt (g Nmax / VTR)
  have hmul : g Nmax < (k : ℝ) * VTR := (div_lt_iff₀ hVTR).mp hk
  have hnonneg : 0 ≤ g (Nmax + k) := penaltyFn_nonneg hΩ x₀ y₀ _ _
  have hle := hdec k; linarith

end DynamicalInvariants

/-! ### 5. Intended-Domain Benchmark Witness -/

section BenchmarkWitness

/-- Benchmark swarm population size `S = 10 * (n + 2 + m) = 1020`. -/
def benchSwarmSize : ℕ := swarmSize benchN benchM

/-- Benchmark elliptical cavity horizontal sample coordinates (`A = 3, m = 90`). -/
noncomputable def benchX₀ : Fin benchM → ℝ := ellipseSampleX benchA benchM

/-- Benchmark elliptical cavity vertical sample coordinates (`B = 2, H = 5, m = 90`). -/
noncomputable def benchY₀ : Fin benchM → ℝ := ellipseSampleY benchB benchH benchM

/-- Benchmark cavity midpoint depth `H_mid`. -/
noncomputable def benchHmid : ℝ := midDepth (by decide) benchY₀

/-- Benchmark repaired inscribed-circle radius `R_min`. -/
noncomputable def benchRmin : ℝ := inscribedRadius (by decide) benchX₀ benchY₀

/-- Benchmark initial random coefficients in `(0, 1)`, placing initial inner radius at the
midpoint of `[cMinAlpha, 1]` and varying shape coefficients across all `1020` particles. -/
noncomputable def benchRandC : Fin benchSwarmSize → Fin (benchN + 2) → ℝ :=
  fun j i ↦ if i.1 = 0 then 1 / 2 else ((j.1 + 1 : ℕ) : ℝ) / ((benchSwarmSize + 1 : ℕ) : ℝ)

/-- Benchmark initial polar angles generated via perturbed uniform grid (`Set A`). -/
noncomputable def benchThetaInit : Fin benchSwarmSize → Fin benchM → ℝ :=
  fun j ↦ initAnglePerturbed defaultBeta
    (fun i ↦ ((j.1 + i.1 + 1 : ℕ) : ℝ) / ((benchSwarmSize + benchM + 1 : ℕ) : ℝ))

/-- Benchmark per-iteration random multipliers strictly inside `(0, 1)`. -/
noncomputable def benchRandStep : ℕ → Fin benchSwarmSize → ℝ :=
  fun k j ↦ ((k + j.1 + 1 : ℕ) : ℝ) / ((k + benchSwarmSize + 1 : ℕ) : ℝ)

/-- Benchmark Modified PSO configuration (`n = 10, m = 90, S = 1020, N_max = 3000,
VTR = 10^{-6}, Ω = 10^{10}`). -/
noncomputable def benchmarkSwarmConfig : SwarmConfig benchN benchM benchSwarmSize where
  useSort := true; Nmax := defaultNmax; VTR := defaultVTR
  cMinVec := cMin benchN benchRmin benchHmid; cMaxVec := cMax benchN
  Ω := benchOmega; x₀ := benchX₀; y₀ := benchY₀

/-- Benchmark Modified PSO trajectory on the elliptical cavity (`A = 3, B = 2, H = 5, n = 10,
m = 90, S = 1020, N_max = 3000, Ω = 10^{10}`). -/
noncomputable def benchmarkSwarmTrajectory : ℕ → SwarmEnsemble benchN benchM benchSwarmSize :=
  mpsoTrajectory true defaultNmax (cMin benchN benchRmin benchHmid) (cMax benchN)
    benchRandC benchThetaInit benchOmega benchX₀ benchY₀
    benchRandStep benchRandStep benchRandStep benchRandStep

/-- Benchmark global-best penalty value sequence `N ↦ F(C_gbest, θ_gbest)`. -/
noncomputable def benchmarkSwarmBestVal : ℕ → ℝ :=
  mpsoBestVal true defaultNmax (cMin benchN benchRmin benchHmid) (cMax benchN)
    benchRandC benchThetaInit benchOmega benchX₀ benchY₀
    benchRandStep benchRandStep benchRandStep benchRandStep

private lemma benchRandC_zero_eq (j : Fin benchSwarmSize) : benchRandC j 0 = 1 / 2 := by
  simp [benchRandC]

private lemma benchRandC_mem_Icc (j : Fin benchSwarmSize) (i : Fin (benchN + 2)) :
    benchRandC j i ∈ Set.Icc 0 1 := by
  dsimp only [benchRandC]; split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · have hpos : (0 : ℝ) < ((benchSwarmSize + 1 : ℕ) : ℝ) := by positivity
    have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ ((benchSwarmSize + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega : j.1 + 1 ≤ benchSwarmSize + 1)
    exact ⟨by positivity, (div_le_one hpos).mpr hle⟩

/-- Joint intended-domain benchmark theorem establishing on the elliptical cavity (`A = 3, B = 2,
H = 5, n = 10, m = 90, S = 1020, N_max = 3000, Ω = 10^{10}`):
1. `0 < R_min < H_mid` for the repaired inscribed-circle radius and midpoint depth,
2. `α = alphaOf ((traj N).C j) ∈ (0, 1)` for all iterations `N` and particles `j`,
3. `Monotone ((traj N).θ j)` and pinned endpoints `(0, π)` for all `N` and `j`,
4. `Antitone benchmarkSwarmBestVal` across all iterations, and
5. `Filter.Tendsto` convergence of `benchmarkSwarmBestVal` to `⨅ N, benchmarkSwarmBestVal N`. -/
theorem benchmarkSwarm_joint_invariants :
    (0 < benchRmin ∧ benchRmin < benchHmid) ∧
    (∀ (N : ℕ) (j : Fin benchSwarmSize),
      alphaOf ((benchmarkSwarmTrajectory N).C j) ∈ Set.Ioo 0 1) ∧
    (∀ (N : ℕ) (j : Fin benchSwarmSize),
      Monotone ((benchmarkSwarmTrajectory N).θ j) ∧
      (benchmarkSwarmTrajectory N).θ j ⟨0, by decide⟩ = 0 ∧
      (benchmarkSwarmTrajectory N).θ j ⟨benchM - 1, by decide⟩ = Real.pi) ∧
    Antitone benchmarkSwarmBestVal ∧
    Filter.Tendsto benchmarkSwarmBestVal Filter.atTop
      (nhds (⨅ N, benchmarkSwarmBestVal N)) := by
  obtain ⟨hRpos, hRH⟩ := inscribedRadius_benchmark_lt_midDepth
  have hΩ : 0 ≤ benchOmega := by exact (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 10)
  have hm2 : 2 ≤ benchM := by exact (by decide : 2 ≤ 90)
  let r := benchRandStep
  refine ⟨⟨hRpos, hRH⟩,
    mpsoTrajectory_alpha_mem_Ioo_of_const_mid true defaultNmax hRpos hRH benchRandC_zero_eq
      benchThetaInit benchOmega benchX₀ benchY₀ r r r r,
    fun N j ↦ ⟨mpsoTrajectory_theta_sorted defaultNmax (cMin benchN benchRmin benchHmid)
      (cMax benchN) benchRandC benchThetaInit benchOmega benchX₀ benchY₀ r r r r N j,
      mpsoTrajectory_theta_endpoints true hm2 defaultNmax (cMin benchN benchRmin benchHmid)
        (cMax benchN) benchRandC benchThetaInit benchOmega benchX₀ benchY₀ r r r r N j⟩,
    mpsoBestVal_antitone true defaultNmax (cMin benchN benchRmin benchHmid) (cMax benchN)
      benchRandC benchThetaInit benchOmega benchX₀ benchY₀ r r r r,
    mpsoBestVal_tendsto_iInf true defaultNmax (cMin benchN benchRmin benchHmid) (cMax benchN)
      benchRandC benchThetaInit hΩ benchX₀ benchY₀ r r r r⟩

/-- Additional benchmark invariants: box containment, velocity bounds, dominance hierarchy,
and finite termination under `defaultVTR` and `defaultNmax`. -/
theorem benchmarkSwarm_box_and_dominance :
    benchSwarmSize = 1020 ∧
    (∀ (N : ℕ) (j : Fin benchSwarmSize) (i : Fin (benchN + 2)),
      (benchmarkSwarmTrajectory N).C j i ∈
        Set.Icc (cMin benchN benchRmin benchHmid i) (cMax benchN i)) ∧
    (∀ (N : ℕ) (j : Fin benchSwarmSize),
      (∀ i : Fin (benchN + 2),
        (benchmarkSwarmTrajectory (N + 1)).Cv j i ∈
          Set.Icc (cVelMinSched (min N defaultNmax) defaultNmax)
            (cVelMaxSched (min N defaultNmax) defaultNmax)) ∧
      (∀ i : Fin benchM,
        (benchmarkSwarmTrajectory (N + 1)).θv j i ∈
          Set.Icc (thetaVelMinSched (min N defaultNmax) defaultNmax)
            (thetaVelMaxSched (min N defaultNmax) defaultNmax))) ∧
    (∀ (N : ℕ) (j : Fin benchSwarmSize),
      benchmarkSwarmBestVal N ≤
          penaltyFn benchOmega benchX₀ benchY₀
            ((benchmarkSwarmTrajectory N).Cibest j)
            ((benchmarkSwarmTrajectory N).θibest j) ∧
        penaltyFn benchOmega benchX₀ benchY₀
            ((benchmarkSwarmTrajectory N).Cibest j)
            ((benchmarkSwarmTrajectory N).θibest j) ≤
          penaltyFn benchOmega benchX₀ benchY₀
            ((benchmarkSwarmTrajectory N).C j)
            ((benchmarkSwarmTrajectory N).θ j)) ∧
    (∃ N : ℕ, defaultNmax + 1 ≤ N ∧
      ¬ mpsoShouldContinue defaultVTR defaultNmax
        (benchmarkSwarmBestVal (N - 1)) (benchmarkSwarmBestVal N) N ∧
      ParticleSwarm.IsTerminated 1 (defaultNmax + 1) benchmarkSwarmBestVal N) := by
  obtain ⟨hRpos, hRH⟩ := inscribedRadius_benchmark_lt_midDepth
  have hVTR : 0 < defaultVTR := by exact (by norm_num : (0 : ℝ) < (10 : ℝ) ^ (-6 : ℤ))
  have hΩ : 0 ≤ benchOmega := by exact (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 10)
  let r := benchRandStep
  refine ⟨swarmSize_benchmark,
    mpsoTrajectory_c_mem_box true defaultNmax (cMin_le_cMax benchN hRpos hRH.le)
      benchRandC_mem_Icc benchThetaInit benchOmega benchX₀ benchY₀ r r r r,
    mpsoTrajectory_vel_bounded true defaultNmax (cMin benchN benchRmin benchHmid) (cMax benchN)
      benchRandC benchThetaInit benchOmega benchX₀ benchY₀ r r r r,
    mpsoTrajectory_dominance true defaultNmax (cMin benchN benchRmin benchHmid) (cMax benchN)
      benchRandC benchThetaInit benchOmega benchX₀ benchY₀ r r r r,
    mpsoTrajectory_terminates true defaultNmax hVTR (cMin benchN benchRmin benchHmid)
      (cMax benchN) benchRandC benchThetaInit hΩ benchX₀ benchY₀ r r r r⟩

/-- `benchmarkSwarmConfig.trajectory` coincides with `benchmarkSwarmTrajectory`. -/
theorem benchmarkSwarmConfig_trajectory_eq :
    benchmarkSwarmConfig.trajectory benchRandC benchThetaInit
        benchRandStep benchRandStep benchRandStep benchRandStep =
      benchmarkSwarmTrajectory :=
  rfl

/-- `benchmarkSwarmConfig.bestVal` coincides with `benchmarkSwarmBestVal`. -/
theorem benchmarkSwarmConfig_bestVal_eq :
    benchmarkSwarmConfig.bestVal benchRandC benchThetaInit
        benchRandStep benchRandStep benchRandStep benchRandStep =
      benchmarkSwarmBestVal :=
  rfl

/-- Concrete counterexample showing that the sentinel `Ω = 10^{10}` used to initialize `C_gbest`
and `θ_gbest` in Algorithm 3 lies strictly outside both `[cMin, cMax]` and `[0, π]`. -/
theorem alg3_sentinel_out_of_domain :
    (benchOmega : ℝ) ∉ Set.Icc (cMin benchN benchRmin benchHmid 0) (cMax benchN 0) ∧
      (benchOmega : ℝ) ∉ Set.Icc 0 Real.pi := by
  have hΩ : (benchOmega : ℝ) = (10 : ℝ) ^ 10 := rfl
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  refine ⟨?_, ?_⟩
  · rw [Set.mem_Icc, cMax_zero, hΩ, not_and]; intro _; norm_num
  · rw [Set.mem_Icc, hΩ, not_and]; intro _; linarith

end BenchmarkWitness

end Papers.arxiv_2209_05752
