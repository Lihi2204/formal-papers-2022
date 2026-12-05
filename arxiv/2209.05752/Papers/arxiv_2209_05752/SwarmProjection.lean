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

public import PaperLib.Optimization.GlobalOptimization.ParticleSwarm
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2209_05752.ParameterBounds
public import Papers.arxiv_2209_05752.PenaltyOptimization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Box Clamping, Angle-Sorting Projection, and Swarm Initialization

Formalizes the coordinatewise search-box clamping, polar-angle clamping and ascending-order
sorting projection, swarm ensemble state embedding into `ParticleSwarm.SwarmState`, and the four
initialization-sorting strategies (`Set A`–`Set D`) from Lin, Chen, and Huang (`arXiv:2209.05752`).

## Main declarations

* `clampVal`, `clampVec`, `clampAngles`, `sortAngles`, `projectAngles`,
  `anglePenalty_projectAngles_eq_zero`, `penaltyFn_after_projection_eq`: Coordinatewise box clamping
  and ascending angle-sorting projection onto `[0, π]` with pinned endpoints `(0, π)`, eliminating
  exterior angle and radius penalties after projection.
* `SwarmEnsemble`, `mpsoObj`, `SwarmEnsemble.toHorizonState`, `SwarmEnsemble.ofHorizonState`,
  `InitStrategy`, `initAnglePerturbed`, `initAngleRandom`, `initSwarm`, `initSwarmByStrategy`,
  `initSwarmByStrategy_useSort_eq_true`, `initSwarmByStrategy_theta_monotone`,
  `initSwarmByStrategy_anglePenalty_eq_zero`, `initSwarmByStrategy_theta_endpoints`,
  `initSwarmByStrategy_theta_mem_Icc`, `initSwarmByStrategy_setD_not_monotone_counterexample`:
  Swarm ensemble state, embedding into `ParticleSwarm.SwarmState`, perturbed-uniform and pure-random
  angle generators, and initialization-sorting strategy properties (`setA`–`setD`).

## Source correspondence

* Section 4.1, Algorithm 3, & Table 1: `SwarmEnsemble`,
  `InitStrategy`, `initAnglePerturbed`, `initAngleRandom`, `initSwarm`, `initSwarmByStrategy`,
  `initAnglePerturbed_zero_eq_verruijtUniformAngle`, `toHorizonState_initSwarm`,
  `initSwarmByStrategy_useSort_eq_true`, `initSwarmByStrategy_theta_monotone`,
  `initSwarmByStrategy_anglePenalty_eq_zero`, `initSwarmByStrategy_theta_endpoints`,
  `initSwarmByStrategy_theta_mem_Icc`, `initSwarmByStrategy_setD_not_monotone_counterexample`.
* Section 4.1 & Algorithm 5: `clampVal`, `clampVec`, `clampAngles`, `sortAngles`,
  `projectAngles`, `anglePenalty_projectAngles_eq_zero`, `penaltyFn_after_projection_eq`.

## Source formalization notes

* In `arXiv:2209.05752`, Algorithm 3, Lines 22–31 initialize `C_gbest[i] ← Ω`,
  `θ_gbest[i] ← Ω`, and `F(C[:,j], θ[:,j]) ← Ω` using the penalty factor `Ω` as an out-of-domain
  sentinel prior to the first iteration. `initSwarm` initializes `C_gbest` and `θ_gbest` directly at
  the best initial particle via `ParticleSwarm.bestParticleIdx` so that box bounds, angle
  monotonicity, and `F(gbest) ≤ F(ibest) ≤ F(pos)` hold from step `0`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05752

open PaperLib

/-! ### 1. Box Clamping and Angle-Sorting Projection -/

section ClampingAndProjection

/-- Clamp a real scalar `x` to the closed interval `[lo, hi]`. -/
def clampVal (lo hi x : ℝ) : ℝ := min hi (max lo x)

lemma clampVal_def (lo hi x : ℝ) : clampVal lo hi x = min hi (max lo x) := rfl

/-- Clamped value is at most the upper bound `hi`. -/
theorem clampVal_le (lo hi x : ℝ) : clampVal lo hi x ≤ hi := min_le_left hi (max lo x)

/-- Clamped value is at least `lo` whenever `lo ≤ hi`. -/
theorem le_clampVal {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : lo ≤ clampVal lo hi x :=
  le_min h (le_max_left lo x)

/-- Clamped value belongs to `Set.Icc lo hi` whenever `lo ≤ hi`. -/
theorem clampVal_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clampVal lo hi x ∈ Set.Icc lo hi :=
  ⟨le_clampVal h x, clampVal_le lo hi x⟩

/-- Clamping fixes every point already in `Set.Icc lo hi`. -/
theorem clampVal_eq_self {lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) : clampVal lo hi x = x := by
  rw [clampVal_def, max_eq_right hx.1, min_eq_right hx.2]

/-- Coordinatewise clamping of a finite vector `x : Fin d → ℝ` into `[lo i, hi i]`. -/
def clampVec {d : ℕ} (lo hi x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ clampVal (lo i) (hi i) (x i)

lemma clampVec_def {d : ℕ} (lo hi x : Fin d → ℝ) :
    clampVec lo hi x = fun i ↦ clampVal (lo i) (hi i) (x i) := rfl

@[simp, grind =] theorem clampVec_apply {d : ℕ} (lo hi x : Fin d → ℝ) (i : Fin d) :
    clampVec lo hi x i = clampVal (lo i) (hi i) (x i) := rfl

/-- Every coordinate of `clampVec lo hi x` lies in `[lo i, hi i]` when `lo ≤ hi`. -/
theorem clampVec_mem {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i ≤ hi i)
    (x : Fin d → ℝ) (i : Fin d) : clampVec lo hi x i ∈ Set.Icc (lo i) (hi i) :=
  clampVal_mem_Icc (h i) (x i)

/-- Coordinatewise clamping fixes vectors already inside the box. -/
theorem clampVec_eq_self {d : ℕ} {lo hi x : Fin d → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (lo i) (hi i)) : clampVec lo hi x = x :=
  funext fun i ↦ clampVal_eq_self (hx i)

/-- Clamp polar angles into `[0, π]` while pinning the first angle to `0` and the last to `π`. -/
noncomputable def clampAngles {m : ℕ} (θ : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if i.1 = 0 then 0 else if i.1 + 1 = m then Real.pi else clampVal 0 Real.pi (θ i)

lemma clampAngles_def {m : ℕ} (θ : Fin m → ℝ) : clampAngles θ = fun i ↦
    if i.1 = 0 then 0 else if i.1 + 1 = m then Real.pi else clampVal 0 Real.pi (θ i) := rfl

@[simp, grind =] theorem clampAngles_apply {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) : clampAngles θ i =
    if i.1 = 0 then 0 else if i.1 + 1 = m then Real.pi else clampVal 0 Real.pi (θ i) := rfl

/-- Every entry of `clampAngles θ` lies in `[0, π]`. -/
theorem clampAngles_mem_Icc {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    clampAngles θ i ∈ Set.Icc 0 Real.pi := by
  rw [clampAngles_apply]; split_ifs
  · exact ⟨le_rfl, Real.pi_nonneg⟩
  · exact ⟨Real.pi_nonneg, le_rfl⟩
  · exact clampVal_mem_Icc Real.pi_nonneg (θ i)

/-- For `2 ≤ m`, `clampAngles θ` maps index `0` to `0` and index `m - 1` to `π`. -/
theorem clampAngles_endpoints {m : ℕ} (hm : 2 ≤ m) (θ : Fin m → ℝ) :
    clampAngles θ ⟨0, by omega⟩ = 0 ∧ clampAngles θ ⟨m - 1, by omega⟩ = Real.pi := by
  refine ⟨by simp, ?_⟩
  have h1 : m - 1 ≠ 0 := by omega
  have h2 : m - 1 + 1 = m := by omega
  simp [h1, h2]

/-- Sort a tuple of polar angles `θ : Fin m → ℝ` into nondecreasing order. -/
noncomputable def sortAngles {m : ℕ} (θ : Fin m → ℝ) : Fin m → ℝ := θ ∘ ⇑(Tuple.sort θ)

lemma sortAngles_def {m : ℕ} (θ : Fin m → ℝ) : sortAngles θ = θ ∘ ⇑(Tuple.sort θ) := rfl

/-- `sortAngles θ` is monotone nondecreasing. -/
theorem sortAngles_monotone {m : ℕ} (θ : Fin m → ℝ) : Monotone (sortAngles θ) :=
  Tuple.monotone_sort θ

/-- `sortAngles` preserves membership in `[0, π]`. -/
theorem sortAngles_mem_Icc {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc 0 Real.pi) (i : Fin m) : sortAngles θ i ∈ Set.Icc 0 Real.pi :=
  hθ (Tuple.sort θ i)

/-- Sorting a tuple in `[0, π]` whose endpoints attain `0` and `π` preserves the endpoints. -/
theorem sortAngles_endpoints {m : ℕ} (hm : 2 ≤ m) {θ : Fin m → ℝ}
    (hmem : ∀ i, θ i ∈ Set.Icc 0 Real.pi)
    (h0 : θ ⟨0, by omega⟩ = 0) (hpi : θ ⟨m - 1, by omega⟩ = Real.pi) :
    sortAngles θ ⟨0, by omega⟩ = 0 ∧ sortAngles θ ⟨m - 1, by omega⟩ = Real.pi := by
  have hmono : Monotone (sortAngles θ) := sortAngles_monotone θ
  refine ⟨?_, ?_⟩
  · obtain ⟨k₀, hk₀⟩ := (Tuple.sort θ).surjective ⟨0, by omega⟩
    have hk₀_eq : sortAngles θ k₀ = 0 := by rw [sortAngles_def, Function.comp_apply, hk₀, h0]
    exact le_antisymm ((hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))).trans_eq hk₀_eq)
      (sortAngles_mem_Icc hmem ⟨0, by omega⟩).1
  · obtain ⟨k₁, hk₁⟩ := (Tuple.sort θ).surjective ⟨m - 1, by omega⟩
    have hk₁_eq : sortAngles θ k₁ = Real.pi := by rw [sortAngles_def, Function.comp_apply, hk₁, hpi]
    exact le_antisymm (sortAngles_mem_Icc hmem ⟨m - 1, by omega⟩).2
      (hk₁_eq ▸ hmono (by change k₁.1 ≤ m - 1; omega))

/-- Angle-sorting projection: clamp angles to `[0, π]` with pinned endpoints `(0, π)` and sort in
ascending order. -/
noncomputable def projectAngles {m : ℕ} (θ : Fin m → ℝ) : Fin m → ℝ := sortAngles (clampAngles θ)

lemma projectAngles_def {m : ℕ} (θ : Fin m → ℝ) :
    projectAngles θ = sortAngles (clampAngles θ) := rfl

/-- `projectAngles θ` is monotone nondecreasing for every angle vector `θ`. -/
theorem projectAngles_monotone {m : ℕ} (θ : Fin m → ℝ) : Monotone (projectAngles θ) :=
  sortAngles_monotone (clampAngles θ)

/-- Every component of `projectAngles θ` lies in `[0, π]`. -/
theorem projectAngles_mem_Icc {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    projectAngles θ i ∈ Set.Icc 0 Real.pi := sortAngles_mem_Icc (clampAngles_mem_Icc θ) i

/-- For `2 ≤ m`, `projectAngles θ` satisfies `θ_0 = 0` and `θ_{m - 1} = π`. -/
theorem projectAngles_endpoints {m : ℕ} (hm : 2 ≤ m) (θ : Fin m → ℝ) :
    projectAngles θ ⟨0, by omega⟩ = 0 ∧ projectAngles θ ⟨m - 1, by omega⟩ = Real.pi :=
  sortAngles_endpoints hm (clampAngles_mem_Icc θ)
    (clampAngles_endpoints hm θ).1 (clampAngles_endpoints hm θ).2

/-- Exterior angle penalty vanishes identically after applying `projectAngles`. -/
theorem anglePenalty_projectAngles_eq_zero {m : ℕ} (θ : Fin m → ℝ) :
    anglePenalty (projectAngles θ) = 0 :=
  (anglePenalty_eq_zero_iff (projectAngles θ)).mpr (projectAngles_monotone θ)

/-- After clamping `C` into `[cMin n Rmin Hmid, cMax n]` (when `cMin n Rmin Hmid 0 ∈ [0, 1]`)
and applying `projectAngles` to `θ`, all exterior constraint penalties vanish and `penaltyFn`
reduces to `Ω * boundaryFitResidual`. -/
theorem penaltyFn_after_projection_eq {n m : ℕ} (Ω Rmin Hmid : ℝ)
    (ha : cMin n Rmin Hmid 0 ∈ Set.Icc 0 1) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    penaltyFn Ω x₀ y₀ (clampVec (cMin n Rmin Hmid) (cMax n) C) (projectAngles θ) =
      Ω * boundaryFitResidual x₀ y₀ (clampVec (cMin n Rmin Hmid) (cMax n) C) (projectAngles θ) := by
  let C' := clampVec (cMin n Rmin Hmid) (cMax n) C
  have hmem0 : C' 0 ∈ Set.Icc (cMin n Rmin Hmid 0) (cMax n 0) :=
    clampVal_mem_Icc (by rw [cMax_zero]; exact ha.2) (C 0)
  have hα : alphaOf C' ∈ Set.Icc 0 1 := by
    rw [alphaOf_def]; refine ⟨ha.1.trans hmem0.1, hmem0.2.trans ?_⟩; rw [cMax_zero]
  rw [penaltyFn_def, (alphaPenalty_eq_zero_iff C').mpr hα, anglePenalty_projectAngles_eq_zero θ,
    add_zero, add_zero]

/-- Specialization of `penaltyFn_after_projection_eq` under `0 < Rmin ≤ Hmid`. -/
theorem penaltyFn_after_projection_eq_of_le {n m : ℕ} (Ω : ℝ) {Rmin Hmid : ℝ}
    (hR : 0 < Rmin) (hRH : Rmin ≤ Hmid) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    penaltyFn Ω x₀ y₀ (clampVec (cMin n Rmin Hmid) (cMax n) C) (projectAngles θ) =
      Ω * boundaryFitResidual x₀ y₀ (clampVec (cMin n Rmin Hmid) (cMax n) C) (projectAngles θ) :=
  penaltyFn_after_projection_eq Ω Rmin Hmid
    (by rw [cMin_zero]; exact Set.Ioc_subset_Icc_self (cMinAlpha_mem_Ioc hR hRH)) x₀ y₀ C θ

end ClampingAndProjection

/-! ### 2. Swarm Ensemble State and Initialization Strategies -/

section SwarmStateAndInit

/-- Instantaneous state of the Modified PSO swarm ensemble of `S` particles over `n + 2` mapping
coefficients and `m` polar angles. -/
@[ext] structure SwarmEnsemble (n m S : ℕ) where
  /-- Current mapping coefficient vectors `C[:, j]` for each particle `j : Fin S`. -/
  C : Fin S → Fin (n + 2) → ℝ
  /-- Current polar angle vectors `θ[:, j]` for each particle `j : Fin S`. -/
  θ : Fin S → Fin m → ℝ
  /-- Current coefficient velocities `C_v[:, j]` for each particle `j : Fin S`. -/
  Cv : Fin S → Fin (n + 2) → ℝ
  /-- Current polar angle velocities `θ_v[:, j]` for each particle `j : Fin S`. -/
  θv : Fin S → Fin m → ℝ
  /-- Personal-best mapping coefficient vectors `C_ibest[:, j]`. -/
  Cibest : Fin S → Fin (n + 2) → ℝ
  /-- Personal-best polar angle vectors `θ_ibest[:, j]`. -/
  θibest : Fin S → Fin m → ℝ
  /-- Global-best mapping coefficient vector `C_gbest`. -/
  Cgbest : Fin (n + 2) → ℝ
  /-- Global-best polar angle vector `θ_gbest`. -/
  θgbest : Fin m → ℝ

/-- Penalty objective lifted to product pairs `(C, θ)`. -/
noncomputable def mpsoObj {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (p : (Fin (n + 2) → ℝ) × (Fin m → ℝ)) : ℝ := penaltyFn Ω x₀ y₀ p.1 p.2

lemma mpsoObj_def {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (p : (Fin (n + 2) → ℝ) × (Fin m → ℝ)) : mpsoObj Ω x₀ y₀ p = penaltyFn Ω x₀ y₀ p.1 p.2 := rfl

@[simp, grind =] theorem mpsoObj_mk {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) : mpsoObj Ω x₀ y₀ (C, θ) = penaltyFn Ω x₀ y₀ C θ := rfl

/-- Embed a `SwarmEnsemble n m S` into `ParticleSwarm.SwarmState` over `Fin S` and the product
space `(Fin (n + 2) → ℝ) × (Fin m → ℝ)`. -/
def SwarmEnsemble.toHorizonState {n m S : ℕ} (e : SwarmEnsemble n m S) :
    ParticleSwarm.SwarmState (Fin S) ((Fin (n + 2) → ℝ) × (Fin m → ℝ)) where
  pos j := (e.C j, e.θ j); vel j := (e.Cv j, e.θv j)
  pbest j := (e.Cibest j, e.θibest j); gbest := (e.Cgbest, e.θgbest)

/-- Reconstruct a `SwarmEnsemble n m S` from a `ParticleSwarm.SwarmState` over `Fin S` and
`(Fin (n + 2) → ℝ) × (Fin m → ℝ)`. -/
def SwarmEnsemble.ofHorizonState {n m S : ℕ}
    (s : ParticleSwarm.SwarmState (Fin S) ((Fin (n + 2) → ℝ) × (Fin m → ℝ))) :
    SwarmEnsemble n m S where
  C j := (s.pos j).1; θ j := (s.pos j).2; Cv j := (s.vel j).1; θv j := (s.vel j).2
  Cibest j := (s.pbest j).1; θibest j := (s.pbest j).2; Cgbest := s.gbest.1; θgbest := s.gbest.2

@[simp, grind =] theorem toHorizonState_pos {n m S : ℕ} (e : SwarmEnsemble n m S) (j : Fin S) :
    e.toHorizonState.pos j = (e.C j, e.θ j) := rfl

@[simp, grind =] theorem toHorizonState_vel {n m S : ℕ} (e : SwarmEnsemble n m S) (j : Fin S) :
    e.toHorizonState.vel j = (e.Cv j, e.θv j) := rfl

@[simp, grind =] theorem toHorizonState_pbest {n m S : ℕ} (e : SwarmEnsemble n m S) (j : Fin S) :
    e.toHorizonState.pbest j = (e.Cibest j, e.θibest j) := rfl

@[simp, grind =] theorem toHorizonState_gbest {n m S : ℕ} (e : SwarmEnsemble n m S) :
    e.toHorizonState.gbest = (e.Cgbest, e.θgbest) := rfl

@[simp, grind =] theorem ofHorizonState_toHorizonState {n m S : ℕ} (e : SwarmEnsemble n m S) :
    SwarmEnsemble.ofHorizonState e.toHorizonState = e := by ext <;> rfl

@[simp, grind =] theorem toHorizonState_ofHorizonState {n m S : ℕ}
    (s : ParticleSwarm.SwarmState (Fin S) ((Fin (n + 2) → ℝ) × (Fin m → ℝ))) :
    (SwarmEnsemble.ofHorizonState s).toHorizonState = s := by ext <;> rfl

/-- Four strategy combinations pairing angle initialization (perturbed uniform grid vs pure random)
with whether ascending angle sorting is applied. -/
inductive InitStrategy | setA | setB | setC | setD deriving DecidableEq

/-- Whether an `InitStrategy` activates ascending angle sorting. -/
def InitStrategy.useSort : InitStrategy → Bool
  | .setA | .setB => true
  | .setC | .setD => false

/-- Perturbed uniform grid initialization for polar angles with perturbation scale `β` and
random numbers `r : Fin m → ℝ`, pinning endpoints to `0` and `π`. -/
noncomputable def initAnglePerturbed {m : ℕ} (β : ℝ) (r : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i.1 = 0 then 0 else if i.1 + 1 = m then Real.pi
  else Real.pi * (i : ℝ) / ((m : ℝ) - 1) + Real.pi * (β / ((m : ℝ) - 1)) * (2 * r i - 1)

lemma initAnglePerturbed_def {m : ℕ} (β : ℝ) (r : Fin m → ℝ) (i : Fin m) :
    initAnglePerturbed β r i =
      if i.1 = 0 then 0 else if i.1 + 1 = m then Real.pi
      else Real.pi * (i : ℝ) / ((m : ℝ) - 1) +
        Real.pi * (β / ((m : ℝ) - 1)) * (2 * r i - 1) := rfl

/-- Pure random initialization `π * r_i` for interior polar angles with pinned endpoints `0` and
`π`. -/
noncomputable def initAngleRandom {m : ℕ} (r : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i.1 = 0 then 0 else if i.1 + 1 = m then Real.pi else Real.pi * r i

lemma initAngleRandom_def {m : ℕ} (r : Fin m → ℝ) (i : Fin m) :
    initAngleRandom r i =
      if i.1 = 0 then 0 else if i.1 + 1 = m then Real.pi else Real.pi * r i := rfl

/-- Angle generator function corresponding to each `InitStrategy`. -/
noncomputable def InitStrategy.angleGen {m : ℕ} :
    InitStrategy → ℝ → (Fin m → ℝ) → (Fin m → ℝ)
  | .setA, β, r | .setC, β, r => initAnglePerturbed β r
  | .setB, _, r | .setD, _, r => initAngleRandom r

/-- With zero perturbation (`β = 0`) and `2 ≤ m`, `initAnglePerturbed 0 r` coincides with
`verruijtUniformAngle m`. -/
theorem initAnglePerturbed_zero_eq_verruijtUniformAngle {m : ℕ} (hm : 2 ≤ m) (r : Fin m → ℝ) :
    initAnglePerturbed 0 r = verruijtUniformAngle m := by
  ext i; rw [initAnglePerturbed_def]
  split_ifs with h0 hpi
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi, (verruijtUniformAngle_endpoints hm).1]
  · have hi : i = ⟨m - 1, by omega⟩ := Fin.ext (Nat.eq_sub_of_add_eq hpi)
    rw [hi, (verruijtUniformAngle_endpoints hm).2]
  · rw [verruijtUniformAngle_def]; ring

/-- For `2 ≤ m`, `initAnglePerturbed β r` maps index `0` to `0` and index `m - 1` to `π`. -/
theorem initAnglePerturbed_endpoints {m : ℕ} (hm : 2 ≤ m) (β : ℝ) (r : Fin m → ℝ) :
    initAnglePerturbed β r ⟨0, by omega⟩ = 0 ∧
      initAnglePerturbed β r ⟨m - 1, by omega⟩ = Real.pi := by
  refine ⟨by simp [initAnglePerturbed_def], ?_⟩
  have h1 : m - 1 ≠ 0 := by omega
  have h2 : m - 1 + 1 = m := by omega
  simp [initAnglePerturbed_def, h1, h2]

/-- For `2 ≤ m`, `0 ≤ β ≤ 1`, and `r i ∈ [0, 1]`, `initAnglePerturbed β r i` stays in
`[0, π]`. -/
theorem initAnglePerturbed_mem_Icc {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {r : Fin m → ℝ} (hr : ∀ i, r i ∈ Set.Icc 0 1) (i : Fin m) :
    initAnglePerturbed β r i ∈ Set.Icc 0 Real.pi := by
  rw [initAnglePerturbed_def]; split_ifs with h0 hpi
  · exact ⟨le_rfl, Real.pi_nonneg⟩
  · exact ⟨Real.pi_nonneg, le_rfl⟩
  · have hi1 : (1 : ℝ) ≤ i.1 := by exact_mod_cast (by omega : 1 ≤ i.1)
    have him2 : (i.1 : ℝ) ≤ (m : ℝ) - 2 := by
      have him : i.1 ≤ m - 2 := by omega
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_sub hm]; exact Nat.cast_le.mpr him
    have hden : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    obtain ⟨hr0, hr1⟩ := hr i
    have hpert_lo : -1 ≤ β * (2 * r i - 1) := by nlinarith
    have hpert_hi : β * (2 * r i - 1) ≤ 1 := by nlinarith
    have hid : Real.pi * (i : ℝ) / ((m : ℝ) - 1) +
        Real.pi * (β / ((m : ℝ) - 1)) * (2 * r i - 1) =
        Real.pi * (((i : ℝ) + β * (2 * r i - 1)) / ((m : ℝ) - 1)) := by ring
    rw [hid]
    exact ⟨mul_nonneg Real.pi_nonneg (div_nonneg (by linarith) hden.le),
      mul_le_of_le_one_right Real.pi_nonneg ((div_le_one hden).mpr (by linarith))⟩

/-- For `2 ≤ m`, `initAngleRandom r` maps index `0` to `0` and index `m - 1` to `π`. -/
theorem initAngleRandom_endpoints {m : ℕ} (hm : 2 ≤ m) (r : Fin m → ℝ) :
    initAngleRandom r ⟨0, by omega⟩ = 0 ∧
      initAngleRandom r ⟨m - 1, by omega⟩ = Real.pi := by
  refine ⟨by simp [initAngleRandom_def], ?_⟩
  have h1 : m - 1 ≠ 0 := by omega
  have h2 : m - 1 + 1 = m := by omega
  simp [initAngleRandom_def, h1, h2]

/-- Whenever `r i ∈ [0, 1]`, `initAngleRandom r i` lies in `[0, π]`. -/
theorem initAngleRandom_mem_Icc {m : ℕ} {r : Fin m → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc 0 1) (i : Fin m) :
    initAngleRandom r i ∈ Set.Icc 0 Real.pi := by
  rw [initAngleRandom_def]; split_ifs
  · exact ⟨le_rfl, Real.pi_nonneg⟩
  · exact ⟨Real.pi_nonneg, le_rfl⟩
  · obtain ⟨hr0, hr1⟩ := hr i
    exact ⟨mul_nonneg Real.pi_nonneg hr0, mul_le_of_le_one_right Real.pi_nonneg hr1⟩

/-- Initialize the Modified PSO swarm ensemble with zero initial velocities, box-interpolated
coefficients `C`, clamped or sorted-projected angles `θ`, personal bests initialized to initial
positions, and global best initialized via `ParticleSwarm.bestParticleIdx`. -/
noncomputable def initSwarm {n m S : ℕ} (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) : SwarmEnsemble n m S :=
  let C₀ : Fin S → Fin (n + 2) → ℝ := fun j i ↦ cMinVec i + (cMaxVec i - cMinVec i) * rC j i
  let θ₀ : Fin S → Fin m → ℝ := fun j ↦
    if useSort then projectAngles (θInit j) else clampAngles (θInit j)
  let gbestPair : (Fin (n + 2) → ℝ) × (Fin m → ℝ) :=
    if hS : 0 < S then
      let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
      let X₀ : Fin S → (Fin (n + 2) → ℝ) × (Fin m → ℝ) := fun j ↦ (C₀ j, θ₀ j)
      X₀ (ParticleSwarm.bestParticleIdx (mpsoObj Ω x₀ y₀) X₀)
    else
      (fun i ↦ (cMinVec i + cMaxVec i) / 2,
        if useSort then projectAngles 0 else clampAngles 0)
  { C := C₀, θ := θ₀, Cv := fun _ _ ↦ 0, θv := fun _ _ ↦ 0,
    Cibest := C₀, θibest := θ₀, Cgbest := gbestPair.1, θgbest := gbestPair.2 }

/-- Initialize the Modified PSO swarm ensemble according to an `InitStrategy` (`setA`–`setD`). -/
noncomputable def initSwarmByStrategy {n m S : ℕ} (strat : InitStrategy) (β : ℝ)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (rθ : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) : SwarmEnsemble n m S :=
  initSwarm strat.useSort cMinVec cMaxVec rC (fun j ↦ strat.angleGen β (rθ j)) Ω x₀ y₀

@[simp, grind =] theorem initSwarm_C {n m S : ℕ} (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (j : Fin S) (i : Fin (n + 2)) :
    (initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀).C j i =
      cMinVec i + (cMaxVec i - cMinVec i) * rC j i := rfl

@[simp, grind =] theorem initSwarm_θ {n m S : ℕ} (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (j : Fin S) :
    (initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀).θ j =
      if useSort then projectAngles (θInit j) else clampAngles (θInit j) := rfl

@[simp, grind =] theorem initSwarm_Cv {n m S : ℕ} (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (j : Fin S) (i : Fin (n + 2)) :
    (initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀).Cv j i = 0 := rfl

@[simp, grind =] theorem initSwarm_θv {n m S : ℕ} (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (j : Fin S) (i : Fin m) :
    (initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀).θv j i = 0 := rfl

@[simp, grind =] theorem initSwarm_Cibest {n m S : ℕ} (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (j : Fin S) (i : Fin (n + 2)) :
    (initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀).Cibest j i =
      cMinVec i + (cMaxVec i - cMinVec i) * rC j i := rfl

@[simp, grind =] theorem initSwarm_θibest {n m S : ℕ} (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (j : Fin S) :
    (initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀).θibest j =
      if useSort then projectAngles (θInit j) else clampAngles (θInit j) := rfl

lemma initSwarm_gbest_eq_of_pos {n m S : ℕ} (hS : 0 < S) (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) :
    let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    let e := initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀
    (e.Cgbest, e.θgbest) = (fun j ↦ (e.Cibest j, e.θibest j))
      (ParticleSwarm.bestParticleIdx (mpsoObj Ω x₀ y₀) (fun j ↦ (e.Cibest j, e.θibest j))) := by
  intro _ e; dsimp only [e, initSwarm]
  by_cases h : 0 < S <;> [simp only [h, ↓reduceDIte]; exact absurd hS h]

lemma initSwarm_Cgbest_eq_of_pos {n m S : ℕ} (hS : 0 < S) (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) :
    let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    let e := initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀
    e.Cgbest = e.Cibest (ParticleSwarm.bestParticleIdx (mpsoObj Ω x₀ y₀)
      (fun j ↦ (e.Cibest j, e.θibest j))) := by
  intro _ e; dsimp only [e, initSwarm]
  by_cases h : 0 < S <;> [simp only [h, ↓reduceDIte]; exact absurd hS h]

lemma initSwarm_Cgbest_eq_of_not_pos {n m S : ℕ} (hS : ¬ 0 < S) (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (i : Fin (n + 2)) :
    (initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀).Cgbest i =
      (cMinVec i + cMaxVec i) / 2 := by
  dsimp only [initSwarm]; by_cases h : 0 < S <;> [exact absurd h hS; simp only [h, ↓reduceDIte]]

lemma initSwarm_θgbest_eq_of_pos {n m S : ℕ} (hS : 0 < S) (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) :
    let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    let e := initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀
    e.θgbest = e.θibest (ParticleSwarm.bestParticleIdx (mpsoObj Ω x₀ y₀)
      (fun j ↦ (e.Cibest j, e.θibest j))) := by
  intro _ e; dsimp only [e, initSwarm]
  by_cases h : 0 < S <;> [simp only [h, ↓reduceDIte]; exact absurd hS h]

lemma initSwarm_θgbest_eq_of_not_pos {n m S : ℕ} (hS : ¬ 0 < S) (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) :
    (initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀).θgbest =
      if useSort then projectAngles 0 else clampAngles 0 := by
  dsimp only [initSwarm]; by_cases h : 0 < S <;> [exact absurd h hS; simp only [h, ↓reduceDIte]]

/-- When `0 < S`, `(initSwarm ...).toHorizonState` agrees with `ParticleSwarm.swarmInit`. -/
theorem toHorizonState_initSwarm {n m S : ℕ} (hS : 0 < S) (useSort : Bool)
    (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (θInit : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) :
    let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    let C₀ : Fin S → Fin (n + 2) → ℝ := fun j i ↦ cMinVec i + (cMaxVec i - cMinVec i) * rC j i
    let θ₀ : Fin S → Fin m → ℝ := fun j ↦
      if useSort then projectAngles (θInit j) else clampAngles (θInit j)
    (initSwarm useSort cMinVec cMaxVec rC θInit Ω x₀ y₀).toHorizonState =
      ParticleSwarm.swarmInit (mpsoObj Ω x₀ y₀) (fun j ↦ (C₀ j, θ₀ j)) 0 := by
  intro _ C₀ θ₀
  refine ParticleSwarm.SwarmState.ext rfl rfl rfl ?_
  exact initSwarm_gbest_eq_of_pos hS useSort cMinVec cMaxVec rC θInit Ω x₀ y₀

/-- `InitStrategy.useSort` evaluates to `true` if and only if `strat` is `setA` or `setB`. -/
theorem initSwarmByStrategy_useSort_eq_true (strat : InitStrategy) :
    strat.useSort = true ↔ strat = .setA ∨ strat = .setB := by
  cases strat <;> simp [InitStrategy.useSort]

/-- For sorting initialization strategies (`setA` and `setB`), every particle's initial angle
vector in `initSwarmByStrategy` is monotone nondecreasing. -/
theorem initSwarmByStrategy_theta_monotone {n m S : ℕ} {strat : InitStrategy}
    (hsort : strat = .setA ∨ strat = .setB) (β : ℝ) (cMinVec cMaxVec : Fin (n + 2) → ℝ)
    (rC : Fin S → Fin (n + 2) → ℝ) (rθ : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (j : Fin S) :
    Monotone ((initSwarmByStrategy strat β cMinVec cMaxVec rC rθ Ω x₀ y₀).θ j) := by
  have hus : strat.useSort = true := (initSwarmByStrategy_useSort_eq_true strat).mpr hsort
  rw [initSwarmByStrategy, initSwarm_θ, hus]
  simp only [↓reduceIte]
  exact projectAngles_monotone (strat.angleGen β (rθ j))

/-- For sorting initialization strategies (`setA` and `setB`), every particle's initial angle
vector incurs zero exterior `anglePenalty`. -/
theorem initSwarmByStrategy_anglePenalty_eq_zero {n m S : ℕ} {strat : InitStrategy}
    (hsort : strat = .setA ∨ strat = .setB) (β : ℝ) (cMinVec cMaxVec : Fin (n + 2) → ℝ)
    (rC : Fin S → Fin (n + 2) → ℝ) (rθ : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (j : Fin S) :
    anglePenalty ((initSwarmByStrategy strat β cMinVec cMaxVec rC rθ Ω x₀ y₀).θ j) = 0 :=
  (anglePenalty_eq_zero_iff _).mpr
    (initSwarmByStrategy_theta_monotone hsort β cMinVec cMaxVec rC rθ Ω x₀ y₀ j)

/-- For `2 ≤ m` and every `InitStrategy` (`setA`–`setD`), every particle's initial angle vector
in `initSwarmByStrategy` attains endpoint values `0` at index `0` and `π` at index `m - 1`. -/
theorem initSwarmByStrategy_theta_endpoints {n m S : ℕ} (hm : 2 ≤ m) (strat : InitStrategy)
    (β : ℝ) (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (rθ : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (j : Fin S) :
    (initSwarmByStrategy strat β cMinVec cMaxVec rC rθ Ω x₀ y₀).θ j ⟨0, by omega⟩ = 0 ∧
      (initSwarmByStrategy strat β cMinVec cMaxVec rC rθ Ω x₀ y₀).θ j ⟨m - 1, by omega⟩ =
        Real.pi := by
  rw [initSwarmByStrategy, initSwarm_θ]
  cases strat.useSort <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact clampAngles_endpoints hm _
  · exact projectAngles_endpoints hm _

/-- For every `InitStrategy` (`setA`–`setD`), every coordinate of every particle's initial angle
vector in `initSwarmByStrategy` lies in `[0, π]`. -/
theorem initSwarmByStrategy_theta_mem_Icc {n m S : ℕ} (strat : InitStrategy)
    (β : ℝ) (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (rθ : Fin S → Fin m → ℝ) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (j : Fin S) (i : Fin m) :
    (initSwarmByStrategy strat β cMinVec cMaxVec rC rθ Ω x₀ y₀).θ j i ∈ Set.Icc 0 Real.pi := by
  rw [initSwarmByStrategy, initSwarm_θ]
  cases strat.useSort <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact clampAngles_mem_Icc _ i
  · exact projectAngles_mem_Icc _ i

/-- For `4 ≤ m` and `0 < S`, the unsorted pure-random strategy `setD` admits unit-interval random
draws `rθ` whose initialized angle vector is not monotone and incurs a strictly positive
`anglePenalty`. -/
theorem initSwarmByStrategy_setD_not_monotone_counterexample {n m S : ℕ} (hm : 4 ≤ m) (hS : 0 < S)
    (β : ℝ) (cMinVec cMaxVec : Fin (n + 2) → ℝ) (rC : Fin S → Fin (n + 2) → ℝ)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) :
    ∃ rθ : Fin S → Fin m → ℝ,
      (∀ j i, rθ j i ∈ Set.Icc 0 1) ∧
      ¬ Monotone ((initSwarmByStrategy .setD β cMinVec cMaxVec rC rθ Ω x₀ y₀).θ ⟨0, hS⟩) ∧
      0 < anglePenalty ((initSwarmByStrategy .setD β cMinVec cMaxVec rC rθ Ω x₀ y₀).θ ⟨0, hS⟩) := by
  let rθ : Fin S → Fin m → ℝ := fun _ i ↦ if i.1 = 1 then 1 else 0
  have hnotmono :
      ¬ Monotone ((initSwarmByStrategy .setD β cMinVec cMaxVec rC rθ Ω x₀ y₀).θ ⟨0, hS⟩) := by
    intro hmono
    have h10 : (1 : ℕ) ≠ 0 := by omega
    have h1m : (1 : ℕ) + 1 ≠ m := by omega
    have h20 : (2 : ℕ) ≠ 0 := by omega
    have h21 : (2 : ℕ) ≠ 1 := by omega
    have h2m : (2 : ℕ) + 1 ≠ m := by omega
    have hle : (⟨1, by omega⟩ : Fin m) ≤ ⟨2, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have hθ := hmono hle
    simp only [initSwarmByStrategy, initSwarm_θ, InitStrategy.useSort, Bool.false_eq_true,
      ↓reduceIte, clampAngles_apply, InitStrategy.angleGen, initAngleRandom_def, rθ,
      h10, h1m, h20, h21, h2m, mul_one, mul_zero] at hθ
    rw [clampVal_eq_self ⟨Real.pi_nonneg, le_rfl⟩,
      clampVal_eq_self ⟨le_rfl, Real.pi_nonneg⟩] at hθ
    linarith [Real.pi_pos]
  refine ⟨rθ, ?_, hnotmono,
    lt_of_le_of_ne' (anglePenalty_nonneg _) (mt (anglePenalty_eq_zero_iff _).mp hnotmono)⟩
  intro _ i
  dsimp only [rθ]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

end SwarmStateAndInit

end Papers.arxiv_2209_05752
